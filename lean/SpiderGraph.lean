import Head

/-!
# Spider graph on two copies of the pair index, plus the head
The pair indices are preserved by all constructions. No isomorphism assumption on the head.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {I A : Type}

abbrev Bits := Prop × Prop
abbrev SV (I A : Type) := I ⊕ I ⊕ A

def cross (thick : Prop) (i j : I) : Prop := if thick then j ≠ i else j = i

def spider (thick : Prop) (G : Graph A) : Graph (SV I A)
  | .inl _, .inl _ => False
  | .inl i, .inr (.inl j) => cross thick i j
  | .inr (.inl i), .inl j => cross thick i j
  | .inr (.inl i), .inr (.inl j) => j ≠ i
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | .inr (.inr x), .inr (.inr y) => G x y
  | _, _ => False

theorem cross_symm {t : Prop} {i j : I} (h : cross t i j) : cross t j i :=
  if a : t then
    (if_pos a : cross t j i = (i ≠ j)).mpr
      (Ne.symm ((if_pos a : cross t i j = (j ≠ i)).mp h))
  else
    (if_neg a : cross t j i = (i = j)).mpr
      (Eq.symm ((if_neg a : cross t i j = (j = i)).mp h))

theorem simple_spider {G : Graph A} (g : Simple G) (t : Prop) :
    Simple (spider (I := I) t G) :=
  ⟨fun x ↦ match x with
    | .inl _ => id
    | .inr (.inl _) => fun h ↦ h rfl
    | .inr (.inr i) => g.1 i,
   fun x y ↦ match x,y with
    | .inl _,.inl _ => id
    | .inl _,.inr (.inl _) => cross_symm
    | .inl _,.inr (.inr _) => id
    | .inr (.inl _),.inl _ => cross_symm
    | .inr (.inl _),.inr (.inl _) => Ne.symm
    | .inr (.inl _),.inr (.inr _) => id
    | .inr (.inr _),.inl _ => id
    | .inr (.inr _),.inr (.inl _) => id
    | .inr (.inr i),.inr (.inr j) => g.2 i j⟩

def wrap (d : I → Bits) (D : Mask A) : Mask (SV I A) :=
  pair (fun i ↦ (d i).1) (pair (fun i ↦ (d i).2) D)

theorem unwrap (F : Mask (SV I A)) : ∃ f B, wrap f B = F :=
  ⟨fun i ↦ (F (.inl i),F (.inr (.inl i))), fun x ↦ F (.inr (.inr x)),
    funext fun v ↦ match v with
     | .inl _ => rfl
     | .inr (.inl _) => rfl
     | .inr (.inr _) => rfl⟩

variable [Fintype I] [Fintype A]

def feet (f : I → Bits) := count fun i ↦ (f i).1
def clique (f : I → Bits) := count fun i ↦ (f i).2

theorem count_three (F : Mask (SV I A)) :
    count F = count (fun i ↦ F (.inl i)) + count (fun i ↦ F (.inr (.inl i))) +
      count (fun a ↦ F (.inr (.inr a))) :=
  (count_sum F).trans ((congrArg (_ + ·) (count_sum (fun i ↦ F (.inr i)))).trans
    (Nat.add_assoc _ _ _).symm)

theorem count_wrap (f : I → Bits) (B : Mask A) :
    count (wrap f B) = feet f + clique f + count B := count_three _

theorem count_at (F : Mask I) (i : I) :
    count (fun j ↦ j=i ∧ F j) = ind (F i) :=
  (sum_congr rfl fun j _ ↦
    (show ind (j=i ∧ F j) = (if j=i then ind (F j) else 0) from
      if e : j=i then
        (congrArg ind (propext (and_iff_right e))).trans (if_pos e).symm
      else (ind_false fun h ↦ e h.1).trans (if_neg e).symm)).trans
    (Fintype.sum_ite_eq' i (fun j ↦ ind (F j)))

theorem count_off (F : Mask I) (i : I) :
    count (fun j ↦ j ≠ i ∧ F j) = count F - ind (F i) :=
  have part : ∀ j, ind (j ≠ i ∧ F j) + ind (j=i ∧ F j) = ind (F j) := fun j ↦
    if e : j = i then
      (congrArg₂ (· + ·) (ind_false (fun x : j ≠ i ∧ F j ↦ x.1 e))
        (congrArg ind (propext (and_iff_right e)))).trans (Nat.zero_add _)
    else
      congrArg₂ (· + ·) (congrArg ind (propext (and_iff_right e)))
        (ind_false (fun x : j=i ∧ F j ↦ e x.1))
  have total : count (fun j ↦ j ≠ i ∧ F j) + ind (F i) = count F :=
    (congrArg (_ + ·) (count_at F i).symm).trans
      (sum_add_distrib.symm.trans (sum_congr rfl fun j _ ↦ part j))
  (Nat.add_sub_cancel _ _).symm.trans (congrArg (· - ind (F i)) total)

def arm (thick : Prop) (c : ℕ) (b : Prop) : ℕ :=
  if thick then c - ind b else ind b

theorem count_arm (t : Prop) (F : Mask I) (i : I) :
    count (fun j ↦ cross t i j ∧ F j) = arm t (count F) (F i) :=
  if h : t then
    (count_congr (fun _ ↦ and_congr (if_pos h).to_iff Iff.rfl)).trans
      ((count_off F i).trans (if_pos h).symm)
  else
    (count_congr (fun _ ↦ and_congr (if_neg h).to_iff Iff.rfl)).trans
      ((count_at F i).trans (if_neg h).symm)

theorem count_false (F : Mask I) : count (fun j ↦ False ∧ F j) = 0 :=
  count_zero.mpr (fun _ h ↦ h.1)

theorem count_true (F : Mask I) : count (fun j ↦ True ∧ F j) = count F :=
  count_congr (fun _ ↦ and_iff_right trivial)

theorem foot_nbr (t : Prop) (G : Graph A) (f : I → Bits) (B : Mask A) (i : I) :
    nbr (spider t G) (wrap f B) (.inl i) = arm t (clique f) (f i).2 :=
  (count_three (fun v ↦ spider t G (.inl i) v ∧ wrap f B v)).trans
    ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (count_false (fun j ↦ (f j).1))
      (count_arm t (fun j ↦ (f j).2) i)) (count_false B)).trans (Nat.zero_add _))

theorem clique_nbr (t : Prop) (G : Graph A) (f : I → Bits) (B : Mask A) (i : I) :
    nbr (spider t G) (wrap f B) (.inr (.inl i)) =
      arm t (feet f) (f i).1 + (clique f - ind (f i).2) + count B :=
  (count_three (fun v ↦ spider t G (.inr (.inl i)) v ∧ wrap f B v)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (count_arm t (fun j ↦ (f j).1) i)
      (count_off (fun j ↦ (f j).2) i)) (count_true B))

theorem head_nbr (t : Prop) (G : Graph A) (f : I → Bits) (B : Mask A) (x : A) :
    nbr (spider t G) (wrap f B) (.inr (.inr x)) = nbr G B x + clique f :=
  (count_three (fun v ↦ spider t G (.inr (.inr x)) v ∧ wrap f B v)).trans
    ((congrArg (· + nbr G B x) ((congrArg₂ (· + ·) (count_false (fun j ↦ (f j).1))
      (count_true (fun j ↦ (f j).2))).trans (Nat.zero_add _))).trans (Nat.add_comm _ _))

end Placement
