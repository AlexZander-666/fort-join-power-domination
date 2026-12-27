import Profile

/-!
# Neighbors supplied from outside a module
Each outside fort vertex in the adjacent part gives one neighbor to every vertex here.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A B : Type}

def noneM : Mask A := fun _ ↦ False
def fullM : Mask A := fun _ ↦ True

def pair (X : Mask A) (Y : Mask B) : Mask (A ⊕ B) := Sum.elim X Y

theorem split_mask (F : Mask (A ⊕ B)) :
    ∃ X Y, pair X Y = F :=
  ⟨fun i ↦ F (.inl i), fun i ↦ F (.inr i), funext fun x ↦
    match x with
    | .inl _ => rfl
    | .inr _ => rfl⟩

def glue (j : Prop) (G : Graph A) (H : Graph B) : Graph (A ⊕ B)
  | .inl a, .inl b => G a b
  | .inr a, .inr b => H a b
  | _, _ => j

theorem simple_glue {G : Graph A} {H : Graph B}
    (g : Simple G) (h : Simple H) (j : Prop) : Simple (glue j G H) :=
  ⟨fun x ↦ match x with
    | .inl i => g.1 i
    | .inr i => h.1 i,
   fun x y ↦ match x,y with
    | .inl a,.inl b => g.2 a b
    | .inr a,.inr b => h.2 a b
    | .inl _,.inr _ => id
    | .inr _,.inl _ => id⟩

variable [Fintype A] [Fintype B]
variable {G : Graph A} {H : Graph B} {X D : Mask A} {Y E : Mask B}

def extOK (G : Graph A) (X : Mask A) (y : ℕ) : Prop :=
  ∀ i, ¬ X i → nbr G X i + y ≠ 1

def extHit (G : Graph A) (D X : Mask A) (y : ℕ) : ℕ :=
  count fun i ↦ D i ∧ (X i ∨ 0 < nbr G X i + y)

theorem ext_zero (G : Graph A) (X : Mask A) : extOK G X 0 ↔ Adm G X := Iff.rfl

theorem ext_hit_zero (G : Graph A) (D X : Mask A) : extHit G D X 0 = hit G D X := rfl

theorem ext_hit_pos (G : Graph A) (D X : Mask A) {y : ℕ} (hy : 0 < y) :
    extHit G D X y = count D :=
  count_congr fun x ↦ and_iff_left (Or.inr (Nat.add_pos_right (nbr G X x) hy))

theorem ext_large (G : Graph A) (X : Mask A) {y : ℕ} (hy : 2 ≤ y) : extOK G X y :=
  fun i _ ↦ Nat.ne_of_gt (lt_of_lt_of_le hy (Nat.le_add_left _ (nbr G X i)))

theorem nbr_none (G : Graph A) (x : A) : nbr G noneM x = 0 :=
  count_zero.mpr fun _ h ↦ h.2

theorem adm_none (G : Graph A) : Adm G noneM :=
  fun i _ h ↦ Nat.zero_ne_one ((nbr_none G i).symm.trans h)

theorem hit_none (G : Graph A) (D : Mask A) : hit G D noneM = 0 :=
  count_zero.mpr fun i h ↦ h.2.elim id (fun hp ↦ Nat.not_lt_of_ge (nbr_none G i).le hp)

theorem zero_mask (h : count X = 0) : X = noneM :=
  funext fun x ↦ propext (iff_false_intro (count_zero.mp h x))

theorem count_pair (X : Mask A) (Y : Mask B) :
    count (pair X Y) = count X + count Y := count_sum _

def give (j : Prop) (Y : Mask B) : ℕ := if j then count Y else 0

theorem count_give (j : Prop) (Y : Mask B) :
    count (fun y ↦ j ∧ Y y) = give j Y :=
  if h : j then (count_congr (fun _ ↦ and_iff_right h)).trans (if_pos h).symm
  else (count_zero.mpr fun _ a ↦ h a.1).trans (if_neg h).symm

theorem left_nbr (j : Prop) (G : Graph A) (H : Graph B) (X : Mask A) (Y : Mask B) (x : A) :
    nbr (glue j G H) (pair X Y) (.inl x) = nbr G X x + give j Y :=
  (count_sum (fun y ↦ glue j G H (.inl x) y ∧ pair X Y y)).trans
    (congrArg (nbr G X x + ·) (count_give j Y))

theorem right_nbr (j : Prop) (G : Graph A) (H : Graph B) (X : Mask A) (Y : Mask B) (x : B) :
    nbr (glue j G H) (pair X Y) (.inr x) = nbr H Y x + give j X :=
  (count_sum (fun y ↦ glue j G H (.inr x) y ∧ pair X Y y)).trans
    ((congrArg (· + nbr H Y x) (count_give j X)).trans (Nat.add_comm _ _))

theorem glue_adm (j : Prop) (G : Graph A) (H : Graph B) (X : Mask A) (Y : Mask B) :
    Adm (glue j G H) (pair X Y) ↔ extOK G X (give j Y) ∧ extOK H Y (give j X) :=
  ⟨fun h ↦ ⟨fun i hi ↦ (left_nbr j G H X Y i) ▸ h (.inl i) hi,
              fun i hi ↦ (right_nbr j G H X Y i) ▸ h (.inr i) hi⟩,
   fun h u ↦ match u with
    | .inl i => fun hi ↦ (left_nbr j G H X Y i).symm ▸ h.1 i hi
    | .inr i => fun hi ↦ (right_nbr j G H X Y i).symm ▸ h.2 i hi⟩

theorem glue_hit (j : Prop) (G : Graph A) (H : Graph B)
    (D X : Mask A) (E Y : Mask B) :
    hit (glue j G H) (pair D E) (pair X Y) =
      extHit G D X (give j Y) + extHit H E Y (give j X) :=
  (count_sum (fun i ↦ pair D E i ∧ touch (glue j G H) (pair X Y) i)).trans
    (congrArg₂ (· + ·)
      (count_congr fun i ↦ and_congr Iff.rfl (or_congr Iff.rfl
        (congrArg (0 < ·) (left_nbr j G H X Y i)).to_iff))
      (count_congr fun i ↦ and_congr Iff.rfl (or_congr Iff.rfl
        (congrArg (0 < ·) (right_nbr j G H X Y i)).to_iff)))

theorem give_yes (X : Mask A) : give True X = count X := if_pos trivial
theorem give_no (X : Mask A) : give False X = 0 := if_neg id

theorem ext_none [Nonempty A] (G : Graph A) {y : ℕ} :
    extOK G noneM y ↔ y ≠ 1 := by
  simp [extOK, noneM, nbr, count, ind]

theorem join_adm :
    Adm (glue True G H) (pair X Y) ↔ extOK G X (count Y) ∧ extOK H Y (count X) :=
  (glue_adm True G H X Y).trans
    (and_congr (congrArg (extOK G X) (give_yes Y)).to_iff
      (congrArg (extOK H Y) (give_yes X)).to_iff)

theorem join_hit :
    hit (glue True G H) (pair D E) (pair X Y) =
      extHit G D X (count Y) + extHit H E Y (count X) :=
  (glue_hit True G H D X E Y).trans
    (congrArg₂ (· + ·) (congrArg (extHit G D X) (give_yes Y))
      (congrArg (extHit H E Y) (give_yes X)))

theorem union_adm :
    Adm (glue False G H) (pair X Y) ↔ Adm G X ∧ Adm H Y :=
  (glue_adm False G H X Y).trans
    (and_congr (congrArg (extOK G X) (give_no Y)).to_iff
      (congrArg (extOK H Y) (give_no X)).to_iff)

theorem union_hit :
    hit (glue False G H) (pair D E) (pair X Y) = hit G D X + hit H E Y :=
  (glue_hit False G H D X E Y).trans
    (congrArg₂ (· + ·) (congrArg (extHit G D X) (give_no Y))
      (congrArg (extHit H E Y) (give_no X)))

end Placement
