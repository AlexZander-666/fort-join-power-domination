import Parts

/-!
# Exact transitions for complete join and disjoint union
An existential amount bounded by k is a test of a stored minimum, not a new placement.
-/
noncomputable section
open Classical Finset
namespace Placement

def jStat (l r : Stat) : Stat :=
  ⟨l.d + r.d, fun c k ↦ c = 2 ∧
    (l.d + r.d ≤ k ∨ (∃ i, l.q 2 i ∧ i + r.d ≤ k) ∨ (∃ i, r.q 2 i ∧ l.d + i ≤ k))⟩

def uStat (l r : Stat) : Stat :=
  ⟨l.d + r.d, fun c k ↦ l.q c k ∨ r.q c k ∨
    (c = 2 ∧ ∃ i j, l.q 1 i ∧ r.q 1 j ∧ i + j ≤ k)⟩

variable {A B : Type} [Fintype A] [Fintype B]
variable {G : Graph A} {H : Graph B} {X D : Mask A} {Y E : Mask B} {k c : ℕ}

theorem big_if_other_empty [Nonempty B] (p : 0 < count X + count Y)
    (h : extOK H Y (count X)) (y : count Y = 0) : 2 ≤ count X :=
  have no : count X ≠ 1 := (ext_none H).mp ((zero_mask y) ▸ h)
  by omega

theorem class_left {x y c : ℕ} (eq : min 2 (x+y) = c) (hy : y = 0) :
    min 2 x = c := (congrArg (fun z ↦ min 2 (x+z)) hy).symm.trans eq

theorem class_right {x y c : ℕ} (eq : min 2 (x+y) = c) (hx : x = 0) :
    min 2 y = c :=
  class_left ((congrArg (min 2) (Nat.add_comm y x)).trans eq) hx

theorem unpack {j : Prop} (hf : Fort (glue j G H) (pair X Y))
    (he : min 2 (count (pair X Y)) = c) :
    0 < count X + count Y ∧ min 2 (count X + count Y) = c :=
  ⟨(count_pair X Y) ▸ hf.1, (congrArg (min 2) (count_pair X Y)).symm.trans he⟩

theorem both_big {x y c : ℕ} (hx : 0 < x) (hy : 0 < y) (eq : min 2 (x+y) = c) :
    c = 2 := by omega

section Joins
variable [Nonempty A] [Nonempty B]

theorem join_forward (hf : Fort (glue True G H) (pair X Y))
    (eq : min 2 (count (pair X Y)) = c)
    (le : hit (glue True G H) (pair D E) (pair X Y) ≤ k) :
    (jStat (stat G D) (stat H E)).q c k :=
  have e := unpack hf eq
  have a := join_adm.mp hf.2
  have t := join_hit.ge.trans le
  if z : count Y = 0 then
    have big := big_if_other_empty e.1 a.2 z
    have px : 0 < count X := lt_of_lt_of_le (Nat.zero_lt_succ 1) big
    have amount : hit G D X + count E ≤ k :=
      (congrArg₂ (· + ·) (congrArg (extHit G D X) z) (ext_hit_pos H E Y px)).ge.trans t
    ⟨(class_left e.2 z).symm.trans (min_eq_left big),
      Or.inr (Or.inl ⟨_,⟨X,⟨px, (ext_zero G X).mp (z ▸ a.1)⟩,min_eq_left big,le_rfl⟩,amount⟩)⟩
  else if w : count X = 0 then
    have big := big_if_other_empty (lt_of_lt_of_eq e.1 (Nat.add_comm _ _)) a.1 w
    have py := Nat.pos_of_ne_zero z
    have amount : count D + hit H E Y ≤ k :=
      (congrArg₂ (· + ·) (ext_hit_pos G D X py) (congrArg (extHit H E Y) w)).ge.trans t
    ⟨(class_right e.2 w).symm.trans (min_eq_left big),
      Or.inr (Or.inr ⟨_,⟨Y,⟨py, (ext_zero H Y).mp (w ▸ a.2)⟩,min_eq_left big,le_rfl⟩,amount⟩)⟩
  else
    have px := Nat.pos_of_ne_zero w
    have py := Nat.pos_of_ne_zero z
    ⟨both_big px py e.2,
      Or.inl ((congrArg₂ (· + ·) (ext_hit_pos G D X py) (ext_hit_pos H E Y px)).ge.trans t)⟩

theorem join_total (le : count D + count E ≤ k) :
    (stat (glue True G H) (pair D E)).q 2 k :=
  have size : 2 ≤ count (fullM : Mask (A ⊕ B)) :=
    (Nat.add_le_add (Fintype.card_pos (α := A)) (Fintype.card_pos (α := B))).trans
      (Fintype.card_sum.symm.trans count_full.symm).le
  ⟨fullM,full_fort _,min_eq_left size,(hit_le _ _ _).trans ((count_pair D E).le.trans le)⟩

omit [Nonempty A] [Nonempty B] in
theorem join_left (hf : Fort G X) (hc : min 2 (count X) = 2)
    (h : hit G D X + count E ≤ k) :
    (stat (glue True G H) (pair D E)).q 2 k :=
  have big : 2 ≤ count X := hc ▸ min_le_right 2 (count X)
  have z : count (noneM : Mask B) = 0 := count_empty
  have e : count (pair X (noneM : Mask B)) = count X :=
    (count_pair X noneM).trans (congrArg (count X + ·) z)
  have a : extOK G X (count (noneM : Mask B)) :=
    z.symm ▸ (ext_zero G X).mpr hf.2
  have t := (join_hit (G := G) (H := H) (D := D) (E := E) (X := X) (Y := noneM)).trans
    (congrArg₂ (· + ·) (congrArg (extHit G D X) z) (ext_hit_pos H E noneM hf.1))
  ⟨pair X noneM,⟨lt_of_lt_of_eq hf.1 e.symm,join_adm.mpr ⟨a,ext_large _ _ big⟩⟩,
   (congrArg (min 2) e).trans hc,t.le.trans h⟩

omit [Nonempty A] [Nonempty B] in
theorem join_right (hf : Fort H Y) (hc : min 2 (count Y) = 2)
    (h : count D + hit H E Y ≤ k) :
    (stat (glue True G H) (pair D E)).q 2 k :=
  have big : 2 ≤ count Y := hc ▸ min_le_right 2 (count Y)
  have z : count (noneM : Mask A) = 0 := count_empty
  have e : count (pair (noneM : Mask A) Y) = count Y :=
    (count_pair noneM Y).trans ((congrArg (· + count Y) z).trans (Nat.zero_add _))
  have a : extOK H Y (count (noneM : Mask A)) :=
    z.symm ▸ (ext_zero H Y).mpr hf.2
  have t := (join_hit (G := G) (H := H) (D := D) (E := E) (X := noneM) (Y := Y)).trans
    (congrArg₂ (· + ·) (ext_hit_pos G D noneM hf.1) (congrArg (extHit H E Y) z))
  ⟨pair noneM Y,⟨lt_of_lt_of_eq hf.1 e.symm,join_adm.mpr ⟨ext_large _ _ big,a⟩⟩,
   (congrArg (min 2) e).trans hc,t.le.trans h⟩

theorem join_stat (G : Graph A) (H : Graph B) (D : Mask A) (E : Mask B) :
    stat (glue True G H) (pair D E) = jStat (stat G D) (stat H E) :=
  Stat.eq_of (count_pair D E) fun _c k ↦
    ⟨fun ⟨F,hf,eq,le⟩ ↦ (split_mask F).elim fun X hh ↦ hh.elim fun Y he ↦
       join_forward (X := X) (Y := Y) (he.symm ▸ hf) (he.symm ▸ eq) (he.symm ▸ le),
     fun ⟨hc,h⟩ ↦ hc.symm ▸
       (show (stat (glue True G H) (pair D E)).q 2 k from
        h.elim join_total fun both ↦ both.elim
          (fun ⟨_,⟨_,hf,he,upper⟩,bound⟩ ↦
            join_left hf he ((Nat.add_le_add_right upper _).trans bound))
          (fun ⟨_,⟨_,hf,he,upper⟩,bound⟩ ↦
            join_right hf he ((Nat.add_le_add_left upper _).trans bound)))⟩

end Joins

theorem union_forward (hf : Fort (glue False G H) (pair X Y))
    (eq : min 2 (count (pair X Y)) = c)
    (le : hit (glue False G H) (pair D E) (pair X Y) ≤ k) :
    (uStat (stat G D) (stat H E)).q c k :=
  have e := unpack hf eq
  have a := union_adm.mp hf.2
  have t := union_hit.ge.trans le
  have l := (Nat.le_add_right _ _).trans t
  have r := (Nat.le_add_left _ _).trans t
  if z : count Y = 0 then
    have px : 0 < count X := lt_of_lt_of_eq e.1 (congrArg (count X + ·) z)
    Or.inl ⟨X,⟨px,a.1⟩,class_left e.2 z,l⟩
  else if w : count X = 0 then
    Or.inr (Or.inl ⟨Y,⟨Nat.pos_of_ne_zero z,a.2⟩,class_right e.2 w,r⟩)
  else
    have fx : Fort G X := ⟨Nat.pos_of_ne_zero w,a.1⟩
    have fy : Fort H Y := ⟨Nat.pos_of_ne_zero z,a.2⟩
    have hc := both_big fx.1 fy.1 e.2
    (class_cases fx).elim
      (fun xs ↦ (class_cases fy).elim
        (fun ys ↦ Or.inr (Or.inr ⟨hc,_,_,⟨X,fx,xs,le_rfl⟩,⟨Y,fy,ys,le_rfl⟩,t⟩))
        (fun ym ↦ Or.inr (Or.inl ⟨Y,fy,ym.trans hc.symm,r⟩)))
      (fun xm ↦ Or.inl ⟨X,fx,xm.trans hc.symm,l⟩)

theorem union_pair (a : Adm G X) (b : Adm H Y) (p : 0 < count X + count Y)
    (e : min 2 (count X + count Y) = c) (le : hit G D X + hit H E Y ≤ k) :
    (stat (glue False G H) (pair D E)).q c k :=
  ⟨pair X Y,⟨lt_of_lt_of_eq p (count_pair X Y).symm,union_adm.mpr ⟨a,b⟩⟩,
    (congrArg (min 2) (count_pair X Y)).trans e,union_hit.le.trans le⟩

theorem union_left (h : (stat G D).q c k) : (stat (glue False G H) (pair D E)).q c k :=
  h.elim fun X t ↦
    have e : count X + count (noneM : Mask B) = count X := congrArg (count X + ·) count_empty
    union_pair t.1.2 (adm_none H) (lt_of_lt_of_eq t.1.1 e.symm)
      ((congrArg (min 2) e).trans t.2.1)
      ((congrArg (hit G D X + ·) (hit_none H E)).le.trans t.2.2)

theorem union_right (h : (stat H E).q c k) : (stat (glue False G H) (pair D E)).q c k :=
  h.elim fun Y t ↦
    have e : count (noneM : Mask A) + count Y = count Y :=
      (congrArg (· + count Y) count_empty).trans (Nat.zero_add _)
    union_pair (adm_none G) t.1.2 (lt_of_lt_of_eq t.1.1 e.symm)
      ((congrArg (min 2) e).trans t.2.1)
      (((congrArg (· + hit H E Y) (hit_none G D)).trans (Nat.zero_add _)).le.trans t.2.2)

theorem union_stat (G : Graph A) (H : Graph B) (D : Mask A) (E : Mask B) :
    stat (glue False G H) (pair D E) = uStat (stat G D) (stat H E) :=
  Stat.eq_of (count_pair D E) fun _ _ ↦
    ⟨fun ⟨F,hf,eq,le⟩ ↦ (split_mask F).elim fun X hh ↦ hh.elim fun Y he ↦
       union_forward (X := X) (Y := Y) (he.symm ▸ hf) (he.symm ▸ eq) (he.symm ▸ le),
     fun h ↦ h.elim union_left fun either ↦ either.elim union_right
       fun ⟨hc,_,_,⟨_,fx,_,i⟩,⟨_,fy,_,j⟩,le⟩ ↦
         have p := Nat.add_le_add fx.1 fy.1
         union_pair fx.2 fy.2 (lt_of_lt_of_le (Nat.zero_lt_succ 1) p)
           ((min_eq_left p).trans hc.symm) ((Nat.add_le_add i j).trans le)⟩

end Placement
