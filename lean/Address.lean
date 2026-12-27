import Stream

/-!
# Direct addresses for the stored joint rows
Zero encodes absence in a cost coordinate. Finite zero has code one.
-/
noncomputable section
namespace Placement

def field : Val → ℕ
  | none => 0
  | some i => i+1

theorem field_injective : Function.Injective field :=
  fun a b e ↦ match a,b with
    | none,none => rfl
    | some _,none => nomatch e
    | none,some _ => nomatch e
    | some _,some _ => congrArg some (Nat.succ.inj e)

theorem field_bound {m : ℕ} {v : Val} (h : Fits m v) : field v < m+2 :=
  match v with
    | none => Nat.zero_lt_succ _
    | some i => Nat.succ_lt_succ (Nat.lt_succ_of_le (h i rfl))

theorem group_lt {i j m r : ℕ} (hi : i < r) (hj : j < m) :
    i*m + j < r*m :=
  lt_of_lt_of_le (Nat.add_lt_add_left hj (i*m))
    ((Nat.succ_mul i m).ge.trans (Nat.mul_le_mul_right _ hi))

theorem no_alias {i j u v m : ℕ} (hj : j < m) (hv : v < m)
    (h : i*m+j = u*m+v) : i = u ∧ j = v :=
  have a : ¬ i < u := fun lt ↦
    Nat.not_lt_of_ge ((Nat.le_add_right _ _).trans h.ge) (group_lt lt hj)
  have b : ¬ u < i := fun lt ↦
    Nat.not_lt_of_ge ((Nat.le_add_right _ _).trans h.le) (group_lt lt hv)
  have e := Nat.le_antisymm (Nat.le_of_not_gt b) (Nat.le_of_not_gt a)
  ⟨e,Nat.add_left_cancel ((congrArg (fun x ↦ x*m+j) e).symm.trans h)⟩

def address (n : ℕ) (r : Row) :=
  (r.d * 3 + field r.one) * (n+2) + field r.many

variable {A : Type} [Fintype A] {G : Graph A}

theorem row_widths (T : Book G) {r : Row} (h : r ∈ T.keys) :
    r.d < Fintype.card A+1 ∧ field r.one < 3 ∧ field r.many < Fintype.card A+2 :=
  have f := stored_bounds T r h
  ⟨Nat.lt_succ_of_le f.1,field_bound f.2.1,
    lt_of_lt_of_le (field_bound f.2.2) (Nat.add_le_add_right f.1 _)⟩

theorem slot_available (T : Book G) {r : Row} (h : r ∈ T.keys) :
    address (Fintype.card A) r < (Fintype.card A+1) * (3*(Fintype.card A+2)) :=
  have f := row_widths T h
  lt_of_lt_of_eq (group_lt (group_lt f.1 f.2.1) f.2.2) (Nat.mul_assoc _ _ _)

theorem joint_address (T : Book G) {r s : Row} (hr : r ∈ T.keys) (hs : s ∈ T.keys)
    (eq : address (Fintype.card A) r = address (Fintype.card A) s) : r = s :=
  have a := row_widths T hr
  have b := row_widths T hs
  have e := no_alias a.2.2 b.2.2 eq
  have l := no_alias a.2.1 b.2.1 e.1
  have v := field_injective l.2
  have w := field_injective e.2
  match r,s,l.1,v,w with
  | ⟨_,_,_⟩,⟨_,_,_⟩,rfl,rfl,rfl => rfl

end Placement
