import Program

/-!
# The join formula, expressed directly in factor parameters
For each output size the three strict inequalities are necessary and sufficient.
They quantify over the present multi-vertex minima only.
-/
noncomputable section
open Classical Finset
namespace Placement

def goodPair (a b : Row) (k : ℕ) : Prop :=
  k < a.d + b.d ∧
  (∀ i, a.many = some i → k < i + b.d) ∧
  (∀ j, b.many = some j → k < a.d + j)

theorem join_filter (a b : Row) (k : ℕ) :
    (Row.join a b).read.safe k ↔ goodPair a b k :=
  have cheap : valLE (Row.join a b).many k ↔
      a.d+b.d ≤ k ∨ (∃ i, valLE a.many i ∧ i+b.d ≤ k) ∨
        (∃ j, valLE b.many j ∧ a.d+j ≤ k) :=
    (lower_iff _ _ _).trans (or_congr some_val
      ((lower_iff _ _ _).trans (or_congr (add_right _ _ _) (add_left _ _ _))))
  (row_safe _ k).symm.trans
    ⟨fun h ↦
       ⟨Nat.lt_of_not_ge fun q ↦ h.2 (cheap.mpr (Or.inl q)),
        fun i e ↦ Nat.lt_of_not_ge fun q ↦
          h.2 (cheap.mpr (Or.inr (Or.inl ⟨i,⟨i,e,le_rfl⟩,q⟩))),
        fun j e ↦ Nat.lt_of_not_ge fun q ↦
          h.2 (cheap.mpr (Or.inr (Or.inr ⟨j,⟨j,e,le_rfl⟩,q⟩)))⟩,
     fun h ↦ ⟨no_val,fun v ↦ (cheap.mp v).elim (Nat.not_le_of_lt h.1)
        fun q ↦ q.elim
          (fun ⟨_,⟨i,e,l⟩,le⟩ ↦ (Nat.not_le_of_lt (h.2.1 i e))
            ((Nat.add_le_add_right l _).trans le))
          (fun ⟨_,⟨j,e,l⟩,le⟩ ↦ (Nat.not_le_of_lt (h.2.2 j e))
            ((Nat.add_le_add_left l _).trans le))⟩⟩

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {G : Graph A} {H : Graph B}

theorem factor_formula (g : Simple G) (h : Simple H) (L : Book G) (R : Book H) (k d : ℕ) :
    (∃ D, Robust (glue True G H) D k ∧ count D = d) ↔
    ∃ a ∈ L.keys, ∃ b ∈ R.keys, a.d + b.d = d ∧ goodPair a b k :=
  let T := joinBooks L R
  have valid := simple_glue g h True
  have member : ∀ r, r ∈ T.keys ↔
      ∃ x ∈ L.keys ×ˢ R.keys, Row.join x.1 x.2 = r :=
    fun _ ↦ mem_image
  ⟨fun ⟨_D,ok,size⟩ ↦
      (offered valid T ok).elim fun r hr ↦
        have f := mem_filter.mp hr.1
        ((member r).mp f.1).elim fun x hx ↦
          have a := mem_product.mp hx.1
          ⟨x.1,a.1,x.2,a.2,(congrArg Row.d hx.2).trans (hr.2.trans size),
            (join_filter _ _ k).mp
              ((congrArg (fun w ↦ w.read.safe k) hx.2).mpr ((row_safe _ k).mp f.2))⟩,
    fun ⟨a,ha,b,hb,e,p⟩ ↦
      have hit := T.sound _ ((member _).mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
      ⟨T.back (Row.join a b),(safe_iff valid _ _).mp
        ((congrArg (fun w ↦ w.safe k) hit).mp ((join_filter _ _ _).mpr p)),
        (congrArg Stat.d hit).symm.trans e⟩⟩

end Placement
