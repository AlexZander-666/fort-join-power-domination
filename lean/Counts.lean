import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
/-!
# Finite counts and refinements
Predicates model vertex sets. A support predicate and a cardinality are kept separate.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def ind (p : Prop) : ℕ := if p then 1 else 0

def count (p : A → Prop) : ℕ := ∑ x, ind (p x)

theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h

theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := if_neg h

theorem count_card (p : A → Prop) : count p = (univ.filter p).card :=
  (card_filter p univ).symm

theorem count_subtype (p : A → Prop) [Fintype (Subtype p)] : count p = Fintype.card {x // p x} :=
  (count_card p).trans (Fintype.card_subtype p).symm

theorem count_le (p : A → Prop) : count p ≤ Fintype.card A :=
  (count_card p).le.trans (card_filter_le univ p)

theorem count_zero {p : A → Prop} : count p = 0 ↔ ∀ x, ¬p x := by
  simp only [count_card, card_filter_eq_zero_iff, mem_univ, forall_const]

theorem count_pos {p : A → Prop} : 0 < count p ↔ ∃ x, p x := by
  simp [Nat.pos_iff_ne_zero, count_zero]

theorem count_one {p : A → Prop} : count p = 1 ↔ ∃ a, ∀ x, p x ↔ x = a :=
  (count_card p ▸ (card_eq_one (s := univ.filter p))).trans
    (exists_congr fun _a ↦
      ⟨fun eq x ↦ ⟨fun h ↦ mem_singleton.mp (eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩),
        fun h ↦ (mem_filter.mp (eq.symm ▸ mem_singleton.mpr h)).2⟩,
       fun h ↦ Finset.ext fun x ↦ mem_filter.trans
         ((and_iff_right (mem_univ x)).trans ((h x).trans mem_singleton.symm))⟩)

theorem count_full : count (fun _ : A ↦ True) = Fintype.card A := by
  simp [count_card]

theorem count_empty : count (fun _ : A ↦ False) = 0 :=
  count_zero.mpr fun _ h ↦ h

theorem count_sum (p : A ⊕ B → Prop) :
    count p = count (fun a ↦ p (.inl a)) + count (fun b ↦ p (.inr b)) :=
  Fintype.sum_sum_type (fun x ↦ ind (p x))

theorem count_congr {p q : A → Prop} (h : ∀ x, p x ↔ q x) : count p = count q :=
  congrArg count (funext fun x ↦ propext (h x))

theorem count_mono {p q : A → Prop} (h : ∀ x, p x → q x) : count p ≤ count q :=
  (count_card p).le.trans ((card_le_card
    (show univ.filter p ⊆ univ.filter q from fun x hx ↦
      mem_filter.mpr ⟨mem_univ x, h x (mem_filter.mp hx).2⟩)).trans (count_card q).ge)

theorem count_strict {p q : A → Prop} (h : ∀ x, p x → q x)
    {a : A} (ha : q a) (hb : ¬ p a) : count p < count q :=
  lt_of_eq_of_lt (count_card p) (lt_of_lt_of_eq (card_lt_card (s := univ.filter p) (t := univ.filter q)
    ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ x, h x (mem_filter.mp hx).2⟩,
     fun sub ↦ hb (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ a,ha⟩))).2⟩)
        (count_card q).symm)

theorem count_inter (p q : A → Prop) :
    count (fun x ↦ p x ∧ q x) = count (fun x : Subtype p ↦ q x) :=
  (count_subtype _).trans ((Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter p q).symm).trans (count_subtype _).symm)

def hist (d : A → B) (b : B) : ℕ := count fun i ↦ d i = b

def weigh (m : B → ℕ) (f : B → ℕ) : ℕ := ∑ b, m b * f b

theorem hist_mass (d : A → B) : ∑ b, hist d b = Fintype.card A :=
  (sum_congr rfl fun b _ ↦ count_subtype (fun i ↦ d i = b)).trans
    (Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv d)))

omit [Fintype B] in
theorem hist_pos {d : A → B} {b : B} : 0 < hist d b ↔ ∃ i, d i = b :=
  count_pos

omit [Fintype B] in
theorem hist_range {d : A → B} {P : B → Prop} :
    (∀ b, 0 < hist d b → P b) ↔ ∀ i, P (d i) :=
  ⟨fun h i ↦ h _ (hist_pos.mpr ⟨i,rfl⟩),
   fun h _b hb ↦ (hist_pos.mp hb).elim fun i hi ↦ hi ▸ h i⟩

theorem hist_weigh (d : A → B) (f : B → ℕ) :
    weigh (hist d) f = ∑ i, f (d i) :=
  (sum_congr rfl fun b _ ↦
    calc
      hist d b * f b = ∑ _ : {x // d x = b}, f b := by
        simp [hist, count_subtype]
      _ = ∑ i : {x // d x = b}, f (d i) :=
        sum_congr rfl fun i _ ↦ congrArg f i.property.symm).trans
    (Fintype.sum_fiberwise d (fun i ↦ f (d i)))

theorem hist_realize (m : B → ℕ) (h : ∑ b, m b = Fintype.card A) :
    ∃ d : A → B, hist d = m :=
  let e : A ≃ Σ b, Fin (m b) := Fintype.equivOfCardEq
    (h.symm.trans ((sum_congr rfl fun i _ ↦ (Fintype.card_fin (m i)).symm).trans
      Fintype.card_sigma.symm))
  ⟨fun x ↦ (e x).1, funext fun b ↦
    calc
      hist (fun x ↦ (e x).1) b = ∑ z : Σ j, Fin (m j), ind (z.1 = b) :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ j, ∑ _ : Fin (m j), ind (j = b) := Fintype.sum_sigma _
      _ = m b := by simp [ind]⟩

def rowSum (M : B × C → ℕ) (b : B) : ℕ := ∑ c, M (b,c)

omit [Fintype B] [Fintype C] in
theorem hist_cell (d : A → B) (f : A → C) (b : B) (c : C) :
    hist (fun i ↦ (d i, f i)) (b,c) = hist (fun i : {i // d i = b} ↦ f i) c :=
  (count_congr (fun i ↦ Prod.mk.injEq (d i) (f i) b c |>.to_iff)).trans
    (count_inter (fun i ↦ d i = b) (fun i ↦ f i = c))

omit [Fintype B] in
theorem hist_rows (d : A → B) (f : A → C) :
    rowSum (hist (fun i ↦ (d i, f i))) = hist d :=
  funext fun b ↦
    (sum_congr rfl fun c _ ↦ hist_cell d f b c).trans
      ((hist_mass (fun i : {i // d i = b} ↦ f i)).trans
        (count_subtype (fun i ↦ d i = b)).symm)

omit [Fintype A] [Fintype B] [Fintype C] in
theorem on_row (d : A → B) (g : ∀ b, {i // d i = b} → C) (b : B) :
    (fun i : {i // d i = b} ↦ g (d i) ⟨i.val,rfl⟩) = g b :=
  funext fun ⟨_i,hi⟩ ↦ match b, hi with
    | _, rfl => rfl

omit [Fintype B] in
theorem hist_refine (d : A → B) (M : B × C → ℕ) (h : rowSum M = hist d) :
    ∃ f : A → C, hist (fun i ↦ (d i, f i)) = M :=
  let hs := fun b ↦ hist_realize (fun c ↦ M (b,c))
    ((congrFun h b).trans (count_subtype (fun i ↦ d i = b)))
  let g := fun b ↦ Classical.choose (hs b)
  let f := fun i ↦ g (d i) ⟨i,rfl⟩
  ⟨f, funext fun (b,c) ↦ (hist_cell d f b c).trans
    (congrFun ((congrArg hist (on_row d g b)).trans (Classical.choose_spec (hs b))) c)⟩

end Placement
