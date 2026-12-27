import Cost

/-!
# Fixed-width streaming and an explicit head scan
Any enumeration with the right members suffices. The accumulator for each
class is a single optional integer. No list of matrices is needed at runtime.
-/
noncomputable section
open Classical Finset
namespace Placement

theorem min_assoc_val (a b c : Val) :
    lower (lower a b) c = lower a (lower b c) :=
  val_identical fun k ↦ (lower_iff _ _ k).trans
    ((or_congr (lower_iff _ _ _) Iff.rfl).trans
      (or_assoc.trans ((or_congr Iff.rfl (lower_iff _ _ _).symm).trans
        (lower_iff _ _ _).symm)))

variable {J : Type}

def streamMin (f : J → Val) (a : Val) (xs : List J) : Val :=
  xs.foldl (fun v j ↦ lower v (f j)) a

theorem stream_invariant (f : J → Val) (a : Val) (xs : List J) :
    streamMin f a xs = lower a (bestOf f xs) :=
  match xs with
  | [] => match a with
    | none => rfl
    | some _ => rfl
  | x :: rest =>
    (stream_invariant f (lower a (f x)) rest).trans (min_assoc_val a _ _)

theorem stream_equiv (f : J → Val) (xs ys : List J)
    (ok : ∀ j, j ∈ xs ↔ j ∈ ys) :
    streamMin f none xs = bestOf f ys :=
  (stream_invariant f none xs).trans (val_identical fun k ↦
    (bestOf_iff f k xs).trans ((exists_congr fun j ↦ and_congr (ok j) Iff.rfl).trans
      (bestOf_iff f k ys).symm))

abbrev Offer := (Cell → ℕ) × ℕ

theorem stream_sweep (t : Prop) {p : ℕ} (m : ℕ) (u : Prop) (w : Row)
    {n : Bits → ℕ} (h : n ∈ colors p) (c : ℕ) (xs : List Offer)
    (ok : ∀ M z, (M,z) ∈ xs ↔ rowSum M = n ∧ z ≤ 2) :
    streamMin (fun a ↦ quoteVal t m u w c a.1 a.2) none xs = sweep t p m u w n c :=
  stream_equiv _ _ _ (fun (M,z) ↦ (ok M z).trans (offer_mem h M z).symm)

theorem fill_injective {p : ℕ} (m : ℕ) : Function.Injective (fill (n := p) m) :=
  fun a b h ↦
    have va := (fill_values m a).2
    have vb := (fill_values m b).2
    Prod.ext (Fin.ext (va.1.symm.trans ((congrFun h (True,False)).trans vb.1)))
      (Prod.ext (Fin.ext (va.2.1.symm.trans ((congrFun h (False,True)).trans vb.2.1)))
        (Fin.ext (va.2.2.symm.trans ((congrFun h (False,False)).trans vb.2.2))))

theorem makeGrid_injective {p : ℕ} (n : Bits → ℕ) :
    Function.Injective (makeGrid (p := p) n) :=
  fun _ _ h ↦ funext fun a ↦ fill_injective (n a) (funext fun b ↦ congrFun h (a,b))

variable {A : Type} [Fintype A]

def gaps (G : Graph A) (i : A) : Finset A :=
  univ.filter fun j ↦ j ≠ i ∧ ¬G j i

def centers (G : Graph A) : Finset A :=
  univ.filter fun i ↦ gaps G i = ∅

theorem scan_head (G : Graph A) : (centers G).Nonempty ↔ universal G :=
  ⟨fun ⟨i,hi⟩ ↦ ⟨i,fun j hj ↦ byContradiction fun no ↦
      have bad : j ∈ gaps G i := mem_filter.mpr ⟨mem_univ _,hj,no⟩
      notMem_empty j (((mem_filter.mp hi).2 : gaps G i = ∅) ▸ bad)⟩,
    fun ⟨i,hi⟩ ↦ ⟨i,mem_filter.mpr ⟨mem_univ _,eq_empty_iff_forall_notMem.mpr
      (fun j h ↦ (mem_filter.mp h).2.2 (hi j (mem_filter.mp h).2.1))⟩⟩⟩

theorem scan_pairs (A : Type) [Fintype A] :
    ((univ : Finset A) ×ˢ (univ : Finset A)).card = (Fintype.card A)^2 :=
  (card_product _ _).trans ((congrArg₂ (· * ·) card_univ card_univ).trans (pow_two _).symm)

end Placement
