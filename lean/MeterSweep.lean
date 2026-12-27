import Trace

/-!
# A counted spider sweep
The iterator uses twelve nested finite counters, three per row. Its only mutable
data are two optional minima and a visit counter. Lists of offers and sums over
raw tuples occur in specifications and proofs only. Each tuple costs one inspection.
Only a tuple passing all row checks incurs the two updates for each head class z.
-/
noncomputable section
open Classical Finset
namespace Placement

/-- A state fold with laws for additive charges and existential observations. -/
structure SweepLoop (A : Type) [Fintype A] where
  run : {S : Type} → (S → A → S) → S → S
  charge : ∀ {S : Type} (step : S → A → S) (v : S → ℕ) (cost : A → ℕ),
    (∀ s a, v (step s a) = v s + cost a) →
    ∀ s, v (run step s) = v s + ∑ a, cost a
  hit : ∀ {S : Type} (step : S → A → S) (v : S → Prop) (ok : A → Prop),
    (∀ s a, v (step s a) ↔ v s ∨ ok a) →
    ∀ s, v (run step s) ↔ v s ∨ ∃ a, ok a

theorem sweep_sum_succ {n : ℕ} (f : Fin (n+1) → ℕ) :
    ∑ i, f i = f 0 + ∑ i : Fin n, f i.succ := by
  let e := finSuccEquiv n
  rw [Fintype.sum_equiv e f (fun j ↦ f (e.symm j)) (fun i ↦ by simp)]
  rw [Fintype.sum_option]
  simp [e]

/-- A single bounded counter, with no array of indices. -/
def sweepCounter (n : ℕ) : SweepLoop (Fin n) where
  run := Fin.foldl n
  charge := by
    intro S step v cost h s
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [Fin.foldl_succ, ih (fun x i ↦ step x i.succ) (fun i ↦ cost i.succ)
        (fun x i ↦ h x i.succ), h, Nat.add_assoc, sweep_sum_succ cost]
  hit := by
    intro S step v ok h s
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [Fin.foldl_succ, ih (fun x i ↦ step x i.succ) (fun i ↦ ok i.succ)
        (fun x i ↦ h x i.succ), h, or_assoc, Fin.exists_fin_succ]

variable {A B : Type} [Fintype A] [Fintype B]

/-- Nest the second loop inside the first one. -/
def SweepLoop.nest (l : SweepLoop A) (r : SweepLoop B) : SweepLoop (A × B) where
  run := fun step ↦ l.run (fun s a ↦ r.run (fun x b ↦ step x (a,b)) s)
  charge := fun step v cost h s ↦
    (l.charge _ v (fun a ↦ ∑ b, cost (a,b))
      (fun x a ↦ r.charge (fun y b ↦ step y (a,b)) v (fun b ↦ cost (a,b))
        (fun y b ↦ h y (a,b)) x) s).trans (congrArg (v s + ·) (Fintype.sum_prod_type cost).symm)
  hit := fun step v ok h s ↦
    (l.hit _ v (fun a ↦ ∃ b, ok (a,b))
      (fun x a ↦ r.hit (fun y b ↦ step y (a,b)) v (fun b ↦ ok (a,b))
        (fun y b ↦ h y (a,b)) x) s).trans (or_congr Iff.rfl Prod.exists.symm)

def SweepLoop.rename (l : SweepLoop A) (e : A ≃ B) : SweepLoop B where
  run := fun step ↦ l.run (fun x i ↦ step x (e i))
  charge := fun step v cost h s ↦
    (l.charge (fun x i ↦ step x (e i)) v (fun i ↦ cost (e i)) (fun x i ↦ h x (e i)) s).trans
      (congrArg (v s + ·) (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)))
  hit := fun step v ok h s ↦
    (l.hit (fun x i ↦ step x (e i)) v (fun i ↦ ok (e i)) (fun x i ↦ h x (e i)) s).trans
      (or_congr Iff.rfl e.exists_congr_right)

def tripleCounter (p : ℕ) : SweepLoop (Three p) :=
  let v := sweepCounter (p+1)
  v.nest (v.nest v)

/-- Four registers indexed in the order TT, TF, FT, FF. -/
def sweepRows (A : Type) : (A × A × A × A) ≃ (Bits → A) where
  toFun := fun q b ↦
    if b.1 then (if b.2 then q.1 else q.2.1)
    else (if b.2 then q.2.2.1 else q.2.2.2)
  invFun := fun f ↦ (f (True,True), f (True,False), f (False,True), f (False,False))
  left_inv := by intro q; simp
  right_inv := by
    intro f
    funext ⟨a,b⟩
    rcases two_truths a with rfl | rfl <;> rcases two_truths b with rfl | rfl <;> simp

def matrixCounter (p : ℕ) : SweepLoop (Bits → Three p) :=
  let r := tripleCounter p
  (r.nest (r.nest (r.nest r))).rename (sweepRows _)

variable {p : ℕ}

def sweepMass (v : Three p) : ℕ := v.1.val + v.2.1.val + v.2.2.val

/-- Test the three free entries before constructing any residual cell. -/
def sweepFits (n : Bits → ℕ) (q : Bits → Three p) : Bool :=
  decide (sweepMass (q (True,True)) ≤ n (True,True) ∧
    sweepMass (q (True,False)) ≤ n (True,False) ∧
    sweepMass (q (False,True)) ≤ n (False,True) ∧
    sweepMass (q (False,False)) ≤ n (False,False))

theorem sweep_row (n : Bits → ℕ) (q : Bits → Three p) (a : Bits) :
    rowSum (makeGrid n q) a = n a ↔ sweepMass (q a) ≤ n a := by
  change (∑ b, fill (n a) (q a) b) = n a ↔ _
  obtain ⟨tt,tf,ft,ff⟩ := fill_values (n a) (q a)
  rw [sumBits, tt, tf, ft, ff, sweepMass]
  omega

theorem sweep_fits_iff (n : Bits → ℕ) (q : Bits → Three p) :
    sweepFits n q = true ↔ rowSum (makeGrid n q) = n := by
  rw [sweepFits, decide_eq_true_eq]
  simp only [← sweep_row]
  exact ⟨fun h ↦ on_bits h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun h ↦ ⟨congrFun h _,congrFun h _,congrFun h _,congrFun h _⟩⟩

/-- This is the accepted subset of the raw counter domain, used only in the proof. -/
def sweepDomain (p : ℕ) (n : Bits → ℕ) : Finset (Bits → Three p) :=
  univ.filter (fun q ↦ sweepFits n q = true)

theorem sweep_image (p : ℕ) (n : Bits → ℕ) :
    (sweepDomain p n).image (makeGrid n) = grids p n := by
  unfold grids sweepDomain
  rw [filter_image]
  congr 1
  ext q
  simp [sweep_fits_iff]

theorem sweep_domain_card (p : ℕ) (n : Bits → ℕ) :
    (sweepDomain p n).card = (grids p n).card :=
  (card_image_of_injective (sweepDomain p n) (makeGrid_injective n)).symm.trans
    (congrArg Finset.card (sweep_image p n))

/-- All and only the original offers are emitted, even for an arbitrary row target. -/
theorem sweep_generator (p : ℕ) (n : Bits → ℕ) (M : Cell → ℕ) (z : ℕ) :
    (M,z) ∈ offers p n ↔
      ∃ q : Bits → Three p, sweepFits n q = true ∧ makeGrid n q = M ∧ z < 3 := by
  rw [offers, Finset.mem_toList, mem_product, ← sweep_image, mem_image, mem_range]
  constructor
  · rintro ⟨⟨q,hq,e⟩,hz⟩
    exact ⟨q,(mem_filter.mp hq).2,e,hz⟩
  · rintro ⟨q,hq,e,hz⟩
    exact ⟨⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩,e⟩,hz⟩

theorem sweep_offer_count (p : ℕ) (n : Bits → ℕ) :
    (offers p n).length = (sweepDomain p n).card * 3 := by
  rw [offers, length_toList, card_product, card_range, sweep_domain_card]

/-- The state between inspections. The counter measures grouped visits. -/
structure SweepAcc where
  one : Val
  many : Val
  visits : ℕ

abbrev SweepScore := ℕ → (Cell → ℕ) → ℕ → Val

def SweepAcc.readMin (s : SweepAcc) (b : Bool) : Val :=
  if b then s.one else s.many

def sweepClass (b : Bool) : ℕ := if b then 1 else 2

/-- One update of each minimum, including when the score is absent. -/
def sweepUpdate (f : SweepScore) (M : Cell → ℕ) (s : SweepAcc) (z : Fin 3) : SweepAcc :=
  ⟨lower s.one (f 1 M z.val), lower s.many (f 2 M z.val), s.visits + 2⟩

def sweepInspect (f : SweepScore) (n : Bits → ℕ) (s : SweepAcc)
    (q : Bits → Three p) : SweepAcc :=
  let next := {s with visits := s.visits + 1}
  if sweepFits n q then
    (sweepCounter 3).run (sweepUpdate f (makeGrid n q)) next
  else next

def sweepStart : SweepAcc := ⟨none, none, 1⟩

def sweepRun (f : SweepScore) (p : ℕ) (n : Bits → ℕ) : SweepAcc :=
  (matrixCounter p).run (sweepInspect f n) sweepStart

/-- The row and its charge are outputs of the same traversal. -/
def meterSweep (t : Prop) (p m : ℕ) (u : Prop) (w : Row) (n : Bits → ℕ) : Row × ℕ :=
  let s := sweepRun (quoteVal t m u w) p n
  (⟨pairSize n + w.d, s.one, s.many⟩, s.visits)

theorem sweep_reject (f : SweepScore) (n : Bits → ℕ) (s : SweepAcc)
    (q : Bits → Three p) (bad : rowSum (makeGrid n q) ≠ n) :
    sweepInspect f n s q = {s with visits := s.visits + 1} := by
  simp [sweepInspect, sweep_fits_iff, bad]

theorem sweep_accept (f : SweepScore) (n : Bits → ℕ) (s : SweepAcc)
    (q : Bits → Three p) (good : rowSum (makeGrid n q) = n) :
    sweepInspect f n s q =
      (sweepCounter 3).run (sweepUpdate f (makeGrid n q)) {s with visits := s.visits + 1} := by
  simp [sweepInspect, sweep_fits_iff, good]

theorem sweep_inspect_cost (f : SweepScore) (n : Bits → ℕ) (s : SweepAcc)
    (q : Bits → Three p) :
    (sweepInspect f n s q).visits = s.visits + (1 + if sweepFits n q then 6 else 0) := by
  unfold sweepInspect
  split
  · rw [(sweepCounter 3).charge _ SweepAcc.visits (fun _ ↦ 2) (fun _ _ ↦ rfl)]
    simp [Nat.add_assoc]
  · rfl

theorem sweep_run_cost (f : SweepScore) (p : ℕ) (n : Bits → ℕ) :
    (sweepRun f p n).visits = matrixPass p n := by
  unfold sweepRun matrixPass
  rw [(matrixCounter p).charge _ SweepAcc.visits _ (sweep_inspect_cost f n),
    sum_add_distrib, ← sum_filter, sweep_offer_count]
  simp only [sum_const, nsmul_eq_mul, card_univ, Nat.cast_id, Nat.mul_one,
    sweepStart, sweepDomain]
  omega

theorem sweep_update_hit (f : SweepScore) (M : Cell → ℕ) (b : Bool) (k : ℕ)
    (s : SweepAcc) (z : Fin 3) :
    valLE ((sweepUpdate f M s z).readMin b) k ↔
      valLE (s.readMin b) k ∨ valLE (f (sweepClass b) M z.val) k := by
  cases b <;> exact lower_iff _ _ _

theorem sweep_inspect_hit (f : SweepScore) (n : Bits → ℕ) (b : Bool) (k : ℕ)
    (s : SweepAcc) (q : Bits → Three p) :
    valLE ((sweepInspect f n s q).readMin b) k ↔
      valLE (s.readMin b) k ∨ (sweepFits n q = true ∧
        ∃ z : Fin 3, valLE (f (sweepClass b) (makeGrid n q) z.val) k) := by
  by_cases h : sweepFits n q = true
  · rw [sweep_accept f n s q ((sweep_fits_iff _ _).mp h), and_iff_right h]
    exact (sweepCounter 3).hit _ (fun a : SweepAcc ↦ valLE (a.readMin b) k) _
      (sweep_update_hit f (makeGrid n q) b k) _
  · rw [sweep_reject f n s q (mt (sweep_fits_iff _ _).mpr h), or_iff_left (fun w ↦ h w.1)]
    rfl

theorem sweep_run_min (f : SweepScore) (p : ℕ) (n : Bits → ℕ) (b : Bool) :
    (sweepRun f p n).readMin b =
      bestOf (fun a : Offer ↦ f (sweepClass b) a.1 a.2) (offers p n) := by
  apply val_identical
  intro k
  have start : ¬valLE (sweepStart.readMin b) k := by cases b <;> exact no_val
  have h := (matrixCounter p).hit (sweepInspect f n)
    (fun a : SweepAcc ↦ valLE (a.readMin b) k) _ (sweep_inspect_hit f n b k) sweepStart
  refine (h.trans (or_iff_right start)).trans (Iff.trans ?_ (bestOf_iff _ _ _).symm)
  constructor
  · rintro ⟨q,hq,z,v⟩
    exact ⟨(makeGrid n q,z.val), (sweep_generator p n _ _).mpr ⟨q,hq,rfl,z.isLt⟩, v⟩
  · rintro ⟨⟨M,z⟩,hz,v⟩
    obtain ⟨q,hq,rfl,bound⟩ := (sweep_generator p n M z).mp hz
    exact ⟨q,hq,⟨z,bound⟩,v⟩

/-- A single inspection per raw tuple and two updates per emitted offer give the
specified budget exactly. Both missing minima and finite values are preserved. -/
theorem meterSweep_eq (t : Prop) (p m : ℕ) (u : Prop) (w : Row) (n : Bits → ℕ) :
    meterSweep t p m u w n = (Row.sp t p m u w n, matrixPass p n) := by
  let f := quoteVal t m u w
  have h₁ : (sweepRun f p n).one = sweep t p m u w n 1 := sweep_run_min f p n true
  have h₂ : (sweepRun f p n).many = sweep t p m u w n 2 := sweep_run_min f p n false
  unfold meterSweep Row.sp
  dsimp only
  rw [sweep_run_cost, h₁, h₂]

end Placement
