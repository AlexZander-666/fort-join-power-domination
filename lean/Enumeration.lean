import Tree

/-!
# Explicit bounded indices for the four colors and the sixteen matrix cells
The fourth entry of each row is determined by the other three and the prescribed sum.
-/
noncomputable section
open Classical Finset
namespace Placement

theorem sumProp (f : Prop → ℕ) : ∑ p, f p = f True + f False :=
  (Fintype.sum_equiv Equiv.propEquivBool f (fun b ↦ f (b = true))
    (fun p ↦ congrArg f (Equiv.propEquivBool.left_inv p).symm)).trans
    ((Fintype.sum_bool (fun b ↦ f (b = true))).trans
      (congrArg₂ (· + ·) (congrArg f (propext (iff_true_intro rfl)))
        (congrArg f (propext (iff_false_intro Bool.false_ne_true)))))

theorem sumBits (f : Bits → ℕ) :
    ∑ b, f b = (f (True,True) + f (True,False)) +
      (f (False,True) + f (False,False)) :=
  (Fintype.sum_prod_type f).trans ((sumProp _).trans
    (congrArg₂ (· + ·) (sumProp _) (sumProp _)))

abbrev Three (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)

def fill {n : ℕ} (total : ℕ) (v : Three n) (b : Bits) : ℕ :=
  if b.1 then
    if b.2 then total - (v.1.val + v.2.1.val + v.2.2.val) else v.1.val
  else
    if b.2 then v.2.1.val else v.2.2.val

theorem final_cell (f : Bits → ℕ) (n : ℕ) (h : ∑ b, f b = n) :
    n - (f (True,False) + f (False,True) + f (False,False)) = f (True,True) :=
  have := h.symm.trans (sumBits f)
  by omega

theorem two_truths (p : Prop) : p = True ∨ p = False :=
  if h : p then Or.inl (propext (iff_true_intro h)) else Or.inr (propext (iff_false_intro h))

theorem on_bits {f g : Bits → ℕ}
    (tt : f (True,True) = g (True,True)) (tf : f (True,False) = g (True,False))
    (ft : f (False,True) = g (False,True)) (ff : f (False,False) = g (False,False)) :
    f = g :=
  funext fun (p,q) ↦
    (two_truths p).elim
      (fun hp ↦ hp.symm ▸ (two_truths q).elim (fun e ↦ e.symm ▸ tt) (fun e ↦ e.symm ▸ tf))
      (fun hp ↦ hp.symm ▸ (two_truths q).elim (fun e ↦ e.symm ▸ ft) (fun e ↦ e.symm ▸ ff))

theorem fill_values {n : ℕ} (m : ℕ) (v : Three n) :
    fill m v (True,True) = m - (v.1.val + v.2.1.val + v.2.2.val) ∧
    fill m v (True,False) = v.1.val ∧ fill m v (False,True) = v.2.1.val ∧
    fill m v (False,False) = v.2.2.val := by simp [fill]

theorem fill_exists {n total : ℕ} (f : Bits → ℕ) (h : ∑ b, f b = total)
    (le : total ≤ n) : ∃ v : Three n, fill total v = f :=
  have b : ∀ i, f i ≤ n := fun i ↦
    (single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans (h.le.trans le)
  let liftV := fun i ↦ (⟨f i,Nat.lt_succ_of_le (b i)⟩ : Fin (n+1))
  let v : Three n := ⟨liftV (True,False), liftV (False,True), liftV (False,False)⟩
  have e := fill_values total v
  ⟨v, on_bits (f := fill total v) (g := f) (e.1.trans (final_cell f total h))
    e.2.1 e.2.2.1 e.2.2.2⟩

def colorRange (p : ℕ) : Finset (Bits → ℕ) :=
  ((univ : Finset (Three p)).image (fill p)).filter (fun f ↦ ∑ b, f b = p)

theorem colorRange_eq (p : ℕ) : colorRange p = colors p :=
  Finset.ext fun f ↦
    ⟨fun h ↦
       have mass := (mem_filter.mp h).2
       mem_filter.mpr ⟨in_box.mpr (fun i ↦
         (single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans mass.le),mass⟩,
     fun h ↦
       have mass := (mem_filter.mp h).2
       (fill_exists f mass le_rfl).elim fun v e ↦
         mem_filter.mpr ⟨mem_image.mpr ⟨v,mem_univ _,e⟩,mass⟩⟩

def makeGrid {p : ℕ} (n : Bits → ℕ) (q : Bits → Three p) (a : Cell) : ℕ :=
  fill (n a.1) (q a.1) a.2

def grids (p : ℕ) (n : Bits → ℕ) : Finset (Cell → ℕ) :=
  ((univ : Finset (Bits → Three p)).image (makeGrid n)).filter (fun M ↦ rowSum M = n)

theorem grids_iff {n : Bits → ℕ} {p : ℕ} (h : n ∈ colors p) (M : Cell → ℕ) :
    M ∈ grids p n ↔ rowSum M = n :=
  ⟨fun hm ↦ (mem_filter.mp hm).2,
    fun eq ↦
      have ok := fun a ↦ fill_exists (n := p) (fun b ↦ M (a,b))
        (congrFun eq a) (in_box.mp (mem_filter.mp h).1 a)
      mem_filter.mpr ⟨mem_image.mpr
        ⟨fun a ↦ choose (ok a),mem_univ _,
          funext fun (a,b) ↦ congrFun (choose_spec (ok a)) b⟩,eq⟩⟩

theorem three_card (p : ℕ) : Fintype.card (Three p) = (p+1)^3 := by
  simp [Three, Fintype.card_prod, pow_succ, Nat.mul_assoc]

theorem grid_card (p : ℕ) :
    Fintype.card (Bits → Three p) = (p+1)^12 :=
  have b : Fintype.card Bits = 4 :=
    (Fintype.card_prod Prop Prop).trans
      (congrArg₂ (· * ·) Fintype.card_prop Fintype.card_prop)
  Fintype.card_fun.trans ((congrArg₂ (· ^ ·) (three_card p) b).trans
    (pow_mul (p+1) 3 4).symm)

theorem color_bound (p : ℕ) : (colors p).card ≤ (p+1)^3 :=
  (congrArg Finset.card (colorRange_eq p)).ge.trans
    ((card_filter_le _ _).trans (card_image_le.trans
      (card_univ.trans (three_card p)).le))

theorem grid_bound (p : ℕ) (n : Bits → ℕ) : (grids p n).card ≤ (p+1)^12 :=
  (card_filter_le _ _).trans (card_image_le.trans (card_univ.trans (grid_card p)).le)

end Placement
