import Numeric
import Relabel
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Contiguous blocks for the original named pairs -/
noncomputable section
open Classical Finset
namespace Placement

abbrev blocks (n : Bits → ℕ) :=
  (Fin (n (False,False)) ⊕ Fin (n (True,False))) ⊕
  (Fin (n (False,True)) ⊕ Fin (n (True,True)))

def tint (n : Bits → ℕ) : blocks n → Bits
  | .inl (.inl _) => (False,False)
  | .inl (.inr _) => (True,False)
  | .inr (.inl _) => (False,True)
  | .inr (.inr _) => (True,True)

theorem blocks_total (n : Bits → ℕ) {p : ℕ} (h : ∑ i, n i = p) :
    n (False,False) + n (True,False) + (n (False,True) + n (True,True)) = p :=
  have := h.symm.trans (sumBits n)
  by omega

def labelEquiv (n : Bits → ℕ) {p : ℕ} (h : ∑ i, n i = p) :
    blocks n ≃ Fin p :=
  ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (blocks_total n h))

theorem count_const (p : ℕ) (q : Prop) [Decidable q] :
    count (fun _ : Fin p ↦ q) = if q then p else 0 :=
  if h : q then
    (count_congr (fun _ ↦ iff_true_intro h)).trans
      ((count_full.trans (Fintype.card_fin p)).trans (if_pos h).symm)
  else
    (count_zero.mpr (fun _ ↦ h)).trans (if_neg h).symm

theorem tint_count (n : Bits → ℕ) (b : Bits) :
    hist (tint n) b =
      ((if (False,False) = b then n (False,False) else 0) +
       (if (True,False) = b then n (True,False) else 0)) +
      ((if (False,True) = b then n (False,True) else 0) +
       (if (True,True) = b then n (True,True) else 0)) :=
  (count_sum (fun i ↦ tint n i = b)).trans
    (congrArg₂ (· + ·)
      ((count_sum (fun i ↦ tint n (.inl i) = b)).trans
        (congrArg₂ (· + ·) (count_const (n (False,False)) ((False,False) = b))
          (count_const (n (True,False)) ((True,False) = b))))
      ((count_sum (fun i ↦ tint n (.inr i) = b)).trans
        (congrArg₂ (· + ·) (count_const (n (False,True)) ((False,True) = b))
          (count_const (n (True,True)) ((True,True) = b)))))

theorem tint_hist (n : Bits → ℕ) : hist (tint n) = n :=
  funext fun b ↦ (tint_count n b).trans
    (blocks_total (fun a ↦ if a = b then n a else 0) (Fintype.sum_ite_eq' b n))

def install (p : ℕ) (n : Bits → ℕ) : Fin p → Bits :=
  if h : ∑ b, n b = p then fun i ↦ tint n ((labelEquiv n h).symm i)
  else fun _ ↦ (False,False)

theorem install_hist {p : ℕ} {n : Bits → ℕ} (h : n ∈ colors p) :
    hist (install p n) = n :=
  have mass := (mem_filter.mp h).2
  have eq : install p n = fun i ↦ tint n ((labelEquiv n mass).symm i) := dif_pos mass
  (congrArg hist eq).trans
    ((funext fun b ↦ count_push (labelEquiv n mass) (fun i ↦ tint n i = b)).trans
      (tint_hist n))

end Placement
