import Enumeration

/-!
# Bounded evaluation of the inner minimization
A fixed outer charge determines the remaining allowance for the head.
-/
noncomputable section
open Classical Finset
namespace Placement

theorem split_budget {B : ℕ → Prop} (up : ∀ {i j}, B i → i ≤ j → B j) (a k : ℕ) :
    (∃ i, B i ∧ a + i ≤ k) ↔ a ≤ k ∧ B (k-a) :=
  ⟨fun ⟨_,b,h⟩ ↦ have l := (Nat.le_add_right _ _).trans h
                 ⟨l,up b (Nat.le_sub_of_add_le' h)⟩,
   fun h ↦ ⟨_,h.2,(Nat.add_sub_of_le h.1).le⟩⟩

variable {A : Type} [Fintype A] {G : Graph A} {D : Mask A}

theorem head_mono {y z i j : ℕ}
    (h : headTest (Fintype.card A) (universal G) (stat G D) y z i) (le : i ≤ j) :
    headTest (Fintype.card A) (universal G) (stat G D) y z j :=
  (head_test_iff _ _ _ _ _).mpr
    (((head_test_iff G D y z i).mp h).elim fun F hf ↦
       ⟨F,hf.1,hf.2.1,hf.2.2.trans le⟩)

def checkCell (t : Prop) (m : ℕ) (u : Prop) (r : Stat) (M : Cell → ℕ) (z c k : ℕ) : Prop :=
  let x := fx M
  let y := fy M
  let a := weigh M (cellHit t x y z)
  (∀ cell, 0 < M cell → cellOK t x y z cell.2) ∧
  0 < c ∧ min 2 (x+y+z) = c ∧ a ≤ k ∧ headTest m u r y z (k-a)

theorem checkCell_iff (t : Prop) (G : Graph A) (D : Mask A) (M : Cell → ℕ) (z c k : ℕ) :
    checkCell t (Fintype.card A) (universal G) (stat G D) M z c k ↔
      trial t (Fintype.card A) (universal G) (stat G D) M z c k (fx M) (fy M) :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (split_budget (fun h le ↦ head_mono h le) _ _).symm))

def finiteSpider (t : Prop) (p m : ℕ) (u : Prop) (r : Stat) (n : Bits → ℕ) : Stat :=
  ⟨pairSize n + r.d,fun c k ↦
    ∃ M ∈ grids p n, ∃ z ∈ range 3, checkCell t m u r M z c k⟩

theorem finiteSpider_eq (t : Prop) (G : Graph A) (D : Mask A)
    {n : Bits → ℕ} {p : ℕ} (h : n ∈ colors p) :
    finiteSpider t p (Fintype.card A) (universal G) (stat G D) n =
      sStat t (Fintype.card A) (universal G) (stat G D) n :=
  Stat.eq_of rfl fun c k ↦ exists_congr fun M ↦
    and_congr (grids_iff h M) (exists_congr fun z ↦ and_congr
      (mem_range.trans Nat.lt_succ_iff) (checkCell_iff t G D M z c k))

theorem finiteSpider_placement {I : Type} [Fintype I] (t : Prop) (G : Graph A)
    (d : I → Bits) (D : Mask A) :
    finiteSpider t (Fintype.card I) (Fintype.card A) (universal G) (stat G D) (hist d) =
      stat (spider t G) (wrap d D) :=
  (finiteSpider_eq t G D (actual_colors d)).trans (spider_stat t G d D).symm

end Placement
