import SpiderGraph

/-!
# Per-pair legality and charge
Only the number of selected head vertices is truncated. All subtractions come first.
-/
noncomputable section
open Classical Finset
namespace Placement

abbrev Cell := Bits × Bits

def rest (t : Prop) (x y : ℕ) (b : Bits) :=
  arm t x b.1 + (y - ind b.2)

def cellOK (t : Prop) (x y z : ℕ) (b : Bits) : Prop :=
  (¬b.1 → arm t y b.2 ≠ 1) ∧ (¬b.2 → rest t x y b + z ≠ 1)

def cellHit (t : Prop) (x y z : ℕ) (c : Cell) : ℕ :=
  ind (c.1.1 ∧ (c.2.1 ∨ 0 < arm t y c.2.2)) +
  ind (c.1.2 ∧ (c.2.2 ∨ 0 < rest t x y c.2 + z))

theorem cap_test (x z : ℕ) :
    (x+z ≠ 1 ↔ x + min 2 z ≠ 1) ∧ (0 < x+z ↔ 0 < x + min 2 z) ∧
      min 2 (x+z) = min 2 (x + min 2 z) := by omega

variable {I A : Type} [Fintype I] [Fintype A]

theorem cells_adm (t : Prop) (G : Graph A) (f : I → Bits) (B : Mask A) :
    Adm (spider t G) (wrap f B) ↔
      (∀ i, cellOK t (feet f) (clique f) (min 2 (count B)) (f i)) ∧ extOK G B (clique f) :=
  have ft := fun i ↦ (congrArg (· ≠ 1) (foot_nbr t G f B i)).to_iff
  have cl := fun i ↦ (congrArg (· ≠ 1) (clique_nbr t G f B i)).to_iff.trans
    (cap_test _ _).1
  have hd := fun a ↦ (congrArg (· ≠ 1) (head_nbr t G f B a)).to_iff
  ⟨fun h ↦ ⟨fun i ↦ ⟨fun p ↦ (ft i).mp (h (.inl i) p),
      fun p ↦ (cl i).mp (h (.inr (.inl i)) p)⟩,
    fun a p ↦ (hd a).mp (h (.inr (.inr a)) p)⟩,
   fun h v ↦ match v with
     | .inl i => fun p ↦ (ft i).mpr ((h.1 i).1 p)
     | .inr (.inl i) => fun p ↦ (cl i).mpr ((h.1 i).2 p)
     | .inr (.inr a) => fun p ↦ (hd a).mpr (h.2 a p)⟩

def tally (d f : I → Bits) := hist (fun i ↦ (d i,f i))

theorem cells_hit (t : Prop) (G : Graph A) (d f : I → Bits) (D B : Mask A) :
    hit (spider t G) (wrap d D) (wrap f B) =
      weigh (tally d f) (cellHit t (feet f) (clique f) (min 2 (count B))) +
        extHit G D B (clique f) :=
  let p := fun v ↦ wrap d D v ∧ touch (spider t G) (wrap f B) v
  let cost := cellHit t (feet f) (clique f) (min 2 (count B))
  have fp := fun i ↦ (congrArg (0 < ·) (foot_nbr t G f B i)).to_iff
  have cp := fun i ↦ (congrArg (0 < ·) (clique_nbr t G f B i)).to_iff.trans
    (cap_test _ _).2.1
  have ch : ∀ i, ind (p (.inl i)) + ind (p (.inr (.inl i))) = cost (d i,f i) :=
    fun i ↦ congrArg₂ (· + ·)
      (congrArg ind (propext (and_congr Iff.rfl (or_congr Iff.rfl (fp i)))))
      (congrArg ind (propext (and_congr Iff.rfl (or_congr Iff.rfl (cp i)))))
  (count_three p).trans (congrArg₂ (· + ·)
    (sum_add_distrib.symm.trans ((sum_congr rfl fun i _ ↦ ch i).trans
      (hist_weigh (fun i ↦ (d i,f i)) cost).symm))
    (count_congr fun a ↦ and_congr Iff.rfl (or_congr Iff.rfl
      (congrArg (0 < ·) (head_nbr t G f B a)).to_iff)))

def pairSize (m : Bits → ℕ) : ℕ :=
  weigh m (fun b ↦ ind b.1) + weigh m (fun b ↦ ind b.2)

def fx (M : Cell → ℕ) := weigh M (fun a ↦ ind a.2.1)
def fy (M : Cell → ℕ) := weigh M (fun a ↦ ind a.2.2)

theorem pairSize_hist (d : I → Bits) :
    pairSize (hist d) = feet d + clique d :=
  congrArg₂ (· + ·) (hist_weigh d (fun b ↦ ind b.1)) (hist_weigh d (fun b ↦ ind b.2))

theorem fx_tally (d f : I → Bits) : fx (tally d f) = feet f :=
  hist_weigh (fun i ↦ (d i,f i)) (fun a ↦ ind a.2.1)

theorem fy_tally (d f : I → Bits) : fy (tally d f) = clique f :=
  hist_weigh (fun i ↦ (d i,f i)) (fun a ↦ ind a.2.2)

def trial (t : Prop) (m : ℕ) (u : Prop) (r : Stat) (M : Cell → ℕ) (z c k x y : ℕ) : Prop :=
  (∀ a, 0 < M a → cellOK t x y z a.2) ∧
  0 < c ∧ min 2 (x+y+z) = c ∧
  ∃ i, headTest m u r y z i ∧ weigh M (cellHit t x y z) + i ≤ k

def sStat (t : Prop) (m : ℕ) (u : Prop) (r : Stat) (n : Bits → ℕ) : Stat :=
  ⟨pairSize n + r.d,fun c k ↦
    ∃ M, rowSum M = n ∧ ∃ z, z ≤ 2 ∧ trial t m u r M z c k (fx M) (fy M)⟩

theorem wrapped_size (f : I → Bits) (B : Mask A) :
    min 2 (count (wrap f B)) = min 2 (feet f + clique f + min 2 (count B)) :=
  (congrArg (min 2) (count_wrap f B)).trans (cap_test _ _).2.2

theorem trial_sound (t : Prop) (G : Graph A) (d f : I → Bits) (D : Mask A) (z c k : ℕ)
    (h : trial t (Fintype.card A) (universal G) (stat G D) (tally d f) z c k
      (feet f) (clique f)) :
    (stat (spider t G) (wrap d D)).q c k :=
  h.2.2.2.elim fun i hi ↦
    ((head_test_iff G D (clique f) z i).mp hi.1).elim fun B b ↦
      have cells : ∀ j, cellOK t (feet f) (clique f) z (f j) :=
        (hist_range (d := fun j ↦ (d j,f j))
          (P := fun a ↦ cellOK t (feet f) (clique f) z a.2)).mp h.1
      have size := (wrapped_size f B).trans
        ((congrArg (fun w ↦ min 2 (feet f+clique f+w)) b.2.1).trans h.2.2.1)
      have pos : 0 < count (wrap f B) :=
        lt_of_lt_of_le h.2.1 (size.ge.trans (min_le_right _ _))
      have legal := (cells_adm t G f B).mpr ⟨b.2.1.symm ▸ cells,b.1⟩
      have cost := (cells_hit t G d f D B).trans
        (congrArg (fun w ↦ weigh (tally d f) (cellHit t (feet f) (clique f) w)
          + extHit G D B (clique f)) b.2.1)
      ⟨wrap f B,⟨pos,legal⟩,size,cost.le.trans
        ((Nat.add_le_add_left b.2.2 _).trans hi.2)⟩

theorem trial_complete (t : Prop) (G : Graph A) (d f : I → Bits) (D B : Mask A)
    {c k : ℕ} (h : Fort (spider t G) (wrap f B))
    (e : min 2 (count (wrap f B)) = c)
    (l : hit (spider t G) (wrap d D) (wrap f B) ≤ k) :
    trial t (Fintype.card A) (universal G) (stat G D) (tally d f)
      (min 2 (count B)) c k (feet f) (clique f) :=
  have cells := (cells_adm t G f B).mp h.2
  have hp : 0 < c := lt_of_lt_of_eq (lt_min (Nat.zero_lt_succ 1) h.1) e
  ⟨(hist_range (d := fun j ↦ (d j,f j))
     (P := fun a ↦ cellOK t (feet f) (clique f) (min 2 (count B)) a.2)).mpr cells.1,
   hp, (wrapped_size f B).symm.trans e, extHit G D B (clique f),
   (head_test_iff _ _ _ _ _).mpr ⟨B,cells.2,rfl,le_rfl⟩,
   (cells_hit t G d f D B).ge.trans l⟩

theorem spider_stat (t : Prop) (G : Graph A) (d : I → Bits) (D : Mask A) :
    stat (spider t G) (wrap d D) =
      sStat t (Fintype.card A) (universal G) (stat G D) (hist d) :=
  Stat.eq_of ((count_wrap d D).trans
    (congrArg (· + count D) (pairSize_hist d).symm)) fun c k ↦
    have eq := fun (f : I → Bits) (z : ℕ) ↦
      (congrArg₂ (trial t (Fintype.card A) (universal G) (stat G D)
        (tally d f) z c k) (fx_tally d f) (fy_tally d f)).to_iff
    ⟨fun ⟨F,h,e,l⟩ ↦ (unwrap F).elim fun f hB ↦ hB.elim fun B hb ↦
      ⟨tally d f,hist_rows d f,min 2 (count B),min_le_left _ _,
       (eq f _).mpr (trial_complete t G d f D B (hb.symm ▸ h) (hb.symm ▸ e) (hb.symm ▸ l))⟩,
     fun ⟨M,m,z,_,u⟩ ↦ (hist_refine d M m).elim fun f ef ↦
       trial_sound t G d f D z c k ((eq f z).mp
        (show trial t (Fintype.card A) (universal G) (stat G D) (tally d f)
          z c k (fx (tally d f)) (fy (tally d f)) from
          (show tally d f = M from ef).symm ▸ u))⟩

end Placement
