import Parts

/-!
# The three head regimes
The existence test for an internal dominating singleton uses adjacency in this head.
-/
noncomputable section
open Classical
namespace Placement

def universal {A : Type} (G : Graph A) : Prop := ∃ i, ∀ j, j ≠ i → G j i

def oneChoice (m : ℕ) (u : Prop) (z : ℕ) : Prop :=
  (z = 0 ∧ m = 0) ∨ (z = 1 ∧ u) ∨ (z = 2 ∧ 2 ≤ m)

def headTest (m : ℕ) (u : Prop) (s : Stat) (y z k : ℕ) : Prop :=
  (y = 0 ∧ (z = 0 ∨ s.q z k)) ∨
  (s.d ≤ k ∧ ((y = 1 ∧ oneChoice m u z) ∨ (2 ≤ y ∧ z ≤ 2 ∧ z ≤ m)))

variable {A : Type} [Fintype A] {G : Graph A} {F D : Mask A} {k y z : ℕ}

theorem lone_bit (x : ℕ) : x + 1 ≠ 1 ↔ 0 < x := by omega

theorem one_supply (G : Graph A) (F : Mask A) :
    extOK G F 1 ↔ ∀ x, ¬ F x → ∃ y, G x y ∧ F y :=
  forall_congr' fun i ↦ imp_congr_right fun _ ↦ (lone_bit (nbr G F i)).trans count_pos

theorem one_supply_universal (h : extOK G F 1) (c : count F = 1) :
    universal G :=
  (count_one.mp c).elim fun i hi ↦
    ⟨i, fun j hj ↦ ((one_supply G F).mp h j (fun fj ↦ hj ((hi j).mp fj))).elim
      fun x hx ↦ (hi x).mp hx.2 ▸ hx.1⟩

theorem zero_supply_one (h : extOK G F 1) (c : count F = 0) :
    Fintype.card A = 0 :=
  Fintype.card_eq_zero_iff.mpr
    ⟨fun j ↦ ((one_supply G F).mp h j (count_zero.mp c j)).elim
      fun i hi ↦ count_zero.mp c i hi.2⟩

theorem singleton_size (a : A) : count (fun i ↦ i = a) = 1 :=
  count_one.mpr ⟨a,fun _ ↦ Iff.rfl⟩

theorem full_supply (G : Graph A) (y : ℕ) : extOK G fullM y :=
  fun _ h ↦ False.elim (h trivial)

theorem split_cap (x : ℕ) : x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega

theorem one_choice (G : Graph A) (z : ℕ) :
    (∃ F, extOK G F 1 ∧ min 2 (count F) = z) ↔
    oneChoice (Fintype.card A) (universal G) z :=
  ⟨fun ⟨F,a,e⟩ ↦ (split_cap (count F)).elim
    (fun c ↦ Or.inl ⟨e.symm.trans (congrArg (min 2) c),zero_supply_one a c⟩)
    (fun q ↦ Or.inr (q.elim
      (fun c ↦ Or.inl ⟨e.symm.trans (congrArg (min 2) c),one_supply_universal a c⟩)
      (fun c ↦ Or.inr ⟨e.symm.trans (min_eq_left c),c.trans (count_le F)⟩))),
   fun h ↦ h.elim
     (fun ⟨e,c⟩ ↦ ⟨fullM,full_supply G 1,
       (congrArg (min 2) (count_full.trans c)).trans e.symm⟩)
     fun q ↦ q.elim
       (fun ⟨e,i,hi⟩ ↦ ⟨fun x ↦ x=i,
         (one_supply _ _).mpr (fun j hj ↦ ⟨i,hi j hj,rfl⟩),
         (congrArg (min 2) (singleton_size i)).trans e.symm⟩)
       (fun ⟨e,c⟩ ↦ ⟨fullM,full_supply G 1,
         (min_eq_left (c.trans count_full.ge)).trans e.symm⟩)⟩

theorem large_choice (G : Graph A) (hy : 2 ≤ y) (z : ℕ) :
    (∃ F, extOK G F y ∧ min 2 (count F) = z) ↔ z ≤ 2 ∧ z ≤ Fintype.card A :=
  ⟨fun ⟨F,_,e⟩ ↦ ⟨e ▸ min_le_left 2 (count F),e ▸ (min_le_right 2 _).trans (count_le F)⟩,
   fun ⟨lo,hi⟩ ↦ (split_cap z).elim
    (fun e ↦ ⟨noneM,ext_large _ _ hy,(congrArg (min 2) count_empty).trans e.symm⟩)
    fun q ↦ q.elim
      (fun e ↦ (Fintype.card_pos_iff.mp (show 1 ≤ Fintype.card A from e ▸ hi)).elim
        fun i ↦ ⟨fun j ↦ j=i,ext_large _ _ hy,
          (congrArg (min 2) (singleton_size i)).trans e.symm⟩)
      (fun e ↦ ⟨fullM,full_supply G y,(min_eq_left ((e.trans hi).trans count_full.ge)).trans
        (Nat.le_antisymm e lo)⟩)⟩

theorem head_test_iff (G : Graph A) (D : Mask A) (y z k : ℕ) :
    headTest (Fintype.card A) (universal G) (stat G D) y z k ↔
      ∃ F, extOK G F y ∧ min 2 (count F) = z ∧ extHit G D F y ≤ k :=
  ⟨fun h ↦ h.elim
    (fun ⟨e,q⟩ ↦ q.elim
      (fun z0 ↦ ⟨noneM,e.symm ▸ (ext_zero G noneM).mpr (adm_none _),
        (congrArg (min 2) count_empty).trans z0.symm,
        (congrArg (extHit G D noneM) e).le.trans
          ((hit_none G D).le.trans (Nat.zero_le k))⟩)
      (fun ⟨F,hf,c,l⟩ ↦ ⟨F,e.symm ▸ (ext_zero _ _).mpr hf.2,c,
        (congrArg (extHit G D F) e).le.trans l⟩))
    (fun ⟨l,q⟩ ↦ q.elim
      (fun ⟨e,u⟩ ↦ ((one_choice G z).mpr u).elim fun F t ↦
        ⟨F,e.symm ▸ t.1,t.2,(ext_hit_pos G D F (Nat.le_of_eq e.symm)).le.trans l⟩)
      (fun ⟨e,u⟩ ↦ ((large_choice G e z).mpr u).elim fun F t ↦
        ⟨F,t.1,t.2,(ext_hit_pos G D F (lt_of_lt_of_le (Nat.zero_lt_succ 1) e)).le.trans l⟩)),
   fun ⟨F,a,c,l⟩ ↦ (split_cap y).elim
    (fun e ↦ Or.inl ⟨e, if h : count F = 0 then
      Or.inl (c.symm.trans (congrArg (min 2) h))
      else Or.inr ⟨F,⟨Nat.pos_of_ne_zero h,(ext_zero G F).mp (e ▸ a)⟩,c,
        (congrArg (extHit G D F) e).ge.trans l⟩⟩)
    (fun q ↦ q.elim
      (fun e ↦ Or.inr ⟨(ext_hit_pos G D F (Nat.le_of_eq e.symm)).ge.trans l,
        Or.inl ⟨e,(one_choice G z).mp ⟨F,e ▸ a,c⟩⟩⟩)
      (fun e ↦ Or.inr ⟨(ext_hit_pos G D F (lt_of_lt_of_le (Nat.zero_lt_succ 1) e)).ge.trans l,
        Or.inr ⟨e,(large_choice G e z).mp ⟨F,a,c⟩⟩⟩))⟩

end Placement
