import BitsInput

/-!
# Ranges of stored and intermediate quantities
A row uses a three-valued singleton entry. A grid is never multiplied into an
exponentially large count of labeled witnesses.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A : Type} [Fintype A] {G : Graph A}

def Fits (m : ℕ) (x : Val) : Prop := ∀ i, x = some i → i ≤ m

theorem fitted_cost {r : Row} {D : Mask A} (eq : r.read = stat G D)
    {c m : ℕ} {v : Val} (h : ∀ i, valLE v i ↔ r.read.q c i)
    (cap : ∀ F, Fort G F → min 2 (count F) = c → hit G D F ≤ m) :
    Fits m v :=
  fun i e ↦
    have u := (h i).mp ⟨i,e,le_rfl⟩
    have q : (stat G D).q c i := (congrArg (fun a : Stat ↦ a.q c i) eq).mp u
    q.elim fun F t ↦
      have b : (stat G D).q c m := ⟨F,t.1,t.2.1,cap F t.1 t.2.1⟩
      have v0 := (h m).mpr ((congrArg (fun a : Stat ↦ a.q c m) eq).mpr b)
      some_val.mp ((congrArg (fun w ↦ valLE w m) e).mp v0)

theorem stored_bounds (T : Book G) (r : Row) (h : r ∈ T.keys) :
    r.d ≤ Fintype.card A ∧ Fits 1 r.one ∧ Fits r.d r.many :=
  have eq := T.sound r h
  have d : r.d = count (T.back r) := congrArg Stat.d eq
  ⟨d.le.trans (count_le _),fitted_cost eq (fun i ↦ (row_one r i).symm)
    (fun _ hf c ↦ hit_one hf c),
   fitted_cost eq (fun i ↦ (row_two r i).symm)
    (fun F _ _ ↦ (hit_le _ _ F).trans d.ge)⟩

theorem ind_small (p : Prop) : ind p ≤ 1 :=
  if a : p then (ind_true a).le else (ind_false a).le.trans (Nat.zero_le _)

theorem cell_small (t : Prop) (x y z : ℕ) (a : Cell) : cellHit t x y z a ≤ 2 :=
  Nat.add_le_add (ind_small _) (ind_small _)

theorem arm_small (t : Prop) {p x : ℕ} (px : x ≤ p) (pp : 1 ≤ p) (b : Prop) :
    arm t x b ≤ p :=
  if h : t then (if_pos h).le.trans ((Nat.sub_le _ _).trans px)
  else (if_neg h).le.trans ((ind_small b).trans pp)

theorem small_rest (t : Prop) {x y z p : ℕ} (lx : x ≤ p) (ly : y ≤ p)
    (pp : 1 ≤ p) (hz : z ≤ 2) (b : Bits) :
    rest t x y b + z ≤ p+p+2 :=
  Nat.add_le_add (Nat.add_le_add (arm_small t lx pp b.1)
    ((Nat.sub_le _ _).trans ly)) hz

theorem tally_charge (d f : A → Bits) (t : Prop) (x y z : ℕ) :
    weigh (tally d f) (cellHit t x y z) ≤ Fintype.card A * 2 :=
  have le := sum_le_card_nsmul (univ : Finset A)
    (fun i ↦ cellHit t x y z (d i,f i)) 2 (fun _ _ ↦ cell_small _ _ _ _ _)
  (hist_weigh (fun i ↦ (d i,f i)) (cellHit t x y z)).le.trans
    (le.trans ((nsmul_eq_mul _ _).trans (congrArg (· * 2) card_univ)).le)

theorem grid_quantities (t : Prop) {p : ℕ} {n : Bits → ℕ} {M : Cell → ℕ} (z : ℕ)
    (c : n ∈ colors p) (g : M ∈ grids p n) :
    (∀ a, M a ≤ p) ∧ fx M ≤ p ∧ fy M ≤ p ∧
      weigh M (cellHit t (fx M) (fy M) z) ≤ p*2 :=
  let d := install p n
  have row : rowSum M = hist d := ((grids_iff c M).mp g).trans (install_hist c).symm
  (hist_refine d M row).elim fun f e ↦
    have eq : tally d f = M := e
    have tc := Fintype.card_fin p
    ⟨fun a ↦ (congrFun eq a).ge.trans ((count_le _).trans tc.le),
      (congrArg fx eq).ge.trans ((fx_tally d f).le.trans ((count_le _).trans tc.le)),
      (congrArg fy eq).ge.trans ((fy_tally d f).le.trans ((count_le _).trans tc.le)),
      (congrArg (fun M' ↦ weigh M' (cellHit t (fx M) (fy M) z)) eq).ge.trans
        ((tally_charge d f t _ _ _).trans (Nat.mul_le_mul_right _ tc.le))⟩

end Placement
