import Bounds

/-!
# Charges in bits for a specified machine model
One visit is a bounded group of word operations, including direct addressing.
A width-squared unit covers schoolbook word arithmetic up to a fixed constant.
The input is on a separate, read-once tape. No cost of evaluating a Lean proof
or of reducing a classical choice term is used in the algorithm.
-/
noncomputable section
namespace Placement
variable {N : Net}

def Tree.slots (T : Tree N) : ℕ :=
  T.nodes * ((order N + 1) * (3 * (order N + 2)))

theorem slot_cap (T : Tree N) : T.slots ≤ 6 * (order N + 2)^3 :=
  have h : T.nodes ≤ 2 * (order N + 2)^1 :=
    (edge_count_bound T.node_bound).trans (congrArg (2 * ·) (pow_one _)).ge
  product_bound h (cap_slots (n := order N) le_rfl)

theorem pword {n t : ℕ} (p : 0 < t) :
    (n+2)^t < 2^(width n*t) :=
  lt_of_lt_of_eq (Nat.pow_lt_pow_left (fits_width n) (Nat.ne_of_gt p)) (pow_mul _ _ _).symm

theorem address_bill {n s : ℕ} (h : s ≤ 6*(n+2)^3) :
    s < 2^(width n*6) :=
  have hi : 6 ≤ (n+2)^3 :=
    (show 6 ≤ 2^3 from by decide).trans (Nat.pow_le_pow_left (Nat.le_add_left 2 n) 3)
  have le := (h.trans (Nat.mul_le_mul_right _ hi)).trans (pow_add (n+2) 3 3).ge
  lt_of_le_of_lt le (pword (n := n) (t := 6) (Nat.zero_lt_succ _))

theorem address_width (T : Tree N) : T.slots < 2^(width (order N)*6) :=
  address_bill (slot_cap T)

def Tree.bitCharge (T : Tree N) (xs : List Bool) : ℕ :=
  let w := width (order N)
  xs.length + (wide (order N) 0 xs * w + T.aggregate * w^2)

theorem charge_step {a b w M : ℕ} (l : a ≤ w) (r : b ≤ M) :
    a*w + b*w^2 ≤ (1+M)*w^2 :=
  sum_bound ((Nat.mul_le_mul_right w l).trans
      ((pow_two w).symm.trans (Nat.one_mul _).symm).le)
    (Nat.mul_le_mul_right _ r)

theorem time_cap (T : Tree N) (xs : List Bool) :
    T.bitCharge xs ≤ xs.length + (1+70*(order N+2)^18)*width (order N)^2 :=
  Nat.add_le_add_left (charge_step (wide_bound _ xs) (work_bound T)) _

def Tree.spaceCharge (T : Tree N) : ℕ :=
  (T.slots + (order N+2)^2) * width (order N)

theorem space_cap (T : Tree N) :
    T.spaceCharge ≤ (7*(order N+2)^3)*width (order N) :=
  have m : (order N+2)^2 ≤ 1*(order N+2)^3 :=
    extend_pow (Nat.zero_lt_succ _) (Nat.le_succ _) (Nat.one_mul _).ge
  Nat.mul_le_mul_right _ (sum_bound (slot_cap T) m)

def Tree.tapeCharge (T : Tree N) (xs : List Bool) : ℕ :=
  let w := width (order N)
  xs.length + (wide (order N) 0 xs * w + (T.aggregate * (order N+2)^3) * w^2)

theorem tape_steps {x b : ℕ} (h : b ≤ 70*x^18) :
    b * x^3 ≤ 70*x^21 :=
  have q := product_bound (x := x) (i := 18) (j := 3) (d := 1) h
    (show x^3 ≤ 1*x^3 from (Nat.one_mul _).ge)
  q.trans (congrArg (· * x^21) (Nat.mul_one 70)).le

theorem tape_cap (T : Tree N) (xs : List Bool) :
    T.tapeCharge xs ≤ xs.length + (1+70*(order N+2)^21)*width (order N)^2 :=
  Nat.add_le_add_left (charge_step (wide_bound _ xs) (tape_steps (work_bound T))) _

theorem named_solution {B : Type} [Fintype B] [Nonempty N.V] {H : Graph B}
    (T : Tree N) {e : N.V ≃ B} (a : Corresponds N.edge H e) (h : Simple H)
    (xs : List Bool) :
    Winning H (raw 0 xs) (restore e (solveBits T.program xs)) ∧
    T.bitCharge xs ≤ xs.length + (1+70*(order N+2)^18)*width (order N)^2 ∧
    T.spaceCharge ≤ 7*(order N+2)^3*width (order N) ∧
    T.tapeCharge xs ≤ xs.length + (1+70*(order N+2)^21)*width (order N)^2 :=
  ⟨solve_named_bits T a h xs, time_cap T xs, space_cap T, tape_cap T xs⟩

end Placement
