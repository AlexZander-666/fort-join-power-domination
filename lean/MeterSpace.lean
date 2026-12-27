import MeterGraph

/-!
Each node has a disjoint arena with a direct-address table, a dense array
and scratch for counters, frames and indices. Cells are fixed tuples of
words. Nothing is freed until output, so peak is the sum of reservations.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {N : Net}

def slotCount (m : ℕ) := (m+1) * (3*(m+2))
def reserveCells (m : ℕ) := slotCount m + (m+2)^2 + (m+2)^2

theorem reserve_cap {m x : ℕ} (h : m+2 ≤ x) : reserveCells m ≤ 5*x^2 := by
  have hs : slotCount m ≤ 3*x^2 := cap_slots h
  have hp := Nat.pow_le_pow_left h 2
  unfold reserveCells
  omega

theorem access_safe (T : Tree N) {r : Row} (hr : r ∈ T.program.keys) :
    address (order N) r < slotCount (order N) ∧
    ∀ s ∈ T.program.keys, address (order N) r = address (order N) s → r = s :=
  ⟨slot_available T.program hr, fun _ hs => joint_address T.program hr hs⟩
def Tree.allocation {N : Net} (_T : Tree N) := reserveCells (order N)

def Tree.arena {N : Net} : Tree N → ℕ
  | .empty => Tree.empty.allocation
  | .leaf => Tree.leaf.allocation
  | .disj l r pl pr => l.arena + r.arena + (Tree.disj l r pl pr).allocation
  | .join l r pl pr => l.arena + r.arena + (Tree.join l r pl pr).allocation
  | .sp t p hp h => h.arena + (Tree.sp t p hp h).allocation


theorem arena_sum {N : Net} (T : Tree N) {x : ℕ} (h : order N + 2 ≤ x) :
    T.arena ≤ T.nodes * (5*x^2) :=
  match T with
  | .empty => (reserve_cap h).trans (Nat.one_mul _).ge
  | .leaf => (reserve_cap h).trans (Nat.one_mul _).ge
  | .disj l r _ _ =>
      combine_work (arena_sum l (push_limits h).1) (arena_sum r (push_limits h).2)
        (reserve_cap h)
  | .join l r _ _ =>
      combine_work (arena_sum l (push_limits h).1) (arena_sum r (push_limits h).2)
        (reserve_cap h)
  | .sp _ _ _ l =>
      sum_bound (arena_sum l (head_limits h).2)
        ((reserve_cap h).trans (Nat.one_mul _).ge)


theorem arena_cap (T : Tree N) : T.arena ≤ 10*(order N+2)^3 :=
  have h : T.nodes ≤ 2*(order N+2)^1 :=
    (edge_count_bound T.node_bound).trans (congrArg (2 * ·) (pow_one _)).ge
  (arena_sum T le_rfl).trans
    (product_bound (i := 1) (j := 2) h (le_refl (5*(order N+2)^2)))

def Tree.prep (T : Tree N) :=
  T.allocation + T.matrix.2 + T.centerPass.2

theorem prep_cap (T : Tree N) : T.prep ≤ 10*(order N+2)^2 := by
  rw [Tree.prep, matrix_ok, center_ok]
  have hr := reserve_cap (m := order N) le_rfl
  have a := Nat.le_add_right (order N) 2
  have b := Nat.le_succ (order N + 1)
  have q := Nat.pow_le_pow_left a 2
  have s := (Nat.mul_le_mul a b).trans (pow_two (order N + 2)).ge
  dsimp only [Tree.allocation]
  omega

def Tree.bill (T : Tree N) := T.prep + T.visits
def Tree.buildVisits {N : Net} : Tree N → ℕ
  | .empty => Tree.empty.bill
  | .leaf => Tree.leaf.bill
  | .disj l r pl pr => l.buildVisits + r.buildVisits + (Tree.disj l r pl pr).bill
  | .join l r pl pr => l.buildVisits + r.buildVisits + (Tree.join l r pl pr).bill
  | .sp t p hp h => h.buildVisits + (Tree.sp t p hp h).bill


theorem prep_steps (T : Tree N) : T.bill ≤ T.localWork :=
  Nat.add_le_add_right (prep_cap T) _

theorem pass_bound {N : Net} (T : Tree N) : T.buildVisits ≤ T.aggregate :=
  match T with
  | .empty => prep_steps .empty
  | .leaf => prep_steps .leaf
  | .disj l r a b =>
    Nat.add_le_add (Nat.add_le_add (pass_bound l) (pass_bound r)) (prep_steps (.disj l r a b))
  | .join l r a b =>
    Nat.add_le_add (Nat.add_le_add (pass_bound l) (pass_bound r)) (prep_steps (.join l r a b))
  | .sp t p hp l => Nat.add_le_add (pass_bound l) (prep_steps (.sp t p hp l))

end Placement
