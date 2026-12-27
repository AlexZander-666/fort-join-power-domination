import Program

/-!
# Cost of the explicit loops
Each unit counts one bounded-size group of word operations. Loops use direct addressing,
not comparisons of arbitrary set-valued predicates.
-/
noncomputable section
open Classical Finset
namespace Placement

def order (N : Net) : ℕ := Fintype.card N.V

theorem order_combine (j : Prop) (L R : Net) :
    order (combine j L R) = order L + order R :=
  Fintype.card_sum

theorem order_attach (t : Prop) (p : ℕ) (H : Net) :
    order (attachHead t p H) = p + (p + order H) :=
  Fintype.card_sum.trans (congrArg₂ (· + ·) (Fintype.card_fin p)
    (Fintype.card_sum.trans (congrArg (· + order H) (Fintype.card_fin p))))

def Tree.nodes {N : Net} : Tree N → ℕ
  | .empty => 1
  | .leaf => 1
  | .disj l r _ _ => l.nodes + r.nodes + 1
  | .join l r _ _ => l.nodes + r.nodes + 1
  | .sp _ _ _ h => h.nodes + 1

theorem nodes_pair {x y a b : ℕ} (p : 0 < a) (q : 0 < b)
    (u : x+1 ≤ 2*max 1 a) (v : y+1 ≤ 2*max 1 b) :
    x+y+1+1 ≤ 2*max 1 (a+b) := by omega

theorem nodes_head {p x n : ℕ} (hp : 2 ≤ p) (hx : x+1 ≤ 2*max 1 n) :
    x+1+1 ≤ 2*max 1 (p+(p+n)) := by omega

theorem Tree.node_bound {N : Net} (T : Tree N) : T.nodes + 1 ≤ 2 * max 1 (order N) :=
  match T with
  | .empty => Nat.mul_le_mul_left 2 (le_max_left 1 _)
  | .leaf => Nat.mul_le_mul_left 2 (le_max_left 1 _)
  | @Tree.disj L R l r u v =>
    (congrArg (fun n ↦ l.nodes + r.nodes + 1 + 1 ≤ 2 * max 1 n)
      (order_combine False L R)).mpr
      (nodes_pair (Fintype.card_pos_iff.mpr u) (Fintype.card_pos_iff.mpr v)
        l.node_bound r.node_bound)
  | @Tree.join L R l r u v =>
    (congrArg (fun n ↦ l.nodes + r.nodes + 1 + 1 ≤ 2 * max 1 n)
      (order_combine True L R)).mpr
      (nodes_pair (Fintype.card_pos_iff.mpr u) (Fintype.card_pos_iff.mpr v)
        l.node_bound r.node_bound)
  | @Tree.sp H t p hp h =>
    (congrArg (fun n ↦ h.nodes + 1 + 1 ≤ 2 * max 1 n) (order_attach t p H)).mpr
      (nodes_head hp h.node_bound)

theorem extend_pow {x i j : ℕ} (p : 0 < x) (h : i ≤ j) {c a : ℕ} (le : a ≤ c * x^i) :
    a ≤ c * x^j :=
  le.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right p h))

theorem product_bound {a b c d x i j : ℕ}
    (l : a ≤ c*x^i) (r : b ≤ d*x^j) : a*b ≤ (c*d)*x^(i+j) :=
  (Nat.mul_le_mul l r).trans
    ((Nat.mul_mul_mul_comm c _ d _).trans (congrArg ((c*d) * ·) (pow_add x i j).symm)).le

theorem sum_bound {a b c d x : ℕ} (l : a ≤ c*x) (r : b ≤ d*x) : a+b ≤ (c+d)*x :=
  (Nat.add_le_add l r).trans (Nat.add_mul _ _ _).ge

theorem cap_slots {n x : ℕ} (h : n+2 ≤ x) : (n+1)*(3*(n+2)) ≤ 3*x^2 :=
  have s := Nat.mul_le_mul ((Nat.le_succ (n+1)).trans h) (Nat.mul_le_mul_left 3 h)
  s.trans ((Nat.mul_left_comm x 3 x).trans (congrArg (3 * ·) (pow_two x).symm)).le

theorem key_cap {N : Net} (T : Tree N) {x : ℕ} (h : order N + 2 ≤ x) :
    T.program.keys.card ≤ 3*x^2 := T.program.capacity.trans (cap_slots h)

theorem pair_cap {L R : Net} (l : Tree L) (r : Tree R) {x : ℕ}
    (h : order L + 2 ≤ x) (k : order R + 2 ≤ x) :
    (l.program.keys ×ˢ r.program.keys).card ≤ 9*x^4 :=
  (card_product _ _).le.trans (product_bound (key_cap l h) (key_cap r k))

def matrixPass (p : ℕ) (n : Bits → ℕ) :=
  1 + Fintype.card (Bits → Three p) + 2 * (offers p n).length

theorem pass_cap {p x : ℕ} (n : Bits → ℕ) (h : p+1 ≤ x) :
    matrixPass p n ≤ 8*x^12 :=
  have hi := Nat.pow_le_pow_left h 12
  have base := (grid_card p).le.trans hi
  have vis := (offers_bound p n).trans (Nat.mul_le_mul_right 3 hi)
  have one : 0 < x^12 := Nat.pow_pos (lt_of_lt_of_le (Nat.zero_lt_succ p) h)
  show 1 + Fintype.card (Bits → Three p) + 2 * (offers p n).length ≤ 8*x^12 from
    by omega

def spiderPass {H : Net} (p : ℕ) (h : Tree H) :=
  Fintype.card (Three p) +
    ∑ a ∈ colorRange p ×ˢ h.program.keys, matrixPass p a.1

theorem spider_cap {H : Net} (p : ℕ) (h : Tree H) {x : ℕ} (hp : p+1 ≤ x)
    (hh : order H + 2 ≤ x) : spiderPass p h ≤ 25*x^17 :=
  let S := colorRange p ×ˢ h.program.keys
  have pos := lt_of_lt_of_le (Nat.zero_lt_succ p) hp
  have base : (p+1)^3 ≤ 1*x^3 :=
    (Nat.pow_le_pow_left hp 3).trans (Nat.one_mul _).ge
  have cols := (congrArg Finset.card (colorRange_eq p)).le.trans ((color_bound p).trans base)
  have groups : S.card ≤ 3*x^5 :=
    (card_product _ _).le.trans (product_bound cols (key_cap h hh))
  have inner : ∑ a ∈ S, matrixPass p a.1 ≤ S.card * (8*x^12) :=
    (sum_le_card_nsmul S (fun a ↦ matrixPass p a.1) _ (fun a _ ↦ pass_cap a.1 hp)).trans
      (nsmul_eq_mul _ _).le
  have work : ∑ a ∈ S, matrixPass p a.1 ≤ 24*x^17 :=
    inner.trans (product_bound groups (le_refl (8*x^12)))
  have start : Fintype.card (Three p) ≤ 1*x^17 :=
    extend_pow pos (show 3 ≤ 17 from by decide) ((three_card p).le.trans base)
  sum_bound start work

def Tree.visits {N : Net} : Tree N → ℕ
  | .empty => 1
  | .leaf => 2
  | .disj l r _ _ => (l.program.keys ×ˢ r.program.keys).card
  | .join l r _ _ => (l.program.keys ×ˢ r.program.keys).card
  | .sp _ p _ h => spiderPass p h

def Tree.localWork {N : Net} (T : Tree N) := 10*(order N+2)^2 + T.visits

def Tree.aggregate {N : Net} : Tree N → ℕ
  | .empty => Tree.empty.localWork
  | .leaf => Tree.leaf.localWork
  | .disj l r pl pr => l.aggregate + r.aggregate + (Tree.disj l r pl pr).localWork
  | .join l r pl pr => l.aggregate + r.aggregate + (Tree.join l r pl pr).localWork
  | .sp t p hp h => h.aggregate + (Tree.sp t p hp h).localWork

theorem push_limits {L R : Net} {j : Prop} {x : ℕ}
    (h : order (combine j L R) + 2 ≤ x) :
    order L + 2 ≤ x ∧ order R + 2 ≤ x :=
  have b := (congrArg (· + 2) (order_combine j L R)).ge.trans h
  ⟨(Nat.add_le_add_right (Nat.le_add_right _ _) _).trans b,
   (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans b⟩

theorem head_limits {H : Net} {p x : ℕ} {t : Prop}
    (h : order (attachHead t p H) + 2 ≤ x) :
    p+1 ≤ x ∧ order H + 2 ≤ x :=
  have b := (congrArg (· + 2) (order_attach t p H)).ge.trans h
  by omega

theorem expand_pair {L R : Net} {j : Prop} (l : Tree L) (r : Tree R) {x : ℕ}
    (h : order (combine j L R) + 2 ≤ x) :
    (l.program.keys ×ˢ r.program.keys).card ≤ 25*x^17 :=
  have p := push_limits h
  have pos : 0 < x := lt_of_lt_of_le (Nat.zero_lt_succ _) h
  (extend_pow pos (show 4 ≤ 17 from by decide) (pair_cap l r p.1 p.2)).trans
    (Nat.mul_le_mul_right _ (show 9 ≤ 25 from by decide))

theorem visits_cap {N : Net} (T : Tree N) {x : ℕ} (h : order N + 2 ≤ x) :
    T.visits ≤ 25*x^17 :=
  have pos : 1 ≤ x^17 := Nat.pow_pos (lt_of_lt_of_le (Nat.zero_lt_succ _) h)
  have low : 25 ≤ 25*x^17 :=
    (Nat.mul_one _).ge.trans (Nat.mul_le_mul_left 25 pos)
  match T with
  | .empty => (show 1 ≤ 25 from by decide).trans low
  | .leaf => (show 2 ≤ 25 from by decide).trans low
  | .disj l r _ _ => expand_pair (j := False) l r h
  | .join l r _ _ => expand_pair (j := True) l r h
  | .sp _ p _ t => spider_cap p t (head_limits h).1 (head_limits h).2

theorem node_cap {N : Net} (T : Tree N) {x : ℕ} (h : order N + 2 ≤ x) :
    T.localWork ≤ 35*x^17 :=
  have pos := lt_of_lt_of_le (Nat.zero_lt_succ _) h
  sum_bound (extend_pow pos (show 2 ≤ 17 from by decide)
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h 2))) (visits_cap T h)

theorem combine_work {a b c m n x : ℕ} (pa : a ≤ m*x) (pb : b ≤ n*x) (pc : c ≤ x) :
    a+b+c ≤ (m+n+1)*x :=
  sum_bound (sum_bound pa pb) (pc.trans (Nat.one_mul _).ge)

theorem whole_work {N : Net} (T : Tree N) {x : ℕ} (h : order N + 2 ≤ x) :
    T.aggregate ≤ T.nodes * (35*x^17) :=
  match T with
  | .empty => (node_cap Tree.empty h).trans (Nat.one_mul _).ge
  | .leaf => (node_cap Tree.leaf h).trans (Nat.one_mul _).ge
  | .disj l r pl pr =>
      combine_work (whole_work l (push_limits h).1) (whole_work r (push_limits h).2)
        (node_cap (.disj l r pl pr) h)
  | .join l r pl pr =>
      combine_work (whole_work l (push_limits h).1) (whole_work r (push_limits h).2)
        (node_cap (.join l r pl pr) h)
  | .sp t p hp l =>
      sum_bound (whole_work l (head_limits h).2)
        ((node_cap (.sp t p hp l) h).trans (Nat.one_mul _).ge)


theorem edge_count_bound {n a : ℕ} (h : a+1 ≤ 2 * max 1 n) : a ≤ 2*(n+2) := by
  omega

theorem finish_work {x a b : ℕ} (h : a ≤ 2*x) (w : b ≤ a * (35*x^17)) :
    b ≤ 70*x^18 :=
  have p : a ≤ 2*x^1 := h.trans (congrArg (2 * ·) (pow_one x)).ge
  have q := product_bound (i := 1) (j := 17) (x := x) (c := 2) (d := 35) p
    (le_refl (35*x^17))
  w.trans q

theorem work_bound {N : Net} (T : Tree N) :
    T.aggregate ≤ 70*(order N+2)^18 :=
  finish_work (edge_count_bound T.node_bound) (whole_work T (x := order N+2) le_rfl)

end Placement
