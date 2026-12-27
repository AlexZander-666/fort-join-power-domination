import Work

/-!
# Binary input
A zero flag handles leading zeroes. Beyond the limit no more wide operations are charged.
-/
noncomputable section
namespace Placement

def digit (a : ℕ) (b : Bool) := 2*a + b.toNat

def raw (a : ℕ) : List Bool → ℕ
  | [] => a
  | b :: xs => raw (digit a b) xs

def parse (n a : ℕ) : List Bool → ℕ
  | [] => min n a
  | b :: xs => if n ≤ a then n else parse n (digit a b) xs

def wide (n a : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: xs =>
    if n ≤ a then 0 else wide n (digit a b) xs + (if a = 0 then 0 else 1)

def width (n : ℕ) := (n+2).log2 + 1

theorem twice_le_digit (a : ℕ) (b : Bool) : 2*a ≤ digit a b :=
  Nat.le_add_right _ _

theorem le_digit (a : ℕ) (b : Bool) : a ≤ digit a b :=
  (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 1)).trans (twice_le_digit a b)

theorem le_raw (a : ℕ) (xs : List Bool) : a ≤ raw a xs :=
  match xs with
  | [] => le_rfl
  | b :: ys => (le_digit a b).trans (le_raw _ ys)

theorem parse_eq (n a : ℕ) (xs : List Bool) : parse n a xs = min n (raw a xs) :=
  match xs with
  | [] => rfl
  | b :: ys =>
    if h : n ≤ a then
      (if_pos h).trans (min_eq_left (h.trans (le_raw a (b :: ys)))).symm
    else
      (if_neg h).trans (parse_eq n (digit a b) ys)

theorem parse_le (n a : ℕ) (xs : List Bool) : parse n a xs ≤ n :=
  (parse_eq n a xs).le.trans (min_le_left _ _)

theorem double_bound {a n t : ℕ} (p : 0 < a)
    (h : n ≤ max 1 a * 2^(t+1)) (b : Bool) :
    n ≤ max 1 (digit a b) * 2^t :=
  have e : max 1 a * 2^(t+1) = (2*a)*2^t :=
    (congrArg₂ (· * ·) (max_eq_right p) (pow_succ' 2 t)).trans
      ((Nat.mul_assoc a 2 _).symm.trans (congrArg (· * 2^t) (Nat.mul_comm a 2)))
  (h.trans e.le).trans
    (Nat.mul_le_mul_right _ ((twice_le_digit a b).trans (le_max_right _ _)))

theorem wide_le (n a : ℕ) (xs : List Bool) (t : ℕ) (h : n ≤ max 1 a * 2^t) :
    wide n a xs ≤ t :=
  match xs with
  | [] => Nat.zero_le _
  | b :: ys =>
    if p : n ≤ a then
      (show wide n a (b :: ys) = 0 from if_pos p).le.trans (Nat.zero_le _)
    else
      have e : wide n a (b :: ys) = wide n (digit a b) ys + (if a = 0 then 0 else 1) :=
        if_neg p
      if q : a = 0 then
        have le := max_le_max_left 1 (le_digit a b)
        (e.trans (congrArg (wide n (digit a b) ys + ·) (if_pos q))).le.trans
          (wide_le n (digit a b) ys t (h.trans (Nat.mul_le_mul_right _ le)))
      else
        have pos : 1 ≤ a := Nat.pos_of_ne_zero q
        match t with
        | 0 => False.elim (p (h.trans ((Nat.mul_one _).trans (max_eq_right pos)).le))
        | u+1 =>
          (e.trans (congrArg (wide n (digit a b) ys + ·) (if_neg q))).le.trans
            (Nat.succ_le_succ (wide_le n (digit a b) ys u (double_bound pos h b)))

theorem fits_width (n : ℕ) : n+2 < 2^width n := Nat.lt_log2_self

theorem wide_bound (n : ℕ) (xs : List Bool) : wide n 0 xs ≤ width n :=
  wide_le _ _ _ _ (((Nat.le_add_right n 2).trans (fits_width n).le).trans
    (Nat.one_mul _).ge)

theorem digit_width {n a : ℕ} (h : a < n) (b : Bool) :
    digit a b < 2^(width n + 1) :=
  have le := b.toNat_le
  have lt := fits_width n
  have eq := pow_succ 2 (width n)
  show 2*a+b.toNat < 2^(width n+1) from by omega

variable {A B : Type} [Fintype A] [Fintype B] {G : Graph A} {H : Graph B}

/-- The guard is at the root. The table proper is k-independent. -/
def solveBits (T : Book G) (xs : List Bool) : Option (ℕ × Mask A) :=
  let a := parse (Fintype.card A) 0 xs
  if a = Fintype.card A then none else answer T a

theorem parse_correct [Nonempty A] (g : Simple G) (T : Book G) (xs : List Bool) :
    Winning G (raw 0 xs) (solveBits T xs) :=
  let n := Fintype.card A
  if big : n ≤ raw 0 xs then
    have eq := (parse_eq n 0 xs).trans (min_eq_left big)
    have impossible : Winning G (raw 0 xs) none := infeasible g big
    (congrArg (Winning G (raw 0 xs)) (show solveBits T xs = none from if_pos eq)).mpr impossible
  else
    have small := Nat.lt_of_not_ge big
    have eq := (parse_eq n 0 xs).trans (min_eq_right small.le)
    have ne : parse n 0 xs ≠ n := ne_of_lt (lt_of_eq_of_lt eq small)
    have out : solveBits T xs = answer T (raw 0 xs) :=
      (if_neg ne).trans (congrArg (answer T) eq)
    (congrArg (Winning G (raw 0 xs)) out).mpr (answer_correct g T _)

theorem solve_named_bits {N : Net} [Nonempty N.V] (T : Tree N) {e : N.V ≃ B}
    (a : Corresponds N.edge H e) (h : Simple H) (xs : List Bool) :
    Winning H (raw 0 xs) (restore e (solveBits T.program xs)) :=
  restore_correct a N.simple h _ _ (parse_correct N.simple T.program xs)

theorem solve_join_bits [Nonempty A] [Nonempty B] (g : Simple G) (h : Simple H)
    (L : Book G) (R : Book H) (xs : List Bool) :
    Winning (glue True G H) (raw 0 xs) (solveBits (joinBooks L R) xs) :=
  parse_correct (simple_glue g h True) _ _

end Placement
