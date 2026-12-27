import Trace

/-!
Each vertex has a local index at a node. A completed child array can be
queried in a single access. Streams are finite schedules, not stored lists.
The writer uses one array slot per ordered pair. The two nested reductions
use one flag each. The time component counts visits, including a row close.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A : Type} [Fintype A]

def writePairs (src : Graph A) : List (A × A) → Graph A × ℕ
  | [] => (fun _ _ => False, 0)
  | a :: l =>
    let z := writePairs src l
    (fun i j => if (i,j) = a then src i j else z.1 i j, z.2 + 1)

omit [Fintype A] in
theorem pairs_spec (src : Graph A) (l : List (A × A)) :
    (writePairs src l).2 = l.length ∧
    ∀ i j, (writePairs src l).1 i j ↔ (i,j) ∈ l ∧ src i j := by
  induction l with
  | nil => simp [writePairs]
  | cons a l ih =>
    constructor
    · simp only [writePairs, ih.1, List.length_cons]
    · intro i j
      by_cases h : (i,j) = a
      · simp [writePairs, h]
      · simp [writePairs, h, ih.2]

def materialize (src : Graph A) :=
  writePairs src ((univ : Finset A) ×ˢ (univ : Finset A)).toList

theorem materialize_eq (src : Graph A) :
    materialize src = (src, (Fintype.card A)^2) := by
  unfold materialize
  apply Prod.ext
  · funext i j
    exact propext (((pairs_spec src _).2 i j).trans (by simp))
  · exact (pairs_spec src _).1.trans ((length_toList _).trans (scan_pairs A))

def allNear (g : Graph A) (i : A) : List A → Prop × ℕ
  | [] => (True,0)
  | j :: l =>
    let z := allNear g i l
    ((j ≠ i → g j i) ∧ z.1, z.2+1)

omit [Fintype A] in
theorem near_spec (g : Graph A) (i : A) (l : List A) :
    allNear g i l = ((∀ j ∈ l, j ≠ i → g j i), l.length) := by
  induction l with
  | nil => simp [allNear]
  | cons j l ih => simp [allNear, ih]

def someCenter (g : Graph A) : List A → Prop × ℕ
  | [] => (False,0)
  | i :: l =>
    let r := allNear g i univ.toList
    let z := someCenter g l
    (r.1 ∨ z.1, z.2+(r.2+1))

theorem center_spec (g : Graph A) (l : List A) :
    someCenter g l =
      ((∃ i ∈ l, ∀ j, j ≠ i → g j i), l.length*(Fintype.card A+1)) := by
  induction l with
  | nil => simp [someCenter]
  | cons j l ih => simp [someCenter, near_spec, ih, Nat.succ_mul]

def scanArray (g : Graph A) := someCenter g univ.toList

theorem array_spec (g : Graph A) :
    scanArray g = (universal g, Fintype.card A*(Fintype.card A+1)) := by
  simp [scanArray, center_spec, universal]

/-- Child arrays are indexed by the two summands or by the head tag.
The recursive calls below refer to completed child arrays. -/
def Tree.matrix {N : Net} : Tree N → Graph N.V × ℕ
  | .empty => materialize (fun _ _ => False)
  | .leaf => materialize (fun _ _ => False)
  | .disj l r _ _ => materialize (glue False l.matrix.1 r.matrix.1)
  | .join l r _ _ => materialize (glue True l.matrix.1 r.matrix.1)
  | .sp t _ _ h => materialize (spider t h.matrix.1)

theorem matrix_ok {N : Net} (T : Tree N) :
    T.matrix = (N.edge, (order N)^2) := by
  induction T with
  | empty | leaf => exact materialize_eq _
  | disj l r _ _ hl hr | join l r _ _ hl hr =>
    rw [Tree.matrix, hl, hr]; exact materialize_eq _
  | sp t p _ h ih => rw [Tree.matrix, ih]; exact materialize_eq _

def Tree.centerPass {N : Net} (T : Tree N) := scanArray T.matrix.1

theorem center_ok {N : Net} (T : Tree N) :
    T.centerPass = (universal N.edge, order N * (order N + 1)) := by
  rw [Tree.centerPass, matrix_ok]; exact array_spec _

end Placement
