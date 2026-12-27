import MeterBuild
import MeterRoot

/-!
The execution uses a separate input stream, local arenas retained in
postorder, and a root buffer with one incumbent, one frame per node
and an output word per vertex. Reserve the buffer from the start.
Each paired assignment writes directly to the original name via e.
-/
noncomputable section
namespace Placement
variable {N : Net} {B : Type}

def Execution (T : Tree N) (e : N.V ≃ B) (bits : List Bool)
    (out : Option (ℕ × Mask B)) (time space : ℕ) : Prop :=
  ∃ v a c d,
    T.post v a ∧ RootRun T bits d c ∧ out = restore e d ∧
    time = bits.length + (wide (order N) 0 bits * width (order N) +
      (v+c)*width (order N)^2) ∧
    space = (a + (1+T.nodes+order N)) * width (order N)

theorem linear_up {x : ℕ} (h : 1 ≤ x) (t : ℕ) (ht : 1 ≤ t) :
    x ≤ x^t :=
  (pow_one x).ge.trans (Nat.pow_le_pow_right h ht)

theorem root_visits (T : Tree N) {c : ℕ}
    (h : c ≤ 1 + T.program.keys.card + (T.nodes + order N)) :
    c ≤ 7*(order N+2)^18 := by
  have h1 := key_cap T le_rfl
  have h2 := readback_size T
  have h3 := linear_up (x := order N+2) (by omega) 18 (by decide)
  have h4 := Nat.pow_le_pow_right (show 0 < order N+2 by omega) (show 2 ≤ 18 by decide)
  omega

theorem allocated (T : Tree N) :
    T.arena + (1 + T.nodes + order N) ≤ 14*(order N+2)^3 := by
  have h := arena_cap T
  have g := root_space T
  have h3 := linear_up (x := order N+2) (by omega) 3 (by decide)
  omega

variable [Fintype B]

theorem metered_solution [Nonempty N.V] {H : Graph B} (T : Tree N)
    {e : N.V ≃ B} (a : Corresponds N.edge H e) (h : Simple H) (bits : List Bool) :
    ∃ out time space, Execution T e bits out time space ∧
      Winning H (raw 0 bits) out ∧
      time ≤ bits.length + (1+77*(order N+2)^18)*width (order N)^2 ∧
      space ≤ 14*(order N+2)^3*width (order N) := by
  obtain ⟨c,run,lim⟩ := root_meter T bits
  have t := (pass_bound T).trans (work_bound T)
  have z := root_visits T lim
  have b : T.buildVisits+c ≤ 77*(order N+2)^18 := by omega
  exact ⟨_,_,_,⟨_,_,_,_,postorder T,run,rfl,rfl,rfl⟩,
    solve_named_bits T a h bits,
    Nat.add_le_add_left (charge_step (wide_bound _ bits) b) _,
    Nat.mul_le_mul_right _ (allocated T)⟩

end Placement
