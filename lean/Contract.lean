import MeterExact

/-! Fully quantified public statements. -/
noncomputable section
namespace Placement

def JoinClaim : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {G : Graph A} {H : Graph B}, Simple G → Simple H →
    ∀ (L : Book G) (R : Book H) (k d : ℕ),
    (∃ D, Robust (glue True G H) D k ∧ count D = d) ↔
    ∃ a ∈ L.keys, ∃ b ∈ R.keys, a.d + b.d = d ∧ goodPair a b k

def TreeClaim : Prop :=
  ∀ {N : Net} {B : Type} [Fintype B] [Nonempty N.V] {H : Graph B}
    (T : Tree N) {e : N.V ≃ B}, Corresponds N.edge H e → Simple H →
    ∀ bits : List Bool, ∃ out time space, Execution T e bits out time space ∧
      Winning H (raw 0 bits) out ∧
      time ≤ bits.length + (1+77*(order N+2)^18)*width (order N)^2 ∧
      space ≤ 14*(order N+2)^3*width (order N)

def EveryRun : Prop :=
  ∀ {N : Net} [Nonempty N.V] {B : Type} [Fintype B]
    {H : Graph B} {T : Tree N} {e : N.V ≃ B}, Corresponds N.edge H e →
    Simple H → ∀ {bits : List Bool} {out : Option (ℕ × Mask B)} {time space : ℕ},
    Execution T e bits out time space →
    Winning H (raw 0 bits) out ∧
    time ≤ bits.length + (1+77*(order N+2)^18)*width (order N)^2 ∧
    space ≤ 14*(order N+2)^3*width (order N)

end Placement
