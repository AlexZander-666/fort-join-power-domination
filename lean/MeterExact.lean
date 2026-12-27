import MeterSolve
noncomputable section
open Classical Finset
namespace Placement
variable {A J : Type} [Fintype A] {G : Graph A}

theorem filled_count {T : Book G} {S : Finset J} {step : J → Row × ℕ}
    {b : J → Mask A} {v : ℕ} (h : Filled T S step b v) :
    v = ∑ i ∈ S, (step i).2 := by
  obtain ⟨_,_,_,p,e,_⟩ := h.2
  exact e.symm.trans p.count

theorem bin_count {L R : Net} {l : Tree L} {r : Tree R} {j : Prop}
    {T : Book (glue j L.edge R.edge)} {op : Row → Row → Row} {v : ℕ}
    (h : l.binaryPass r j T op v) : v = (l.program.keys ×ˢ r.program.keys).card := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using filled_count h

theorem sp_count {H : Net} {h : Tree H} {t : Prop} {p v : ℕ}
    (a : h.spPass t p v) : v = spiderPass p h := by
  obtain ⟨c,rfl,f⟩ := a
  rw [filled_count f]
  simp only [meterSweep_eq, spiderPass]

theorem post_exact {N : Net} {T : Tree N} {v s : ℕ} (p : T.post v s) :
    v = T.buildVisits ∧ s = T.arena := by
  induction T generalizing v s with
  | empty | leaf => exact p.2
  | disj l r u w hl hr | join l r u w hl hr =>
    obtain ⟨x,y,a,b,c,h,k,f,rfl,rfl⟩ := p
    obtain ⟨rfl,rfl⟩ := hl h
    obtain ⟨rfl,rfl⟩ := hr k
    rw [bin_count f]
    exact ⟨rfl,rfl⟩
  | sp t n hp l ih =>
    obtain ⟨x,a,c,h,f,rfl,rfl⟩ := p
    obtain ⟨rfl,rfl⟩ := ih h
    rw [sp_count f]
    exact ⟨rfl,rfl⟩

theorem execution_correct {N : Net} [Nonempty N.V] {B : Type} [Fintype B]
    {H : Graph B} {T : Tree N} {e : N.V ≃ B} (a : Corresponds N.edge H e)
    (h : Simple H) {bits : List Bool} {out : Option (ℕ × Mask B)} {time space : ℕ}
    (r : Execution T e bits out time space) :
    Winning H (raw 0 bits) out ∧
    time ≤ bits.length + (1+77*(order N+2)^18)*width (order N)^2 ∧
    space ≤ 14*(order N+2)^3*width (order N) := by
  obtain ⟨v,s,c,d,p,run,rfl,rfl,rfl⟩ := r
  obtain ⟨rfl,rfl⟩ := post_exact p
  have t := (pass_bound T).trans (work_bound T)
  have z := root_visits T (root_cost run)
  have b : T.buildVisits+c ≤ 77*(order N+2)^18 := by omega
  exact ⟨restore_correct a N.simple h _ _ (root_winning run),
    Nat.add_le_add_left (charge_step (wide_bound _ bits) b) _,
    Nat.mul_le_mul_right _ (allocated T)⟩
end Placement
