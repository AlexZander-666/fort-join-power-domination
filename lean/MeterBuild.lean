import MeterSpace
import MeterTable
import MeterSweep

/-!
One postorder schedule. In a row pass the stream of indices is a logical
trace, not an allocated list. A binary index consists of two active rows.
At a spider the loop traverses triples of counts once and, for every
accepted triple, iterates over the occupied head slots. The two projections
of a scored candidate refer to one call. Back denotes the meaning of a
pointer, never a second copy of a placement in the table.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A J : Type} [Fintype A] {G : Graph A}

def Filled (T : Book G) (S : Finset J) (step : J → Row × ℕ)
    (back : J → Mask A) (v : ℕ) : Prop :=
  let key := fun j => (step j).1
  let cost := fun j => (step j).2
  (∀ xs : List J, xs.Nodup → xs.toFinset = S → MeterPass T S key back cost xs) ∧
  ∃ xs : List J, xs.Nodup ∧ xs.toFinset = S ∧
    MeterPass T S key back cost xs ∧ (meterRun key cost xs).ticks = v ∧
    ∀ r ∈ T.keys, ∃ i ∈ S, key i = r ∧
      (meterRun key cost xs).ptr r = some i ∧ T.back r = back i

theorem filled_of (T : Book G) (S : Finset J) (f : J → Row) (b : J → Mask A)
    (c : J → ℕ) (h : Metered T S f b c) :
    Filled T S (fun j => (f j,c j)) b (∑ i ∈ S, c i) := by
  obtain ⟨xs,hn,he,hb⟩ := h.recover
  have z := h.run xs hn he
  exact ⟨h.run,xs,hn,he,z,z.count,hb⟩

theorem filled_one (T : Book G) (S : Finset J) (f : J → Row) (b : J → Mask A)
    (h : Metered T S f b (fun _ => 1)) :
    Filled T S (fun j => (f j,1)) b S.card := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using filled_of T S f b _ h

theorem base_fill (g : Graph A) :
    Filled (baseBook g) univ (fun D => (fromKey (encode g D),1)) id (2^Fintype.card A) := by
  have e : (univ : Finset (Mask A)).card = 2^Fintype.card A :=
    card_univ.trans (Fintype.card_fun.trans (congrArg (· ^ Fintype.card A) Fintype.card_prop))
  rw [← e]
  exact filled_one _ _ _ _ (metered_base g _)

def Tree.binaryPass {L R : Net} (l : Tree L) (r : Tree R) (j : Prop)
    (T : Book (glue j L.edge R.edge)) (op : Row → Row → Row) (v : ℕ) :=
  Filled T (l.program.keys ×ˢ r.program.keys) (fun q => (op q.1 q.2,1))
    (fun q => pair (l.program.back q.1) (r.program.back q.2)) v

def Tree.spPass {H : Net} (h : Tree H) (t : Prop) (p : ℕ) (v : ℕ) : Prop :=
  ∃ c, v = Fintype.card (Three p) + c ∧
    Filled (spBook t p h.program) (colorRange p ×ˢ h.program.keys)
      (fun q => meterSweep t p (order H) h.centerPass.1 q.2 q.1)
      (fun q => wrap (install p q.1) (h.program.back q.2)) c

theorem sp_pass {H : Net} (h : Tree H) (t : Prop) (p : ℕ) :
    h.spPass t p (spiderPass p h) := by
  refine ⟨_,rfl,?_⟩
  rw [center_ok]
  simp only [meterSweep_eq]
  exact filled_of _ _ _ _ _ (metered_spider t p h.program (fun q => matrixPass p q.1))

/-- Inputs and outputs of each operation are tied to the very same books.
The allocated arenas include all prefixes of all passes. -/
def Tree.post {N : Net} : Tree N → ℕ → ℕ → Prop
  | .empty, v, s =>
    Filled Tree.empty.program univ
      (fun D => (fromKey (encode (edgeless Empty).edge D),1)) id 1 ∧
    v = Tree.empty.prep + 1 ∧ s = Tree.empty.allocation
  | .leaf, v, s =>
    Filled Tree.leaf.program univ
      (fun D => (fromKey (encode (edgeless Unit).edge D),1)) id 2 ∧
    v = Tree.leaf.prep + 2 ∧ s = Tree.leaf.allocation
  | .disj l r a b, v, s =>
    ∃ x y u w c, l.post x u ∧ r.post y w ∧
      l.binaryPass r False (Tree.disj l r a b).program Row.union c ∧
      v = x+y+((Tree.disj l r a b).prep+c) ∧ s = u+w+(Tree.disj l r a b).allocation
  | .join l r a b, v, s =>
    ∃ x y u w c, l.post x u ∧ r.post y w ∧
      l.binaryPass r True (Tree.join l r a b).program Row.join c ∧
      v = x+y+((Tree.join l r a b).prep+c) ∧ s = u+w+(Tree.join l r a b).allocation
  | .sp t p hp h, v, s =>
    ∃ x u c, h.post x u ∧ h.spPass t p c ∧
      v = x+((Tree.sp t p hp h).prep+c) ∧ s = u+(Tree.sp t p hp h).allocation

theorem postorder {N : Net} (T : Tree N) : T.post T.buildVisits T.arena :=
  match T with
  | .empty => ⟨base_fill (edgeless Empty).edge,rfl,rfl⟩
  | .leaf => ⟨base_fill (edgeless Unit).edge,rfl,rfl⟩
  | @Tree.disj L R l r _ _ =>
    ⟨_,_,_,_,_,postorder l,postorder r,filled_one _ _ _ _
      (metered_binary False l.program r.program Row.union uStat union_read
        (union_stat L.edge R.edge) _),rfl,rfl⟩
  | @Tree.join L R l r a b =>
    have := a
    have := b
    ⟨_,_,_,_,_,postorder l,postorder r,filled_one _ _ _ _
      (metered_binary True l.program r.program Row.join jStat join_read
        (join_stat L.edge R.edge) _),rfl,rfl⟩
  | .sp t p _ h => ⟨_,_,_,postorder h,sp_pass h t p,rfl,rfl⟩

end Placement
