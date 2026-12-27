import Pointers
import AllOrders
import JoinFormula

/-!
# End-to-end reconstruction
A trace visits one record at each child and assigns the 2p paired vertices at
a spider. Children are located by slot addresses, as proved in Address.
-/
noncomputable section
open Classical Finset
namespace Placement

def Tree.recorded {N : Net} : Tree N → Row → Mask N.V → Prop
  | .empty, _, D => D = noneM
  | .leaf, r, D => (D () ↔ r.d = 1)
  | .disj l r _ _, a, D =>
    ∃ x ∈ l.program.keys, ∃ y ∈ r.program.keys,
      Row.union x y = a ∧ D = pair (l.program.back x) (r.program.back y) ∧
      l.recorded x (l.program.back x) ∧ r.recorded y (r.program.back y)
  | .join l r _ _, a, D =>
    ∃ x ∈ l.program.keys, ∃ y ∈ r.program.keys,
      Row.join x y = a ∧ D = pair (l.program.back x) (r.program.back y) ∧
      l.recorded x (l.program.back x) ∧ r.recorded y (r.program.back y)
  | @Tree.sp H t p _ h, a, D =>
    ∃ n ∈ colors p, ∃ x ∈ h.program.keys,
      Row.sp t p (order H) (universal H.edge) x n = a ∧ D = wrap (install p n) (h.program.back x) ∧
      h.recorded x (h.program.back x)

theorem unit_decision (D : Mask Unit) : D () ↔ count D = 1 :=
  ⟨fun a ↦ count_one.mpr ⟨(),fun _ ↦ ⟨fun _ ↦ Subsingleton.elim _ _,
    fun e ↦ e.symm ▸ a⟩⟩,
   fun h ↦ (count_one.mp h).elim fun _ e ↦ (e ()).mpr (Subsingleton.elim _ _)⟩

theorem trace_exists {N : Net} (T : Tree N) (a : Row) (ha : a ∈ T.program.keys) :
    T.recorded a (T.program.back a) :=
  match T with
  | .empty => funext fun i ↦ nomatch i
  | .leaf =>
    have sz : a.d = count (Tree.leaf.program.back a) :=
      congrArg Stat.d (Tree.leaf.program.sound a ha)
    (unit_decision _).trans (congrArg (· = 1) sz.symm).to_iff
  | @Tree.disj L R l r _ _ =>
    (binary_pointer False l.program r.program Row.union uStat union_read
      (union_stat L.edge R.edge) ha).elim fun x hx ↦
        hx.2.elim fun y hy ↦ ⟨x,hx.1,y,hy.1,hy.2.1,hy.2.2,
          trace_exists l x hx.1,trace_exists r y hy.1⟩
  | @Tree.join L R l r pl pr =>
    have := pl
    have := pr
    (binary_pointer True l.program r.program Row.join jStat join_read
      (join_stat L.edge R.edge) ha).elim fun x hx ↦
        hx.2.elim fun y hy ↦ ⟨x,hx.1,y,hy.1,hy.2.1,hy.2.2,
          trace_exists l x hx.1,trace_exists r y hy.1⟩
  | .sp t p _ h =>
    (spider_pointer t p h.program ha).elim fun n hn ↦ hn.2.elim fun x hx ↦
      ⟨n,hn.1,x,hx.1,hx.2.1,hx.2.2,trace_exists h x hx.1⟩

theorem linear_size {v n : ℕ} (p : v+1 ≤ 2 * max 1 n) : v+n ≤ 3*(n+2) := by omega

theorem readback_size {N : Net} (T : Tree N) :
    T.nodes + order N ≤ 3*(order N+2) :=
  linear_size T.node_bound

theorem recover_answer {N : Net} {B : Type} (T : Tree N) (e : N.V ≃ B)
    (xs : List Bool) {d : ℕ} {D : Mask B}
    (ok : restore e (solveBits T.program xs) = some (d,D)) :
    ∃ r ∈ T.program.keys, r.d = d ∧ T.recorded r (T.program.back r) ∧
      D = push e (T.program.back r) :=
  match eq : solveBits T.program xs with
  | none => nomatch (congrArg (restore e) eq).symm.trans ok
  | some (v,F) =>
    have good : some (v,push e F) = some (d,D) := (congrArg (restore e) eq).symm.trans ok
    have k := Prod.mk.inj (Option.some.inj good)
    (root_pointer _ _ eq).elim fun r hr ↦
      ⟨r,hr.1,hr.2.1.trans k.1,trace_exists T r hr.1,
        k.2.symm.trans (congrArg (push e) hr.2.2.symm)⟩

end Placement
