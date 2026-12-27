import Tables
import Mathlib.Data.Finset.Max

/-!
# Typed decomposition trees
Every vertex is named by its path. A head may be empty. No well-formedness condition
is imposed on the internal structure of an arbitrary join factor.
-/
noncomputable section
open Classical Finset
namespace Placement

structure Net where
  V : Type
  fin : Fintype V
  edge : Graph V
  simple : Simple edge

attribute [instance] Net.fin

def edgeless (A : Type) [Fintype A] : Net :=
  ⟨A,inferInstance,fun _ _ ↦ False,⟨fun _ ↦ id,fun _ _ ↦ id⟩⟩

def combine (j : Prop) (L R : Net) : Net :=
  ⟨L.V ⊕ R.V,inferInstance,glue j L.edge R.edge,simple_glue L.simple R.simple j⟩

def attachHead (t : Prop) (p : ℕ) (H : Net) : Net :=
  ⟨SV (Fin p) H.V,inferInstance,spider t H.edge,simple_spider H.simple t⟩

inductive Tree : Net → Type 1 where
  | empty : Tree (edgeless Empty)
  | leaf : Tree (edgeless Unit)
  | disj {L R : Net} (l : Tree L) (r : Tree R)
      (_ : Nonempty L.V) (_ : Nonempty R.V) : Tree (combine False L R)
  | join {L R : Net} (l : Tree L) (r : Tree R)
      (_ : Nonempty L.V) (_ : Nonempty R.V) : Tree (combine True L R)
  | sp {H : Net} (t : Prop) (p : ℕ) (_ : 2 ≤ p) (h : Tree H) : Tree (attachHead t p H)

def Tree.build {N : Net} : Tree N → Table N.edge
  | .empty => source _
  | .leaf => source _
  | .disj l r _ _ => unionTable l.build r.build
  | .join l r p q =>
    have := p
    have := q
    joinTable l.build r.build
  | .sp t p _ h => spiderTable (Fin p) t h.build

variable {A : Type} [Fintype A] {G : Graph A}

def Winning (G : Graph A) (k : ℕ) (out : Option (ℕ × Mask A)) : Prop :=
  match out with
  | none => ¬∃ D, Robust G D k
  | some (d,D) => count D = d ∧ Robust G D k ∧ ∀ E, Robust G E k → d ≤ count E

def eligible (T : Table G) (k : ℕ) := T.keys.filter fun r ↦ r.safe k

def solve (T : Table G) (k : ℕ) : Option (ℕ × Mask A) :=
  if h : (eligible T k).Nonempty then
    let r := choose (exists_min_image (eligible T k) Stat.d h)
    some (r.d,T.place r)
  else none

theorem solve_correct (g : Simple G) (T : Table G) (k : ℕ) : Winning G k (solve T k) :=
  have enters : ∀ D, Robust G D k → stat G D ∈ eligible T k :=
    fun D h ↦ mem_filter.mpr ⟨T.cover D,(safe_iff g D k).mpr h⟩
  if h : (eligible T k).Nonempty then
    let q := exists_min_image (eligible T k) Stat.d h
    let r := choose q
    have best := choose_spec q
    have a := mem_filter.mp best.1
    have s := T.sound r a.1
    have hs : (stat G (T.place r)).safe k :=
      (congrArg (fun w ↦ Stat.safe w k) s).mpr a.2
    have good : Winning G k (some (r.d,T.place r)) :=
      ⟨congrArg Stat.d s,(safe_iff g _ _).mp hs,fun E he ↦ best.2 _ (enters E he)⟩
    (congrArg (Winning G k) (show solve T k = some (r.d,T.place r) from dif_pos h)).mpr good
  else
    have bad : Winning G k none := fun ⟨D,hd⟩ ↦ h ⟨_,enters D hd⟩
    (congrArg (Winning G k) (show solve T k = none from dif_neg h)).mpr bad

theorem tree_correct {N : Net} (T : Tree N) (k : ℕ) :
    Winning N.edge k (solve T.build k) :=
  solve_correct N.simple T.build k

theorem join_correct {B : Type} [Fintype B] [Nonempty A] [Nonempty B] {H : Graph B}
    (g : Simple G) (h : Simple H) (L : Table G) (R : Table H) (k : ℕ) :
    Winning (glue True G H) k (solve (joinTable L R) k) :=
  solve_correct (simple_glue g h True) (joinTable L R) k

theorem infeasible_iff (g : Simple G) (T : Table G) (k : ℕ) :
    solve T k = none ↔ ¬∃ D, Robust G D k :=
  have h := solve_correct g T k
  ⟨fun e ↦ (congrArg (Winning G k) e).mp h,
   fun bad ↦ match eq : solve T k with
    | none => rfl
    | some (_n,D) => False.elim (bad ⟨D,((congrArg (Winning G k) eq).mp h).2.1⟩)⟩

end Placement
