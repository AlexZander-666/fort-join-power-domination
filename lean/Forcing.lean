import Counts

/-!
# Power domination and failure witnesses
An execution is a finite sequence of legal single forces on the outstanding vertices.
-/
noncomputable section
open Classical
namespace Placement

abbrev Graph (A : Type) := A → A → Prop
abbrev Mask (A : Type) := A → Prop

variable {A : Type} {G : Graph A} {F B D : Mask A}

/-- No loops and adjacency in both directions. -/
def Simple (G : Graph A) : Prop :=
  (∀ x, ¬G x x) ∧ (∀ x y, G x y → G y x)

def Sub (p q : Mask A) : Prop := ∀ x, p x → q x

def drop (F : Mask A) (b : A) : Mask A := fun x ↦ F x ∧ x ≠ b

def Lone (G : Graph A) (F : Mask A) (a b : A) : Prop :=
  ∀ x, G a x ∧ F x ↔ x = b

variable [Fintype A]

def nbr (G : Graph A) (F : Mask A) (x : A) : ℕ := count fun y ↦ G x y ∧ F y

def touch (G : Graph A) (F : Mask A) : Mask A := fun x ↦ F x ∨ 0 < nbr G F x

def Adm (G : Graph A) (F : Mask A) : Prop := ∀ x, ¬ F x → nbr G F x ≠ 1

def Fort (G : Graph A) (F : Mask A) : Prop := 0 < count F ∧ Adm G F

def hit (G : Graph A) (D F : Mask A) : ℕ := count fun x ↦ D x ∧ touch G F x

inductive Clears (G : Graph A) : Mask A → Prop where
  | done {F : Mask A} : count F = 0 → Clears G F
  | force {F : Mask A} {a b : A} : ¬ F a → Lone G F a b → Clears G (drop F b) → Clears G F

def Power (G : Graph A) (D : Mask A) : Prop := Clears G (fun x ↦ ¬touch G D x)

def Robust (G : Graph A) (D : Mask A) (k : ℕ) : Prop :=
  ∀ U, Sub U D → count U ≤ k → Power G (fun x ↦ D x ∧ ¬U x)

theorem avoid_forced {a b : A} (sa : ¬F a) (h : Lone G F a b)
    (adm : Adm G B) (sub : Sub B F) : Sub B (drop F b) :=
  have hb : ¬B b := fun bb ↦ adm a (fun u ↦ sa (sub a u)) (count_one.mpr
    ⟨b, fun x ↦ ⟨fun u ↦ (h x).mp ⟨u.1,sub x u.2⟩,
      fun eq ↦ ⟨((h x).mpr eq).1, eq.symm ▸ bb⟩⟩⟩)
  fun x hx ↦ ⟨sub x hx, fun eq ↦ hb (eq ▸ hx)⟩

theorem clear_avoids {F : Mask A} (c : Clears G F) (hf : Fort G B) (sub : Sub B F) : False :=
  match c with
  | .done z => (Nat.not_lt_of_ge ((count_mono sub).trans z.le)) hf.1
  | .force sa h tail => clear_avoids tail hf (avoid_forced sa h hf.2 sub)

theorem no_fort_clears {F : Mask A}
    (h : ∀ B, Fort G B → Sub B F → False) : Clears G F :=
  if z : count F = 0 then .done z else
    have bad : ¬Adm G F :=
      fun hf ↦ h F ⟨Nat.pos_of_ne_zero z, hf⟩ (fun _ u ↦ u)
    (not_forall.mp bad).elim fun a ha ↦
      have q := Classical.not_imp.mp ha
      (count_one.mp (not_not.mp q.2)).elim fun b hb ↦
        Clears.force q.1 hb (no_fort_clears (F := drop F b)
          fun B hf sub ↦ h B hf fun x hx ↦ (sub x hx).1)
termination_by count F
decreasing_by exact count_strict (fun _ hx ↦ hx.1) ((hb b).mpr rfl).2 (fun v ↦ v.2 rfl)

theorem touch_iff (G : Graph A) (F : Mask A) (x : A) :
    touch G F x ↔ F x ∨ ∃ y, G x y ∧ F y :=
  or_congr Iff.rfl count_pos

theorem touch_flip (g : Simple G) {x : A} (dx : D x) (tx : touch G B x) :
    ∃ y, B y ∧ touch G D y :=
  ((touch_iff G B x).mp tx).elim (fun bx ↦ ⟨x,bx,.inl dx⟩)
    fun h ↦ h.elim fun y q ↦
      ⟨y,q.2,(touch_iff G D y).mpr (.inr ⟨x,g.2 x y q.1,dx⟩)⟩

theorem hit_zero (g : Simple G) :
    hit G D B = 0 ↔ Sub B (fun x ↦ ¬touch G D x) :=
  ⟨fun z _y hy ty ↦ (touch_flip g hy ty).elim fun x t ↦ (count_zero.mp z) x t,
   fun h ↦ count_zero.mpr fun _x t ↦
     (touch_flip g t.1 t.2).elim fun y q ↦ h y q.1 q.2⟩

theorem robust_iff (g : Simple G) (D : Mask A) (k : ℕ) :
    Robust G D k ↔ ∀ F, Fort G F → k < hit G D F :=
  ⟨fun safe F hf ↦ Nat.lt_of_not_ge fun cheap ↦
     let U := fun x ↦ D x ∧ touch G F x
     clear_avoids (safe U (fun _ h ↦ h.1) cheap) hf
       ((hit_zero g).mp (count_zero.mpr fun _ h ↦ h.1.2 ⟨h.1.1,h.2⟩)),
   fun all U _ small ↦ no_fort_clears fun F hf sub ↦
     have avoid := count_zero.mp ((hit_zero g).mpr sub)
     have cover : Sub (fun x ↦ D x ∧ touch G F x) U :=
       fun x hx ↦ Classical.byContradiction fun h ↦ avoid x ⟨⟨hx.1,h⟩,hx.2⟩
     Nat.not_lt_of_ge ((count_mono cover).trans small) (all F hf)⟩

theorem hit_le (G : Graph A) (D F : Mask A) : hit G D F ≤ count D :=
  count_mono fun _ h ↦ h.1

theorem full_adm (G : Graph A) : Adm G (fun _ ↦ True) :=
  fun _ h ↦ False.elim (h trivial)

theorem full_fort [Nonempty A] (G : Graph A) : Fort G (fun _ ↦ True) :=
  ⟨count_pos.mpr (Nonempty.elim inferInstance fun x ↦ ⟨x,trivial⟩), full_adm G⟩

theorem robust_lt [Nonempty A] (g : Simple G) {k : ℕ} (h : Robust G D k) :
    k < count D :=
  lt_of_lt_of_le ((robust_iff g D k).mp h _ (full_fort G)) (hit_le G D _)

theorem infeasible [Nonempty A] (g : Simple G) {k : ℕ} (h : Fintype.card A ≤ k) :
    ¬∃ D, Robust G D k :=
  fun ⟨D,hs⟩ ↦ Nat.not_lt_of_ge ((count_le D).trans h) (robust_lt g hs)

end Placement
