import Forcing

/-!
# Order of propagation
An arbitrary maximal sequence ends at the same outstanding set.
-/
noncomputable section
open Classical
namespace Placement
variable {A : Type} [Fintype A] {G : Graph A} {F R B : Mask A} {s : ℕ}

theorem stuck (G : Graph A) (F : Mask A) :
    Adm G F ↔ ¬∃ a b, ¬F a ∧ Lone G F a b :=
  ⟨fun h ⟨a,b,p,q⟩ ↦ h a p (count_one.mpr ⟨b,q⟩),
   fun h a p q ↦ (count_one.mp q).elim fun b u ↦ h ⟨a,b,p,u⟩⟩

inductive Finish (G : Graph A) : Mask A → Mask A → ℕ → Prop where
  | done {F : Mask A} : Adm G F → Finish G F F 0
  | force {F R : Mask A} {a b : A} {s : ℕ} : ¬ F a → Lone G F a b →
      Finish G (drop F b) R s → Finish G F R (s+1)

theorem finish_exists (G : Graph A) (F : Mask A) : ∃ R s, Finish G F R s :=
  if h : Adm G F then ⟨F,0,.done h⟩ else
    (not_not.mp (mt (stuck G F).mpr h)).elim fun a pa ↦ pa.elim fun b hb ↦
      (finish_exists G (drop F b)).elim fun R hr ↦ hr.elim fun s t ↦
        ⟨R,s+1,Finish.force hb.1 hb.2 t⟩
termination_by count F
decreasing_by exact count_strict (fun _ hx ↦ hx.1) ((hb.2 b).mpr rfl).2 (fun v ↦ v.2 rfl)

theorem terminal {F R : Mask A} {s : ℕ} (t : Finish G F R s) :
    Adm G R ∧ Sub R F ∧ s ≤ count F :=
  match t with
  | .done h => ⟨h,fun _ u ↦ u,Nat.zero_le _⟩
  | @Finish.force _ _ _ F _ _ b _ _ h l =>
    have f := terminal l
    have lt : count (drop F b) < count F := count_strict (fun _ hx ↦ hx.1) ((h _).mpr rfl).2 (fun v ↦ v.2 rfl)
    ⟨f.1,fun x u ↦ (f.2.1 x u).1,Nat.succ_le_of_lt (lt_of_le_of_lt f.2.2 lt)⟩

theorem protected_rest {F R : Mask A} {s : ℕ} (t : Finish G F R s) (b : Adm G B) (sub : Sub B F) : Sub B R :=
  match t with
  | .done _ => sub
  | .force sa h l => protected_rest l b (avoid_forced sa h b sub)

theorem same_end {R' : Mask A} {s' : ℕ} (a : Finish G F R s) (b : Finish G F R' s') :
    R = R' :=
  funext fun i ↦ propext
    ⟨protected_rest b (terminal a).1 (terminal a).2.1 i,
     protected_rest a (terminal b).1 (terminal b).2.1 i⟩

theorem any_order (t : Finish G F R s) : Clears G F ↔ count R = 0 :=
  ⟨fun c ↦ Nat.eq_zero_of_not_pos fun p ↦
    clear_avoids c ⟨p,(terminal t).1⟩ (terminal t).2.1,
   fun z ↦ no_fort_clears fun _B h sub ↦
     Nat.not_lt_of_ge ((count_mono (protected_rest t h.2 sub)).trans z.le) h.1⟩

theorem arbitrary_forces (G : Graph A) (D : Mask A) (k : ℕ) :
    Robust G D k ↔ ∀ U, Sub U D → count U ≤ k →
      ∀ R s, Finish G (fun x ↦ ¬touch G (fun y ↦ D y ∧ ¬U y) x) R s → count R = 0 :=
  ⟨fun h U p q _ _ t ↦ (any_order t).mp (h U p q),
   fun h U p q ↦ (finish_exists G (fun x ↦ ¬touch G (fun y ↦ D y ∧ ¬U y) x)).elim
    fun _ t ↦ t.elim fun _ a ↦ (any_order a).mpr (h U p q _ _ a)⟩

end Placement
