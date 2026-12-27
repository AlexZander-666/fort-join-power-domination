import Tree

/-!
# Transport to the original input names
A legal decomposition supplies a bijection preserving and reflecting all edges.
-/
noncomputable section
open Classical
namespace Placement
variable {A B : Type} [Fintype A] [Fintype B] {G : Graph A} {H : Graph B}

def push (e : A ≃ B) (D : Mask A) : Mask B := fun j ↦ D (e.symm j)

def Corresponds (G : Graph A) (H : Graph B) (e : A ≃ B) : Prop :=
  ∀ i j, G i j ↔ H (e i) (e j)

omit [Fintype A] [Fintype B] in
theorem push_at (e : A ≃ B) (D : Mask A) (i : A) : push e D (e i) = D i :=
  congrArg D (e.symm_apply_apply i)

omit [Fintype A] [Fintype B] in
theorem push_onto (e : A ≃ B) (D : Mask B) : ∃ X, push e X = D :=
  ⟨fun i ↦ D (e i),funext fun j ↦ congrArg D (e.apply_symm_apply j)⟩

theorem count_push (e : A ≃ B) (D : Mask A) : count (push e D) = count D :=
  (Fintype.sum_equiv e (fun i ↦ ind (D i)) (fun j ↦ ind (push e D j))
    (fun i ↦ congrArg ind (push_at e D i).symm)).symm

theorem nbr_push {e : A ≃ B} (a : Corresponds G H e) (F : Mask A) (i : A) :
    nbr H (push e F) (e i) = nbr G F i :=
  (Fintype.sum_equiv e (fun j ↦ ind (G i j ∧ F j))
    (fun j ↦ ind (H (e i) j ∧ push e F j))
    (fun j ↦ congrArg ind (propext (and_congr (a i j) (push_at e F j).symm.to_iff)))).symm

theorem hit_push {e : A ≃ B} (a : Corresponds G H e) (D F : Mask A) :
    hit H (push e D) (push e F) = hit G D F :=
  (Fintype.sum_equiv e (fun i ↦ ind (D i ∧ touch G F i))
    (fun j ↦ ind (push e D j ∧ touch H (push e F) j))
    (fun i ↦ congrArg ind (propext (and_congr (push_at e D i).symm.to_iff
      (or_congr (push_at e F i).symm.to_iff (congrArg (0 < ·) (nbr_push a F i).symm).to_iff))))).symm

theorem fort_push {e : A ≃ B} (a : Corresponds G H e) (F : Mask A) :
    Fort H (push e F) ↔ Fort G F :=
  and_congr (congrArg (0 < ·) (count_push e F)).to_iff
    ⟨fun h i outside ↦ (congrArg (· ≠ 1) (nbr_push a F i)).mp
       (h (e i) fun q ↦ outside ((push_at e F i).mp q)),
     fun h j ↦ (e.surjective j).elim fun i hi ↦
       hi ▸ (show ¬push e F (e i) → nbr H (push e F) (e i) ≠ 1 from
        fun q ↦ (congrArg (· ≠ 1) (nbr_push a F i)).mpr (h i fun u ↦ q ((push_at e F i).mpr u)))⟩

theorem robust_push {e : A ≃ B} (a : Corresponds G H e) (g : Simple G)
    (h : Simple H) (D : Mask A) (k : ℕ) :
    Robust H (push e D) k ↔ Robust G D k :=
  (robust_iff h _ _).trans (Iff.trans
    ⟨fun safe F hf ↦ lt_of_lt_of_eq (safe _ ((fort_push a F).mpr hf)) (hit_push a D F),
     fun safe X ↦ (push_onto e X).elim fun F eq ↦ eq ▸
       (show Fort H (push e F) → k < hit H (push e D) (push e F) from
         fun u ↦ lt_of_lt_of_eq (safe F ((fort_push a F).mp u)) (hit_push a D F).symm)⟩
    (robust_iff g _ _).symm)

def restore (e : A ≃ B) : Option (ℕ × Mask A) → Option (ℕ × Mask B)
  | none => none
  | some (n,D) => some (n,push e D)

theorem restore_correct {e : A ≃ B} (a : Corresponds G H e) (g : Simple G)
    (h : Simple H) (k : ℕ) (o : Option (ℕ × Mask A)) :
    Winning G k o → Winning H k (restore e o) :=
  match o with
  | none => fun impossible ⟨X,safe⟩ ↦ (push_onto e X).elim fun D eq ↦
      impossible ⟨D,(robust_push a g h D k).mp (eq.symm ▸ safe)⟩
  | some (_n,D) => fun ok ↦
      ⟨(count_push e D).trans ok.1,(robust_push a g h D k).mpr ok.2.1,
       fun X safe ↦ (push_onto e X).elim fun E eq ↦
         (ok.2.2 E ((robust_push a g h E k).mp (eq.symm ▸ safe))).trans
           ((count_push e E).symm.trans (congrArg count eq)).le⟩

theorem named_tree_correct {N : Net} (T : Tree N) {e : N.V ≃ B}
    (a : Corresponds N.edge H e) (h : Simple H) (k : ℕ) :
    Winning H k (restore e (solve T.build k)) :=
  restore_correct a N.simple h k _ (tree_correct T k)

end Placement
