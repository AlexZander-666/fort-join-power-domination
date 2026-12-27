import Forcing
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Joint profiles
The logic-facing representation stores threshold tests. Their finite encoding holds
two optional minima, both for the same installation.
-/
noncomputable section
open Classical Finset
namespace Placement

structure Stat where
  d : ℕ
  q : ℕ → ℕ → Prop

def Stat.safe (r : Stat) (k : ℕ) : Prop := ¬r.q 1 k ∧ ¬r.q 2 k

theorem Stat.eq_of {r s : Stat} (hd : r.d = s.d)
    (h : ∀ c k, r.q c k ↔ s.q c k) : r = s :=
  have hq := funext fun c ↦ funext fun k ↦ propext (h c k)
  match r, s, hd, hq with
  | ⟨_,_⟩, ⟨_,_⟩, rfl, rfl => rfl

variable {A : Type} [Fintype A] {G : Graph A} {D F : Mask A} {k c : ℕ}

def stat (G : Graph A) (D : Mask A) : Stat :=
  ⟨count D, fun c k ↦ ∃ F, Fort G F ∧ min 2 (count F) = c ∧ hit G D F ≤ k⟩

theorem class_cases (h : Fort G F) :
    min 2 (count F) = 1 ∨ min 2 (count F) = 2 :=
  have := h.1
  by omega

theorem query_cases (h : (stat G D).q c k) : c = 1 ∨ c = 2 :=
  h.elim fun _ t ↦ t.2.1 ▸ class_cases t.1

theorem query_mono {i : ℕ} (h : (stat G D).q c i) (hi : i ≤ k) :
    (stat G D).q c k :=
  h.elim fun F t ↦ ⟨F,t.1,t.2.1,t.2.2.trans hi⟩

theorem safe_iff (g : Simple G) (D : Mask A) (k : ℕ) :
    (stat G D).safe k ↔ Robust G D k :=
  Iff.trans
    ⟨fun good F hf ↦ Nat.lt_of_not_ge fun ge ↦
       (class_cases hf).elim (fun eq ↦ good.1 ⟨F,hf,eq,ge⟩)
         (fun eq ↦ good.2 ⟨F,hf,eq,ge⟩),
     fun safe ↦ ⟨fun ⟨F,hf,_,h⟩ ↦ Nat.not_lt_of_ge h (safe F hf),
       fun ⟨F,hf,_,h⟩ ↦ Nat.not_lt_of_ge h (safe F hf)⟩⟩
    (robust_iff g D k).symm

theorem hit_one (hf : Fort G F) (ho : min 2 (count F) = 1) :
    hit G D F ≤ 1 :=
  have one : count F = 1 := by omega
  have sub : ∀ x, D x ∧ touch G F x → F x := fun x hx ↦
    hx.2.elim id fun hp ↦ Classical.byContradiction fun outside ↦
      have upper : nbr G F x ≤ count F :=
        count_mono fun _ h ↦ h.2
      hf.2 x outside (Nat.le_antisymm (upper.trans one.le) hp)
  (count_mono sub).trans one.le

def test {n : ℕ} (a : Option (Fin (n+1))) (k : ℕ) : Prop :=
  ∃ i, a = some i ∧ i.val ≤ k

def code (n : ℕ) (P : ℕ → Prop) : Option (Fin (n+1)) :=
  if h : ∃ i, P i then
    if b : Nat.find h ≤ n then some ⟨Nat.find h, Nat.lt_succ_of_le b⟩ else none
  else none

theorem test_some {n : ℕ} (i : Fin (n+1)) : test (some i) k ↔ i.val ≤ k := by
  simp [test]

theorem test_code {n : ℕ} {P : ℕ → Prop}
    (step : ∀ {i j}, P i → i ≤ j → P j) (bounded : ∀ {i}, P i → P n) :
    test (code n P) k ↔ P k :=
  if h : ∃ i, P i then
    have b := Nat.find_min' h (bounded (Nat.find_spec h))
    have eq : code n P = some ⟨Nat.find h,Nat.lt_succ_of_le b⟩ :=
      (dif_pos h).trans (dif_pos b)
    (congrArg (fun o ↦ test o k) eq).to_iff.trans
      ((test_some _).trans
        ⟨fun le ↦ step (Nat.find_spec h) le, fun pk ↦ Nat.find_min' h pk⟩)
  else
    have eq : code n P = none := dif_neg h
    ⟨fun ⟨_,e,_⟩ ↦ (nomatch (eq.symm.trans e)),
      fun pk ↦ False.elim (h ⟨k,pk⟩)⟩

abbrev Key (n : ℕ) := Fin (n+1) × Option (Fin 2) × Option (Fin (n+1))

def decode {n : ℕ} (w : Key n) : Stat :=
  ⟨w.1.val, fun j t ↦ (j=1 ∧ test w.2.1 t) ∨ (j=2 ∧ test w.2.2 t)⟩

def encode (G : Graph A) (D : Mask A) : Key (Fintype.card A) :=
  ⟨⟨count D, Nat.lt_succ_of_le (count_le D)⟩,code 1 ((stat G D).q 1),
     code (Fintype.card A) ((stat G D).q 2)⟩

theorem decode_encode (G : Graph A) (D : Mask A) :
    decode (encode G D) = stat G D :=
  Stat.eq_of rfl fun _j t ↦
    have single : test (code 1 ((stat G D).q 1)) t ↔ (stat G D).q 1 t :=
      test_code query_mono (fun ⟨F,hf,eq,_⟩ ↦ ⟨F,hf,eq,hit_one hf eq⟩)
    have multi : test (code (Fintype.card A) ((stat G D).q 2)) t ↔ (stat G D).q 2 t :=
      test_code query_mono (fun ⟨F,hf,eq,_⟩ ↦ ⟨F,hf,eq,count_le _⟩)
    ⟨fun h ↦ h.elim (fun a ↦ a.1.symm ▸ single.mp a.2) (fun a ↦ a.1.symm ▸ multi.mp a.2),
     fun h ↦ (query_cases h).elim
       (fun e ↦ Or.inl ⟨e,single.mpr (e ▸ h)⟩)
       (fun e ↦ Or.inr ⟨e,multi.mpr (e ▸ h)⟩)⟩

theorem key_card (n : ℕ) :
    Fintype.card (Key n) = (n+1)*(3*(n+2)) := by
  simp [Key, Fintype.card_prod, Fintype.card_option]

/-- Semantic range, used for correctness. Constructive transitions need only the child tables. -/
def allStats (G : Graph A) : Finset Stat :=
  univ.image (stat G)

theorem mem_allStats {r : Stat} : r ∈ allStats G ↔ ∃ D, stat G D = r :=
  mem_image.trans (exists_congr fun d ↦ and_iff_right (mem_univ d))

theorem number_keys (G : Graph A) :
    (allStats G).card ≤ (Fintype.card A + 1) * (3*(Fintype.card A + 2)) :=
  have sub : allStats G ⊆ (univ : Finset (Key (Fintype.card A))).image decode :=
    fun _ hr ↦ (mem_allStats.mp hr).elim fun d e ↦
      mem_image.mpr ⟨encode G d,mem_univ _,(decode_encode G d).trans e⟩
  (card_le_card sub).trans (card_image_le.trans (card_univ.trans (key_card _)).le)

end Placement
