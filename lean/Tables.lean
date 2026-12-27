import Binary
import Cells

/-!
# Compression with witnesses
Indices belong to a finite candidate list. A retained key uses a single preimage.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A B J : Type} [Fintype A] [Fintype B]

structure Table (G : Graph A) where
  keys : Finset Stat
  place : Stat → Mask A
  sound : ∀ r ∈ keys, stat G (place r) = r
  cover : ∀ D, stat G D ∈ keys

variable {G : Graph A} {H : Graph B}

theorem Table.exact (T : Table G) : T.keys = allStats G :=
  Finset.ext fun r ↦
    ⟨fun h ↦ mem_allStats.mpr ⟨T.place r,T.sound r h⟩,
     fun h ↦ (mem_allStats.mp h).elim fun D e ↦ e ▸ T.cover D⟩

theorem Table.capacity (T : Table G) :
    T.keys.card ≤ (Fintype.card A + 1) * (3 * (Fintype.card A + 2)) :=
  (congrArg Finset.card T.exact).le.trans (number_keys G)

def collect (G : Graph A) (S : Finset J) (key : J → Stat) (back : J → Mask A)
    (sound : ∀ i ∈ S, stat G (back i) = key i)
    (complete : ∀ D, ∃ i ∈ S, key i = stat G D) : Table G :=
  { keys := S.image key
    place := fun r ↦ if h : r ∈ S.image key then back (choose (mem_image.mp h)) else noneM
    sound := fun _r hr ↦
      have p := choose_spec (mem_image.mp hr)
      (congrArg (stat G) (dif_pos hr)).trans ((sound _ p.1).trans p.2)
    cover := fun D ↦ mem_image.mpr (complete D) }

/-- Enumeration for a general factor, used for tree construction only at constant-size leaves. -/
def source (G : Graph A) : Table G :=
  collect G univ (stat G) id (fun _ _ ↦ rfl) (fun D ↦ ⟨D,mem_univ _,rfl⟩)

def binaryTable (j : Prop) (op : Stat → Stat → Stat) (L : Table G) (R : Table H)
    (law : ∀ D E, stat (glue j G H) (pair D E) = op (stat G D) (stat H E)) :
    Table (glue j G H) :=
  collect _ (L.keys ×ˢ R.keys)
    (fun q ↦ op q.1 q.2) (fun q ↦ pair (L.place q.1) (R.place q.2))
    (fun _q h ↦ (law _ _).trans (congrArg₂ op (L.sound _ (mem_product.mp h).1)
      (R.sound _ (mem_product.mp h).2)))
    (fun F ↦ (split_mask F).elim fun D h ↦ h.elim fun E e ↦
      ⟨(stat G D,stat H E),mem_product.mpr ⟨L.cover D,R.cover E⟩,
       (law D E).symm.trans (congrArg (stat _) e)⟩)

def unionTable (L : Table G) (R : Table H) : Table (glue False G H) :=
  binaryTable False uStat L R (union_stat G H)

def joinTable [Nonempty A] [Nonempty B] (L : Table G) (R : Table H) :
    Table (glue True G H) :=
  binaryTable True jStat L R (join_stat G H)

def box (J : Type) [Fintype J] (n : ℕ) : Finset (J → ℕ) :=
  (univ : Finset (J → Fin (n+1))).image (fun u i ↦ (u i).val)

theorem in_box [Fintype J] {m : J → ℕ} {n : ℕ} :
    m ∈ box J n ↔ ∀ i, m i ≤ n :=
  ⟨fun h ↦ (mem_image.mp h).elim fun u hu i ↦
     (congrFun hu.2 i).ge.trans (Nat.le_of_lt_succ (u i).isLt),
   fun h ↦ mem_image.mpr ⟨fun i ↦ ⟨m i,Nat.lt_succ_of_le (h i)⟩,mem_univ _,rfl⟩⟩

def colors (n : ℕ) : Finset (Bits → ℕ) :=
  (box Bits n).filter fun m ↦ ∑ i, m i = n

theorem actual_colors (d : A → Bits) : hist d ∈ colors (Fintype.card A) :=
  mem_filter.mpr ⟨in_box.mpr (fun _ ↦ count_le _),hist_mass d⟩

def paint (A : Type) [Fintype A] (n : Bits → ℕ) : A → Bits :=
  if h : ∑ a, n a = Fintype.card A then choose (hist_realize n h)
  else fun _ ↦ (False,False)

theorem paint_spec (A : Type) [Fintype A] {n : Bits → ℕ}
    (h : n ∈ colors (Fintype.card A)) : hist (paint A n) = n :=
  have mass := (mem_filter.mp h).2
  (congrArg hist (dif_pos mass)).trans (choose_spec (hist_realize n mass))

def spiderTable (I : Type) [Fintype I] (t : Prop) (R : Table G) :
    Table (spider (I := I) t G) :=
  collect _ (colors (Fintype.card I) ×ˢ R.keys)
    (fun q ↦ sStat t (Fintype.card A) (universal G) q.2 q.1)
    (fun q ↦ wrap (paint I q.1) (R.place q.2))
    (fun q h ↦ (spider_stat t G _ _).trans
      (congrArg₂ (sStat t (Fintype.card A) (universal G))
        (R.sound q.2 (mem_product.mp h).2) (paint_spec I (mem_product.mp h).1)))
    (fun F ↦ (unwrap F).elim fun d e ↦ e.elim fun D h ↦
      ⟨(hist d,stat G D),mem_product.mpr ⟨actual_colors d,R.cover D⟩,
        (spider_stat t G d D).symm.trans (congrArg (stat _) h)⟩)

end Placement
