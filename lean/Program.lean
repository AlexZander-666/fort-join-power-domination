import Paint

/-!
# A finite numerical table with a reconstruction function
The proof deliberately works with arbitrary representatives of duplicate numerical keys.
-/
noncomputable section
open Classical Finset
namespace Placement

theorem val_identical {a b : Val} (h : ∀ k, valLE a k ↔ valLE b k) : a = b :=
  match a,b with
  | none,none => rfl
  | none,some y => False.elim (no_val ((h y).mpr (some_val.mpr le_rfl)))
  | some x,none => False.elim (no_val ((h x).mp (some_val.mpr le_rfl)))
  | some x,some y =>
      congrArg some (Nat.le_antisymm
        (some_val.mp ((h y).mpr (some_val.mpr le_rfl)))
        (some_val.mp ((h x).mp (some_val.mpr le_rfl))))

theorem read_injective : Function.Injective Row.read :=
  fun a b h ↦
    have e1 := val_identical fun k ↦ (row_one a k).symm.trans
      ((congrArg (fun r : Stat ↦ r.q 1 k) h).to_iff.trans (row_one b k))
    have e2 := val_identical fun k ↦ (row_two a k).symm.trans
      ((congrArg (fun r : Stat ↦ r.q 2 k) h).to_iff.trans (row_two b k))
    have e0 : a.d = b.d := congrArg Stat.d h
    match a,b,e0,e1,e2 with
    | ⟨_,_,_⟩,⟨_,_,_⟩,rfl,rfl,rfl => rfl

def liftVal {n : ℕ} (v : Option (Fin (n+1))) : Val := v.map Fin.val

theorem liftVal_iff {n : ℕ} (v : Option (Fin (n+1))) (k : ℕ) :
    valLE (liftVal v) k ↔ test v k :=
  match v with
  | none => ⟨fun h ↦ False.elim (no_val h),fun ⟨_,h,_⟩ ↦ (nomatch h)⟩
  | some i => some_val.trans (test_some i).symm

def fromKey {n : ℕ} (k : Key n) : Row := ⟨k.1.val,liftVal k.2.1,liftVal k.2.2⟩

theorem fromKey_read {n : ℕ} (k : Key n) : (fromKey k).read = decode k :=
  Stat.eq_of rfl fun _ b ↦ or_congr (and_congr Iff.rfl (liftVal_iff k.2.1 b))
    (and_congr Iff.rfl (liftVal_iff k.2.2 b))

variable {A B J : Type} [Fintype A] [Fintype B] {G : Graph A} {H : Graph B}

structure Book (G : Graph A) where
  keys : Finset Row
  back : Row → Mask A
  sound : ∀ r ∈ keys, r.read = stat G (back r)
  cover : ∀ D, ∃ r ∈ keys, r.read = stat G D

theorem Book.capacity (T : Book G) : T.keys.card ≤
    (Fintype.card A+1) * (3*(Fintype.card A+2)) :=
  have sub : T.keys.image Row.read ⊆ allStats G := fun _ h ↦
    (mem_image.mp h).elim fun r hr ↦
      mem_allStats.mpr ⟨T.back r,(T.sound _ hr.1).symm.trans hr.2⟩
  (card_image_of_injective T.keys read_injective).ge.trans
    ((card_le_card sub).trans (number_keys G))

def store (G : Graph A) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (sound : ∀ i ∈ S, (write i).read = stat G (back i))
    (cover : ∀ D, ∃ i ∈ S, (write i).read = stat G D) : Book G :=
  { keys := S.image write
    back := fun r ↦ if h : r ∈ S.image write then back (choose (mem_image.mp h)) else noneM
    sound := fun r hr ↦
      have a := choose_spec (mem_image.mp hr)
      (congrArg Row.read a.2).symm.trans
        ((sound _ a.1).trans (congrArg (stat G) (show
          (if h : r ∈ S.image write then back (choose (mem_image.mp h)) else noneM) =
            back (choose (mem_image.mp hr)) from dif_pos hr)).symm)
    cover := fun D ↦ (cover D).elim fun i hi ↦ ⟨write i,mem_image.mpr ⟨i,hi.1,rfl⟩,hi.2⟩ }

def baseBook (G : Graph A) : Book G :=
  store _ univ (fun D ↦ fromKey (encode G D)) id
    (fun D _ ↦ (fromKey_read _).trans (decode_encode G D))
    (fun D ↦ ⟨D,mem_univ _,(fromKey_read _).trans (decode_encode G D)⟩)

def twoBooks (j : Prop) (L : Book G) (R : Book H) (op : Row → Row → Row)
    (opS : Stat → Stat → Stat) (num : ∀ a b, (op a b).read = opS a.read b.read)
    (law : ∀ D E, stat (glue j G H) (pair D E) = opS (stat G D) (stat H E)) :
    Book (glue j G H) :=
  store _ (L.keys ×ˢ R.keys)
    (fun q ↦ op q.1 q.2) (fun q ↦ pair (L.back q.1) (R.back q.2))
    (fun q h ↦ (num q.1 q.2).trans
      ((congrArg₂ opS (L.sound q.1 (mem_product.mp h).1)
        (R.sound q.2 (mem_product.mp h).2)).trans (law _ _).symm))
    (fun F ↦ (split_mask F).elim fun D h ↦ h.elim fun E e ↦
      (L.cover D).elim fun a ha ↦ (R.cover E).elim fun b hb ↦
      ⟨(a,b),mem_product.mpr ⟨ha.1,hb.1⟩,(num a b).trans
        ((congrArg₂ opS ha.2 hb.2).trans ((law D E).symm.trans (congrArg (stat _) e)))⟩)

def joinBooks [Nonempty A] [Nonempty B] (L : Book G) (R : Book H) :
    Book (glue True G H) :=
  twoBooks True L R Row.join jStat join_read (join_stat G H)

def unionBooks (L : Book G) (R : Book H) :
    Book (glue False G H) :=
  twoBooks False L R Row.union uStat union_read (union_stat G H)

def spBook (t : Prop) (p : ℕ) (T : Book G) : Book (spider (I := Fin p) t G) :=
  store _ (colorRange p ×ˢ T.keys)
    (fun q ↦ Row.sp t p (Fintype.card A) (universal G) q.2 q.1)
    (fun q ↦ wrap (install p q.1) (T.back q.2))
    (fun q h ↦
      have mem : q.1 ∈ colors p := colorRange_eq p ▸ (mem_product.mp h).1
      (spider_read t _ _ q.2 mem).trans
        ((congrArg₂ (sStat t _ _) (T.sound _ (mem_product.mp h).2)
          (install_hist mem).symm).trans (spider_stat _ _ _ _).symm))
    (fun F ↦ (unwrap F).elim fun d e ↦ e.elim fun D h ↦ (T.cover D).elim fun r hr ↦
      have mem : hist d ∈ colors p :=
        (congrArg (fun j ↦ hist d ∈ colors j) (Fintype.card_fin p)).mp (actual_colors d)
      ⟨(hist d,r),mem_product.mpr ⟨(colorRange_eq p).symm ▸ mem,hr.1⟩,
        (spider_read t _ _ r mem).trans
          ((congrArg (fun s ↦ sStat t _ _ s (hist d)) hr.2).trans
            ((spider_stat t G d D).symm.trans (congrArg (stat _) h)))⟩)

def Tree.program {N : Net} : Tree N → Book N.edge
  | .empty => baseBook _
  | .leaf => baseBook _
  | .disj l r _ _ => unionBooks l.program r.program
  | .join l r nl nr =>
    have := nl
    have := nr
    joinBooks l.program r.program
  | .sp t p _ h => spBook t p h.program

theorem row_safe (r : Row) (k : ℕ) :
    (¬valLE r.one k ∧ ¬valLE r.many k) ↔ r.read.safe k :=
  and_congr (not_congr (row_one r k).symm) (not_congr (row_two r k).symm)

def shortlist (T : Book G) (k : ℕ) : Finset Row :=
  T.keys.filter fun r ↦ ¬valLE r.one k ∧ ¬valLE r.many k

def answer (T : Book G) (k : ℕ) : Option (ℕ × Mask A) :=
  if h : (shortlist T k).Nonempty then
    let r := choose (exists_min_image (shortlist T k) Row.d h)
    some (r.d,T.back r)
  else none

theorem offered (g : Simple G) (T : Book G) {k : ℕ} {D : Mask A} (h : Robust G D k) :
    ∃ r ∈ shortlist T k, r.d = count D :=
  (T.cover D).elim fun r a ↦
    have safe := (safe_iff g D k).mpr h
    have ok := (congrArg (fun q : Stat ↦ q.safe k) a.2).mpr safe
    ⟨r,mem_filter.mpr ⟨a.1,(row_safe r k).mpr ok⟩,congrArg Stat.d a.2⟩

theorem answer_correct (g : Simple G) (T : Book G) (k : ℕ) :
    Winning G k (answer T k) :=
  if h : (shortlist T k).Nonempty then
    let q := exists_min_image (shortlist T k) Row.d h
    let r := choose q
    have best := choose_spec q
    have sel := mem_filter.mp best.1
    have correct := T.sound r sel.1
    have safe := (congrArg (fun s : Stat ↦ s.safe k) correct).mp ((row_safe _ _).mp sel.2)
    have ok : Winning G k (some (r.d,T.back r)) :=
      ⟨congrArg Stat.d correct.symm,(safe_iff g _ _).mp safe,fun _E he ↦
        (offered g T he).elim fun w hw ↦ (best.2 w hw.1).trans hw.2.le⟩
    (congrArg (Winning G k) (show answer T k = some (r.d,T.back r) from dif_pos h)).mpr ok
  else
    have impossible : Winning G k none :=
      fun ⟨_,hd⟩ ↦ (offered g T hd).elim fun r hr ↦ h ⟨r,hr.1⟩
    (congrArg (Winning G k) (show answer T k = none from dif_neg h)).mpr impossible

theorem program_correct {N : Net} (T : Tree N) {e : N.V ≃ B}
    (a : Corresponds N.edge H e) (h : Simple H) (k : ℕ) :
    Winning H k (restore e (answer T.program k)) :=
  restore_correct a N.simple h k _ (answer_correct N.simple T.program k)

theorem program_join [Nonempty A] [Nonempty B] (g : Simple G) (h : Simple H)
    (L : Book G) (R : Book H) (k : ℕ) :
    Winning (glue True G H) k (answer (joinBooks L R) k) :=
  answer_correct (simple_glue g h True) _ _

end Placement
