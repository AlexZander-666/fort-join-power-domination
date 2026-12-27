import FiniteTest

/-!
# Numerical records
None is the missing minimum. In particular some 0 is not an empty class.
-/
noncomputable section
open Classical Finset
namespace Placement

abbrev Val := Option ℕ

def valLE (a : Val) (k : ℕ) : Prop := ∃ i, a = some i ∧ i ≤ k

def lower : Val → Val → Val
  | none, v => v
  | v, none => v
  | some a, some b => some (min a b)

def total : Val → Val → Val
  | some a, some b => some (a+b)
  | _, _ => none

theorem no_val {k : ℕ} : ¬valLE none k :=
  fun ⟨_,h,_⟩ ↦ nomatch h

theorem some_val {a k : ℕ} : valLE (some a) k ↔ a ≤ k :=
  ⟨fun ⟨_,e,l⟩ ↦ (Option.some.inj e).le.trans l,fun l ↦ ⟨a,rfl,l⟩⟩

theorem lower_iff (a b : Val) (k : ℕ) :
    valLE (lower a b) k ↔ valLE a k ∨ valLE b k :=
  match a,b with
  | none,_ => (or_iff_right no_val).symm
  | some _,none => (or_iff_left no_val).symm
  | some _,some _ => some_val.trans
    (min_le_iff.trans (or_congr some_val.symm some_val.symm))

theorem total_iff (a b : Val) (k : ℕ) :
    valLE (total a b) k ↔ ∃ i j, valLE a i ∧ valLE b j ∧ i + j ≤ k :=
  match a,b with
  | none,_ => ⟨fun h ↦ False.elim (no_val h),fun ⟨_,_,u,_,_⟩ ↦ False.elim (no_val u)⟩
  | some _,none => ⟨fun h ↦ False.elim (no_val h),fun ⟨_,_,_,u,_⟩ ↦ False.elim (no_val u)⟩
  | some x,some y =>
    ⟨fun h ↦ ⟨x,y,some_val.mpr le_rfl,some_val.mpr le_rfl,some_val.mp h⟩,
     fun ⟨_,_,v,w,l⟩ ↦ some_val.mpr ((Nat.add_le_add (some_val.mp v) (some_val.mp w)).trans l)⟩

theorem add_right (v : Val) (b k : ℕ) :
    valLE (total v (some b)) k ↔ ∃ i, valLE v i ∧ i + b ≤ k :=
  (total_iff _ _ _).trans
    ⟨fun ⟨i,_,p,q,h⟩ ↦ ⟨i,p,(Nat.add_le_add_left (some_val.mp q) i).trans h⟩,
     fun ⟨i,p,h⟩ ↦ ⟨i,b,p,some_val.mpr le_rfl,h⟩⟩

theorem add_left (v : Val) (a k : ℕ) :
    valLE (total (some a) v) k ↔ ∃ i, valLE v i ∧ a + i ≤ k :=
  (total_iff _ _ _).trans
    ⟨fun ⟨_,i,p,q,h⟩ ↦ ⟨i,q,(Nat.add_le_add_right (some_val.mp p) i).trans h⟩,
     fun ⟨i,q,h⟩ ↦ ⟨a,i,some_val.mpr le_rfl,q,h⟩⟩

structure Row where
  d : ℕ
  one : Val
  many : Val

def Row.read (w : Row) : Stat :=
  ⟨w.d, fun c k ↦ (c=1 ∧ valLE w.one k) ∨ (c=2 ∧ valLE w.many k)⟩

theorem row_one (w : Row) (k : ℕ) : w.read.q 1 k ↔ valLE w.one k := by
  simp [Row.read]

theorem row_two (w : Row) (k : ℕ) : w.read.q 2 k ↔ valLE w.many k := by
  simp [Row.read]

theorem read_ext {w : Row} {r : Stat} (size : w.d = r.d)
    (kinds : ∀ c k, r.q c k → c = 1 ∨ c = 2)
    (one : ∀ k, valLE w.one k ↔ r.q 1 k)
    (two : ∀ k, valLE w.many k ↔ r.q 2 k) : w.read = r :=
  Stat.eq_of size fun c k ↦
    ⟨fun h ↦ h.elim (fun t ↦ t.1.symm ▸ (one k).mp t.2)
        (fun t ↦ t.1.symm ▸ (two k).mp t.2),
     fun h ↦ (kinds c k h).elim
       (fun e ↦ Or.inl ⟨e,(one k).mpr (e ▸ h)⟩)
       (fun e ↦ Or.inr ⟨e,(two k).mpr (e ▸ h)⟩)⟩

def Row.join (a b : Row) : Row :=
  ⟨a.d + b.d,none,lower (some (a.d+b.d))
    (lower (total a.many (some b.d)) (total (some a.d) b.many))⟩

def Row.union (a b : Row) : Row :=
  ⟨a.d+b.d,lower a.one b.one,lower a.many (lower b.many (total a.one b.one))⟩

theorem join_read (a b : Row) : (Row.join a b).read = jStat a.read b.read :=
  read_ext rfl (fun _ _ h ↦ Or.inr h.1)
    (fun _ ↦ ⟨fun h ↦ False.elim (no_val h),fun h ↦ (nomatch h.1)⟩)
    (fun _k ↦ (lower_iff _ _ _).trans
      ((or_congr some_val ((lower_iff _ _ _).trans (or_congr
        ((add_right _ _ _).trans (exists_congr fun i ↦ and_congr (row_two a i).symm Iff.rfl))
        ((add_left _ _ _).trans (exists_congr fun i ↦ and_congr (row_two b i).symm Iff.rfl))))).trans
        (and_iff_right rfl).symm))

theorem row_kinds {a : Row} {c k : ℕ} (h : a.read.q c k) : c = 1 ∨ c = 2 :=
  h.elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1)

theorem union_read (a b : Row) : (Row.union a b).read = uStat a.read b.read :=
  read_ext rfl (fun _ _ h ↦ h.elim row_kinds
      (fun p ↦ p.elim row_kinds (fun v ↦ Or.inr v.1)))
    (fun k ↦ (lower_iff _ _ _).trans
      (or_congr (row_one a k).symm
        ((row_one b k).symm.trans (or_iff_left (fun v ↦ (nomatch v.1))).symm)))
    (fun k ↦ (lower_iff _ _ _).trans
      (or_congr (row_two a k).symm ((lower_iff _ _ _).trans
        (or_congr (row_two b k).symm (Iff.trans
          ((total_iff _ _ _).trans (exists_congr fun i ↦ exists_congr fun j ↦
            and_congr (row_one a i).symm (and_congr (row_one b j).symm Iff.rfl)))
          (and_iff_right rfl).symm)))))

def allow (p : Prop) (v : Val) : Val := if p then v else none

theorem allow_iff (p : Prop) (v : Val) (k : ℕ) :
    valLE (allow p v) k ↔ p ∧ valLE v k :=
  if h : p then
    (congrArg (fun x ↦ valLE x k) (show allow p v = v from if_pos h)).to_iff.trans
      (and_iff_right h).symm
  else
    (congrArg (fun x ↦ valLE x k) (show allow p v = none from if_neg h)).to_iff.trans
      ⟨fun q ↦ False.elim (no_val q),fun q ↦ False.elim (h q.1)⟩

def Row.byClass (w : Row) (z : ℕ) : Val :=
  lower (allow (z=1) w.one) (allow (z=2) w.many)

theorem byClass_iff (w : Row) (z k : ℕ) :
    valLE (w.byClass z) k ↔ w.read.q z k :=
  (lower_iff _ _ _).trans (or_congr (allow_iff _ _ _) (allow_iff _ _ _))

def headVal (m : ℕ) (u : Prop) (w : Row) (y z : ℕ) : Val :=
  lower (allow (y=0) (lower (allow (z=0) (some 0)) (w.byClass z)))
    (allow ((y=1 ∧ oneChoice m u z) ∨ (2 ≤ y ∧ z ≤ 2 ∧ z ≤ m)) (some w.d))

theorem headVal_iff (m : ℕ) (u : Prop) (w : Row) (y z k : ℕ) :
    valLE (headVal m u w y z) k ↔ headTest m u w.read y z k :=
  (lower_iff _ _ _).trans (or_congr
    ((allow_iff _ _ _).trans (and_congr Iff.rfl
      ((lower_iff _ _ _).trans (or_congr
        ((allow_iff _ _ _).trans (and_iff_left (some_val.mpr (Nat.zero_le _))))
        (byClass_iff w z k)))))
    ((allow_iff _ _ _).trans ((and_congr Iff.rfl some_val).trans and_comm)))

def quoteVal (t : Prop) (m : ℕ) (u : Prop) (w : Row) (c : ℕ) (M : Cell → ℕ) (z : ℕ) :
    Val :=
  let x := fx M
  let y := fy M
  allow (∀ a, 0 < M a → cellOK t x y z a.2)
    (allow (0 < c) (allow (min 2 (x+y+z) = c)
      (total (some (weigh M (cellHit t x y z))) (headVal m u w y z))))

theorem quoteVal_iff (t : Prop) (m : ℕ) (u : Prop) (w : Row)
    (M : Cell → ℕ) (z c k : ℕ) :
    valLE (quoteVal t m u w c M z) k ↔ trial t m u w.read M z c k (fx M) (fy M) :=
  (allow_iff _ _ _).trans (and_congr Iff.rfl
    ((allow_iff _ _ _).trans (and_congr Iff.rfl
      ((allow_iff _ _ _).trans (and_congr Iff.rfl
        ((add_left _ _ _).trans (exists_congr fun i ↦
          and_congr (headVal_iff m u w (fy M) z i) Iff.rfl)))))))

variable {J : Type}

def bestOf (score : J → Val) : List J → Val
  | [] => none
  | x :: xs => lower (score x) (bestOf score xs)

theorem bestOf_iff (score : J → Val) (k : ℕ) (xs : List J) :
    valLE (bestOf score xs) k ↔ ∃ j ∈ xs, valLE (score j) k :=
  match xs with
  | [] => ⟨fun h ↦ False.elim (no_val h),fun ⟨_,h,_⟩ ↦ (nomatch h)⟩
  | x :: rest =>
    (lower_iff (score x) (bestOf score rest) k).trans
      ⟨fun h ↦ h.elim (fun v ↦ ⟨x,List.mem_cons_self,v⟩)
        (fun v ↦ ((bestOf_iff score k rest).mp v).elim fun j l ↦
          ⟨j,List.mem_cons_of_mem x l.1,l.2⟩),
       fun ⟨j,h,v⟩ ↦ (List.mem_cons.mp h).elim
         (fun e ↦ Or.inl (e ▸ v))
         (fun w ↦ Or.inr ((bestOf_iff score k rest).mpr ⟨j,w,v⟩))⟩

def offers (p : ℕ) (n : Bits → ℕ) := ((grids p n) ×ˢ range 3).toList

def sweep (t : Prop) (p m : ℕ) (u : Prop) (w : Row) (n : Bits → ℕ) (c : ℕ) : Val :=
  bestOf (fun a ↦ quoteVal t m u w c a.1 a.2) (offers p n)

def Row.sp (t : Prop) (p m : ℕ) (u : Prop) (w : Row) (n : Bits → ℕ) : Row :=
  ⟨pairSize n + w.d, sweep t p m u w n 1, sweep t p m u w n 2⟩

theorem offer_mem {p : ℕ} {n : Bits → ℕ} (h : n ∈ colors p) (M : Cell → ℕ) (z : ℕ) :
    (M,z) ∈ offers p n ↔ rowSum M = n ∧ z ≤ 2 :=
  Finset.mem_toList.trans (mem_product.trans
    (and_congr (grids_iff h M) (mem_range.trans Nat.lt_succ_iff)))

theorem sweep_iff (t : Prop) {p : ℕ} (m : ℕ) (u : Prop) (w : Row)
    {n : Bits → ℕ} (h : n ∈ colors p) (c k : ℕ) :
    valLE (sweep t p m u w n c) k ↔ (sStat t m u w.read n).q c k :=
  (bestOf_iff (fun a : (Cell → ℕ) × ℕ ↦ quoteVal t m u w c a.1 a.2) k (offers p n)).trans
    ⟨fun ⟨(M,z),hz,v⟩ ↦
      have row := (offer_mem h M z).mp hz
      ⟨M,row.1,z,row.2,(quoteVal_iff t m u w M z c k).mp v⟩,
     fun ⟨M,row,z,b,v⟩ ↦
       ⟨(M,z),(offer_mem h M z).mpr ⟨row,b⟩,(quoteVal_iff t m u w M z c k).mpr v⟩⟩

theorem sStat_kinds {t u : Prop} {m : ℕ} {r : Stat} {n : Bits → ℕ} {c k : ℕ}
    (h : (sStat t m u r n).q c k) : c = 1 ∨ c = 2 :=
  h.elim fun _ e ↦ e.2.elim fun _ b ↦
    have pos := b.2.2.1
    have upper := b.2.2.2.1.ge.trans (min_le_left 2 _)
    by omega

theorem spider_read (t : Prop) {p : ℕ} (m : ℕ) (u : Prop) (w : Row)
    {n : Bits → ℕ} (h : n ∈ colors p) :
    (Row.sp t p m u w n).read = sStat t m u w.read n :=
  read_ext rfl (fun _ _ ↦ sStat_kinds) (sweep_iff t m u w h 1) (sweep_iff t m u w h 2)

theorem offers_bound (p : ℕ) (n : Bits → ℕ) :
    (offers p n).length ≤ (p+1)^12 * 3 :=
  ((Finset.length_toList _).trans (card_product _ _)).le.trans
    (Nat.mul_le_mul (grid_bound p n) (card_range _).le)

end Placement
