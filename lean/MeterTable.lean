import Trace

/-!
# Metered overwrite table

A list denotes the sequence of iterations of a loop. The accumulator holds one
optional pointer per key and a running charge. No ordering, stored mask or
tie-breaking oracle is consulted by a step. Both logical rows and their
numerical addresses use the same loop.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {J K : Type}

/-- The functional description of a bank of pointer cells and one counter. -/
structure MeterState (K J : Type) where
  ptr : K → Option J
  ticks : ℕ

def meterEmpty : MeterState K J := ⟨fun _ ↦ none, 0⟩

variable [DecidableEq K]

def meterStep (write : J → K) (cost : J → ℕ) (s : MeterState K J) (i : J) :
    MeterState K J :=
  ⟨fun r ↦ if write i = r then some i else s.ptr r, s.ticks + cost i⟩

def meterRun (write : J → K) (cost : J → ℕ) (xs : List J) : MeterState K J :=
  xs.foldl (meterStep write cost) meterEmpty

theorem meter_miss (write : J → K) (cost : J → ℕ) (xs : List J)
    (s : MeterState K J) (r : K) (miss : ¬ ∃ i ∈ xs, write i = r) :
    (xs.foldl (meterStep write cost) s).ptr r = s.ptr r :=
  match xs with
  | [] => rfl
  | i :: ys =>
    (meter_miss write cost ys (meterStep write cost s i) r
      (fun ⟨j,h,e⟩ ↦ miss ⟨j,List.mem_cons_of_mem _ h,e⟩)).trans
        (if_neg (fun e ↦ miss ⟨i,List.mem_cons_self,e⟩))

theorem meter_hit (write : J → K) (cost : J → ℕ) (xs : List J)
    (s : MeterState K J) (r : K) (hit : ∃ i ∈ xs, write i = r) :
    ∃ i ∈ xs, write i = r ∧ (xs.foldl (meterStep write cost) s).ptr r = some i :=
  match xs with
  | [] => hit.elim fun _ h ↦ nomatch h.1
  | i :: ys =>
    if h : ∃ j ∈ ys, write j = r then
      (meter_hit write cost ys (meterStep write cost s i) r h).elim fun j good ↦
        ⟨j,List.mem_cons_of_mem _ good.1,good.2⟩
    else
      have eq : write i = r := hit.elim fun j hj ↦
        (List.mem_cons.mp hj.1).elim (fun e ↦ e ▸ hj.2)
          (fun m ↦ False.elim (h ⟨j,m,hj.2⟩))
      ⟨i,List.mem_cons_self,eq,
        (meter_miss write cost ys (meterStep write cost s i) r h).trans (if_pos eq)⟩

/-- Any admissible representative per key is possible. Take P r i to mean
that i equals the prescribed pointer at r. The partition only witnesses a
possible order. An actual traversal may simply use the supplied order. -/
theorem meter_realize (S : Finset J) (write : J → K) (cost : J → ℕ)
    (P : K → J → Prop) (take : ∀ r ∈ S.image write, ∃ i ∈ S, write i = r ∧ P r i) :
    ∃ xs : List J, xs.Nodup ∧ xs.toFinset = S ∧
      ∀ r ∈ S.image write, ∃ i ∈ S, write i = r ∧
        (meterRun write cost xs).ptr r = some i ∧ P r i :=
  let F := S.filter fun i ↦ P (write i) i
  let ys := (S \ F).toList
  have nd : (ys ++ F.toList).Nodup := List.nodup_append.mpr
    ⟨nodup_toList _,nodup_toList _,fun _ ha _ hb e ↦
      (mem_sdiff.mp (mem_toList.mp ha)).2 (e.symm ▸ mem_toList.mp hb)⟩
  have eq : (ys ++ F.toList).toFinset = S :=
    List.toFinset_append.trans ((congrArg₂ (· ∪ ·) (toList_toFinset _) (toList_toFinset _)).trans
      (sdiff_union_of_subset (filter_subset _ _)))
  ⟨_,nd,eq,fun r hr ↦
    have hit : ∃ i ∈ F.toList, write i = r :=
      (take r hr).elim fun i hi ↦ ⟨i,mem_toList.mpr
        (mem_filter.mpr ⟨hi.1,hi.2.1.symm ▸ hi.2.2⟩),hi.2.1⟩
    (meter_hit write cost _ (meterRun write cost ys) r hit).elim fun i hi ↦
      have f := mem_filter.mp (mem_toList.mp hi.1)
      ⟨i,f.1,hi.2.1,(congrArg (fun s : MeterState K J ↦ s.ptr r)
        List.foldl_append).trans hi.2.2,hi.2.1 ▸ f.2⟩⟩

theorem meter_fold_sum (write : J → K) (cost : J → ℕ) (xs : List J)
    (s : MeterState K J) (nd : xs.Nodup) :
    (xs.foldl (meterStep write cost) s).ticks = s.ticks + ∑ i ∈ xs.toFinset, cost i :=
  match xs with
  | [] => by simp
  | i :: ys =>
    have distinct := List.nodup_cons.mp nd
    have eq : ∑ j ∈ (i :: ys).toFinset, cost j = cost i + ∑ j ∈ ys.toFinset, cost j :=
      (congrArg (fun X : Finset J ↦ ∑ j ∈ X, cost j) List.toFinset_cons).trans
        (sum_insert (fun h ↦ distinct.1 (List.mem_toFinset.mp h)))
    (meter_fold_sum write cost ys (meterStep write cost s i) distinct.2).trans
      ((Nat.add_assoc s.ticks (cost i) _).trans (congrArg (s.ticks + ·) eq.symm))

/-- Exact domain and contents of the active cells. This also applies to
every prefix, whether or not the whole input has been traversed. -/
theorem meter_cells (write : J → K) (cost : J → ℕ) (xs : List J) (r : K) :
    (r ∈ xs.toFinset.image write ↔ ∃ i, (meterRun write cost xs).ptr r = some i) ∧
      ∀ i, (meterRun write cost xs).ptr r = some i → i ∈ xs ∧ write i = r :=
  if h : ∃ i ∈ xs, write i = r then
    (meter_hit write cost xs meterEmpty r h).elim fun j hj ↦
      ⟨⟨fun _ ↦ ⟨j,hj.2.2⟩,fun _ ↦ mem_image.mpr ⟨j,List.mem_toFinset.mpr hj.1,hj.2.1⟩⟩,
        fun _ e ↦ (Option.some.inj (hj.2.2.symm.trans e)) ▸ And.intro hj.1 hj.2.1⟩
  else
    have miss : (meterRun write cost xs).ptr r = none := meter_miss write cost _ meterEmpty r h
    have empty : ∀ i, (meterRun write cost xs).ptr r ≠ some i :=
      fun _ eq ↦ nomatch miss.symm.trans eq
    ⟨⟨fun hr ↦ (mem_image.mp hr).elim fun i hi ↦
        False.elim (h ⟨i,List.mem_toFinset.mp hi.1,hi.2⟩),
      fun ⟨i,e⟩ ↦ False.elim (empty i e)⟩,fun i e ↦ False.elim (empty i e)⟩

variable {A B : Type} [Fintype A] [Fintype B] {G : Graph A} {H : Graph B}

/-- Agreement of the logical and directly addressed implementations, at
one valid row. Agreement is needed only on the rows the book can use. -/
theorem meter_simulate (T : Book G) (write : J → Row) (cost : J → ℕ)
    (r : Row) (hr : r ∈ T.keys) (xs : List J) (inside : ∀ i ∈ xs, write i ∈ T.keys)
    (s : MeterState Row J) (u : MeterState ℕ J)
    (same : s.ptr r = u.ptr (address (Fintype.card A) r)) :
    (xs.foldl (meterStep write cost) s).ptr r =
      (xs.foldl (meterStep (address (Fintype.card A) ∘ write) cost) u).ptr
        (address (Fintype.card A) r) :=
  match xs with
  | [] => same
  | i :: ys =>
    let f := address (Fintype.card A)
    have step : (if write i = r then some i else s.ptr r) =
        (if f (write i) = f r then some i else u.ptr (f r)) :=
      if e : write i = r then (if_pos e).trans (if_pos (congrArg f e)).symm
      else (if_neg e).trans (same.trans (if_neg (mt
        (joint_address T (inside i List.mem_cons_self) hr) e)).symm)
    meter_simulate T write cost r hr ys
      (fun j m ↦ inside j (List.mem_cons_of_mem _ m))
      (meterStep write cost s i) (meterStep (f ∘ write) cost u i) step

/-- Only active cells are counted. The allocated direct-address range also
includes empty cells, each represented by the value none. -/
structure MeterLive (T : Book G) (write : J → Row) (cost : J → ℕ) (ys : List J) : Prop where
  rows : ys.toFinset.image write ⊆ T.keys
  agree : ∀ r ∈ T.keys, (meterRun write cost ys).ptr r =
    (meterRun (address (Fintype.card A) ∘ write) cost ys).ptr (address (Fintype.card A) r)
  active : ∀ k, k ∈ (ys.toFinset.image write).image (address (Fintype.card A)) ↔
    ∃ i, (meterRun (address (Fintype.card A) ∘ write) cost ys).ptr k = some i
  within : ∀ k ∈ (ys.toFinset.image write).image (address (Fintype.card A)),
    k < (Fintype.card A+1) * (3*(Fintype.card A+2))
  exactSlots : ((ys.toFinset.image write).image (address (Fintype.card A))).card =
    (ys.toFinset.image write).card
  capacity : (ys.toFinset.image write).card ≤ (Fintype.card A+1) * (3*(Fintype.card A+2))

theorem meter_live (T : Book G) (write : J → Row) (cost : J → ℕ)
    (ys : List J) (inside : ∀ i ∈ ys, write i ∈ T.keys) :
    MeterLive T write cost ys :=
  have sub : ys.toFinset.image write ⊆ T.keys := fun _ h ↦
    (mem_image.mp h).elim fun i hi ↦ hi.2 ▸ inside i (List.mem_toFinset.mp hi.1)
  ⟨sub,
    fun r hr ↦ meter_simulate T write cost r hr ys inside meterEmpty meterEmpty rfl,
    fun k ↦ (congrArg (fun X : Finset ℕ ↦ k ∈ X)
      (image_image (s := ys.toFinset) (f := write) (g := address (Fintype.card A)))).to_iff.trans
        (meter_cells (address (Fintype.card A) ∘ write) cost ys k).1,
    fun _ h ↦ (mem_image.mp h).elim fun _ a ↦ a.2 ▸ slot_available T (sub a.1),
    card_image_of_injOn (fun _ hr _ ht ↦ joint_address T (sub hr) (sub ht)),
    (card_le_card sub).trans T.capacity⟩

/-- Interpret a pointer only on demand, after the table has been built. -/
def meterBack (back : J → Mask A) (s : MeterState Row J) (r : Row) : Mask A :=
  (s.ptr r).elim noneM back

/-- Every order of writing the candidates gives a legal book, even if it
retains a different pointer at a duplicate row. -/
def meterBook (T : Book G) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (cost : J → ℕ) (keys : T.keys = S.image write)
    (sound : ∀ i ∈ S, (write i).read = stat G (back i))
    (xs : List J) (all : xs.toFinset = S) : Book G :=
  { keys := T.keys
    back := meterBack back (meterRun write cost xs)
    sound := fun r hr ↦
      have mem : r ∈ xs.toFinset.image write := all.symm ▸ (keys ▸ hr : r ∈ S.image write)
      have cells := meter_cells write cost xs r
      (cells.1.mp mem).elim fun i hi ↦
        have src := cells.2 i hi
        have eq : meterBack back (meterRun write cost xs) r = back i :=
          congrArg (fun v : Option J ↦ v.elim noneM back) hi
        (congrArg Row.read src.2.symm).trans
          ((sound i (all ▸ List.mem_toFinset.mpr src.1)).trans (congrArg (stat G) eq.symm))
    cover := T.cover }

theorem meter_book (T : Book G) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (cost : J → ℕ) (keys : T.keys = S.image write)
    (sound : ∀ i ∈ S, (write i).read = stat G (back i))
    (xs : List J) (all : xs.toFinset = S) :
    ∃ U : Book G, U.keys = T.keys ∧ U.back = meterBack back (meterRun write cost xs) :=
  ⟨meterBook T S write back cost keys sound xs all,rfl,rfl⟩

theorem meter_sum (S : Finset J) (write : J → K) (cost : J → ℕ)
    (xs : List J) (nd : xs.Nodup) (all : xs.toFinset = S) :
    (meterRun write cost xs).ticks = ∑ i ∈ S, cost i :=
  (meter_fold_sum write cost xs meterEmpty nd).trans
    ((Nat.zero_add _).trans (congrArg (fun X ↦ ∑ i ∈ X, cost i) all))

/-- Universal properties of a single pass, including its intermediate
storage. The two runs are equivalent descriptions of one table. -/
structure MeterPass (T : Book G) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (cost : J → ℕ) (xs : List J) : Prop where
  count : (meterRun write cost xs).ticks = ∑ i ∈ S, cost i
  addressCount : (meterRun (address (Fintype.card A) ∘ write) cost xs).ticks = ∑ i ∈ S, cost i
  domain : ∀ r, r ∈ T.keys ↔ ∃ i, (meterRun write cost xs).ptr r = some i
  source : ∀ r i, (meterRun write cost xs).ptr r = some i → i ∈ S ∧ write i = r
  legal : ∃ U : Book G, U.keys = T.keys ∧ U.back = meterBack back (meterRun write cost xs)
  live : ∀ ys zs : List J, xs = ys ++ zs → MeterLive T write cost ys

theorem meter_pass (T : Book G) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (cost : J → ℕ) (keys : T.keys = S.image write)
    (sound : ∀ i ∈ S, (write i).read = stat G (back i))
    (xs : List J) (nd : xs.Nodup) (all : xs.toFinset = S) :
    MeterPass T S write back cost xs :=
  have eq := keys.trans (congrArg (image write) all.symm)
  ⟨meter_sum S write cost xs nd all,
    meter_sum S (address (Fintype.card A) ∘ write) cost xs nd all,
    fun r ↦ (congrArg (fun X : Finset Row ↦ r ∈ X) eq).to_iff.trans (meter_cells write cost xs r).1,
    fun r i e ↦
      have src := (meter_cells write cost xs r).2 i e
      ⟨all ▸ List.mem_toFinset.mpr src.1,src.2⟩,
    meter_book T S write back cost keys sound xs all,
    fun ys _ part ↦ meter_live T write cost ys fun i hi ↦
      have h : i ∈ xs := part.symm ▸ List.mem_append.mpr (Or.inl hi)
      eq.symm ▸ mem_image.mpr ⟨i,List.mem_toFinset.mpr h,rfl⟩⟩

/-- Correctness and resource guarantees are universal. Agreement with a
particular book's arbitrary tie choices is an additional existence result. -/
structure Metered (T : Book G) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (cost : J → ℕ) : Prop where
  keys : T.keys = S.image write
  run : ∀ xs : List J, xs.Nodup → xs.toFinset = S → MeterPass T S write back cost xs
  recover : ∃ xs : List J, xs.Nodup ∧ xs.toFinset = S ∧
    ∀ r ∈ T.keys, ∃ i ∈ S, write i = r ∧
      (meterRun write cost xs).ptr r = some i ∧ T.back r = back i

/-- A single witnessing run has both the full accounting guarantees
and the prescribed back-pointers at their physical addresses. -/
theorem Metered.execute {T : Book G} {S : Finset J} {write : J → Row} {back : J → Mask A}
    {cost : J → ℕ} (m : Metered T S write back cost) :
    ∃ xs : List J, xs.Nodup ∧ xs.toFinset = S ∧ MeterPass T S write back cost xs ∧
      ∀ r ∈ T.keys, ∃ i ∈ S, write i = r ∧
        (meterRun (address (Fintype.card A) ∘ write) cost xs).ptr (address (Fintype.card A) r) =
          some i ∧ T.back r = back i :=
  m.recover.elim fun xs hx ↦
    have pass := m.run xs hx.1 hx.2.1
    have live := pass.live xs [] (List.append_nil _).symm
    ⟨xs,hx.1,hx.2.1,pass,fun r hr ↦ (hx.2.2 r hr).elim fun i hi ↦
      ⟨i,hi.1,hi.2.1,(live.agree r hr).symm.trans hi.2.2.1,hi.2.2.2⟩⟩

theorem metered_of_keys (T : Book G) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (cost : J → ℕ) (keys : T.keys = S.image write)
    (take : ∀ r ∈ T.keys, ∃ i ∈ S, write i = r ∧ T.back r = back i)
    (sound : ∀ i ∈ S, (write i).read = stat G (back i)) :
    Metered T S write back cost :=
  ⟨keys,meter_pass T S write back cost keys sound,
    (meter_realize S write cost (fun r i ↦ T.back r = back i)
      (fun r hr ↦ take r (keys.symm ▸ hr))).elim fun xs good ↦
      ⟨xs,good.1,good.2.1,fun r hr ↦ good.2.2 r (keys ▸ hr)⟩⟩

theorem metered_store (G : Graph A) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (sound : ∀ i ∈ S, (write i).read = stat G (back i))
    (cover : ∀ D, ∃ i ∈ S, (write i).read = stat G D) (cost : J → ℕ) :
    Metered (store G S write back sound cover) S write back cost :=
  metered_of_keys _ S write back cost rfl
    (fun _ h ↦ stored_take G S write back sound cover h) sound

theorem metered_base (G : Graph A) (cost : Mask A → ℕ) :
    Metered (baseBook G) univ (fun D ↦ fromKey (encode G D)) id cost :=
  metered_store G univ (fun D ↦ fromKey (encode G D)) id
    (fun D _ ↦ (fromKey_read _).trans (decode_encode G D))
    (fun D ↦ ⟨D,mem_univ _,(fromKey_read _).trans (decode_encode G D)⟩) cost

theorem metered_binary (j : Prop) (L : Book G) (R : Book H) (op : Row → Row → Row)
    (opS : Stat → Stat → Stat) (num : ∀ a b, (op a b).read = opS a.read b.read)
    (law : ∀ D E, stat (glue j G H) (pair D E) = opS (stat G D) (stat H E))
    (cost : Row × Row → ℕ) :
    Metered (twoBooks j L R op opS num law) (L.keys ×ˢ R.keys)
      (fun q ↦ op q.1 q.2) (fun q ↦ pair (L.back q.1) (R.back q.2)) cost :=
  metered_of_keys _ _ _ _ _ rfl
    (fun _ h ↦ (binary_pointer j L R op opS num law h).elim fun a ha ↦
      ha.2.elim fun b hb ↦ ⟨(a,b),mem_product.mpr ⟨ha.1,hb.1⟩,hb.2⟩)
    (fun q h ↦ (num q.1 q.2).trans
      ((congrArg₂ opS (L.sound q.1 (mem_product.mp h).1)
        (R.sound q.2 (mem_product.mp h).2)).trans (law _ _).symm))

theorem metered_spider (t : Prop) (p : ℕ) (T : Book G) (cost : (Bits → ℕ) × Row → ℕ) :
    Metered (spBook t p T) (colorRange p ×ˢ T.keys)
      (fun q ↦ Row.sp t p (Fintype.card A) (universal G) q.2 q.1)
      (fun q ↦ wrap (install p q.1) (T.back q.2)) cost :=
  metered_of_keys _ _ _ _ _ rfl
    (fun _ h ↦ (spider_pointer t p T h).elim fun n hn ↦
      hn.2.elim fun r hr ↦
        ⟨(n,r),mem_product.mpr ⟨(colorRange_eq p).symm ▸ hn.1,hr.1⟩,hr.2⟩)
    (fun q h ↦
      have mem : q.1 ∈ colors p := colorRange_eq p ▸ (mem_product.mp h).1
      (spider_read t _ _ q.2 mem).trans
        ((congrArg₂ (sStat t _ _) (T.sound _ (mem_product.mp h).2)
          (install_hist mem).symm).trans (spider_stat _ _ _ _).symm))

end Placement
