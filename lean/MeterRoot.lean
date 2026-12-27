import Trace

/-!
# A metered root scan and readback

Lists describe the order of an input stream. Only the incumbent is carried
between steps. Ties allow either local decision. The fixed minimum used to
prove existence of one particular run is never a parameter of a transition.
-/
noncomputable section
open Classical Finset
namespace Placement

def overLimit (k : ℕ) : Val → Prop
  | none => True
  | some v => k < v

theorem overLimit_iff (k : ℕ) (v : Val) : overLimit k v ↔ ¬valLE v k :=
  match v with
  | none => (iff_true_intro no_val).symm
  | some _ => not_le.symm.trans (not_congr some_val.symm)

def rootSafe (k : ℕ) (r : Row) := overLimit k r.one ∧ overLimit k r.many

theorem rootSafe_iff (k : ℕ) (r : Row) :
    rootSafe k r ↔ ¬valLE r.one k ∧ ¬valLE r.many k :=
  and_congr (overLimit_iff _ _) (overLimit_iff _ _)

/-- One transition per row. No container of eligible keys is formed. -/
inductive RootScan (k : ℕ) : Option Row → List Row → Option Row → ℕ → Prop
  | done (a) : RootScan k a [] a 0
  | skip {x a xs b c} : ¬rootSafe k x → RootScan k a xs b c →
      RootScan k a (x :: xs) b (c+1)
  | start {x xs b c} : rootSafe k x → RootScan k (some x) xs b c →
      RootScan k none (x :: xs) b (c+1)
  | keep {x y xs b c} : rootSafe k x → y.d ≤ x.d → RootScan k (some y) xs b c →
      RootScan k (some y) (x :: xs) b (c+1)
  | take {x y xs b c} : rootSafe k x → x.d ≤ y.d → RootScan k (some x) xs b c →
      RootScan k (some y) (x :: xs) b (c+1)

variable {k : ℕ}

theorem scan_hold (q : Row) (xs : List Row)
    (lo : ∀ x ∈ xs, rootSafe k x → q.d ≤ x.d) :
    RootScan k (some q) xs (some q) xs.length :=
  match xs with
  | [] => .done _
  | x :: ys =>
    have tail := scan_hold q ys (fun y hy ↦ lo y (List.mem_cons_of_mem _ hy))
    if h : rootSafe k x then .keep h (lo x List.mem_cons_self h) tail
    else .skip h tail

theorem scan_fail (xs : List Row) (bad : ∀ x ∈ xs, ¬rootSafe k x) :
    RootScan k none xs none xs.length :=
  match xs with
  | [] => .done _
  | _ :: ys =>
    .skip (bad _ List.mem_cons_self)
      (scan_fail ys (fun y hy ↦ bad y (List.mem_cons_of_mem _ hy)))

theorem scan_goal (q : Row) (good : rootSafe k q) (xs : List Row)
    (mem : q ∈ xs) (lo : ∀ x ∈ xs, rootSafe k x → q.d ≤ x.d)
    (a : Option Row) (acc : ∀ y, a = some y → q.d ≤ y.d) :
    RootScan k a xs (some q) xs.length :=
  match xs with
  | [] => nomatch mem
  | x :: ys =>
    have low : ∀ y ∈ ys, rootSafe k y → q.d ≤ y.d :=
      fun y hy ↦ lo y (List.mem_cons_of_mem _ hy)
    if e : q = x then
      have tail := scan_hold q ys low
      e ▸ (show RootScan k a (q :: ys) (some q) (ys.length+1) from
        match a with
        | none => .start good tail
        | some y => .take good (acc y rfl) tail)
    else
      have rest := (List.mem_cons.mp mem).resolve_left e
      if h : rootSafe k x then
        have useX := scan_goal q good ys rest low (some x)
          (fun _ ey ↦ (lo x List.mem_cons_self h).trans (congrArg Row.d (Option.some.inj ey)).le)
        match a with
        | none => .start h useX
        | some y =>
          if d : x.d ≤ y.d then .take h d useX
          else .keep h (Nat.le_of_not_ge d) (scan_goal q good ys rest low (some y) acc)
      else .skip h (scan_goal q good ys rest low a acc)

/-- A slot within the original array, with a unique occupied key. -/
def RootSlot {N : Net} (T : Tree N) (a : Row) : Prop :=
  a ∈ T.program.keys ∧
  address (order N) a < (order N+1) * (3*(order N+2)) ∧
  address (order N) a < 2^(width (order N)*6) ∧
  ∀ b ∈ T.program.keys, address (order N) a = address (order N) b → a = b

theorem root_slot {N : Net} {T : Tree N} {a : Row} (h : a ∈ T.program.keys) :
    RootSlot T a :=
  have localBound := slot_available T.program h
  have cap : address (order N) a ≤ 3*(order N+2)^3 :=
    extend_pow (Nat.zero_lt_succ _) (Nat.le_succ 2)
      (localBound.le.trans (cap_slots (n := order N) le_rfl))
  have word := address_bill (n := order N)
    (cap.trans (Nat.mul_le_mul_right _ (show 3 ≤ 6 from by decide)))
  ⟨h,localBound,word,fun _ hb ↦ joint_address T.program h hb⟩

/-- Write the two paired coordinates for each successive index. -/
inductive PairWrites {p : ℕ} {A : Type} (n : Bits → ℕ) (D : Mask (SV (Fin p) A)) :
    ℕ → ℕ → Prop
  | start : PairWrites n D 0 0
  | next {i w} (hi : i < p) :
      PairWrites n D i w →
      (D (.inl ⟨i,hi⟩) ↔ (install p n ⟨i,hi⟩).1) →
      (D (.inr (.inl ⟨i,hi⟩)) ↔ (install p n ⟨i,hi⟩).2) →
      PairWrites n D (i+1) (w+2)

theorem pair_writes {p : ℕ} {A : Type} (n : Bits → ℕ) (D : Mask A)
    (i : ℕ) (hi : i ≤ p) :
    PairWrites n (wrap (install p n) D) i (i+i) :=
  match i with
  | 0 => .start
  | j+1 =>
    have prev := pair_writes n D j (Nat.le_of_succ_le hi)
    have eq : j+j+2 = j+1+(j+1) := by omega
    eq ▸ PairWrites.next hi prev Iff.rfl Iff.rfl

/--
The indices after the mask count slot reads, vertex writes and peak stack
frames. Masks denote the contents of disjoint regions of one output buffer.
Children are visited sequentially. A waiting sibling needs just its address
in the parent frame. Equations for keys certify the stored pointer, without
calling a transition formula again at readback time.
-/
inductive RootRead : {N : Net} → (T : Tree N) → Row → Mask N.V → ℕ → ℕ → ℕ → Prop
  | empty {a D} : RootSlot .empty a → D = noneM → RootRead .empty a D 1 0 1
  | leaf {a D} : RootSlot .leaf a → (D () ↔ a.d = 1) → RootRead .leaf a D 1 1 1
  | disj {L R : Net} {l : Tree L} {r : Tree R} {u v a x y D g h i j f b} :
      RootSlot (.disj l r u v) a → Row.union x y = a →
      D = pair (l.program.back x) (r.program.back y) →
      RootRead l x (l.program.back x) g i f →
      RootRead r y (r.program.back y) h j b →
      RootRead (.disj l r u v) a D (g+h+1) (i+j) (max f b+1)
  | join {L R : Net} {l : Tree L} {r : Tree R} {u v a x y D g h i j f b} :
      RootSlot (.join l r u v) a → Row.join x y = a →
      D = pair (l.program.back x) (r.program.back y) →
      RootRead l x (l.program.back x) g i f →
      RootRead r y (r.program.back y) h j b →
      RootRead (.join l r u v) a D (g+h+1) (i+j) (max f b+1)
  | sp {H : Net} {t : Prop} {p : ℕ} {h : Tree H} {u a n x D g i f w} :
      RootSlot (.sp t p u h) a → n ∈ colors p →
      Row.sp t p (order H) (universal H.edge) x n = a →
      D = wrap (install p n) (h.program.back x) →
      PairWrites n D p w → RootRead h x (h.program.back x) g i f →
      RootRead (.sp t p u h) a D (g+1) (w+i) (f+1)

theorem root_frames {a b g h : ℕ} (u : a ≤ g) (v : b ≤ h) :
    max a b + 1 ≤ g+h+1 :=
  Nat.succ_le_succ (max_le (u.trans (Nat.le_add_right _ _)) (v.trans (Nat.le_add_left _ _)))

/-- Reuse the decomposition witnesses of the supplied recorded trace. -/
theorem root_read {N : Net} (T : Tree N) (a : Row) (D : Mask N.V)
    (ha : a ∈ T.program.keys) (tr : T.recorded a D) :
    ∃ f, RootRead T a D T.nodes (order N) f ∧ f ≤ T.nodes :=
  match N,T with
  | _, .empty =>
    have eq : order (edgeless Empty) = 0 := Fintype.card_empty
    ⟨1,eq.symm ▸ RootRead.empty (root_slot ha) tr,le_rfl⟩
  | _, .leaf =>
    have eq : order (edgeless Unit) = 1 := Fintype.card_unit
    ⟨1,(congrArg (fun n ↦ RootRead .leaf a D 1 n 1) eq).mpr (.leaf (root_slot ha) tr),le_rfl⟩
  | _, @Tree.disj L R l r u v =>
    Exists.elim tr fun x hx ↦ hx.2.elim fun y hy ↦
      (root_read l x _ hx.1 hy.2.2.2.1).elim fun f hf ↦
        (root_read r y _ hy.1 hy.2.2.2.2).elim fun b hb ↦
          ⟨max f b+1,(congrArg (fun n ↦ RootRead (.disj l r u v) a D
            (l.nodes+r.nodes+1) n (max f b+1)) (order_combine False L R)).mpr
              (.disj (root_slot ha) hy.2.1 hy.2.2.1 hf.1 hb.1),root_frames hf.2 hb.2⟩
  | _, @Tree.join L R l r u v =>
    Exists.elim tr fun x hx ↦ hx.2.elim fun y hy ↦
      (root_read l x _ hx.1 hy.2.2.2.1).elim fun f hf ↦
        (root_read r y _ hy.1 hy.2.2.2.2).elim fun b hb ↦
          ⟨max f b+1,(congrArg (fun n ↦ RootRead (.join l r u v) a D
            (l.nodes+r.nodes+1) n (max f b+1)) (order_combine True L R)).mpr
              (.join (root_slot ha) hy.2.1 hy.2.2.1 hf.1 hb.1),root_frames hf.2 hb.2⟩
  | _, @Tree.sp H t p hp h =>
    Exists.elim tr fun n hn ↦ hn.2.elim fun x hx ↦
      (root_read h x _ hx.1 hx.2.2.2).elim fun f hf ↦
        have ord := (order_attach t p H).trans (Nat.add_assoc p p (order H)).symm
        have fill : PairWrites n D p (p+p) :=
          (congrArg (fun E ↦ PairWrites n E p (p+p)) hx.2.2.1).mpr
            (pair_writes n (h.program.back x) p le_rfl)
        ⟨f+1,(congrArg (fun m ↦ RootRead (.sp t p hp h) a D (h.nodes+1) m (f+1)) ord).mpr
            (.sp (root_slot ha) hn.1 hx.2.1 hx.2.2.1 fill hf.1),Nat.succ_le_succ hf.2⟩

/--
A bit step reads one token. Keep a zero flag and charge a wide digit step
only after the first nonzero prefix. Clipping may leave a suffix unread.
-/
inductive RootParse (n : ℕ) : ℕ → List Bool → ℕ → ℕ → ℕ → Prop
  | done (a) : RootParse n a [] (min n a) 0 0
  | clip {a b xs} : n ≤ a → RootParse n a (b :: xs) n 0 0
  | digitStep {a b xs k t w} : a < n → digit a b < 2^(width n+1) →
      RootParse n (digit a b) xs k t w →
      RootParse n a (b :: xs) k (t+1) (w + if a = 0 then 0 else 1)

theorem root_parse (n a : ℕ) (xs : List Bool) :
    ∃ t ≤ xs.length, RootParse n a xs (parse n a xs) t (wide n a xs) :=
  match xs with
  | [] => ⟨0,le_rfl,.done _⟩
  | b :: ys =>
    if h : n ≤ a then
      have out : parse n a (b :: ys) = n := if_pos h
      have cost : wide n a (b :: ys) = 0 := if_pos h
      ⟨0,Nat.zero_le _,(congrArg₂ (fun v w ↦ RootParse n a (b :: ys) v 0 w)
        out cost).mpr (.clip h)⟩
    else
      have small := Nat.lt_of_not_ge h
      have out : parse n a (b :: ys) = parse n (digit a b) ys := if_neg h
      have cost : wide n a (b :: ys) = wide n (digit a b) ys + (if a = 0 then 0 else 1) :=
        if_neg h
      (root_parse n (digit a b) ys).elim fun t ht ↦
        ⟨t+1,Nat.succ_le_succ ht.1,
          (congrArg₂ (fun v w ↦ RootParse n a (b :: ys) v (t+1) w) out cost).mpr
            (.digitStep small (digit_width small b) ht.2)⟩

variable {N : Net}

/--
The root guard costs one word group. An exhausted scan reports failure.
On success the selected slot is read, followed only by its descendants.
-/
inductive RootFinish (T : Tree N) (ys : List Row) :
    ℕ → Option (ℕ × Mask N.V) → ℕ → Prop
  | clipped : RootFinish T ys (order N) none 1
  | failed {a c} : a < order N → RootScan a none ys none c →
      RootFinish T ys a none (1+c)
  | found {a c r D g i f} : a < order N → RootScan a none ys (some r) c →
      D = T.program.back r → RootRead T r D g i f →
      RootFinish T ys a (some (r.d,D)) (1+c+(g+i))

/--
The bit and wide-digit components are exposed separately from the word
groups c, for composition with the charges in Cost.
-/
def RootRunList (T : Tree N) (xs : List Bool) (ys : List Row)
    (out : Option (ℕ × Mask N.V)) (c : ℕ) : Prop :=
  (∀ r, r ∈ ys ↔ r ∈ T.program.keys) ∧ ys.length = T.program.keys.card ∧
  (∃ t ≤ xs.length,
    RootParse (order N) 0 xs (parse (order N) 0 xs) t (wide (order N) 0 xs)) ∧
  RootFinish T ys (parse (order N) 0 xs) out c

def RootRun (T : Tree N) (xs : List Bool) (out : Option (ℕ × Mask N.V)) (c : ℕ) : Prop :=
  ∃ ys, RootRunList T xs ys out c

theorem root_finish (T : Tree N) (ys : List Row)
    (mem : ∀ r, r ∈ ys ↔ r ∈ T.program.keys) (a : ℕ) (ha : a < order N) :
    ∃ c, RootFinish T ys a (answer T.program a) c ∧
      c ≤ 1 + ys.length + (T.nodes + order N) :=
  have safe : ∀ r, r ∈ shortlist T.program a ↔ r ∈ ys ∧ rootSafe a r :=
    fun r ↦ mem_filter.trans (and_congr (mem r).symm (rootSafe_iff a r).symm)
  if h : (shortlist T.program a).Nonempty then
    let m := exists_min_image (shortlist T.program a) Row.d h
    let q := choose m
    have best := choose_spec m
    have ok := (safe q).mp best.1
    have hq := (mem q).mp ok.1
    have scan := scan_goal q ok.2 ys ok.1
      (fun y hy s ↦ best.2 y ((safe y).mpr ⟨hy,s⟩)) none (fun _ e ↦ nomatch e)
    have eq : answer T.program a = some (q.d,T.program.back q) := dif_pos h
    (root_read T q _ hq (trace_exists T q hq)).elim fun _ hf ↦
      ⟨_,(congrArg (fun out ↦ RootFinish T ys a out
        (1 + ys.length + (T.nodes + order N))) eq).mpr (.found ha scan rfl hf.1),le_rfl⟩
  else
    have scan := scan_fail (k := a) ys (fun r hr s ↦ h ⟨r,(safe r).mpr ⟨hr,s⟩⟩)
    have eq : answer T.program a = none := dif_neg h
    ⟨_,(congrArg (fun out ↦ RootFinish T ys a out (1 + ys.length)) eq).mpr
      (.failed ha scan),Nat.le_add_right _ _⟩

theorem root_meter_list (T : Tree N) (xs : List Bool) (ys : List Row)
    (mem : ∀ r, r ∈ ys ↔ r ∈ T.program.keys) (len : ys.length = T.program.keys.card) :
    ∃ c, RootRunList T xs ys (solveBits T.program xs) c ∧
      c ≤ 1 + T.program.keys.card + (T.nodes + order N) :=
  let a := parse (order N) 0 xs
  have p := root_parse (order N) 0 xs
  if h : a = order N then
    have eq : solveBits T.program xs = none := if_pos h
    have run : RootFinish T ys a (solveBits T.program xs) 1 :=
      (congrArg₂ (fun k out ↦ RootFinish T ys k out 1) h eq).mpr .clipped
    ⟨1,⟨mem,len,p,run⟩,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  else
    have small : a < order N := lt_of_le_of_ne (parse_le _ _ _) h
    have eq : solveBits T.program xs = answer T.program a := if_neg h
    (root_finish T ys mem a small).elim fun c hc ↦
      ⟨c,⟨mem,len,p,(congrArg (fun out ↦ RootFinish T ys a out c) eq).mpr hc.1⟩,
        hc.2.trans (congrArg (fun n ↦ 1+n+(T.nodes + order N)) len).le⟩

theorem root_meter (T : Tree N) (xs : List Bool) :
    ∃ c, RootRun T xs (solveBits T.program xs) c ∧
      c ≤ 1 + T.program.keys.card + (T.nodes + order N) :=
  (root_meter_list T xs T.program.keys.toList (fun _ ↦ mem_toList) (length_toList _)).elim
    fun c hc ↦ ⟨c,⟨_,hc.1⟩,hc.2⟩

/-- One incumbent, at most one frame per node and one output per vertex. -/
theorem root_space (T : Tree N) :
    1 + T.nodes + order N ≤ 1 + 3*(order N+2) :=
  (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (readback_size T) _)

/-! ## Soundness for arbitrary local tie choices -/

/-- An incoming incumbent has already passed the safety check. -/
def inScan (k : ℕ) (a : Option Row) (ys : List Row) (r : Row) : Prop :=
  a = some r ∨ (r ∈ ys ∧ rootSafe k r)

def scanBest (P : Row → Prop) : Option Row → Prop
  | none => ∀ r, ¬P r
  | some r => P r ∧ ∀ y, P y → r.d ≤ y.d

theorem scan_transfer {P Q : Row → Prop} {a : Option Row} (h : scanBest P a)
    (sub : ∀ r, P r → Q r) (dom : ∀ y, Q y → ∃ x, P x ∧ x.d ≤ y.d) :
    scanBest Q a :=
  match a with
  | none => fun y hy ↦ (dom y hy).elim fun x hx ↦ h x hx.1
  | some r => ⟨sub r h.1,fun y hy ↦
      (dom y hy).elim fun x hx ↦ (h.2 x hx.1).trans hx.2⟩

theorem scan_step {x : Row} {a b out : Option Row} {ys : List Row}
    (h : scanBest (inScan k b ys) out)
    (valid : ∀ r, b = some r → inScan k a (x :: ys) r)
    (old : ∀ r, a = some r → ∃ y, b = some y ∧ y.d ≤ r.d)
    (new : rootSafe k x → ∃ y, b = some y ∧ y.d ≤ x.d) :
    scanBest (inScan k a (x :: ys)) out :=
  scan_transfer h
    (fun r hr ↦ hr.elim (valid r) fun t ↦ .inr ⟨List.mem_cons_of_mem _ t.1,t.2⟩)
    (fun r hr ↦
      have lift : (∃ y, b = some y ∧ y.d ≤ r.d) →
          ∃ y, inScan k b ys y ∧ y.d ≤ r.d :=
        fun hy ↦ hy.elim fun y h' ↦ ⟨y,.inl h'.1,h'.2⟩
      hr.elim (fun e ↦ lift (old r e)) fun t ↦
        (List.mem_cons.mp t.1).elim
          (fun e ↦ lift ((new (e ▸ t.2)).elim fun y hy ↦
            ⟨y,hy.1,hy.2.trans (congrArg Row.d e).ge⟩))
          (fun mr ↦ ⟨r,.inr ⟨mr,t.2⟩,le_rfl⟩))

theorem scan_base (k : ℕ) (a : Option Row) : scanBest (inScan k a []) a :=
  match a with
  | none => fun _ h ↦ h.elim (fun e ↦ nomatch e) (fun t ↦ nomatch t.1)
  | some _ => ⟨.inl rfl,fun _ h ↦ h.elim
      (fun e ↦ (congrArg Row.d (Option.some.inj e)).le) (fun t ↦ nomatch t.1)⟩

theorem scan_correct {a out : Option Row} {ys : List Row} {c : ℕ}
    (s : RootScan k a ys out c) :
    scanBest (inScan k a ys) out ∧ c = ys.length :=
  match s with
  | .done _ => ⟨scan_base _ _,rfl⟩
  | .skip bad tail =>
    have t := scan_correct tail
    ⟨scan_step t.1 (fun _ e ↦ .inl e) (fun y e ↦ ⟨y,e,le_rfl⟩)
      (fun h ↦ False.elim (bad h)),congrArg Nat.succ t.2⟩
  | .start good tail =>
    have t := scan_correct tail
    ⟨scan_step t.1
      (fun _ e ↦ (Option.some.inj e) ▸
        (show inScan _ none (_ :: _) _ from .inr ⟨List.mem_cons_self,good⟩))
      (fun _ e ↦ nomatch e) (fun _ ↦ ⟨_,rfl,le_rfl⟩),congrArg Nat.succ t.2⟩
  | .keep _ d tail =>
    have t := scan_correct tail
    ⟨scan_step t.1 (fun _ e ↦ .inl e) (fun y e ↦ ⟨y,e,le_rfl⟩)
      (fun _ ↦ ⟨_,rfl,d⟩),congrArg Nat.succ t.2⟩
  | .take good d tail =>
    have t := scan_correct tail
    ⟨scan_step t.1
      (fun _ e ↦ (Option.some.inj e) ▸
        (show inScan _ _ (_ :: _) _ from .inr ⟨List.mem_cons_self,good⟩))
      (fun _ e ↦ ⟨_,rfl,d.trans (congrArg Row.d (Option.some.inj e)).le⟩)
      (fun _ ↦ ⟨_,rfl,le_rfl⟩),congrArg Nat.succ t.2⟩

theorem pair_count {p : ℕ} {A : Type} {n : Bits → ℕ} {D : Mask (SV (Fin p) A)} {i w : ℕ}
    (h : PairWrites n D i w) : w = i+i :=
  match h with
  | .start => rfl
  | .next _ prev _ _ =>
    have ih := pair_count prev
    by omega

theorem read_correct {T : Tree N} {a : Row} {D : Mask N.V} {g i f : ℕ}
    (h : RootRead T a D g i f) :
    a ∈ T.program.keys ∧ T.recorded a D ∧ g = T.nodes ∧ i = order N ∧ f ≤ T.nodes :=
  RootRead.rec (motive := fun {N} T a D g i f _ ↦
    a ∈ T.program.keys ∧ T.recorded a D ∧ g = T.nodes ∧ i = order N ∧ f ≤ T.nodes)
    (fun slot e ↦ ⟨slot.1,e,rfl,Fintype.card_empty.symm,le_rfl⟩)
    (fun slot e ↦ ⟨slot.1,e,rfl,Fintype.card_unit.symm,le_rfl⟩)
    (fun slot op e _ _ u v ↦
      ⟨slot.1,⟨_,u.1,_,v.1,op,e,u.2.1,v.2.1⟩,
        congrArg Nat.succ (congrArg₂ (· + ·) u.2.2.1 v.2.2.1),
        (congrArg₂ (· + ·) u.2.2.2.1 v.2.2.2.1).trans (order_combine False _ _).symm,
        root_frames u.2.2.2.2 v.2.2.2.2⟩)
    (fun slot op e _ _ u v ↦
      ⟨slot.1,⟨_,u.1,_,v.1,op,e,u.2.1,v.2.1⟩,
        congrArg Nat.succ (congrArg₂ (· + ·) u.2.2.1 v.2.2.1),
        (congrArg₂ (· + ·) u.2.2.2.1 v.2.2.2.1).trans (order_combine True _ _).symm,
        root_frames u.2.2.2.2 v.2.2.2.2⟩)
    (fun slot col op e writes _ t ↦
      ⟨slot.1,⟨_,col,_,t.1,op,e,t.2.1⟩,congrArg Nat.succ t.2.2.1,
        (congrArg₂ (· + ·) (pair_count writes) t.2.2.2.1).trans
          ((Nat.add_assoc _ _ _).trans (order_attach _ _ _).symm),
        Nat.succ_le_succ t.2.2.2.2⟩) h

theorem root_memory {T : Tree N} {a : Row} {D : Mask N.V} {g i f : ℕ}
    (h : RootRead T a D g i f) : 1 + f + i ≤ 1 + 3*(order N+2) :=
  have q := (read_correct h).2.2.2
  (Nat.add_le_add (Nat.add_le_add_left q.2 1) q.1.le).trans (root_space T)

theorem root_cost {T : Tree N} {xs : List Bool} {out : Option (ℕ × Mask N.V)} {c : ℕ}
    (run : RootRun T xs out c) : c ≤ 1 + T.program.keys.card + (T.nodes + order N) :=
  run.elim fun _ h ↦
    have len := h.2.1
    RootFinish.rec (motive := fun _ _ c _ ↦
      c ≤ 1 + T.program.keys.card + (T.nodes + order N))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (fun _ s ↦
        (Nat.add_le_add_left ((scan_correct s).2.trans len).le 1).trans (Nat.le_add_right _ _))
      (fun _ s _ rd ↦
        have v := (read_correct rd).2.2
        Nat.add_le_add (Nat.add_le_add_left ((scan_correct s).2.trans len).le 1)
          (Nat.add_le_add v.1.le v.2.1.le)) h.2.2.2

theorem root_roster {T : Tree N} {ys : List Row}
    (mem : ∀ r, r ∈ ys ↔ r ∈ T.program.keys) (r : Row) :
    inScan k none ys r ↔ r ∈ shortlist T.program k :=
  (or_iff_right (show (none : Option Row) ≠ some r from nofun)).trans
    (mem_filter.trans (and_congr (mem r).symm (rootSafe_iff k r).symm)).symm

theorem root_no_winner {T : Tree N} {ys : List Row} {c : ℕ}
    (mem : ∀ r, r ∈ ys ↔ r ∈ T.program.keys) (s : RootScan k none ys none c) :
    Winning N.edge k none :=
  fun ⟨_,hd⟩ ↦ (offered N.simple T.program hd).elim fun r hr ↦
    (scan_correct s).1 r ((root_roster mem r).mpr hr.1)

theorem root_winner {T : Tree N} {ys : List Row} {c : ℕ} {r : Row}
    (mem : ∀ r, r ∈ ys ↔ r ∈ T.program.keys) (s : RootScan k none ys (some r) c) :
    Winning N.edge k (some (r.d,T.program.back r)) :=
  have best := (scan_correct s).1
  have sel := mem_filter.mp ((root_roster mem r).mp best.1)
  have eq := T.program.sound r sel.1
  have safe := (congrArg (fun a : Stat ↦ a.safe k) eq).mp ((row_safe r k).mp sel.2)
  ⟨congrArg Stat.d eq.symm,(safe_iff N.simple _ _).mp safe,fun _ he ↦
    (offered N.simple T.program he).elim fun w hw ↦
      (best.2 w ((root_roster mem w).mpr hw.1)).trans hw.2.le⟩

theorem root_small {n a k : ℕ} (lt : a < n) (eq : a = min n k) : a = k :=
  have s : k < n := Nat.lt_of_not_ge (fun h ↦ (ne_of_lt lt) (eq.trans (min_eq_left h)))
  eq.trans (min_eq_right s.le)

/-- Every legal resolution of ties is correct for the original binary input. -/
theorem root_winning [Nonempty N.V] {T : Tree N} {xs : List Bool}
    {out : Option (ℕ × Mask N.V)} {c : ℕ} (run : RootRun T xs out c) :
    Winning N.edge (raw 0 xs) out :=
  run.elim fun _ h ↦
    RootFinish.rec (motive := fun a out _ _ ↦
      a = min (order N) (raw 0 xs) → Winning N.edge (raw 0 xs) out)
      (fun eq ↦ infeasible N.simple (eq.le.trans (min_le_right _ _)))
      (fun lt s eq ↦
        (congrArg (fun k ↦ Winning N.edge k none) (root_small lt eq)).mp
          (root_no_winner h.1 s))
      (fun lt s back _ eq ↦
        (congrArg₂ (fun k D ↦ Winning N.edge k (some (_,D))) (root_small lt eq)
          back.symm).mp (root_winner h.1 s))
      h.2.2.2 (parse_eq _ _ _)

end Placement
