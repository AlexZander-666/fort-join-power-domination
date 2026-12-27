import Address

/-!
# Backpointers
A stored placement can be recovered from actual child slots. The large mask is
the denotation of the recursive instructions, not a field in every entry.
-/
noncomputable section
open Classical Finset
namespace Placement
variable {A B J : Type} [Fintype A] [Fintype B] {G : Graph A} {H : Graph B}

theorem stored_take (G : Graph A) (S : Finset J) (write : J → Row) (back : J → Mask A)
    (s : ∀ i ∈ S, (write i).read = stat G (back i))
    (c : ∀ D, ∃ i ∈ S, (write i).read = stat G D)
    {r : Row} (h : r ∈ (store G S write back s c).keys) :
    ∃ i ∈ S, write i = r ∧ (store G S write back s c).back r = back i :=
  have key : r ∈ S.image write := h
  have a := choose_spec (mem_image.mp key)
  ⟨choose (mem_image.mp key),a.1,a.2,dif_pos key⟩

theorem binary_pointer (j : Prop) (L : Book G) (R : Book H) (op : Row → Row → Row)
    (opS : Stat → Stat → Stat) (num : ∀ a b, (op a b).read = opS a.read b.read)
    (law : ∀ D E, stat (glue j G H) (pair D E) = opS (stat G D) (stat H E))
    {r : Row} (h : r ∈ (twoBooks j L R op opS num law).keys) :
    ∃ a ∈ L.keys, ∃ b ∈ R.keys, op a b = r ∧
      (twoBooks j L R op opS num law).back r = pair (L.back a) (R.back b) :=
  have split := stored_take (glue j G H) (L.keys ×ˢ R.keys)
    (fun q ↦ op q.1 q.2) (fun q ↦ pair (L.back q.1) (R.back q.2))
    (fun q inS ↦ (num q.1 q.2).trans
      ((congrArg₂ opS (L.sound q.1 (mem_product.mp inS).1)
        (R.sound q.2 (mem_product.mp inS).2)).trans (law _ _).symm))
    (fun F ↦ (split_mask F).elim fun D z ↦ z.elim fun E e ↦
      (L.cover D).elim fun a ha ↦ (R.cover E).elim fun b hb ↦
      ⟨(a,b),mem_product.mpr ⟨ha.1,hb.1⟩,(num a b).trans
        ((congrArg₂ opS ha.2 hb.2).trans ((law D E).symm.trans (congrArg (stat _) e)))⟩) h
  split.elim fun q a ↦ ⟨q.1,(mem_product.mp a.1).1,q.2,(mem_product.mp a.1).2,a.2⟩

theorem spider_pointer (t : Prop) (p : ℕ) (T : Book G) {r : Row}
    (h : r ∈ (spBook t p T).keys) :
    ∃ n ∈ colors p, ∃ a ∈ T.keys, Row.sp t p (Fintype.card A) (universal G) a n = r ∧
      (spBook t p T).back r = wrap (install p n) (T.back a) :=
  let write := fun q : (Bits → ℕ) × Row ↦ Row.sp t p (Fintype.card A) (universal G) q.2 q.1
  let S := colorRange p ×ˢ T.keys
  let back := fun q : (Bits → ℕ) × Row ↦ wrap (install p q.1) (T.back q.2)
  have mem : r ∈ S.image write := h
  let x := choose (mem_image.mp mem)
  have w := choose_spec (mem_image.mp mem)
  have good : x.1 ∈ colors p := colorRange_eq p ▸ (mem_product.mp w.1).1
  have ret : (spBook t p T).back r = back x := dif_pos mem
  ⟨x.1,good,x.2,(mem_product.mp w.1).2,w.2,ret⟩

theorem answer_pointer (T : Book G) (k : ℕ) {d : ℕ} {D : Mask A}
    (h : answer T k = some (d,D)) :
    ∃ r ∈ T.keys, r.d = d ∧ T.back r = D :=
  if ok : (shortlist T k).Nonempty then
    let m := exists_min_image (shortlist T k) Row.d ok
    let r := choose m
    have e : answer T k = some (r.d,T.back r) := dif_pos ok
    have v := Prod.mk.inj (Option.some.inj (e.symm.trans h))
    ⟨r,(mem_filter.mp (choose_spec m).1).1,v⟩
  else
    have e : answer T k = none := dif_neg ok
    nomatch e.symm.trans h

theorem root_pointer (T : Book G) (xs : List Bool) {d : ℕ} {D : Mask A}
    (h : solveBits T xs = some (d,D)) :
    ∃ r ∈ T.keys, r.d = d ∧ T.back r = D :=
  if eq : parse (Fintype.card A) 0 xs = Fintype.card A then
    have z : solveBits T xs = none := if_pos eq
    nomatch z.symm.trans h
  else
    have z : solveBits T xs = answer T (parse (Fintype.card A) 0 xs) := if_neg eq
    answer_pointer T _ (z.symm.trans h)

end Placement
