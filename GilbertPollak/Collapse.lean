module

public import GilbertPollak.Polygons

@[expose] public section

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

/-! Collapsing a consecutive run of vertices. The representative
can be either endpoint. Sorting the retained labels gives a smaller
index type with the induced circular order. -/

def Arc (a b x : Fin n) : Prop := x = a ∨ x = b ∨ Ccw a x b

theorem Arc.start (a b : Fin n) : Arc a b a := .inl rfl
theorem Arc.stop (a b : Fin n) : Arc a b b := .inr (.inl rfl)

theorem Arc.nrev (h : Arc a b x) : ¬ Ccw b x a := by
  rcases h with rfl|rfl|e
  · exact fun k => k.next.ne rfl
  · exact fun k => k.ne rfl
  · exact fun k => e.asym k.next

theorem arc_other (ab : a ≠ b) (h : ¬ Arc a b x) : Ccw b x a := by
  rcases ccw_cases ab x with e|e|e|e
  · exact (h (.inl e)).elim
  · exact (h (.inr (.inl e))).elim
  · exact (h (.inr (.inr e))).elim
  · exact e

theorem Ccw.no_arc (h : Ccw a b c) : ¬ Arc c a b := fun k => k.nrev h

theorem Ccw.contained (h : Ccw a b c) (k : Ccw a x b) : Ccw a x c :=
  (k.skip h).1

theorem Ccw.no_inside (h : Ccw a b c) (k : Ccw a x b) : ¬ Ccw a c x :=
  fun l => (h.contained k).asym l.next.next

theorem Ccw.port (h : Ccw b x a) (k : Ccw b y a) (s : Arc a b i) (t : Arc a b j)
    (l : Ccw i x y) : Ccw j x y := by
  have help (u : Fin n) (hu : Arc a b u) : Ccw u x y ↔ Ccw b x y := by
    rcases hu with rfl|rfl|e
    · unfold Ccw at h k ⊢
      omega
    · rfl
    have ux := (h.skip e.next.next).1
    have uy := (k.skip e.next.next).1
    have u1 : Ccw b x u := ux
    have u2 : Ccw b y u := uy
    unfold Ccw at u1 u2 ⊢
    omega
  exact (help _ t).mpr ((help _ s).mp l)

def retractIndex (a b z x : Fin n) : Fin n := if Arc a b x then z else x

theorem retract_out {z : Fin n} (ab : a ≠ b) (h : retractIndex a b z i ≠ z) :
    Ccw b i a ∧ retractIndex a b z i = i := by
  have e : ¬ Arc a b i := fun e => h (ite_eq_left e)
  exact ⟨arc_other ab e,ite_eq_right e⟩

theorem retract_ccw {z : Fin n} (ab : a ≠ b) (hz : Arc a b z)
    (h : Ccw (retractIndex a b z i) (retractIndex a b z j) (retractIndex a b z x)) :
    Ccw i j x := by
  have step : ∀ i j x, Ccw (retractIndex a b z i) (retractIndex a b z j)
      (retractIndex a b z x) → Arc a b i → Ccw i j x := by
    intro i j x k hi
    rw [show retractIndex a b z i = z from ite_eq_left hi] at k
    obtain ⟨l,r⟩ := retract_out ab k.ne.symm
    obtain ⟨s,t⟩ := retract_out ab k.next.next.ne
    rw [r,t] at k
    exact l.port s hz hi k
  by_cases u : Arc a b i
  · exact step _ _ _ h u
  by_cases v : Arc a b j
  · exact (step _ _ _ h.next v).next.next
  by_cases w : Arc a b x
  · exact (step _ _ _ h.next.next w).next
  simpa only [retractIndex,ite_eq_right u,ite_eq_right v,ite_eq_right w] using h

structure Compression (n : ℕ) where
  k : ℕ
  smaller : k < n
  code : Fin n → Fin k
  rep : Fin k → Fin n
  section_eq : ∀ i, code (rep i) = i
  reflect : ∀ i j x, Ccw (code i) (code j) (code x) → Ccw i j x

theorem compress_run {z : Fin n} (ab : a ≠ b) (hz : Arc a b z) :
    ∃ F : Compression n, ∀ i, F.rep (F.code i) = retractIndex a b z i := by
  let r := retractIndex a b z
  have idem : ∀ i, r (r i) = r i := by
    intro i
    by_cases h : Arc a b i <;> simp [r,retractIndex,hz,h]
  let S := univ.image r
  let e := S.orderIsoOfFin rfl
  have mem (i : Fin n) : r i ∈ S := mem_image_of_mem r (mem_univ _)
  have fix (x : S) : r x.val = x.val := by
    obtain ⟨y,_,he⟩ := mem_image.mp x.property
    rw [← he,idem]
  let f := fun i => e.symm ⟨r i,mem i⟩
  let s := fun i => (e i).val
  have eq (i : Fin n) : s (f i) = r i := by simp [s,f]
  have se (i : Fin S.card) : f (s i) = i := by
    apply e.injective
    exact Subtype.ext ((eq _).trans (fix (e i)))
  have nd : S.card < n := by
    conv_rhs => rw [← Fintype.card_fin n,← card_univ]
    apply card_lt_card
    refine (ssubset_iff_of_subset (subset_univ _)).mpr ?_
    by_cases za : z = a
    · refine ⟨b,mem_univ _,fun h => ?_⟩
      have hh := fix ⟨b,h⟩
      change r b = b at hh
      exact ab (za.symm.trans ((show z = r b from (ite_eq_left (Arc.stop a b)).symm).trans hh))
    · refine ⟨a,mem_univ _,fun h => ?_⟩
      exact za ((show z = r a from (ite_eq_left (Arc.start a b)).symm).trans (fix ⟨a,h⟩))
  refine ⟨⟨_,nd,f,s,se,?_⟩,eq⟩
  intro i j x h
  have mon : StrictMono s := fun _ _ h => e.strictMono h
  apply retract_ccw ab hz
  change Ccw (r i) (r j) (r x)
  rw [← eq,← eq,← eq]
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨mon u,mon v⟩
  · exact .inr (.inl ⟨mon u,mon v⟩)
  · exact .inr (.inr ⟨mon u,mon v⟩)

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! The induced triangulation can be defined without an enumeration
of its faces. Any image chord with a nonempty gap has a face there,
by minimizing the size of the original gap over its preimages. -/

def gapSize (i j : Fin n) : ℕ := (univ.filter (fun x => Ccw i j x)).card

theorem Ccw.gaps (h : Ccw a b c) :
    gapSize a c < gapSize a b ∧ gapSize c b < gapSize a b := by
  constructor
  · apply card_lt_card
    have sub : univ.filter (fun x => Ccw a c x) ⊆ univ.filter (fun x => Ccw a b x) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(h.skip (mem_filter.mp hx).2).1⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩,fun k => (mem_filter.mp k).2.next.ne rfl⟩
  · apply card_lt_card
    have sub : univ.filter (fun x => Ccw c b x) ⊆ univ.filter (fun x => Ccw a b x) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,
        (((mem_filter.mp hx).2.next).skip h.next).1.next.next⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩,fun k => (mem_filter.mp k).2.next.next.ne rfl⟩

theorem Compression.forward (F : Compression n) (h : Ccw a b c)
    (u : F.code a ≠ F.code b) (v : F.code b ≠ F.code c) (w : F.code c ≠ F.code a) :
    Ccw (F.code a) (F.code b) (F.code c) := by
  rcases ccw_cases u (F.code c) with e|e|k|k
  · exact (w e).elim
  · exact (v e.symm).elim
  · exact (h.asym (F.reflect _ _ _ k.next.next)).elim
  · exact k.next.next

theorem Compression.tight (F : Compression n) (P : Polygon T)
    {r s z : Fin F.k} (h : Chord T a b) (l : F.code a = r) (m : F.code b = s)
    (o : Ccw r s z) :
    ∃ t ∈ T, ∃ i j k, Cyclic t i j k ∧ F.code i = r ∧ F.code j = s ∧
        Ccw r s (F.code k) := by
  let A := univ.filter fun ij : Fin n × Fin n =>
    Chord T ij.1 ij.2 ∧ F.code ij.1 = r ∧ F.code ij.2 = s
  have hn : A.Nonempty := ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h,l,m⟩⟩
  obtain ⟨⟨i,j⟩,he,hm⟩ := exists_min_image A (fun ij => gapSize ij.1 ij.2) hn
  have ij : Chord T i j ∧ F.code i = r ∧ F.code j = s := (mem_filter.mp he).2
  obtain ⟨kij,rfl,rfl⟩ := ij
  have cc := F.reflect i j (F.rep z) (by rwa [F.section_eq])
  obtain ⟨t,ht,k,(cy : Cyclic t i j k)⟩ := P.filled _ _ kij _ cc
  have v := (P.sorted _ ht).ccw cy
  refine ⟨t,ht,i,j,k,cy,rfl,rfl,F.forward v o.ne ?_ ?_⟩
  · intro eq
    exact (not_le_of_gt v.gaps.1) (hm (i,k) (mem_filter.mpr
      ⟨mem_univ _,(cy_chord ht cy.next.next).symm,rfl,eq.symm⟩))
  · intro eq
    exact (not_le_of_gt v.gaps.2) (hm (k,j) (mem_filter.mpr
      ⟨mem_univ _,(cy_chord ht cy.next).symm,eq,rfl⟩))

def HasPreimage (F : Compression n) (K : Fin n → Prop) (t : Face (Fin n)) (i : Fin F.k) :=
  ∃ x, Has t x ∧ K x ∧ F.code x = i

def Projects (F : Compression n) (T : Finset (Face (Fin n))) (K : Fin n → Prop) :=
  ∀ t ∈ T, ∃ u ∈ T, ∀ i, Has t i → HasPreimage F K u (F.code i)

def quotientFaces (F : Compression n) (T : Finset (Face (Fin n))) (K : Fin n → Prop) :=
  univ.filter fun v : Face (Fin F.k) => (SortedFace v ∨ F.k ≤ 2) ∧
    ∃ t ∈ T, ∀ i, Has v i → HasPreimage F K t i

theorem quotient_chord {r s : Fin F.k} (h : Chord (quotientFaces F T K) r s) :
    ∃ i j, Chord T i j ∧ F.code i = r ∧ F.code j = s := by
  obtain ⟨v,hv,hr,hs⟩ := h
  obtain ⟨t,ht,k⟩ := (mem_filter.mp hv).2.2
  obtain ⟨i,hi,_,ei⟩ := k _ hr
  obtain ⟨j,hj,_,ej⟩ := k _ hs
  exact ⟨i,j,⟨t,ht,hi,hj⟩,ei,ej⟩

theorem Projects.canon (h : Projects F T K) (ht : t ∈ T) (cy : Cyclic t a b c)
    {v : Face (Fin F.k)} (hv : SortedFace v ∨ F.k ≤ 2)
    (w : Cyclic v (F.code a) (F.code b) (F.code c)) : v ∈ quotientFaces F T K := by
  obtain ⟨u,hu,pre⟩ := h _ ht
  refine mem_filter.mpr ⟨mem_univ _,hv,u,hu,?_⟩
  intro i hi
  rcases (w.has i).mp hi with rfl|rfl|rfl
  · exact pre _ ((cy.has _).mpr (.inl rfl))
  · exact pre _ ((cy.has _).mpr (.inr (.inl rfl)))
  · exact pre _ ((cy.has _).mpr (.inr (.inr rfl)))

theorem Projects.border (h : Projects F T K) (P : Polygon T)
    {r s z : Fin F.k} (k : Chord T a b) (l : F.code a = r) (m : F.code b = s)
    (o : Ccw r s z) : Border (quotientFaces F T K) r s := by
  obtain ⟨t,ht,i,j,x,cy,ei,ej,d⟩ := F.tight P k l m o
  clear l m
  subst r s
  obtain ⟨v,hv,w⟩ := d.canon
  exact ⟨v,h.canon ht cy (.inl hv) w,cyc_dart w⟩

theorem Projects.polygon (h : Projects F T K) (P : Polygon T) (size : 2 < F.k) :
    Polygon (quotientFaces F T K) := by
  refine ⟨fun _ ht => (mem_filter.mp ht).2.1.resolve_right (not_le_of_gt size),?_,?_⟩
  · intro i j ij x y xy l r
    obtain ⟨a,b,ab,rfl,rfl⟩ := quotient_chord ij
    obtain ⟨c,d,cd,rfl,rfl⟩ := quotient_chord xy
    exact P.planar _ _ ab _ _ cd (F.reflect _ _ _ l) (F.reflect _ _ _ r)
  · intro i j ij x l
    obtain ⟨a,b,k,rfl,rfl⟩ := quotient_chord ij
    exact h.border P k rfl rfl l

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! Pushforward of nonnegative barycentric coordinates. -/

variable {m : ℕ} {u : Face (Fin n)} {w : Fin n → ℝ}

theorem Has.inFace (ha : Has t i) : InFace t (atom i) := by
  rcases ha with rfl|rfl|rfl
  · exact .first _
  · exact .second _
  · exact .third _

theorem Has.seam_in (ha : Has t i) (hb : Has t j) {s : ℝ} (l : 0 ≤ s) (r : s ≤ 1) :
    InFace t (seam i j s) := by
  by_cases ne : i = j
  · subst j
    rw [show seam i i s = atom i by funext x;simp [seam,blend];ring]
    exact ha.inFace
  rcases dart_of_has ha hb ne with h|h
  · exact h.contains l r
  · rw [seam_rev];exact h.contains (by linarith) (by linarith)

theorem InFace.move (h : InFace t w) (k : ∀ i, w i ≠ 0 → Has u i) :
    InFace u w := by
  obtain ⟨a,b,c⟩ := u
  have two : ∀ i j, Has (a,b,c) i → Has (a,b,c) j →
      (∀ x, w x ≠ 0 → x = i ∨ x = j) → InFace (a,b,c) w := by
    intro i j hi hj l
    by_cases ne : i = j
    · subst j
      rw [h.single fun x hx => (l _ hx).elim id id]
      exact hi.inFace
    obtain ⟨s,hs,hs',e⟩ := h.pair ne l
    rw [e];exact hi.seam_in hj hs hs'
  by_cases ab : a = b
  · subst b
    exact two _ _ (.inl rfl) (.inr (.inr rfl)) (by simpa [Has] using k)
  by_cases ac : a = c
  · subst c
    exact two _ _ (.inl rfl) (.inr (.inl rfl)) (by
      intro i hi;have := k i hi;unfold Has at this;dsimp at this;tauto)
  by_cases bc : b = c
  · subst c
    exact two _ _ (.inl rfl) (.inr (.inl rfl)) (by simpa [Has] using k)
  exact h.reassign ab ac bc k

theorem InFace.exists_weight (h : InFace t w) : ∃ i, w i ≠ 0 := by
  by_contra! e
  have := h.total
  simp [e] at this

theorem InFace.shared (ha : InFace t w) (hb : InFace u w) : ∃ i, Has t i ∧ Has u i := by
  obtain ⟨i,hi⟩ := ha.exists_weight
  exact ⟨_,ha.support hi,hb.support hi⟩

def spread (f : Fin n → Fin m) (w : Fin n → ℝ) (i : Fin m) :=
  ∑ j, w j * atom (f j) i

def faceMap (f : Fin n → Fin m) (t : Face (Fin n)) := (f t.1,f t.2.1,f t.2.2)

theorem spread_atom (f : Fin n → Fin m) (i : Fin n) : spread f (atom i) = atom (f i) := by
  funext k
  unfold spread
  rw [sum_eq_single_of_mem i (mem_univ i) (fun x _ hx => by simp [atom,hx])]
  simp [atom]

theorem spread_blend (f : Fin n → Fin m) (t : Face (Fin n)) (x y : ℝ) :
    spread f (blend t x y) = blend (faceMap f t) x y := by
  funext i
  simp only [spread,blend,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  change (1-x-y) * spread f (atom t.1) i + x * spread f (atom t.2.1) i +
    y * spread f (atom t.2.2) i = _
  rw [spread_atom,spread_atom,spread_atom]
  rfl

theorem InFace.spread_mem (h : InFace t w) (f : Fin n → Fin m) :
    InFace (faceMap f t) (spread f w) := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  exact ⟨x,y,hx,hy,hxy,spread_blend ..⟩

theorem spread_dev (f : Fin n → Fin m) (q : Fin m → Plane) (w : Fin n → ℝ) :
    dev q (spread f w) = dev (q ∘ f) w := by
  simp only [dev,spread,sum_smul,mul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← smul_sum]
  exact congrArg (fun z => w i • z) (dev_atom q (f i))

theorem dev_agree {q : Fin n → Plane} (h : ∀ i, w i ≠ 0 → p i = q i) : dev p w = dev q w := by
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [h i hi]

theorem spread_agree {f g : Fin n → Fin m} (h : ∀ i, w i ≠ 0 → f i = g i) :
    spread f w = spread g w := by
  funext x
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [h i hi]

theorem spread_comp {l : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin l) (w : Fin n → ℝ) :
    spread g (spread f w) = spread (g ∘ f) w := by
  funext i
  simp only [spread,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  exact congrArg (fun r => w j * r i) (spread_atom g (f j))

theorem spread_id (w : Fin n → ℝ) : spread id w = w := by
  funext i;simp [spread,atom]

theorem spread_single (h : InFace t w) (f : Fin n → Fin m) (r : Fin m)
    (k : ∀ i, w i ≠ 0 → f i = r) : spread f w = atom r := by
  rw [spread_agree (g := fun _ => r) k]
  funext i
  simp only [spread,← sum_mul,h.total,one_mul]

theorem spread_witness {f : Fin n → Fin m} {i : Fin m} (h : spread f w i ≠ 0) :
    ∃ j, w j ≠ 0 ∧ f j = i := by
  by_contra! k
  apply h
  apply sum_eq_zero
  intro j _
  by_cases e : w j = 0
  · simp [e]
  · simp [atom,(k j e).symm]

theorem Has.of_map {f : Fin n → Fin m} {r : Fin m} (h : Has (faceMap f t) r) :
    ∃ i, Has t i ∧ f i = r := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,.inl rfl,rfl⟩
  · exact ⟨_,.inr (.inl rfl),rfl⟩
  · exact ⟨_,.inr (.inr rfl),rfl⟩

theorem Has.map (h : Has t i) (f : Fin n → Fin m) : Has (faceMap f t) (f i) := by
  rcases h with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

theorem Complex.exits (C : Complex T) (F : Compression n) (r : Fin F.k) (size : 2 < F.k) :
    ∃ a b, Chord T a b ∧ F.code a = r ∧ F.code b ≠ r := by
  by_contra! h
  have move {x y : Point T} {l : ℝ} (N : Walk 0 T x y l)
      (hx : ∃ i, x.val i ≠ 0 ∧ F.code i = r) : ∃ j, y.val j ≠ 0 ∧ F.code j = r := by
    induction N with
    | stay => exact hx
    | step t ht k m _ ih =>
      obtain ⟨i,hi,eq⟩ := hx
      obtain ⟨j,hj⟩ := m.exists_weight
      exact ih ⟨j,hj,h i j ⟨_,ht,k.support hi,m.support hj⟩ eq⟩
  have sz : 1 < (univ : Finset (Fin F.k)).card := by simp;omega
  obtain ⟨s,_,ne⟩ := exists_mem_ne sz r
  obtain ⟨_,N⟩ := C.connected (vertex C (F.rep r)) (vertex C (F.rep s))
  obtain ⟨j,hj,hk⟩ := move N ⟨_,by simp [vertex,atom],F.section_eq _⟩
  have eq : j = F.rep s := by simpa [vertex,atom] using hj
  exact ne ((F.section_eq s).symm.trans (eq ▸ hk))

theorem Projects.edge (h : Projects F T K) (P : Polygon T) (size : 2 < F.k)
    (k : Chord T a b) (ne : F.code a ≠ F.code b) :
    Chord (quotientFaces F T K) (F.code a) (F.code b) := by
  have ex : ∃ i : Fin F.k, i ≠ F.code a ∧ i ≠ F.code b := by
    by_contra! no
    have le : (univ : Finset (Fin F.k)) ⊆ {F.code a,F.code b} := by
      intro i _
      by_cases e : i = F.code a
      · simp [e]
      · simp [no i e]
    have := card_le_card le
    rw [card_univ,Fintype.card_fin,card_pair ne] at this
    exact (not_le_of_gt size) this
  obtain ⟨x,u,v⟩ := ex
  rcases ccw_cases ne x with e|e|o|o
  · exact (u e).elim
  · exact (v e).elim
  · exact (h.border P k.symm rfl rfl o.next.next).chord.symm
  · exact (h.border P k rfl rfl o.next.next).chord

theorem Projects.cover (h : Projects F T K) (P : Polygon T) (C : Complex T) (ht : t ∈ T) :
    ∃ u ∈ quotientFaces F T K, ∀ i, Has t i → Has u (F.code i) := by
  rcases le_or_gt F.k 2 with sm|size
  · exact ⟨faceMap F.code t,h.canon ht (a := t.1) (b := t.2.1) (c := t.2.2)
      (.inl rfl) (.inr sm) (.inl rfl),fun i hi => hi.map F.code⟩
  by_cases pair : ∃ a b, Has t a ∧ Has t b ∧ F.code a ≠ F.code b
  · obtain ⟨a,b,ha,hb,ab⟩ := pair
    have help : ∀ a b c, Cyclic t a b c → F.code a ≠ F.code b →
        ∃ u ∈ quotientFaces F T K, ∀ i, Has t i → Has u (F.code i) := by
      intro i j k cy ne
      by_cases both : F.code k = F.code i ∨ F.code k = F.code j
      · obtain ⟨u,hu,hi,hj⟩ := h.edge P size (cy_chord ht cy) ne
        refine ⟨_,hu,?_⟩
        intro x hx
        rcases (cy.has x).mp hx with rfl|rfl|rfl
        · exact hi
        · exact hj
        · rcases both with e|e
          · rw [e];exact hi
          · rw [e];exact hj
      push Not at both
      obtain ⟨u,hu,w⟩ := (F.forward ((P.sorted _ ht).ccw cy) ne both.2.symm both.1).canon
      refine ⟨u,h.canon ht cy (.inl hu) w,?_⟩
      intro x hx
      rw [w.has]
      rcases (cy.has x).mp hx with rfl|rfl|rfl <;> simp
    rcases dart_of_has ha hb (ne_of_apply_ne F.code ab) with ⟨c,k⟩|⟨c,k⟩
    · exact help _ _ _ k ab
    · exact help _ _ _ k ab.symm
  push Not at pair
  obtain ⟨i,j,ij,l,r⟩ := C.exits F (F.code t.1) size
  obtain ⟨u,hu,hi,_⟩ := h.edge P size ij (fun e => r (e.symm.trans l))
  refine ⟨_,hu,fun x hx => ?_⟩
  rw [pair x t.1 hx (.inl rfl),← l]
  exact hi

theorem Projects.member (h : Projects F T K) (P : Polygon T) (C : Complex T) (x : Point T) :
    Carried (quotientFaces F T K) (spread F.code x.val) := by
  obtain ⟨t,ht,hx⟩ := x.property
  obtain ⟨u,hu,hk⟩ := h.cover P C ht
  refine ⟨_,hu,(hx.spread_mem _).move ?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := spread_witness hi
  exact hk _ (hx.support hj)

def Projects.mapPoint (h : Projects F T K) (P : Polygon T) (C : Complex T) (x : Point T) :
    Point (quotientFaces F T K) := ⟨_,h.member P C x⟩

theorem Projects.connected (h : Projects F T K) (P : Polygon T) (C : Complex T) :
    Complex (quotientFaces F T K) := by
  let f := h.mapPoint P C
  have onv (i : Fin F.k) : (f (vertex C (F.rep i))).val = atom i :=
    (spread_atom F.code (F.rep i)).trans (by rw [F.section_eq])
  have step {x y : Point T} {l : ℝ} (N : Walk 0 T x y l) :
      ∃ r, Walk 0 (quotientFaces F T K) (f x) (f y) r := by
    induction N with
    | stay => exact ⟨_,.stay _⟩
    | @step x y z r t ht hx hy _ ih =>
      obtain ⟨u,hu,hk⟩ := h.cover P C ht
      have transfer (v : Point T) (hv : InFace t v.val) : InFace u (f v).val := by
        apply (hv.spread_mem F.code).move
        intro i hi
        obtain ⟨j,hj,rfl⟩ := spread_witness hi
        exact hk _ (hv.support hj)
      obtain ⟨_,tail⟩ := ih
      exact ⟨_,.step _ hu (transfer _ hx) (transfer _ hy) tail⟩
  have link (x : Point (quotientFaces F T K)) :
      ∃ y : Point T, ∃ l, Walk 0 (quotientFaces F T K) x (f y) l := by
    obtain ⟨t,ht,hx⟩ := x.property
    refine ⟨vertex C (F.rep t.1),_,direct _ _ ht hx ?_⟩
    rw [onv]
    exact .first _
  refine ⟨fun i => (onv i) ▸ (f (vertex C (F.rep i))).property,?_⟩
  intro x y
  obtain ⟨u,_,l⟩ := link x
  obtain ⟨v,_,r⟩ := link y
  obtain ⟨_,N⟩ := C.connected u v
  obtain ⟨_,mid⟩ := step N
  exact ⟨_,(l.join mid).join r.reverse⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! Distances in a quotient triangulation. A linear map acts on
each lift separately. Different lifts of one point are only required
to coincide in the pseudometric. -/

variable {C : Complex T}

def Kept (K : Fin n → Prop) (x : Point T) := ∀ i, x.val i ≠ 0 → K i

structure Retention (F : Compression n) (K : Fin n → Prop) (C : Complex T)
    (p : Fin n → Plane) : Prop where
  proj : Projects F T K
  reps : ∀ i, K (F.rep i)
  pos : ∀ i, K i → p (F.rep (F.code i)) = p i
  unique : ∀ x y : Point T, Kept K x → Kept K y →
    spread F.code x.val = spread F.code y.val → intrinsic p x y = 0

def Compression.placed (F : Compression n) (p : Fin n → Plane) : Fin F.k → Plane :=
  p ∘ F.rep

theorem Retention.dev (h : Retention F K C p) {x : Point T} (k : Kept K x) :
    Surface.dev (F.placed p) (spread F.code x.val) = Surface.dev p x.val := by
  rw [spread_dev]
  exact dev_agree fun i hi => h.pos _ (k _ hi)

theorem lift_indices {u : Face (Fin F.k)} (hu : u ∈ quotientFaces F T K) :
    ∃ t ∈ T, ∃ f : Fin F.k → Fin n, ∀ i, Has u i → Has t (f i) ∧ K (f i) ∧ F.code (f i) = i := by
  obtain ⟨t,ht,g⟩ := (mem_filter.mp hu).2.2
  have step (i : Fin F.k) : ∃ j, Has u i → Has t j ∧ K j ∧ F.code j = i := by
    by_cases h : Has u i
    · obtain ⟨j,l⟩ := g _ h
      exact ⟨_,fun _ => l⟩
    · exact ⟨F.rep i,fun k => (h k).elim⟩
  choose f hf using step
  exact ⟨_,ht,f,hf⟩

theorem lift_bary {u : Face (Fin F.k)} (hu : u ∈ quotientFaces F T K) :
    ∃ t ∈ T, ∀ x : Point (quotientFaces F T K), InFace u x.val →
    ∃ y : Point T, InFace t y.val ∧ Kept K y ∧ spread F.code y.val = x.val := by
  obtain ⟨t,ht,f,hf⟩ := lift_indices hu
  refine ⟨t,ht,?_⟩
  intro x hx
  have mem : InFace t (spread f x.val) := by
    apply (hx.spread_mem f).move
    intro i hi
    obtain ⟨j,hj,rfl⟩ := spread_witness hi
    exact (hf j (hx.support hj)).1
  refine ⟨⟨_,t,ht,mem⟩,mem,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := spread_witness (show spread f x.val i ≠ 0 from hi)
    exact (hf j (hx.support hj)).2.1
  · change spread F.code (spread f x.val) = x.val
    rw [spread_comp,spread_agree (f := F.code ∘ f) (w := x.val) (g := id) (fun i hi => (hf _ (hx.support hi)).2.2),spread_id]

theorem Retention.reverse (h : Retention F K C p)
    (D : Complex (quotientFaces F T K)) (i j : Fin F.k) :
    intrinsic p (vertex C (F.rep i)) (vertex C (F.rep j)) ≤
      intrinsic (F.placed p) (vertex D i) (vertex D j) := by
  have aux {x y : Point (quotientFaces F T K)} {l : ℝ} (N : Walk (F.placed p) (quotientFaces F T K) x y l)
      (a b : Point T) (ka : Kept K a) (kb : Kept K b)
      (ha : spread F.code a.val = x.val) (hb : spread F.code b.val = y.val) :
      intrinsic p a b ≤ l := by
    induction N generalizing a with
    | stay => exact (h.unique _ _ ka kb (ha.trans hb.symm)).le
    | @step x y z r u hu hx hy _ ih =>
      obtain ⟨t,ht,back⟩ := lift_bary hu
      obtain ⟨v,hv,kv,ev⟩ := back _ hx
      obtain ⟨w,hw,kw,ew⟩ := back _ hy
      have l1 := h.unique a v ka kv (ha.trans ev.symm)
      have l2 := C.common ht hv hw p
      rw [← h.dev kv,← h.dev kw,ev,ew] at l2
      have l3 := ih w kw ew hb
      exact (C.triangle p a v b).trans (by
        rw [l1,zero_add]
        exact (C.triangle p v w b).trans (add_le_add l2.le l3))
  have hk (x : Fin F.k) : Kept K (vertex C (F.rep x)) := by
    intro y hy
    have e : y = F.rep x := by simpa [vertex,atom] using hy
    rw [e];exact h.reps _
  have eq (x : Fin F.k) : spread F.code (vertex C (F.rep x)).val = (vertex D x).val :=
    (spread_atom _ _).trans (by rw [F.section_eq];rfl)
  exact D.lower fun _ N => aux N _ _ (hk i) (hk j) (eq i) (eq j)

theorem SortedFace.cyclic (h : SortedFace t) (ha : Has t a) (hb : Has t b) (hc : Has t c)
    (cc : Ccw a b c) : Cyclic t a b c := by
  obtain ⟨r,s,w⟩ := t
  change r < s ∧ s < w at h
  simp only [Has] at ha hb hc
  unfold Ccw at cc
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | omega

theorem Retention.oriented (h : Retention F K C p) (P : Polygon T) (o : Oriented T p)
    (size : 2 < F.k) : Oriented (quotientFaces F T K) (F.placed p) := by
  intro u hu
  obtain ⟨t,ht,f,hf⟩ := lift_indices hu
  have c := (h.proj.polygon P size).sorted _ hu
  have x := hf _ (.inl rfl)
  have y := hf _ (.inr (.inl rfl))
  have z := hf _ (.inr (.inr rfl))
  have r := (P.sorted _ ht).cyclic x.1 y.1 z.1 (F.reflect _ _ _ (by
    rw [x.2.2,y.2.2,z.2.2];exact .inl c))
  have e (i) (hi : Has u i) : F.placed p i = p (f i) := by
    have k := h.pos _ (hf i hi).2.1
    rw [(hf i hi).2.2] at k
    exact k
  rw [area,e _ (.inl rfl),e _ (.inr (.inl rfl)),e _ (.inr (.inr rfl)),← r.area_eq]
  exact o _ ht

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! A simultaneous distance estimate for a pair of projections suffices
for point gluing. The vertices at the common point may have several
different names at zero intrinsic distance. -/

variable {C : Complex T} {G : Compression n} {J : Fin n → Prop}

theorem dev_shift (x : Point T) (p : Fin n → Plane) (o : Plane) :
    dev (fun i => p i - o) x.val = dev p x.val - o := by
  obtain ⟨_,_,h⟩ := x.property
  simp only [dev,smul_sub,sum_sub_distrib,← sum_smul,h.total,one_smul]

theorem shift_intrinsic (x y : Point T) (p : Fin n → Plane) (o : Plane) :
    intrinsic (fun i => p i - o) x y = intrinsic p x y := by
  have move (a b : Fin n → Plane)
      (e : ∀ x y : Point T, dist (dev a x.val) (dev a y.val) = dist (dev b x.val) (dev b y.val))
      (x y : Point T) (l : ℝ) (N : Walk a T x y l) : Walk b T x y l := by
    induction N with
    | stay => exact .stay _
    | step t ht k m _ ih => rw [e];exact .step _ ht k m ih
  have h (x y : Point T) :
      dist (dev (fun i => p i - o) x.val) (dev (fun i => p i - o) y.val) =
        dist (dev p x.val) (dev p y.val) := by
    rw [dev_shift,dev_shift,dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right]
  unfold intrinsic
  congr 1
  ext l
  exact ⟨move _ _ h x y l,move _ _ (fun x y => (h x y).symm) x y l⟩

theorem polygon_assembly {k : ℕ} (size : n < k) (P : Polygon T) (C : Complex T)
    (o : Oriented T p) (z : Fin n) : Assembly polygons k (intrinsic p) (vertex C) := by
  let q := fun i => p i - p ⟨0,Nat.zero_lt_of_lt z.isLt⟩
  have ok : q ∈ (polygons.family n).allowed T := by
    refine ⟨(polygons_iff z).mpr P,fun _ => sub_self _,?_⟩
    intro t ht
    simpa only [area,turn,q,sub_sub_sub_cancel_right] using o _ ht
  have e : intrinsic (T := T) p = intrinsic q :=
    funext fun x => funext fun y => (shift_intrinsic x y _ _).symm
  rw [e]
  exact .disk size C ok

theorem Retention.assembled (h : Retention F K C p) (P : Polygon T) (o : Oriented T p)
    (D : Complex (quotientFaces F T K)) :
    Assembly polygons n (intrinsic (F.placed p)) (fun i => vertex D (F.code i)) := by
  let q := F.placed p
  refine .identify (D.weight q) (D.weight q) id (fun _ _ => le_rfl) F.code
    (fun i => ⟨_,F.section_eq i⟩) (fun _ _ => rfl) (fun _ => rfl) ?_
  rcases le_or_gt F.k 2 with sm|large
  · exact .small (D.weight q) (D.triangle q) _ (by simpa using sm)
  exact polygon_assembly F.smaller (h.proj.polygon P large) D (h.oriented P o large)
    ⟨0,by omega⟩

structure Projection (F : Compression n) (C : Complex T) where
  coord : Point T → Fin F.k → ℝ
  on_vertex : ∀ i, coord (vertex C i) = atom (F.code i)
  on_face : ∀ t ∈ T, ∀ x : Point T, InFace t x.val →
    InFace (faceMap F.code t) (coord x)

def plain (F : Compression n) (C : Complex T) : Projection F C where
  coord x := spread F.code x.val
  on_vertex i := spread_atom _ i
  on_face _ _ _ hx := hx.spread_mem _

theorem Projection.inside (R : Projection F C) (P : Polygon T) (h : Projects F T K)
    (ht : t ∈ T) : ∃ u ∈ quotientFaces F T K,
    ∀ x : Point T, InFace t x.val → InFace u (R.coord x) := by
  obtain ⟨u,hu,hk⟩ := h.cover P C ht
  refine ⟨u,hu,?_⟩
  intro x hx
  have l := R.on_face t ht x hx
  apply l.move
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Has.of_map (show Has (faceMap F.code t) i from l.support hi)
  exact hk _ hj

def Projection.map (R : Projection F C) (P : Polygon T) (h : Projects F T K)
    (x : Point T) : Point (quotientFaces F T K) :=
  ⟨R.coord x,by
    obtain ⟨t,ht,hx⟩ := x.property
    obtain ⟨u,hu,k⟩ := R.inside P h ht
    exact ⟨_,hu,k _ hx⟩⟩

def Projection.image (R : Projection F C) (p : Fin n → Plane) (x : Point T) :=
  dev (F.placed p) (R.coord x)

theorem projection_bound (P : Polygon T) (h : Projects F T K) (j : Projects G T J)
    (R : Projection F C) (S : Projection G C)
    (step : ∀ t ∈ T, ∀ x y : Point T, InFace t x.val → InFace t y.val →
      dist (R.image p x) (R.image p y) + dist (S.image p x) (S.image p y) ≤
        dist (dev p x.val) (dev p y.val)) (x y : Point T) :
    intrinsic (F.placed p) (R.map P h x) (R.map P h y) +
    intrinsic (G.placed p) (S.map P j x) (S.map P j y) ≤ intrinsic p x y := by
  have D := h.connected P C
  have E := j.connected P C
  apply C.lower
  intro l N
  induction N with
  | stay =>
    rw [(D.weight _).self,(E.weight _).self,zero_add]
  | @step a b c r t ht ha hb _ ih =>
    obtain ⟨u,hu,ku⟩ := R.inside P h ht
    obtain ⟨v,hv,kv⟩ := S.inside P j ht
    have d := D.triangle (F.placed p) (R.map P h a) (R.map P h b) (R.map P h c)
    have e := E.triangle (G.placed p) (S.map P j a) (S.map P j b) (S.map P j c)
    have k := add_le_add d e
    rw [D.common (x := R.map P h a) (y := R.map P h b) hu (ku _ ha) (ku _ hb),
      E.common (x := S.map P j a) (y := S.map P j b) hv (kv _ ha) (kv _ hb),
      add_add_add_comm] at k
    exact k.trans (add_le_add (step _ ht _ _ ha hb) ih)

theorem Retention.back (h : Retention F K C p) (D : Complex (quotientFaces F T K))
    (i : Fin n → Fin n) (zero : ∀ x, distances C p (i x) (F.rep (F.code x)) = 0)
    (x y : Fin n) :
    intrinsic p (vertex C (i x)) (vertex C (i y)) ≤
      intrinsic (F.placed p) (vertex D (F.code x)) (vertex D (F.code y)) := by
  have W := C.dist_weights p
  have t := C.triangle p
  change distances C p (i x) (i y) ≤ _
  apply le_trans _ (h.reverse D _ _)
  have k : ∀ u v w, distances C p u w ≤ distances C p u v + distances C p v w :=
    fun _ _ _ => t _ _ _
  refine (k _ (F.rep (F.code x)) _).trans ?_
  rw [zero,zero_add]
  refine (k _ (F.rep (F.code y)) _).trans ?_
  rw [W.swap (F.rep (F.code y)) (i y),zero,add_zero]
  exact le_rfl

theorem project_join (P : Polygon T) (o : Oriented T p) (h : Retention F K C p)
    (j : Retention G J C p) (R : Projection F C) (S : Projection G C)
    (step : ∀ t ∈ T, ∀ x y : Point T, InFace t x.val → InFace t y.val →
      dist (R.image p x) (R.image p y) + dist (S.image p x) (S.image p y) ≤
        dist (dev p x.val) (dev p y.val))
    (z : Fin n)
    (cut : ∀ i, (distances C p i (F.rep (F.code i)) = 0 ∧
        distances C p z (G.rep (G.code i)) = 0) ∨
      (distances C p z (F.rep (F.code i)) = 0 ∧ distances C p i (G.rep (G.code i)) = 0)) :
    Assembly polygons n (intrinsic p) (vertex C) := by
  have D := h.proj.connected P C
  have E := j.proj.connected P C
  have part (i : Fin n) : ∃ a b, distances C p a (F.rep (F.code i)) = 0 ∧
      distances C p b (G.rep (G.code i)) = 0 ∧ (a = i ∧ b = z ∨ a = z ∧ b = i) := by
    rcases cut i with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨_,_,l,r,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,l,r,.inr ⟨rfl,rfl⟩⟩
  choose i k hk using part
  exact .join (C.weight p) (D.weight _) (E.weight _) _ _
    (projection_bound P h.proj j.proj R S step) i k
    (h.back D i (fun x => (hk x).1)) (j.back E k (fun x => (hk x).2.1))
    id id (fun x => Subtype.ext (R.on_vertex x)) (fun x => Subtype.ext (S.on_vertex x))
    z (fun x => (hk x).2.2) (h.assembled P o D) (j.assembled P o E)

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! The two copies of a collapsed edge may occur on different
triangles. An exterior vertex joined to both ends must be the third
vertex of their common face on its own side. -/

variable {C : Complex T} {z : Fin n}

def Within (t : Face (Fin n)) (a b : Fin n) := ∀ i, Has t i → Arc a b i

theorem Polygon.sides (P : Polygon T) (ab : Chord T a b) (ne : a ≠ b) (ht : t ∈ T) :
    Within t a b ∨ Within t b a := by
  by_cases h : Within t a b
  · exact .inl h
  unfold Within at h
  push Not at h
  obtain ⟨i,hi,ki⟩ := h
  right
  intro j hj
  by_contra r
  exact P.planar _ _ ab _ _ ⟨t,ht,hj,hi⟩ (arc_other ne.symm r) (arc_other ne ki)

theorem Polygon.third (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (hi : Ccw b i a) (l : Chord T a i) (r : Chord T b i) : i = c := by
  have v := (P.sorted _ ht).ccw cy
  rcases v.next.split hi with eq|u|u
  · exact eq
  · exact (P.planar _ _ (cy_chord ht cy.next) _ _ l.symm u v.next.next).elim
  · exact (P.planar _ _ (cy_chord ht cy.next.next) _ _ r.symm u v).elim

theorem Chord.distance (h : Chord T a b) (C : Complex T) (p : Fin n → Plane) :
    distances C p a b = dist (p a) (p b) := by
  obtain ⟨t,ht,ha,hb⟩ := h
  exact (C.common (x := vertex C a) (y := vertex C b) ht ha.inFace hb.inFace p).trans
    (by simp [vertex,dev_atom])

def Run (F : Compression n) (a b z : Fin n) :=
  ∀ i, F.rep (F.code i) = retractIndex a b z i

theorem Run.inward (r : Run F a b z) (h : Arc a b i) : F.rep (F.code i) = z :=
  (r _).trans (ite_eq_left h)

theorem Run.label (r : Run F a b z) (h : Arc a b i) : F.code i = F.code z :=
  (F.section_eq _).symm.trans (congrArg F.code (r.inward h))

theorem Run.exterior (r : Run F a b z) (h : Ccw b i a) : F.rep (F.code i) = i :=
  (r _).trans (ite_eq_right h.no_arc)

theorem Run.fiber (r : Run F a b z) (ne : a ≠ b) (hz : Arc a b z) (h : Ccw b i a)
    (w : Fin n → ℝ) : spread F.code w (F.code i) = w i := by
  have eq {j : Fin n} (e : F.code i = F.code j) : j = i := by
    have l := (r.exterior h).symm.trans (congrArg F.rep e)
    by_cases hj : Arc a b j
    · exact (h.no_arc ((l.trans (r.inward hj)).symm ▸ hz)).elim
    exact (l.trans (r.exterior (arc_other ne hj))).symm
  unfold spread
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj =>
    by simp [atom,show F.code i ≠ F.code j from fun e => hj (eq e)])]
  simp [atom]

theorem Run.retains (r : Run F a b z) (ne : a ≠ b) (hz : Arc b a z) (i : Fin F.k) :
    Arc b a (F.rep i) := by
  by_cases h : Arc a b (F.rep i)
  · have e := r.inward h
    rw [F.section_eq] at e
    rwa [e]
  exact .inr (.inr (arc_other ne h))

theorem Run.preimages (r : Run F a b z) (ne : a ≠ b) (hz : Arc b a z)
    (P : Polygon T) (C : Complex T) (ab : Chord T a b) : Projects F T (Arc b a) := by
  intro t ht
  rcases P.sides ab ne ht with h|h
  · obtain ⟨u,hu,hu'⟩ := C.labels z
    refine ⟨u,hu,fun i hi => ⟨z,hu'.support (by simp [atom]),hz,(r.label (h _ hi)).symm⟩⟩
  · exact ⟨t,ht,fun i hi => ⟨i,hi,h i hi,rfl⟩⟩

theorem coord_rigid (x y : Point T) (a : Fin n) (eq : ∀ i, i ≠ a → x.val i = y.val i) :
    x = y := by
  obtain ⟨t,_,hx⟩ := x.property
  obtain ⟨u,_,hy⟩ := y.property
  have xs := hx.total
  have ys := hy.total
  rw [← add_sum_erase _ _ (mem_univ a)] at xs ys
  have he : ∑ i ∈ univ.erase a, x.val i = ∑ i ∈ univ.erase a, y.val i :=
    sum_congr rfl fun _ hi => eq _ (mem_erase.mp hi).1
  apply Subtype.ext;funext i
  by_cases e : i = a
  · subst i;linarith
  exact eq i e

theorem Polygon.common_zero (P : Polygon T) (ab : Chord T a b) (_ne : a ≠ b)
    {x y : Point T} (kx : Kept (Arc b a) x) (_ky : Kept (Arc b a) y)
    (eq : ∀ i, i ≠ a → i ≠ b → x.val i = y.val i) (xy : x ≠ y) :
    ∃ t ∈ T, InFace t x.val ∧ InFace t y.val := by
  obtain ⟨t,ht,hx⟩ := x.property
  obtain ⟨u,hu,hy⟩ := y.property
  have neqA : x.val a ≠ y.val a := by
    intro e
    apply xy (coord_rigid _ _ b ?_)
    intro i ib
    by_cases ia : i = a
    · rwa [ia]
    exact eq i ia ib
  have neqB : x.val b ≠ y.val b := by
    intro e
    apply xy (coord_rigid _ _ a ?_)
    intro i ia
    by_cases ib : i = b
    · rwa [ib]
    exact eq i ia ib
  have both (i : Fin n) (hi : x.val i ≠ 0 ∨ y.val i ≠ 0) (ia : i ≠ a) (ib : i ≠ b) :
      Ccw b i a ∧ Chord T a i ∧ Chord T b i := by
    have e := eq i ia ib
    have ix : x.val i ≠ 0 := hi.elim id fun k => e ▸ k
    have iy : y.val i ≠ 0 := e ▸ ix
    have adj (z : Fin n) (h : x.val z ≠ y.val z) : Chord T z i := by
      by_cases k : x.val z = 0
      · exact ⟨u,hu,hy.support (fun e => h (k.trans e.symm)),hy.support iy⟩
      exact ⟨t,ht,hx.support k,hx.support ix⟩
    exact ⟨((kx i ix).resolve_left ib).resolve_left ia,adj _ neqA,adj _ neqB⟩
  have cover : ∃ v ∈ T, ∀ i, x.val i ≠ 0 ∨ y.val i ≠ 0 → Has v i := by
    by_cases e : ∃ i, Ccw b i a
    · obtain ⟨i,hi⟩ := e
      obtain ⟨v,hv,c,(cy : Cyclic v a b c)⟩ := P.filled _ _ ab _ hi.next.next
      refine ⟨_,hv,fun j hj => (cy.has j).mpr ?_⟩
      by_cases ja : j = a
      · exact .inl ja
      by_cases jb : j = b
      · exact .inr (.inl jb)
      obtain ⟨k,l,m⟩ := both j hj ja jb
      exact .inr (.inr (P.third hv cy k l m))
    obtain ⟨v,hv,va,vb⟩ := ab
    refine ⟨v,hv,?_⟩
    intro i hi
    by_cases ia : i = a
    · rwa [ia]
    by_cases ib : i = b
    · rwa [ib]
    exact (e ⟨_,(both i hi ia ib).1⟩).elim
  obtain ⟨v,hv,k⟩ := cover
  exact ⟨_,hv,hx.move fun i hi => k i (.inl hi),hy.move fun i hi => k i (.inr hi)⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

variable {C : Complex T} {z : Fin n}

theorem Run.zero_keep (r : Run F a b z) (ne : a ≠ b) (hz : z = a ∨ z = b)
    (P : Polygon T) (C : Complex T) (ab : Chord T a b) (eq : p a = p b) :
    Retention F (Arc b a) C p := by
  have ha : Arc a b z := hz.imp_right Or.inl
  have hb : Arc b a z := hz.elim (fun h => .inr (.inl h)) Or.inl
  have fix (i : Fin n) (hi : Arc b a i) : p (F.rep (F.code i)) = p i := by
    rcases hi with rfl|rfl|cc
    · rw [r.inward (Arc.stop _ _)]
      rcases hz with h|h <;> rw [h]
      exact eq
    · rw [r.inward (Arc.start _ _)]
      rcases hz with h|h <;> rw [h]
      exact eq.symm
    · rw [r.exterior cc]
  refine ⟨r.preimages ne hb P C ab,r.retains ne hb,fix,?_⟩
  intro x y kx ky e
  by_cases xy : x = y
  · rw [xy,(C.weight p).self]
  have vals (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) : x.val i = y.val i := by
    by_cases h : Ccw b i a
    · rw [← r.fiber ne ha h x.val,e,r.fiber ne ha h y.val]
    have l : ¬ Arc b a i := fun s => h ((s.resolve_left ib).resolve_left ia)
    have hx : x.val i = 0 := not_ne_iff.mp (fun h => l (kx _ h))
    have hy : y.val i = 0 := not_ne_iff.mp (fun h => l (ky _ h))
    rw [hx,hy]
  obtain ⟨t,ht,hx,hy⟩ := P.common_zero ab ne kx ky vals xy
  have de (x : Point T) (k : Kept (Arc b a) x) :
      dev (F.placed p) (spread F.code x.val) = dev p x.val := by
    rw [spread_dev]
    exact dev_agree fun i hi => fix _ (k _ hi)
  rw [C.common ht hx hy,← de _ kx,← de _ ky,e,dist_self]

theorem Run.constant (r : Run F a b z) (h : Within t a b)
    {x : Point T} (hx : InFace t x.val) (C : Complex T) (p : Fin n → Plane) :
    (plain F C).image p x = p z := by
  change dev (F.placed p) (spread F.code x.val) = _
  rw [spread_single hx F.code (F.code z) (fun i hi => r.label (h _ (hx.support hi))),
    dev_atom]
  change p (F.rep (F.code z)) = p z
  rw [← r.label (Arc.start a b),r.inward (Arc.start a b)]

theorem Retention.fixed (h : Retention F K C p) (k : ∀ i, Has t i → K i)
    {x : Point T} (hx : InFace t x.val) :
    (plain F C).image p x = Surface.dev p x.val :=
  h.dev fun _ hi => k _ (hx.support hi)

theorem Polygon.zero_edge (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (ab : Chord T a b) (ne : a ≠ b) (eq : p a = p b) :
    Assembly polygons n (intrinsic p) (vertex C) := by
  obtain ⟨F,(r : Run F a b a)⟩ := compress_run ne (Arc.start a b)
  obtain ⟨G,(s : Run G b a a)⟩ := compress_run ne.symm (Arc.stop b a)
  have f := r.zero_keep ne (.inl rfl) P C ab eq
  have g := s.zero_keep ne.symm (.inr rfl) P C ab.symm eq.symm
  apply project_join P o f g (plain F C) (plain G C) _ a
  · intro i
    have d := (C.dist_weights p).self
    rcases ccw_cases ne i with e|e|h|h
    · rw [e,r.inward (Arc.start _ _),s.inward (Arc.stop _ _)]
      exact .inl ⟨d _,d _⟩
    · rw [e,r.inward (Arc.stop _ _),s.inward (Arc.start _ _)]
      exact .inl ⟨by rw [ab.symm.distance,eq,dist_self],d _⟩
    · rw [r.inward (.inr (.inr h)),s.exterior h]
      exact .inr ⟨d _,d _⟩
    · rw [s.inward (.inr (.inr h)),r.exterior h]
      exact .inl ⟨d _,d _⟩
  · intro t ht x y hx hy
    rcases P.sides ab ne ht with h|h
    · rw [r.constant h hx,r.constant h hy,g.fixed h hx,g.fixed h hy,dist_self,zero_add]
    · rw [s.constant h hx,s.constant h hy,f.fixed h hx,f.fixed h hy,dist_self,add_zero]

theorem Polygon.zero_side (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (h : ZeroSide T p) : Assembly polygons n (intrinsic p) (vertex C) := by
  obtain ⟨t,ht,a,b,c,cy,eq⟩ := h
  exact P.zero_edge C o (cy_chord ht cy) ((P.sorted _ ht).ccw cy).ne eq

end GilbertPollak.Surface
end
