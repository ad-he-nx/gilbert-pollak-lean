module

public import GilbertPollak.GraphCosts

@[expose] public section

/-!
## Transport of the boundary drawings through a diagonal exchange

In the abstract quadrilateral the two diagonals meet at their
barycentric midpoints. Transfer equal mass from the coordinates of
the new diagonal to the old one until a coordinate vanishes. This
gives a continuous map of carriers, independent of the development.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {a b c d : V} {x : V → ℝ}

def swapVec (a b c d : V) (x : V → ℝ) (i : V) :=
  x i + min (x c) (x d) * (atom a i + atom b i - atom c i - atom d i)

omit [Fintype V] in
theorem swap_continuous (a b c d : V) : Continuous (swapVec a b c d) := by
  apply continuous_pi
  intro i
  unfold swapVec
  exact (continuous_apply i).add (((continuous_apply c).min (continuous_apply d)).mul
    continuous_const)

omit [Fintype V] in
theorem swap_ident (a b c d : V) (h : min (x c) (x d) = 0) : swapVec a b c d x = x := by
  funext i; simp [swapVec,h]

omit [Fintype V] in
theorem swap_atom (a b : V) (ne : c ≠ d) (i : V) : swapVec a b c d (atom i) = atom i := by
  apply swap_ident
  by_cases e : c = i
  · subst i; simp [atom,ne.symm]
  by_cases f : d = i <;> simp [atom,e,f]

omit [Fintype V] in
theorem Quad.undo (Q : Quad S a b c d) (h : min (x a) (x b) = 0) :
    swapVec c d a b (swapVec a b c d x) = x := by
  let m := min (x c) (x d)
  have he : min (swapVec a b c d x a) (swapVec a b c d x b) = m := by
    have ha : swapVec a b c d x a = x a + m := by simp [swapVec,atom,m,Q.ab,Q.ac,Q.ad]
    have hb : swapVec a b c d x b = x b + m := by simp [swapVec,atom,m,Q.ab.symm,Q.bc,Q.bd]
    rw [ha,hb,min_add_add_right,h,zero_add]
  funext i
  rw [swapVec,he,swapVec]
  unfold m;ring

omit [Fintype V] in
theorem swap_face (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (hx : InFace (c,a,d) x) (b : V) : swapVec a b c d x ∈ double (a,b,c) (a,b,d) := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hx
  have hc : blend (c,a,d) r s c = 1-r-s := by simp [blend,atom,ac.symm,cd]
  have hd : blend (c,a,d) r s d = s := by simp [blend,atom,ad.symm,cd.symm]
  rcases le_total s (1-r-s) with h|h
  · left
    refine ⟨s,1-r-s-s,hs,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_right h]
    simp only [blend];ring
  · right
    refine ⟨1-r-s,s-(1-r-s),by linarith,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_left h]
    simp only [blend];ring

omit [Fintype V] in
theorem swap_face_other (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hx : InFace (c,b,d) x) (a : V) : swapVec a b c d x ∈ double (a,b,c) (a,b,d) := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hx
  have hc : blend (c,b,d) r s c = 1-r-s := by simp [blend,atom,bc.symm,cd]
  have hd : blend (c,b,d) r s d = s := by simp [blend,atom,bd.symm,cd.symm]
  rcases le_total s (1-r-s) with h|h
  · left
    refine ⟨r+s,1-r-s-s,by linarith,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_right h]
    simp only [blend];ring
  · right
    refine ⟨r+(1-r-s),s-(1-r-s),by linarith,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_left h]
    simp only [blend];ring

omit [Fintype V] in
theorem min_vanish {t : Face V} (hx : InFace t x) (h : x a = 0 ∨ x b = 0) :
    min (x a) (x b) = 0 := by
  rcases h with h|h
  · rw [h,min_eq_left (hx.coord b)]
  · rw [h,min_eq_right (hx.coord a)]

omit [Fintype V] in
theorem Quad.change (Q : Quad S a b c d) (old : PairIn T S (a,b,c) (a,b,d))
    (new : PairIn U S (c,a,d) (c,b,d)) (x : Point U) :
    Carried T (swapVec a b c d x.val) ∧ min (x.val a) (x.val b) = 0 := by
  obtain ⟨t,ht,hx⟩ := x.property
  rcases new.faces _ ht with h|h
  · have hs : Interface S x.val := .inl ⟨t,h,hx⟩
    rw [swap_ident _ _ _ _ (min_vanish hx (hs.zero Q.cd Q.new))]
    exact ⟨⟨t,old.fixed h,hx⟩,min_vanish hx (hs.zero Q.ab Q.old)⟩
  rcases h _ hx with l|r
  · refine ⟨old.lives _ (swap_face Q.ac Q.ad Q.cd l b),min_vanish hx (.inr ?_)⟩
    by_contra hb
    have h' : b = c ∨ b = a ∨ b = d := InFace.support l hb
    exact h'.elim Q.bc (fun he => he.elim Q.ab.symm Q.bd)
  · refine ⟨old.lives _ (swap_face_other Q.bc Q.bd Q.cd r a),min_vanish hx (.inl ?_)⟩
    by_contra ha
    have h' : a = c ∨ a = b ∨ a = d := InFace.support r ha
    exact h'.elim Q.ac (fun he => he.elim Q.ab Q.ad)

def Drawing.exchange {i j k l : V} (R : Drawing T i j k l)
    (Q : Quad S a b c d) (old : PairIn T S (a,b,c) (a,b,d))
    (new : PairIn U S (c,a,d) (c,b,d)) : Drawing U i j k l where
  u := R.u ∘ swapVec a b c d
  v := R.v ∘ swapVec a b c d
  hu := R.hu.comp (swap_continuous _ _ _ _)
  hv := R.hv.comp (swap_continuous _ _ _ _)
  u0 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.u0]
  u1 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.u1]
  v0 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.v0]
  v1 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.v1]
  bounds x := R.bounds ⟨_,(Q.change old new x).1⟩
  inj := by
    intro x y hu hv
    have e : swapVec a b c d x.val = swapVec a b c d y.val := congrArg Subtype.val
      (R.inj ⟨_,(Q.change old new x).1⟩ ⟨_,(Q.change old new y).1⟩ hu hv)
    exact Subtype.ext (by rw [← Q.undo (Q.change old new x).2,e,Q.undo (Q.change old new y).2])

def Outline.exchange (K : Outline T) (Q : Quad S a b c d) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) : Outline U where
  f := K.f
  covers := K.covers
  separate := K.separate
  draw i j k l ij jk kl hl := (K.draw i j k l ij jk kl hl).map
    fun R => R.exchange Q (old.old_pair Q) (new.new_pair Q)

end GilbertPollak.Surface
end

/-!
## Connectivity is invariant under exchange

Replace each point in the old patch by a point of the new one. On
the remaining faces every point is fixed. Walks can be transferred by
passing through a common label of the two new faces.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {a b c d : V}

theorem PairIn.connects (new : PairIn U S (c,a,d) (c,b,d)) (x y : Point U)
    (hx : x.val ∈ double (c,a,d) (c,b,d)) (hy : y.val ∈ double (c,a,d) (c,b,d)) :
    ∃ r, Walk 0 U x y r := by
  have hc : atom c ∈ double (c,a,d) (c,b,d) := .inl (InFace.first (c,a,d))
  let m : Point U := ⟨atom c,new.lives _ hc⟩
  have step (z : Point U) (hz : z.val ∈ double (c,a,d) (c,b,d)) :
      ∃ r, Walk 0 U z m r := by
    rcases hz with h|h
    · obtain ⟨v,hv,e⟩ := new.left
      refine ⟨_,direct 0 v hv ?_ ?_⟩
      · exact (show z.val ∈ faceSet v by rw [e];exact h)
      · exact (show m.val ∈ faceSet v by rw [e];exact InFace.first (c,a,d))
    · obtain ⟨v,hv,e⟩ := new.right
      refine ⟨_,direct 0 v hv ?_ ?_⟩
      · exact (show z.val ∈ faceSet v by rw [e];exact h)
      · exact (show m.val ∈ faceSet v by rw [e];exact InFace.first (c,b,d))
  obtain ⟨_,h⟩ := step x hx
  obtain ⟨_,k⟩ := step y hy
  exact ⟨_,h.join k.reverse⟩

theorem Quad.connected (Q : Quad S a b c d) (C : Complex T)
    (old : PairIn T S (a,b,c) (a,b,d)) (new : PairIn U S (c,a,d) (c,b,d)) :
    Complex U := by
  let A := double (a,b,c) (a,b,d)
  let B := double (c,a,d) (c,b,d)
  have hc : atom c ∈ B := .inl (InFace.first (c,a,d))
  let m : Point U := ⟨atom c,new.lives _ hc⟩
  have common (x : V → ℝ) (h : Interface S x) :
      Carried T x ↔ Carried U x := by
    constructor
    · rintro ⟨t,ht,hx⟩
      rcases old.faces _ ht with hs|hp
      · exact ⟨t,new.fixed hs,hx⟩
      · exact new.lives _ ((Q.boundary x h).mp (hp _ hx))
    · rintro ⟨t,ht,hx⟩
      rcases new.faces _ ht with hs|hp
      · exact ⟨t,old.fixed hs,hx⟩
      · exact old.lives _ ((Q.boundary x h).mpr (hp _ hx))
  have pick (x : Point T) : ∃ y : Point U, (Interface S x.val → y.val = x.val) ∧
      (x.val ∈ A → y.val ∈ B) := by
    by_cases h : Interface S x.val
    · exact ⟨⟨x.val,(common x.val h).mp x.property⟩,fun _ => rfl,(Q.boundary _ h).mp⟩
    · exact ⟨m,fun he => (h he).elim,fun _ => hc⟩
  choose f hf using pick
  have transfer (x y : Point T) : ∃ r, Walk 0 U (f x) (f y) r := by
    obtain ⟨l,N⟩ := C.connected x y
    induction N with
    | stay => exact ⟨_,.stay _⟩
    | @step x y z r t ht hx hy tail ih =>
      have step : ∃ k, Walk 0 U (f x) (f y) k := by
        rcases old.faces _ ht with h|h
        · refine ⟨_,direct 0 t (new.fixed h) ?_ ?_⟩
          · rw [(hf x).1 (.inl ⟨t,h,hx⟩)];exact hx
          · rw [(hf y).1 (.inl ⟨t,h,hy⟩)];exact hy
        · exact new.connects _ _ ((hf x).2 (h _ hx)) ((hf y).2 (h _ hy))
      obtain ⟨_,k⟩ := step
      obtain ⟨_,j⟩ := ih
      exact ⟨_,k.join j⟩
  have access (x : Point U) : ∃ y : Point T, ∃ l, Walk 0 U x (f y) l := by
    obtain ⟨t,ht,hx⟩ := x.property
    rcases new.faces _ ht with h|h
    · let y : Point T := ⟨x.val,t,old.fixed h,hx⟩
      have e : f y = x := Subtype.ext ((hf y).1 (.inl ⟨_,h,hx⟩))
      exact ⟨y,0,by rw [e];exact .stay _⟩
    · have he : (vertex C c).val ∈ A := .inl (InFace.third (a,b,c))
      exact ⟨vertex C c,new.connects _ _ (h _ hx) ((hf _).2 he)⟩
  refine ⟨fun i => (common (atom i) (.inr ⟨i,rfl⟩)).mp (C.labels i),?_⟩
  intro x y
  obtain ⟨u,_,h⟩ := access x
  obtain ⟨v,_,k⟩ := access y
  obtain ⟨_,e⟩ := transfer u v
  exact ⟨_,(h.join e).join k.reverse⟩

end GilbertPollak.Surface
end

/-!
## Checking exchange on indices alone

The remaining closure requirement for an index class has no reference
to drawings, paths, or positions in the Euclidean plane. Connectivity
and the drawings after the exchange follow from the preceding lemmas.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
namespace Surface

structure IndexClass where
  use : ∀ n : ℕ, Finset (Face (Fin n)) → Prop
  seams : ∀ n T, use n T → Coherent T
  exchange : ∀ n T, use n T → ∀ t ∈ T, ∀ a b c, Cyclic t a b c →
    ¬ Exposed T t a b → ∃ U S d, use n U ∧ Quad S a b c d ∧
      CutPair T S a b c d ∧ CutPair U S c d b a

def IndexClass.layouts (R : IndexClass) : Layouts where
  use n T := R.use n T ∧ Nonempty (Outline T)
  seams n T h := R.seams n T h.1
  boundary _ _ h := h.2

theorem IndexClass.exchanges (R : IndexClass) : R.layouts.Exchanges := by
  intro n T C h t ht a b c cy internal
  obtain ⟨U,S,d,hu,Q,old,new⟩ := R.exchange n T h.1 t ht a b c cy internal
  obtain ⟨K⟩ := h.2
  exact ⟨U,S,d,Q.connected C (old.old_pair Q) (new.new_pair Q),
    ⟨hu,⟨K.exchange Q old new⟩⟩,Q,old,new⟩

end Surface

/-- This reduction requires an actual choice of index class and
three geometric constructions on its layouts. -/
theorem graph_ratio_of_indices {R : Surface.IndexClass}
    (splits : R.layouts.Splits) (corners : R.layouts.Corners)
    (contours : R.layouts.Contours) : graphRatio = Real.sqrt 3 / 2 :=
  graph_ratio_of_geometry R.exchanges splits corners contours

end GilbertPollak
end


noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

/-! A polygon has a prescribed cyclic order. Its faces are stored starting
at the least vertex. Every chord with vertices on a given side has a
face on that side. The condition makes sense also for a single face. -/

def Ccw (a b c : Fin n) : Prop :=
  a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

def SortedFace (t : Face (Fin n)) : Prop := t.1 < t.2.1 ∧ t.2.1 < t.2.2

def Chord (T : Finset (Face (Fin n))) (i j : Fin n) : Prop :=
  ∃ t ∈ T, Has t i ∧ Has t j

def Border (T : Finset (Face (Fin n))) (i j : Fin n) : Prop :=
  ∃ t ∈ T, Dart t i j

structure Polygon (T : Finset (Face (Fin n))) : Prop where
  sorted : ∀ t ∈ T, SortedFace t
  planar : ∀ a b, Chord T a b → ∀ x y, Chord T x y → Ccw a x b → Ccw b y a → False
  filled : ∀ a b, Chord T a b → ∀ c, Ccw a b c → Border T a b

theorem Ccw.next (h : Ccw a b c) : Ccw b c a := by unfold Ccw at *;tauto
theorem Ccw.ne (h : Ccw a b c) : a ≠ b := by unfold Ccw at h;omega
theorem Ccw.asym (h : Ccw a b c) : ¬ Ccw b a c := by unfold Ccw at *;omega
theorem Ccw.absent (h : Ccw a b c) : c ≠ a ∧ b ≠ c :=
  ⟨h.next.next.ne,h.next.ne⟩

theorem ccw_cases (h : a ≠ b) (i : Fin n) :
    i = a ∨ i = b ∨ Ccw a i b ∨ Ccw b i a := by unfold Ccw;omega

theorem Ccw.skip (h : Ccw a b c) (k : Ccw a c d) : Ccw a b d ∧ Ccw b c d := by
  unfold Ccw at *
  omega

theorem Ccw.split (_h : Ccw a b c) (k : Ccw a x c) :
    x = b ∨ Ccw a x b ∨ Ccw b x c := by unfold Ccw at *;omega

theorem Ccw.canon (h : Ccw a b c) : ∃ t, SortedFace t ∧ Cyclic t a b c := by
  rcases h with k|k|k
  · exact ⟨(a,b,c),k,.inl rfl⟩
  · exact ⟨(b,c,a),k,.inr (.inl rfl)⟩
  · exact ⟨(c,a,b),k,.inr (.inr rfl)⟩

theorem SortedFace.ccw (h : SortedFace t) (k : Cyclic t a b c) : Ccw a b c := by
  rcases k with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem SortedFace.canon (ht : SortedFace t) (hu : SortedFace u)
    (h : Cyclic t a b c) (k : Cyclic u a b c) : t = u := by
  rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
    first | rfl | (simp only [SortedFace] at ht hu;omega)

theorem cyc_dart (h : Cyclic t a b c) : Dart t a b := ⟨c,h⟩

theorem dart_of_has (ha : Has t a) (hb : Has t b) (ne : a ≠ b) :
    Dart t a b ∨ Dart t b a := by
  obtain ⟨r,s,w⟩ := t
  simp only [Has] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim
          | exact Or.inl ⟨_,.inl rfl⟩
          | exact Or.inl ⟨_,.inr (.inl rfl)⟩
          | exact Or.inl ⟨_,.inr (.inr rfl)⟩
          | exact Or.inr ⟨_,.inl rfl⟩
          | exact Or.inr ⟨_,.inr (.inl rfl)⟩
          | exact Or.inr ⟨_,.inr (.inr rfl)⟩

theorem cy_chord (ht : t ∈ T) (h : Cyclic t a b c) : Chord T a b :=
  ⟨t,ht,(h.has _).mpr (.inl rfl),(h.has _).mpr (.inr (.inl rfl))⟩

theorem Chord.symm (h : Chord T a b) : Chord T b a := by
  obtain ⟨t,ht,l,r⟩ := h
  exact ⟨_,ht,r,l⟩

theorem Chord.sub (h : Chord S a b) (sub : S ⊆ T) : Chord T a b := by
  obtain ⟨t,ht,l,r⟩ := h
  exact ⟨_,sub ht,l,r⟩

theorem Polygon.unique (P : Polygon T) (ht : t ∈ T) (hu : u ∈ T)
    (h : Dart t a b) (k : Dart u a b) : t = u := by
  obtain ⟨c,(h : Cyclic t a b c)⟩ := h
  obtain ⟨d,(k : Cyclic u a b d)⟩ := k
  have v := (P.sorted _ ht).ccw h
  have w := (P.sorted _ hu).ccw k
  rcases v.next.split w.next with rfl|l|l
  · exact (P.sorted _ ht).canon (P.sorted _ hu) h k
  · exact (P.planar _ _ (cy_chord ht h.next) _ _ (cy_chord hu k.next.next)
      l v.next.next).elim
  · exact (P.planar _ _ (cy_chord ht h.next.next) _ _ (cy_chord hu k.next).symm
      l v).elim

theorem Polygon.seams (P : Polygon T) : Coherent T := by
  intro t ht u hu ne
  by_cases pair : ∃ a b, a ≠ b ∧ Has t a ∧ Has t b ∧ Has u a ∧ Has u b
  · obtain ⟨a,b,ab,ta,tb,ua,ub⟩ := pair
    have help : ∀ a b, a ≠ b → Dart t a b → Dart u b a →
        ∀ x, Has t x → Has u x → x = a ∨ x = b := by
      rintro a b _ ⟨c,(v : Cyclic t a b c)⟩ ⟨d,(w : Cyclic u b a d)⟩ x hx hy
      rw [v.has] at hx
      rw [w.has] at hy
      have hh := ((P.sorted t ht).ccw v).asym
      have kk := (P.sorted u hu).ccw w
      rcases hx with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
      rcases hy with rfl|rfl|rfl
      · exact .inr rfl
      · exact .inl rfl
      · exact (hh kk).elim
    right
    rcases dart_of_has ta tb ab with l|l <;> rcases dart_of_has ua ub ab with r|r
    · exact (ne (P.unique ht hu l r)).elim
    · exact ⟨_,_,ab,l,r,help _ _ ab l r⟩
    · exact ⟨_,_,ab.symm,l,r,help _ _ ab.symm l r⟩
    · exact (ne (P.unique ht hu l r)).elim
  left
  by_cases any : ∃ i, Has t i ∧ Has u i
  · obtain ⟨i,hi,hu⟩ := any
    exact ⟨i,fun k h l => by_contra fun ne => pair ⟨_,_,ne,h,hi,l,hu⟩⟩
  exact ⟨t.1,fun k h l => (any ⟨_,h,l⟩).elim⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

theorem Cyclic.arrows (h : Cyclic t a b c) :
    Dart t i j ↔ i = a ∧ j = b ∨ i = b ∧ j = c ∨ i = c ∧ j = a := by
  rcases h with rfl|rfl|rfl <;>
    simp only [Dart,Prod.mk.injEq,exists_or,exists_and_left,
      exists_eq_left'] <;>
    simp [eq_comm, and_comm, or_comm, or_left_comm]

def SameSide (a b i j : Fin n) : Prop := i = a ∧ j = b ∨ i = b ∧ j = a

def Rim (a b c d i j : Fin n) : Prop :=
  i = b ∧ j = c ∨ i = c ∧ j = a ∨ i = a ∧ j = d ∨ i = d ∧ j = b

theorem CutPair.border (h : CutPair T S a b c d) :
    Border T i j ↔ SameSide a b i j ∨ Rim a b c d i j ∨ Border S i j := by
  obtain ⟨v,w,_,_,_,rfl,h,k⟩ := h
  simp only [Border,exists_mem_insert,h.arrows,k.arrows,SameSide,Rim]
  simp only [or_assoc,or_left_comm,or_comm]

theorem CutPair.sub (h : CutPair T S a b c d) : S ⊆ T := by
  obtain ⟨v,w,_,_,_,rfl,_⟩ := h
  exact (subset_insert ..).trans (subset_insert ..)

theorem Border.chord (h : Border T i j) : Chord T i j := by
  obtain ⟨t,ht,c,(k : Cyclic t i j c)⟩ := h
  exact cy_chord ht k

theorem Chord.dirs (h : Chord T i j) (ne : i ≠ j) : Border T i j ∨ Border T j i := by
  obtain ⟨t,ht,l,r⟩ := h
  exact (dart_of_has l r ne).imp (fun k => ⟨_,ht,k⟩) (fun k => ⟨_,ht,k⟩)

theorem CutPair.inherit_side (old : CutPair T S a b c d) (new : CutPair U S c d b a)
    (Q : Quad S a b c d) (h : Border U i j) :
    SameSide c d i j ∨ (Border T i j ∧ ¬ SameSide a b i j) := by
  rw [new.border] at h
  rcases h with k|k|k
  · exact .inl k
  · have l : Rim a b c d i j := by unfold Rim at *;tauto
    refine .inr ⟨old.border.mpr (.inr (.inl l)),?_⟩
    rintro (⟨hi,hj⟩|⟨hi,hj⟩) <;> simp [Rim,hi,hj,Q.ac,Q.ad,Q.bc,Q.bd] at l
  · refine .inr ⟨old.border.mpr (.inr (.inr k)),?_⟩
    obtain ⟨t,ht,l,r⟩ := k.chord
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Q.old _ ht l r
    · exact Q.old _ ht r l

theorem CutPair.inherit_chord (old : CutPair T S a b c d) (new : CutPair U S c d b a)
    (Q : Quad S a b c d) (h : Chord U i j) (ne : i ≠ j) :
    SameSide c d i j ∨ (Chord T i j ∧ ¬ SameSide a b i j) := by
  rcases h.dirs ne with l|l
  · exact (old.inherit_side new Q l).imp_right fun e => ⟨e.1.chord,e.2⟩
  rcases old.inherit_side new Q l with k|⟨e,f⟩
  · left;unfold SameSide at k ⊢;tauto
  right
  exact ⟨e.chord.symm,by unfold SameSide at f ⊢;tauto⟩

theorem Ccw.dual (v : Ccw a b c) (w : Ccw b a d) : Ccw c d b ∧ Ccw d c a := by
  have k := w.next.skip v
  exact ⟨k.2.next.next,k.1.next⟩

theorem Polygon.force (P : Polygon T) (v : Ccw c a d) (l : Chord T c a)
    (r : Chord T a d) (k : Chord T x y) (hx : Ccw c x d) (hy : Ccw d y c) :
    x = a := by
  rcases v.split hx with h|h|h
  · exact h
  · exact (P.planar _ _ l _ _ k h (v.skip hy.next.next).1.next).elim
  · exact (P.planar _ _ r _ _ k h (v.skip hy.next.next).2.next).elim

theorem Polygon.clean (P : Polygon T) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) (Q : Quad S a b c d) (k : Chord U x y)
    (hx : Ccw c x d) (hy : Ccw d y c) : False := by
  have ne : x ≠ y := by rintro rfl;exact hx.next.next.asym hy.next.next
  rcases old.inherit_chord new Q k ne with e|⟨h,hh⟩
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx.ne rfl
    · exact hx.next.ne rfl
  obtain ⟨t,u,_,_,_,e,f,g⟩ := old
  have ht : t ∈ T := by rw [e];simp
  have hu : u ∈ T := by rw [e];simp
  have v := ((P.sorted _ ht).ccw f).dual ((P.sorted _ hu).ccw g)
  have xa := P.force v.2.next (cy_chord ht f.next.next) (cy_chord hu g.next) h hx hy
  have yb := P.force v.1.next (cy_chord hu g.next.next) (cy_chord ht f.next) h.symm hy hx
  exact hh (.inl ⟨xa,yb⟩)

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

theorem Polygon.changed (P : Polygon T) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) (Q : Quad S a b c d)
    (hs : ∀ t ∈ U, SortedFace t) : Polygon U := by
  refine ⟨hs,?_,?_⟩
  · intro i j ij x y xy l r
    have ne : x ≠ y := by rintro rfl;exact l.next.next.asym r.next.next
    rcases old.inherit_chord new Q ij l.next.next.ne.symm with e|⟨k,_⟩
    · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact P.clean old new Q xy l r
      · exact P.clean old new Q xy.symm r l
    rcases old.inherit_chord new Q xy ne with e|⟨m,_⟩
    · have h : Ccw x j y ∧ Ccw y i x := by
        unfold Ccw at l r ⊢;omega
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact P.clean old new Q ij.symm h.1 h.2
      · exact P.clean old new Q ij h.2 h.1
    exact P.planar _ _ k _ _ m l r
  · intro i j ij x cc
    apply new.border.mpr
    rcases old.inherit_chord new Q ij cc.ne with k|⟨h,hh⟩
    · exact .inl k
    rcases (old.border.mp (P.filled _ _ h _ cc)).resolve_left hh with r|r
    · exact .inr (.inl (by unfold Rim at r ⊢;simp only [or_left_comm,or_comm] at *;exact r))
    · exact .inr (.inr r)

theorem Polygon.pair (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (internal : ¬ Exposed T t a b) :
    ∃ S d, Quad S a b c d ∧ CutPair T S a b c d ∧ Ccw c d b ∧ Ccw d c a := by
  unfold Exposed at internal
  push Not at internal
  obtain ⟨u,hu,ua,ub,ne⟩ := internal
  have v := (P.sorted _ ht).ccw cy
  have h := (dart_of_has ua ub v.ne).resolve_left (fun f => ne (P.unique hu ht f (cyc_dart cy)))
  obtain ⟨d,(k : Cyclic u b a d)⟩ := h
  have w := (P.sorted _ hu).ccw k
  let S := (T.erase t).erase u
  have sub : S ⊆ T := (erase_subset ..).trans (erase_subset ..)
  have st : t ∉ S := by simp [S]
  have su : u ∉ S := by simp [S]
  have eq : T = insert t (insert u S) := by
    unfold S
    rw [insert_erase (mem_erase.mpr ⟨ne,hu⟩),insert_erase ht]
  have l := v.dual w
  refine ⟨S,d,⟨v.ne,v.next.next.ne.symm,w.next.ne,v.next.ne,w.next.next.ne.symm,
    l.1.ne,?_,?_⟩,⟨t,u,ne.symm,st,su,eq,cy,k⟩,l⟩
  · intro z hz ha hb
    rcases dart_of_has ha hb v.ne with e|e
    · exact st ((P.unique (sub hz) ht e (cyc_dart cy)) ▸ hz)
    · exact su ((P.unique (sub hz) hu e (cyc_dart k)) ▸ hz)
  · intro z hz hc hd
    exact P.planar _ _ (cy_chord ht cy) _ _ ⟨_,sub hz,hd,hc⟩ w.next v.next

theorem Polygon.exchange (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (internal : ¬ Exposed T t a b) :
    ∃ U S d, Polygon U ∧ Quad S a b c d ∧ CutPair T S a b c d ∧ CutPair U S c d b a := by
  obtain ⟨S,d,Q,old,v,w⟩ := P.pair ht cy internal
  obtain ⟨r,sr,l⟩ := v.canon
  obtain ⟨s,ss,k⟩ := w.canon
  have ne : r ≠ s := by
    rintro rfl
    have hh := (l.has a).mp ((k.has _).mpr (.inr (.inr rfl)))
    exact hh.elim Q.ac (fun j => j.elim Q.ad Q.ab)
  have hr : r ∉ S := fun h =>
    Q.new _ h ((l.has _).mpr (.inl rfl)) ((l.has _).mpr (.inr (.inl rfl)))
  have hs : s ∉ S := fun h =>
    Q.new _ h ((k.has _).mpr (.inr (.inl rfl))) ((k.has _).mpr (.inl rfl))
  let U := insert r (insert s S)
  have new : CutPair U S c d b a := ⟨r,s,ne,hr,hs,rfl,l,k⟩
  refine ⟨U,S,d,P.changed old new Q ?_,Q,old,new⟩
  intro z hz
  simp only [U,mem_insert] at hz
  rcases hz with rfl|rfl|h
  · exact sr
  · exact ss
  · exact P.sorted _ (old.sub h)

def polygonIndices : IndexClass where
  use _ T := Polygon T
  seams _ _ P := P.seams
  exchange _ _ P _ ht _ _ _ cy h := P.exchange ht cy h

end GilbertPollak.Surface
end


noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

/-! A strictly convex drawing separates all distinct points of the
abstract triangulation. Only the original finite order is needed. -/

def StrictRing (q : Fin n → Plane) := ∀ i j k, Ccw i j k → 0 < turn (q i) (q j) (q k)

theorem Polygon.positive (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q) :
    Positive T q := by
  intro t ht
  exact h _ _ _ (.inl (P.sorted _ ht))

theorem SortedFace.outside (h : SortedFace t) (hx : ¬ Has t x) :
    ∃ i j, Dart t i j ∧ Ccw i x j := by
  obtain ⟨r,s,w⟩ := t
  simp only [Has] at hx
  change r < s ∧ s < w at h
  have v : Ccw r x s ∨ Ccw s x w ∨ Ccw w x r := by unfold Ccw;omega
  rcases v with k|k|k
  · exact ⟨_,_,⟨w,.inl rfl⟩,k⟩
  · exact ⟨_,_,⟨r,.inr (.inr rfl)⟩,k⟩
  · exact ⟨_,_,⟨s,.inr (.inl rfl)⟩,k⟩

theorem turn_sum (q : Fin n → Plane) {z : Fin n → ℝ} (h : ∑ i, z i = 1) (a b : Plane) :
    turn a b (dev q z) = ∑ i, z i * turn a b (q i) := by
  have he : dev q z - a = ∑ i, z i • (q i - a) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,h,one_smul,dev]
  simp only [turn,he,map_sum,map_smul,smul_eq_mul]

theorem Polygon.support (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q)
    {z w : Fin n → ℝ} (ht : t ∈ T) (hz : InFace t z) (hu : u ∈ T) (hw : InFace u w)
    (eq : dev q z = dev q w) (x : Fin n) (hx : w x ≠ 0) : Has t x := by
  by_contra outside
  obtain ⟨i,j,k,l⟩ := (P.sorted _ ht).outside outside
  have ij := (show Border T i j from ⟨_,ht,k⟩).chord
  have le := k.side (P.positive h _ ht) hz
  rw [eq,turn_sum q hw.total] at le
  have flip : (∑ y, w y * turn (q i) (q j) (q y)) < 0 := by
    apply sum_neg' _ ⟨x,mem_univ _,?_⟩
    · intro y _
      by_cases hy : w y = 0
      · simp [hy]
      apply mul_nonpos_of_nonneg_of_nonpos (hw.coord _)
      rcases ccw_cases l.next.next.ne.symm y with rfl|rfl|m|m
      · exact (turn_refl _ _).le
      · exact (turn_refl' _ _).le
      · rw [turn_swap];exact neg_nonpos.mpr (h _ _ _ m.next.next).le
      exact (P.planar _ _ ij _ _ ⟨u,hu,hw.support hx,hw.support hy⟩ l m).elim
    · apply mul_neg_of_pos_of_neg (lt_of_le_of_ne (hw.coord _) (Ne.symm hx))
      rw [turn_swap];exact neg_lt_zero.mpr (h _ _ _ l.next.next)
  exact (not_le_of_gt flip) le

theorem Polygon.injective (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q)
    (z w : Point T) (eq : dev q z.val = dev q w.val) : z = w := by
  obtain ⟨t,ht,hz⟩ := z.property
  obtain ⟨u,hu,hw⟩ := w.property
  have ne := (P.sorted _ ht).ccw (a := t.1) (b := t.2.1) (c := t.2.2) (.inl rfl)
  apply Subtype.ext
  exact (P.positive h).regular t ht hz
    (hw.reassign ne.ne ne.next.next.ne.symm ne.next.ne (P.support h ht hz hu hw eq)) eq

theorem InFace.unit_square {z : Fin n → ℝ} (h : InFace t z) (q : Fin n → Plane)
    (r : Fin 2) (u : ∀ i, 0 ≤ q i r ∧ q i r ≤ 1) :
    0 ≤ dev q z r ∧ dev q z r ≤ 1 := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  rw [dev_blend]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hl : 0 ≤ 1 - x - y := by linarith
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hl (u _).1) (mul_nonneg hx (u _).1))
      (mul_nonneg hy (u _).1)
  · linarith only [mul_le_mul_of_nonneg_left (u t.1).2 hl,
      mul_le_mul_of_nonneg_left (u t.2.1).2 hx,mul_le_mul_of_nonneg_left (u t.2.2).2 hy]

def Polygon.drawing (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q)
    (unit : ∀ i r, 0 ≤ q i r ∧ q i r ≤ 1)
    (ha : q a 0 = 0) (hb : q b 1 = 0) (hc : q c 0 = 1) (hd : q d 1 = 1) :
    Drawing T a b c d where
  u z := dev q z 0
  v z := dev q z 1
  hu := (show Continuous (fun x : Plane => x 0) by fun_prop).comp (dev_continuous q)
  hv := (show Continuous (fun x : Plane => x 1) by fun_prop).comp (dev_continuous q)
  u0 := by rw [dev_atom,ha]
  u1 := by rw [dev_atom,hc]
  v0 := by rw [dev_atom,hb]
  v1 := by rw [dev_atom,hd]
  bounds := by
    intro x
    obtain ⟨t,_,h⟩ := x.property
    exact ⟨h.unit_square q _ (fun i => unit i _),h.unit_square q _ (fun i => unit i _)⟩
  inj := by
    intro z w e f
    apply P.injective h
    ext r
    fin_cases r
    · exact e
    · exact f

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

/-! A rational parametrization of the circle with one point omitted
allows the four distinguished vertices to lie at prescribed extrema. -/

def pole : Plane := !₂[0,1/2]
def circleAt (s : ℝ) : Plane := !₂[1 / (1 + s^2),1/2 + s / (1 + s^2)]

theorem pole_turn {s t : ℝ} (st : s < t) :
    0 < turn pole (circleAt s) (circleAt t) := by
  have he : turn pole (circleAt s) (circleAt t) = (t-s)/((1+s^2)*(1+t^2)) := by
    norm_num [turn,cross,pole,circleAt]
    field_simp
  rw [he]
  exact div_pos (sub_pos.mpr st) (by positivity)

theorem circle_turn {s t u : ℝ} (st : s < t) (tu : t < u) :
    0 < turn (circleAt s) (circleAt t) (circleAt u) := by
  have he : turn (circleAt s) (circleAt t) (circleAt u) =
      (t-s)*(u-t)*(u-s)/((1+s^2)*(1+t^2)*(1+u^2)) := by
    norm_num [turn,cross,circleAt]
    field_simp
    ring
  rw [he]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr st) (sub_pos.mpr tu))
    (sub_pos.mpr (st.trans tu))) (by positivity)

theorem circle_unit (s : ℝ) (r : Fin 2) : 0 ≤ circleAt s r ∧ circleAt s r ≤ 1 := by
  have dp : 0 < 1 + s^2 := by positivity
  fin_cases r
  · change 0 ≤ 1/(1+s^2) ∧ 1/(1+s^2) ≤ 1
    constructor
    · positivity
    · exact (div_le_iff₀ dp).mpr (by nlinarith [sq_nonneg s])
  · change 0 ≤ 1/2 + s/(1+s^2) ∧ 1/2 + s/(1+s^2) ≤ 1
    have hl : -(1/2) ≤ s/(1+s^2) := (le_div_iff₀ dp).mpr (by nlinarith [sq_nonneg (s+1)])
    have hr : s/(1+s^2) ≤ 1/2 := (div_le_iff₀ dp).mpr (by nlinarith [sq_nonneg (s-1)])
    constructor <;> linarith

def shiftIndex (a x : Fin n) : ℕ := if a < x then x.val else n + x.val

theorem shift_lt (h : Ccw a x y) : shiftIndex a x < shiftIndex a y := by
  unfold Ccw at h
  unfold shiftIndex
  split_ifs <;> omega

theorem shift_triple (h : Ccw x y i) (ax : a ≠ x) (ay : a ≠ y) (ai : a ≠ i) :
    Ccw a x y ∧ Ccw a y i ∨ Ccw a y i ∧ Ccw a i x ∨ Ccw a i x ∧ Ccw a x y := by
  rcases ccw_cases h.ne a with e|e|k|k
  · exact (ax e).elim
  · exact (ay e).elim
  · exact .inr (.inl ⟨(k.skip h).2,(k.skip h).1.next⟩)
  rcases h.next.split k with e|l|l
  · exact (ai e).elim
  · exact .inr (.inr ⟨(l.skip h.next).2,(l.skip h.next).1.next⟩)
  · exact .inl ⟨(l.skip h.next.next).2,(l.skip h.next.next).1.next⟩

theorem adjust_three {b c d : ℝ} (bc : b < c) (cd : c < d) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ f b = -1 ∧ f c = 0 ∧ f d = 1 := by
  have u := sub_pos.mpr bc
  have v := sub_pos.mpr cd
  refine ⟨fun x => if x < c then (x-c)/(c-b) else (x-c)/(d-c),?_,?_,?_,?_⟩
  · intro x y xy
    dsimp only
    split_ifs with h k k
    · exact (div_lt_div_iff_of_pos_right u).mpr (by linarith)
    · exact (div_neg_of_neg_of_pos (sub_neg.mpr h) u).trans_le
        (div_nonneg (sub_nonneg.mpr (le_of_not_gt k)) v.le)
    · exact (h (xy.trans k)).elim
    · exact (div_lt_div_iff_of_pos_right v).mpr (by linarith)
  · dsimp only;rw [ite_eq_left bc,div_eq_iff u.ne'];ring
  · simp
  · simp [ite_eq_right (not_lt.mpr cd.le),v.ne']

def around (a : Fin n) (f : ℝ → ℝ) (x : Fin n) : Plane :=
  if a = x then pole else circleAt (f (shiftIndex a x))

theorem around_strict (a : Fin n) (f : ℝ → ℝ) (hf : StrictMono f) : StrictRing (around a f) := by
  have mono {i j : Fin n} (h : Ccw a i j) :
      f (shiftIndex a i) < f (shiftIndex a j) := hf (by exact_mod_cast shift_lt h)
  intro x y i h
  by_cases ax : a = x
  · subst x
    simp only [around,ite_eq_right h.ne,ite_eq_right h.absent.1.symm]
    exact pole_turn (mono h)
  by_cases ay : a = y
  · subst y
    rw [turn_rotate]
    simp only [around,ite_eq_right ax,ite_eq_right h.next.ne]
    exact pole_turn (mono h.next)
  by_cases ai : a = i
  · subst i
    rw [← turn_rotate]
    simp only [around,ite_eq_right ax,ite_eq_right ay]
    exact pole_turn (mono h.next.next)
  simp only [around,ite_eq_right ax,ite_eq_right ay,ite_eq_right ai]
  rcases shift_triple h ax ay ai with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact circle_turn (mono l) (mono r)
  · rw [turn_rotate];exact circle_turn (mono l) (mono r)
  · rw [← turn_rotate];exact circle_turn (mono l) (mono r)

theorem Polygon.draw (P : Polygon T) (ab : a < b) (bc : b < c) (cd : c < d) :
    Nonempty (Drawing T a b c d) := by
  have u : (shiftIndex a b : ℝ) < shiftIndex a c := by exact_mod_cast shift_lt (.inl ⟨ab,bc⟩)
  have v : (shiftIndex a c : ℝ) < shiftIndex a d := by
    exact_mod_cast shift_lt (.inl ⟨ab.trans bc,cd⟩)
  obtain ⟨f,hf,fb,fc,fd⟩ := adjust_three u v
  refine ⟨P.drawing (around_strict a f hf) ?_ ?_ ?_ ?_ ?_⟩
  · intro i r
    unfold around
    split
    · fin_cases r <;> norm_num [pole]
    · exact circle_unit _ _
  · simp [around,pole]
  · norm_num [around,circleAt,ab.ne,fb]
  · norm_num [around,circleAt,(ab.trans bc).ne,fc]
  · norm_num [around,circleAt,((ab.trans bc).trans cd).ne,fd]

def Polygon.outline (P : Polygon T) (z : Fin n) : Outline T where
  f i := if h : i < n then ⟨i,h⟩ else z
  covers x := ⟨x.val,by simp,by simp [x.isLt]⟩
  separate := by
    intro i j ij jn
    rw [Fintype.card_fin] at jn
    rw [dite_eq_left (ij.trans jn),dite_eq_left jn]
    exact fun e => ij.ne (congrArg Fin.val e)
  draw := by
    intro i j k l ij jk kl ln
    rw [Fintype.card_fin] at ln
    have kn := kl.trans ln
    have jn := jk.trans kn
    rw [dite_eq_left (ij.trans jn),dite_eq_left jn,dite_eq_left kn,dite_eq_left ln]
    exact P.draw ij jk kl

def polygons : Layouts := polygonIndices.layouts

theorem polygons_iff (z : Fin n) : polygons.use n T ↔ Polygon T :=
  ⟨fun h => h.1,fun h => ⟨h,⟨h.outline z⟩⟩⟩

theorem polygons_exchange : polygons.Exchanges := polygonIndices.exchanges

end GilbertPollak.Surface
end
