module

public import GilbertPollak.Collapse

@[expose] public section

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! The other way a flat face can be stuck is for its longest
side to be exposed. Only that face meets both ends of the side. -/

variable {C : Complex T} {z : Fin n}

theorem Polygon.exposed_gap (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (ex : Exposed T t a b) (x) : ¬ Ccw a x b := by
  intro h
  obtain ⟨u,hu,d,(w : Cyclic u b a d)⟩ :=
    P.filled _ _ (cy_chord ht cy).symm _ h.next.next
  have e := ex _ hu ((w.has a).mpr (.inr (.inl rfl))) ((w.has b).mpr (.inl rfl))
  subst u
  have ha := (P.sorted _ ht).ccw w
  rcases (cy.has d).mp ((w.has d).mpr (.inr (.inr rfl))) with e|e|e
  · exact ha.next.ne e.symm
  · exact ha.next.next.ne e
  · subst d;exact ((P.sorted _ ht).ccw cy).asym ha

theorem Ccw.no_gap (v : Ccw a b c) (ex : ∀ i, ¬ Ccw a i b) (x) :
    Arc b c x ∨ Arc c a x := by
  by_cases k : Arc b c x
  · exact .inl k
  rcases v.next.next.split (arc_other v.next.ne k) with l|l|l
  · exact .inr (.inr (.inl l))
  · exact .inr (.inr (.inr l))
  · exact (ex _ l).elim

theorem Ccw.intersection (v : Ccw a b c) (hx : Arc b c x) (hy : Arc c a x) : x = c := by
  rcases hx with rfl|e|l
  · exact (hy.nrev v).elim
  · exact e
  exact (hy.nrev (l.skip v.next).2.next.next).elim

theorem Polygon.boundary_sides (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (ex : Exposed T t a b) (hu : u ∈ T) :
    u = t ∨ Within u b c ∨ Within u c a := by
  have v := (P.sorted _ ht).ccw cy
  have gap := P.exposed_gap ht cy ex
  rcases P.sides (cy_chord ht cy.next) v.next.ne hu with h|h
  · exact .inr (.inl h)
  rcases P.sides (cy_chord ht cy.next.next) v.next.next.ne hu with k|k
  · exact .inr (.inr k)
  have mem (i : Fin n) (hi : Has u i) : i = a ∨ i = b ∨ i = c := by
    rcases v.no_gap gap i with l|l
    · rcases l with e|e|j
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact ((h i hi).nrev j).elim
    · rcases l with e|e|j
      · exact .inr (.inr e)
      · exact .inl e
      · exact ((k i hi).nrev j).elim
  have d1 := mem _ (.inl rfl)
  have d2 := mem _ (.inr (.inl rfl))
  have d3 := mem _ (.inr (.inr rfl))
  have q : Ccw u.1 u.2.1 u.2.2 := .inl (P.sorted _ hu)
  have e1 := q.ne
  have e2 := q.next.ne
  have e3 := q.next.next.ne
  left
  apply ex u hu <;> unfold Has <;>
    rcases d1 with d1|d1|d1 <;> rcases d2 with d2|d2|d2 <;> rcases d3 with d3|d3|d3 <;>
    simp [d1,d2,d3] at e1 e2 e3 ⊢

theorem Projects.exact_keep (h : Projects F T K) (C : Complex T)
    (rep : ∀ i, K (F.rep i)) (fix : ∀ i, K i → F.rep (F.code i) = i) (p : Fin n → Plane) :
    Retention F K C p := by
  refine ⟨h,rep,fun i hi => congrArg p (fix _ hi),?_⟩
  intro x y kx ky e
  have back (x : Point T) (k : Kept K x) :
      spread F.rep (spread F.code x.val) = x.val := by
    rw [spread_comp,spread_agree (w := x.val) (f := F.rep ∘ F.code)
      (g := id) (fun i hi => fix i (k _ hi)),spread_id]
  have eq : x = y := Subtype.ext (by rw [← back x kx,e,back y ky])
  rw [eq,(C.weight p).self]

theorem Run.boundary_keep (r : Run F a b z) (ne : a ≠ b) (_hz : Arc a b z)
    (C : Complex T) (K : Fin n → Prop) (hz' : K z)
    (union : ∀ i, K i ∨ Arc a b i) (overlap : ∀ i, K i → Arc a b i → i = z)
    (fac : ∀ t ∈ T, Has t z ∨ Within t a b ∨ ∀ i, Has t i → K i)
    (p : Fin n → Plane) : Retention F K C p := by
  have rep (i : Fin n) : K (F.rep (F.code i)) := by
    by_cases h : Arc a b i
    · rwa [r.inward h]
    rw [r.exterior (arc_other ne h)]
    exact (union i).resolve_right h
  have fix (i : Fin n) (hi : K i) : F.rep (F.code i) = i := by
    by_cases h : Arc a b i
    · exact (r.inward h).trans (overlap _ hi h).symm
    exact r.exterior (arc_other ne h)
  apply Projects.exact_keep _ C (fun i => by simpa [F.section_eq] using rep (F.rep i)) fix
  intro t ht
  rcases fac t ht with k|k|k
  · refine ⟨t,ht,?_⟩
    intro i hi
    rcases union i with l|l
    · exact ⟨_,hi,l,rfl⟩
    · exact ⟨_,k,hz',(r.label l).symm⟩
  · obtain ⟨u,hu,hu'⟩ := C.labels z
    exact ⟨_,hu,fun i hi => ⟨z,hu'.support (by simp [atom]),hz',(r.label (k i hi)).symm⟩⟩
  · exact ⟨_,ht,fun i hi => ⟨_,hi,k _ hi,rfl⟩⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! Move the points of a flat triangle to the broken line formed
by its two short sides. This preserves the development of every point
and fixes all the other faces. -/

variable {C : Complex T} {s : ℝ} {w : Fin n → ℝ} {G : Compression n}

theorem Cyclic.reroute (cy : Cyclic t a b c) (hw : InFace t w)
    (k : w a = 0 ∨ w b = 0) : w ∈ double (c,a,c) (c,b,c) := by
  rcases k with k|k
  · right
    apply hw.move
    intro i hi
    have e := (cy.has i).mp (hw.support hi)
    change i = c ∨ i = b ∨ i = c
    exact (e.resolve_left (by rintro rfl;exact hi k)).elim (fun h => .inr (.inl h)) Or.inl
  left
  apply hw.move
  intro i hi
  have e := (cy.has i).mp (hw.support hi)
  change i = c ∨ i = a ∨ i = c
  rcases e with rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · exact (hi k).elim
  · exact .inl rfl

theorem Cyclic.includes_short (cy : Cyclic t a b c) (h : w ∈ double (c,a,c) (c,b,c)) :
    InFace t w := by
  rcases h with h|h
  · have l : InFace (c,a,c) w := h
    apply l.move
    intro i hi
    rw [cy.has]
    have e : i = c ∨ i = a ∨ i = c := l.support hi
    tauto
  have l : InFace (c,b,c) w := h
  apply l.move
  intro i hi
  rw [cy.has]
  have e : i = c ∨ i = b ∨ i = c := l.support hi
  tauto

theorem fold_exists (C : Complex T) (ht : t ∈ T) (cy : Cyclic t a b c) (ne : a ≠ b)
    (ex : Exposed T t a b) (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1) :
    ∃ f : Point T → Point T, (∀ i, f (vertex C i) = vertex C i) ∧
      (∀ u ∈ T, ∀ x : Point T, InFace u x.val → InFace u (f x).val) ∧
      (∀ x, dev p (f x).val = dev p x.val) ∧
      (∀ x, InFace t x.val → (f x).val ∈ double (c,a,c) (c,b,c)) := by
  have pick (x : Point T) : ∃ y : Point T, (x.val a = 0 ∨ x.val b = 0 → y = x) ∧
      (∀ u ∈ T, InFace u x.val → InFace u y.val) ∧ dev p y.val = dev p x.val ∧
      (InFace t x.val → y.val ∈ double (c,a,c) (c,b,c)) := by
    by_cases k : x.val a = 0 ∨ x.val b = 0
    · exact ⟨x,fun _ => rfl,fun _ _ h => h,rfl,fun h => cy.reroute h k⟩
    have same (u) (hu : u ∈ T) (h : InFace u x.val) : u = t :=
      ex _ hu (h.support (fun e => k (.inl e))) (h.support (fun e => k (.inr e)))
    have hx : InFace t x.val := by
      obtain ⟨u,hu,h⟩ := x.property
      rwa [← same _ hu h]
    have old : InFace (a,b,c) x.val := hx.move fun i hi => (cy.has _).mp (hx.support hi)
    have mv : dev p x.val ∈ dev p '' double (c,a,c) (c,b,c) := by
      rw [← flip_image hc hs hs']
      exact ⟨_,.inl old,rfl⟩
    obtain ⟨y,hy,he⟩ := mv
    have nh := cy.includes_short hy
    refine ⟨⟨y,t,ht,nh⟩,fun h => (k h).elim,?_,he,fun _ => hy⟩
    intro u hu h
    rw [same _ hu h];exact nh
  choose f hf using pick
  refine ⟨f,?_,fun u hu x hx => (hf _).2.1 u hu hx,fun x => (hf x).2.2.1,
    fun x => (hf x).2.2.2⟩
  intro i
  apply (hf _).1
  by_cases e : a = i
  · exact .inr (by simp [vertex,atom,← e,ne.symm])
  exact .inl (by simp [vertex,atom,e])

def foldProj (C : Complex T) (F : Compression n) (f : Point T → Point T)
    (v : ∀ i, f (vertex C i) = vertex C i)
    (m : ∀ u ∈ T, ∀ x : Point T, InFace u x.val → InFace u (f x).val) :
    Projection F C where
  coord x := spread F.code (f x).val
  on_vertex i := by rw [v];exact spread_atom _ _
  on_face u hu x hx := (m u hu x hx).spread_mem _

theorem short_rays (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1)
    (x y : Point T) (hx : InFace (c,a,c) x.val) (hy : InFace (c,b,c) y.val) :
    dist (dev p x.val) (p c) + dist (p c) (dev p y.val) = dist (dev p x.val) (dev p y.val) := by
  obtain ⟨r,_,_,e⟩ := split_hit hc hs.le hs'.le (hx.hull p) (hy.hull p)
  rwa [show interp (p c) (p c) r = p c by unfold interp;module] at e

theorem short_bound (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1)
    (C : Complex T) (r : Run F c a c) (l : Run G b c c)
    (f : Retention F (Arc b c) C p) (g : Retention G (Arc c a) C p)
    (x y : Point T) (hx : x.val ∈ double (c,a,c) (c,b,c))
    (hy : y.val ∈ double (c,a,c) (c,b,c)) :
    dist ((plain F C).image p x) ((plain F C).image p y) +
    dist ((plain G C).image p x) ((plain G C).image p y) ≤ dist (dev p x.val) (dev p y.val) := by
  have ca : Within (c,a,c) c a := by
    intro i hi
    rcases hi with rfl|rfl|rfl
    · exact Arc.start _ _
    · exact Arc.stop _ _
    · exact Arc.start _ _
  have bc : Within (c,b,c) b c := by
    intro i hi
    rcases hi with rfl|rfl|rfl
    · exact Arc.stop _ _
    · exact Arc.start _ _
    · exact Arc.stop _ _
  change InFace (c,a,c) x.val ∨ InFace (c,b,c) x.val at hx
  change InFace (c,a,c) y.val ∨ InFace (c,b,c) y.val at hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rw [r.constant ca hx,r.constant ca hy,g.fixed ca hx,g.fixed ca hy,dist_self,zero_add]
  · rw [r.constant ca hx,f.fixed bc hy,g.fixed ca hx,l.constant bc hy,add_comm,
      short_rays hc hs hs' x y hx hy]
  · rw [f.fixed bc hx,r.constant ca hy,l.constant bc hx,g.fixed ca hy,dist_comm (dev p x.val),
      dist_comm (p c) (dev p y.val),add_comm,short_rays hc hs hs' y x hy hx,dist_comm]
  · rw [f.fixed bc hx,f.fixed bc hy,l.constant bc hx,l.constant bc hy,dist_self,add_zero]

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

theorem Polygon.long_side (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (h : LongBoundary T p) : Assembly polygons n (intrinsic p) (vertex C) := by
  obtain ⟨t,ht,a,b,c,cy,ex,_,s,hs,hs',hc⟩ := h
  have v := (P.sorted _ ht).ccw cy
  have sides := fun u hu => P.boundary_sides ht cy ex (u := u) hu
  have union := v.no_gap (P.exposed_gap ht cy ex)
  have both := fun i => v.intersection (x := i)
  obtain ⟨F,(r : Run F c a c)⟩ := compress_run v.next.next.ne (Arc.start c a)
  obtain ⟨G,(l : Run G b c c)⟩ := compress_run v.next.ne (Arc.stop b c)
  have f : Retention F (Arc b c) C p := by
    apply r.boundary_keep v.next.next.ne (Arc.start c a) C _ (Arc.stop b c) union both
    intro u hu
    rcases sides u hu with rfl|e|e
    · exact .inl ((cy.has _).mpr (.inr (.inr rfl)))
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  have g : Retention G (Arc c a) C p := by
    apply l.boundary_keep v.next.ne (Arc.stop b c) C _ (Arc.start c a) (fun i => (union i).symm)
      (fun i h k => both i k h)
    intro u hu
    rcases sides u hu with rfl|e|e
    · exact .inl ((cy.has _).mpr (.inr (.inr rfl)))
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  obtain ⟨w,hw,hm,hd,hsw⟩ := fold_exists C ht cy v.ne ex hc hs hs'
  apply project_join P o f g (foldProj C F w hw hm) (foldProj C G w hw hm) _ c
  · intro i
    have d := (C.dist_weights p).self
    rcases union i with k|k
    · left
      rw [l.inward k]
      refine ⟨?_,d _⟩
      by_cases h : Arc c a i
      · rw [r.inward h,both i k h,d]
      rw [r.exterior (arc_other v.next.next.ne h),d]
    · right
      rw [r.inward k]
      refine ⟨d _,?_⟩
      by_cases h : Arc b c i
      · rw [l.inward h,both i h k,d]
      rw [l.exterior (arc_other v.next.ne h),d]
  · intro u hu x y hx hy
    change dist ((plain F C).image p (w x)) ((plain F C).image p (w y)) +
      dist ((plain G C).image p (w x)) ((plain G C).image p (w y)) ≤ _
    rw [← hd x,← hd y]
    rcases sides u hu with e|e|e
    · subst u
      exact short_bound hc hs hs' C r l f g _ _ (hsw _ hx) (hsw _ hy)
    · have h1 := hm u hu x hx
      have h2 := hm u hu y hy
      rw [f.fixed e h1,f.fixed e h2,l.constant e h1,l.constant e h2,dist_self,add_zero]
    · have h1 := hm u hu x hx
      have h2 := hm u hu y hy
      rw [g.fixed e h1,g.fixed e h2,r.constant e h1,r.constant e h2,dist_self,zero_add]

theorem polygons_splits : polygons.Splits := by
  intro n T C p ok h
  have P : Polygon T := ok.1.1
  rcases h with l|r
  · exact P.zero_side C ok.2.2 l
  · exact P.long_side C ok.2.2 r

theorem polygons_collapse : polygons.Collapse :=
  Layouts.collapse_of_splits polygons_exchange polygons_splits

theorem polygon_regular_counterexample {I : Pattern (Fin n)}
    (ih : ∀ k < n, ¬ (polygons.family k).fails)
    (ok : p ∈ (polygons.family n).allowed I.faces) (bad : I.bad p) :
    ∃ J : Pattern (Fin n), p ∈ (polygons.family n).allowed J.faces ∧ J.bad p ∧
      J.marks = I.marks ∧ J.S p = I.S p ∧ distances J.connected p = distances I.connected p ∧
      Positive J.faces p :=
  Layouts.regularize polygons_collapse ih ok bad

end GilbertPollak.Surface
end

theorem GilbertPollak.graph_ratio_of_polygons
    (corners : GilbertPollak.Surface.polygons.Corners)
    (contours : GilbertPollak.Surface.polygons.Contours) :
    GilbertPollak.graphRatio = Real.sqrt 3 / 2 :=
  GilbertPollak.graph_ratio_of_geometry GilbertPollak.Surface.polygons_exchange
    GilbertPollak.Surface.polygons_splits corners contours


noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

/-! A diagonal exchange inside a strictly convex quadrilateral is
an isometry on the old vertices, and preserves every marked network
cost. These flips shorten the list of spokes at an extremal vertex. -/

variable {A B D E X Y : Plane}

theorem hull_left (h : X ∈ hull3 A B D) (a b : Plane)
    (l : 0 ≤ turn a b A) (m : 0 ≤ turn a b B) (r : 0 ≤ turn a b D) : 0 ≤ turn a b X := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  have eq : turn a b (mix3 A B D i j) =
      (1-i-j)*turn a b A+i*turn a b B+j*turn a b D := by
    unfold turn mix3
    rw [show (1-i-j) • A + i • B + j • D - a =
      (1-i-j) • (A-a) + i • (B-a) + j • (D-a) by module]
    simp only [map_add,map_smul,smul_eq_mul]
  rw [eq]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) l) (mul_nonneg hi m)) (mul_nonneg hj r)

theorem hull_of_turns (pos : 0 < turn A B D) (l : 0 ≤ turn A B X)
    (m : 0 ≤ turn B D X) (r : 0 ≤ turn D A X) : X ∈ hull3 A B D := by
  have e : turn D A X + turn A B X + turn B D X = turn A B D := by
    simp [turn,cross];ring
  refine ⟨turn D A X / turn A B D,turn A B X / turn A B D,
    div_nonneg r pos.le,div_nonneg l pos.le,?_,?_⟩
  · rw [← add_div,div_le_iff₀ pos]
    linarith
  have k := decompose (B-A) (D-A) (X-A) pos.ne'
  change X-A = (turn A X D/turn A B D) • (B-A) + (turn A B X/turn A B D) • (D-A) at k
  rw [turn_rotate D A X]
  calc
    X = A + (X-A) := by module
    _ = A + ((turn A X D/turn A B D) • (B-A) +
         (turn A B X/turn A B D) • (D-A)) := by rw [← k]
    _ = _ := by unfold mix3;module

def ConvexFour (A B D E : Plane) :=
  0 < turn A B D ∧ 0 < turn B A E ∧ 0 < turn D E B ∧ 0 < turn E D A

theorem ConvexFour.other (h : ConvexFour A B D E) : ConvexFour D E B A :=
  ⟨h.2.2.1,h.2.2.2,h.2.1,h.1⟩

def FourSides (A B D E X : Plane) :=
  0 ≤ turn B D X ∧ 0 ≤ turn D A X ∧ 0 ≤ turn A E X ∧ 0 ≤ turn E B X

theorem ConvexFour.inside (h : ConvexFour A B D E)
    (k : X ∈ hull3 A B D ∪ hull3 A B E) : FourSides A B D E X := by
  obtain ⟨u,v,w,z⟩ := h
  have h1 : 0 ≤ turn B D A := by rw [← turn_rotate];exact u.le
  have h2 : 0 ≤ turn D A B := by rw [turn_rotate];exact u.le
  have h3 : 0 ≤ turn B D E := by rw [turn_rotate];exact w.le
  have h4 : 0 ≤ turn D A E := by rw [← turn_rotate];exact z.le
  have h5 : 0 ≤ turn A E B := by rw [← turn_rotate];exact v.le
  have h6 : 0 ≤ turn A E D := by rw [turn_rotate];exact z.le
  have h7 : 0 ≤ turn E B A := by rw [turn_rotate];exact v.le
  have h8 : 0 ≤ turn E B D := by rw [← turn_rotate];exact w.le
  rcases k with k|k <;> refine ⟨hull_left k _ _ ?_ ?_ ?_,hull_left k _ _ ?_ ?_ ?_,
    hull_left k _ _ ?_ ?_ ?_,hull_left k _ _ ?_ ?_ ?_⟩ <;>
      first | assumption | exact (turn_refl _ _).ge | exact (turn_refl' _ _).ge

theorem ConvexFour.contains (h : ConvexFour A B D E)
    (k : FourSides A B D E X) : X ∈ hull3 A B D ∪ hull3 A B E := by
  rcases le_total 0 (turn A B X) with l|l
  · exact .inl (hull_of_turns h.1 l k.1 k.2.1)
  have hy := hull_of_turns h.2.1 (show 0 ≤ turn B A X by rw [turn_swap];linarith)
    k.2.2.1 k.2.2.2
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := hy
  exact .inr ⟨1-i-j,j,by linarith,hj,by linarith,by unfold mix3;module⟩

theorem ConvexFour.equiv (h : ConvexFour A B D E) :
    hull3 A B D ∪ hull3 A B E = hull3 D E B ∪ hull3 D E A := by
  ext x
  constructor
  · intro l
    obtain ⟨r,s,t,u⟩ := h.inside l
    exact h.other.contains ⟨u,r,s,t⟩
  · intro l
    obtain ⟨r,s,t,u⟩ := h.other.inside l
    exact h.contains ⟨s,t,u,r⟩

theorem ConvexFour.meet (h : ConvexFour A B D E) (l : X ∈ hull3 A B D)
    (r : Y ∈ hull3 A B E) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ dist X (interp A B t) + dist (interp A B t) Y = dist X Y := by
  have ty := hull_left l A B (turn_refl _ _).ge (turn_refl' _ _).ge h.1.le
  have tz : turn A B Y ≤ 0 := by
    rw [turn_swap]
    exact neg_nonpos.mpr (hull_left r B A (turn_refl' _ _).ge (turn_refl _ _).ge h.2.1.le)
  let f := fun u : ℝ => (1-u) * turn A B X + u * turn A B Y
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by simp [f,tz,ty])
  have ht : turn A B (interp X Y u) = 0 := by rw [interp,turn_split];exact he
  have ne : A ≠ B := by
    intro e
    have := h.1
    rw [e,turn_rotate,turn_refl] at this
    exact lt_irrefl _ this
  obtain ⟨t,eq⟩ := on_line ne ht
  have k := h.inside (X := X) (.inl l)
  have j := h.inside (X := Y) (.inr r)
  have left : 0 ≤ turn D A (interp X Y u) := by
    rw [interp,turn_split]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') k.2.1) (mul_nonneg hu j.2.1)
  have right : 0 ≤ turn B D (interp X Y u) := by
    rw [interp,turn_split]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') k.1) (mul_nonneg hu j.1)
  rw [eq,interp,turn_split,turn_refl',mul_zero,zero_add,turn_rotate D A B] at left
  rw [eq,interp,turn_split,turn_refl,mul_zero,add_zero,← turn_rotate A B D] at right
  exact ⟨t,nonneg_of_mul_nonneg_left left h.1,
    sub_nonneg.mp (nonneg_of_mul_nonneg_left right h.1),interp_between eq.symm hu hu'⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {D : Complex U} {q : Fin n} {v w : Face (Fin n)}

theorem convex_patch (C : Complex T) (k : PairIn T S (a,b,c) (a,b,d))
    (h : ConvexFour (p a) (p b) (p c) (p d)) : Patch C p S (double (a,b,c) (a,b,d)) := by
  apply k.patch
  intro x hx y hy
  obtain ⟨s,hs,hs',e⟩ :=
    h.meet (InFace.hull (show InFace (a,b,c) x from hx) p)
      (InFace.hull (show InFace (a,b,d) y from hy) p)
  exact ⟨seam a b s,⟨base_in hs hs',base_in hs hs'⟩,by rwa [dev_seam]⟩

theorem Quad.mirror (Q : Quad S a b c d) : Quad S c d b a :=
  ⟨Q.cd,Q.bc.symm,Q.ac.symm,Q.bd.symm,Q.ad.symm,Q.ab.symm,Q.new,
    fun _ ht hb ha => Q.old _ ht ha hb⟩

theorem convex_flip (Q : Quad S a b c d) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) (C : Complex T) (D : Complex U)
    (h : ConvexFour (p a) (p b) (p c) (p d)) :
    distances C p = distances D p ∧
      ∀ P : Finset (Fin n), P.Nonempty → cost C p P = cost D p P := by
  apply (convex_patch C (old.old_pair Q) h).invariant
    (convex_patch D (new.old_pair Q.mirror) h.other)
  · have eq : double (c,a,d) (c,b,d) = double (c,d,b) (c,d,a) := by
      have l : faceSet (c,a,d) = faceSet (c,d,a) :=
        face_eq_of_vertices Q.cd Q.ac.symm Q.ad.symm (by intro i;simp only [Has];tauto)
      have r : faceSet (c,b,d) = faceSet (c,d,b) :=
        face_eq_of_vertices Q.cd Q.bc.symm Q.bd.symm (by intro i;simp only [Has];tauto)
      rw [double,l,r,Set.union_comm];rfl
    rw [← eq]
    exact Q.boundary
  · simp only [double,Set.image_union,face_image]
    exact h.equiv

def incidence (q : Fin n) (T : Finset (Face (Fin n))) : ℕ :=
  (T.filter fun t => Has t q).card

theorem CutPair.less (Q : Quad S a b c d) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) : incidence a U < incidence a T := by
  obtain ⟨v,w,ne,hv,hw,rfl,l,r⟩ := old
  obtain ⟨t,u,ne',ht,hu,rfl,j,k⟩ := new
  have la := (l.has a).mpr (.inl rfl)
  have ra := (r.has a).mpr (.inr (.inl rfl))
  have ja : ¬ Has t a := by rw [j.has];simp [Q.ac,Q.ad,Q.ab]
  have ka := (k.has a).mpr (.inr (.inr rfl))
  simp [incidence,filter_insert,la,ra,ja,ka,ne,hv,hw,hu]

theorem CutPair.positive (old : CutPair T S a b c d) (new : CutPair U S c d b a)
    (pos : Positive T p) (h : ConvexFour (p a) (p b) (p c) (p d)) : Positive U p := by
  obtain ⟨t,u,_,_,_,rfl,l,r⟩ := new
  intro z hz
  simp only [mem_insert] at hz
  rcases hz with rfl|rfl|e
  · rw [l.area_eq];exact h.2.2.1
  · rw [r.area_eq];exact h.2.2.2
  exact pos _ (old.sub e)

def Sector (T : Finset (Face (Fin n))) (q i j : Fin n) :=
  ∃ t ∈ T, Cyclic t q i j

def SupportVertex (p : Fin n → Plane) (q : Fin n) :=
  ∃ w : Plane, ∀ i, p i ≠ p q → 0 < ⟪w,p i - p q⟫

def TautFan (T : Finset (Face (Fin n))) (p : Fin n → Plane) (q : Fin n) :=
  ∀ i j k, Sector T q i j → Sector T q j k → turn (p i) (p j) (p k) ≤ 0

theorem SupportVertex.wide (h : SupportVertex p q) (l : 0 < turn (p q) (p a) (p b))
    (r : 0 < turn (p q) (p b) (p c)) : 0 < turn (p q) (p a) (p c) := by
  obtain ⟨w,hw⟩ := h
  have ha := hw a (fun e => by rw [e,turn_rotate,turn_refl] at l;exact lt_irrefl _ l)
  have hb := hw b (fun e => by rw [e,turn_refl] at l;exact lt_irrefl _ l)
  have hc := hw c (fun e => by rw [e,turn_refl] at r;exact lt_irrefl _ r)
  apply pos_of_mul_pos_left _ hb.le
  rw [show turn (p q) (p a) (p c) * ⟪w,p b - p q⟫ =
    turn (p q) (p a) (p b) * ⟪w,p c - p q⟫ + turn (p q) (p b) (p c) * ⟪w,p a - p q⟫ by
      simp [turn,cross,PiLp.inner_apply,Fin.sum_univ_two]; ring]
  exact add_pos (mul_pos l hc) (mul_pos r ha)

theorem Polygon.spoke_flip (P : Polygon T) (C : Complex T) (pos : Positive T p)
    (h : SupportVertex p q) (l : Sector T q a b) (r : Sector T q b c)
    (good : 0 < turn (p a) (p b) (p c)) :
    ∃ U, ∃ D : Complex U, Polygon U ∧ Positive U p ∧ incidence q U < incidence q T ∧
      distances C p = distances D p ∧
      ∀ A : Finset (Fin n), A.Nonempty → cost C p A = cost D p A := by
  obtain ⟨t,ht,cy⟩ := r
  obtain ⟨u,hu,cz⟩ := l
  have lt1 : 0 < turn (p q) (p a) (p b) := (pos u hu).trans_eq (cz.area_eq p)
  have lt2 : 0 < turn (p q) (p b) (p c) := (pos t ht).trans_eq (cy.area_eq p)
  have ne : u ≠ t := by
    rintro rfl
    have d := (cy.has a).mp ((cz.has _).mpr (.inr (.inl rfl)))
    have hh := (P.sorted _ hu).ccw cz
    rcases d with d|d|d
    · exact hh.ne d.symm
    · exact hh.next.ne d
    · rw [← d,turn_refl] at good;exact lt_irrefl _ good
  have inte : ¬ Exposed T t q b := fun e => ne (e u hu
    ((cz.has _).mpr (.inl rfl)) ((cz.has _).mpr (.inr (.inr rfl))))
  obtain ⟨U,S,d,pu,Q,old,new⟩ := P.exchange ht cy inte
  have eq : d = a := by
    obtain ⟨v,w,_,_,_,e,_,wcy⟩ := old
    have hw : w ∈ T := by rw [e];simp
    have wu := P.unique hw hu (cyc_dart wcy) (cyc_dart cz.next.next)
    subst w
    have k := (cz.has d).mp ((wcy.has d).mpr (.inr (.inr rfl)))
    exact (k.resolve_left Q.ad.symm).resolve_right Q.bd.symm
  subst d
  have cf : ConvexFour (p q) (p b) (p c) (p a) := by
    refine ⟨lt2,?_,?_,?_⟩
    · rw [turn_rotate];exact lt1
    · rw [turn_rotate];exact good
    · rw [← turn_rotate];exact h.wide lt1 lt2
  have D := Q.connected C (old.old_pair Q) (new.new_pair Q)
  exact ⟨U,D,pu,old.positive new pos cf,old.less Q new,convex_flip Q old new C D cf⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

theorem Polygon.thin {I : Pattern (Fin n)} (P : Polygon I.faces)
    (pos : Positive I.faces p) (h : SupportVertex p q) (bad : I.bad p) :
    ∃ J : Pattern (Fin n), Polygon J.faces ∧ Positive J.faces p ∧
      J.bad p ∧ J.marks = I.marks ∧ TautFan J.faces p q := by
  let : Fintype (Pattern (Fin n)) := Fintype.ofFinite _
  let A := univ.filter (fun K : Pattern (Fin n) => Polygon K.faces ∧
    Positive K.faces p ∧ K.bad p ∧ K.marks = I.marks)
  have hn : A.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,P,pos,bad,rfl⟩⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image A (fun K => incidence q K.faces) hn
  obtain ⟨pu,hp,hb,eq⟩ := (mem_filter.mp hj).2
  refine ⟨J,pu,hp,hb,eq,?_⟩
  intro i j k l r
  by_contra! e
  obtain ⟨U,D,ok,pos',lt,hd,hc⟩ := pu.spoke_flip J.connected hp h l r e
  let L : Pattern (Fin n) := ⟨U,D,J.marks,J.ne⟩
  have lb : L.bad p := by
    change cost D p J.marks < ratio * marked (distances D p) J.marks
    rw [← hc _ J.ne,← hd]
    exact hb
  exact (not_le_of_gt lt) (hm L (mem_filter.mpr ⟨mem_univ _,ok,pos',lb,eq⟩))

theorem ccw_shift (ha : a ≠ q) (hb : b ≠ q) :
    Ccw q a b ↔ shiftIndex q a < shiftIndex q b := by
  refine ⟨shift_lt,?_⟩
  intro h
  rcases ccw_cases ha.symm b with e|e|l|l
  · exact (hb e).elim
  · rw [e] at h;exact (lt_irrefl _ h).elim
  · exact ((not_le_of_gt (shift_lt l)) h.le).elim
  · exact l.next.next

theorem shift_inj (_ha : a ≠ q) (_hb : b ≠ q)
    (e : shiftIndex q a = shiftIndex q b) : a = b := by
  unfold shiftIndex at e
  split_ifs at e <;> omega

theorem arc_lt (h : Ccw q a b) {x : Fin n} :
    Arc a b x ↔ x ≠ q ∧ shiftIndex q a ≤ shiftIndex q x ∧ shiftIndex q x ≤ shiftIndex q b := by
  constructor
  · rintro (rfl|rfl|k)
    · exact ⟨h.ne.symm,le_rfl,(shift_lt h).le⟩
    · exact ⟨h.next.next.ne,(shift_lt h).le,le_rfl⟩
    have d := k.skip h.next
    exact ⟨d.1.next.ne, (shift_lt d.1.next.next).le,(shift_lt d.2.next.next).le⟩
  · rintro ⟨nq,l,r⟩
    rcases l.eq_or_lt with e|e
    · exact .inl (shift_inj nq h.ne.symm e.symm)
    rcases r.eq_or_lt with k|k
    · exact .inr (.inl (shift_inj nq h.next.next.ne k))
    exact .inr (.inr ((((ccw_shift h.ne.symm nq).mpr e).skip
      ((ccw_shift nq h.next.next.ne).mpr k)).2))

theorem arc_le (ha : a ≠ q) (hx : x ≠ q) :
    Arc q a x ↔ shiftIndex q x ≤ shiftIndex q a := by
  constructor
  · rintro (e|rfl|k)
    · exact (hx e).elim
    · exact le_rfl
    · exact (shift_lt k).le
  intro k
  rcases k.eq_or_lt with e|e
  · exact .inr (.inl (shift_inj hx ha e))
  exact .inr (.inr ((ccw_shift hx ha).mpr e))

theorem le_arc (ha : a ≠ q) (hx : x ≠ q) :
    Arc a q x ↔ shiftIndex q a ≤ shiftIndex q x := by
  constructor
  · rintro (rfl|e|k)
    · exact le_rfl
    · exact (hx e).elim
    · exact (shift_lt k.next.next).le
  intro k
  rcases k.eq_or_lt with e|e
  · exact .inl (shift_inj hx ha e.symm)
  exact .inr (.inr ((ccw_shift ha hx).mpr e).next)

def Spoke (T : Finset (Face (Fin n))) (q a : Fin n) : Prop := a ≠ q ∧ Chord T q a

theorem Sector.ccw (h : Sector T q a b) (P : Polygon T) : Ccw q a b := by
  obtain ⟨t,ht,cy⟩ := h
  exact (P.sorted _ ht).ccw cy

theorem Sector.ends (h : Sector T q a b) (P : Polygon T) : Spoke T q a ∧ Spoke T q b := by
  have v := h.ccw P
  obtain ⟨t,ht,cy⟩ := h
  exact ⟨⟨v.ne.symm,cy_chord ht cy⟩,v.next.next.ne,(cy_chord ht cy.next.next).symm⟩

theorem Sector.base (h : Sector T q a b) : Chord T a b := by
  obtain ⟨t,ht,cy⟩ := h
  exact cy_chord ht cy.next

theorem Sector.pos (h : Sector T q a b) (pos : Positive T p) :
    0 < turn (p q) (p a) (p b) := by
  obtain ⟨t,ht,cy⟩ := h
  exact (pos t ht).trans_eq (cy.area_eq _)

theorem Sector.consecutive (h : Sector T q a b) (P : Polygon T) (k : Spoke T q i)
    (l : shiftIndex q a < shiftIndex q i) : shiftIndex q b ≤ shiftIndex q i := by
  by_contra! e
  have v := h.ccw P
  have m := ((ccw_shift v.ne.symm k.1).mpr l).skip ((ccw_shift k.1 v.next.next.ne).mpr e)
  exact P.planar _ _ h.base _ _ k.2.symm m.2 v.next.next

theorem Spoke.before (h : Spoke T q a) (P : Polygon T) (l : Ccw q i a) :
    ∃ x, Sector T q x a := by
  obtain ⟨t,ht,x,(cy : Cyclic t a q x)⟩ := P.filled _ _ h.2.symm _ l.next.next
  exact ⟨_,_,ht,cy.next⟩

theorem Spoke.after (h : Spoke T q a) (P : Polygon T) (l : Ccw q a i) :
    ∃ x, Sector T q a x := by
  obtain ⟨t,ht,x,(cy : Cyclic t q a x)⟩ := P.filled _ _ h.2 _ l
  exact ⟨_,_,ht,cy⟩

theorem face_sector (ht : t ∈ T) (hq : Has t q) : ∃ a b, Cyclic t q a b ∧ Sector T q a b := by
  have k : ∃ a b, Cyclic t q a b := by
    rcases hq with rfl|rfl|rfl
    · exact ⟨_,_,.inl rfl⟩
    · exact ⟨_,_,.inr (.inr rfl)⟩
    · exact ⟨_,_,.inr (.inl rfl)⟩
  obtain ⟨a,b,l⟩ := k
  exact ⟨_,_,l,_,ht,l⟩

structure FirstRay (T : Finset (Face (Fin n))) (q a : Fin n) : Prop where
  edge : Spoke T q a
  least : ∀ i, i ≠ q → shiftIndex q a ≤ shiftIndex q i

theorem Polygon.first (P : Polygon T) (C : Complex T) (q : Fin n) : ∃ a, FirstRay T q a := by
  let S := univ.filter (Spoke T q)
  obtain ⟨t,ht,hh⟩ := C.labels q
  obtain ⟨i,j,_,v⟩ := face_sector (q := q) ht (hh.support (by simp [atom]))
  obtain ⟨a,ha,hm⟩ := exists_min_image S (shiftIndex q)
    ⟨i,mem_filter.mpr ⟨mem_univ _,(v.ends P).1⟩⟩
  have k := (mem_filter.mp ha).2
  refine ⟨_,k,?_⟩
  intro x hx
  by_contra! h
  obtain ⟨u,l⟩ := k.before P ((ccw_shift hx k.1).mpr h)
  exact (not_le_of_gt (shift_lt (l.ccw P))) (hm u (mem_filter.mpr ⟨mem_univ _,(l.ends P).1⟩))

end GilbertPollak.Surface
end
