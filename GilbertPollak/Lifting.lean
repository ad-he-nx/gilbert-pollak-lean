module

public import GilbertPollak.MarkedPolygon

@[expose] public section

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

/-!
## Lifting networks by adjoining empty triangles

Instead of requiring a disk with exactly one vertex per terminal, use
the marked inequality. A finite set of allowed developed vertices will
contain the terminals and three remote auxiliary sites. Copies of the
same site on different sheets are allowed.

In each face the only allowed sites are the three vertices. Thus a
lifted terminal automatically lands at a vertex. When a path exits
the current sheet across a side, an empty triangle can be attached
on the other side. The choices use only a finite set of positions.
-/

theorem hull_rotate (h : X ∈ hull3 A B D) : X ∈ hull3 B D A := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  exact ⟨j,1-i-j,hj,by linarith,by linarith,by unfold mix3;module⟩

theorem hull_swap (h : X ∈ hull3 A B D) : X ∈ hull3 B A D := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  exact ⟨1-i-j,j,by linarith,hj,by linarith,by unfold mix3;module⟩

theorem hull_seam {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (D : Plane) :
    interp A B t ∈ hull3 A B D :=
  ⟨t,0,ht,le_rfl,by linarith,by simp [mix3,interp]⟩

theorem hull_area (A B D : Plane) (x y : ℝ) :
    turn A B (mix3 A B D x y) = y * turn A B D := by
  simp [turn,cross,mix3];ring

theorem hull_right_area (A B D : Plane) (x y : ℝ) :
    turn A (mix3 A B D x y) D = x * turn A B D := by
  simp [turn,cross,mix3];ring

theorem hull_edge (h : X ∈ hull3 A B D) (pos : 0 < turn A B D)
    (zero : turn A B X = 0) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ X = interp A B t := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  rw [hull_area] at zero
  have eq := (mul_eq_zero.mp zero).resolve_right pos.ne'
  subst j
  exact ⟨_,hi,by linarith,by simp [mix3,interp]⟩

structure EmptyTri (W : Finset Plane) (A B D : Plane) : Prop where
  first : A ∈ W
  second : B ∈ W
  third : D ∈ W
  pos : 0 < turn A B D
  clear : ∀ X ∈ W, X ∈ hull3 A B D → X = A ∨ X = B ∨ X = D

theorem EmptyTri.next (h : EmptyTri W A B D) : EmptyTri W B D A := by
  refine ⟨h.second,h.third,h.first,by rw [← turn_rotate];exact h.pos,?_⟩
  intro X hx hx'
  have := h.clear X hx (hull_rotate (hull_rotate hx'))
  tauto

theorem EmptyTri.open_edge (h : EmptyTri W A B D) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (m : interp A B t ∈ W) :
    interp A B t = A ∨ interp A B t = B := by
  rcases h.clear _ m (hull_seam ht ht' D) with e|e|e
  · exact .inl e
  · exact .inr e
  have pos := h.pos
  rw [← e,interp,turn_split,turn_refl,turn_refl'] at pos
  simp at pos

theorem EmptyTri.across (h : EmptyTri W A B D) (out : ∃ E ∈ W, 0 < turn B A E) :
    ∃ E, EmptyTri W B A E := by
  let S := W.filter (fun E => 0 < turn B A E)
  obtain ⟨e,he,hp⟩ := out
  obtain ⟨Z,hz,hm⟩ := exists_min_image S (turn B A) ⟨_,mem_filter.mpr ⟨he,hp⟩⟩
  obtain ⟨mem,pos⟩ := mem_filter.mp hz
  refine ⟨Z,h.second,h.first,mem,pos,?_⟩
  rintro X hx ⟨i,j,hi,hj,hij,rfl⟩
  rcases hj.eq_or_lt with z|z
  · subst j
    rw [show mix3 B A Z i 0 = interp A B (1-i) by unfold mix3 interp;module] at hx ⊢
    rcases h.open_edge (by linarith) (by linarith) hx with e|e
    · exact .inr (.inl e)
    · exact .inl e
  have l := hm _ (mem_filter.mpr ⟨hx,by rw [hull_area];exact mul_pos z pos⟩)
  rw [hull_area] at l
  have ge := le_of_mul_le_mul_right ((one_mul _).trans_le l) pos
  have eq : j = 1 := by linarith
  have e : i = 0 := by linarith
  exact .inr (.inr (by simp [mix3,e,eq]))

theorem initial_triangle (ha : A ∈ W) (out : ∃ B ∈ W, ∃ D ∈ W, 0 < turn A B D) :
    ∃ B D, EmptyTri W A B D := by
  let S := (W ×ˢ W).filter fun z => 0 < turn A z.1 z.2
  obtain ⟨b,hb,d,hd,pos⟩ := out
  have hn : S.Nonempty := ⟨(b,d),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hd⟩,pos⟩⟩
  obtain ⟨⟨B,D⟩,h,hm⟩ := exists_min_image S (fun z => turn A z.1 z.2) hn
  have m : (B,D) ∈ W ×ˢ W ∧ 0 < turn A B D := mem_filter.mp h
  obtain ⟨u,v⟩ := mem_product.mp m.1
  refine ⟨B,D,ha,u,v,m.2,?_⟩
  rintro X hx ⟨i,j,hi,hj,hij,rfl⟩
  have pos := m.2
  rcases hj.eq_or_lt with z|z
  · subst j
    rcases hi.eq_or_lt with e|e
    · exact .inl (by simp [mix3,← e])
    have l : turn A B D ≤ turn A (mix3 A B D i 0) D :=
      hm (_,D) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,v⟩,by
        change 0 < turn A (mix3 A B D i 0) D
        rw [hull_right_area];exact mul_pos e pos⟩)
    rw [hull_right_area] at l
    have ge := le_of_mul_le_mul_right ((one_mul _).trans_le l) pos
    exact .inr (.inl (by simp [mix3,show i = 1 by linarith]))
  have l : turn A B D ≤ turn A B (mix3 A B D i j) :=
    hm (B,_) (mem_filter.mpr ⟨mem_product.mpr ⟨u,hx⟩,by
      change 0 < turn A B (mix3 A B D i j)
      rw [hull_area];exact mul_pos z pos⟩)
  rw [hull_area] at l
  have ge := le_of_mul_le_mul_right ((one_mul _).trans_le l) pos
  exact .inr (.inr (by simp [mix3,show i = 0 by linarith,show j = 1 by linarith]))

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

/-! Auxiliary vertices can all be sent to a single terminal without
increasing distances. Their triangle contains the network. -/

def Supported (W : Finset Plane) (Y : Plane) :=
  ∀ A B, 0 < turn A B Y → ∃ E ∈ W, 0 < turn A B E

structure Padding (P W : Finset Plane) (R : ℝ) : Prop where
  sites : P ⊆ W
  far : ∀ i ∈ W, i ∉ P → 3 * R ≤ ‖i‖
  surround : ∀ X, ‖X‖ ≤ R → Supported W X
  initial : ∀ X ∈ P, ‖X‖ ≤ R → ∃ B D, EmptyTri W X B D

theorem coord_le (X : Plane) (i : Fin 2) : |X i| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le X i

def outerA (M : ℝ) : Plane := !₂[-M,-M]
def outerB (M : ℝ) : Plane := !₂[3*M,-M]
def outerD (M : ℝ) : Plane := !₂[-M,3*M]

theorem surrounded {M : ℝ} (m : 0 < M) (l : ‖X‖ < M) :
    0 < turn (outerA M) (outerB M) (outerD M) ∧
    0 < turn (outerA M) (outerB M) X ∧
    0 < turn (outerB M) (outerD M) X ∧
    0 < turn (outerD M) (outerA M) X := by
  obtain ⟨x₀,x₁⟩ := abs_lt.mp ((coord_le X 0).trans_lt l)
  obtain ⟨y₀,y₁⟩ := abs_lt.mp ((coord_le X 1).trans_lt l)
  have f : turn (outerA M) (outerB M) (outerD M) = 16*M*M := by
    norm_num [turn,cross,outerA,outerB,outerD];ring
  have g : turn (outerA M) (outerB M) X = 4*M*(X 1+M) := by
    norm_num [turn,cross,outerA,outerB];ring_nf;simp
  have h : turn (outerB M) (outerD M) X = 4*M*(2*M-X 0-X 1) := by
    norm_num [turn,cross,outerB,outerD];ring
  have k : turn (outerD M) (outerA M) X = 4*M*(X 0+M) := by
    norm_num [turn,cross,outerA,outerD];ring
  rw [f,g,h,k]
  exact ⟨by positivity,mul_pos (by positivity) (by linarith),
    mul_pos (by positivity) (by linarith),mul_pos (by positivity) (by linarith)⟩

theorem padding (P : Finset Plane) (hR : 0 ≤ R) : ∃ W, Padding P W R := by
  let M := 4 * R + 1
  have mp : 0 < M := by unfold M;linarith
  have rm : R < M := by unfold M;linarith
  let W := insert (outerA M) (insert (outerB M) (insert (outerD M) P))
  have sub : P ⊆ W := by intro x hx;simp [W,hx]
  have a : outerA M ∈ W := by simp [W]
  have b : outerB M ∈ W := by simp [W]
  have d : outerD M ∈ W := by simp [W]
  refine ⟨W,sub,?_,?_,?_⟩
  · intro i hi h
    have le : 3 * R ≤ M := by unfold M;linarith
    simp only [W,mem_insert] at hi
    rcases hi with rfl|rfl|rfl|k
    · exact le.trans (by simpa [outerA,abs_of_pos mp] using coord_le (outerA M) 0)
    · exact le.trans (by simpa [outerB,abs_of_pos mp] using coord_le (outerB M) 1)
    · exact le.trans (by simpa [outerD,abs_of_pos mp] using coord_le (outerD M) 0)
    · exact (h k).elim
  · intro X l A B he
    obtain ⟨u,v,w,z⟩ := surrounded mp (l.trans_lt rm)
    have hx := hull_of_turns u v.le w.le z.le
    by_contra! no
    have nn (x : Plane) (h : x ∈ W) : 0 ≤ turn B A x := by
      rw [turn_swap];exact neg_nonneg.mpr (no _ h)
    have h := hull_left hx B A (nn _ a) (nn _ b) (nn _ d)
    rw [turn_swap] at h;linarith
  intro X hx l
  exact initial_triangle (sub hx) ⟨_,a,_,b,by
    rw [turn_rotate];exact (surrounded mp (l.trans_lt rm)).2.1⟩

def sendHome (P : Finset Plane) (A X : Plane) : Plane := if X ∈ P then X else A

theorem Padding.lip (h : Padding P W R) (ha : A ∈ P) (bound : ∀ Y ∈ P, ‖Y‖ ≤ R)
    (hx : X ∈ W) (hy : Y ∈ W) :
    dist (sendHome P A X) (sendHome P A Y) ≤ dist X Y := by
  have helper (x y : Plane) (l : x ∈ P) (m : y ∈ W) (k : y ∉ P) : dist x A ≤ dist x y := by
    have e := dist_triangle x 0 A
    have f := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_left] at e
    rw [dist_zero_right,dist_zero_right,dist_comm y x] at f
    linarith only [e,f,h.far _ m k,bound _ ha,bound _ l]
  unfold sendHome
  split_ifs with x y y
  · exact le_rfl
  · exact helper _ _ x hy y
  · rw [dist_comm,dist_comm X];exact helper _ _ y hx x
  · rw [dist_self];exact dist_nonneg

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}

/-! Inserting a new vertex between two consecutive indices. -/

def slot (a i : Fin n) : Fin (n+1) :=
  ⟨if i ≤ a then i.val else i.val+1,by split <;> omega⟩

def fresh (a : Fin n) : Fin (n+1) := ⟨a.val+1,by omega⟩

theorem slot_mono (a : Fin n) : StrictMono (slot a) := by
  intro i j ij
  simp only [slot,Fin.mk_lt_mk]
  split_ifs <;> omega

theorem slot_fresh (a i : Fin n) : slot a i ≠ fresh a := by
  simp only [slot,fresh,ne_eq,Fin.mk.injEq]
  split <;> omega

theorem insert_cases (a : Fin n) (i : Fin (n+1)) :
    i = fresh a ∨ ∃ j, i = slot a j := by
  rcases lt_trichotomy i.val (a.val+1) with l|l|l
  · right
    refine ⟨⟨i.val,by omega⟩,?_⟩
    apply Fin.ext
    simp only [slot,Fin.le_def]
    split <;> omega
  · exact .inl (Fin.ext l)
  right
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  apply Fin.ext
  simp only [slot,Fin.le_def]
  split <;> omega

theorem slot_ccw (a i j k : Fin n) :
    Ccw (slot a i) (slot a j) (slot a k) ↔ Ccw i j k := by
  simp only [Ccw,(slot_mono a).lt_iff_lt]

theorem slot_new (a i j : Fin n) :
    Ccw (slot a i) (slot a j) (fresh a) ↔ i ≠ j ∧ (j = a ∨ Ccw i j a) := by
  simp only [Ccw,slot,fresh,Fin.mk_lt_mk]
  split_ifs <;> omega

def Consecutive (a b : Fin n) := a ≠ b ∧ ∀ x, ¬ Ccw a x b

theorem Consecutive.fresh_left (_h : Consecutive a b) : Consecutive (slot a a) (fresh a) := by
  refine ⟨slot_fresh _ _,?_⟩
  intro k hk
  rcases insert_cases a k with rfl|⟨i,rfl⟩
  · exact hk.next.ne rfl
  rcases ((slot_new _ _ _).mp hk).2 with e|e
  · subst i;exact hk.ne rfl
  exact e.next.next.ne rfl

theorem Consecutive.fresh_right (h : Consecutive a b) : Consecutive (fresh a) (slot a b) := by
  refine ⟨(slot_fresh _ _).symm,?_⟩
  intro k hk
  rcases insert_cases a k with rfl|⟨i,rfl⟩
  · exact hk.ne rfl
  rcases ((slot_new _ _ _).mp hk.next).2 with e|e
  · exact h.1 e.symm
  exact h.2 _ e.next.next

theorem Consecutive.ear (h : Consecutive a b) :
    Ccw (slot a b) (slot a a) (fresh a) :=
  (slot_new ..).mpr ⟨h.1.symm,.inl rfl⟩

theorem Consecutive.old_witness (h : Consecutive a b)
    (k : Ccw (slot a i) (slot a j) (fresh a)) :
    (i = b ∧ j = a) ∨ ∃ x, Ccw i j x := by
  obtain ⟨ne,e|e⟩ := (slot_new ..).mp k
  · subst j
    rcases ccw_cases h.1 i with w|w|w|w
    · exact (ne w).elim
    · exact .inl ⟨w,rfl⟩
    · exact (h.2 _ w).elim
    · exact .inr ⟨b,w.next⟩
  exact .inr ⟨_,e⟩

theorem SortedFace.slot_map (h : SortedFace t) (a : Fin n) :
    SortedFace (faceMap (slot a) t) := ⟨slot_mono a h.1,slot_mono a h.2⟩

theorem Cyclic.face_map {m : ℕ} (cy : Cyclic t a b c) (f : Fin n → Fin m) :
    Cyclic (faceMap f t) (f a) (f b) (f c) := by
  rcases cy with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem chord_types (cy : Cyclic t a b c) (hi : Has t i) (hj : Has t j) (ne : i ≠ j) :
    SameSide a b i j ∨ SameSide b c i j ∨ SameSide c a i j := by
  rw [cy.has] at hi hj
  unfold SameSide
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | contradiction | simp

theorem adjacent_safe (h : Consecutive a b) (ij : SameSide a b i j) :
    ∀ x y, ¬ (Ccw i x j ∧ Ccw j y i) := by
  rintro x y ⟨l,r⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.2 x l
  · exact h.2 y r

theorem adjacent_filled (h : Consecutive a b) (ij : SameSide a b i j)
    (e : Ccw i j x) : i = a ∧ j = b := by
  rcases ij with l|⟨rfl,rfl⟩
  · exact l
  · exact (h.2 _ e.next).elim

theorem alternating_flip (h : Ccw a x b) (k : Ccw b y a) : Ccw x b y ∧ Ccw y a x := by
  unfold Ccw at *
  omega

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}

variable {v : Face (Fin (n+1))} {r s : Fin (n+1)}

def addEar (T : Finset (Face (Fin n))) (a : Fin n) (v : Face (Fin (n+1))) :=
  insert v (T.image (faceMap (slot a)))

structure Ear (T : Finset (Face (Fin n))) (a b : Fin n) (v : Face (Fin (n+1))) : Prop where
  poly : Polygon T
  edge : Chord T a b
  next : Consecutive a b
  sorted : SortedFace v
  tri : Cyclic v (slot a b) (slot a a) (fresh a)

namespace Ear
variable (H : Ear T a b v)
include H

theorem types (k : Chord (addEar T a v) r s) (ne : r ≠ s) :
    SameSide (slot a a) (fresh a) r s ∨ SameSide (fresh a) (slot a b) r s ∨
      ∃ i j, Chord T i j ∧ r = slot a i ∧ s = slot a j := by
  obtain ⟨w,hw,hr,hs⟩ := k
  rcases mem_insert.mp hw with e|e
  · subst w
    rcases chord_types H.tri hr hs ne with f|f|f
    · rcases f with ⟨l,u⟩|⟨l,u⟩
      · exact .inr (.inr ⟨_,_,H.edge.symm,l,u⟩)
      · exact .inr (.inr ⟨_,_,H.edge,l,u⟩)
    · exact .inl f
    · exact .inr (.inl f)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp e
  obtain ⟨i,hi,ei⟩ := hr.of_map
  obtain ⟨j,hj,ej⟩ := hs.of_map
  exact .inr (.inr ⟨_,_,⟨_,hu,hi,hj⟩,ei.symm,ej.symm⟩)

theorem no_cross (rs : Chord (addEar T a v) r s) {x y : Fin (n+1)}
    (xy : Chord (addEar T a v) x y) (l : Ccw r x s) (k : Ccw s y r) : False := by
  obtain ⟨w,z⟩ := alternating_flip l k
  rcases H.types rs l.next.next.ne.symm with e|e|⟨i,j,h,rfl,rfl⟩
  · exact adjacent_safe H.next.fresh_left e _ _ ⟨l,k⟩
  · exact adjacent_safe H.next.fresh_right e _ _ ⟨l,k⟩
  rcases H.types xy w.next.next.ne.symm with e|e|⟨a,b,t,rfl,rfl⟩
  · exact adjacent_safe H.next.fresh_left e _ _ ⟨w,z⟩
  · exact adjacent_safe H.next.fresh_right e _ _ ⟨w,z⟩
  exact H.poly.planar _ _ h _ _ t ((slot_ccw ..).mp l) ((slot_ccw ..).mp k)

theorem border_old (k : Chord T i j) {x : Fin (n+1)}
    (l : Ccw (slot a i) (slot a j) x) : Border (addEar T a v) (slot a i) (slot a j) := by
  have help (u : Fin n) (cc : Ccw i j u) : Border (addEar T a v) (slot a i) (slot a j) := by
    obtain ⟨t,ht,c,(cy : Cyclic t i j c)⟩ := H.poly.filled _ _ k _ cc
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ ht),cyc_dart (cy.face_map _)⟩
  rcases insert_cases a x with rfl|⟨u,rfl⟩
  · rcases H.next.old_witness l with ⟨rfl,rfl⟩|⟨u,cc⟩
    · exact ⟨_,mem_insert_self ..,cyc_dart H.tri⟩
    · exact help _ cc
  exact help _ ((slot_ccw ..).mp l)

theorem polygon : Polygon (addEar T a v) := by
  refine ⟨?_,fun _ _ h _ _ k => H.no_cross h k,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with e|e
    · rw [e];exact H.sorted
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    exact (H.poly.sorted _ ht).slot_map a
  intro i j ij x h
  rcases H.types ij h.ne with e|e|⟨r,s,k,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := adjacent_filled H.next.fresh_left e h
    exact ⟨_,mem_insert_self ..,cyc_dart H.tri.next⟩
  · obtain ⟨rfl,rfl⟩ := adjacent_filled H.next.fresh_right e h
    exact ⟨_,mem_insert_self ..,cyc_dart H.tri.next.next⟩
  exact H.border_old k h

end Ear

def Enlarges {m : ℕ} (T : Finset (Face (Fin n))) (U : Finset (Face (Fin m)))
    (f : Fin n → Fin m) : Prop := ∀ t ∈ T, faceMap f t ∈ U

variable {m : ℕ} {U : Finset (Face (Fin m))} {f : Fin n → Fin m}

def Enlarges.send (H : Enlarges T U f) (x : Point T) : Point U :=
  ⟨spread f x.val,by
    obtain ⟨t,ht,hx⟩ := x.property
    exact ⟨_,H _ ht,hx.spread_mem f⟩⟩

theorem Enlarges.walk (H : Enlarges T U f) {p : Fin n → Plane} {q : Fin m → Plane}
    (keep : ∀ i, q (f i) = p i) {x y : Point T} {l : ℝ} (N : Walk p T x y l) :
    Walk q U (H.send x) (H.send y) l := by
  have e (x : Point T) : dev q (H.send x).val = dev p x.val :=
    (spread_dev f q _).trans (by rw [show q ∘ f = p by exact funext keep])
  induction N with
  | stay => exact .stay _
  | @step x y z r t ht hx hy _ ih =>
    rw [← e x,← e y]
    exact .step _ (H t ht) (hx.spread_mem f) (hy.spread_mem f) ih

theorem Ear.complex (H : Ear T a b v) (C : Complex T) : Complex (addEar T a v) := by
  have E : Enlarges T (addEar T a v) (slot a) :=
    fun t ht => mem_insert_of_mem (mem_image_of_mem _ ht)
  have old (i : Fin n) : (E.send (vertex C i)).val = atom (slot a i) := spread_atom _ _
  have access (x : Point (addEar T a v)) : ∃ y : Point T, ∃ l,
      Walk 0 (addEar T a v) x (E.send y) l := by
    obtain ⟨w,hw,hx⟩ := x.property
    rcases mem_insert.mp hw with e|e
    · subst w
      refine ⟨vertex C a,_,direct _ _ (mem_insert_self ..) hx ?_⟩
      rw [old];exact Has.inFace ((H.tri.has _).mpr (.inr (.inl rfl)))
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    refine ⟨vertex C t.1,_,direct _ _ (E t ht) hx ?_⟩
    rw [old];exact InFace.first (faceMap (slot a) t)
  constructor
  · intro i
    rcases insert_cases a i with rfl|⟨u,rfl⟩
    · exact ⟨_,mem_insert_self ..,Has.inFace ((H.tri.has _).mpr (.inr (.inr rfl)))⟩
    · exact (old u) ▸ (E.send (vertex C u)).property
  intro x y
  obtain ⟨u,_,l⟩ := access x
  obtain ⟨w,_,r⟩ := access y
  obtain ⟨_,N⟩ := C.connected u w
  exact ⟨_,(l.join (E.walk (q := 0) (fun _ => rfl) N)).join r.reverse⟩

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}

/-! A sheet is a finite polygon triangulation over a fixed finite set
of permitted sites in the plane. No global plane triangulation is needed. -/

theorem triangle_mesh : Polygon ({(0,1,2)} : Finset (Face (Fin 3))) := by
  refine ⟨?_,?_,?_⟩
  · intro t h
    rw [mem_singleton.mp h]
    exact ⟨by decide,by decide⟩
  · intro i j _ x y _ l r
    have d := alternating_flip l r
    have a := l.ne
    have b := l.next.ne
    have c := l.next.next.ne
    have e := r.ne
    have f := r.next.ne
    have g := d.1.next.next.ne
    omega
  · intro i j _ k h
    have cy := SortedFace.cyclic (t := (0,1,2)) ⟨by decide,by decide⟩
      (a := i) (b := j) (c := k)
    have mem (x : Fin 3) : Has (0,1,2) x := by fin_cases x <;> simp [Has]
    exact ⟨_,mem_singleton_self _,cyc_dart (cy (mem _) (mem _) (mem _) h)⟩

theorem triangle_complex : Complex ({(0,1,2)} : Finset (Face (Fin 3))) := by
  constructor
  · intro i
    exact ⟨_,mem_singleton_self _,Has.inFace (by fin_cases i <;> simp [Has])⟩
  intro x y
  obtain ⟨t,ht,hx⟩ := x.property
  obtain ⟨u,hu,hy⟩ := y.property
  rw [mem_singleton.mp ht] at hx
  rw [mem_singleton.mp hu] at hy
  exact ⟨_,direct _ _ (mem_singleton_self _) hx hy⟩

structure Sheet (W : Finset Plane) where
  n : ℕ
  faces : Finset (Face (Fin n))
  mesh : Polygon faces
  conn : Complex faces
  p : Fin n → Plane
  empty : ∀ t ∈ faces, EmptyTri W (p t.1) (p t.2.1) (p t.2.2)

namespace Sheet

abbrev Space (L : Sheet W) := Point L.faces
abbrev Dst (L : Sheet W) : L.Space → L.Space → ℝ := intrinsic L.p
abbrev atLabel (L : Sheet W) : Fin L.n → L.Space := vertex L.conn
def loc (L : Sheet W) (x : L.Space) := dev L.p x.val

theorem label_loc (L : Sheet W) (i : Fin L.n) : L.loc (L.atLabel i) = L.p i :=
  dev_atom _ _

theorem cyclic (L : Sheet W) {t : Face (Fin L.n)} (ht : t ∈ L.faces) {i j k : Fin L.n}
    (cy : Cyclic t i j k) : EmptyTri W (L.p i) (L.p j) (L.p k) := by
  rcases cy with rfl|rfl|rfl
  · exact L.empty _ ht
  · exact (L.empty _ ht).next.next
  · exact (L.empty _ ht).next

theorem positive (L : Sheet W) : Positive L.faces L.p := fun _ h => (L.empty _ h).pos

theorem site (L : Sheet W) (i : Fin L.n) : L.p i ∈ W := by
  obtain ⟨t,ht,k⟩ := L.conn.labels i
  have v := L.empty _ ht
  rcases k.support (i := i) (by simp [atom]) with eq|eq|eq
  · rw [eq];exact v.first
  · rw [eq];exact v.second
  · rw [eq];exact v.third

theorem vertex_of_site (L : Sheet W) (x : L.Space) (hx : L.loc x ∈ W) :
    ∃ i, x = L.atLabel i := by
  obtain ⟨t,ht,v⟩ := x.property
  have w := (L.empty _ ht).clear _ hx (InFace.hull (a := t.1) (b := t.2.1) (c := t.2.2) v L.p)
  have pick (i : Fin L.n) (hi : Has t i) (e : L.loc x = L.p i) : x = L.atLabel i := by
    exact Subtype.ext (L.positive.regular t ht v hi.inFace (e.trans (dev_atom _ _).symm))
  rcases w with e|e|e
  · exact ⟨_,pick _ (.inl rfl) e⟩
  · exact ⟨_,pick _ (.inr (.inl rfl)) e⟩
  · exact ⟨_,pick _ (.inr (.inr rfl)) e⟩

theorem start (h : EmptyTri W A B D) : ∃ L : Sheet W, ∃ x : L.Space, L.loc x = A := by
  let f : Fin 3 → Plane := ![A,B,D]
  have e : ∀ t ∈ ({(0,1,2)} : Finset (Face (Fin 3))), EmptyTri W (f t.1) (f t.2.1) (f t.2.2) := by
    intro t ht
    rw [mem_singleton.mp ht];exact h
  let L : Sheet W := ⟨_,_,triangle_mesh,triangle_complex,f,e⟩
  exact ⟨L,L.atLabel 0,L.label_loc 0⟩

end Sheet

structure Extension (L M : Sheet W) where
  index : Fin L.n → Fin M.n
  carry : Enlarges L.faces M.faces index
  loc : ∀ i, M.p (index i) = L.p i

variable {L M N : Sheet W}

namespace Extension

def refl (L : Sheet W) : Extension L L := ⟨id,fun _ ht => ht,fun _ => rfl⟩

def thenExt (f : Extension L M) (g : Extension M N) : Extension L N :=
  ⟨g.index ∘ f.index,fun t ht => g.carry _ (f.carry t ht),
    fun i => (g.loc _).trans (f.loc i)⟩

abbrev send (f : Extension L M) := f.carry.send

theorem then_send (f : Extension L M) (g : Extension M N) (x : L.Space) :
    (f.thenExt g).send x = g.send (f.send x) :=
  Subtype.ext (spread_comp f.index g.index x.val).symm

theorem refl_send (x : L.Space) : (refl L).send x = x := Subtype.ext (spread_id x.val)

theorem vertex (f : Extension L M) (i : Fin L.n) :
    f.send (L.atLabel i) = M.atLabel (f.index i) := Subtype.ext (spread_atom _ _)

theorem place (f : Extension L M) (x : L.Space) : M.loc (f.send x) = L.loc x :=
  (spread_dev f.index M.p x.val).trans (by rw [show M.p ∘ f.index = L.p from funext f.loc];rfl)

theorem short (f : Extension L M) (x y : L.Space) :
    M.Dst (f.send x) (f.send y) ≤ L.Dst x y :=
  L.conn.lower fun _ h => (f.carry.walk f.loc h).cost

end Extension

theorem fresh_placement (a : Fin n) (p : Fin n → Plane) (E : Plane) :
    ∃ p' : Fin (n+1) → Plane, (∀ i, p' (slot a i) = p i) ∧ p' (fresh a) = E := by
  let p' (i : Fin (n+1)) :=
    if h : ∃ j, i = slot a j then p h.choose else E
  refine ⟨p',?_,?_⟩
  · intro i
    have h : ∃ j, slot a i = slot a j := ⟨i,rfl⟩
    rw [show p' (slot a i) = p h.choose from dite_eq_left h]
    exact congrArg p ((slot_mono a).injective h.choose_spec).symm
  · exact dite_eq_right (by rintro ⟨j,e⟩;exact slot_fresh a j e.symm)

theorem Sheet.attach (L : Sheet W) {a b : Fin L.n} (k : Chord L.faces a b)
    (con : Consecutive a b) (h : EmptyTri W (L.p b) (L.p a) E) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ d, Sector M.faces (f.index b) (f.index a) d := by
  obtain ⟨v,hv,cy⟩ := con.ear.canon
  have e : Ear L.faces a b v := ⟨L.mesh,k,con,hv,cy⟩
  obtain ⟨p',keep,new⟩ := fresh_placement a L.p E
  have empty : ∀ t ∈ addEar L.faces a v, EmptyTri W (p' t.1) (p' t.2.1) (p' t.2.2) := by
    intro t ht
    rcases mem_insert.mp ht with eq|eq
    · subst t
      have g : EmptyTri W (p' (slot a b)) (p' (slot a a)) (p' (fresh a)) := by
        rwa [keep,keep,new]
      rcases cy with rfl|rfl|rfl
      · exact g
      · exact g.next
      · exact g.next.next
    obtain ⟨t,hprev,rfl⟩ := mem_image.mp eq
    simp only [faceMap,keep]
    exact L.empty _ hprev
  let M : Sheet W := ⟨_,_,e.polygon,e.complex L.conn,p',empty⟩
  let f : Extension L M := ⟨slot a,fun _ ht => mem_insert_of_mem (mem_image_of_mem _ ht),keep⟩
  exact ⟨M,f,fresh a,v,mem_insert_self ..,cy⟩

theorem Sheet.beyond (L : Sheet W) {a b c : Fin L.n} (h : Sector L.faces a b c)
    (sup : Supported W Y) (out : turn (L.p a) (L.p b) Y < 0) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ d, Sector M.faces (f.index b) (f.index a) d := by
  by_cases k : ∃ i, Ccw a i b
  · obtain ⟨i,hi⟩ := k
    obtain ⟨t,ht,d,(cy : Cyclic t b a d)⟩ :=
      L.mesh.filled _ _ (h.ends L.mesh).1.2.symm _ hi.next.next
    exact ⟨L,.refl L,d,t,ht,cy⟩
  obtain ⟨t,ht,cy⟩ := h
  have e := L.cyclic ht cy
  obtain ⟨D,g⟩ := e.across (sup _ _ (by rw [turn_swap];exact neg_pos.mpr out))
  exact L.attach (cy_chord ht cy) ⟨((L.mesh.sorted _ ht).ccw cy).ne,fun i l => k ⟨_,l⟩⟩ g

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}

/-! Turning at a vertex. Count the permissible directions strictly
between a ray and the desired direction. The count strictly decreases
whenever the next triangle still does not point toward the target. -/

def clockwiseGap (W : Finset Plane) (X A B : Plane) :=
  W.filter fun D => turn X A D < 0 ∧ turn X D B < 0

theorem turn_quad (X A B D E : Plane) :
    turn X A D * turn X B E = turn X A B * turn X D E + turn X A E * turn X B D := by
  simp [turn,cross];ring

theorem clockwise_less_left (h : turn X A B < 0) (e : D ∈ W)
    (l : turn X A D < 0) (r : turn X D B < 0) :
    (clockwiseGap W X D B).card < (clockwiseGap W X A B).card := by
  apply card_lt_card
  have sub : clockwiseGap W X D B ⊆ clockwiseGap W X A B := by
    intro Y hy
    obtain ⟨m,u,v⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨m,?_,v⟩
    have le := add_pos (mul_pos_of_neg_of_neg l v) (mul_pos_of_neg_of_neg h u)
    rw [← turn_quad] at le
    exact neg_of_mul_pos_left le r.le
  exact (ssubset_iff_of_subset sub).mpr
    ⟨D,mem_filter.mpr ⟨e,l,r⟩,fun k => by simpa [turn_refl'] using (mem_filter.mp k).2.1⟩

theorem clockwise_less_right (h : turn X A B < 0) (e : D ∈ W)
    (l : turn X A D < 0) (r : turn X D B < 0) :
    (clockwiseGap W X A D).card < (clockwiseGap W X A B).card := by
  apply card_lt_card
  have sub : clockwiseGap W X A D ⊆ clockwiseGap W X A B := by
    intro Y hy
    obtain ⟨m,u,v⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨m,u,?_⟩
    have le := add_pos (mul_pos_of_neg_of_neg u r) (mul_pos_of_neg_of_neg h v)
    rw [← turn_quad] at le
    exact neg_of_mul_pos_right le l.le
  exact (ssubset_iff_of_subset sub).mpr
    ⟨D,mem_filter.mpr ⟨e,l,r⟩,fun k => by simpa [turn_refl'] using (mem_filter.mp k).2.2⟩

def exitCount (W : Finset Plane) (X Y A B : Plane) : ℕ :=
  if X = A then (clockwiseGap W A B Y).card else (clockwiseGap W B Y A).card

theorem smaller_exit (h : EmptyTri W B A D) (bad : turn A B Y < 0)
    (onBase : turn A B X = 0)
    (next : (turn A D X = 0 ∧ turn A D Y < 0) ∨ (turn D B X = 0 ∧ turn D B Y < 0)) :
    (turn A D X = 0 ∧ turn A D Y < 0 ∧ exitCount W X Y A D < exitCount W X Y A B) ∨
    (turn D B X = 0 ∧ turn D B Y < 0 ∧ exitCount W X Y D B < exitCount W X Y A B) := by
  have neg : turn A B D < 0 := by rw [turn_swap];exact neg_neg_of_pos h.pos
  have ne : A ≠ B := by
    intro e
    rw [e,turn_rotate,turn_refl] at neg
    exact lt_irrefl _ neg
  obtain ⟨t,xt⟩ := on_line ne onBase
  rcases next with ⟨zero,f⟩|⟨zero,f⟩
  · refine .inl ⟨zero,f,?_⟩
    have d : 0 < turn A D B := by rw [← turn_rotate];exact h.pos
    have eq := zero
    rw [xt,interp,turn_split,turn_refl,mul_zero,zero_add] at eq
    have et := (mul_eq_zero.mp eq).resolve_right d.ne'
    rw [xt,et,interp_zero,exitCount,exitCount,ite_eq_left rfl,ite_eq_left rfl]
    exact clockwise_less_left bad h.third neg f
  · refine .inr ⟨zero,f,?_⟩
    have d : 0 < turn D B A := by rw [turn_rotate];exact h.pos
    have eq := zero
    rw [xt,interp,turn_split,turn_refl',mul_zero,add_zero] at eq
    have et : t = 1 := by linarith only [(mul_eq_zero.mp eq).resolve_right d.ne']
    have bd : B ≠ D := (sector_ne h.next.pos).symm
    rw [xt,et,interp_one,exitCount,exitCount,ite_eq_right bd,ite_eq_right ne.symm]
    rw [turn_rotate] at bad neg f
    exact clockwise_less_right bad h.third f neg

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}

def Blocks (A B X Y : Plane) := turn A B X = 0 ∧ turn A B Y < 0

def Enters (A B D X Y : Plane) :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ interp X Y t ∈ hull3 A B D

theorem turn_near (h : 0 ≤ turn A B X) (k : ¬ Blocks A B X Y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ turn A B (interp X Y t) := by
  rcases h.eq_or_lt with e|e
  · have l : 0 ≤ turn A B Y := le_of_not_gt fun h => k ⟨e.symm,h⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [interp,turn_split,← e,mul_zero,zero_add]
    exact mul_nonneg (le_of_lt (show 0 < t from ht)) l
  have hc : Continuous (fun t => turn A B (interp X Y t)) := by
    simp only [interp,turn_split];fun_prop
  have pos : 0 < turn A B (interp X Y 0) := by rwa [interp_zero]
  exact ((hc.tendsto 0).eventually (lt_mem_nhds pos)).mono
    (fun _ h => le_of_lt h) |>.filter_mono nhdsWithin_le_nhds

theorem enters_of_clear (h : 0 < turn A B D) (mem : X ∈ hull3 A B D)
    (l : ¬ Blocks A B X Y) (m : ¬ Blocks B D X Y) (r : ¬ Blocks D A X Y) : Enters A B D X Y := by
  have a := turn_near (hull_left mem A B (turn_refl _ _).ge (turn_refl' _ _).ge h.le) l
  have b := turn_near (hull_left mem B D (by rw [← turn_rotate];exact h.le)
    (turn_refl _ _).ge (turn_refl' _ _).ge) m
  have d := turn_near (hull_left mem D A (turn_refl' _ _).ge (by rw [turn_rotate];exact h.le)
    (turn_refl _ _).ge) r
  have nz : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have on : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ha,hb,hd,ht,ht'⟩ := (a.and (b.and (d.and (nz.and on)))).exists
  exact ⟨t,ht,ht'.le,hull_of_turns h ha hb hd⟩

structure AtFace (L : Sheet W) (x : L.Space) (a b c : Fin L.n) : Prop where
  sector : Sector L.faces a b c
  inside : InFace (a,b,c) x.val

theorem Sheet.some_face (L : Sheet W) (x : L.Space) : ∃ a b c, AtFace L x a b c := by
  obtain ⟨t,ht,hx⟩ := x.property
  exact ⟨t.1,t.2.1,t.2.2,⟨t,ht,.inl rfl⟩,hx⟩

namespace AtFace

theorem rotate (h : AtFace L x a b c) : AtFace L x b c a := by
  obtain ⟨⟨t,ht,k⟩,m⟩ := h
  refine ⟨⟨t,ht,k.next⟩,m.move ?_⟩
  intro i hi
  have e : i = a ∨ i = b ∨ i = c := m.support hi
  change i = b ∨ i = c ∨ i = a
  tauto

theorem empty (h : AtFace L x a b c) : EmptyTri W (L.p a) (L.p b) (L.p c) := by
  obtain ⟨t,ht,k⟩ := h.sector
  exact L.cyclic ht k

theorem hull (h : AtFace L x a b c) : L.loc x ∈ hull3 (L.p a) (L.p b) (L.p c) :=
  h.inside.hull L.p

theorem segment (h : AtFace L x a b c) (hx : turn (L.p a) (L.p b) (L.loc x) = 0) :
    OnSide a b x := by
  obtain ⟨i,j,hi,hj,hij,e⟩ := h.inside
  have eu : L.loc x = mix3 (L.p a) (L.p b) (L.p c) i j := by
    rw [Sheet.loc,e,dev_blend];rfl
  rw [eu,hull_area] at hx
  have z := (mul_eq_zero.mp hx).resolve_right h.empty.pos.ne'
  subst j
  refine ⟨i,hi,by linarith,?_⟩
  rw [e]
  funext k;simp [seam,blend]

theorem through (h : AtFace L x a b c) (m : Y ∈ hull3 (L.p a) (L.p b) (L.p c)) :
    ∃ y : L.Space, L.loc y = Y ∧ L.Dst x y = dist (L.loc x) Y := by
  obtain ⟨t,ht,cy⟩ := h.sector
  have toT (z : Fin L.n → ℝ) (hz : InFace (a,b,c) z) : InFace t z :=
    hz.move (fun i hi => (cy.has i).mpr (hz.support hi))
  rw [← face_image L.p a b c] at m
  obtain ⟨z,hz,rfl⟩ := m
  let y : L.Space := ⟨z,t,ht,toT z hz⟩
  exact ⟨y,rfl,L.conn.common (x := x) (y := y) ht (toT _ h.inside) (toT z hz) L.p⟩

theorem across (h : AtFace L x a b c) (sup : Supported W Y)
    (k : Blocks (L.p a) (L.p b) (L.loc x) Y) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ d, AtFace M (f.send x) (f.index b) (f.index a) d := by
  obtain ⟨M,f,d,sec⟩ := L.beyond h.sector sup k.2
  obtain ⟨r,l,u,e⟩ := h.segment k.1
  refine ⟨M,f,d,sec,?_⟩
  change InFace _ (spread f.index x.val)
  rw [e,seam,spread_blend]
  apply (show InFace (f.index a,f.index b,f.index b) (seam (f.index a) (f.index b) r)
    from base_in l u).move
  intro i hi
  have t : i = f.index a ∨ i = f.index b ∨ i = f.index b :=
    InFace.support (base_in l u : InFace (f.index a,f.index b,f.index b)
      (seam (f.index a) (f.index b) r)) hi
  change i = f.index b ∨ i = f.index a ∨ i = d
  tauto

end AtFace

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}

def Advances (L : Sheet W) (x : L.Space) (Y : Plane) :=
  ∃ M : Sheet W, ∃ f : Extension L M, ∃ y : M.Space, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    M.loc y = interp (L.loc x) Y t ∧ M.Dst (f.send x) y = dist (L.loc x) (M.loc y)

theorem Advances.pull (f : Extension L M) (h : Advances M (f.send x) Y) : Advances L x Y := by
  obtain ⟨N,g,y,t,ht,h1,e,l⟩ := h
  exact ⟨N,f.thenExt g,y,t,ht,h1,by rwa [f.place] at e,by rw [f.then_send,l,f.place]⟩

theorem AtFace.advances (h : AtFace L x a b c) (k : Enters (L.p a) (L.p b) (L.p c) (L.loc x) Y) :
    Advances L x Y := by
  obtain ⟨t,ht,h1,v⟩ := k
  obtain ⟨y,e,w⟩ := h.through v
  exact ⟨L,Extension.refl L,y,t,ht,h1,e,by rw [Extension.refl_send,w,e]⟩

theorem AtFace.blocked (h : AtFace L x a b c) (denied : ¬ Advances L x Y) :
    Blocks (L.p a) (L.p b) (L.loc x) Y ∨ Blocks (L.p b) (L.p c) (L.loc x) Y ∨
    Blocks (L.p c) (L.p a) (L.loc x) Y := by
  by_contra! no
  exact denied (h.advances (enters_of_clear h.empty.pos h.hull no.1 no.2.1 no.2.2))

theorem AtFace.pass (sup : Supported W Y) (h : AtFace L x a b c)
    (k : Blocks (L.p a) (L.p b) (L.loc x) Y) : Advances L x Y := by
  suffices aux : ∀ n : ℕ, ∀ (L : Sheet W) (x : L.Space) (a b c : Fin L.n),
      AtFace L x a b c → Blocks (L.p a) (L.p b) (L.loc x) Y →
      exitCount W (L.loc x) Y (L.p a) (L.p b) = n → Advances L x Y from
    aux _ L x a b c h k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S z i j l face block eq
    obtain ⟨U,f,d,u⟩ := face.across sup block
    have old : Blocks (U.p (f.index i)) (U.p (f.index j)) (U.loc (f.send z)) Y := by
      rwa [f.loc,f.loc,f.place]
    have ec : exitCount W (U.loc (f.send z)) Y (U.p (f.index i)) (U.p (f.index j)) = n := by
      rwa [f.loc,f.loc,f.place]
    apply Advances.pull f
    by_contra no
    have other := (u.blocked no).resolve_left (fun v => by
      have neg := v.2
      rw [turn_swap] at neg
      linarith only [neg,old.2])
    rcases smaller_exit u.empty old.2 old.1 other with ⟨e,lt,rank⟩|⟨e,lt,rank⟩
    · exact no (ih _ (rank.trans_eq ec) _ _ _ _ _ u.rotate ⟨e,lt⟩ rfl)
    exact no (ih _ (rank.trans_eq ec) _ _ _ _ _ u.rotate.rotate ⟨e,lt⟩ rfl)

theorem Sheet.advance (L : Sheet W) (x : L.Space) (sup : Supported W Y) :
    Advances L x Y := by
  obtain ⟨a,b,c,h⟩ := L.some_face x
  by_contra no
  rcases h.blocked no with e|e|e
  · exact no (h.pass sup e)
  · exact no (h.rotate.pass sup e)
  · exact no (h.rotate.rotate.pass sup e)

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}

/-! A straight segment lifts through finitely many faces.

Across all possible extensions there are only finitely many triples
of developed sites. For each triple encountered along the segment,
take the furthest point of its closed triangle on the segment. The
largest of these parameters is attained and is itself reachable. -/

theorem hull_compact (A B D : Plane) : IsCompact (hull3 A B D) := by
  let f := fun t : ℝ × ℝ => mix3 A B D t.1 t.2
  have hc : Continuous f := by unfold f mix3;fun_prop
  have eq : hull3 A B D = f '' delta := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,hxy,rfl⟩
      exact ⟨(x,y),⟨hx,hy,hxy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy,hxy⟩,rfl⟩
      exact ⟨x,y,hx,hy,hxy,rfl⟩
  rw [eq]
  exact delta_compact.image hc

theorem ordered_distance (X Y : Plane) {s t : ℝ} (l : 0 ≤ s) (r : s ≤ t) :
    dist X (interp X Y s) + dist (interp X Y s) (interp X Y t) = dist X (interp X Y t) := by
  have d (r : ℝ) (hr : 0 ≤ r) : dist X (interp X Y r) = r * dist X Y := by
    simpa only [interp_zero,zero_sub,abs_neg,abs_of_nonneg hr] using interp_dist X Y 0 r
  rw [d _ l,d _ (l.trans r),interp_dist,abs_of_nonpos (sub_nonpos.mpr r)]
  ring

def Reach (L : Sheet W) (x : L.Space) (Y : Plane) (t : ℝ) :=
  t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ M : Sheet W, ∃ f : Extension L M, ∃ z : M.Space,
    M.loc z = interp (L.loc x) Y t ∧ M.Dst (f.send x) z ≤ dist (L.loc x) (M.loc z)

theorem Reach.zero (L : Sheet W) (x : L.Space) (Y : Plane) : Reach L x Y 0 :=
  ⟨⟨le_rfl,zero_le_one⟩,L,.refl L,x,(interp_zero ..).symm,by
    rw [Extension.refl_send,dist_self];exact ((L.conn.weight _).self _).le⟩

def Seen (L : Sheet W) (x : L.Space) (Y : Plane) (u : ↥W × ↥W × ↥W) :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ M : Sheet W, ∃ f : Extension L M, ∃ z : M.Space,
    M.loc z = interp (L.loc x) Y t ∧ M.Dst (f.send x) z ≤ dist (L.loc x) (M.loc z) ∧
    ∃ a b c, AtFace M z a b c ∧ M.p a = u.1.val ∧ M.p b = u.2.1.val ∧ M.p c = u.2.2.val

def timesIn (L : Sheet W) (x : L.Space) (Y : Plane) (u : ↥W × ↥W × ↥W) :=
  Set.Icc (0:ℝ) 1 ∩ (interp (L.loc x) Y ⁻¹' hull3 u.1.val u.2.1.val u.2.2.val)

theorem Reach.seen (h : Reach L x Y s) :
    ∃ u : {u // Seen L x Y u}, s ∈ timesIn L x Y u.val := by
  obtain ⟨hs,M,f,z,e,l⟩ := h
  obtain ⟨a,b,c,k⟩ := M.some_face z
  let t : ↥W × ↥W × ↥W := (⟨_,M.site a⟩,⟨_,M.site b⟩,⟨_,M.site c⟩)
  have ht : Seen L x Y t := ⟨s,hs,M,f,z,e,l,a,b,c,k,rfl,rfl,rfl⟩
  exact ⟨⟨t,ht⟩,hs,show interp (L.loc x) Y s ∈ hull3 (M.p a) (M.p b) (M.p c) from e ▸ k.hull⟩

theorem Reach.maximum (L : Sheet W) (x : L.Space) (Y : Plane) :
    ∃ s, Reach L x Y s ∧ ∀ t, Reach L x Y t → t ≤ s := by
  let I := {u // Seen L x Y u}
  let K := fun u : I => timesIn L x Y u.val
  have compact (u : I) : IsCompact (K u) :=
    isCompact_Icc.inter_right ((hull_compact _ _ _).isClosed.preimage
      (show Continuous (interp (L.loc x) Y) by unfold interp;fun_prop))
  obtain ⟨i,hi⟩ := (Reach.zero L x Y).seen
  obtain ⟨u,t,ht,hm⟩ := finite_maximum K (fun _ t => t) compact
    (fun _ => continuous_id) ⟨i,0,hi⟩
  refine ⟨t,?_,?_⟩
  · obtain ⟨s,hs,M,f,z,e,l,a,b,c,v,ea,eb,ec⟩ := u.property
    have old : s ∈ K u := by
      refine ⟨hs,?_⟩
      change interp (L.loc x) Y s ∈ hull3 _ _ _
      rw [← ea,← eb,← ec,← e]
      exact v.hull
    have le : s ≤ t := hm u s old
    have inside : interp (L.loc x) Y t ∈ hull3 (M.p a) (M.p b) (M.p c) := by
      rw [ea,eb,ec]
      exact ht.2
    obtain ⟨w,ew,hw⟩ := v.through inside
    refine ⟨ht.1,M,f,w,ew,?_⟩
    apply (M.conn.triangle M.p (f.send x) z w).trans
    apply (add_le_add l hw.le).trans
    rw [e,ew,ordered_distance _ _ hs.1 le]
  · intro r hr
    obtain ⟨j,hj⟩ := hr.seen
    exact hm j r hj

theorem Reach.advance (h : Reach L x Y s) (sup : Supported W Y) (lt : s < 1) :
    ∃ t, Reach L x Y t ∧ s < t := by
  obtain ⟨hs,M,f,z,e,l⟩ := h
  obtain ⟨N,g,y,r,hr,hr',k,d⟩ := M.advance z sup
  let t := s + (1-s) * r
  have le : s < t := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr lt) hr)
  have b : t ≤ 1 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr lt.le)]
  have he : N.loc y = interp (L.loc x) Y t := by
    rw [k,e];unfold t interp;module
  refine ⟨t,⟨⟨hs.1.trans le.le,b⟩,N,f.thenExt g,y,he,?_⟩,le⟩
  rw [Extension.then_send]
  apply (N.conn.triangle _ _ (g.send z) _).trans
  apply (add_le_add ((g.short _ _).trans l) d.le).trans
  rw [e,he,ordered_distance _ _ hs.1 le.le]

theorem Sheet.travel (L : Sheet W) (x : L.Space) (sup : Supported W Y) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ y : M.Space, M.loc y = Y ∧
      M.Dst (f.send x) y ≤ dist (L.loc x) Y := by
  obtain ⟨s,h,hm⟩ := Reach.maximum L x Y
  have eq : s = 1 := by
    apply le_antisymm h.1.2
    by_contra! e
    obtain ⟨t,ht,lt⟩ := h.advance sup e
    exact (not_le_of_gt lt) (hm _ ht)
  subst s
  obtain ⟨_,M,f,y,e,l⟩ := h
  rw [interp_one] at e
  exact ⟨M,f,y,e,by rwa [e] at l⟩

end GilbertPollak.Surface
end


noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}

/-! Lift the stems of a rooted network. At a fork, grow the sheet
for the first branch and then the second. The first lifted network
is carried into the enlarged sheet by a nonexpansive map. -/

variable {S U : Finset Plane} {l k : ℝ}

def Carries (L : Sheet W) (x : L.Space) (S : Finset Plane) (l : ℝ) :=
  ∃ Q : Finset L.Space, ∃ t, t ≤ l ∧ Net L.Dst Q t ∧ x ∈ Q ∧
    ∀ A ∈ S, ∃ y ∈ Q, L.loc y = A

theorem Carries.leaf (L : Sheet W) (x : L.Space) : Carries L x {L.loc x} 0 := by
  refine ⟨{x},0,le_rfl,.point x,mem_singleton_self _,?_⟩
  intro A h
  exact ⟨x,mem_singleton_self _,(mem_singleton.mp h).symm⟩

theorem Carries.stem (h : Carries L y S l) (d : L.Dst x y ≤ k) :
    Carries L x S (k+l) := by
  obtain ⟨Q,t,ht,N,m,hq⟩ := h
  refine ⟨{x,y} ∪ Q,_,add_le_add d ht,(Net.edge x y).join N (by simp) m,
    mem_union_left _ (mem_insert_self _ _),?_⟩
  intro A ha
  obtain ⟨z,hz,e⟩ := hq A ha
  exact ⟨_,mem_union_right _ hz,e⟩

theorem Carries.fork (h : Carries L x S l) (m : Carries L x U k) :
    Carries L x (S ∪ U) (l+k) := by
  obtain ⟨Q,t,ht,N,v,hq⟩ := h
  obtain ⟨B,r,hr,D,w,hb⟩ := m
  refine ⟨Q ∪ B,_,add_le_add ht hr,N.join D v w,mem_union_left _ v,?_⟩
  intro A ha
  rcases mem_union.mp ha with a|a
  · obtain ⟨z,hz,e⟩ := hq A a
    exact ⟨_,mem_union_left _ hz,e⟩
  obtain ⟨z,hz,e⟩ := hb A a
  exact ⟨_,mem_union_right _ hz,e⟩

theorem Carries.extend (h : Carries L x S l) (f : Extension L M) :
    Carries M (f.send x) S l := by
  obtain ⟨Q,t,ht,N,v,hq⟩ := h
  obtain ⟨r,hr,M'⟩ := N.map_le (e := M.Dst) f.send (fun x _ y _ => f.short x y)
  refine ⟨_,r,hr.trans ht,M',mem_image_of_mem _ v,?_⟩
  intro A ha
  obtain ⟨z,hz,e⟩ := hq _ ha
  exact ⟨_,mem_image_of_mem _ hz,(f.place _).trans e⟩

theorem lift_rooted (h : Padding P W R) (N : Rooted dist A S l)
    (b : ‖A‖ + l ≤ R) (L : Sheet W) (x : L.Space) (e : L.loc x = A) :
    ∃ M : Sheet W, ∃ f : Extension L M, Carries M (f.send x) S l := by
  induction N generalizing L with
  | leaf A =>
    refine ⟨L,Extension.refl L,?_⟩
    rw [Extension.refl_send,← e]
    exact .leaf L x
  | @stem A B U t N ih =>
    have nn := N.nn (fun _ _ => dist_nonneg)
    have nl : ‖B‖ + t ≤ R := by
      have u := dist_triangle B A 0
      rw [dist_zero_right,dist_zero_right,dist_comm B A] at u
      linarith only [u,b]
    obtain ⟨M,f,y,ey,d⟩ := L.travel x (h.surround B (by linarith only [nl,nn]))
    obtain ⟨D,g,sub⟩ := ih nl M y ey
    rw [e] at d
    refine ⟨D,f.thenExt g,?_⟩
    rw [Extension.then_send]
    exact sub.stem ((g.short _ _).trans d)
  | @fork A U V t r N M ih ik =>
    have nt := N.nn (fun _ _ => dist_nonneg)
    have nr := M.nn (fun _ _ => dist_nonneg)
    obtain ⟨D,f,left⟩ := ih (by linarith only [b,nr]) L x e
    obtain ⟨E,g,right⟩ := ik (by linarith only [b,nt]) D (f.send x) ((f.place x).trans e)
    refine ⟨E,f.thenExt g,?_⟩
    rw [Extension.then_send]
    exact (left.extend g).fork right

theorem lift_plane_net {Q : Finset Plane} (N : Net dist Q l) (ha : A ∈ P) (sub : P ⊆ Q) :
    ∃ (R : ℝ) (W : Finset Plane), Padding P W R ∧ (∀ X ∈ P, ‖X‖ ≤ R) ∧
      ∃ (L : Sheet W) (x : L.Space), Carries L x P l := by
  let R := ‖A‖ + l
  have nn := N.nonneg fun _ _ => dist_nonneg
  have bounded (X : Plane) (hx : X ∈ P) : ‖X‖ ≤ R := by
    have d := N.diameter _ (sub ha) _ (sub hx)
    have k := dist_triangle X A 0
    rw [dist_zero_right,dist_zero_right,dist_comm X A] at k
    unfold R
    linarith only [d,k]
  obtain ⟨W,h⟩ := padding P (show 0 ≤ R by unfold R;positivity)
  obtain ⟨B,D,tri⟩ := h.initial _ ha (bounded _ ha)
  obtain ⟨L,x,e⟩ := Sheet.start tri
  have root := N.rooted dist_comm (sub ha)
  obtain ⟨k,le,G⟩ := root.trim (fun _ _ => dist_nonneg) ⟨A,ha⟩ sub
  obtain ⟨M,f,U,t,lt,K,atX,cover⟩ :=
    lift_rooted h G (show ‖A‖ + k ≤ R from add_le_add le_rfl le) L x e
  exact ⟨R,W,h,bounded,M,f.send x,U,t,lt.trans le,K,atX,cover⟩

end GilbertPollak.Surface
end


noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}

variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}

/-! Returning to the plane. Every vertex label, marked or unmarked,
maps into the terminal set. For the remote auxiliary sites use the
same arbitrary terminal. The map is nonexpansive, so its pullback of
the terminal bottleneck metric is dominated by that of the sheet. -/

theorem terminal_span_le {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (h : Weights d) {S : Finset V} (hs : S.Nonempty)
    (f : V → Plane) (into : ∀ i, f i ∈ P) (onto : ∀ X ∈ P, ∃ i ∈ S, f i = X)
    (lip : ∀ i j, dist (f i) (f j) ≤ d i j) :
    span dist P ≤ marked d S := by
  let g : V → ↥P := fun i => ⟨f i,into i⟩
  let b := fun i j : ↥P => dist i.val j.val
  have B : Weights b := ⟨fun _ _ => dist_nonneg,fun _ => dist_self _,fun _ _ => dist_comm _ _⟩
  have eq : S.image g = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,e⟩ := onto _ x.property
    exact mem_image.mpr ⟨_,hi,Subtype.ext e⟩
  have hn : (univ : Finset ↥P).Nonempty := eq ▸ hs.image g
  have h1 := B.marked_map h g lip hs
  rw [eq,B.full hn] at h1
  have h2 := span_map (d := b) (e := dist) (Subtype.val : ↥P → Plane) hn
    (fun _ _ => dist_nonneg) (fun _ _ _ _ => le_rfl)
  rw [show univ.image (Subtype.val : ↥P → Plane) = P by ext x;simp] at h2
  exact h2.trans h1

theorem Carries.bound {l : ℝ} (k : Carries L x P l) (h : Padding P W R)
    (ha : A ∈ P) (bound : ∀ Y ∈ P, ‖Y‖ ≤ R) : ratio * span dist P ≤ l := by
  obtain ⟨Q,t,le,N,_,cover⟩ := k
  let S := univ.filter (fun i => L.atLabel i ∈ Q ∧ L.p i ∈ P)
  let f := fun i => sendHome P A (L.p i)
  have into (i : Fin L.n) : f i ∈ P := by
    by_cases hi : L.p i ∈ P
    · simp [f,sendHome,hi]
    · simpa [f,sendHome,hi] using ha
  have onto (Y : Plane) (hy : Y ∈ P) : ∃ i ∈ S, f i = Y := by
    obtain ⟨z,hz,e⟩ := cover Y hy
    obtain ⟨i,ei⟩ := L.vertex_of_site z (e.symm ▸ h.sites hy)
    subst z
    rw [L.label_loc] at e
    subst Y
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hz,hy⟩,ite_eq_left hy⟩
  have hs : S.Nonempty := by
    obtain ⟨i,hi,_⟩ := onto _ ha
    exact ⟨_,hi⟩
  have lip (i j : Fin L.n) : dist (f i) (f j) ≤ distances L.conn L.p i j :=
    (h.lip ha bound (L.site i) (L.site j)).trans (L.conn.develop _ _ _)
  have u := terminal_span_le (L.conn.dist_weights L.p) hs f into onto lip
  have m := L.mesh.all_marks L.conn (fun t ht => (L.positive t ht).le) S hs
  apply (mul_le_mul_of_nonneg_left u ratio_pos.le).trans
  refine m.trans ((N.steiner_le (L.conn.weight L.p).nn ?_).trans le)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hi).2.1

theorem all_plane_networks {Q : Finset Plane} {l : ℝ} (hp : P.Nonempty)
    (sub : P ⊆ Q) (N : Net dist Q l) : ratio * span dist P ≤ l := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨_,_,h,b,L,x,k⟩ := lift_plane_net N ha sub
  exact k.bound h ha b

end GilbertPollak.Surface
end

/-!
## Gilbert–Pollak theorem

The general lower bound follows from the marked polygon theorem and
the finite network lifting construction. The matching upper bound
is attained by the three vertices of an equilateral triangle.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

/-- The sharp Euclidean inequality, allowing any number of extra sites. -/
theorem gilbert_pollak (P : Finset Plane) (hp : P.Nonempty) :
    (Real.sqrt 3 / 2) * span dist P ≤ steiner dist P :=
  le_steiner hp fun _ _ sub N => Surface.all_plane_networks hp sub N

theorem plane_inequality : PlaneInequality :=
  fun P h => gilbert_pollak P (card_pos.mp (by omega))

/-- The inequality with costs defined by sums over finite simple trees. -/
theorem gilbert_pollak_graph (P : Finset Plane) (h : P.Nonempty) :
    (Real.sqrt 3 / 2) * graphSpan P ≤ graphSteiner P := by
  rw [graphSpan_eq h,graphSteiner_eq h]
  exact gilbert_pollak P h

/-- The Euclidean Steiner ratio in the plane. -/
theorem steiner_ratio : euclideanSteinerRatio = Real.sqrt 3 / 2 :=
  ratio_iff.mpr plane_inequality

/-- The Gilbert–Pollak equality with the infimum over ordinary finite
tree costs on terminal sets and their finite supersets. -/
theorem gilbert_pollak_ratio : graphRatio = Real.sqrt 3 / 2 :=
  graphRatio_eq.trans steiner_ratio

end GilbertPollak
end
