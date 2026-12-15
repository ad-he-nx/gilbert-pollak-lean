module

public import GilbertPollak.Flips

@[expose] public section

/-!
## Edgewise form of the plane-to-disk problem

Keep a finite list of the directed stems of the trivalent minimizer.
A geometric filling only needs to carry these individual segments.
The proof below assembles the lifted network and transfers its cost.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
variable {r z : Plane} {A : Finset Plane} {E : Finset (Plane × Plane)}

inductive Traced : Plane → Finset Plane → Plane → Finset (Plane × Plane) → Prop where
  | tip (r y : Plane) (hr : r ≠ y) : Traced r {y} y {(r,y)}
  | split {r A z u v E F} (p : Partition A) (hr : r ≠ z)
      (cost : rootedCost A r = p.price r z)
      (left : Traced z p.left u E) (right : Traced z p.right v F)
      (angle : ⟪unit z u,unit z v⟫ = -(1/2 : ℝ)) :
      Traced r A z (insert (r,z) (E ∪ F))

theorem Full.trace (H : Full r A z) : ∃ E, Traced r A z E := by
  induction H with
  | tip r y hr => exact ⟨_,.tip r y hr⟩
  | split p hr cost _ _ angle hl hk =>
    obtain ⟨E,left⟩ := hl
    obtain ⟨F,right⟩ := hk
    exact ⟨_,.split p hr cost left right angle⟩

theorem Traced.realize {X : Type*} [DecidableEq X] (H : Traced r A z E)
    (d : X → X → ℝ) (f : Plane → X) (exact_edge : ∀ e ∈ E, d (f e.1) (f e.2) = dist e.1 e.2) :
    Rooted d (f r) (A.image f) (rootedCost A r) := by
  induction H with
  | tip r y hr =>
    have e : d (f r) (f y) = dist r y := exact_edge (r,y) (by simp)
    rw [image_singleton,rooted_singleton,← e]
    simpa using Rooted.stem (f r) (Rooted.leaf (d := d) (f y))
  | @split r A z u v E F p hr cost _ _ angle left right =>
    have e : d (f r) (f z) = dist r z := exact_edge (r,z) (mem_insert_self _ _)
    have l := left (fun i hi => exact_edge _ (mem_insert_of_mem (mem_union_left _ hi)))
    have k := right (fun i hi => exact_edge _ (mem_insert_of_mem (mem_union_right _ hi)))
    have h := Rooted.stem (f r) (l.fork k)
    rw [← image_union,p.cover,e,← add_assoc,← show rootedCost A r =
      dist r z + rootedCost p.left z + rootedCost p.right z from cost] at h
    exact h

namespace Surface
namespace Layouts

/-- A sufficient filling condition. The developments of the
labels and stem endpoints agree with the plane up to translation.
Each stem traverses faces with the prescribed Euclidean length. -/
def Filling (L : Layouts) : Prop :=
  ∀ (P : Finset Plane) (r z : Plane) (E : Finset (Plane × Plane)), 5 ≤ P.card →
    r ∈ P → Traced r (P.erase r) z E →
    ∃ (n : ℕ) (T : Finset (Face (Fin n))) (C : Complex T) (p q : Fin n → Plane)
      (o : Plane) (f : Plane → Point T), p ∈ (L.family n).allowed T ∧ univ.image q = P ∧
      (∀ j, p j = q j - o) ∧ (∀ j, f (q j) = vertex C j) ∧
      ∀ e ∈ E, dev p (f e.1).val = e.1 - o ∧ dev p (f e.2).val = e.2 - o ∧
        Walk p T (f e.1) (f e.2) (dist e.1 e.2)

theorem lift {L : Layouts} (fill : L.Filling) : PlaneLift L.family := by
  intro P bad
  obtain ⟨r,hr⟩ := bad.ne
  obtain ⟨z,H⟩ := bad.full hr
  obtain ⟨E,W⟩ := H.trace
  obtain ⟨n,T,C,p,q,o,f,ok,hq,devq,verts,legs⟩ := fill P r z E bad.at_least_five hr W
  have shift (x y : Plane) : dist (x-o) (y-o) = dist x y := by
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
  refine ⟨n,T,C,p,q,ok,hq,?_,?_⟩
  · intro i j
    have h := C.develop p i j
    rwa [devq,devq,shift] at h
  · have R := W.realize (intrinsic p) f (by
      intro e he
      obtain ⟨l,k,g⟩ := legs e he
      apply le_antisymm g.cost
      have hh := C.short p (f e.1) (f e.2)
      rwa [l,k,shift] at hh)
    rw [rootedCost,insert_erase hr] at R
    obtain ⟨Q,h1,h2,N⟩ := R.net
    refine ⟨Q,?_,N⟩
    intro i
    rw [← verts]
    by_cases h : q i = r
    · rwa [h]
    · have hp : q i ∈ P := hq ▸ mem_image_of_mem q (mem_univ i)
      exact h2 (mem_image_of_mem f (mem_erase.mpr ⟨h,hp⟩))

end Layouts
end Surface
end GilbertPollak
end

/-!
## Choosing the longest side of a flat triangle
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {t : Face V} {p : V → Plane} {a b c : V}

omit [DecidableEq V] [Fintype V] in
theorem Cyclic.next (h : Cyclic t a b c) : Cyclic t b c a := by
  unfold Cyclic at *
  tauto

theorem on_segment {A B C : Plane} (ne : A ≠ B) (zero : turn A B C = 0)
    (bc : dist B C ≤ dist A B) (ca : dist C A ≤ dist A B) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ C = interp A B t := by
  obtain ⟨t,rfl⟩ := on_line ne zero
  have e := interp_dist A B 1 t
  have f := interp_dist A B t 0
  rw [interp_one] at e
  rw [interp_zero,sub_zero] at f
  have h : |1-t| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (dist_pos.mpr ne)
    rw [one_mul,← e]
    exact bc
  have k : |t| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (dist_pos.mpr ne)
    rw [one_mul,← f]
    exact ca
  exact ⟨t,by linarith [(abs_le.mp h).2], (abs_le.mp k).2,rfl⟩

def ZeroSide (T : Finset (Face V)) (p : V → Plane) :=
  ∃ t ∈ T, ∃ a b c, Cyclic t a b c ∧ p a = p b

def Exposed (T : Finset (Face V)) (t : Face V) (a b : V) :=
  ∀ u ∈ T, Has u a → Has u b → u = t

def LongBoundary (T : Finset (Face V)) (p : V → Plane) :=
  ∃ t ∈ T, ∃ a b c, Cyclic t a b c ∧ Exposed T t a b ∧ p a ≠ p b ∧
    ∃ s, 0 < s ∧ s < 1 ∧ p c = interp (p a) (p b) s

omit [DecidableEq V] in
theorem flat_longest (flat : ∃ t ∈ T, area p t = 0) :
    ∃ t ∈ T, ∃ a b c, Cyclic t a b c ∧ area p t = 0 ∧
      ∀ u ∈ T, ∀ i j k, Cyclic u i j k → area p u = 0 → dist (p i) (p j) ≤ dist (p a) (p b) := by
  let A := univ.filter (fun v : Face V => ∃ t ∈ T, Cyclic t v.1 v.2.1 v.2.2 ∧ area p t = 0)
  obtain ⟨t,ht,he⟩ := flat
  have hn : A.Nonempty :=
    ⟨t,mem_filter.mpr ⟨mem_univ _,t,ht,.inl rfl,he⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image A (fun v => dist (p v.1) (p v.2.1)) hn
  obtain ⟨u,hu,cy,eq⟩ := (mem_filter.mp hv).2
  exact ⟨u,hu,_,_,_,cy,eq,fun w hw i j k h e =>
    hm (i,j,k) (mem_filter.mpr ⟨mem_univ _,w,hw,h,e⟩)⟩

namespace Layouts
variable {n : ℕ} {L : Layouts} {I : Pattern (Fin n)}

/-- This input concerns only the indices. Every interior diagonal
can be exchanged, with no change to the other faces. -/
def Exchanges (L : Layouts) : Prop :=
  ∀ n T, Complex T → L.use n T → ∀ t ∈ T, ∀ a b c, Cyclic t a b c →
    ¬ Exposed T t a b → ∃ U S d, Complex U ∧ L.use n U ∧ Quad S a b c d ∧
      CutPair T S a b c d ∧ CutPair U S c d b a

theorem obstruction_type (ex : L.Exchanges) {p : Fin n → Plane}
    (ok : p ∈ (L.family n).allowed I.faces) (st : L.Stuck I p)
    (flat : ∃ t ∈ I.faces, area p t = 0) :
    ZeroSide I.faces p ∨ LongBoundary I.faces p := by
  by_cases zero : ZeroSide I.faces p
  · exact .inl zero
  obtain ⟨t,ht,a,b,c,cy,eq,hm⟩ := flat_longest flat
  have ne : p a ≠ p b := fun h => zero ⟨_,ht,_,_,_,cy,h⟩
  obtain ⟨s,hs,hs',hc⟩ := on_segment ne ((cy.area_eq p).symm.trans eq)
    (hm _ ht _ _ _ cy.next eq) (hm _ ht _ _ _ cy.next.next eq)
  have s0 : 0 < s := lt_of_le_of_ne hs fun e =>
    zero ⟨_,ht,_,_,_,cy.next.next,by rw [hc,← e,interp_zero]⟩
  have s1 : s < 1 := lt_of_le_of_ne hs' fun e =>
    zero ⟨_,ht,_,_,_,cy.next,by rw [hc,e,interp_one]⟩
  refine .inr ⟨t,ht,a,b,c,cy,?_,ne,s,s0,s1,hc⟩
  by_contra hide
  obtain ⟨U,S,d,D,hu,Q,old,new⟩ := ex n _ I.connected ok.1 _ ht a b c cy hide
  apply st _ D hu
  refine ⟨S,_,_,_,_,s,Q,old,new,ne,hc,s0,s1,?_⟩
  intro hd
  obtain ⟨v,w,_,_,_,e,_,wcy⟩ := old
  have hw : w ∈ I.faces := by rw [e];simp
  have he : area p w = 0 := (wcy.area_eq p).trans hd
  have ad := hm _ hw _ _ _ wcy.next he
  have db := hm _ hw _ _ _ wcy.next.next he
  rw [dist_comm] at ad db
  exact on_segment ne (by rw [turn_swap,hd,neg_zero]) db ad

end Layouts
end GilbertPollak.Surface
end

/-!
## An alternative reduction using a fixed family of layouts

This section records a conditional route via `Filling`. The final
proof uses `Surface.marked_polygon` and transfers arbitrary networks
by allowing several vertex labels to develop to the same point.
The transfer works without a `Filling` assumption.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
namespace Surface.Layouts

/-- Only boundary splits and zero-length side reductions remain
after the diagonal exchanges. -/
def Splits (L : Layouts) : Prop :=
  ∀ n, ∀ T : Finset (Face (Fin n)), ∀ (C : Complex T) p, p ∈ (L.family n).allowed T →
    (ZeroSide T p ∨ LongBoundary T p) → Assembly L n (intrinsic p) (vertex C)

theorem collapse_of_splits {L : Layouts} (ex : L.Exchanges) (splits : L.Splits) :
    L.Collapse := by
  intro n I p ok stuck flat
  exact splits n _ I.connected p ok (obstruction_type ex ok stuck flat)

/-- The general marked bound subject to the geometric disk operations. -/
theorem disk_bound {L : Layouts} (ex : L.Exchanges) (splits : L.Splits)
    (corners : L.Corners) {n : ℕ} {T : Finset (Face (Fin n))} (C : Complex T)
    {p : Fin n → Plane} (ok : p ∈ (L.family n).allowed T) :
    AllMarks (intrinsic p) (vertex C) :=
  marked (collapse_of_splits ex splits) corners C ok

end Surface.Layouts

/-- Reduction of the arbitrary finite planar inequality to geometric
constructions for a fixed combinatorial family. -/
theorem plane_of_layouts {L : Surface.Layouts} (ex : L.Exchanges) (splits : L.Splits)
    (corners : L.Corners) (fill : L.Filling) : PlaneInequality := by
  by_contra h
  obtain ⟨P,bad⟩ := least_failure h
  obtain ⟨n,T,C,p,q,ok,e,short,Q,contains,N⟩ := Surface.Layouts.lift fill P bad
  have hn : (univ : Finset (Fin n)).Nonempty :=
    image_nonempty.mp (e.symm ▸ bad.ne : (univ.image q).Nonempty)
  have he := develop_bound (Surface.vertex C) hn (C.weight p) q short Q _ N contains
    (Surface.Layouts.disk_bound ex splits corners C ok _ hn)
  rw [e] at he
  exact (not_le_of_gt bad.fails) he

/-- Conditional numerical statement of the Gilbert–Pollak theorem. -/
theorem ratio_of_layouts {L : Surface.Layouts} (ex : L.Exchanges) (splits : L.Splits)
    (corners : L.Corners) (fill : L.Filling) :
    euclideanSteinerRatio = Real.sqrt 3 / 2 :=
  ratio_iff.mpr (plane_of_layouts ex splits corners fill)

end GilbertPollak
end

/-!
## A lower estimate with no disk hypotheses

A doubled traversal can save the distance between any two
terminals. The resulting finite-cardinality estimate applies to all
pseudometric spaces and arbitrary numbers of auxiliary vertices.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {r : X} {S A B P : Finset X} {k l : ℝ}

def Route (r : X) (A : Finset X) (l : ℝ) :=
  A.Nonempty ∧ ∀ x ∈ A, ∃ a ∈ A, dist r a + span dist A + dist r x ≤ 2*l

theorem Route.append (h : Route r A l) (g : Route r B k) (x : X) (hx : x ∈ B) :
    ∃ a ∈ A ∪ B, dist r a + span dist (A ∪ B) + dist r x ≤ 2*(l+k) := by
  obtain ⟨w,hw⟩ := h.1
  obtain ⟨a,ha,he⟩ := h.2 w hw
  obtain ⟨b,hb,hf⟩ := g.2 x hx
  have join := span_join (d := dist) (fun _ _ => dist_nonneg) hw (mem_insert_self w B)
  rw [union_insert,insert_eq_of_mem (mem_union_left B hw)] at join
  have hi := span_insert_le (d := dist) (fun _ _ => dist_nonneg) hb w
  refine ⟨a,mem_union_left _ ha,?_⟩
  linarith only [he,hf,join,hi,dist_triangle w r b,dist_comm w r]

theorem Rooted.route (N : Rooted dist r A l) : Route r A l := by
  induction N with
  | leaf a =>
    refine ⟨singleton_nonempty _,fun x hx => ⟨a,mem_singleton_self _,?_⟩⟩
    rw [mem_singleton.mp hx,dist_self,span_singleton (fun _ _ => dist_nonneg)]
    norm_num
  | @stem r u P k h ih =>
    refine ⟨ih.1,?_⟩
    intro x hx
    obtain ⟨a,ha,he⟩ := ih.2 x hx
    exact ⟨a,ha,by linarith only [he,dist_triangle r u a,dist_triangle r u x]⟩
  | @fork r A B l k n m ia ib =>
    refine ⟨ia.1.mono subset_union_left,?_⟩
    intro x hx
    rcases mem_union.mp hx with ha|hb
    · rw [union_comm,add_comm l k]
      exact ib.append ia x ha
    · exact ia.append ib x hb

theorem endpoint_bound {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    span dist P + dist x y ≤ 2 * steiner dist P := by
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_steiner ⟨x,hx⟩
  intro Q l incl N
  obtain ⟨k,hk,M⟩ := (N.rooted dist_comm (incl hx)).trim (fun _ _ => dist_nonneg) ⟨x,hx⟩ incl
  obtain ⟨a,_,he⟩ := M.route.2 y hy
  linarith only [he,hk,dist_nonneg (x := x) (y := a)]

theorem cardinal_lower (hp : P.Nonempty) :
    (P.card : ℝ) * span dist P ≤ 2 * ((P.card:ℝ)-1) * steiner dist P := by
  have he : span dist P ≤ (2 * steiner dist P - span dist P) * ((P.card:ℝ)-1) :=
    span_diameter hp (fun _ _ => dist_nonneg) (fun _ hx _ hy _ => by
      linarith only [endpoint_bound hx hy])
  linarith only [he]

theorem ratio_lower : 1 / 2 ≤ euclideanSteinerRatio := by
  obtain ⟨P,hP,_,_⟩ := sharp_example
  refine le_csInf ⟨_,P,by omega,rfl⟩ ?_
  rintro _ ⟨Q,hQ,rfl⟩
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < Q.card)
  apply (le_div_iff₀ (span_pos hQ)).mpr
  linarith only [endpoint_bound hx hx,dist_self x]

theorem ratio_bounds :
    1 / 2 ≤ euclideanSteinerRatio ∧ euclideanSteinerRatio ≤ Real.sqrt 3 / 2 :=
  ⟨ratio_lower,ratio_upper⟩

end GilbertPollak
end

/-!
## Comparison with finite simple graphs

The weight of a graph is the sum over its undirected edges, counting
each edge exactly once. Extracting a spanning tree also handles repeated
edges and loops in an inductive network.
-/
noncomputable section
namespace GilbertPollak
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {V : Type*} [DecidableEq V] [Fintype V] {P : Finset V} {l : ℝ}

def edgeCost (f : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => dist (f i) (f j),fun _ _ => dist_comm _ _⟩

omit [DecidableEq X] [DecidableEq V] [Fintype V] in
theorem edgeCost_nn (f : V → X) (e : Sym2 V) : 0 ≤ edgeCost f e := by
  induction e using Sym2.inductionOn with
  | _ i j => exact dist_nonneg

def graphCost (f : V → X) (G : SimpleGraph V) := ∑ e ∈ G.edgeFinset, edgeCost f e

omit [DecidableEq X] [Fintype V] in
theorem Net.edges (f : V → X) (h : Net (fun i j => dist (f i) (f j)) P l) :
    ∃ E : Finset (Sym2 V), (∑ e ∈ E, edgeCost f e) ≤ l ∧
      ∀ G : SimpleGraph V, (∀ i j, s(i,j) ∈ E → i ≠ j → G.Adj i j) →
        ∀ x ∈ P, ∀ y ∈ P, G.Reachable x y := by
  induction h with
  | point i =>
    refine ⟨∅,by simp,?_⟩
    intro G _ x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
  | edge i j =>
    refine ⟨{s(i,j)},by rw [sum_singleton]; exact le_rfl,?_⟩
    intro G sub x hx y hy
    have hr : G.Reachable i j := by
      by_cases e : i = j
      · subst j; exact .refl _
      exact (sub _ _ (mem_singleton_self _) e).reachable
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact .refl _ | exact hr | exact hr.symm
  | @join A B a b z na nb za zb ia ib =>
    obtain ⟨E,he,h⟩ := ia
    obtain ⟨F,hf,k⟩ := ib
    refine ⟨E ∪ F,?_,?_⟩
    · have eq : (∑ e ∈ E ∪ F, edgeCost f e) + (∑ e ∈ E ∩ F, edgeCost f e) =
          (∑ e ∈ E, edgeCost f e) + ∑ e ∈ F, edgeCost f e := sum_union_inter
      have hn : 0 ≤ ∑ e ∈ E ∩ F, edgeCost f e := sum_nonneg fun e _ => edgeCost_nn f e
      linarith only [eq,hn,he,hf]
    · intro G sub x hx y hy
      have reach (w : V) (hw : w ∈ A ∪ B) : G.Reachable w z := by
        rcases mem_union.mp hw with ha|hb
        · exact h G (fun i j hi => sub i j (mem_union_left _ hi)) _ ha _ za
        · exact k G (fun i j hi => sub i j (mem_union_right _ hi)) _ hb _ zb
      exact (reach _ hx).trans (reach _ hy).symm

omit [DecidableEq X] in
theorem Net.extract (f : V → X) (h : Net (fun i j => dist (f i) (f j)) univ l) :
    ∃ G : SimpleGraph V, G.IsTree ∧ graphCost f G ≤ l := by
  obtain ⟨E,he,hr⟩ := h.edges f
  let G := fromEdgeSet (E : Set (Sym2 V))
  have hg : G.Connected := by
    obtain ⟨i,_⟩ := h.vertices
    let : Nonempty V := ⟨i⟩
    refine ⟨fun x y => hr G ?_ x (mem_univ _) y (mem_univ _)⟩
    exact fun a b ha hab => (fromEdgeSet_adj _).mpr ⟨ha,hab⟩
  obtain ⟨T,le,tr⟩ := hg.exists_isTree_le
  refine ⟨T,tr,le_trans ?_ he⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => edgeCost_nn f e)
  intro e hmem
  have hh : e ∈ G.edgeSet := edgeSet_mono le (mem_edgeFinset.mp hmem)
  rw [show G = fromEdgeSet (E : Set (Sym2 V)) by rfl,edgeSet_fromEdgeSet] at hh
  exact hh.1

end GilbertPollak
end

/-!
## Growing a network one vertex at a time in a connected graph
-/
noncomputable section
namespace GilbertPollak
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {V : Type*} [DecidableEq V] [Fintype V] {S : Finset V} {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem walk_cross {x y : V} (w : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons x z y adj tail ih =>
    by_cases hz : z ∈ S
    · exact ih hz hy
    · exact ⟨x,hx,z,hz,adj⟩

omit [DecidableEq X] in
theorem graph_coverage (f : V → X) (conn : G.Connected) :
    ∃ l ≤ graphCost f G, Net (fun i j => dist (f i) (f j)) univ l := by
  let d := fun i j => dist (f i) (f j)
  have extend (n : ℕ) (S : Finset V) (size : Sᶜ.card = n) (l : ℝ) (N : Net d S l)
      (E : Finset (Sym2 V))
      (sub : E ⊆ G.edgeFinset) (inside : ∀ i j, s(i,j) ∈ E → i ∈ S ∧ j ∈ S)
      (le : l ≤ ∑ e ∈ E, edgeCost f e) : ∃ k ≤ graphCost f G, Net d univ k := by
    induction n using Nat.strong_induction_on generalizing S E l with
    | h n ih =>
      by_cases he : S = univ
      · exact ⟨l,le.trans (sum_le_sum_of_subset_of_nonneg sub
          (fun e _ _ => edgeCost_nn f e)),he ▸ N⟩
      obtain ⟨u,hu⟩ := N.vertices
      obtain ⟨v,_,hv⟩ := not_subset.mp (show ¬ univ ⊆ S from
        fun h => he (Subset.antisymm (subset_univ _) h))
      obtain ⟨w⟩ := conn u v
      obtain ⟨a,ha,b,hb,ab⟩ := walk_cross w hu hv
      have ne : s(a,b) ∉ E := fun h => hb (inside _ _ h).2
      have lt : (insert b S)ᶜ.card < n := by
        rw [← size]
        apply card_lt_card
        constructor
        · intro z hz
          simp at hz ⊢
          exact hz.2
        · intro h
          have h' := h (show b ∈ Sᶜ by simpa using hb)
          simp at h'
      have N' : Net d (insert b S) (l+d a b) := by
        have NN := N.join (Net.edge a b) ha (mem_insert_self _ _)
        rwa [union_insert,insert_eq_of_mem (mem_union_left _ ha),show S ∪ {b} = insert b S by ext i; simp] at NN
      refine ih _ lt _ rfl _ N' (insert s(a,b) E) ?_ ?_ ?_
      · exact insert_subset_iff.mpr ⟨mem_edgeFinset.mpr ((mem_edgeSet G).mpr ab),sub⟩
      · intro i j h
        rcases mem_insert.mp h with e|e
        · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ha]
        · exact ⟨mem_insert_of_mem (inside _ _ e).1,mem_insert_of_mem (inside _ _ e).2⟩
      · rw [sum_insert ne,add_comm]
        exact add_le_add le_rfl le
  obtain ⟨i⟩ := conn.nonempty
  exact extend _ {i} rfl 0 (.point i) ∅ (empty_subset _) (by simp) (by simp)

end GilbertPollak
end

/-!
## Exact equivalence with tree infima
-/
noncomputable section
namespace GilbertPollak
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {P Q : Finset X} {l : ℝ}

def TreePrice (P : Finset X) (l : ℝ) :=
  ∃ G : SimpleGraph ↥P, G.IsTree ∧ graphCost Subtype.val G = l

def graphSpan (P : Finset X) := sInf {l | TreePrice P l}
def graphSteiner (P : Finset X) := sInf {l | ∃ Q, P ⊆ Q ∧ TreePrice Q l}

theorem Net.toTree (N : Net dist P l) : ∃ k ≤ l, TreePrice P k := by
  obtain ⟨a,ha⟩ := N.vertices
  let f := fun x => if hx : x ∈ P then (⟨x,hx⟩ : ↥P) else ⟨a,ha⟩
  have fix (x : X) (hx : x ∈ P) : (f x).val = x := by simp [f,hx]
  have e : P.image f = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_image.mpr ⟨x.val,x.property,Subtype.ext (fix _ x.property)⟩
  obtain ⟨k,hk,M⟩ := N.map_le (e := fun x y : ↥P => dist x.val y.val)
    f (fun x hx y hy => by simp only [fix x hx,fix y hy,le_refl])
  rw [e] at M
  obtain ⟨G,tr,le⟩ := M.extract Subtype.val
  exact ⟨_,le.trans hk,G,tr,rfl⟩

theorem TreePrice.toNet (h : TreePrice P l) : ∃ k ≤ l, Net dist P k := by
  obtain ⟨G,tr,rfl⟩ := h
  obtain ⟨k,hk,N⟩ := graph_coverage Subtype.val tr.connected
  obtain ⟨m,hm,M⟩ := N.map_le (e := dist) Subtype.val (fun _ _ _ _ => le_rfl)
  have he : univ.image (Subtype.val : ↥P → X) = P := by ext x; simp
  rw [he] at M
  exact ⟨m,hm.trans hk,M⟩

theorem TreePrice.nn (h : TreePrice P l) : 0 ≤ l := by
  obtain ⟨_,le,N⟩ := h.toNet
  exact (N.nonneg (fun _ _ => dist_nonneg)).trans le

theorem graphSpan_eq (hp : P.Nonempty) : graphSpan P = span dist P := by
  refine le_antisymm (le_span hp ?_) ?_
  · intro l N
    obtain ⟨k,hk,t⟩ := N.toTree
    exact (csInf_le (show BddBelow {l | TreePrice P l} from ⟨0,fun _ e => e.nn⟩) t).trans hk
  · obtain ⟨_,N⟩ := exists_net dist hp
    obtain ⟨_,_,t⟩ := N.toTree
    apply le_csInf (show {l | TreePrice P l}.Nonempty from ⟨_,t⟩)
    intro l hl
    obtain ⟨_,hm,M⟩ := TreePrice.toNet hl
    exact (M.span_le (fun _ _ => dist_nonneg)).trans hm

theorem graphSteiner_eq (hp : P.Nonempty) : graphSteiner P = steiner dist P := by
  let S := {l | ∃ Q, P ⊆ Q ∧ TreePrice Q l}
  have lower : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,t⟩
    exact t.nn
  refine le_antisymm (le_steiner hp ?_) ?_
  · intro Q l incl N
    obtain ⟨k,hk,t⟩ := N.toTree
    exact (csInf_le lower (show k ∈ S from ⟨_,incl,t⟩)).trans hk
  · obtain ⟨_,N⟩ := exists_net dist hp
    obtain ⟨_,_,t⟩ := N.toTree
    apply le_csInf (show S.Nonempty from ⟨_,P,Subset.rfl,t⟩)
    rintro l ⟨Q,sub,tree⟩
    obtain ⟨_,hm,M⟩ := tree.toNet
    exact (M.steiner_le (fun _ _ => dist_nonneg) sub).trans hm

def graphRatio : ℝ :=
  sInf {c | ∃ P : Finset Plane, 2 ≤ P.card ∧ graphSteiner P / graphSpan P = c}

theorem graphRatio_eq : graphRatio = euclideanSteinerRatio := by
  unfold graphRatio euclideanSteinerRatio
  congr 1
  ext c
  constructor <;> rintro ⟨P,hP,h⟩ <;> refine ⟨P,hP,?_⟩
  · have hn := card_pos.mp (by omega : 0 < P.card)
    rwa [graphSteiner_eq hn,graphSpan_eq hn] at h
  · have hn := card_pos.mp (by omega : 0 < P.card)
    rwa [graphSteiner_eq hn,graphSpan_eq hn]

/-- End-to-end graph bound for at most four terminals. -/
theorem graph_small (P : Finset Plane) (hp : P.Nonempty) (h4 : P.card ≤ 4) :
    Real.sqrt 3 / 2 * graphSpan P ≤ graphSteiner P := by
  rw [graphSpan_eq hp,graphSteiner_eq hp]
  exact at_most_four P hp h4

theorem graph_sharp : ∃ P : Finset Plane, P.card = 3 ∧
    graphSteiner P / graphSpan P = Real.sqrt 3 / 2 := by
  obtain ⟨P,hP,hM,hS⟩ := sharp_example
  have hn := card_pos.mp (by omega : 0 < P.card)
  refine ⟨P,hP,?_⟩
  rw [graphSpan_eq hn,graphSteiner_eq hn,hM,hS,div_eq_div_iff (by positivity) (by norm_num)]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem graph_ratio_bounds : 1 / 2 ≤ graphRatio ∧ graphRatio ≤ Real.sqrt 3 / 2 := by
  rw [graphRatio_eq]
  exact ratio_bounds

/-- The version of the layout criterion expressed using simple trees.
For the unconditional equality, see `gilbert_pollak_ratio`. -/
theorem graph_ratio_of_layouts {L : Surface.Layouts} (ex : L.Exchanges) (splits : L.Splits)
    (corners : L.Corners) (fill : L.Filling) :
    graphRatio = Real.sqrt 3 / 2 :=
  graphRatio_eq.trans (ratio_of_layouts ex splits corners fill)

end GilbertPollak
end

/-!
## Embeddedness of the minimizing trivalent tree

Every point of a branch can be marked at no increase in cost. Moving
the root to any such point other than the root strictly decreases cost,
since one can discard at least part of the initial stem. These two facts
exclude a second meeting point of distinct arms.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
variable {r z u v x : Plane} {A B : Finset Plane} {E F : Finset (Plane × Plane)}

def OnTree (E : Finset (Plane × Plane)) (x : Plane) :=
  ∃ e ∈ E, dist e.1 x + dist x e.2 = dist e.1 e.2

structure OnBranch (r : Plane) (A : Finset Plane) (x : Plane) : Prop where
  keeps : rootedCost (insert x A) r ≤ rootedCost A r
  saves : x ≠ r → rootedCost A x < rootedCost A r

theorem on_stem (h : dist r x + dist x z = dist r z)
    (le : dist r z + rootedCost A z ≤ rootedCost A r) : OnBranch r A x := by
  have move := rooted_move A x z
  constructor
  · have k := rooted_move (insert x A) r x
    have e : rootedCost (insert x A) x = rootedCost A x := by
      unfold rootedCost; rw [insert_idem]
    rw [e] at k
    linarith only [h,move,le,k]
  · intro hn
    linarith only [h,move,le,dist_pos.mpr hn.symm]

theorem on_fork (h : OnBranch z A x) (ne : r ≠ z)
    (le : dist r z + rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) r) :
    OnBranch r (A ∪ B) x := by
  have k := rooted_join (insert x A) B z
  rw [insert_union] at k
  constructor
  · linarith only [k,h.keeps,le,rooted_move (insert x (A ∪ B)) r z]
  · intro _
    have move : rootedCost (A ∪ B) x ≤ rootedCost (insert x (A ∪ B)) z :=
      steiner_mono (insert_nonempty _ _) (subset_insert _ _)
    linarith only [k,h.keeps,le,move,dist_pos.mpr ne]

theorem Traced.point (H : Traced r A z E) (hx : OnTree E x) : OnBranch r A x := by
  induction H with
  | tip r y hr =>
    obtain ⟨e,he,h⟩ := hx
    rw [mem_singleton.mp he] at h
    exact on_stem (z := y) h (by simp [rooted_singleton])
  | @split r A z u v E F p hr cost left right angle ih il =>
    obtain ⟨e,he,h⟩ := hx
    unfold Partition.price at cost
    rcases mem_insert.mp he with he|he
    · subst e
      apply on_stem (z := z) h
      have k := rooted_join p.left p.right z
      rw [p.cover] at k
      linarith only [cost,k]
    · rcases mem_union.mp he with l|l
      · rw [← p.cover]
        exact on_fork (ih ⟨_,l,h⟩) hr (by rw [p.cover,cost])
      · rw [← p.cover,union_comm]
        exact on_fork (il ⟨_,l,h⟩) hr (by rw [union_comm,p.cover];linarith only [cost])

theorem OnBranch.unique (ha : OnBranch r A x) (hb : OnBranch r B x)
    (tight : rootedCost A r + rootedCost B r ≤ rootedCost (A ∪ B) r) : x = r := by
  by_contra hn
  have h := steiner_join
    (show x ∈ insert r (insert x A) by simp)
    (show x ∈ insert x B by simp)
  have he : insert r (insert x A) ∪ insert x B = insert x (insert r (A ∪ B)) := by
    ext y; simp;tauto
  rw [he] at h
  have hm : rootedCost (A ∪ B) r ≤ steiner dist (insert x (insert r (A ∪ B))) :=
    steiner_mono (insert_nonempty _ _) (subset_insert _ _)
  have hl : rootedCost (A ∪ B) r ≤ rootedCost (insert x A) r + rootedCost B x :=
    hm.trans h
  linarith only [hl,tight,ha.keeps,hb.saves hn]

theorem Traced.ray (h : Traced r A z E) : HasRay r A z := by
  cases h with
  | tip _ _ hn => exact HasRay.here hn
  | split p hn cost _ _ _ =>
    apply HasRay.stem hn
    rw [cost,Partition.price]
    have h' := rooted_join p.left p.right z
    rw [p.cover] at h'
    linarith

end GilbertPollak
end

/-!
## A purely geometric input for filling the plane tree

The predicate Embedded makes no comparison with minimum costs. It
asserts that the three arms at each fork are balanced and intersect
pairwise only at that fork.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
variable {r z : Plane} {A : Finset Plane} {E : Finset (Plane × Plane)}

inductive Embedded : Plane → Finset Plane → Plane → Finset (Plane × Plane) → Prop where
  | tip (r y : Plane) (hr : r ≠ y) : Embedded r {y} y {(r,y)}
  | split {r A z u v E F} (p : Partition A) (hr : r ≠ z)
      (left : Embedded z p.left u E) (right : Embedded z p.right v F)
      (angle : ⟪unit z u,unit z v⟫ = -(1/2 : ℝ))
      (balanced : unit z u + unit z v + unit z r = 0)
      (apart : ∀ x, OnTree E x → OnTree F x → x = z)
      (clear : ∀ x, dist r x + dist x z = dist r z → OnTree E x ∨ OnTree F x → x = z) :
      Embedded r A z (insert (r,z) (E ∪ F))

theorem Traced.embedded (H : Traced r A z E) : Embedded r A z E := by
  induction H with
  | tip r y hr => exact .tip _ _ hr
  | @split r A z u v E F p hr cost left right angle ih il =>
    have tight : rootedCost p.left z + rootedCost p.right z + rootedCost {r} z ≤
        rootedCost (p.left ∪ p.right ∪ {r}) z := by
      have h : rootedCost A r ≤ rootedCost (insert r A) z :=
        steiner_mono (insert_nonempty _ _) (subset_insert _ _)
      rw [p.cover,show A ∪ {r} = insert r A by ext i; simp,rooted_singleton]
      unfold Partition.price at cost
      linarith only [cost,h,dist_comm r z]
    obtain ⟨_,balance⟩ := junction_angles left.ray right.ray (HasRay.here hr.symm) tight
    refine .split p hr ih il angle balance ?_ ?_
    · intro x hx hy
      exact (left.point hx).unique (right.point hy) (tight_left tight)
    · intro x hx hy
      have h : OnBranch z {r} x := on_stem (z := r) (by
        rw [dist_comm z x,dist_comm x r,dist_comm z r,add_comm];exact hx)
        (by simp [rooted_singleton])
      rcases hy with he|hf
      · apply (left.point he).unique h
        apply tight_left (C := p.right)
        rw [show p.left ∪ {r} ∪ p.right = p.left ∪ p.right ∪ {r} by ac_rfl]
        linarith only [tight]
      · apply (right.point hf).unique h
        apply tight_left (C := p.left)
        rw [show p.right ∪ {r} ∪ p.left = p.left ∪ p.right ∪ {r} by ac_rfl]
        linarith only [tight]

namespace Surface.Layouts

/-- Fill the contour of a balanced embedded Euclidean tree and remove
interior subdivision points while keeping each tree edge realizable.
The final network lift avoids this stronger requirement. -/
def Contours (L : Layouts) : Prop :=
  ∀ (P : Finset Plane) (r z : Plane) (E : Finset (Plane × Plane)), 5 ≤ P.card →
    r ∈ P → Embedded r (P.erase r) z E →
    ∃ (n : ℕ) (T : Finset (Face (Fin n))) (C : Complex T) (p q : Fin n → Plane)
      (o : Plane) (f : Plane → Point T), p ∈ (L.family n).allowed T ∧ univ.image q = P ∧
      (∀ j, p j = q j - o) ∧ (∀ j, f (q j) = vertex C j) ∧
      ∀ e ∈ E, dev p (f e.1).val = e.1 - o ∧ dev p (f e.2).val = e.2 - o ∧
        Walk p T (f e.1) (f e.2) (dist e.1 e.2)

theorem filling_of_contours {L : Layouts} (h : L.Contours) : L.Filling :=
  fun P r z E hp hr t => h P r z E hp hr t.embedded

end Surface.Layouts

/-- A sufficient condition using contours of embedded trees. -/
theorem graph_ratio_of_geometry {L : Surface.Layouts} (ex : L.Exchanges) (splits : L.Splits)
    (corners : L.Corners) (contours : L.Contours) :
    graphRatio = Real.sqrt 3 / 2 :=
  graph_ratio_of_layouts ex splits corners (Surface.Layouts.filling_of_contours contours)

end GilbertPollak
end
