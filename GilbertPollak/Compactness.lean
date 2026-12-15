module

public import GilbertPollak.ExtremalFamilies

@[expose] public section

/-!
## Rooted networks and first branching

A mark can be revisited or located at a junction. This permits induction on
networks before proving anything about the degree of an optimal junction.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

inductive Rooted (d : X → X → ℝ) : X → Finset X → ℝ → Prop where
  | leaf (r : X) : Rooted d r {r} 0
  | stem (r : X) {s S l} : Rooted d s S l → Rooted d r S (d r s + l)
  | fork {r P Q l k} : Rooted d r P l → Rooted d r Q k → Rooted d r (P ∪ Q) (l+k)

variable {r x y : X} {P Q S T : Finset X} {l k : ℝ} {d : X → X → ℝ}

theorem Rooted.graft (N : Rooted d r S l) (M : Rooted d x T k) (hx : x ∈ S) :
    Rooted d r (S ∪ T) (l+k) := by
  induction N with
  | leaf a =>
    rw [mem_singleton.mp hx] at M
    simpa using (Rooted.leaf a).fork M
  | stem u h ih =>
    rw [add_assoc]
    exact .stem u (ih hx)
  | @fork z A B a b hA hB iA iB =>
    rcases mem_union.mp hx with ha|hb
    · rw [show A ∪ B ∪ T = A ∪ T ∪ B by ac_rfl, add_right_comm a b k]
      exact (iA ha).fork hB
    · rw [union_assoc, add_assoc]
      exact hA.fork (iB hb)

theorem Net.rooted (N : Net d S l) (symm : ∀ x y, d x y = d y x) (hr : r ∈ S) :
    Rooted d r S l := by
  induction N generalizing r with
  | point a =>
    rw [mem_singleton.mp hr]
    exact Rooted.leaf _
  | edge a b =>
    rcases mem_insert.mp hr with e|e
    · subst r
      simpa using (Rooted.leaf (d := d) a).fork (Rooted.stem a (Rooted.leaf b))
    · rw [mem_singleton.mp e, symm a b, Finset.pair_comm]
      simpa using (Rooted.leaf (d := d) b).fork (Rooted.stem b (Rooted.leaf a))
  | @join A B a b z _ _ ha hb ia ib =>
    rcases mem_union.mp hr with hr|hr
    · exact (ia hr).graft (ib hb) ha
    · rw [union_comm,add_comm]
      exact (ib hr).graft (ia ha) hb

theorem Rooted.net (N : Rooted d r S l) : ∃ T, r ∈ T ∧ S ⊆ T ∧ Net d T l := by
  induction N with
  | leaf a => exact ⟨{a},by simp,Subset.rfl,Net.point _⟩
  | @stem a b S l _ ih =>
    obtain ⟨T,hb,hS,M⟩ := ih
    exact ⟨{a,b} ∪ T,by simp,hS.trans subset_union_right,(Net.edge a b).join M (by simp) hb⟩
  | @fork a A B l k _ _ ia ib =>
    obtain ⟨U,hu,hA,M⟩ := ia
    obtain ⟨V,hv,hB,N⟩ := ib
    exact ⟨_,mem_union_left V hu,union_subset_union hA hB,M.join N hu hv⟩

theorem Rooted.nn (N : Rooted d r S l) (hd : ∀ u v, 0 ≤ d u v) : 0 ≤ l := by
  obtain ⟨_,_,_,hn⟩ := N.net
  exact hn.nonneg hd

private theorem inter_union_sdiff (A B : Finset X) : (A ∩ B) ∪ (A \ B) = A := by
  ext z; simp; tauto

theorem Rooted.trim (N : Rooted d r S l) (hd : ∀ u v, 0 ≤ d u v)
    (hp : P.Nonempty) (sub : P ⊆ S) : ∃ k ≤ l, Rooted d r P k := by
  induction N generalizing P with
  | leaf a =>
    have h : P = {a} := eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hp,fun z hz => mem_singleton.mp (sub hz)⟩
    exact ⟨0,le_rfl, h.symm ▸ Rooted.leaf _⟩
  | @stem a b S l _ ih =>
    obtain ⟨k,hk,h⟩ := ih hp sub
    exact ⟨_,add_le_add le_rfl hk,Rooted.stem a h⟩
  | @fork a A B l k na nb ia ib =>
    by_cases h : P ⊆ A
    · obtain ⟨_,hr,hn⟩ := ia hp h
      exact ⟨_,hr.trans (le_add_of_nonneg_right (nb.nn hd)),hn⟩
    by_cases g : P ⊆ B
    · obtain ⟨_,hr,hn⟩ := ib hp g
      exact ⟨_,hr.trans (le_add_of_nonneg_left (na.nn hd)),hn⟩
    obtain ⟨x,hx,hxa⟩ := not_subset.mp h
    obtain ⟨y,hy,hyb⟩ := not_subset.mp g
    have hu : (P ∩ A).Nonempty :=
      ⟨y,mem_inter.mpr ⟨hy,(mem_union.mp (sub hy)).resolve_right hyb⟩⟩
    have hv : (P \ A).Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,hxa⟩⟩
    have hsub : P \ A ⊆ B := fun z hz =>
      (mem_union.mp (sub (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2
    obtain ⟨_,hu',nu⟩ := ia hu inter_subset_right
    obtain ⟨_,hv',nv⟩ := ib hv hsub
    exact ⟨_,add_le_add hu' hv', by simpa [inter_union_sdiff] using nu.fork nv⟩

/-- All rooted terminals can be reached with no more than the network cost. -/
theorem Rooted.contains [PseudoMetricSpace X] (N : Rooted dist r S l)
    (hx : x ∈ S) : dist r x ≤ l := by
  obtain ⟨T,hr,sub,M⟩ := N.net
  exact M.diameter _ hr _ (sub hx)

structure Partition (P : Finset X) where
  left : Finset X
  right : Finset X
  cover : left ∪ right = P
  apart : Disjoint left right
  first : left.Nonempty
  second : right.Nonempty

theorem Partition.smaller (p : Partition P) :
    p.left.card < P.card ∧ p.right.card < P.card := by
  have hc := card_union_of_disjoint p.apart
  rw [p.cover] at hc
  have hl := card_pos.mpr p.first
  have hr := card_pos.mpr p.second
  omega

variable [PseudoMetricSpace X]

def Branch (r : X) (P : Finset X) (l : ℝ) : Prop :=
  ∃ (p : Partition P) (o : X) (a b : ℝ),
    Rooted dist o p.left a ∧ Rooted dist o p.right b ∧ dist r o + a + b ≤ l

theorem Branch.weaken (h : Branch r P l) (hle : l ≤ k) : Branch r P k := by
  obtain ⟨p,o,a,b,ma,mb,hs⟩ := h
  exact ⟨p,o,a,b,ma,mb,hs.trans hle⟩

/-- Follow the root until the two branches contain separate terminals.
The edge leading to that first split can be straightened. -/
theorem Rooted.first_branch (N : Rooted dist r S l) (hn : 2 ≤ P.card)
    (sub : P ⊆ S) : Branch r P l := by
  have hd : ∀ x y : X, 0 ≤ dist x y := fun _ _ => dist_nonneg
  induction N with
  | leaf a =>
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  | @stem u v S l _ ih =>
    obtain ⟨p,o,a,b,ma,mb,hs⟩ := ih sub
    exact ⟨p,o,a,b,ma,mb,by linarith [dist_triangle u v o]⟩
  | @fork u A B a b na nb ia ib =>
    by_cases ha : P ⊆ A
    · exact (ia ha).weaken (le_add_of_nonneg_right (nb.nn hd))
    by_cases hb : P ⊆ B
    · exact (ib hb).weaken (le_add_of_nonneg_left (na.nn hd))
    obtain ⟨x,hx,hxa⟩ := not_subset.mp ha
    obtain ⟨y,hy,hyb⟩ := not_subset.mp hb
    have hu : (P ∩ A).Nonempty :=
      ⟨y,mem_inter.mpr ⟨hy,(mem_union.mp (sub hy)).resolve_right hyb⟩⟩
    have hv : (P \ A).Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,hxa⟩⟩
    have hsub : P \ A ⊆ B := fun z hz =>
      (mem_union.mp (sub (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2
    obtain ⟨s,hs,ns⟩ := na.trim hd hu inter_subset_right
    obtain ⟨t,ht,nt⟩ := nb.trim hd hv hsub
    have dis : Disjoint (P ∩ A) (P \ A) := by
      exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
    refine ⟨⟨P ∩ A, P \ A, inter_union_sdiff _ _, dis, hu, hv⟩,u,s,t,ns,nt,?_⟩
    rw [dist_self,zero_add]
    exact add_le_add hs ht

theorem steiner_branch (h : 2 ≤ P.card) (M : Net dist S l)
    (his : insert r P ⊆ S) : Branch r P l :=
  (M.rooted dist_comm (his (mem_insert_self _ _))).first_branch h (subset_insert _ _ |>.trans his)

end GilbertPollak
end

/-!
## Attainment in proper metric spaces

Minimize at the first split. For each of the finitely many partitions,
the objective is continuous in the junction. The cost of the stem
bounds the distance from the root, so a closed ball suffices.
-/

noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical
variable {X : Type*} [DecidableEq X] {P Q : Finset X}

theorem Partition.sub (p : Partition P) : p.left ∪ p.right ⊆ P := by
  exact le_of_eq p.cover

instance (P : Finset X) : Finite (Partition P) := by
  let f : Partition P → ↥P.powerset × ↥P.powerset := fun p =>
    (⟨p.left, mem_powerset.mpr (subset_union_left.trans p.sub)⟩,
     ⟨p.right,mem_powerset.mpr (subset_union_right.trans p.sub)⟩)
  apply Finite.of_injective f
  rintro ⟨a,b,_,_,_,_⟩ ⟨c,d,_,_,_,_⟩ h
  have ha : a = c := congrArg (fun z => z.1.val) h
  have hb : b = d := congrArg (fun z => z.2.val) h
  subst c d
  rfl

variable [PseudoMetricSpace X] {x y : X} {l : ℝ}

def rootedCost (P : Finset X) (x : X) := steiner dist (insert x P)

theorem Rooted.bound (N : Rooted dist x P l) : rootedCost P x ≤ l := by
  obtain ⟨T,hx,hP,hN⟩ := N.net
  exact hN.steiner_le (fun _ _ => dist_nonneg) (insert_subset hx hP)

theorem rooted_nonneg (P : Finset X) (x : X) : 0 ≤ rootedCost P x :=
  le_steiner (insert_nonempty _ _) fun _ _ _ N => N.nonneg fun _ _ => dist_nonneg

theorem rooted_move (P : Finset X) (x y : X) :
    rootedCost P x ≤ rootedCost P y + dist x y := by
  rw [← sub_le_iff_le_add]
  apply le_steiner (insert_nonempty _ _)
  intro Q k hQ M
  rw [sub_le_iff_le_add]
  have h := M.join (Net.edge x y) (z := y) (hQ (by simp)) (by simp)
  apply h.steiner_le fun _ _ => dist_nonneg
  exact insert_subset (by simp) (((subset_insert _ _).trans hQ).trans subset_union_left)

theorem rooted_continuous (P : Finset X) : Continuous (rootedCost P) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  simp only [NNReal.coe_one, one_mul, abs_le]
  constructor <;> linarith [rooted_move P x y,rooted_move P y x,dist_comm x y]

theorem rooted_singleton (x y : X) : rootedCost {y} x = dist x y := by
  apply le_antisymm
  · exact (Net.edge x y).steiner_le (fun _ _ => dist_nonneg) Subset.rfl
  · apply le_steiner (insert_nonempty _ _)
    intro Q l incl N
    exact N.diameter _ (incl (by simp)) _ (incl (by simp))

def Partition.price (p : Partition P) (r z : X) :=
  dist r z + rootedCost p.left z + rootedCost p.right z

theorem Partition.price_continuous (p : Partition P) (r : X) : Continuous (p.price r) :=
  ((continuous_const.dist continuous_id).add (rooted_continuous p.left)).add
    (rooted_continuous p.right)

theorem Partition.stem_le (p : Partition P) (r z : X) : dist r z ≤ p.price r z := by
  unfold Partition.price
  linarith [rooted_nonneg p.left z,rooted_nonneg p.right z]

omit [PseudoMetricSpace X] in
theorem Partition.nonempty (hn : 2 ≤ P.card) : Nonempty (Partition P) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hn x
  exact ⟨⟨{x},P.erase x,by simpa using insert_erase hx,
    by simp, singleton_nonempty _, ⟨y,mem_erase.mpr ⟨hne,hy⟩⟩⟩⟩

variable [ProperSpace X]

theorem Partition.min_site (p : Partition P) (r : X) :
    ∃ z, ∀ w, p.price r z ≤ p.price r w := by
  have hpos : 0 ≤ p.price r r := dist_nonneg.trans (p.stem_le r r)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall r (p.price r r)).exists_isMinOn
    ⟨r, mem_closedBall_self hpos⟩ (p.price_continuous r).continuousOn
  refine ⟨z,fun w => ?_⟩
  by_cases hw : w ∈ closedBall r (p.price r r)
  · exact hz hw
  · rw [mem_closedBall, dist_comm] at hw
    exact (hz (mem_closedBall_self hpos)).trans ((le_of_not_ge hw).trans (p.stem_le r w))

theorem first_min (hn : 2 ≤ P.card) (r : X) :
    ∃ (p : Partition P) (z : X), ∀ (q : Partition P) (w : X), p.price r z ≤ q.price r w := by
  let : Fintype (Partition P) := Fintype.ofFinite _
  let := Partition.nonempty hn
  choose site hs using fun p : Partition P => p.min_site r
  obtain ⟨p,_,hp⟩ := exists_min_image univ (fun p : Partition P => p.price r (site p)) univ_nonempty
  exact ⟨p,site p,fun q w => (hp q (mem_univ _)).trans (hs q w)⟩

omit [ProperSpace X] in
theorem Branch.lower {r : X} (N : Branch r P l) {p : Partition P} {z : X}
    (h : ∀ (q : Partition P) (w : X), p.price r z ≤ q.price r w) :
    p.price r z ≤ l := by
  obtain ⟨q,w,a,b,ma,mb,hw⟩ := N
  exact (h q w).trans ((add_le_add (add_le_add le_rfl ma.bound) mb.bound).trans hw)

theorem rooted_attained (hP : P.Nonempty) (r : X) :
    Rooted dist r P (rootedCost P r) := by
  induction P using Finset.strongInductionOn generalizing r
  · rename_i P ih
    by_cases hn : 2 ≤ P.card
    · obtain ⟨p,z,hmin⟩ := first_min hn r
      have ha : p.left ⊂ P := ssubset_iff_of_subset
        (show p.left ⊆ P from subset_union_left.trans p.sub) |>.mpr (by
          obtain ⟨x,hx⟩ := p.second
          exact ⟨x, p.sub (mem_union_right p.left hx),
            fun h => disjoint_left.mp p.apart h hx⟩)
      have hb : p.right ⊂ P := ssubset_iff_of_subset
        (show p.right ⊆ P from subset_union_right.trans p.sub) |>.mpr (by
          obtain ⟨x,hx⟩ := p.first
          exact ⟨x,p.sub (mem_union_left p.right hx),
            fun h => disjoint_left.mp p.apart hx h⟩)
      have hr := Rooted.stem r ((ih _ ha p.first z).fork (ih _ hb p.second z))
      rw [p.cover, ← add_assoc] at hr
      have he : rootedCost P r = p.price r z := by
        apply le_antisymm hr.bound
        apply le_steiner (insert_nonempty _ _)
        intro T k incl N
        exact (steiner_branch hn N incl).lower hmin
      rw [he]
      exact hr
    · have hpos := card_pos.mpr hP
      obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
      rw [rooted_singleton]
      simpa using Rooted.stem r (Rooted.leaf (d := dist) y)

/-- No assumption of existence of a Steiner minimum is required. -/
theorem steiner_attained (hP : P.Nonempty) : ∃ T, P ⊆ T ∧ Net dist T (steiner dist P) := by
  obtain ⟨x,hx⟩ := hP
  obtain ⟨T,_,ht,N⟩ := (rooted_attained (show P.Nonempty from ⟨x,hx⟩) x).net
  exact ⟨T,ht,by simpa [rootedCost,insert_eq_of_mem hx] using N⟩

theorem steiner_recursion (hn : 2 ≤ P.card) (r : X) :
    ∃ (p : Partition P) (z : X), rootedCost P r = p.price r z ∧
      ∀ (q : Partition P) (w : X), rootedCost P r ≤ q.price r w := by
  obtain ⟨p,z,hmin⟩ := first_min hn r
  have N := Rooted.stem r ((rooted_attained p.first z).fork (rooted_attained p.second z))
  rw [p.cover,← add_assoc] at N
  have he : rootedCost P r = p.price r z := by
    refine le_antisymm N.bound ?_
    apply le_steiner (insert_nonempty _ _)
    intro T l incl M
    exact (steiner_branch hn M incl).lower hmin
  exact ⟨p,z,he, fun q w => he.le.trans (hmin q w)⟩

end GilbertPollak
end

/-!
## Continuity of the two costs

The estimates hold when distinct labels coalesce. They use no assumption
that a combinatorial type of a minimum network persists.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V X : Type*} [DecidableEq V] [Fintype V] [DecidableEq X]

omit [Fintype V] in
/-- Each perturbation increases the cost by at most (card P - 1) times its size. -/
theorem Ultra.change {b c : V → V → ℝ} (U : Ultra b) (C : Ultra c)
    {ε : ℝ} (h : ∀ i j, c i j ≤ b i j + ε) (P : Finset V) (hp : P.Nonempty) :
    span c P ≤ span b P + (P.card - 1 : ℝ) * ε := by
  induction P using Finset.induction_on with
  | empty => exact (not_nonempty_empty hp).elim
  | insert x S hx ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hs
      rw [U.insert_cost hx hy hmin,card_insert_of_notMem hx, Nat.cast_add,Nat.cast_one]
      exact (span_insert_le C.nn hy x).trans (by linarith [ih hs,h x y])
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [span_singleton U.nn,span_singleton C.nn]

omit [Fintype V] [DecidableEq V] in
theorem Weights.bottle_change {b c : V → V → ℝ} (B : Weights b) (_C : Weights c)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, c i j ≤ b i j + ε) (i j : V) :
    bottle c i j ≤ bottle b i j + ε := by
  apply csSup_le ⟨0,thresholds_zero _ _ _⟩
  rintro t (rfl|⟨S,hi,hj,ht⟩)
  · exact add_nonneg (B.bottle_nn i j) hε
  · rw [← sub_le_iff_le_add]
    apply B.cut hi hj
    intro x hx y hy
    linarith [ht x hx y hy,h x y]

theorem Weights.marked_change {b c : V → V → ℝ} (B : Weights b) (C : Weights c)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, c i j ≤ b i j + ε) (P : Finset V) (hp : P.Nonempty) :
    marked c P ≤ marked b P + (P.card - 1 : ℝ) * ε :=
  B.ultra.change C.ultra (B.bottle_change C hε h) P hp

variable [PseudoMetricSpace X]

def induced (p : V → X) (i j : V) := dist (p i) (p j)

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem induced_weights (p : V → X) : Weights (induced p) :=
  ⟨fun _ _ => dist_nonneg,fun _ => dist_self _,fun _ _ => dist_comm _ _⟩

omit [Fintype V] in
/-- Duplicate labels leave the terminal spanning cost unchanged. -/
theorem span_image (p : V → X) (S : Finset V) (hs : S.Nonempty) :
    span dist (S.image p) = span (induced p) S := by
  have B := induced_weights p
  apply le_antisymm (span_map p hs (fun _ _ => dist_nonneg) (fun _ _ _ _ => le_rfl))
  have ⟨v,hv⟩ := hs
  let f : X → V := fun x => if h : x ∈ S.image p then (mem_image.mp h).choose else v
  have hf : ∀ x ∈ S.image p, f x ∈ S ∧ p (f x) = x := by
    intro x hx
    dsimp [f]
    rw [dite_eq_left hx]
    exact (mem_image.mp hx).choose_spec
  let T := (S.image p).image f
  have hmap : span (induced p) T ≤ span dist (S.image p) := by
    apply span_map f (hs.image p) B.nn
    intro x hx y hy
    rw [induced,(hf x hx).2,(hf y hy).2]
  have hTS : T ⊆ S := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (hf x hx).1
  have ha : ∀ A : Finset V, A ⊆ S → span (induced p) (T ∪ A) ≤ span (induced p) T := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A _ ih =>
      intro hi
      have hh := insert_subset_iff.mp hi
      have hp := mem_image_of_mem p hh.1
      have hm : f (p i) ∈ T ∪ A := mem_union_left _ (mem_image_of_mem _ hp)
      rw [union_insert]
      apply (span_insert_le B.nn hm i).trans
      rw [induced,(hf (p i) hp).2,dist_self,add_zero]
      exact ih hh.2
  exact le_trans (by simpa [union_eq_right.mpr hTS] using! ha S Subset.rfl) hmap

omit [DecidableEq X] [DecidableEq V] in
theorem induced_change (p q : V → X) (i j : V) :
    induced p i j ≤ induced q i j + 2 * dist p q := by
  unfold induced
  linarith [dist_triangle (p i) (q i) (q j), dist_triangle (p i) (q j) (p j),
    dist_le_pi_dist p q i,dist_le_pi_dist p q j,dist_comm (p j) (q j)]

theorem span_change (p q : V → X) (S : Finset V) (hs : S.Nonempty) :
    span dist (S.image p) ≤ span dist (S.image q) + S.card * (2 * dist p q) := by
  let : Fintype ↥S := inferInstance
  let u := fun i : ↥S => p i
  let v := fun i : ↥S => q i
  have hv : (univ : Finset ↥S).Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨⟨i,hi⟩,mem_univ _⟩
  have h := (induced_weights v).marked_change (induced_weights u)
    (show 0 ≤ 2 * dist p q by positivity) (fun i j => induced_change p q i j) univ hv
  rw [(induced_weights u).full hv, (induced_weights v).full hv,
    ← span_image u univ hv, ← span_image v univ hv, card_univ, Fintype.card_coe] at h
  have he : ∀ f : V → X, univ.image (fun i : ↥S => f i) = S.image f := by
    intro f
    ext x; simp
  unfold u v at h
  rw [he p, he q] at h
  linarith [dist_nonneg (x := p) (y := q)]

omit [Fintype V] in
theorem Net.move {T : Finset X} {l : ℝ} (N : Net dist T l) (p q : V → X)
    (S : Finset V) (inc : S.image p ⊆ T) :
    Net dist (T ∪ S.image q) (l + ∑ i ∈ S, dist (p i) (q i)) := by
  induction S using Finset.induction_on with
  | empty => simpa
  | insert i S hi ih =>
    rw [image_insert] at inc ⊢
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp inc
    have M := (ih hs).join (Net.edge (p i) (q i)) (z := p i)
      (mem_union_left _ hp) (by simp)
    have he : T ∪ S.image q ∪ {p i,q i} = T ∪ insert (q i) (S.image q) := by
      ext x
      by_cases h : x = p i
      · simp [h,hp]
      · simp [h]
    rw [sum_insert hi,add_comm (dist (p i) (q i)),← add_assoc,← he]
    exact M

theorem steiner_change (p q : V → X) (S : Finset V) (hs : S.Nonempty) :
    steiner dist (S.image p) ≤ steiner dist (S.image q) + S.card * dist p q := by
  rw [← sub_le_iff_le_add]
  apply le_steiner (hs.image _)
  intro Q l incl N
  rw [sub_le_iff_le_add]
  have h := N.move q p S incl
  apply (h.steiner_le (fun _ _ => dist_nonneg) subset_union_right).trans
  apply add_le_add le_rfl
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun i _ => by rw [dist_comm]; exact dist_le_pi_dist p q i)

theorem span_continuous (S : Finset V) (hs : S.Nonempty) :
    Continuous (fun p : V → X => span dist (S.image p)) := by
  apply LipschitzWith.continuous (K := 2 * (S.card : NNReal))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, abs_le]
  push_cast
  have h := span_change q p S hs
  rw [dist_comm q p] at h
  constructor <;> linarith [h,span_change p q S hs]

theorem steiner_continuous (S : Finset V) (hs : S.Nonempty) :
    Continuous (fun p : V → X => steiner dist (S.image p)) := by
  apply LipschitzWith.continuous (K := (S.card : NNReal))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, abs_le]
  push_cast
  have h := steiner_change q p S hs
  rw [dist_comm q p] at h
  constructor <;> linarith [h,steiner_change p q S hs]

end GilbertPollak
end

/-!
## A compact extremal problem in the plane

The anchor is held at its original position. Keeping an upper bound on
Steiner length avoids a division by a cost which can vanish on the diagonal.
This compactness theorem is for planar configurations, not the moduli space
of marked disks.
-/
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical

structure LeastFailure (P : Finset Plane) : Prop where
  ne : P.Nonempty
  fails : steiner dist P < ratio * span dist P
  smaller : ∀ Q : Finset Plane, Q.Nonempty → Q.card < P.card → Bound dist Q

theorem one_point (x : Plane) : Bound dist {x} := by
  unfold Bound
  rw [span_singleton (fun _ _ => dist_nonneg),mul_zero]
  exact le_steiner (singleton_nonempty _) fun _ _ _ N => N.nonneg fun _ _ => dist_nonneg

theorem least_failure (h : ¬ PlaneInequality) : ∃ P, LeastFailure P := by
  unfold PlaneInequality at h
  push Not at h
  obtain ⟨P,hP,hbad⟩ := h
  have ex : ∃ n : ℕ, ∃ Q : Finset Plane, Q.Nonempty ∧ Q.card = n ∧ ¬ Bound dist Q :=
    ⟨_,P,card_pos.mp (by omega),rfl,hbad⟩
  obtain ⟨Q,hq,hc,hb⟩ := Nat.find_spec ex
  refine ⟨Q,hq,lt_of_not_ge hb,?_⟩
  intro T ht hlt
  by_contra hf
  exact Nat.find_min ex (hlt.trans_eq hc) ⟨T,ht,rfl,hf⟩

namespace LeastFailure
variable {P A B : Finset Plane} (H : LeastFailure P)
include H

theorem size : 4 ≤ P.card := by
  by_contra! h
  have hn := card_pos.mpr H.ne
  apply (not_le_of_gt H.fails)
  change Bound dist P
  by_cases h₁ : P.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h₁
    exact one_point x
  exact at_most_three _ (by omega) (by omega)

/-- A minimum cannot decompose into smaller networks at a terminal. -/
theorem no_split {z : Plane} (ha : z ∈ A) (hb : z ∈ B) (he : A ∪ B = P)
    (la : A.card < P.card) (lb : B.card < P.card) :
    steiner dist P < steiner dist A + steiner dist B := by
  have h := span_join (d := dist) (fun _ _ => dist_nonneg) ha hb
  rw [he] at h
  apply H.fails.trans_le
  apply (mul_le_mul_of_nonneg_left h ratio_pos.le).trans
  rw [mul_add]
  exact add_le_add (H.smaller A ⟨z,ha⟩ la) (H.smaller B ⟨z,hb⟩ lb)

theorem internal_first_junction (x : Plane) (hx : x ∈ P) (p : Partition (P.erase x))
    (z : Plane) (opt : steiner dist P = p.price x z) : z ≠ x := by
  intro e
  subst z
  have hca : (insert x p.left).card < P.card := by
    have h := p.smaller.1
    rw [card_erase_of_mem hx] at h
    have := card_insert_le x p.left
    omega
  have hcb : (insert x p.right).card < P.card := by
    have h := p.smaller.2
    rw [card_erase_of_mem hx] at h
    have := card_insert_le x p.right
    omega
  have hc : insert x p.left ∪ insert x p.right = P := by
    rw [insert_union,union_insert,insert_idem,p.cover,insert_erase hx]
  have hs := H.no_split (mem_insert_self _ _) (mem_insert_self _ _) hc hca hcb
  simp only [Partition.price,rootedCost,dist_self,zero_add] at opt
  exact hs.ne opt

end LeastFailure

section Compactness
variable {V : Type*} [Fintype V]

def terminals (p : V → Plane) := univ.image p
def M (p : V → Plane) := span dist (terminals p)
def S (p : V → Plane) := steiner dist (terminals p)

theorem configurations_compact (i : V) (x : Plane) (L : ℝ) :
    IsCompact {p : V → Plane | p i = x ∧ S p ≤ L} := by
  have hn : (univ : Finset V).Nonempty := ⟨i, mem_univ _⟩
  have hS : Continuous (S (V := V)) := steiner_continuous univ hn
  apply (isCompact_closedBall (fun _ : V => x) L).of_isClosed_subset
  · exact (isClosed_eq (continuous_apply i) continuous_const).inter
      (isClosed_le hS continuous_const)
  · rintro p ⟨hi,hp⟩
    obtain ⟨T,sub,N⟩ := steiner_attained (hn.image p)
    have hL : 0 ≤ L := (N.nonneg (fun _ _ => dist_nonneg)).trans hp
    rw [mem_closedBall,dist_pi_le_iff hL]
    intro j
    rw [← hi]
    exact (N.diameter _ (sub (mem_image_of_mem p (mem_univ j))) _
      (sub (mem_image_of_mem p (mem_univ i)))).trans hp

structure PlanarMaximum (i : V) (p : V → Plane) : Prop where
  distinct : Function.Injective p
  minimal : LeastFailure (terminals p)
  maximal : ∀ q : V → Plane, q i = p i → S q ≤ S p →
    M q ≤ M p ∧ (M q = M p → energy q ≤ energy p)

/-- Lexicographic maximization on a compact feasible set. -/
theorem choose_maximum (i : V) (p : V → Plane)
    (inj : Function.Injective p) (h : LeastFailure (terminals p)) :
    ∃ q : V → Plane, PlanarMaximum i q := by
  have hn : (univ : Finset V).Nonempty := ⟨i,mem_univ _⟩
  let K := {q : V → Plane | q i = p i ∧ S q ≤ S p}
  have hp : p ∈ K := ⟨rfl,le_refl _⟩
  have hk : IsCompact K := configurations_compact i (p i) (S p)
  have hm : Continuous (M (V := V)) := span_continuous univ hn
  obtain ⟨u,hu,hum⟩ := hk.exists_isMaxOn ⟨p,hp⟩ hm.continuousOn
  have he : Continuous (energy (X := V)) :=
    continuous_finsetSum _ (fun j _ => (continuous_apply j).norm.pow 2)
  obtain ⟨q,⟨hq,hqu⟩,hqm⟩ := (hk.inter_right (isClosed_eq hm
    (continuous_const (y := M u)))).exists_isMaxOn ⟨u,hu,rfl⟩ he.continuousOn
  change M q = M u at hqu
  have hqf : S q < ratio * M q := by
    have h0 : M p ≤ M u := hum hp
    exact hq.2.trans_lt (h.fails.trans_le (mul_le_mul_of_nonneg_left (h0.trans_eq hqu.symm)
      ratio_pos.le))
  have hcard : (terminals p).card = (univ : Finset V).card :=
    card_image_iff.mpr (fun _ _ _ _ e => inj e)
  have hqcard : (terminals q).card = (terminals p).card := by
    apply le_antisymm (hcard ▸ card_image_le)
    by_contra! hl
    exact (not_le_of_gt hqf) (h.smaller _ (hn.image q) hl)
  refine ⟨q,?_,⟨hn.image q,hqf,fun T ht hl =>
    h.smaller T ht (hl.trans_eq hqcard)⟩,?_⟩
  · intro j k hjk
    exact (card_image_iff.mp (hqcard.trans hcard)) (mem_univ j) (mem_univ k) hjk
  · intro r hr hrS
    have hrK : r ∈ K := ⟨hr.trans hq.1,hrS.trans hq.2⟩
    exact ⟨(hum hrK).trans_eq hqu.symm,fun heq => hqm ⟨hrK,heq.trans hqu⟩⟩

theorem plane_maximum (h : ¬ PlaneInequality) :
    ∃ (P : Finset Plane) (i : ↥P) (p : ↥P → Plane), PlanarMaximum i p := by
  obtain ⟨P,H⟩ := least_failure h
  obtain ⟨x,hx⟩ := H.ne
  let i : ↥P := ⟨x,hx⟩
  have ht : terminals (fun z : ↥P => z.val) = P := by
    ext z; simp [terminals]
  obtain ⟨p,hp⟩ := choose_maximum i (fun z => z.val) Subtype.val_injective
    (by rw [ht]; exact H)
  exact ⟨P,i,p,hp⟩

end Compactness
end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X] [ProperSpace X]
  {A B C P Q : Finset X} {r : X}

theorem steiner_mono (hA : A.Nonempty) (h : A ⊆ B) : steiner dist A ≤ steiner dist B := by
  obtain ⟨_,hb,N⟩ := steiner_attained (hA.mono h)
  exact N.steiner_le (fun _ _ => dist_nonneg) (h.trans hb)

theorem steiner_join (ha : r ∈ A) (hb : r ∈ B) :
    steiner dist (A ∪ B) ≤ steiner dist A + steiner dist B := by
  obtain ⟨_,sa,M⟩ := steiner_attained (show A.Nonempty from ⟨r,ha⟩)
  obtain ⟨_,sb,N⟩ := steiner_attained (show B.Nonempty from ⟨r,hb⟩)
  exact (M.join N (sa ha) (sb hb)).steiner_le (fun _ _ => dist_nonneg) (union_subset_union sa sb)

theorem rooted_join (A B : Finset X) (r : X) :
    rootedCost (A ∪ B) r ≤ rootedCost A r + rootedCost B r := by
  unfold rootedCost
  have h := steiner_join (mem_insert_self r A) (mem_insert_self r B)
  rwa [insert_union,union_insert,insert_idem] at h

theorem rooted_pair (A B : Finset X) (r z : X) :
    rootedCost (A ∪ B) r ≤ dist r z + rootedCost A z + rootedCost B z := by
  linarith [rooted_move (A ∪ B) r z, rooted_join A B z]

theorem rooted_superset (h : A ⊆ B) (r : X) : rootedCost A r ≤ rootedCost B r :=
  steiner_mono (insert_nonempty _ _) (insert_subset_insert _ h)

omit [ProperSpace X] in
theorem rooted_empty (r : X) : rootedCost ∅ r = 0 := by
  refine le_antisymm ?_ (rooted_nonneg _ _)
  exact (Net.point r).steiner_le (fun _ _ => dist_nonneg) (by simp)

theorem add_site (A : Finset X) (r z : X) :
    rootedCost (insert r A) z ≤ dist r z + rootedCost A z := by
  have h := rooted_join {r} A z
  simpa [rooted_singleton,dist_comm z r] using h

/-- A leading positive edge in one of the branches rooted at z.
The leftover B may be empty. -/
def HasRay (z : X) (P : Finset X) (y : X) : Prop :=
  z ≠ y ∧ ∃ A B : Finset X, A ∪ B = P ∧
    dist z y + rootedCost A y + rootedCost B z ≤ rootedCost P z

omit [ProperSpace X] in
theorem HasRay.stem {z y : X} (hne : z ≠ y)
    (h : dist z y + rootedCost P y ≤ rootedCost P z) : HasRay z P y :=
  ⟨hne,P,∅,union_empty _,by simpa [rooted_empty]⟩

omit [ProperSpace X] in
theorem HasRay.here {z y : X} (hne : z ≠ y) : HasRay z {y} y :=
  .stem hne (by simp [rooted_singleton])

theorem HasRay.left {z y : X} (ray : HasRay z A y)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) :
    HasRay z (A ∪ B) y := by
  obtain ⟨hn,C,D,rfl,hl⟩ := ray
  exact ⟨hn,C,D ∪ B,(union_assoc _ _ _).symm,by linarith [rooted_join D B z]⟩

theorem ray_exists (hp : P.Nonempty) (hr : r ∉ P) : ∃ y, HasRay r P y := by
  induction P using Finset.strongInductionOn
  rename_i P ih
  by_cases hn : 2 ≤ P.card
  · obtain ⟨p,z,he,_⟩ := steiner_recursion hn r
    by_cases hz : r = z
    · subst z
      have hs : p.left ⊆ P := subset_union_left.trans p.sub
      obtain ⟨y,hy⟩ := ih p.left (ssubset_iff_of_subset hs |>.mpr (by
        obtain ⟨x,hx⟩ := p.second
        exact ⟨x,p.sub (mem_union_right _ hx),fun h => disjoint_left.mp p.apart h hx⟩))
          p.first (fun h => hr (hs h))
      simp only [Partition.price,dist_self,zero_add] at he
      have ht : rootedCost p.left r + rootedCost p.right r ≤ rootedCost (p.left ∪ p.right) r :=
        he.ge.trans_eq (congrArg (fun Q => rootedCost Q r) p.cover.symm)
      exact ⟨y,by simpa only [p.cover] using hy.left ht⟩
    · refine ⟨z,HasRay.stem hz ?_⟩
      have h := rooted_join p.left p.right z
      rw [p.cover] at h
      rw [he,Partition.price]
      linarith
  · have := card_pos.mpr hp
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
    exact ⟨y,HasRay.here (by simpa using hr)⟩

/-- If two branches share an optimal root, their two leading edges
cannot be shortened by moving the pair to any new common junction. -/
theorem HasRay.compare {z u v : X} (hu : HasRay z A u) (hv : HasRay z B v)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) (w : X) :
    dist z u + dist z v ≤ dist z w + dist w u + dist w v := by
  obtain ⟨_,C,D,rfl,h1⟩ := hu
  obtain ⟨_,F,G,rfl,h2⟩ := hv
  rw [show (C ∪ D) ∪ (F ∪ G) = (C ∪ F) ∪ (D ∪ G) by ac_rfl] at tight
  linarith only [h1,h2,tight,rooted_join (C ∪ F) (D ∪ G) z,rooted_join D G z,
    rooted_pair C F z w,rooted_move C w u,rooted_move F w v]

/-- Equality in subadditivity propagates to a selected pair. -/
theorem tight_left {z : X}
    (h : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z) :
    rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z := by
  linarith only [h,rooted_join (A ∪ B) C z]

theorem tight_drop {z : X}
    (h : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z) :
    rootedCost (A ∪ B) z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z :=
  (add_le_add (rooted_join A B z) le_rfl).trans h

end GilbertPollak
end
