# The Steiner ratio of the Euclidean plane is √3/2

**Adam Henriksson**

[Preprint and Lean sources · v3](https://zenodo.org/records/25219998) · [Formal statement](Challenge.lean) · [Proof](Solution.lean) · [Verification](VERIFICATION.md)

## The Gilbert–Pollak conjecture

Let $P$ be a finite subset of the Euclidean plane. Write $M(P)$ for the minimum length of a spanning tree on $P$. Allowing additional vertices gives the Steiner cost

$$
S(P) = \inf\lbrace M(Q) \mid P \subseteq Q \subseteq \mathbb R^2,\ Q \text{ finite}\rbrace.
$$

**Theorem 1.** For every such $P$ with $|P|\ge 2$,

$$
S(P) \ge \frac{\sqrt{3}}{2} M(P).
$$

For the three vertices of an equilateral triangle of side $s\gt 0$, the costs are $M(P)=2s$ and $S(P)=\sqrt{3}s$. Two sides form a minimum spanning tree. The three segments from the centre to the vertices realize the Steiner minimum. Consequently,

$$
\min_{P\subseteq\mathbb R^2,\ 2\le |P|\lt\infty}
\frac{S(P)}{M(P)} = \frac{\sqrt{3}}{2}.
$$

The result determines the largest proportional saving possible when junctions may be placed anywhere in the plane. The equality statement covers every equilateral triangle without asserting that these exhaust the minimizers.

## Formal statement

[Challenge.lean](Challenge.lean) imports only Mathlib. The points are elements of `EuclideanSpace ℝ (Fin 2)`. A tree is a finite simple graph satisfying `SimpleGraph.IsTree`. Its length is the sum of Euclidean distances over its unordered edges, counted once each. The two infima in `mst` and `smt` range over trees on the given set and on arbitrary finite supersets, respectively. There is no bound on the number of auxiliary vertices and no general-position hypothesis.

The following declarations in the `SteinerRatio` namespace are compared against [Solution.lean](Solution.lean).

| Declaration | Mathematical content |
| --- | --- |
| `theorem_one` | The inequality $M(P)\le (2/\sqrt{3})S(P)$, the two equilateral costs and equality, attainment of the minimum ratio, and the value of its infimum. |
| `mst_attained` | Every nonempty finite terminal set admits a tree attaining $M(P)$. |
| `smt_attained` | For every nonempty finite terminal set, some finite superset admits a tree attaining $S(P)$. |
| `mst_pos` | For at least two terminals, $M(P)\gt 0$, so the quotient has positive denominator. |

Multiplication by $\sqrt{3}/2\gt 0$ gives the displayed form of Theorem 1. The proof also gives `best_constant`, an equivalent formulation using only connected graphs and trees. The only hypotheses in the principal result concern the terminal set and, in the equality clause, the three side lengths. No geometric lemma enters as an axiom.

## Proof

**Marks on a disk.** Give a triangulated polygonal disk its intrinsic distance $d$. For two vertex labels, take the least possible largest step in a chain joining them. The chain may pass through any vertex, including an unmarked one. For example, on three collinear sites at $0,1,2$ with only the endpoints marked, the bottleneck distance is $1$. Computing distances before restricting to the marks keeps the ambient metric fixed when a tree splits at a marked vertex. The formalization uses the equivalent maximum over separating cuts of the least crossing distance. When all labels are marked, the spanning cost agrees with the ordinary minimum spanning cost.

**Extremal configurations.** Theorem 2 bounds the spanning cost on the marks in this bottleneck metric by $2/\sqrt{3}$ times their intrinsic Steiner cost. The proof treats collapses and changes of diagonal before considering a regular extremal counterexample. Linear variations give a lower bound for the number of active pairs. Their noncrossing property gives the matching upper bound. Equality forces a common active length and places the developed labels on a triangular lattice. Restricting lattice weights to intrinsic balls separates distinct labels with the same planar image. The resulting estimate contradicts extremality.

**Passage to the plane.** A finite planar network lifts one segment at a time to a disk assembled from triangles with no other sites in them. A nonexpansive map of the labels onto the terminals sends the auxiliary sites to a fixed terminal. The marked inequality now bounds the length of each competing network. Taking the infimum and using the equilateral construction gives the sharp constant.

| Preprint | Selected proof declarations |
| --- | --- |
| §2, bottleneck distances | [`Weights.full`](GilbertPollak/ExtremalFamilies.lean) · [`Weights.marked_map`](GilbertPollak/Complexes.lean) |
| §§3–5, degenerations and variations | [`polygon_regular_counterexample`](GilbertPollak/Diagonals.lean) · [`Family.Maximum.motions`](GilbertPollak/Junctions.lean) |
| Proposition 9 and Lemma 10 | [`Family.Maximum.saturate`, `Lift.lower` and `Family.Maximum.impossible`](GilbertPollak/MarkedExtrema.lean) |
| Theorem 2 | [`Polygon.all_marks` and `marked_polygon`](GilbertPollak/MarkedPolygon.lean) |
| §§7–8, network lift | [`Sheet.travel`, `lift_plane_net`, `Carries.bound` and `all_plane_networks`](GilbertPollak/Lifting.lean) |
| §8, graph costs | [`Net.toTree`, `TreePrice.toNet`, `graphSpan_eq` and `graphSteiner_eq`](GilbertPollak/GraphCosts.lean) |

The intermediate disk theorem uses a pseudometric for degenerate faces and assumes a nonempty set of marks. For the empty marking both costs are zero by convention. In §8 the paper chooses one lift per terminal. The Lean proof marks all labels on the lifted network that develop to terminals. Surjectivity on the marks suffices for the comparison. The auxiliary network cost counts repeated edge occurrences. Passing to a spanning tree cannot increase length, and the converse representation recovers both tree infima. These conventions leave the planar statement unchanged.

## Versions

| Zenodo record | Record created (UTC) | Lean 4 proof |
| --- | --- | --- |
| [v1](https://zenodo.org/records/25110118) | 2026-12-12 02:00:18.484578 | No |
| [v2](https://zenodo.org/records/25132127) | 2026-12-12 17:21:07.344376 | Yes |
| [v3](https://zenodo.org/records/25219998) | 2026-12-15 03:07:52.439590 | Yes |

All three versions state the marked disk inequality as Theorem 2. The v2 and v3 archives contain identical copies of the main proof file, `GilbertPollak.lean`, and the kernel replay file, `Replay.lean`. The present formalization adapts the Lean project deposited with [v3](https://doi.org/10.5281/zenodo.25219998).

## Mathematical context

[Gilbert and Pollak (1968)](https://doi.org/10.1137/0116001) formulated the extremal problem for the two tree lengths. [Du and Hwang (1992)](https://doi.org/10.1007/BF01758755) proposed a reduction to the triangular lattice. A difficulty arises when a tree splits at a terminal, since a polygon associated with a component can extend outside the original polygon. [Ivanov and Tuzhilin (2012)](https://doi.org/10.1007/s00453-011-9508-3) discuss the gap. The intrinsic treatment follows [de Wet (2008), Chapter 7](https://hdl.handle.net/10500/1981). Allowing an arbitrary marking and computing the bottleneck distances on the entire disk address the splitting step.

[Ke et al. (2026)](https://proceedings.mlr.press/v306/ke26a.html) and [Tomar (2026)](https://hexagonmath.org/2611.00379v2) obtained lower bounds of $0.8559$ and $0.8564$ by local estimates. [Tomar’s Lean development](https://github.com/tejasvi/steiner-ratio-bound/tree/99f1d7369809171ee9d495ba15c58fa4e2d3cc59) checks a certificate and derives the latter bound under geometric hypotheses.

Ji Zeng’s [*On the Steiner ratio conjecture of Gilbert and Pollak*](https://hexagonmath.org/2612.01790v1), posted on Hexagon on 13 December 2026, gives a separate proposed proof of the sharp inequality.

## Formalization and review

The v3 preprint records AI assistance in the research, programs and drafting, with the principal AI contribution to the proof from GPT-6.3 Astra. OpenAI Codex adapted the deposited Lean 4.19.0 sources to Lean 4.35.0, organized the modules, prepared the Comparator declarations and submission materials, and performed local checks. Independent mathematical review remains pending.

[Reproduction instructions](VERIFICATION.md) · [Project metadata and bibliography](formalization.yaml) · [CC BY 4.0](LICENSE)
