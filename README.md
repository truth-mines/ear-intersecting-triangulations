# Exact Ear-Intersecting Kalai–Meagher Conjecture for Polygon Triangulations (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization resolving the **exact ear-intersecting case of the Kalai–Meagher conjecture** with full ear-star uniqueness for every convex $n$-gon with $n \ge 4$. It settles the primary open problem of Imre Leader and Ta Sheng Tan, *Some results on intersecting families of triangulations* ([`arXiv:2610.39116v1`](https://arxiv.org/abs/2610.39116)), tightening their Theorem 3 upper bound $T_{n-1} + T_{n-3} = \left(\frac{17}{16} + o(1)\right) T_{n-1}$ to the sharp bound $T_{n-1} = C_{n-3}$ for every $n \ge 4$:

1. **Exact Upper Bound (`EarIntersectingTriangulations.earIntersecting_card_le`):**
   For every $n \ge 4$, let $\mathcal{T}_n$ (`Triangulation n`) be the set of triangulations of a convex $n$-gon ($|\mathcal{T}_n| = T_n = C_{n-2}$), represented as $(n-3)$-element sets of pairwise non-crossing internal chords. Call a chord an *ear* (`IsEar`) if its endpoints lie at cyclic distance $2$ (cutting off a single apex vertex). For every *ear-intersecting* family $\mathcal{F} \subseteq \mathcal{T}_n$ (`IsEarIntersecting fam`, meaning every two triangulations in $\mathcal{F}$ share at least one ear chord),

   $$|\mathcal{F}| \le C_{n-3} = T_{n-1}.$$

2. **Full Ear-Star Uniqueness (`EarIntersectingTriangulations.earIntersecting_card_eq_iff`):**
   Equality $|\mathcal{F}| = C_{n-3}$ holds if and only if $\mathcal{F}$ is the *full ear-star* of some ear chord $e$ (`IsEar e ∧ IsEarStar e fam`), i.e., $\mathcal{F} = \{T \in \mathcal{T}_n : e \in T\}$.

Lean 4.35.0 verifies every proof with zero `sorry` outside [`Challenge.lean`](Challenge.lean), zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope note:** This formalization resolves the **ear-intersecting** case of the Kalai–Meagher conjecture for all $n \ge 4$. The **general diagonal-intersecting** Kalai–Meagher conjecture (where pairs of triangulations may share an arbitrary internal diagonal, not necessarily an ear) remains open.

## Mathematical context and novelty boundary

- **Kalai–Meagher Conjecture (2012):** Gil Kalai ([MathOverflow #114646](https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations); also studied by Karen Meagher) asked whether the largest diagonal-intersecting family of triangulations of a convex $n$-gon has size $T_{n-1} = C_{n-3}$, attained by the full star of an ear chord. Olarte, Santos, Spreer, and Stump ([*J. Combin. Theory Ser. A* 172, 2020](https://doi.org/10.1016/j.jcta.2019.105205); [`arXiv:1710.02518`](https://arxiv.org/abs/1710.02518)) proved the general diagonal-intersecting bound for $n \le 7$ and verified it computationally up to $n = 9$; computational SAT/DRAT verification has also been carried out at $n = 10$. The general diagonal-intersecting conjecture for all $n$ remains open.
- **Leader and Tan (2026):** Leader and Tan ([`arXiv:2610.39116v1`](https://arxiv.org/abs/2610.39116)) proved $|\mathcal{F}| \le T_{n-1}$ when all intersections occur on diagonals incident to a fixed vertex (Theorem 1) or on any set of $n - 1$ ears (Theorem 2), and proved $|\mathcal{F}| \le T_{n-1} + T_{n-3}$ for general ear-intersecting families (Theorem 3), highlighting the removal of the $T_{n-3}$ error term as their main open problem.
- **Classical building blocks reproved internally (not claimed as novel):**
  Supporting modules reprove exact Catalan triangulation counts (`card_triangulation_eq`, `card_earStar`), Peter Borg's compressed hereditary cross-intersection theorem ([*Bull. Lond. Math. Soc.* 47(2), 2015](https://doi.org/10.1112/blms/bdu110); [`arXiv:1402.3969`](https://arxiv.org/abs/1402.3969), Theorem 2.1), Frankl's left-shift compression and reflection injection (Frankl 1987), and Kruskal–Katona complementary-level shadow bounds (on top of Mathlib's `Finset.iterated_kk` and `Finset.kruskal_katona_lovasz_form`). None of these classical tools is claimed as novel.
- **What is new here:**
  An elementary, purely discrete proof (avoiding integral representations and analytic asymptotics) that removes the $T_{n-3}$ error term from Leader–Tan Theorem 3 and establishes full ear-star uniqueness for every $n \ge 4$:
  1. **Discrete Catalan-Difference Weights (`CatalanWeights.lean`):** Exact 3-term discrete recurrence for the iterated forward-difference ear-avoidance weights $w(s, a) = \Delta^a C_s$ and simultaneous positivity/ratio envelopes yielding $7 w(s, a) \le 3 w(s, a + 1)$ for $s \ge 1$, $s + a \ge 7$, together with the level-shift identity $w_A(r) = w_H(r - 1)$ and all finite Catalan inequalities for $n \ge 15$.
  2. **Non-Crossing Cube Bounds (`CrossIntersection.lean`, `KruskalBounds.lean`):** Weighted Borg product bound via Abel summation, Frankl reflection injection with the one-by-one left-shift degree dichotomy, high-degree strict bound ($n \ge 6$), and shifted-level sum bound ($n \ge 15$).
  3. **Direct Ear Compression and Parity-Aware Range-Cover (`Polygon.lean`, `EarCompression.lean`):** Exact Catalan ear-avoidance fiber counts, bidirectional adjacent ear-swap bijections (`earSwapEquiv`, `adjEarSwap`), and single-move non-maximal ear compression (`earCompress`) directly on triangulation families, preserving cardinality identically and closing the low-degree regime for all $n \ge 15$.
  4. **Exact Small-Polygon Closure (`Main.lean`):** Direct characterization for $n \in \{4, 5\}$ and minimum-ear double counting / star-union bounds for $6 \le n \le 14$ (including exact half-ear counts for hexagons and octagons, and a 5-ear augmentation contradicting the middle-degree convexity bound at $n = 14$).

## Compared headline theorems

[`comparator.json`](comparator.json) compares the two public theorems in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean):

- `EarIntersectingTriangulations.earIntersecting_card_le` — Sharp upper bound `fam.card ≤ catalan (sides - 3)` for every convex `sides`-gon (`4 ≤ sides`) and every ear-intersecting family `fam`.
- `EarIntersectingTriangulations.earIntersecting_card_eq_iff` — Full ear-star uniqueness `fam.card = catalan (sides - 3) ↔ ∃ ear, IsEar ear ∧ IsEarStar ear fam` for every `4 ≤ sides` and every ear-intersecting family `fam`.

## Repository layout

| File | Role |
|---|---|
| [`Challenge.lean`](Challenge.lean) | Minimal Mathlib-only definitions (`Chord`, `ChordsCross`, `IsEar`, `Triangulation`, `IsEarIntersecting`, `IsEarStar`) and the two compared headline theorems (92 lines) |
| [`Solution.lean`](Solution.lean) | Solution root importing `EarIntersectingTriangulations` for Palomar Comparator |
| [`EarIntersectingTriangulations/ChallengeDefs.lean`](EarIntersectingTriangulations/ChallengeDefs.lean) | Byte-identical header and shared core definitions mirroring `Challenge.lean` |
| [`EarIntersectingTriangulations/CatalanWeights.lean`](EarIntersectingTriangulations/CatalanWeights.lean) | `polyTriangCount`, `earAvoidWeight`, `cubeWeight`, `withEarWeight`, `avoidEarWeight`, 3-term discrete recurrence, ratio envelopes, and Catalan inequalities |
| [`EarIntersectingTriangulations/CrossIntersection.lean`](EarIntersectingTriangulations/CrossIntersection.lean) | Left-shifting, Borg's cross-intersection theorem, weighted Abel-summation product bound, Frankl reflection injection, and left-shift degree dichotomy |
| [`EarIntersectingTriangulations/KruskalBounds.lean`](EarIntersectingTriangulations/KruskalBounds.lean) | Kruskal–Katona complementary-level bounds, high-degree strict bound, and shifted-level sum bound on non-crossing ear cubes |
| [`EarIntersectingTriangulations/Polygon.lean`](EarIntersectingTriangulations/Polygon.lean) | Cyclic arithmetic, rotational equivalences, `allEars`, `earStar`, `IsEar`/`IsEarIntersecting`/`IsEarStar` bridges, exact Catalan triangulation and fiber counts, adjacent ear-swap bijection, and half-ear counts |
| [`EarIntersectingTriangulations/EarCompression.lean`](EarIntersectingTriangulations/EarCompression.lean) | Direct triangulation-level ear compression (`adjEarSwap`, `earCompress`), cross-intersection reductions, pair-intersection corollary, range-cover bounds, and low-degree large-$n$ proof ($n \ge 15$) |
| [`EarIntersectingTriangulations/Main.lean`](EarIntersectingTriangulations/Main.lean) | Middle-degree strict bound, small-$n$ closure ($4 \le n \le 14$), combined theorem, and the two compared headline theorems |
| [`comparator.json`](comparator.json) | Palomar Comparator configuration |
| [`formalization.yaml`](formalization.yaml) | Structured formalization metadata (v0.4) |

## Verification

Build the full library and run Palomar Comparator locally (requires Lean `v4.35.0` and `bwrap`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
