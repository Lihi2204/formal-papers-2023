module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenDefs
import Papers.arxiv_2304_00716.ForbiddenHT

/-!
# Induced-Subgraph Exclusions for $J_1..J_4$ and $L_1, L_2, L_4$, and the $L_3$ Bound Analysis

This module applies the Courant–Fischer diagonal-dominance certificates and the Ning–Zhai +
Cauchy-interlacing exclusion engine to forbid the induced subgraphs $J_1, J_2, J_3, J_4$ and
$L_1, L_2, L_4$ in every triangle-free graph `G` of size `m ≥ 258` satisfying
$\sqrt{m - 5 / 2} < \rho(G) < \sqrt{m - 37 / 20}$, and analyzes the displayed numerical bound
for $L_3$ (`arXiv:2304.00716v2`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2304_00716.isEmpty_embedding_graphJ1` ..
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphJ4`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphJ1234`: exclusion of $J_1, J_2, J_3, J_4$.
* `Papers.arxiv_2304_00716.isEmpty_embedding_graphL1`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphL2`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphL4`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphL124`: exclusion of $L_1, L_2, L_4$.
* `Papers.arxiv_2304_00716.adjEigenvalues_graphL3_bounds`,
  `Papers.arxiv_2304_00716.appendix_L3_inequality_false`,
  `Papers.arxiv_2304_00716.appendix_L3_inequality_false_258`,
  `Papers.arxiv_2304_00716.appendix_L3_inequality_iff`: certified non-zero eigenvalue bounds for
  $L_3$ and sharp characterization showing that
  $\frac{5005}{1000}\sqrt{m - 5 / 2} - 5\sqrt{m - 37 / 20} - \frac{3412}{1000}$ is strictly
  positive iff $m \ge 466323$ (`appendix_L3_inequality_iff`, covering all $m \ge 4.7 \times 10^5$)
  and strictly negative for $258 \le m \le 466322$ (`appendix_L3_inequality_false` on
  $258 \le m \le 465670$ and `appendix_L3_inequality_false_258` at $m = 258$).

## Source correspondence

* Lemma 3.4 and Appendix A (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3,
  lines 993–1004, and Appendix A, Proof of Lemma 3.4):
  `isEmpty_embedding_graphJ1` .. `isEmpty_embedding_graphJ4`, `isEmpty_embedding_graphJ1234`.
* Lemma 3.5, Table 4, and Appendix A (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3,
  lines 1009–1022, and Appendix A, Proof of Lemma 3.5):
  `isEmpty_embedding_graphL1`, `isEmpty_embedding_graphL2`, `isEmpty_embedding_graphL4`,
  `isEmpty_embedding_graphL124`, `adjEigenvalues_graphL3_bounds`,
  `appendix_L3_inequality_false`, `appendix_L3_inequality_false_258`,
  `appendix_L3_inequality_iff`.

## Formalization notes

* In `arXiv:2304.00716v2` (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3 and Appendix A,
  Proof of Lemma 3.5), the exclusion argument for $L_3$ explicitly assumes $m \ge 4.7 \times 10^5$
  and derives $5.005\sqrt{m - 2.5} - 5\sqrt{m - 1.85} - 3.412 > 0$. Both the individual eigenvalue
  bounds for $L_3$ (`adjEigenvalues_graphL3_bounds`) and this inequality hold on the stated range
  (with sharp integer threshold $m \ge 466323$ proved in `appendix_L3_inequality_iff`), whereas
  the displayed expression is strictly negative on $258 \le m \le 466322$
  (`appendix_L3_inequality_false` on $258 \le m \le 465670$ and `appendix_L3_inequality_false_258`
  at $m = 258$). The remaining three graphs $L_1, L_2, L_4$ are already excluded for all
  $m \ge 258$ (`isEmpty_embedding_graphL124`), and `ForbiddenL3.lean` strengthens the $L_3$
  exclusion down to all even $m \ge 258$ via local structure and Perron-vector bounds.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix

/-! ### Exclusion of $J_1, J_2, J_3, J_4$ -/

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $J_1$ as an induced subgraph. -/
theorem isEmpty_embedding_graphJ1 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphJ1 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphJ1
    (by decide) ![12682, 6178, 4204] ![8955, 16178] 19446 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 12682 (Matrix.of ![![-530, -278], ![-413, 113],
        ![-359, 421], ![-359, 421], ![-413, 113], ![-314, -578], ![-146, -456]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![-53, -28, 0], ![-41, 11, 60],
        ![-36, 42, 37], ![-36, 42, -37], ![-41, 11, -60], ![-31, -58, 0],
        ![-15, -46, 0]]) (by decide)
    · exact certify_pos_eigenvalue _ 4204 (Matrix.of ![![-5301, -2777, 0, -4733],
        ![-4132, 1131, 6015, -2205], ![-3588, 4212, 3717, 3805], ![-3588, 4212, -3717, 3805],
        ![-4132, 1131, -6015, -2205], ![-3143, -5784, 0, 2419],
        ![-1461, -4560, 0, 5750]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 8955 (Matrix.of ![![-37, 0, 190], ![100, -112, -119],
        ![-53, 180, 40], ![-53, -180, 40], ![100, 112, -119], ![-167, 0, -133],
        ![187, 0, 68]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![0, 63], ![-37, -40], ![60, 13],
        ![-60, 13], ![37, -40], ![0, -44], ![0, 23]]) (by decide)
  · exact certify_neg_eigenvalue _ 19446
      (Matrix.of ![![190], ![-119], ![40], ![40], ![-119], ![-133], ![68]]) (by decide)
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $J_2$ as an induced subgraph. -/
theorem isEmpty_embedding_graphJ2 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphJ2 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphJ2
    (by decide) ![12237, 6178, 5650] ![9421, 16178] 24013 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 12237 (Matrix.of ![![443, 100], ![346, 163],
        ![443, 100], ![285, 446], ![285, 446], ![500, -487], ![196, -398],
        ![196, -398]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![44, 10, -60], ![35, 16, 0],
        ![44, 10, 60], ![28, 45, 37], ![28, 45, -37], ![50, -49, 0], ![20, -40, 0],
        ![20, -40, 0]]) (by decide)
    · exact certify_pos_eigenvalue _ 5650 (Matrix.of ![![1328, 300, -1805, -563],
        ![1039, 490, 0, -1992], ![1328, 300, 1805, -563], ![854, 1339, 1115, 1295],
        ![854, 1339, -1115, 1295], ![1499, -1462, 0, 379], ![587, -1195, 0, 670],
        ![587, -1195, 0, 670]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 9421 (Matrix.of ![![741, 1115, -1334],
        ![-1573, 0, 1111], ![741, -1115, -1334], ![-382, 1805, 392], ![-382, -1805, 392],
        ![1256, 0, 1701], ![-1333, 0, -708], ![-1333, 0, -708]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![37, -44], ![0, 37], ![-37, -44],
        ![60, 13], ![-60, 13], ![0, 57], ![0, -24], ![0, -24]]) (by decide)
  · exact certify_neg_eigenvalue _ 24013
      (Matrix.of ![![-44], ![37], ![-44], ![13], ![13], ![57], ![-24], ![-24]]) (by decide)
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $J_3$ as an induced subgraph. -/
theorem isEmpty_embedding_graphJ3 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphJ3 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphJ3
    (by decide) ![13622, 6900, 6178, 6178] ![2734, 16178, 16178] 26793 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 13622 (Matrix.of ![![1363, -406], ![940, -595],
        ![1363, -406], ![717, -1119], ![717, -1119], ![1149, 581], ![1149, 581],
        ![604, 1603], ![604, 1603]]) (by decide)
    · exact certify_pos_eigenvalue _ 6900 (Matrix.of ![![4545, -1352, -1640],
        ![3134, -1985, -4751], ![4545, -1352, -1640], ![2391, -3730, 5294],
        ![2391, -3730, 5294], ![3828, 1936, -837], ![3828, 1936, -837],
        ![2014, 5342, 2702], ![2014, 5342, 2702]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![45, -14, -16, 60],
        ![31, -20, -48, 0], ![45, -14, -16, -60], ![24, -37, 53, -37], ![24, -37, 53, 37],
        ![38, 19, -8, 6], ![38, 19, -8, -6], ![20, 53, 27, 4], ![20, 53, 27, -4]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![45, -14, -16, 60, 6],
        ![31, -20, -48, 0, 0], ![45, -14, -16, -60, -6], ![24, -37, 53, -37, -4],
        ![24, -37, 53, 37, 4], ![38, 19, -8, 6, -60], ![38, 19, -8, -6, 60],
        ![20, 53, 27, 4, -37], ![20, 53, 27, -4, 37]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 2734 (Matrix.of ![![-291, 1, 1115, 1466],
        ![2129, 0, 0, -1094], ![-291, -1, -1115, 1466], ![229, 1, 1805, -398],
        ![229, -1, -1805, -398], ![-1139, 1115, -1, -1218], ![-1139, -1115, 1, -1218],
        ![894, -1805, 1, 331], ![894, 1805, -1, 331]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![0, 37, 49], ![0, 0, -36],
        ![0, -37, 49], ![0, 60, -13], ![0, -60, -13], ![37, 0, -41], ![-37, 0, -41],
        ![-60, 0, 11], ![60, 0, 11]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![37, 49], ![0, -36], ![-37, 49],
        ![60, -13], ![-60, -13], ![0, -41], ![0, -41], ![0, 11], ![0, 11]]) (by decide)
  · exact certify_neg_eigenvalue _ 26793
      (Matrix.of ![![147], ![-109], ![147], ![-40], ![-40], ![-122], ![-122], ![33], ![33]])
      (by decide)
  · norm_num [Fin.sum_univ_four, Fin.sum_univ_three]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $J_4$ as an induced subgraph. -/
theorem isEmpty_embedding_graphJ4 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphJ4 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphJ4
    (by decide) ![13798, 8268, 6701, 3380] ![4060, 12088, 17262] 29560 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 13798 (Matrix.of ![![-990, -808], ![-1102, -545],
        ![-1102, -545], ![-990, -808], ![-642, -1171], ![-1306, 601], ![-1306, 601],
        ![-627, 1582], ![-627, 1582]]) (by decide)
    · exact certify_pos_eigenvalue _ 8268 (Matrix.of ![![-33, -27, 57], ![-37, -18, 12],
        ![-37, -18, -12], ![-33, -27, -57], ![-21, -39, 0], ![-44, 20, 35], ![-44, 20, -35],
        ![-21, 53, 19], ![-21, 53, -19]]) (by decide)
    · exact certify_pos_eigenvalue _ 6701 (Matrix.of ![![-3299, -2694, 5698, -2175],
        ![-3675, -1817, 1191, 4260], ![-3675, -1817, -1191, 4260],
        ![-3299, -2694, -5698, -2175], ![-2141, -3905, 0, -6489],
        ![-4353, 2004, 3521, 771], ![-4353, 2004, -3521, 771],
        ![-2091, 5273, 1927, -2339], ![-2091, 5273, -1927, -2339]]) (by decide)
    · exact certify_pos_eigenvalue _ 3380 (Matrix.of ![![-99, -81, 171, -65, 71],
        ![-110, -55, 36, 128, 139], ![-110, -55, -36, 128, -139],
        ![-99, -81, -171, -65, -71], ![-64, -117, 0, -195, 0],
        ![-131, 60, 106, 23, -115], ![-131, 60, -106, 23, 115],
        ![-63, 158, 58, -70, -86], ![-63, 158, -58, -70, 86]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 4060 (Matrix.of ![![81, -578, 1560, -859],
        ![-1096, 1056, -390, 1150], ![-1096, -1056, -390, -1150],
        ![81, 578, 1560, 859], ![-397, 0, -1808, 0], ![1461, -357, -496, 1391],
        ![1461, 357, -496, -1391], ![-1039, 1709, 182, -711],
        ![-1039, -1709, 182, 711]]) (by decide)
    · exact certify_neg_eigenvalue _ 12088 (Matrix.of ![![-193, 520, -286],
        ![352, -130, 383], ![-352, -130, -383], ![193, 520, 286], ![0, -603, 0],
        ![-119, -165, 464], ![119, -165, -464], ![570, 61, -237],
        ![-570, 61, 237]]) (by decide)
    · exact certify_neg_eigenvalue _ 17262 (Matrix.of ![![52, -29], ![-13, 38], ![-13, -38],
        ![52, 29], ![-60, 0], ![-17, 46], ![-17, -46], ![6, -24], ![6, 24]]) (by decide)
  · exact certify_neg_eigenvalue _ 29560
      (Matrix.of ![![-14], ![19], ![-19], ![14], ![0], ![23], ![-23], ![-12], ![12]]) (by decide)
  · norm_num [Fin.sum_univ_four, Fin.sum_univ_three]

/-- Combined exclusion of $\{J_1, J_2, J_3, J_4\}$ for triangle-free graphs in the spectral window
`√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)` (`258 ≤ m`). -/
theorem isEmpty_embedding_graphJ1234 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphJ1 ↪g G) ∧ IsEmpty (graphJ2 ↪g G) ∧
      IsEmpty (graphJ3 ↪g G) ∧ IsEmpty (graphJ4 ↪g G) :=
  ⟨isEmpty_embedding_graphJ1 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphJ2 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphJ3 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphJ4 hcf hm_eq hm hlo hhi⟩

/-! ### Exclusion of $L_1, L_2, L_4$ -/

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $L_1$ as an induced subgraph. -/
theorem isEmpty_embedding_graphL1 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphL1 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphL1
    (by decide) ![11560, 6178, 5223] ![7901, 16178] 28387 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 11560 (Matrix.of ![![-1357, -247], ![-1194, 861],
        ![-1357, -247], ![-696, -1580], ![-696, -1580], ![-1194, 861], ![-920, -427],
        ![-809, 1489]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![-45, -8, -60], ![-40, 29, 0],
        ![-45, -8, 60], ![-23, -53, 37], ![-23, -53, -37], ![-40, 29, 0], ![-31, -14, 0],
        ![-27, 50, 0]]) (by decide)
    · exact certify_pos_eigenvalue _ 5223 (Matrix.of ![![-1357, -247, -1805, -534],
        ![-1194, 861, 0, 323], ![-1357, -247, 1805, -534], ![-696, -1580, 1115, 1119],
        ![-696, -1580, -1115, 1119], ![-1194, 861, 0, 323], ![-920, -427, 0, -2045],
        ![-809, 1489, 0, 1238]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 7901 (Matrix.of ![![-67, 112, 137], ![-77, 0, -128],
        ![-67, -112, 137], ![37, 180, -36], ![37, -180, -36], ![-77, 0, -128],
        ![169, 0, -96], ![194, 0, 90]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![37, 46], ![0, -43], ![-37, 46],
        ![60, -12], ![-60, -12], ![0, -43], ![0, -32], ![0, 30]]) (by decide)
  · exact certify_neg_eigenvalue _ 28387
      (Matrix.of ![![46], ![-43], ![46], ![-12], ![-12], ![-43], ![-32], ![30]]) (by decide)
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $L_2$ as an induced subgraph. -/
theorem isEmpty_embedding_graphL2 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphL2 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphL2
    (by decide) ![12046, 6415, 6178] ![2532, 7003, 16178] 26457 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 12046 (Matrix.of ![![-413, 117], ![-483, -328],
        ![-413, 117], ![-236, 571], ![-236, 571], ![-419, -102], ![-328, -357],
        ![-175, -272]]) (by decide)
    · exact certify_pos_eigenvalue _ 6415 (Matrix.of ![![-1240, 351, -150],
        ![-1449, -985, 1206], ![-1240, 351, -150], ![-707, 1714, 420],
        ![-707, 1714, 420], ![-1258, -306, -1723], ![-983, -1071, -805],
        ![-526, -817, 1880]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![-41, 12, -5, 60],
        ![-48, -33, 40, 0], ![-41, 12, -5, -60], ![-24, 57, 14, -37],
        ![-24, 57, 14, 37], ![-42, -10, -57, 0], ![-33, -36, -27, 0],
        ![-18, -27, 63, 0]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 2532 (Matrix.of ![![-1044, -480, 1115, 1223],
        ![42, -1427, 0, -1562], ![-1044, -480, -1115, 1223], ![833, 282, 1805, -335],
        ![833, 282, -1805, -335], ![-610, 1481, 0, -1339], ![2243, -77, 0, 1096],
        ![-165, 2036, 0, 590]]) (by decide)
    · exact certify_neg_eigenvalue _ 7003 (Matrix.of ![![-160, 372, 408],
        ![-476, 0, -521], ![-160, -372, 408], ![94, 602, -112], ![94, -602, -112],
        ![494, 0, -446], ![-26, 0, 365], ![679, 0, 197]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![37, 41], ![0, -52], ![-37, 41],
        ![60, -11], ![-60, -11], ![0, -45], ![0, 37], ![0, 20]]) (by decide)
  · exact certify_neg_eigenvalue _ 26457
      (Matrix.of ![![41], ![-52], ![41], ![-11], ![-11], ![-45], ![37], ![20]]) (by decide)
  · norm_num [Fin.sum_univ_three]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $L_4$ as an induced subgraph. -/
theorem isEmpty_embedding_graphL4 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphL4 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphL4
    (by decide) ![9998, 7639, 5132] ![7105, 17219] 28091 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 9998 (Matrix.of ![![-18, 0], ![-22, 25], ![-20, 0],
        ![-18, -25], ![-12, -25], ![-20, 0], ![-20, 0], ![-7, 25]]) (by decide)
    · exact certify_pos_eigenvalue _ 7639 (Matrix.of ![![-1086, 0, -1959],
        ![-1325, 1500, -242], ![-1197, 0, 1045], ![-1051, -1500, 868],
        ![-721, -1500, -1427], ![-1174, 0, 173], ![-1197, 0, 1045],
        ![-447, 1500, -317]]) (by decide)
    · exact certify_pos_eigenvalue _ 5132 (Matrix.of ![![-1086, 0, -1959, -739],
        ![-1325, 1500, -242, 703], ![-1197, 0, 1045, -135], ![-1051, -1500, 868, 1191],
        ![-721, -1500, -1427, 881], ![-1174, 0, 173, -1963], ![-1197, 0, 1045, -135],
        ![-447, 1500, -317, 1369]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 7105 (Matrix.of ![![-487, 1504, 970],
        ![-1463, -469, -1443], ![-266, -484, 1285], ![219, 1613, -907],
        ![376, -1810, -23], ![1433, -311, -1260], ![-266, -484, 1285],
        ![2059, 272, 514]]) (by decide)
    · exact certify_neg_eigenvalue _ 17219 (Matrix.of ![![5012, 3234], ![-1563, -4810],
        ![-1614, 4283], ![5378, -3022], ![-6033, -75], ![-1036, -4200],
        ![-1614, 4283], ![907, 1712]]) (by decide)
  · exact certify_neg_eigenvalue _ 28091
      (Matrix.of ![![32], ![-48], ![43], ![-30], ![-1], ![-42], ![43], ![17]]) (by decide)
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- Combined exclusion of $\{L_1, L_2, L_4\}$ for triangle-free graphs in the spectral window
`√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)` (`258 ≤ m`). -/
theorem isEmpty_embedding_graphL124 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphL1 ↪g G) ∧ IsEmpty (graphL2 ↪g G) ∧ IsEmpty (graphL4 ↪g G) :=
  ⟨isEmpty_embedding_graphL1 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphL2 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphL4 hcf hm_eq hm hlo hhi⟩

/-! ### Certified eigenvalue bounds for $L_3$ and analysis of the numerical bound -/

/-- Certified scale-`1000` non-zero eigenvalue bounds for $L_3$:
`1139 / 1000 ≤ λ_1(L_3)`, `763 / 1000 ≤ λ_2(L_3)`, `λ_5(L_3) ≤ -277 / 1000`,
`λ_6(L_3) ≤ -1745 / 1000`, and `λ_7(L_3) ≤ -3021 / 1000`. -/
theorem adjEigenvalues_graphL3_bounds :
    (1139 / 1000 : ℝ) ≤ graphL3.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ ∧
      (763 / 1000 : ℝ) ≤ graphL3.adjEigenvalues ⟨2, by rw [Fintype.card_fin]; omega⟩ ∧
      graphL3.adjEigenvalues ⟨5, by rw [Fintype.card_fin]; omega⟩ ≤ -(277 / 1000 : ℝ) ∧
      graphL3.adjEigenvalues ⟨6, by rw [Fintype.card_fin]; omega⟩ ≤ -(1745 / 1000 : ℝ) ∧
      graphL3.adjEigenvalues ⟨7, by rw [Fintype.card_fin]; omega⟩ ≤ -(3021 / 1000 : ℝ) := by
  have h1 := certify_pos_eigenvalue graphL3 11390 (Matrix.of ![![-345, 21], ![-438, -259],
    ![-376, 69], ![-305, 597], ![-207, 542], ![-438, -259], ![-376, 69], ![-279, -454]])
    (by decide)
  have h2 := certify_pos_eigenvalue graphL3 7630 (Matrix.of ![![-345, 21, 663],
    ![-438, -259, 20], ![-376, 69, -350], ![-305, 597, -308], ![-207, 542, 466],
    ![-438, -259, 20], ![-376, 69, -350], ![-279, -454, 53]]) (by decide)
  have h5 := certify_neg_eigenvalue graphL3 2770 (Matrix.of ![![-357, 463, -315],
    ![-108, -109, 466], ![-195, -199, -392], ![269, 565, 253], ![314, -589, 21],
    ![-108, -109, 466], ![-195, -199, -392], ![776, 125, -308]]) (by decide)
  have h6 := certify_neg_eigenvalue graphL3 17450 (Matrix.of ![![2315, -1576], ![-547, 2329],
    ![-994, -1960], ![2827, 1263], ![-2947, 104], ![-547, 2329], ![-994, -1960],
    ![626, -1542]]) (by decide)
  have h7 := certify_neg_eigenvalue graphL3 30210
    (Matrix.of ![![-63], ![93], ![-78], ![51], ![4], ![93], ![-78], ![-62]]) (by decide)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma appendix_L3_inequality_neg_of_le {m : ℕ} (hm_lo : 258 ≤ m) (hm_hi : m ≤ 466322) :
    (5005 / 1000 : ℝ) * Real.sqrt ((m : ℝ) - 5 / 2) -
      5 * Real.sqrt ((m : ℝ) - 37 / 20) - 3412 / 1000 < 0 := by
  set s := Real.sqrt ((m : ℝ) - 5 / 2)
  set u := Real.sqrt ((m : ℝ) - 37 / 20)
  have hm1 : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hm2 : (m : ℝ) ≤ 466322 := by exact_mod_cast hm_hi
  have hs_lt : s < 68287591 / 100000 := by
    have h := Real.sqrt_lt_sqrt (by linarith)
      (show (m : ℝ) - 5 / 2 < (68287591 / 100000 : ℝ) ^ 2 by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hu_lt : u < 68287639 / 100000 := by
    have h := Real.sqrt_lt_sqrt (by linarith)
      (show (m : ℝ) - 37 / 20 < (68287639 / 100000 : ℝ) ^ 2 by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hsu : s ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = (m : ℝ) - 5 / 2 := Real.sq_sqrt (by linarith)
  have hu_sq : u ^ 2 = (m : ℝ) - 37 / 20 := Real.sq_sqrt (by linarith)
  have hdiff : (u - s) * (u + s) = 13 / 20 := by nlinarith
  have hprod : 13 / 20 ≤ (u - s) * (68287591 / 100000 + 68287639 / 100000) := by
    linarith [mul_le_mul_of_nonneg_left
      (show u + s ≤ 68287591 / 100000 + 68287639 / 100000 by linarith)
      (show 0 ≤ u - s by linarith)]
  linarith

private lemma appendix_L3_inequality_pos_of_ge {m : ℕ} (hm : 466323 ≤ m) :
    0 < (5005 / 1000 : ℝ) * Real.sqrt ((m : ℝ) - 5 / 2) -
      5 * Real.sqrt ((m : ℝ) - 37 / 20) - 3412 / 1000 := by
  set s := Real.sqrt ((m : ℝ) - 5 / 2)
  set u := Real.sqrt ((m : ℝ) - 37 / 20)
  have hmR : (466323 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs_ge : (6828766 / 10000 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsu : s ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = (m : ℝ) - 5 / 2 := Real.sq_sqrt (by linarith)
  have hu_sq : u ^ 2 = (m : ℝ) - 37 / 20 := Real.sq_sqrt (by linarith)
  have hdiff : (u - s) * (u + s) = 13 / 20 := by nlinarith
  have hprod : (u - s) * (2 * (6828766 / 10000)) ≤ 13 / 20 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 * (6828766 / 10000) : ℝ) ≤ u + s by linarith)
      (show 0 ≤ u - s by linarith)]
  linarith

/-- For every integer `m` satisfying `258 ≤ m` and `m ≤ 465670`, the quantity
`(5005 / 1000) * √(m - 5 / 2) - 5 * √(m - 37 / 20) - 3412 / 1000` is strictly negative. -/
theorem appendix_L3_inequality_false {m : ℕ} (hm_lo : 258 ≤ m) (hm_hi : m ≤ 465670) :
    (5005 / 1000 : ℝ) * Real.sqrt ((m : ℝ) - 5 / 2) -
      5 * Real.sqrt ((m : ℝ) - 37 / 20) - 3412 / 1000 < 0 :=
  appendix_L3_inequality_neg_of_le hm_lo (by omega)

/-- Specialization of `appendix_L3_inequality_false` at `m = 258`. -/
theorem appendix_L3_inequality_false_258 :
    (5005 / 1000 : ℝ) * Real.sqrt ((258 : ℝ) - 5 / 2) -
      5 * Real.sqrt ((258 : ℝ) - 37 / 20) - 3412 / 1000 < 0 :=
  appendix_L3_inequality_false (by decide) (by decide)

/-- For every integer `m ≥ 258`, the quantity
`(5005 / 1000) * √(m - 5 / 2) - 5 * √(m - 37 / 20) - 3412 / 1000` is strictly positive if and
only if `466323 ≤ m`. -/
theorem appendix_L3_inequality_iff {m : ℕ} (hm : 258 ≤ m) :
    0 < (5005 / 1000 : ℝ) * Real.sqrt ((m : ℝ) - 5 / 2) -
      5 * Real.sqrt ((m : ℝ) - 37 / 20) - 3412 / 1000 ↔ 466323 ≤ m := by
  constructor
  · intro hpos
    by_contra hlt
    linarith [appendix_L3_inequality_neg_of_le hm (by omega)]
  · exact appendix_L3_inequality_pos_of_ge

end Papers.arxiv_2304_00716
