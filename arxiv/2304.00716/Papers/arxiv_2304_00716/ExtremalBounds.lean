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

public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt
public import PaperLib.Combinatorics.SpectralGraph.TriangleCounting
public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenDefs
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2304_00716.ExtremalPoly

/-!
# Spectral Radius Bounds, Extremal Comparisons, Candidate Inequalities, and Existence

This module formalizes the Nosal–Nikiforov theorem, spectral radius bounds and strict comparisons
among $L_m, Y_m, T_m$, the Cauchy interlacing, Ning–Zhai triangle counting, cubic auxiliary
minimum, and Wu–Xiao–Hong edge-rotation lemmas, strict spectral dominance of $L_m$ over all
candidate comparison families ($G_2, G_4, G_5, G_6$, $SK_{a, b}$ for $b \ge 5$, and
`graphSubcase12Aux`), and existence of spectral extremal graphs for even $m \ge 6$
(`arXiv:2304.00716v2`, under standard Lean axioms).

## Source correspondence

* Theorem 1.1 and Lemmas 2.1–2.3 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 245–253
  and 575–636).
* Lemmas 2.5–2.8 (`2023-11-29-non-bipartite_triangle-free.tex`, lines 668–740).
* Candidate comparisons and existence (`2023-11-29-non-bipartite_triangle-free.tex`, Section 4,
  lines 1209–1372).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix Polynomial

/-! ### 1. Shared Helpers and Nosal–Nikiforov Spectral Mantel Theorem -/

private lemma lt_of_strictMonoOn_lt {f : ℝ → ℝ} {c x y : ℝ} (hf : StrictMonoOn f (Set.Ici c))
    (hx : c ≤ x) (hy : c ≤ y) (hxy : f x < f y) : x < y := by
  by_contra! hge; rcases hge.lt_or_eq with hgt | rfl
  · linarith [hf (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx) hgt]
  · exact lt_irrefl _ hxy

private lemma sum_fin_ite_zero {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    (∑ i : Fin n, if i.1 = 0 then (0 : ℝ) else g i) = ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, g i ∧
      (∑ i : Fin n, if i.1 = 0 then g i else 0) = g ⟨0, hn⟩ := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; simp only [i₀, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) (Finset.mem_erase.mp hi).1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : (∑ i ∈ Finset.univ.erase i₀, if i.1 = 0 then g i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) (Finset.mem_erase.mp hi).1
    rw [h0, add_zero]; simp [i₀]

private lemma degree_nonIsolatedInduce_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : nonIsolatedSet G) : 0 < (nonIsolatedInduce G).degree u := by
  classical
  have hu : 0 < G.degree u.1 := (mem_nonIsolatedSet G u.1).mp u.2
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hu
  obtain ⟨v, hv⟩ := hu; have hadj : G.Adj u.1 v := (G.mem_neighborFinset u.1 v).mp hv
  rw [← (nonIsolatedInduce G).card_neighborFinset_eq_degree, Finset.card_pos]
  exact ⟨⟨v, mem_nonIsolatedSet_of_adj hadj.symm⟩,
    ((nonIsolatedInduce G).mem_neighborFinset u _).mpr hadj⟩

/-- **Nosal–Nikiforov Theorem**: every finite triangle-free graph `G` with `m` edges satisfies
`G.adjSpectralRadius ≤ √m`, with equality for `0 < m` iff `nonIsolatedInduce G` is complete
bipartite. -/
theorem thm_nosal_nikiforov {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hcf : G.CliqueFree 3) (hm : G.edgeFinset.card = m) :
    G.adjSpectralRadius ≤ Real.sqrt m ∧
      (0 < m →
        (G.adjSpectralRadius = Real.sqrt m ↔ (nonIsolatedInduce G).IsCompleteBipartite)) := by
  refine ⟨hm ▸ hcf.adjSpectralRadius_le_sqrt_card_edgeFinset, fun hm_pos ↦ ?_⟩
  have hcf' := (cliqueFree_nonIsolatedInduce_iff G (by decide : 2 ≤ 3)).mpr hcf
  have hm' : (nonIsolatedInduce G).edgeFinset.card = m :=
    (card_edgeFinset_nonIsolatedInduce G).trans hm
  rw [← adjSpectralRadius_nonIsolatedInduce G,
    ← sq_eq_sq₀ (nonIsolatedInduce G).adjSpectralRadius_nonneg (Real.sqrt_nonneg m),
    Real.sq_sqrt (Nat.cast_nonneg m), ← hm']
  exact hcf'.adjSpectralRadius_sq_eq_card_edgeFinset_iff_isCompleteBipartite (hm'.symm ▸ hm_pos)
    (degree_nonIsolatedInduce_pos G)

/-! ### 2. Spectral Radius Bounds and Comparisons Among $L_m$, $Y_m$, and $T_m$ -/

/-- For every even `m ≥ 6`, `√(m - 5 / 2) < (graphLm m).adjSpectralRadius`. -/
theorem sqrt_sub_five_halves_lt_adjSpectralRadius_graphLm {m : ℕ} (hm_even : Even m)
    (hm : 6 ≤ m) : Real.sqrt ((m : ℝ) - 5 / 2) < (graphLm m).adjSpectralRadius := by
  set ρ : ℝ := (graphLm m).adjSpectralRadius
  have hρ2 : 2 ≤ ρ := two_le_adjSpectralRadius_graphLm hm
  have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_contra! hle
  have hsq : ρ ^ 2 ≤ (m : ℝ) - 5 / 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ (m : ℝ) - 5 / 2 by linarith)]
    exact (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _)).mpr hle
  set t : ℝ := ((m : ℝ) - 5 / 2) - ρ ^ 2; have ht : 0 ≤ t := sub_nonneg.mpr hsq
  have hid : (polyL m).eval ρ = -(ρ * (ρ ^ 2 - 3 / 2) + 5 / 4 * ρ ^ 2 - 3 / 4) -
      t * (ρ ^ 2 * (ρ ^ 2 - 5 / 2) + ρ + 1 / 2) := by
    rw [eval_polyL, show (m : ℝ) = ρ ^ 2 + 5 / 2 + t by dsimp [t]; ring]; ring
  have hρ_sq4 : 4 ≤ ρ ^ 2 := by nlinarith
  have ⟨hd1, hd2⟩ : 0 < ρ ^ 2 - 3 / 2 ∧ 0 ≤ ρ ^ 2 - 5 / 2 := ⟨by linarith, by linarith⟩
  have h1 : 0 < ρ * (ρ ^ 2 - 3 / 2) := by positivity
  have h2 : 0 ≤ t * (ρ ^ 2 * (ρ ^ 2 - 5 / 2) + ρ + 1 / 2) := by positivity
  exact (show (polyL m).eval ρ < 0 by linarith).ne (eval_polyL_adjSpectralRadius_graphLm hm_even hm)

private lemma polyL_root_interval {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) {a b : ℝ}
    (ha2 : 2 ≤ a) (hasq : (m : ℝ) - 5 / 2 ≤ a ^ 2) (hab : a ≤ b)
    (hneg : (polyL m).eval a < 0) (hpos : 0 < (polyL m).eval b) :
    a < (graphLm m).adjSpectralRadius ∧ (graphLm m).adjSpectralRadius < b := by
  have ha_c : max 2 (Real.sqrt ((m : ℝ) - 5 / 2)) ≤ a :=
    max_le ha2 (Real.sqrt_le_iff.mpr ⟨by linarith, hasq⟩)
  have hρ_c : max 2 (Real.sqrt ((m : ℝ) - 5 / 2)) ≤ (graphLm m).adjSpectralRadius :=
    max_le (two_le_adjSpectralRadius_graphLm hm)
      (sqrt_sub_five_halves_lt_adjSpectralRadius_graphLm hm_even hm).le
  have hρ0 := eval_polyL_adjSpectralRadius_graphLm hm_even hm
  exact ⟨lt_of_strictMonoOn_lt (strictMonoOn_eval_polyL m) ha_c hρ_c (by linarith),
    lt_of_strictMonoOn_lt (strictMonoOn_eval_polyL m) hρ_c (ha_c.trans hab) (by linarith)⟩

/-- Decimal enclosures of `(graphLm m).adjSpectralRadius` for `m ∈ {6, 8, 10}`. -/
theorem lem_Lm_decimal_bounds :
    (21149 / 10000 < (graphLm 6).adjSpectralRadius ∧
      (graphLm 6).adjSpectralRadius < 21150 / 10000) ∧
    (24938 / 10000 < (graphLm 8).adjSpectralRadius ∧
      (graphLm 8).adjSpectralRadius < 24939 / 10000) ∧
    (28424 / 10000 < (graphLm 10).adjSpectralRadius ∧
      (graphLm 10).adjSpectralRadius < 28425 / 10000) :=
  ⟨polyL_root_interval (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [eval_polyL]; norm_num) (by rw [eval_polyL]; norm_num),
    polyL_root_interval (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [eval_polyL]; norm_num) (by rw [eval_polyL]; norm_num),
    polyL_root_interval (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by rw [eval_polyL]; norm_num) (by rw [eval_polyL]; norm_num)⟩

/-- For `m ∈ {6, 8, 10}`, `√(m - 2) < (graphLm m).adjSpectralRadius`. -/
theorem lem_Lm_gt_sqrt_sub_two_small {m : ℕ} (hm : m ∈ ({6, 8, 10} : Set ℕ)) :
    Real.sqrt ((m : ℝ) - 2) < (graphLm m).adjSpectralRadius := by
  have ⟨⟨h6, _⟩, ⟨h8, _⟩, ⟨h10, _⟩⟩ := lem_Lm_decimal_bounds
  rcases hm with rfl | rfl | rfl
  exacts [lt_of_le_of_lt (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) h6,
    lt_of_le_of_lt (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) h8,
    lt_of_le_of_lt (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) h10]

/-- For even `m ≥ 12`, `√(m - 5 / 2) < (graphLm m).adjSpectralRadius < √(m - 2)`. -/
theorem lem_Lm_bounds {m : ℕ} (hm_even : Even m) (hm : 12 ≤ m) :
    Real.sqrt ((m : ℝ) - 5 / 2) < (graphLm m).adjSpectralRadius ∧
      (graphLm m).adjSpectralRadius < Real.sqrt ((m : ℝ) - 2) := by
  have hlo := sqrt_sub_five_halves_lt_adjSpectralRadius_graphLm hm_even (by omega)
  refine ⟨hlo, ?_⟩
  set s : ℝ := Real.sqrt ((m : ℝ) - 2)
  have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs_sq : s ^ 2 = (m : ℝ) - 2 := Real.sq_sqrt (by linarith)
  have hs3 : 3 < s := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hLs_pos : 0 < (polyL m).eval s := by
    have hid : 2 * (polyL m).eval s = (s ^ 4 - 5 * s ^ 2 + 2) - s * (2 * s ^ 2 - 4) := by
      rw [eval_polyL, show (m : ℝ) = s ^ 2 + 2 by linarith]; ring
    set u : ℝ := s ^ 2
    have ⟨hu10, hu5, hu4, hu0⟩ : 0 ≤ u - 10 ∧ 0 ≤ u - 5 ∧ 0 ≤ u - 4 ∧ 0 ≤ u :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hfac : (u ^ 2 - 5 * u + 2) ^ 2 - u * (2 * u - 4) ^ 2 =
        (u - 10) * (u * (u * (u - 4) + 5) + 14) + 144 := by ring
    have hpoly_nn : 0 ≤ (u - 10) * (u * (u * (u - 4) + 5) + 14) := by positivity
    have hsq_gt : (s * (2 * s ^ 2 - 4)) ^ 2 < (s ^ 4 - 5 * s ^ 2 + 2) ^ 2 := by
      linarith [show (s * (2 * s ^ 2 - 4)) ^ 2 = u * (2 * u - 4) ^ 2 by dsimp [u]; ring,
        show (s ^ 4 - 5 * s ^ 2 + 2) ^ 2 = (u ^ 2 - 5 * u + 2) ^ 2 by dsimp [u]; ring]
    have hA_nn : 0 ≤ s ^ 4 - 5 * s ^ 2 + 2 := by
      rw [show s ^ 4 - 5 * s ^ 2 + 2 = u * (u - 5) + 2 by dsimp [u]; ring]; positivity
    linarith [(sq_lt_sq₀ (mul_nonneg (by linarith) (by linarith)) hA_nn).mp hsq_gt]
  exact lt_of_strictMonoOn_lt (strictMonoOn_eval_polyL m)
    (max_le (two_le_adjSpectralRadius_graphLm (by omega)) hlo.le)
    (max_le (by linarith) (Real.sqrt_le_sqrt (by linarith)))
    (by rw [eval_polyL_adjSpectralRadius_graphLm hm_even (by omega)]; exact hLs_pos)

/-- For even `m ≥ 38` with `∃ t ≥ 1, m = 3 * t`,
`(graphLm m).adjSpectralRadius < (graphYm m).adjSpectralRadius`. -/
theorem lem_Lm_lt_Ym {m : ℕ} (hm_even : Even m) (hm : 38 ≤ m) (ht : ∃ t ≥ 1, m = 3 * t) :
    (graphLm m).adjSpectralRadius < (graphYm m).adjSpectralRadius := by
  obtain ⟨t, _, hmt⟩ := ht; have hdvd : 3 ∣ m := ⟨t, hmt⟩
  set ρL : ℝ := (graphLm m).adjSpectralRadius; set s : ℝ := Real.sqrt ((m : ℝ) - 3)
  have hm38 : (38 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs_sq : s ^ 2 = (m : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hs5 : 5 < s := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hρL_gt_s : s < ρL := lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith))
    (sqrt_sub_five_halves_lt_adjSpectralRadius_graphLm hm_even (by omega))
  set d : ℝ := ρL - s; have hd : 0 < d := sub_pos.mpr hρL_gt_s
  have hdiff_pos : 0 < (polyL m).eval ρL - ρL ^ 2 * (polyY m).eval ρL := by
    let c0 : ℝ := s ^ 4 / 6 - s ^ 3 + s + 1 / 2
    let c1 : ℝ := 2 * s ^ 4 - 11 * s ^ 3 / 3 - s ^ 2 + s + 1
    let c2 : ℝ := 7 * s ^ 3 - 59 * s ^ 2 / 6 + 1 / 2
    have hid : (polyL m).eval (s + d) - (s + d) ^ 2 * (polyY m).eval (s + d) =
        c0 + d * c1 + d ^ 2 * c2 + d ^ 3 * (s * (9 * s - 8)) + d ^ 4 * (5 * s - 2) + d ^ 5 := by
      simp only [eval_polyL, eval_polyY, show (m : ℝ) = s ^ 2 + 3 by linarith, c0, c1, c2]; ring
    have hc0 : 0 < c0 := by
      set u : ℝ := s ^ 2; have hu35 : 0 ≤ u - 35 := by linarith
      have ⟨hu1, hu0⟩ : 0 ≤ u - 1 ∧ 0 ≤ u := ⟨by linarith, by linarith⟩
      have hfac : 36 * ((u ^ 2 / 6 + 1 / 2) ^ 2 - u * (u - 1) ^ 2) =
          (u - 35) * (u * (u * (u - 1) + 43) + 1469) + 51424 := by ring
      have hpoly_nn : 0 ≤ (u - 35) * (u * (u * (u - 1) + 43) + 1469) := by positivity
      have hAB : (s * (u - 1)) ^ 2 < (u ^ 2 / 6 + 1 / 2) ^ 2 := by
        linarith [show (s * (u - 1)) ^ 2 = u * (u - 1) ^ 2 by dsimp [u]; ring]
      have hlt := (sq_lt_sq₀ (mul_nonneg (by linarith) hu1) (by positivity)).mp hAB
      linarith [show c0 = (u ^ 2 / 6 + 1 / 2) - s * (u - 1) by dsimp [c0, u]; ring]
    have hc1 : 0 < c1 := by
      have hs_in : 1 < s * (2 * s - 11 / 3) := by
        linarith [mul_lt_mul_of_pos_left (show (6 : ℝ) < 2 * s - 11 / 3 by linarith)
          (by linarith : 0 < s)]
      rw [show c1 = s ^ 2 * (s * (2 * s - 11 / 3) - 1) + s + 1 by dsimp [c1]; ring]
      linarith [mul_pos (sq_pos_of_pos (by linarith : 0 < s)) (sub_pos.mpr hs_in)]
    have hc2 : 0 ≤ c2 := by
      have hs7 : 0 ≤ 7 * s - 59 / 6 := by linarith
      rw [show c2 = s ^ 2 * (7 * s - 59 / 6) + 1 / 2 by dsimp [c2]; ring]; positivity
    have ⟨hs9, hs52, hs0⟩ : 0 ≤ 9 * s - 8 ∧ 0 ≤ 5 * s - 2 ∧ 0 ≤ s :=
      ⟨by linarith, by linarith, by linarith⟩
    have htail : 0 ≤ d ^ 2 * c2 + d ^ 3 * (s * (9 * s - 8)) + d ^ 4 * (5 * s - 2) + d ^ 5 := by
      positivity
    rw [(add_sub_cancel s ρL).symm, hid]; linarith [mul_pos hd hc1]
  rw [eval_polyL_adjSpectralRadius_graphLm hm_even (by omega)] at hdiff_pos
  have hY_neg : (polyY m).eval ρL < 0 := by
    by_contra! hY_nn; linarith [mul_nonneg (sq_nonneg ρL) hY_nn]
  exact lt_of_strictMonoOn_lt (strictMonoOn_eval_polyY m) (max_le (by linarith) hρL_gt_s.le)
    (max_le (two_le_adjSpectralRadius_graphYm hdvd (by omega))
      (sqrt_sub_three_lt_adjSpectralRadius_graphYm hdvd (by omega)).le)
    (by rw [eval_polyY_adjSpectralRadius_graphYm hdvd (by omega)]; exact hY_neg)

/-- For even `m ≥ 10` with `∃ t ≥ 1, m = 3 * t + 1`,
`(graphLm m).adjSpectralRadius < (graphTm m).adjSpectralRadius`. -/
theorem lem_Lm_lt_Tm {m : ℕ} (hm_even : Even m) (hm : 10 ≤ m) (ht : ∃ t ≥ 1, m = 3 * t + 1) :
    (graphLm m).adjSpectralRadius < (graphTm m).adjSpectralRadius := by
  obtain ⟨t, _, hmt⟩ := ht; have hmod : m % 3 = 1 := by omega
  set ρL : ℝ := (graphLm m).adjSpectralRadius
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hρL2 : 2 ≤ ρL := two_le_adjSpectralRadius_graphLm (by omega)
  have hρL_sq4 : 0 ≤ ρL ^ 2 - 4 := by nlinarith
  have hdiff_pos : 0 < (polyL m).eval ρL - ρL * (polyT m).eval ρL := by
    have ⟨hm4, hm2, hρ20⟩ : 0 ≤ ((m : ℝ) - 4) / 3 ∧ 0 ≤ ((m : ℝ) + 2) / 6 ∧ 0 ≤ ρL - 2 :=
      ⟨by linarith, by linarith, sub_nonneg.mpr hρL2⟩
    have hnn : 0 ≤ (((m : ℝ) + 2) / 6) * (ρL ^ 2 - 4) + (((m : ℝ) - 4) / 3) * (ρL - 2) := by
      positivity
    rw [show (polyL m).eval ρL - ρL * (polyT m).eval ρL =
      (((m : ℝ) + 2) / 6) * (ρL ^ 2 - 4) + (((m : ℝ) - 4) / 3) * (ρL - 2) +
        (5 * (m : ℝ) + 4) / 6 by simp only [eval_polyL, eval_polyT]; ring]; linarith
  rw [eval_polyL_adjSpectralRadius_graphLm hm_even (by omega)] at hdiff_pos
  have hT_neg : (polyT m).eval ρL < 0 := by
    by_contra! hT_nn; linarith [mul_nonneg (by linarith : 0 ≤ ρL) hT_nn]
  have hiso := (graphTmIsoSubdivided (m := m) (by omega)).adjSpectralRadius_eq
  have h2T : 2 ≤ (graphTm m).adjSpectralRadius :=
    hiso ▸ SimpleGraph.two_le_adjSpectralRadius_subdividedCompleteBipartite (by omega) (by decide)
  have hsT : Real.sqrt ((m : ℝ) - 3) ≤ (graphTm m).adjSpectralRadius := by
    have hcast : (((m - 1) / 3 : ℕ) : ℝ) * 3 + 1 = (m : ℝ) := by exact_mod_cast (by omega :
      ((m - 1) / 3) * 3 + 1 = m)
    rw [hiso, ← show ((((m - 1) / 3 : ℕ) : ℝ) * (3 : ℕ)) - 2 = (m : ℝ) - 3 by push_cast; linarith]
    exact (SimpleGraph.sqrt_sub_two_lt_adjSpectralRadius_subdividedCompleteBipartite
      (by omega) (by decide)).le
  exact lt_of_strictMonoOn_lt (strictMonoOn_eval_polyT (m := m) (by omega) hmod)
    (max_le hρL2 ((Real.sqrt_le_sqrt (by linarith)).trans
      (sqrt_sub_five_halves_lt_adjSpectralRadius_graphLm hm_even (by omega)).le))
    (max_le h2T hsT) (by rw [eval_polyT_adjSpectralRadius_graphTm (by omega) hmod]; exact hT_neg)

/-! ### 3. Interlacing, Triangle Counting, Auxiliary Cubic, and Edge Rotation -/

/-- **Cauchy Eigenvalue Interlacing Theorem** for principal submatrices of Hermitian matrices. -/
theorem lem_cauchy_interlacing {M N 𝕜 : Type*} [Fintype M] [DecidableEq M] [Fintype N]
    [DecidableEq N] [RCLike 𝕜] {H : Matrix N N 𝕜} (hH : H.IsHermitian) (f : M ↪ N)
    (i : Fin (Fintype.card M)) :
    hH.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (i.addNat (Fintype.card N - Fintype.card M))) ≤ (hH.submatrix f).eigenvalues₀ i ∧
      (hH.submatrix f).eigenvalues₀ i ≤
        hH.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) :=
  ⟨hH.eigenvalues₀_le_eigenvalues₀_submatrix f i, hH.eigenvalues₀_submatrix_le f i⟩

/-- **Ning–Zhai Spectral Triangle Counting Identity** for a nonempty finite graph `G` of size `m`.
-/
theorem lem_ning_zhai {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : G.edgeFinset.card = m) :
    (G.triangleCount : ℝ) = (1 / 6 : ℝ) * (∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2) +
      (1 / 3 : ℝ) * (G.adjSpectralRadius ^ 2 - (m : ℝ)) * G.adjSpectralRadius := by
  rw [← hm]; exact G.triangleCount_eq_ningZhai

/-- Auxiliary cubic `f(x) = (√(m - 5 / 2) + x) * x ^ 2` bounding negative spectral terms. -/
noncomputable def fxAux (m : ℕ) (x : ℝ) : ℝ := (Real.sqrt ((m : ℝ) - 5 / 2) + x) * x ^ 2

theorem fxAux_def (m : ℕ) : fxAux m = fun x ↦ (Real.sqrt ((m : ℝ) - 5 / 2) + x) * x ^ 2 := by rfl

@[simp] theorem fxAux_apply (m : ℕ) (x : ℝ) :
    fxAux m x = (Real.sqrt ((m : ℝ) - 5 / 2) + x) * x ^ 2 := by rfl

/-- On `[a, b]` (`a ≤ x ≤ b ≤ 0`), `min (fxAux m a) (fxAux m b) ≤ fxAux m x`. -/
theorem lem_fx_ge_min {m : ℕ} {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hb0 : b ≤ 0) :
    min (fxAux m a) (fxAux m b) ≤ fxAux m x := by
  set s : ℝ := Real.sqrt ((m : ℝ) - 5 / 2); have hs : 0 ≤ s := Real.sqrt_nonneg _
  by_cases hx_crit : x ≤ -2 / 3 * s
  · refine (min_le_left _ _).trans ?_
    set p : ℝ := -2 / 3 * s - a; set q : ℝ := -2 / 3 * s - x
    have ⟨hq, hp, hpq⟩ : 0 ≤ q ∧ 0 ≤ p ∧ 0 ≤ p - q :=
      ⟨by dsimp [q]; linarith, by dsimp [p]; linarith, by dsimp [p, q]; linarith⟩
    have hnn : 0 ≤ (p - q) * (s * (p + q) + p ^ 2 + p * q + q ^ 2) := by positivity
    linarith [show fxAux m x - fxAux m a = (p - q) * (s * (p + q) + p ^ 2 + p * q + q ^ 2) by
      simp only [fxAux_apply, s]; dsimp [p, q]; ring]
  · push Not at hx_crit; refine (min_le_right _ _).trans ?_
    set p : ℝ := -x; set q : ℝ := -b
    have ⟨hq, hp, hpq, hps⟩ : 0 ≤ q ∧ 0 ≤ p ∧ 0 ≤ p - q ∧ 0 ≤ s - 3 / 2 * p :=
      ⟨by dsimp [q]; linarith, by dsimp [p]; linarith, by dsimp [p, q]; linarith,
        by dsimp [p]; linarith⟩
    have hnn : 0 ≤ (p - q) * ((s - 3 / 2 * p) * (p + q) + (p - q) * (q + 1 / 2 * p)) := by
      positivity
    linarith [show fxAux m x - fxAux m b = (p - q) * ((s - 3 / 2 * p) * (p + q) +
        (p - q) * (q + 1 / 2 * p)) by simp only [fxAux_apply, s]; dsimp [p, q]; ring]

/-- **Wu–Xiao–Hong Edge-Rotation Lemma** strictly increasing the adjacency spectral radius. -/
theorem lem_wu_xiao_hong {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} {S : Set V} [DecidableRel (G.rotateEdges u v S).Adj]
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hvu : x v ≤ x u)
    (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u)) (hS_ne : S.Nonempty) :
    G.adjSpectralRadius < (G.rotateEdges u v S).adjSpectralRadius :=
  hG.adjSpectralRadius_lt_rotateEdges hx_nn hx_ne hx_eig hvu hS hS_ne

/-! ### 4. Candidate Comparison Graph Strict Inequalities -/

/-- For even `m ≥ 12`, `(graphG4 m).adjSpectralRadius < (graphLm m).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphG4_lt_graphLm {m : ℕ} (hm_even : Even m) (hm : 12 ≤ m) :
    (graphG4 m).adjSpectralRadius < (graphLm m).adjSpectralRadius := by
  set ρ4 : ℝ := (graphG4 m).adjSpectralRadius; have ⟨hL_lo, _⟩ := lem_Lm_bounds hm_even hm
  by_cases hle : ρ4 ≤ Real.sqrt ((m : ℝ) - 5 / 2)
  · exact lt_of_le_of_lt hle hL_lo
  · push Not at hle; have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hρ4_gt2 : 2 < ρ4 := lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith)) hle.le
    have hF4 := eval_polyF4_adjSpectralRadius_graphG4 hm_even (by omega)
    have ⟨hρ4_sq1, hm7⟩ : 0 < ρ4 ^ 2 - 1 ∧ 0 < (m : ℝ) - 7 := ⟨by nlinarith, by linarith⟩
    have hpos_prod : 0 < ((m : ℝ) - 7) * (ρ4 ^ 2 - 1) := by positivity
    have hdiff : (polyF4 m).eval ρ4 - (polyL m).eval ρ4 =
        ((m : ℝ) - 7) * (ρ4 ^ 2 - 1) + 2 * ρ4 := by simp only [eval_polyF4, eval_polyL]; ring
    exact lt_of_strictMonoOn_lt (strictMonoOn_eval_polyL m) (max_le hρ4_gt2.le hle.le)
      (max_le (two_le_adjSpectralRadius_graphLm (by omega)) hL_lo.le)
      (by rw [eval_polyL_adjSpectralRadius_graphLm hm_even (by omega)]; linarith)

private abbrev IsC5BlowupPendant {k : ℕ} {α : Type*}
    (G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)) : Prop :=
  ∀ u v : Fin 4 ⊕ Fin k ⊕ α, G.Adj u v ↔
    match u, v with
    | .inl a, .inl b =>
        (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
        (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    | .inl a, .inr (.inl _) | .inr (.inl _), .inl a => a = 0 ∨ a = 1
    | .inr (.inl j), .inr (.inr _) | .inr (.inr _), .inr (.inl j) => j.1 = 0
    | _, _ => False

private def swapFinFour : Fin 4 ≃ Fin 4 where
  toFun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  invFun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

private lemma swapFinFour_path : ∀ a b : Fin 4,
    ((swapFinFour a = 0 ∧ swapFinFour b = 3) ∨ (swapFinFour a = 3 ∧ swapFinFour b = 0) ∨
      (swapFinFour a = 3 ∧ swapFinFour b = 2) ∨ (swapFinFour a = 2 ∧ swapFinFour b = 3) ∨
      (swapFinFour a = 2 ∧ swapFinFour b = 1) ∨ (swapFinFour a = 1 ∧ swapFinFour b = 2)) ↔
    ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨
      (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) := by decide

private lemma swapFinFour_zero_one : ∀ a : Fin 4,
    (swapFinFour a = 0 ∨ swapFinFour a = 1) ↔ (a = 0 ∨ a = 1) := by decide

private lemma rotatePendant_adj_iff {k : ℕ} {α : Type*} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)} (hG : IsC5BlowupPendant G)
    (u v : Fin 4 ⊕ Fin k ⊕ α) :
    (G.rotateEdges (.inl 0) (.inr (.inl ⟨0, hk⟩)) {w | ∃ r : α, w = .inr (.inr r)}).Adj u v ↔
      match u, v with
      | .inl a, .inl a' => G.Adj (.inl a) (.inl a')
      | .inl a, .inr (.inl _) | .inr (.inl _), .inl a => a = 0 ∨ a = 1
      | .inl a, .inr (.inr _) | .inr (.inr _), .inl a => a = 0
      | _, _ => False := by
  have hmem : ∀ w : Fin 4 ⊕ Fin k ⊕ α,
      w ∈ {z | ∃ r : α, z = .inr (.inr r)} ↔ ∃ r : α, w = .inr (.inr r) := fun _ ↦ Iff.rfl
  have hj0 : ∀ j : Fin k, j = ⟨0, hk⟩ ↔ j.1 = 0 := fun j ↦ ⟨congrArg Fin.val, fun h ↦ Fin.ext h⟩
  rw [SimpleGraph.rotateEdges_adj]
  rcases u with a | j | r <;> rcases v with a' | j' | r'
  · simp [hmem]
  all_goals simp [hmem, hG, hj0]

private def rotatePendantToSkIso {k b : ℕ} {α : Type*} (hk : 1 ≤ k) (hb : b = k + 1)
    {G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)} (hG : IsC5BlowupPendant G)
    {H : SimpleGraph (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α)}
    (hH1 : ∀ x y, H.Adj (.inl x) (.inl y) ↔
      (SimpleGraph.subdividedCompleteBipartite 2 b).Adj x y)
    (hH2 : ∀ x r, H.Adj (.inl x) (.inr r) ↔ x = .inl 0)
    (hH3 : ∀ r s, ¬ H.Adj (.inr r) (.inr s)) :
    G.rotateEdges (.inl 0) (.inr (.inl ⟨0, hk⟩)) {w | ∃ r : α, w = .inr (.inr r)} ≃g H where
  toFun
    | .inl 0 => .inl (.inl 0) | .inl 1 => .inl (.inl 1)
    | .inl 2 => .inl (.inr (.inl ⟨0, by omega⟩)) | .inl 3 => .inl (.inr (.inr ()))
    | .inr (.inl j) => .inl (.inr (.inl ⟨j.1 + 1, by omega⟩)) | .inr (.inr r) => .inr r
  invFun
    | .inl (.inl 0) => .inl 0 | .inl (.inl 1) => .inl 1
    | .inl (.inr (.inl j')) =>
        if hj0 : j'.1 = 0 then .inl 2 else .inr (.inl ⟨j'.1 - 1, by have := j'.2; omega⟩)
    | .inl (.inr (.inr ())) => .inl 3 | .inr r => .inr (.inr r)
  left_inv u := by rcases u with a | j | r <;> [fin_cases a <;> rfl; simp; rfl]
  right_inv v := by
    rcases v with (i | j' | ⟨⟩) | r <;> try rfl
    · fin_cases i <;> rfl
    · dsimp only; split_ifs with hj0
      exacts [congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inl z))) (Fin.ext hj0.symm),
        congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inl z))) (Fin.ext (by dsimp; omega))]
  map_rel_iff' {u v} := by
    have hH2' : ∀ r x, H.Adj (.inr r) (.inl x) ↔ x = .inl 0 := fun r x ↦ by
      rw [SimpleGraph.adj_comm, hH2]
    rw [rotatePendant_adj_iff hk hG]
    rcases u with a | j | r <;> rcases v with a' | j' | r' <;>
      (try fin_cases a) <;> (try fin_cases a') <;> simp [hG, hH1, hH2, hH2', hH3]

private lemma c5BlowupPendant_lt_skTwoPendant {k b : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (hk : 1 ≤ k) (hb : b = k + 1) (hα : Fintype.card α ≤ 3)
    {G : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)} [DecidableRel G.Adj] (hG : IsC5BlowupPendant G)
    (hG_conn : G.Connected) (hρ3 : 3 < G.adjSpectralRadius)
    {H : SimpleGraph (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α)} [DecidableRel H.Adj]
    (hH1 : ∀ x y, H.Adj (.inl x) (.inl y) ↔
      (SimpleGraph.subdividedCompleteBipartite 2 b).Adj x y)
    (hH2 : ∀ x r, H.Adj (.inl x) (.inr r) ↔ x = .inl 0)
    (hH3 : ∀ r s, ¬ H.Adj (.inr r) (.inr s)) :
    G.adjSpectralRadius < H.adjSpectralRadius := by
  classical
  set ρ : ℝ := G.adjSpectralRadius
  obtain ⟨x, hx_pos, -, hx_eig⟩ := hG_conn.exists_pos_unit_eigenvector_adjSpectralRadius
  have hrow : ∀ u, (∑ a : Fin 4, if G.Adj u (.inl a) then x (.inl a) else 0) +
      ((∑ j : Fin k, if G.Adj u (.inr (.inl j)) then x (.inr (.inl j)) else 0) +
        ∑ r : α, if G.Adj u (.inr (.inr r)) then x (.inr (.inr r)) else 0) = ρ * x u := fun u ↦ by
    have hu := congrFun hx_eig u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Pi.smul_apply, smul_eq_mul] at hu
    rwa [Fintype.sum_sum_type, Fintype.sum_sum_type] at hu
  let v₀ : Fin 4 ⊕ Fin k ⊕ α := .inr (.inl ⟨0, hk⟩)
  have hr_eq : ∀ r : α, ρ * x (.inr (.inr r)) = x v₀ := fun r ↦ by
    have h := hrow (.inr (.inr r)); have hj := (sum_fin_ite_zero hk fun j ↦ x (.inr (.inl j))).2
    simp only [hG, ↓reduceIte, add_zero, zero_add, Finset.sum_const_zero, hj] at h; exact h.symm
  have hv0_eq : ρ * x v₀ = x (.inl 0) + x (.inl 1) + ∑ r : α, x (.inr (.inr r)) := by
    have h := hrow v₀; simp only [v₀, hG, Fin.sum_univ_four] at h; norm_num at h; linarith
  have hsum_r : ρ * (∑ r : α, x (.inr (.inr r))) = (Fintype.card α : ℝ) * x v₀ := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ hr_eq r]; simp
  have hv0_quad : (ρ ^ 2 - (Fintype.card α : ℝ)) * x v₀ = ρ * (x (.inl 0) + x (.inl 1)) := by
    linear_combination ρ * hv0_eq + hsum_r
  have hp3 : (Fintype.card α : ℝ) ≤ 3 := by exact_mod_cast hα
  have hv0_lt_sum : 2 * x v₀ < x (.inl 0) + x (.inl 1) := by
    have h1 : 2 * ρ < ρ ^ 2 - (Fintype.card α : ℝ) := by
      linarith [mul_pos (show 0 < ρ - 3 by linarith) (show 0 < ρ + 1 by linarith)]
    have h2 := hv0_quad ▸ mul_lt_mul_of_pos_right h1 (hx_pos v₀)
    exact lt_of_mul_lt_mul_left (by linarith : ρ * (2 * x v₀) < ρ * (x (.inl 0) + x (.inl 1)))
      (by linarith)
  let σ : (Fin 4 ⊕ Fin k ⊕ α) ≃ (Fin 4 ⊕ Fin k ⊕ α) := Equiv.sumCongr swapFinFour (Equiv.refl _)
  have hσ_adj : ∀ w₁ w₂, G.Adj (σ w₁) (σ w₂) ↔ G.Adj w₁ w₂ := fun w₁ w₂ ↦ by
    rcases w₁ with a | j | r <;> rcases w₂ with b | j' | r' <;>
      simp [σ, hG, swapFinFour_path, swapFinFour_zero_one]
  let y : (Fin 4 ⊕ Fin k ⊕ α) → ℝ := if x (.inl 1) ≤ x (.inl 0) then x else x ∘ σ
  have hy_pos : ∀ i, 0 < y i := fun i ↦ by
    dsimp only [y]; split_ifs; exacts [hx_pos i, hx_pos (σ i)]
  have hy_ne : y ≠ 0 := Function.ne_iff.mpr ⟨.inl 0, (hy_pos (.inl 0)).ne'⟩
  have hy_eig : G.adjMatrix ℝ *ᵥ y = ρ • y := by
    dsimp only [y]; split_ifs
    · exact hx_eig
    · ext u; have hu := congrFun hx_eig (σ u)
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul] at hu ⊢
      exact hu ▸ Fintype.sum_equiv σ _ _ fun w ↦ by simp only [hσ_adj u w]
  have hyv0_le : y v₀ ≤ y (.inl 0) := by
    dsimp only [y]; split_ifs; · linarith
    change x v₀ ≤ x (.inl 1); linarith
  let S : Set (Fin 4 ⊕ Fin k ⊕ α) := {w | ∃ r : α, w = .inr (.inr r)}
  have hS_sub : S ⊆ G.neighborSet v₀ \ insert (.inl 0) (G.neighborSet (.inl 0)) := by
    rintro _ ⟨r, rfl⟩; simp [SimpleGraph.mem_neighborSet, v₀, hG]
  have hS_ne : S.Nonempty := let ⟨r₀⟩ := ‹Nonempty α›; ⟨.inr (.inr r₀), r₀, rfl⟩
  exact (lem_wu_xiao_hong hG_conn (fun i ↦ (hy_pos i).le) hy_ne hy_eig hyv0_le hS_sub
    hS_ne).trans_eq (rotatePendantToSkIso hk hb hG hH1 hH2 hH3).adjSpectralRadius_eq

/-- For even `m ≥ 12`, `(graphG2 m).adjSpectralRadius < (graphLm m).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphG2_lt_graphLm {m : ℕ} (hm_even : Even m) (hm : 12 ≤ m) :
    (graphG2 m).adjSpectralRadius < (graphLm m).adjSpectralRadius := by
  by_cases hρ3 : (graphG2 m).adjSpectralRadius ≤ 3
  · have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact (hρ3.trans_lt ((Real.lt_sqrt (by norm_num)).mpr (by linarith))).trans
      (lem_Lm_bounds hm_even hm).1
  · push Not at hρ3
    exact c5BlowupPendant_lt_skTwoPendant (by omega) (by omega) (by simp)
      (fun u v ↦ by rcases u with a | j | ⟨⟩ <;> rcases v with b | j' | ⟨⟩ <;> simp)
      (graphG2_connected (by omega)) hρ3 (graphLm_adj_inl_inl m) (graphLm_adj_inl_inr m)
      (graphLm_adj_inr_inr m)

/-- For even `m ≥ 14`, `(graphG5 m).adjSpectralRadius < (graphLm m).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphG5_lt_graphLm {m : ℕ} (hm_even : Even m) (hm : 14 ≤ m) :
    (graphG5 m).adjSpectralRadius < (graphLm m).adjSpectralRadius := by
  by_cases hρ3 : (graphG5 m).adjSpectralRadius ≤ 3
  · have hm14 : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact (hρ3.trans_lt ((Real.lt_sqrt (by norm_num)).mpr (by linarith))).trans
      (lem_Lm_bounds hm_even (by omega)).1
  · push Not at hρ3
    exact (c5BlowupPendant_lt_skTwoPendant (by omega) (by omega) (by simp)
      (fun u v ↦ by rcases u with a | j | r <;> rcases v with b | j' | r' <;> simp)
      (graphG5_connected (by omega)) hρ3 (graphG4_adj_inl_inl m) (graphG4_adj_inl_inr m)
      (graphG4_adj_inr_inr m)).trans (adjSpectralRadius_graphG4_lt_graphLm hm_even (by omega))

/-- For even `m ≥ 18` with `m % 5 = 3`,
`(graphG6 m).adjSpectralRadius < (graphLm m).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphG6_lt_graphLm {m : ℕ} (hm_even : Even m) (hmod : m % 5 = 3)
    (hm : 18 ≤ m) : (graphG6 m).adjSpectralRadius < (graphLm m).adjSpectralRadius := by
  set ρ6 : ℝ := (graphG6 m).adjSpectralRadius
  have ⟨hL_lo, _⟩ := lem_Lm_bounds hm_even (by omega)
  by_cases hle : ρ6 ≤ Real.sqrt ((m : ℝ) - 5 / 2)
  · exact lt_of_le_of_lt hle hL_lo
  · push Not at hle; have hm18 : (18 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hρ6_gt3 : 3 < ρ6 := lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith)) hle.le
    have hF6_0 := eval_polyF6_adjSpectralRadius_graphG6 hmod (by omega)
    have hmonoF6 : StrictMonoOn (fun x : ℝ ↦ (polyF6 m).eval x)
        (Set.Ici (max 2 (Real.sqrt ((m : ℝ) - 3)))) := fun x hx y hy hxy ↦ by
      have hshift : ∀ z : ℝ, (polyF6 m).eval z = (polyY m).eval z + 4 * ((m : ℝ) - 3) / 15 :=
        fun z ↦ by simp only [eval_polyF6, eval_polyY]; ring
      dsimp only; rw [hshift x, hshift y]; linarith [strictMonoOn_eval_polyY m hx hy hxy]
    set s2 : ℝ := Real.sqrt ((m : ℝ) - 2)
    have hs2_sq : s2 ^ 2 = (m : ℝ) - 2 := Real.sq_sqrt (by linarith)
    have hs2_ge4 : 4 ≤ s2 := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hF6_s2 : 0 < (polyF6 m).eval s2 := by
      have hm_s2 : (polyF6 m).eval s2 = (s2 * (3 * s2 - 5) - 3) / 5 := by
        rw [eval_polyF6, show (m : ℝ) = s2 ^ 2 + 2 by linarith]; ring
      linarith [mul_le_mul hs2_ge4 (show (7 : ℝ) ≤ 3 * s2 - 5 by linarith) (by norm_num)
        (by linarith)]
    have hρ6_lt_s2 : ρ6 < s2 := lt_of_strictMonoOn_lt hmonoF6
      (max_le (by linarith) ((Real.sqrt_le_sqrt (by linarith)).trans hle.le))
      (max_le (by linarith) (Real.sqrt_le_sqrt (by linarith))) (by rw [hF6_0]; exact hF6_s2)
    set t : ℝ := (m : ℝ) - 2 - ρ6 ^ 2
    have ht : 0 < t := sub_pos.mpr (hs2_sq ▸ (sq_lt_sq₀ (by linarith) (by linarith)).mpr hρ6_lt_s2)
    have hdiff_neg : (polyL m).eval ρ6 - ρ6 ^ 2 * (polyF6 m).eval ρ6 < 0 := by
      have hid : (polyL m).eval ρ6 - ρ6 ^ 2 * (polyF6 m).eval ρ6 =
          -(ρ6 * (ρ6 * (ρ6 ^ 2 / 10 + 19 / 10) - 2) - 1) -
            t * (ρ6 ^ 2 * (ρ6 - 19 / 10) + ρ6 + 1 / 2) := by
        rw [eval_polyL, eval_polyF6, show (m : ℝ) = ρ6 ^ 2 + 2 + t by dsimp [t]; ring]; ring
      have hρ6_sq9 : 9 < ρ6 ^ 2 := by linarith [(sq_lt_sq₀ (by norm_num) (by linarith)).mpr hρ6_gt3]
      have h_in : 6 < ρ6 * (ρ6 ^ 2 / 10 + 19 / 10) := by
        linarith [mul_lt_mul_of_pos_right hρ6_gt3 (show 0 < ρ6 ^ 2 / 10 + 19 / 10 by positivity),
          mul_lt_mul_of_pos_left (show (28 / 10 : ℝ) < ρ6 ^ 2 / 10 + 19 / 10 by linarith)
            (by norm_num : (0 : ℝ) < 3)]
      have h1 : 1 < ρ6 * (ρ6 * (ρ6 ^ 2 / 10 + 19 / 10) - 2) := by
        linarith [mul_lt_mul_of_pos_left
          (show (4 : ℝ) < ρ6 * (ρ6 ^ 2 / 10 + 19 / 10) - 2 by linarith) (by linarith : 0 < ρ6)]
      have ⟨hρ6_19, hρ6_0⟩ : 0 < ρ6 - 19 / 10 ∧ 0 < ρ6 := ⟨by linarith, by linarith⟩
      have h2 : 0 < t * (ρ6 ^ 2 * (ρ6 - 19 / 10) + ρ6 + 1 / 2) := by positivity
      rw [hid]; linarith
    rw [hF6_0, mul_zero, sub_zero] at hdiff_neg
    exact lt_of_strictMonoOn_lt (strictMonoOn_eval_polyL m) (max_le (by linarith) hle.le)
      (max_le (two_le_adjSpectralRadius_graphLm (by omega)) hL_lo.le)
      (by rw [eval_polyL_adjSpectralRadius_graphLm hm_even (by omega)]; exact hdiff_neg)

/-- For `5 ≤ b ≤ a` with `m = a * b + 1` even and `258 ≤ m`,
`(SimpleGraph.subdividedCompleteBipartite a b).adjSpectralRadius <
  (graphLm m).adjSpectralRadius`. -/
theorem adjSpectralRadius_subdividedCompleteBipartite_lt_graphLm {a b m : ℕ} (hba : b ≤ a)
    (hb : 5 ≤ b) (hm_eq : m = a * b + 1) (hm_even : Even m) (hm : 258 ≤ m) :
    (SimpleGraph.subdividedCompleteBipartite a b).adjSpectralRadius <
      (graphLm m).adjSpectralRadius := by
  set ρSK : ℝ := (SimpleGraph.subdividedCompleteBipartite a b).adjSpectralRadius
  have ⟨hL_lo, _⟩ := lem_Lm_bounds hm_even (by omega)
  by_cases hle : ρSK ≤ Real.sqrt ((m : ℝ) - 5 / 2)
  · exact lt_of_le_of_lt hle hL_lo
  · push Not at hle
    have hab : (257 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast (by omega : 257 ≤ a * b)
    have hb_real : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have ha_real : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hb.trans hba
    have hsum_le : 5 * ((a : ℝ) + (b : ℝ)) ≤ (a : ℝ) * (b : ℝ) + 25 := by
      linarith [mul_nonneg (sub_nonneg.mpr ha_real) (sub_nonneg.mpr hb_real),
        show ((a : ℝ) - 5) * ((b : ℝ) - 5) =
          (a : ℝ) * (b : ℝ) - 5 * ((a : ℝ) + (b : ℝ)) + 25 by ring]
    have hm_cast : (m : ℝ) = (a : ℝ) * (b : ℝ) + 1 := by exact_mod_cast hm_eq
    have h15_lt : 15 < ρSK := lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith)) hle.le
    set d : ℝ := ρSK - 15; have hd : 0 < d := sub_pos.mpr h15_lt
    have hFab0 := SimpleGraph.eval_subdividedBipartitePoly_adjSpectralRadius
      (a := a) (b := b) (by omega) (by omega)
    have hdiff_neg : (polyL m).eval ρSK -
        ρSK * (SimpleGraph.subdividedBipartitePoly a b).eval ρSK < 0 := by
      have hid : (polyL m).eval (15 + d) -
          (15 + d) * (SimpleGraph.subdividedBipartitePoly a b).eval (15 + d) =
          (-98 * ((a : ℝ) * (b : ℝ)) + 420 * ((a : ℝ) + (b : ℝ)) - 1161) +
            d * (-14 * ((a : ℝ) * (b : ℝ)) + 58 * ((a : ℝ) + (b : ℝ)) - 160) +
            d ^ 2 * (-((a : ℝ) * (b : ℝ)) / 2 + 2 * ((a : ℝ) + (b : ℝ)) - 11 / 2) := by
        rw [eval_polyL, SimpleGraph.eval_subdividedBipartitePoly, hm_cast]; push_cast; ring
      rw [(add_sub_cancel 15 ρSK).symm, hid]
      linarith [mul_nonpos_of_nonneg_of_nonpos hd.le
          (show -14 * ((a : ℝ) * (b : ℝ)) + 58 * ((a : ℝ) + (b : ℝ)) - 160 ≤ 0 by linarith),
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d)
          (show -((a : ℝ) * (b : ℝ)) / 2 + 2 * ((a : ℝ) + (b : ℝ)) - 11 / 2 ≤ 0 by linarith)]
    rw [hFab0, mul_zero, sub_zero] at hdiff_neg
    exact lt_of_strictMonoOn_lt (strictMonoOn_eval_polyL m) (max_le (by linarith) hle.le)
      (max_le (two_le_adjSpectralRadius_graphLm (by omega)) hL_lo.le)
      (by rw [eval_polyL_adjSpectralRadius_graphLm hm_even (by omega)]; exact hdiff_neg)

/-- For `3 ≤ a`, `3 ≤ b`, `1 ≤ k ≤ 3`, and `m = a * b + 1 + k * (a - 1) ≥ 258`,
`(graphSubcase12Aux a b k).adjSpectralRadius < √(m - 5 / 2)`. -/
theorem adjSpectralRadius_graphSubcase12Aux_lt_sqrt {a b k m : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hm_eq : m = a * b + 1 + k * (a - 1)) (hm : 258 ≤ m) :
    (graphSubcase12Aux a b k).adjSpectralRadius < Real.sqrt ((m : ℝ) - 5 / 2) := by
  classical
  set G := graphSubcase12Aux a b k; set ρ : ℝ := G.adjSpectralRadius
  by_contra! hle
  have hm258 : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h15_lt : 15 < ρ := lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith)) hle
  have hsq_ge : (m : ℝ) - 5 / 2 ≤ ρ ^ 2 := Real.sq_sqrt (show 0 ≤ (m : ℝ) - 5 / 2 by linarith) ▸
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr hle
  obtain ⟨v, hv_pos, -, hv_eig⟩ := (graphSubcase12Aux_connected (a := a) (b := b) (k := k)
    (by omega) (by omega)).exists_pos_unit_eigenvector_adjSpectralRadius
  have hrow : ∀ u, (∑ i : Fin a, if G.Adj u (.inl (.inl i)) then v (.inl (.inl i)) else 0) +
      ((∑ j : Fin b, if G.Adj u (.inl (.inr (.inl j))) then v (.inl (.inr (.inl j))) else 0) +
        if G.Adj u (.inl (.inr (.inr ()))) then v (.inl (.inr (.inr ()))) else 0) +
      (∑ r : Fin k, if G.Adj u (.inr r) then v (.inr r) else 0) = ρ * v u := fun u ↦ by
    have hu := congrFun hv_eig u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Pi.smul_apply, smul_eq_mul] at hu
    rwa [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique
      (fun x : Unit ↦ if G.Adj u (.inl (.inr (.inr x))) then v (.inl (.inr (.inr x))) else 0)] at hu
  let a₀ : Fin a := ⟨0, by omega⟩; let A₁ : Finset (Fin a) := Finset.univ.erase a₀
  let b₀ : Fin b := ⟨0, by omega⟩; let B₁ : Finset (Fin b) := Finset.univ.erase b₀
  let sA0 : ℝ := v (.inl (.inl a₀)); let sA1 : ℝ := ∑ i ∈ A₁, v (.inl (.inl i))
  let sB0 : ℝ := v (.inl (.inr (.inl b₀))); let sB1 : ℝ := ∑ j ∈ B₁, v (.inl (.inr (.inl j)))
  let sS : ℝ := v (.inl (.inr (.inr ()))); let sV1 : ℝ := ∑ r : Fin k, v (.inr r)
  have ⟨hA_if0, hA_if1⟩ := sum_fin_ite_zero (by omega : 1 ≤ a) fun i ↦ v (.inl (.inl i))
  have ⟨hB_if0, hB_if1⟩ := sum_fin_ite_zero (by omega : 1 ≤ b) fun j ↦ v (.inl (.inr (.inl j)))
  have hsA : sA1 = (∑ i, v (.inl (.inl i))) - sA0 := Finset.sum_erase_eq_sub (Finset.mem_univ a₀)
  have hsB : sB1 = (∑ j, v (.inl (.inr (.inl j)))) - sB0 :=
    Finset.sum_erase_eq_sub (Finset.mem_univ b₀)
  have hE1 : ρ * sA0 - sB1 - sS = 0 := by
    have h := hrow (.inl (.inl a₀)); simp [G, a₀, ite_not, hB_if0] at h
    dsimp [sA0, sB0, sS, a₀, b₀] at h hsB ⊢; linarith
  have hE2 : ρ * sA1 - ((a : ℝ) - 1) * (sB0 + sB1 + sV1) = 0 := by
    have hcard : (A₁.card : ℝ) = (a : ℝ) - 1 := by
      simp [A₁, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub (by omega : 1 ≤ a)]
    have hai : ∀ i ∈ A₁, ρ * v (.inl (.inl i)) = sB0 + sB1 + sV1 := fun i hi ↦ by
      have hi0 : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      have h := hrow (.inl (.inl i)); simp [G, hi0] at h
      dsimp [sB0, b₀, sV1] at h hsB ⊢; linarith
    rw [show ρ * sA1 = ∑ i ∈ A₁, ρ * v (.inl (.inl i)) from Finset.mul_sum _ _ _,
      Finset.sum_congr rfl hai, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hE3 : ρ * sB0 - sA1 - sS = 0 := by
    have h := hrow (.inl (.inr (.inl b₀))); simp [G, b₀, ite_not, hA_if0] at h
    dsimp [sB0, sA0, sS, a₀, b₀] at h hsA ⊢; linarith
  have hE4 : ρ * sB1 - ((b : ℝ) - 1) * (sA0 + sA1) = 0 := by
    have hcard : (B₁.card : ℝ) = (b : ℝ) - 1 := by
      simp [B₁, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub (by omega : 1 ≤ b)]
    have hbj : ∀ j ∈ B₁, ρ * v (.inl (.inr (.inl j))) = sA0 + sA1 := fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have h := hrow (.inl (.inr (.inl j))); simp [G, hj0] at h
      dsimp [sA0, a₀] at h hsA ⊢; linarith
    rw [show ρ * sB1 = ∑ j ∈ B₁, ρ * v (.inl (.inr (.inl j))) from Finset.mul_sum _ _ _,
      Finset.sum_congr rfl hbj, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hE5 : ρ * sS - sA0 - sB0 = 0 := by
    have h := hrow (.inl (.inr (.inr ()))); simp [G, hA_if1, hB_if1] at h
    dsimp [sS, sA0, a₀, sB0, b₀] at h ⊢; linarith
  have hE6 : ρ * sV1 - (k : ℝ) * sA1 = 0 := by
    have hr_eq : ∀ r : Fin k, ρ * v (.inr r) = sA1 := fun r ↦ by
      have h := hrow (.inr r); simp [G, ite_not, hA_if0] at h
      dsimp [sA0, a₀] at h hsA ⊢; linarith
    rw [show ρ * sV1 = ∑ r : Fin k, ρ * v (.inr r) from Finset.mul_sum _ _ _,
      Finset.sum_congr rfl fun r _ ↦ hr_eq r]; simp
  let A : ℝ := (a : ℝ); let B : ℝ := (b : ℝ); let K : ℝ := (k : ℝ)
  have hm_real : (m : ℝ) = A * B + 1 + K * (A - 1) := by
    dsimp [A, B, K]; rw [hm_eq]; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let c2 : ℝ := A * B * K + 3 * A * B + A * K - 2 * A - B * K - 2 * B - K + 1
  let P : ℝ := ρ ^ 6 - (m : ℝ) * ρ ^ 4 + c2 * ρ ^ 2 -
    2 * (A - 1) * (B - 1) * ρ - K * (A - 1) * (B - 1)
  have hP_mul : P * sA1 = 0 := by
    dsimp only [P, c2]; rw [hm_real]
    linear_combination ρ * (A - 1) * (B * ρ ^ 2 - B - ρ ^ 2 + ρ + 1) * hE1 +
      ρ * (ρ ^ 4 - (B + 1) * ρ ^ 2 + B - 1) * hE2 +
      ρ * (A - 1) * (ρ - 1) * (ρ ^ 2 + ρ + 1 - B) * hE3 +
      ρ * (A - 1) * (ρ - 1) * (ρ ^ 2 + ρ - 1) * hE4 +
      ρ * (A - 1) * (ρ ^ 2 + (B - 1) * ρ - B + 1) * hE5 +
      (A - 1) * (ρ ^ 4 - (B + 1) * ρ ^ 2 + B - 1) * hE6
  have hsA1_pos : 0 < sA1 := Finset.sum_pos (fun i _ ↦ hv_pos (.inl (.inl i)))
    ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [a₀], Finset.mem_univ _⟩⟩
  have hP0 : P = 0 := (mul_eq_zero.mp hP_mul).resolve_right hsA1_pos.ne'
  set u : ℝ := A - 3; set w : ℝ := B - 3; set z : ℝ := K - 1; set t : ℝ := ρ ^ 2 - ((m : ℝ) - 5 / 2)
  have hu : 0 ≤ u := sub_nonneg.mpr (by dsimp [A]; exact_mod_cast ha)
  have hw : 0 ≤ w := sub_nonneg.mpr (by dsimp [B]; exact_mod_cast hb)
  have hz : 0 ≤ z := sub_nonneg.mpr (by dsimp [K]; exact_mod_cast hk1)
  have hK3 : K ≤ 3 := by dsimp [K]; exact_mod_cast hk3
  have ht : 0 ≤ t := sub_nonneg.mpr hsq_ge
  have hAB1_pos : 0 < (A - 1) * (B - 1) := mul_pos (by linarith) (by linarith)
  let D : ℝ := c2 - 5 / 2 * (m : ℝ) + 25 / 4
  have huwz_ge : 242 ≤ u * w + 6 * u + 3 * w := by
    linarith [show A * B + 1 + 3 * (A - 1) = u * w + 6 * u + 3 * w + 16 by dsimp [u, w]; ring,
      mul_le_mul_of_nonneg_right hK3 (by linarith : 0 ≤ A - 1)]
  have hD_gt : (11 / 5) * ((A - 1) * (B - 1)) < 15 * D := by
    have hnn : 0 ≤ 60 * u * w * z + 74 * u * w + 90 * u * z + 120 * w * z + 51 * w + 180 * z := by
      positivity
    linarith [show 60 * D - 9 * ((A - 1) * (B - 1)) =
      60 * u * w * z + 74 * u * w + 90 * u * z + 120 * w * z + 51 * w + 180 * z +
        7 * (u * w + 6 * u + 3 * w) - 21 by dsimp [D, c2]; rw [hm_real]; dsimp [u, w, z]; ring]
  have hP_id : P = ρ ^ 2 * (t ^ 2 + ((m : ℝ) - 5) * t + D) -
      2 * ((A - 1) * (B - 1)) * ρ - K * ((A - 1) * (B - 1)) := by dsimp [P, D, t]; ring
  have h1 : ρ ^ 2 * D ≤ ρ ^ 2 * (t ^ 2 + ((m : ℝ) - 5) * t + D) := mul_le_mul_of_nonneg_left
    (by linarith [sq_nonneg t, mul_nonneg (show 0 ≤ (m : ℝ) - 5 by linarith) ht]) (sq_nonneg ρ)
  have h2 : K * ((A - 1) * (B - 1)) ≤ 3 * ((A - 1) * (B - 1)) :=
    mul_le_mul_of_nonneg_right hK3 hAB1_pos.le
  have h3 : (11 / 5) * ((A - 1) * (B - 1)) * ρ < ρ ^ 2 * D := by
    have := mul_lt_mul_of_pos_left
      (hD_gt.trans (mul_lt_mul_of_pos_right h15_lt (by linarith))) (by linarith : 0 < ρ)
    linarith [show ρ * (ρ * D) = ρ ^ 2 * D by ring,
      show ρ * ((11 / 5) * ((A - 1) * (B - 1))) = (11 / 5) * ((A - 1) * (B - 1)) * ρ by ring]
  linarith [mul_lt_mul_of_pos_left h15_lt (mul_pos (by norm_num : (0 : ℝ) < 1 / 5) hAB1_pos)]

/-! ### 5. Existence of Spectral Extremal Graphs for Even Size $m \ge 6$ -/

private def padGraph {U : Type*} (K : SimpleGraph U) {N : ℕ} (ι : U ↪ Fin N) :
    SimpleGraph (Fin N) where
  Adj x y := ∃ a b : U, ι a = x ∧ ι b = y ∧ K.Adj a b
  symm.symm _ _ := fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩
  loopless.irrefl _ := fun ⟨a, _, ha, hb, hab⟩ ↦
    K.loopless.irrefl a (ι.injective (ha.trans hb.symm) ▸ hab)

private noncomputable def padGraphIsoNonIsolatedInduce {U : Type*} [Fintype U] {K : SimpleGraph U}
    [DecidableRel K.Adj] (hdeg : ∀ a : U, 0 < K.degree a) {N : ℕ} (ι : U ↪ Fin N)
    [DecidableRel (padGraph K ι).Adj] :
    K ≃g nonIsolatedInduce (padGraph K ι) := by
  classical
  have hmem_iff : ∀ x : Fin N, x ∈ nonIsolatedSet (padGraph K ι) ↔ ∃ a : U, ι a = x := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hpos : 0 < (padGraph K ι).degree x := (mem_nonIsolatedSet _ x).mp hx
      rw [← (padGraph K ι).card_neighborFinset_eq_degree, Finset.card_pos] at hpos
      obtain ⟨y, hy⟩ := hpos
      obtain ⟨a, _, ha, _, _⟩ := ((padGraph K ι).mem_neighborFinset x y).mp hy; exact ⟨a, ha⟩
    · subst ha; have ha_pos := hdeg a
      rw [← K.card_neighborFinset_eq_degree, Finset.card_pos] at ha_pos; obtain ⟨b, hb⟩ := ha_pos
      exact mem_nonIsolatedSet_of_adj ⟨a, b, rfl, rfl, (K.mem_neighborFinset a b).mp hb⟩
  exact
    { toFun := fun a ↦ ⟨ι a, (hmem_iff (ι a)).mpr ⟨a, rfl⟩⟩
      invFun := fun x ↦ Classical.choose ((hmem_iff x.1).mp x.2)
      left_inv := fun a ↦
        ι.injective (Classical.choose_spec ((hmem_iff (ι a)).mp ((hmem_iff (ι a)).mpr ⟨a, rfl⟩)))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec ((hmem_iff x.1).mp x.2))
      map_rel_iff' := fun {a b} ↦ ⟨fun ⟨_, _, ha, hb, hab⟩ ↦ ι.injective ha ▸ ι.injective hb ▸ hab,
        fun hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩ }

private lemma exists_padded_on_fin_two_mul {W : Type*} [Fintype W] {m : ℕ}
    [∀ G' : SimpleGraph (Fin (2 * m)), DecidableRel G'.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : IsTriangleFreeNonBipartiteOfSize m H) :
    ∃ G' : SimpleGraph (Fin (2 * m)),
      IsTriangleFreeNonBipartiteOfSize m G' ∧ G'.adjSpectralRadius = H.adjSpectralRadius := by
  classical
  have h1 : Fintype.card (nonIsolatedSet H) ≤ ∑ u : nonIsolatedSet H, H.degree u.1 :=
    Fintype.card_eq_sum_ones (α := nonIsolatedSet H) ▸
      Finset.sum_le_sum fun u _ ↦ (mem_nonIsolatedSet H u.1).mp u.2
  have h2 : (∑ u : nonIsolatedSet H, H.degree u.1) ≤ ∑ v : W, H.degree v :=
    ((Finset.sum_map Finset.univ ⟨Subtype.val, Subtype.val_injective⟩
      fun v ↦ H.degree v).symm).trans_le (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hcard : Fintype.card (nonIsolatedSet H) ≤ 2 * m := by
    have hc := (h1.trans h2).trans_eq H.sum_degrees_eq_twice_card_edges
    rwa [(isTriangleFreeNonBipartiteOfSize_iff m H).mp hH |>.2.2] at hc
  let ι : nonIsolatedSet H ↪ Fin (2 * m) :=
    (Fintype.equivFin (nonIsolatedSet H)).toEmbedding.trans (Fin.castLEEmb hcard)
  let G' : SimpleGraph (Fin (2 * m)) := padGraph (nonIsolatedInduce H) ι
  let iso := padGraphIsoNonIsolatedInduce (degree_nonIsolatedInduce_pos H) ι
  exact ⟨G', by rwa [← isTriangleFreeNonBipartiteOfSize_nonIsolatedInduce_iff G' m,
      ← isTriangleFreeNonBipartiteOfSize_iff_of_iso iso m,
      isTriangleFreeNonBipartiteOfSize_nonIsolatedInduce_iff H m],
    by rw [← adjSpectralRadius_nonIsolatedInduce G', ← iso.adjSpectralRadius_eq,
      adjSpectralRadius_nonIsolatedInduce H]⟩

/-- For every even `m ≥ 6`, there exists a finite simple graph `G` on `Fin n` attaining
`IsSpectralExtremal m G`. -/
theorem exists_isSpectralExtremal {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsSpectralExtremal m G := by
  classical
  let S : Finset (SimpleGraph (Fin (2 * m))) :=
    Finset.univ.filter fun G ↦ IsTriangleFreeNonBipartiteOfSize m G
  obtain ⟨G_Lm, hG_Lm, _⟩ := exists_padded_on_fin_two_mul (graphLm m)
    (graphLm_isTriangleFreeNonBipartiteOfSize hm_even hm)
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ := Finset.exists_max_image S (fun G ↦ G.adjSpectralRadius)
    ⟨G_Lm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG_Lm⟩⟩
  refine ⟨2 * m, G₀, inferInstance, (isSpectralExtremal_iff m G₀).mpr
    ⟨(Finset.mem_filter.mp hG₀_mem).2, fun n H _ hH ↦ ?_⟩⟩
  obtain ⟨G_H, hG_H, hρ_eq⟩ := exists_padded_on_fin_two_mul H hH
  exact hρ_eq ▸ hG₀_max G_H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG_H⟩)

end Papers.arxiv_2304_00716
