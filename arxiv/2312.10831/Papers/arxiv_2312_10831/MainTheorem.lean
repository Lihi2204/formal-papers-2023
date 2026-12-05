module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.GeneratorExpansion
public import Papers.arxiv_2312_10831.InterpolatorError

import Mathlib.Analysis.Convex.Topology

/-!
# Main Theorem: Steady-State Dirichlet Approximation of the Wright–Fisher Model

Proves the auxiliary boundary-growth lemma (`\label{lem:secondterm}`) and the main theorem
(`\label{thm:main}`, `\label{eq:main}`) bounding the smooth test-function distance
$d_{\mathcal{M}_4}(\bm{U}, \bm{Z})$ between the stationary distribution of the $K$-type,
size-$N$ Wright–Fisher Markov chain with parent-independent mutation $p_m = \beta_m / (2 N)$ and
the $\mathrm{Dir}(\bm{\beta})$ distribution (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`).

## Main declarations

- `isCompact_closedTrimmedSimplex`, `measurableSet_closedTrimmedSimplex`: compactness and
  measurability of $\bar{\nabla}^K_N = \mathrm{Conv}(\nabla^K_N)$.
- `lemma_secondterm`: combined growth and generator-bound estimates (`\label{lem:secondterm}`).
- `theorem_main_metric`: distributional form of **Theorem~\ref{thm:main}** (`\label{eq:main}`),
  bounding `smoothMetric 4 (wfStationaryLaw ...) (dirichletSimplexLaw β)`.
- `theorem_main`: random-vector form of **Theorem~\ref{thm:main}** (`\label{eq:main}`),
  bounding `smoothDist 4 U Z ℙ` for random vectors `U` and `Z` with the stationary Wright–Fisher
  and Dirichlet laws.
- `theorem_main_nonvacuity`: concrete non-degenerate instantiation (`K = 3`, `N = 1000`,
  `β = ![2, 2, 12]`) witnessing joint satisfiability of all hypotheses of `theorem_main`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`):
  Section 1 (`\label{thm:main}`, `\label{eq:main}`, L449--455);
  Section 2.3 (`\label{lem:secondterm}`, L647--653; proof of Theorem 1, L656--696).

## Formalization notes

None (in the proof of Theorem 1, the sign of `wfGenerator_steinSol` from Erratum #2 cancels
identically inside the absolute value $|\mathbb{E} h(\bm{U}) - \mathbb{E} A h(\bm{Z})|$).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-- For $N > 0$, the trimmed closed simplex $\bar{\nabla}^K_N = \mathrm{Conv}(\nabla^K_N)$ is
compact (being the convex hull of a finite set in $\mathbb{R}^{K-1}$). -/
theorem isCompact_closedTrimmedSimplex {K N : ℕ} (hN : 0 < N) :
    IsCompact (closedTrimmedSimplex K N) := by
  have hfin : (wfTrimmedGrid K N).Finite :=
    (finite_wfSimplexGrid hN).subset fun _ hu ↦ (mem_wfTrimmedGrid_iff.mp hu).1
  rw [closedTrimmedSimplex_def]
  exact hfin.isCompact_convexHull (𝕜 := ℝ)

/-- For $N > 0$, the trimmed closed simplex $\bar{\nabla}^K_N$ is Borel measurable. -/
theorem measurableSet_closedTrimmedSimplex {K N : ℕ} (hN : 0 < N) :
    MeasurableSet (closedTrimmedSimplex K N) :=
  (isCompact_closedTrimmedSimplex hN).isClosed.measurableSet

private lemma integrable_dirichletSimplexLaw_of_continuous {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m, 0 < β m) {g : (Fin (K - 1) → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g (dirichletSimplexLaw β) := by
  let _ := isProbabilityMeasure_dirichletSimplexLaw hK hβ
  obtain ⟨M, hM⟩ := (isCompact_closedSimplex (K - 1)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_closedSimplex_dirichletSimplexLaw hK β] with z hz
  exact hM z hz

/-- **Lemma~\ref{lem:secondterm}** (`Prelimit_WF.tex`, L647--653): under Dirichlet mutation scaling
$p_m = \beta_m / (2 N)$ with $\bm{\beta} > 0$, for any fixed discrete smoothness parameter
$c > 0$, there exist $C_1(K, c) > 0$ and $C_2(\bm{\beta}, K) > 0$ such that for all $N > 0$ with
$\sum_m p_m \le 1$, all $h \in \mathcal{M}_{\mathrm{disc}, 4}(c)$, all $\bm{u} \in \nabla^K$, and
all $\bm{z} \in \bar{\nabla}^K$:
1. $|h(\bm{u})| \le |h(0)| + C_1$,
2. $|A h(\bm{z})| \le |h(0)| + C_1$,
3. $|\mathcal{G}_{\bm{Z}}(A f_h)(\bm{z})| \le C_2 \delta^{-3} B_1(f_h)$. -/
theorem lemma_secondterm {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m)
    {c : ℝ} (hc : 0 < c) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {N : ℕ} (hN : 0 < N) (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1)
      {h : (Fin (K - 1) → ℝ) → ℝ},
      h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) 4 c →
      (∀ u ∈ wfSimplexGrid K N, |h u| ≤ |h 0| + C₁) ∧
      (∀ z ∈ closedSimplex (K - 1), |interpOp (1 / (N : ℝ)) h z| ≤ |h 0| + C₁) ∧
      (∀ z ∈ closedSimplex (K - 1),
        |dirichletGenerator β
          (interpOp (1 / (N : ℝ)) (steinSol hK hN (dirichletMutProb_pos hβ hN) hp_sum h)) z| ≤
          C₂ * (1 / (N : ℝ))⁻¹ ^ 3 *
            wfDiffSeminorm K N 1 (steinSol hK hN (dirichletMutProb_pos hβ hN) hp_sum h)) := by
  obtain ⟨Ca, hCa, ha⟩ := exists_abs_interpOp_le_abs_zero_add K
  obtain ⟨Cg, hCg, hg⟩ := exists_abs_dirichletGenerator_interpOp_steinSol_dirichletMutProb_le hK hβ
  refine ⟨max c (Ca * c), lt_of_lt_of_le hc (le_max_left _ _), Cg, hCg,
    fun {N} hN hp_sum {h} hh ↦ ?_⟩
  refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (abs_le_abs_zero_add_of_mem_discreteSmoothClass hN hc.le hh hu).trans
      (add_le_add le_rfl (le_max_left _ _))
  · exact (ha hN hc.le hh z hz).trans (add_le_add le_rfl (le_max_right _ _))
  · exact hg hN (dirichletMutProb_pos hβ hN) hp_sum h hz

private lemma wfDiffSeminorm_steinSol_dirichlet_le {K N i : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) {h : (Fin (K - 1) → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) 4 c) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    wfDiffSeminorm K N i (steinSol hK hN (dirichletMutProb_pos hβ hN) hp_sum h) ≤
      (2 * c / ∑ m : Fin K, β m) * (1 / (N : ℝ)) ^ (i - 1) := by
  let s : ℝ := ∑ m : Fin K, β m
  have hs_pos : 0 < s := Finset.sum_pos (fun m _ ↦ hβ m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  let p := dirichletMutProb β N
  have hp_pos : ∀ m, 0 < p m := dirichletMutProb_pos hβ hN
  have hS_eq : mutTotal p = (s / 2) * δ := by
    simp only [p, mutTotal_dirichletMutProb, s, δ]; ring
  have hS_pos : 0 < mutTotal p := by rw [hS_eq]; positivity
  have h1m_nn : 0 ≤ 1 - mutTotal p := sub_nonneg.mpr hp_sum
  have h1m_le1 : 1 - mutTotal p ≤ 1 := by linarith
  have hpow_le : (1 - mutTotal p) ^ i ≤ 1 - mutTotal p := by
    calc (1 - mutTotal p) ^ i ≤ (1 - mutTotal p) ^ 1 := pow_le_pow_of_le_one h1m_nn h1m_le1 hi1
      _ = 1 - mutTotal p := pow_one _
  have hden_ge : mutTotal p ≤ 1 - (1 - mutTotal p) ^ i := by linarith
  have hbd := wfDiffSeminorm_steinSol_le_four hK hN hp_pos hp_sum hc hh hi1 hi4
  refine hbd.trans ?_
  calc c * δ ^ i / (1 - (1 - mutTotal p) ^ i)
      ≤ c * δ ^ i / mutTotal p := div_le_div_of_nonneg_left (by positivity) hS_pos hden_ge
    _ = (2 * c / s) * δ ^ (i - 1) := by
        rw [hS_eq]
        have hi_eq : i = (i - 1) + 1 := by omega
        nth_rw 1 [hi_eq]
        rw [pow_succ]
        field_simp [hs_pos.ne', hδ.ne']

/-- **Theorem~\ref{thm:main}** (`\label{eq:main}`, distributional form, `Prelimit_WF.tex`,
L449--455): for every $K \ge 1$ and $\bm{\beta} \in (0, \infty)^K$, there exists a constant
$C(\bm{\beta}, K) > 0$ independent of $N$ such that for all $N > 0$ with
$\sum_{m=1}^K \beta_m / (2 N) \le 1$,
$$d_{\mathcal{M}_4}(\mu_{\mathrm{WF}}^{(N)}, \mathrm{Dir}(\bm{\beta})) \le
  C(\bm{\beta}, K)\left(\frac{1}{N} + \frac{1}{N^{\beta_K / 2}}(1 + N^2)\right).$$ -/
theorem theorem_main_metric {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1),
      smoothMetric 4
          (wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum)
          (dirichletSimplexLaw β) ≤
        C * (1 / (N : ℝ) +
          (1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
  by_cases hK1 : K = 1
  · subst hK1
    refine ⟨1, zero_lt_one, fun {N} hN hp_sum ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hRHS_nn : 0 ≤ 1 * (1 / (N : ℝ) +
        (1 / (N : ℝ) ^ (β ⟨0, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
      have : 0 < (N : ℝ) ^ (β ⟨0, by omega⟩ / 2) := Real.rpow_pos_of_pos hNpos _
      positivity
    refine smoothMetric_le_of_forall hRHS_nn fun h _ ↦ ?_
    let _ := isProbabilityMeasure_wfStationaryLaw (le_refl 1) hN
      (dirichletMutProb_pos hβ hN) hp_sum
    let _ := isProbabilityMeasure_dirichletSimplexLaw (le_refl 1) hβ
    have hcon : h = fun _ : Fin (1 - 1) → ℝ ↦ h 0 :=
      funext fun y ↦ congrArg h (funext fun i ↦ Fin.elim0 i)
    rw [hcon, integral_const, integral_const, probReal_univ, probReal_univ, one_smul,
      sub_self, abs_zero]
    exact hRHS_nn
  · let s : ℝ := ∑ m : Fin K, β m
    have hs_pos : 0 < s := Finset.sum_pos (fun m _ ↦ hβ m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨Cd, hCd, hconv_all⟩ := exists_smoothMetric_le_discreteSmoothClass
    obtain ⟨C', hC', hconv⟩ := hconv_all (K - 1)
    obtain ⟨Cagx, hCagx, hagx⟩ := exists_abs_interpOp_wfGenerator_sub_dirichletGenerator_le hK hβ
    obtain ⟨C1, hC1, C2, hC2, hsec⟩ := lemma_secondterm hK hβ hCd
    obtain ⟨Ctail, hCtail, htail⟩ := dirichletSimplexLaw_compl_closedTrimmedSimplex_le hK hβ
    let M₁ : ℝ := Cagx * (8 * Cd / s)
    let M₂ : ℝ := max (2 * C1) (C2 * (2 * Cd / s)) * Ctail
    let C : ℝ := max (M₁ + C') M₂
    have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [M₁]; positivity) (le_max_left _ _)
    refine ⟨C, hC_pos, fun {N} hN hp_sum ↦ ?_⟩
    let δ : ℝ := 1 / (N : ℝ)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hδ : 0 < δ := one_div_pos.mpr hNpos
    have hδ_le1 : δ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN)
    let μ := wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum
    let ν := dirichletSimplexLaw β
    let _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum
    let _ : IsProbabilityMeasure ν := isProbabilityMeasure_dirichletSimplexLaw hK hβ
    have hμ_supp : μ (scaledGrid (K - 1) δ)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr fun _ hu ↦ (mem_wfSimplexGrid_iff.mp hu).2)
        (wfStationaryLaw_compl_wfSimplexGrid hK hN (dirichletMutProb_pos hβ hN) hp_sum)
    have hμ_l1 : Integrable (vecL1Norm (d := K - 1)) μ :=
      integrable_wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum _
    have hν_l1 : Integrable (vecL1Norm (d := K - 1)) ν := by
      refine integrable_dirichletSimplexLaw_of_continuous hK hβ ?_
      have : (vecL1Norm (d := K - 1)) = fun x ↦ ∑ i : Fin (K - 1), |x i| := funext vecL1Norm_def
      rw [this]; fun_prop
    have hmet := hconv hδ inferInstance inferInstance hμ_supp hμ_l1 hν_l1
    have hB_bound : ∀ h ∈ discreteSmoothClass (K - 1) δ 4 Cd,
        |∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| ≤
          M₁ * δ + M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
      intro h hh
      let h₀ : (Fin (K - 1) → ℝ) → ℝ := fun x ↦ h x - h 0
      have hh₀ : h₀ ∈ discreteSmoothClass (K - 1) δ 4 Cd :=
        sub_const_mem_discreteSmoothClass hh (h 0)
      have hh₀_zero : h₀ 0 = 0 := sub_self _
      have hAh_int : Integrable (interpOp δ h) ν :=
        integrable_dirichletSimplexLaw_of_continuous hK hβ
          (contDiff_three_interpOp hδ h).continuous
      have hshift_eq : ∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν =
          ∫ x, h₀ x ∂μ - ∫ x, interpOp δ h₀ x ∂ν := by
        have h1 : ∫ x, h₀ x ∂μ = ∫ x, h x ∂μ - h 0 := by
          dsimp only [h₀]
          rw [integral_sub (integrable_wfStationaryLaw hK hN _ hp_sum h) (integrable_const _),
            integral_const, probReal_univ, one_smul]
        have hAh₀ : interpOp δ h₀ = fun x ↦ interpOp δ h x - h 0 := funext fun x ↦ by
          dsimp only [h₀]
          rw [interpOp_fun_sub, interpOp_const]
        have h2 : ∫ x, interpOp δ h₀ x ∂ν = ∫ x, interpOp δ h x ∂ν - h 0 := by
          rw [hAh₀, integral_sub hAh_int (integrable_const _), integral_const, probReal_univ,
            one_smul]
        linarith
      rw [hshift_eq]
      let p := dirichletMutProb β N
      have hp_pos : ∀ m, 0 < p m := dirichletMutProb_pos hβ hN
      have hp_nn : ∀ m, 0 ≤ p m := fun m ↦ (hp_pos m).le
      let f := steinSol hK hN hp_pos hp_sum h₀
      let S := closedTrimmedSimplex K N
      have hS_meas : MeasurableSet S := measurableSet_closedTrimmedSimplex hN
      let Eμ : ℝ := ∫ x, h₀ x ∂μ
      have hAf_cd2 : ContDiff ℝ 2 (interpOp δ f) :=
        (contDiff_three_interpOp hδ f).of_le (by norm_num)
      have hgen_zero : ∫ z, dirichletGenerator β (interpOp δ f) z ∂ν = 0 :=
        integral_dirichletGenerator_eq_zero hK hβ hAf_cd2
      have hAh₀_int : Integrable (interpOp δ h₀) ν :=
        integrable_dirichletSimplexLaw_of_continuous hK hβ
          (contDiff_three_interpOp hδ h₀).continuous
      have hGZ_int : Integrable (dirichletGenerator β (interpOp δ f)) ν :=
        integrable_dirichletSimplexLaw_of_continuous hK hβ (continuous_dirichletGenerator β hAf_cd2)
      have hGU_int : Integrable
          (interpOp δ (wfGenerator hK N hp_nn hp_sum (interpOp δ f))) ν :=
        integrable_dirichletSimplexLaw_of_continuous hK hβ
          (contDiff_three_interpOp hδ _).continuous
      let G₁ : (Fin (K - 1) → ℝ) → ℝ := fun z ↦
        interpOp δ (wfGenerator hK N hp_nn hp_sum (interpOp δ f)) z -
          δ * dirichletGenerator β (interpOp δ f) z
      let G₂ : (Fin (K - 1) → ℝ) → ℝ := fun z ↦
        Eμ - interpOp δ h₀ z - δ * dirichletGenerator β (interpOp δ f) z
      have hG₁_int : Integrable G₁ ν := hGU_int.sub (hGZ_int.const_mul δ)
      have hG₂_int : Integrable G₂ ν :=
        ((integrable_const Eμ).sub hAh₀_int).sub (hGZ_int.const_mul δ)
      have hpt_eq : ∀ z, Eμ - interpOp δ h₀ z - δ * dirichletGenerator β (interpOp δ f) z =
          S.indicator G₁ z + Sᶜ.indicator G₂ z := by
        intro z
        by_cases hz : z ∈ S
        · simp only [Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),
            add_zero, G₁]
          have hst := interpOp_wfGenerator_interpOp_steinSol_eq hK hN hp_pos hp_sum h₀ hz
          change interpOp δ (wfGenerator hK N hp_nn hp_sum (interpOp δ f)) z = Eμ - interpOp δ h₀ z
            at hst
          rw [hst]
        · simp only [Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz), zero_add,
            G₂]
      have hint_eq : Eμ - ∫ z, interpOp δ h₀ z ∂ν =
          ∫ z, S.indicator G₁ z ∂ν + ∫ z, Sᶜ.indicator G₂ z ∂ν := by
        have hsub_int : Integrable (fun z ↦ Eμ - interpOp δ h₀ z) ν :=
          (integrable_const Eμ).sub hAh₀_int
        have hmul_int : Integrable (fun z ↦ δ * dirichletGenerator β (interpOp δ f) z) ν :=
          hGZ_int.const_mul δ
        have hlhs : ∫ z, (Eμ - interpOp δ h₀ z - δ * dirichletGenerator β (interpOp δ f) z) ∂ν =
            Eμ - ∫ z, interpOp δ h₀ z ∂ν := by
          rw [integral_sub hsub_int hmul_int,
            integral_sub (integrable_const Eμ) hAh₀_int, integral_const, probReal_univ, one_smul,
            integral_const_mul, hgen_zero, mul_zero, sub_zero]
        rw [← hlhs, integral_congr_ae (Filter.Eventually.of_forall hpt_eq),
          integral_add (hG₁_int.indicator hS_meas) (hG₂_int.indicator hS_meas.compl)]
      have hB_i (i : ℕ) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
          wfDiffSeminorm K N i f ≤ (2 * Cd / s) * δ ^ (i - 1) :=
        wfDiffSeminorm_steinSol_dirichlet_le hK hN hβ hp_sum hCd.le hh₀ hi1 hi4
      have hterm1 : |∫ z, S.indicator G₁ z ∂ν| ≤ M₁ * δ := by
        have hG₁_bd : ∀ z ∈ S, |G₁ z| ≤ M₁ * δ := by
          intro z hz
          have h1 := hagx hN hp_sum h₀ hz
          change |G₁ z| ≤ Cagx * (δ ^ 5 * wfDiffSeminorm K N 1 f + wfDiffSeminorm K N 2 f +
            δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) at h1
          have hb1 : δ ^ 5 * wfDiffSeminorm K N 1 f ≤ (2 * Cd / s) * δ := by
            have h1' := hB_i 1 (by decide) (by decide)
            simp only [Nat.sub_self, pow_zero, mul_one] at h1'
            have hδ5 : δ ^ 5 ≤ δ := by
              calc δ ^ 5 = δ ^ 4 * δ := by ring
                _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le hδ_le1) hδ.le
                _ = δ := one_mul δ
            calc δ ^ 5 * wfDiffSeminorm K N 1 f
                ≤ δ ^ 5 * (2 * Cd / s) := mul_le_mul_of_nonneg_left h1' (by positivity)
              _ ≤ δ * (2 * Cd / s) := mul_le_mul_of_nonneg_right hδ5 (by positivity)
              _ = (2 * Cd / s) * δ := mul_comm _ _
          have hb2 : wfDiffSeminorm K N 2 f ≤ (2 * Cd / s) * δ := by
            simpa using hB_i 2 (by decide) (by decide)
          have hb3 : δ⁻¹ * wfDiffSeminorm K N 3 f ≤ (2 * Cd / s) * δ := by
            have h3' := hB_i 3 (by decide) (by decide)
            calc δ⁻¹ * wfDiffSeminorm K N 3 f
                ≤ δ⁻¹ * ((2 * Cd / s) * δ ^ 2) := mul_le_mul_of_nonneg_left h3' (by positivity)
              _ = (2 * Cd / s) * ((δ⁻¹ * δ) * δ) := by ring
              _ = (2 * Cd / s) * δ := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
          have hb4 : δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f ≤ (2 * Cd / s) * δ := by
            have h4' := hB_i 4 (by decide) (by decide)
            calc δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f
                ≤ δ⁻¹ ^ 2 * ((2 * Cd / s) * δ ^ 3) :=
                  mul_le_mul_of_nonneg_left h4' (by positivity)
              _ = (2 * Cd / s) * ((δ⁻¹ * δ) ^ 2 * δ) := by ring
              _ = (2 * Cd / s) * δ := by rw [inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
          refine h1.trans ?_
          have hsum : δ ^ 5 * wfDiffSeminorm K N 1 f + wfDiffSeminorm K N 2 f +
              δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f ≤
              4 * ((2 * Cd / s) * δ) := by linarith only [hb1, hb2, hb3, hb4]
          calc Cagx * (δ ^ 5 * wfDiffSeminorm K N 1 f + wfDiffSeminorm K N 2 f +
                δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)
              ≤ Cagx * (4 * ((2 * Cd / s) * δ)) := mul_le_mul_of_nonneg_left hsum hCagx.le
            _ = M₁ * δ := by dsimp [M₁]; ring
        have hnorm : |∫ z, S.indicator G₁ z ∂ν| ≤ ∫ z, ‖S.indicator G₁ z‖ ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (S.indicator G₁)
        have hae : ∀ᵐ z ∂ν, ‖S.indicator G₁ z‖ ≤ M₁ * δ := Filter.Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ S
          · simpa [Set.indicator_of_mem hz, Real.norm_eq_abs] using hG₁_bd z hz
          · simp only [Set.indicator_of_notMem hz, norm_zero]; dsimp [M₁]; positivity
        calc |∫ z, S.indicator G₁ z ∂ν|
            ≤ ∫ z, ‖S.indicator G₁ z‖ ∂ν := hnorm
          _ ≤ ∫ _z, M₁ * δ ∂ν :=
              integral_mono_ae (hG₁_int.indicator hS_meas).norm (integrable_const _) hae
          _ = M₁ * δ := by rw [integral_const, probReal_univ, one_smul]
      have hterm2 : |∫ z, Sᶜ.indicator G₂ z ∂ν| ≤
          M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
        obtain ⟨hsec1, hsec2, hsec3⟩ := hsec hN hp_sum hh₀
        have hEμ_le : |Eμ| ≤ C1 := by
          have hae_u : ∀ᵐ u ∂μ, ‖h₀ u‖ ≤ C1 := by
            have hsupp : ∀ᵐ u ∂μ, u ∈ wfSimplexGrid K N := by
              rw [ae_iff]
              exact wfStationaryLaw_compl_wfSimplexGrid hK hN hp_pos hp_sum
            filter_upwards [hsupp] with u hu
            simpa [Real.norm_eq_abs, hh₀_zero] using hsec1 u hu
          calc |Eμ| ≤ ∫ u, ‖h₀ u‖ ∂μ := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h₀
            _ ≤ ∫ _u, C1 ∂μ :=
                integral_mono_ae (integrable_wfStationaryLaw hK hN hp_pos hp_sum h₀).norm
                  (integrable_const C1) hae_u
            _ = C1 := by rw [integral_const, probReal_univ, one_smul]
        let K_bd : ℝ := max (2 * C1) (C2 * (2 * Cd / s))
        have hK_bd_nn : 0 ≤ K_bd := le_trans (by positivity) (le_max_left _ _)
        have hG₂_bd : ∀ z ∈ closedSimplex (K - 1), |G₂ z| ≤ K_bd * (1 + (N : ℝ) ^ 2) := by
          intro z hz
          have hAh₀_le : |interpOp δ h₀ z| ≤ C1 := by
            simpa only [hh₀_zero, abs_zero, zero_add] using hsec2 z hz
          have hB1_le : wfDiffSeminorm K N 1 f ≤ 2 * Cd / s := by
            simpa using hB_i 1 (by decide) (by decide)
          have hGZ_le : |δ * dirichletGenerator β (interpOp δ f) z| ≤
              C2 * (2 * Cd / s) * (N : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_pos hδ]
            have h3 := hsec3 z hz
            have hδinv : δ⁻¹ = (N : ℝ) := by simp [δ]
            calc δ * |dirichletGenerator β (interpOp δ f) z|
                ≤ δ * (C2 * δ⁻¹ ^ 3 * wfDiffSeminorm K N 1 f) :=
                  mul_le_mul_of_nonneg_left h3 hδ.le
              _ ≤ δ * (C2 * δ⁻¹ ^ 3 * (2 * Cd / s)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hB1_le (by positivity)) hδ.le
              _ = C2 * (2 * Cd / s) * ((δ * δ⁻¹) * δ⁻¹ ^ 2) := by ring
              _ = C2 * (2 * Cd / s) * (N : ℝ) ^ 2 := by
                  rw [mul_inv_cancel₀ hδ.ne', one_mul, hδinv]
          have htri1 : |Eμ - interpOp δ h₀ z| ≤ 2 * C1 := by
            have := abs_sub Eμ (interpOp δ h₀ z)
            linarith only [this, hEμ_le, hAh₀_le]
          have htri2 : |G₂ z| ≤ 2 * C1 + C2 * (2 * Cd / s) * (N : ℝ) ^ 2 := by
            dsimp only [G₂]
            have := abs_sub (Eμ - interpOp δ h₀ z) (δ * dirichletGenerator β (interpOp δ f) z)
            linarith only [this, htri1, hGZ_le]
          have h1 : 2 * C1 ≤ K_bd := le_max_left _ _
          have h2 : C2 * (2 * Cd / s) * (N : ℝ) ^ 2 ≤ K_bd * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
          linarith only [htri2, h1, h2]
        have hae_z : ∀ᵐ z ∂ν, ‖Sᶜ.indicator G₂ z‖ ≤
            Sᶜ.indicator (fun _ ↦ K_bd * (1 + (N : ℝ) ^ 2)) z := by
          filter_upwards [ae_mem_closedSimplex_dirichletSimplexLaw hK β] with z hz
          by_cases hzc : z ∈ Sᶜ
          · simpa [Set.indicator_of_mem hzc, Real.norm_eq_abs] using hG₂_bd z hz
          · simp [Set.indicator_of_notMem hzc]
        have htail_N := htail N hN
        have hrpow_eq : (1 / (N : ℝ)) ^ (β ⟨K - 1, by omega⟩ / 2) =
            1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2) := by
          rw [one_div, Real.inv_rpow hNpos.le, ← one_div]
        rw [hrpow_eq] at htail_N
        calc |∫ z, Sᶜ.indicator G₂ z ∂ν|
            ≤ ∫ z, ‖Sᶜ.indicator G₂ z‖ ∂ν := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (Sᶜ.indicator G₂)
          _ ≤ ∫ z, Sᶜ.indicator (fun _ ↦ K_bd * (1 + (N : ℝ) ^ 2)) z ∂ν :=
              integral_mono_ae (hG₂_int.indicator hS_meas.compl).norm
                ((integrable_const _).indicator hS_meas.compl) hae_z
          _ = ν.real Sᶜ * (K_bd * (1 + (N : ℝ) ^ 2)) := by
              rw [integral_indicator_const _ hS_meas.compl, smul_eq_mul]
          _ = (ν Sᶜ).toReal * (K_bd * (1 + (N : ℝ) ^ 2)) := rfl
          _ ≤ (Ctail * (1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2))) *
                (K_bd * (1 + (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right htail_N (by positivity)
          _ = M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
              dsimp [M₂, K_bd]; ring
      change |Eμ - ∫ z, interpOp δ h₀ z ∂ν| ≤ _
      rw [hint_eq]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hRHS_nn : 0 ≤ M₁ * δ +
        M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
      have : 0 < (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2) := Real.rpow_pos_of_pos hNpos _
      dsimp [M₁, M₂]; positivity
    have hsup_le : sSup {|∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| |
        h ∈ discreteSmoothClass (K - 1) δ 4 Cd} ≤
        M₁ * δ + M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
      refine Real.sSup_le ?_ hRHS_nn
      rintro r ⟨h, hh, rfl⟩
      exact hB_bound h hh
    have hδ4_le : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ ^ 3 * δ := by ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le hδ_le1) hδ.le
        _ = δ := one_mul δ
    have hC1_le : M₁ + C' ≤ C := le_max_left _ _
    have hC2_le : M₂ ≤ C := le_max_right _ _
    have hrpow_nn : 0 ≤ (1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2) := by
      have : 0 < (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2) := Real.rpow_pos_of_pos hNpos _
      positivity
    calc smoothMetric 4 μ ν
        ≤ sSup {|∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| |
            h ∈ discreteSmoothClass (K - 1) δ 4 Cd} + C' * δ ^ 4 := hmet
      _ ≤ (M₁ * δ + M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2))) +
            C' * δ := add_le_add hsup_le (mul_le_mul_of_nonneg_left hδ4_le hC'.le)
      _ = (M₁ + C') * δ + M₂ * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) :=
          by ring
      _ ≤ C * δ + C * ((1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1_le hδ.le)
            (mul_le_mul_of_nonneg_right hC2_le hrpow_nn)
      _ = C * (1 / (N : ℝ) +
            (1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
          dsimp [δ]; ring

/-- **Theorem~\ref{thm:main}** (`\label{eq:main}`, random-vector form, `Prelimit_WF.tex`,
L449--455): let $\bm{U}$ have the stationary distribution of the $K$-type, size-$N$
Wright–Fisher Markov chain with mutation probabilities $p_m = \beta_m / (2 N)$ ($\bm{\beta} > 0$,
$\sum_m p_m \le 1$) and let $\bm{Z} \sim \mathrm{Dir}(\bm{\beta})$. Then there exists
$C(\bm{\beta}, K) > 0$ independent of $N$ such that
$$d_{\mathcal{M}_4}(\bm{U}, \bm{Z}) \le
  C(\bm{\beta}, K)\left(\frac{1}{N} + \frac{1}{N^{\beta_K / 2}}(1 + N^2)\right).$$ -/
theorem theorem_main {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1)
      {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
      {U Z : Ω → Fin (K - 1) → ℝ},
      ProbabilityTheory.HasLaw U
        (wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum) ℙ →
      ProbabilityTheory.HasLaw Z (dirichletSimplexLaw β) ℙ →
      smoothDist 4 U Z ℙ ≤
        C * (1 / (N : ℝ) +
          (1 / (N : ℝ) ^ (β ⟨K - 1, by omega⟩ / 2)) * (1 + (N : ℝ) ^ 2)) := by
  obtain ⟨C, hC, hmet⟩ := theorem_main_metric hK hβ
  refine ⟨C, hC, fun {N} hN hp_sum {Ω} _ {ℙ} _ {U Z} hU hZ ↦ ?_⟩
  rw [smoothDist_eq_smoothMetric_map 4 hU.aemeasurable hZ.aemeasurable, hU.map_eq, hZ.map_eq]
  exact hmet hN hp_sum

/-- Non-vacuity witness for `theorem_main` on a genuine multi-type ($K = 3$, $N = 1000$,
$\bm{\beta} = (2, 2, 12)$) product probability space carrying independent Wright–Fisher stationary
and Dirichlet random vectors. -/
theorem theorem_main_nonvacuity :
    let β : Fin 3 → ℝ := ![2, 2, 12]
    let hK : 1 ≤ 3 := by decide
    let hN : 0 < 1000 := by decide
    let hβ : ∀ m : Fin 3, 0 < β m := fun m ↦ by fin_cases m <;> norm_num [β]
    let hp_sum : mutTotal (dirichletMutProb β 1000) ≤ 1 := by
      simp [mutTotal_dirichletMutProb, β, Fin.sum_univ_three]; norm_num
    let μ := wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum
    let ν := dirichletSimplexLaw β
    let _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_wfStationaryLaw hK hN (dirichletMutProb_pos hβ hN) hp_sum
    let _ : IsProbabilityMeasure ν := isProbabilityMeasure_dirichletSimplexLaw hK hβ
    ∃ C > 0,
      ProbabilityTheory.HasLaw (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) μ (μ.prod ν) ∧
      ProbabilityTheory.HasLaw (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) ν (μ.prod ν) ∧
      smoothDist 4 Prod.fst Prod.snd (μ.prod ν) ≤
        C * (1 / (1000 : ℝ) +
          (1 / (1000 : ℝ) ^ (β ⟨2, by decide⟩ / 2)) * (1 + (1000 : ℝ) ^ 2)) := by
  intro β hK hN hβ hp_sum μ ν _ _
  obtain ⟨C, hC, hmain⟩ := theorem_main hK hβ
  have hU : ProbabilityTheory.HasLaw (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ)
      μ (μ.prod ν) := ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hZ : ProbabilityTheory.HasLaw (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ)
      ν (μ.prod ν) := ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  exact ⟨C, hC, hU, hZ, hmain hN hp_sum hU hZ⟩

end Papers.arxiv_2312_10831
