module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacai Liu, Wenye Li, Dachao Lin, Ke Wei,
   Zhihua Zhang, "On the Convergence of Projected Policy Gradient for Any Constant Step Sizes",
   arXiv:2311.01104 (v6), https://arxiv.org/abs/2311.01104v6. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2311_01104.FiniteTimeOptimality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Normal-Cone Optimality Analysis and Homotopic PQA Step-Size Lower Bound

Variational normal-cone optimality analysis on the probability simplex and the homotopic
Projected Q-Ascent (PQA) step-size threshold analysis from Sections 4.1.1 and 4.1.2 of
`arXiv:2311.01104v6`, proved under standard Lean axioms on `VariationalAnalysis.convexNormalCone`,
`Optimization.stdSimplex`, and `PMF`.

## Main declarations

- `Papers.arxiv_2311_01104.prototypeStep_mem_convexNormalCone`,
  `Papers.arxiv_2311_01104.mem_convexNormalCone_stdSimplex_iff`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_of_normalCone_gap`,
  `Papers.arxiv_2311_01104.norm_sq_prototypeUpdate_sub_le_weightedVal`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_prototypeUpdate_of_normalCone_cond`:
  normal-cone characterization on the standard simplex and sufficient optimality condition via
  variational analysis.
- `Papers.arxiv_2311_01104.homotopicPQAStep`,
  `Papers.arxiv_2311_01104.homotopicPQAStep_eq_iff_proximal_argmax`,
  `Papers.arxiv_2311_01104.exists_homotopicPQAStep_eq_gamma_mul_max`,
  `Papers.arxiv_2311_01104.banditReward`,
  `Papers.arxiv_2311_01104.isOptimalPolicy_homotopicPQAStep_bandit_iff`:
  homotopic PQA update, proximal and water-filling characterizations, and exact step-size
  threshold `(1 / γ - 1) / δ ≤ η` for preserving optimality on a two-action bandit.

## Source correspondence

Corresponds to `4.FiniteTime.tex` lines 156–255:
- Section 4.1.1 Short Discussion I (`\eqref{eq:opt-cond-001}`–`\eqref{eq:ke-tmp-01}`):
  `prototypeStep_inner_sub_nonpos`, `prototypeStep_mem_convexNormalCone`,
  `mem_convexNormalCone_stdSimplex_iff`, `isOptimalPolicy_of_normalCone_gap`,
  `prototypeStep_normalCone_diff_ge`, `norm_sq_prototypeUpdate_sub_le_weightedVal`, and
  `isOptimalPolicy_prototypeUpdate_of_normalCone_cond`.
- Section 4.1.2 Short Discussion II (`\eqref{eq:ke-tmp-02}`–`\eqref{eq:ke-tmp-03}`):
  `homotopicPQAStep`, `homotopicPQAStep_eq_advantage`,
  `homotopicPQAStep_eq_iff_proximal_argmax`, `exists_homotopicPQAStep_eq_div_mul_max`,
  `exists_homotopicPQAStep_eq_gamma_mul_max`, `bandit_dual_root_eq_and_lt_one`,
  `homotopicPQAStep_bandit_toReal_zero_of_lt`, `isOptimalPolicy_homotopicPQAStep_bandit_iff`, and
  `not_isOptimalPolicy_homotopicPQAStep_bandit_of_lt`.

## Formalization Notes

None in Section 4.1.1 or Section 4.1.2.
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2311_01104

section NormalConeDiscussion

variable {S A : Type*} [Fintype S] [Fintype A]

/-- First-order variational optimality inequality for `prototypeStep` over the standard
probability simplex `stdSimplex A`. -/
lemma prototypeStep_inner_sub_nonpos [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) (ηs : ℝ) (s : S)
    {y : EuclideanSpace ℝ A} (hy : y ∈ Optimization.stdSimplex A) :
    ⟪WithLp.toLp 2 (fun a ↦ ηs * advantage P r hγ₀ hγ₁ π s a -
        (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal + (π s a).toReal),
      y - pmfToLp (prototypeStep P r hγ₀ hγ₁ π ηs s)⟫ ≤ 0 := by
  set v : EuclideanSpace ℝ A :=
    WithLp.toLp 2 (fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a)
  have hproj : pmfToLp (prototypeStep P r hγ₀ hγ₁ π ηs s) = Optimization.projSimplex v := by
    rw [prototypeStep_def, pmfToLp_projSimplexPMF]
  have hvec : WithLp.toLp 2 (fun a ↦ ηs * advantage P r hγ₀ hγ₁ π s a -
        (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal + (π s a).toReal) =
      v - Optimization.projSimplex v := by
    ext a; rw [← hproj]; simp only [v, PiLp.sub_apply, pmfToLp_apply]; ring
  rw [hvec, hproj]
  exact Optimization.inner_sub_projSimplex_nonpos v hy

/-- Normal-cone optimality membership for `prototypeStep`: the vector
`η_s A^π(s, ·) - π^+_s + π_s` belongs to the convex normal cone of `stdSimplex A` at `π^+_s`. -/
lemma prototypeStep_mem_convexNormalCone [Nonempty A] {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) (ηs : ℝ) (s : S) :
    WithLp.toLp 2 (fun a ↦ ηs * advantage P r hγ₀ hγ₁ π s a -
        (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal + (π s a).toReal) ∈
      VariationalAnalysis.convexNormalCone (Optimization.stdSimplex A)
        (pmfToLp (prototypeStep P r hγ₀ hγ₁ π ηs s)) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  exact ⟨pmfToLp_mem_stdSimplex _, fun _ hy ↦ prototypeStep_inner_sub_nonpos π ηs s hy⟩

/-- Support-wise characterization of the convex normal cone of `stdSimplex A` at a distribution
`p : PMF A`: `g` belongs to the normal cone iff all active coordinates share a common value
dominating all inactive coordinates. -/
lemma mem_convexNormalCone_stdSimplex_iff (p : PMF A) (g : EuclideanSpace ℝ A) :
    g ∈ VariationalAnalysis.convexNormalCone (Optimization.stdSimplex A) (pmfToLp p) ↔
      (∀ i j : A, (p i).toReal = 0 → 0 < (p j).toReal → g i ≤ g j) ∧
      (∀ j l : A, 0 < (p j).toReal → 0 < (p l).toReal → g j = g l) := by
  classical
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  have hp_mem : pmfToLp p ∈ Optimization.stdSimplex A := pmfToLp_mem_stdSimplex p
  have hshift : (∀ y ∈ Optimization.stdSimplex A, ⟪g, y - pmfToLp p⟫ ≤ 0) →
      ∀ i j : A, 0 < (p j).toReal → g i ≤ g j := by
    intro hvi i j hj
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · let y : EuclideanSpace ℝ A := WithLp.toLp 2 fun a ↦
        if a = i then (p i).toReal + (p j).toReal else if a = j then 0 else (p a).toReal
      have hy_diff : ∀ a : A, y a - (p a).toReal =
          if a = i then (p j).toReal else if a = j then - (p j).toReal else 0 := fun a ↦ by
        by_cases hai : a = i
        · subst hai; simp [y]
        · by_cases haj : a = j
          · subst haj; simp [y, hai]
          · simp [y, hai, haj]
      have hy_mem : y ∈ Optimization.stdSimplex A := by
        rw [Optimization.mem_stdSimplex_iff]
        refine ⟨fun a ↦ ?_, ?_⟩
        · by_cases hai : a = i
          · subst hai; simp only [y, ↓reduceIte]
            exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          · by_cases haj : a = j
            · subst haj; simp [y, hai]
            · simp only [y, hai, haj, ↓reduceIte]; exact ENNReal.toReal_nonneg
        · have hsum_diff : ∑ a : A, (y a - (p a).toReal) = 0 := by
            simp_rw [hy_diff]
            have hsplit : ∑ a : A,
                (if a = i then (p j).toReal else if a = j then - (p j).toReal else 0) =
                ∑ a : A, ((if a = i then (p j).toReal else 0) +
                  (if a = j then - (p j).toReal else 0)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              by_cases hai : a = i
              · subst hai; simp [hij]
              · simp [hai]
            rw [hsplit, Finset.sum_add_distrib]; simp
          rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one] at hsum_diff; linarith
      have hle := hvi y hy_mem
      have hinner : ⟪g, y - pmfToLp p⟫ = (p j).toReal * (g i - g j) := by
        simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
          pmfToLp_apply]
        simp_rw [hy_diff]
        have hsplit : ∑ a : A,
            (if a = i then (p j).toReal else if a = j then - (p j).toReal else 0) * g a =
            ∑ a : A, ((if a = i then (p j).toReal * g a else 0) +
              (if a = j then - (p j).toReal * g a else 0)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hai : a = i
          · subst hai; simp [hij]
          · by_cases haj : a = j
            · subst haj; simp [hai]
            · simp [hai, haj]
        rw [hsplit, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [hinner] at hle
      linarith [nonpos_of_mul_nonpos_right hle hj]
  constructor
  · intro ⟨_, hvi⟩
    exact ⟨fun i j _ hj ↦ hshift hvi i j hj,
      fun j l hj hl ↦ le_antisymm (hshift hvi j l hl) (hshift hvi l j hj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hp_mem, fun y hy ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := (PMF.isProbDist_toProbDist p).exists_pos
    rw [PMF.toProbDist_apply] at hj₀
    have hg_le : ∀ a : A, g a ≤ g j₀ := fun a ↦ by
      by_cases ha0 : (p a).toReal = 0
      · exact h1 a j₀ ha0 hj₀
      · exact (h2 a j₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)) hj₀).le
    have hg_eq_mul : ∀ a : A, (p a).toReal * g a = (p a).toReal * g j₀ := fun a ↦ by
      by_cases ha0 : (p a).toReal = 0
      · rw [ha0, zero_mul, zero_mul]
      · rw [h2 a j₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)) hj₀]
    obtain ⟨hy_nn, hy_sum⟩ := Optimization.mem_stdSimplex_iff.mp hy
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, pmfToLp_apply]
    have hsplit : ∑ a : A, (y a - (p a).toReal) * g a =
        ∑ a : A, y a * g a - ∑ a : A, (p a).toReal * g a := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
    rw [hsplit]
    have hy_le : ∑ a : A, y a * g a ≤ g j₀ := by
      calc ∑ a : A, y a * g a
        _ ≤ ∑ a : A, y a * g j₀ :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hg_le a) (hy_nn a)
        _ = (∑ a : A, y a) * g j₀ := (Finset.sum_mul _ _ _).symm
        _ = g j₀ := by rw [hy_sum, one_mul]
    have hp_eq : ∑ a : A, (p a).toReal * g a = g j₀ := by
      calc ∑ a : A, (p a).toReal * g a
        _ = ∑ a : A, (p a).toReal * g j₀ := Finset.sum_congr rfl fun a _ ↦ hg_eq_mul a
        _ = (∑ a : A, (p a).toReal) * g j₀ := (Finset.sum_mul _ _ _).symm
        _ = g j₀ := by rw [PMF.sum_toReal_eq_one, one_mul]
    linarith

variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Normal-cone optimality criterion on `suboptStates`: if at every state `s ∈ suboptStates`
some normal-cone vector `g ∈ N_Δ(πNext s)` strictly separates optimal from non-optimal actions,
then `πNext` is an optimal policy. -/
lemma isOptimalPolicy_of_normalCone_gap_on_suboptStates [Nonempty A]
    (πNext : S → PMF A)
    (hgap : ∀ s ∈ suboptStates P r hγ₀ hγ₁,
      ∃ g ∈ VariationalAnalysis.convexNormalCone
          (Optimization.stdSimplex A) (pmfToLp (πNext s)),
        ∀ a ∈ optActions P r hγ₀ hγ₁ s, ∀ a' ∉ optActions P r hγ₀ hγ₁ s, g a' < g a) :
    IsOptimalPolicy P r hγ₀ hγ₁ πNext := by
  rw [isOptimalPolicy_iff_support_subset_optActions]
  intro s a' ha'_not
  have hs : s ∈ suboptStates P r hγ₀ hγ₁ :=
    mem_suboptStates_iff.mpr fun huniv ↦ ha'_not (huniv ▸ Finset.mem_univ a')
  obtain ⟨g, hg_cone, hg_lt⟩ := hgap s hs
  obtain ⟨h1, h2⟩ := (mem_convexNormalCone_stdSimplex_iff (πNext s) g).mp hg_cone
  obtain ⟨a, ha_opt⟩ := optActions_nonempty P r hγ₀ hγ₁ s
  have hstrict : g a' < g a := hg_lt a ha_opt a' ha'_not
  by_contra ha'_ne
  have ha'_pos : 0 < (πNext s a').toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha'_ne)
  by_cases ha_zero : (πNext s a).toReal = 0
  · linarith [h1 a a' ha_zero ha'_pos]
  · linarith [h2 a a' (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha_zero)) ha'_pos]

/-- Normal-cone optimality criterion: if at every state `s` there exists a normal-cone vector
`g ∈ N_Δ(πNext s)` strictly separating `optActions` from its complement, then `πNext` is an
optimal policy. -/
theorem isOptimalPolicy_of_normalCone_gap [Nonempty A]
    (πNext : S → PMF A)
    (hgap : ∀ s : S,
      ∃ g ∈ VariationalAnalysis.convexNormalCone
          (Optimization.stdSimplex A) (pmfToLp (πNext s)),
        ∀ a ∈ optActions P r hγ₀ hγ₁ s, ∀ a' ∉ optActions P r hγ₀ hγ₁ s, g a' < g a) :
    IsOptimalPolicy P r hγ₀ hγ₁ πNext :=
  isOptimalPolicy_of_normalCone_gap_on_suboptStates πNext fun s _ ↦ hgap s

/-- Coordinatewise lower bound on the normal-cone separation gap between an optimal action
`a ∈ optActions` and a non-optimal action `a' ∉ optActions` for `prototypeStep`. -/
lemma prototypeStep_normalCone_diff_ge [Nonempty A]
    (π : S → PMF A) {ηs : ℝ} (hη : 0 ≤ ηs) {s : S} {a a' : A}
    (ha : a ∈ optActions P r hγ₀ hγ₁ s) (ha' : a' ∉ optActions P r hγ₀ hγ₁ s) :
    ηs * optAdvantageGap P r hγ₀ hγ₁ -
        2 * ‖advantageError P r hγ₀ hγ₁ π ηs s‖ -
        ‖fun b : A ↦ (prototypeStep P r hγ₀ hγ₁ π ηs s b).toReal - (π s b).toReal‖ -
        nonOptProb P r hγ₀ hγ₁ π s ≤
      (ηs * advantage P r hγ₀ hγ₁ π s a -
          (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal + (π s a).toReal) -
        (ηs * advantage P r hγ₀ hγ₁ π s a' -
          (prototypeStep P r hγ₀ hγ₁ π ηs s a').toReal + (π s a').toReal) := by
  classical
  set ε := advantageError P r hγ₀ hγ₁ π ηs s
  set d : A → ℝ := fun b ↦ (prototypeStep P r hγ₀ hγ₁ π ηs s b).toReal - (π s b).toReal
  have ha_opt : optAdvantage P r hγ₀ hγ₁ s a = 0 := mem_optActions_iff_optAdvantage.mp ha
  have hadv_a' : ηs * optAdvantageGap P r hγ₀ hγ₁ ≤ - (ηs * optAdvantage P r hγ₀ hγ₁ s a') := by
    have hneg : optAdvantage P r hγ₀ hγ₁ s a' < 0 := optAdvantage_lt_zero_of_not_mem ha'
    have hgap : optAdvantageGap P r hγ₀ hγ₁ ≤ - optAdvantage P r hγ₀ hγ₁ s a' := by
      have h := optAdvantageGap_le ha'; rwa [abs_of_neg hneg] at h
    linarith [mul_le_mul_of_nonneg_left hgap hη]
  have hε_a : - ‖ε‖ ≤ ε a := by
    have h := norm_le_pi_norm ε a; rw [Real.norm_eq_abs] at h; exact (abs_le.mp h).1
  have hε_a' : ε a' ≤ ‖ε‖ := by
    have h := norm_le_pi_norm ε a'; rw [Real.norm_eq_abs] at h; exact (abs_le.mp h).2
  have hd_a : d a ≤ ‖d‖ := by
    have h := norm_le_pi_norm d a; rw [Real.norm_eq_abs] at h; exact (abs_le.mp h).2
  have hnext_nn : 0 ≤ (prototypeStep P r hγ₀ hγ₁ π ηs s a').toReal := ENNReal.toReal_nonneg
  have hpi_a' : (π s a').toReal ≤ nonOptProb P r hγ₀ hγ₁ π s := by
    rw [nonOptProb_eq_sum_sdiff]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'⟩)
  have hid :
      (ηs * advantage P r hγ₀ hγ₁ π s a -
          (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal + (π s a).toReal) -
        (ηs * advantage P r hγ₀ hγ₁ π s a' -
          (prototypeStep P r hγ₀ hγ₁ π ηs s a').toReal + (π s a').toReal) =
      - (ηs * optAdvantage P r hγ₀ hγ₁ s a') + (ε a - ε a') - d a +
        (prototypeStep P r hγ₀ hγ₁ π ηs s a').toReal - (π s a').toReal := by
    simp only [ε, d, advantageError_apply, ha_opt, sub_zero]; ring
  rw [hid]; linarith

/-- Squared Euclidean step-length bound for `prototypeUpdate` in terms of the weighted value
suboptimality `V^*(μ) - V^π(μ)` under a traversal initial distribution `μ ≥ μMin > 0`. -/
lemma norm_sq_prototypeUpdate_sub_le_weightedVal [Nonempty A]
    (μ : PMF S) {μMin : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (π : S → PMF A) {η : S → ℝ} (hη : ∀ s, 0 ≤ η s) (s : S) :
    ‖pmfToLp (prototypeUpdate P r hγ₀ hγ₁ π η s) - pmfToLp (π s)‖ ^ 2 ≤
      (η s / ((1 - γ) * μMin)) *
        (weightedVal (optStateVal P r hγ₀ hγ₁) μ - weightedVal (stateVal P r hγ₀ hγ₁ π) μ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set πPlus := prototypeUpdate P r hγ₀ hγ₁ π η
  rw [norm_sq_pmfToLp_sub_eq]
  have hstep_nn : ∀ s', 0 ≤ ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a :=
    fun s' ↦ by
      simp only [πPlus, prototypeUpdate_def]
      exact prototypeStep_sum_mul_advantage_nonneg π (hη s') s'
  have h1 : ∑ a : A, ((πPlus s a).toReal - (π s a).toReal) ^ 2 ≤
      η s * ∑ a : A, (πPlus s a).toReal * advantage P r hγ₀ hγ₁ π s a := by
    simp only [πPlus, prototypeUpdate_def]; exact norm_sq_prototypeStep_sub_le π (η s) s
  have h2 : ∑ a : A, (πPlus s a).toReal * advantage P r hγ₀ hγ₁ π s a ≤
      ∑ s' : S, ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a :=
    Finset.single_le_sum (fun s' _ ↦ hstep_nn s') (Finset.mem_univ s)
  have h3 : ∑ s' : S, ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a ≤
      (1 / ((1 - γ) * μMin)) * ∑ s' : S, stateVisitation P hγ₀ hγ₁ μ πPlus s' *
        ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    have hge := stateVisitation_ge_of_min (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ hμ πPlus s'
    have hdiv_ge : 1 ≤ stateVisitation P hγ₀ hγ₁ μ πPlus s' / ((1 - γ) * μMin) :=
      (le_div_iff₀ (mul_pos h1γ hμPos)).mpr (by linarith)
    calc ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a
      _ = 1 * ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a := (one_mul _).symm
      _ ≤ (stateVisitation P hγ₀ hγ₁ μ πPlus s' / ((1 - γ) * μMin)) *
            ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a :=
            mul_le_mul_of_nonneg_right hdiv_ge (hstep_nn s')
      _ = 1 / ((1 - γ) * μMin) * (stateVisitation P hγ₀ hγ₁ μ πPlus s' *
            ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a) := by ring
  have hpd := weightedVal_sub_weightedVal_eq_visitation
    (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ πPlus π
  have hval_le : weightedVal (stateVal P r hγ₀ hγ₁ πPlus) μ -
        weightedVal (stateVal P r hγ₀ hγ₁ π) μ ≤
      weightedVal (optStateVal P r hγ₀ hγ₁) μ -
        weightedVal (stateVal P r hγ₀ hγ₁ π) μ := by
    have hopt_le : weightedVal (stateVal P r hγ₀ hγ₁ πPlus) μ ≤
        weightedVal (optStateVal P r hγ₀ hγ₁) μ := by
      rw [weightedVal_def, weightedVal_def]
      exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
        (stateVal_le_optStateVal πPlus s') ENNReal.toReal_nonneg
    linarith
  have hdenom_le : (1 - γ) * μMin ≤ μMin := by nlinarith [sub_le_self (1 : ℝ) hγ₀]
  have hcoef_le : η s / μMin ≤ η s / ((1 - γ) * μMin) :=
    div_le_div_of_nonneg_left (hη s) (mul_pos h1γ hμPos) hdenom_le
  have hval_nn := weightedVal_opt_sub_stateVal_nonneg
    (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ π
  calc ∑ a : A, ((πPlus s a).toReal - (π s a).toReal) ^ 2
    _ ≤ η s * ∑ a : A, (πPlus s a).toReal * advantage P r hγ₀ hγ₁ π s a := h1
    _ ≤ η s * ∑ s' : S, ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a :=
          mul_le_mul_of_nonneg_left h2 (hη s)
    _ ≤ η s * ((1 / ((1 - γ) * μMin)) * ∑ s' : S, stateVisitation P hγ₀ hγ₁ μ πPlus s' *
          ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a) :=
          mul_le_mul_of_nonneg_left h3 (hη s)
    _ = (η s / μMin) * ((1 - γ)⁻¹ * ∑ s' : S, stateVisitation P hγ₀ hγ₁ μ πPlus s' *
          ∑ a : A, (πPlus s' a).toReal * advantage P r hγ₀ hγ₁ π s' a) := by
          field_simp [h1γ.ne', hμPos.ne']
    _ = (η s / μMin) * (weightedVal (stateVal P r hγ₀ hγ₁ πPlus) μ -
          weightedVal (stateVal P r hγ₀ hγ₁ π) μ) := by rw [← hpd]
    _ ≤ (η s / μMin) * (weightedVal (optStateVal P r hγ₀ hγ₁) μ -
          weightedVal (stateVal P r hγ₀ hγ₁ π) μ) :=
          mul_le_mul_of_nonneg_left hval_le (div_nonneg (hη s) hμPos.le)
    _ ≤ (η s / ((1 - γ) * μMin)) *
          (weightedVal (optStateVal P r hγ₀ hγ₁) μ - weightedVal (stateVal P r hγ₀ hγ₁ π) μ) :=
          mul_le_mul_of_nonneg_right hcoef_le hval_nn

private lemma pi_norm_pmf_sub_le_min (p q : PMF A) {B : ℝ}
    (hB : ‖pmfToLp p - pmfToLp q‖ ^ 2 ≤ B) :
    ‖fun a : A ↦ (p a).toReal - (q a).toReal‖ ≤ min (Real.sqrt B) 1 := by
  refine le_min ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)).mpr fun a ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hle_sum : ((p a).toReal - (q a).toReal) ^ 2 ≤
        ∑ b : A, ((p b).toReal - (q b).toReal) ^ 2 :=
      Finset.single_le_sum (f := fun b : A ↦ ((p b).toReal - (q b).toReal) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    rw [← norm_sq_pmfToLp_sub_eq] at hle_sum; exact hle_sum.trans hB
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
    rw [Real.norm_eq_abs]
    have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
    have hp1 : (p a).toReal ≤ 1 := by
      rw [← PMF.sum_toReal_eq_one p]
      exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
    have hq1 : (q a).toReal ≤ 1 := by
      rw [← PMF.sum_toReal_eq_one q]
      exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Normal-cone sufficient condition on `suboptStates` for one-step optimality of
`prototypeUpdate` under a traversal initial distribution `μ ≥ μMin > 0`. -/
theorem isOptimalPolicy_prototypeUpdate_of_normalCone_cond_on_suboptStates [Nonempty A]
    (μ : PMF S) {μMin : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (π : S → PMF A) {η : S → ℝ} (hη : ∀ s, 0 ≤ η s)
    (hcond : ∀ s ∈ suboptStates P r hγ₀ hγ₁,
      nonOptProb P r hγ₀ hγ₁ π s +
        2 * ‖advantageError P r hγ₀ hγ₁ π (η s) s‖ +
        min (Real.sqrt ((η s / ((1 - γ) * μMin)) *
            (weightedVal (optStateVal P r hγ₀ hγ₁) μ -
              weightedVal (stateVal P r hγ₀ hγ₁ π) μ))) 1 <
        η s * optAdvantageGap P r hγ₀ hγ₁) :
    IsOptimalPolicy P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) := by
  refine isOptimalPolicy_of_normalCone_gap_on_suboptStates
    (prototypeUpdate P r hγ₀ hγ₁ π η) fun s hs ↦ ?_
  refine ⟨WithLp.toLp 2 (fun a ↦ η s * advantage P r hγ₀ hγ₁ π s a -
      (prototypeStep P r hγ₀ hγ₁ π (η s) s a).toReal + (π s a).toReal), ?_, ?_⟩
  · rw [prototypeUpdate_def]; exact prototypeStep_mem_convexNormalCone π (η s) s
  · intro a ha a' ha'
    have hsq := norm_sq_prototypeUpdate_sub_le_weightedVal
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ hμPos hμ π hη s
    rw [prototypeUpdate_def] at hsq
    have hinf := pi_norm_pmf_sub_le_min _ _ hsq
    have hdiff := prototypeStep_normalCone_diff_ge
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π (hη s) ha ha'
    linarith [hcond s hs]

/-- Normal-cone sufficient condition for one-step optimality of `prototypeUpdate` when the
inequality holds across all states `s : S`. -/
theorem isOptimalPolicy_prototypeUpdate_of_normalCone_cond [Nonempty A]
    (μ : PMF S) {μMin : ℝ} (hμPos : 0 < μMin) (hμ : ∀ s, μMin ≤ (μ s).toReal)
    (π : S → PMF A) {η : S → ℝ} (hη : ∀ s, 0 ≤ η s)
    (hcond : ∀ s : S,
      nonOptProb P r hγ₀ hγ₁ π s +
        2 * ‖advantageError P r hγ₀ hγ₁ π (η s) s‖ +
        min (Real.sqrt ((η s / ((1 - γ) * μMin)) *
            (weightedVal (optStateVal P r hγ₀ hγ₁) μ -
              weightedVal (stateVal P r hγ₀ hγ₁ π) μ))) 1 <
        η s * optAdvantageGap P r hγ₀ hγ₁) :
    IsOptimalPolicy P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) :=
  isOptimalPolicy_prototypeUpdate_of_normalCone_cond_on_suboptStates μ hμPos hμ π hη
    fun s _ ↦ hcond s

end NormalConeDiscussion

section HomotopicPQADiscussion

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Single-state homotopic Projected Q-Ascent update
`Proj_Δ((1 / (1 + η * τ)) • π_s + (η / (1 + η * τ)) • Q^π(s, ·))`. -/
def homotopicPQAStep [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η τ : ℝ) (π : S → PMF A) (s : S) : PMF A :=
  projSimplexPMF fun a ↦
    (1 / (1 + η * τ)) * (π s a).toReal + (η / (1 + η * τ)) * actionVal P r hγ₀ hγ₁ π s a

lemma homotopicPQAStep_def [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η τ : ℝ) (π : S → PMF A) (s : S) :
    homotopicPQAStep P r hγ₀ hγ₁ η τ π s =
      projSimplexPMF fun a ↦
        (1 / (1 + η * τ)) * (π s a).toReal +
          (η / (1 + η * τ)) * actionVal P r hγ₀ hγ₁ π s a := by rfl

/-- Shift invariance of `homotopicPQAStep`: replacing `actionVal` by `advantage` leaves the
projected policy unchanged. -/
lemma homotopicPQAStep_eq_advantage [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η τ : ℝ) (π : S → PMF A) (s : S) :
    homotopicPQAStep P r hγ₀ hγ₁ η τ π s =
      projSimplexPMF fun a ↦
        (1 / (1 + η * τ)) * (π s a).toReal +
          (η / (1 + η * τ)) * advantage P r hγ₀ hγ₁ π s a := by
  rw [homotopicPQAStep_def,
    ← projSimplexPMF_add_const _ (- ((η / (1 + η * τ)) * stateVal P r hγ₀ hγ₁ π s))]
  refine congrArg projSimplexPMF (funext fun a ↦ ?_)
  rw [advantage_apply]; ring

/-- Proximal optimization characterization of `homotopicPQAStep`: when `0 < 1 + η * τ` and
`π₀ s` is the uniform distribution on `A`, `homotopicPQAStep` uniquely maximizes
`η * (⟨Q^π(s, ·), p⟩ - (τ / 2) * ‖p - π₀_s‖_2^2) - (1 / 2) * ‖p - π_s‖_2^2` over `p : PMF A`. -/
lemma homotopicPQAStep_eq_iff_proximal_argmax [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {η τ : ℝ} (hc : 0 < 1 + η * τ) {π π₀ : S → PMF A} {s : S}
    (hπ₀ : ∀ a : A, (π₀ s a).toReal = 1 / (Fintype.card A : ℝ)) {p : PMF A} :
    p = homotopicPQAStep P r hγ₀ hγ₁ η τ π s ↔
      ∀ q : PMF A,
        η * (∑ a : A, actionVal P r hγ₀ hγ₁ π s a * (q a).toReal -
            (τ / 2) * ‖pmfToLp q - pmfToLp (π₀ s)‖ ^ 2) -
          (1 / 2 : ℝ) * ‖pmfToLp q - pmfToLp (π s)‖ ^ 2 ≤
        η * (∑ a : A, actionVal P r hγ₀ hγ₁ π s a * (p a).toReal -
            (τ / 2) * ‖pmfToLp p - pmfToLp (π₀ s)‖ ^ 2) -
          (1 / 2 : ℝ) * ‖pmfToLp p - pmfToLp (π s)‖ ^ 2 := by
  set z : A → ℝ := fun a ↦
    (1 / (1 + η * τ)) * (π s a).toReal + (η / (1 + η * τ)) * actionVal P r hγ₀ hγ₁ π s a
  rw [homotopicPQAStep_def, projSimplexPMF_eq_iff_argmax]
  have hunif : ∀ q : PMF A, ‖pmfToLp q - pmfToLp (π₀ s)‖ ^ 2 =
      ∑ a : A, (q a).toReal ^ 2 - 2 / (Fintype.card A : ℝ) +
        ∑ _a : A, (1 / (Fintype.card A : ℝ)) ^ 2 := fun q ↦ by
    rw [norm_sq_pmfToLp_sub_eq]; simp_rw [hπ₀]
    have hexp : ∑ a : A, ((q a).toReal - 1 / (Fintype.card A : ℝ)) ^ 2 =
        ∑ a : A, (q a).toReal ^ 2 - (2 / (Fintype.card A : ℝ)) * ∑ a : A, (q a).toReal +
          ∑ _a : A, (1 / (Fintype.card A : ℝ)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, PMF.sum_toReal_eq_one, mul_one]
  have hpi : ∀ q : PMF A, ‖pmfToLp q - pmfToLp (π s)‖ ^ 2 =
      ∑ a : A, (q a).toReal ^ 2 - 2 * ∑ a : A, (π s a).toReal * (q a).toReal +
        ∑ a : A, (π s a).toReal ^ 2 := fun q ↦ by
    rw [norm_sq_pmfToLp_sub_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : ∀ q : PMF A,
      (η * (∑ a : A, actionVal P r hγ₀ hγ₁ π s a * (p a).toReal -
            (τ / 2) * ‖pmfToLp p - pmfToLp (π₀ s)‖ ^ 2) -
          (1 / 2 : ℝ) * ‖pmfToLp p - pmfToLp (π s)‖ ^ 2) -
        (η * (∑ a : A, actionVal P r hγ₀ hγ₁ π s a * (q a).toReal -
            (τ / 2) * ‖pmfToLp q - pmfToLp (π₀ s)‖ ^ 2) -
          (1 / 2 : ℝ) * ‖pmfToLp q - pmfToLp (π s)‖ ^ 2) =
      (1 + η * τ) *
        ((∑ a : A, z a * (p a).toReal - (1 / 2 : ℝ) * ∑ a : A, (p a).toReal ^ 2) -
          (∑ a : A, z a * (q a).toReal - (1 / 2 : ℝ) * ∑ a : A, (q a).toReal ^ 2)) := fun q ↦ by
    rw [hunif p, hunif q, hpi p, hpi q]
    have hcz : ∀ r_pmf : PMF A, (1 + η * τ) * ∑ a : A, z a * (r_pmf a).toReal =
        ∑ a : A, (π s a).toReal * (r_pmf a).toReal +
          η * ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * (r_pmf a).toReal := fun r_pmf ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [z]; field_simp [hc.ne']
    linarith [hcz p, hcz q]
  constructor
  · intro hmax q
    have hnn := mul_nonneg hc.le (sub_nonneg.mpr (hmax q))
    linarith [hdiff q]
  · intro hmax q
    have hmul_nn : 0 ≤ (1 + η * τ) *
        ((∑ a : A, z a * (p a).toReal - (1 / 2 : ℝ) * ∑ a : A, (p a).toReal ^ 2) -
          (∑ a : A, z a * (q a).toReal - (1 / 2 : ℝ) * ∑ a : A, (q a).toReal ^ 2)) := by
      linarith [hdiff q, hmax q]
    linarith [nonneg_of_mul_nonneg_right hmul_nn hc]

/-- Rescaled water-filling representation of `homotopicPQAStep` when `0 < 1 + η * τ`. -/
lemma exists_homotopicPQAStep_eq_div_mul_max [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {η τ : ℝ} (hc : 0 < 1 + η * τ) (π : S → PMF A) (s : S) :
    ∃ lam : ℝ,
      (∀ a : A, (homotopicPQAStep P r hγ₀ hγ₁ η τ π s a).toReal =
        (1 / (1 + η * τ)) * max 0 ((π s a).toReal + η * advantage P r hγ₀ hγ₁ π s a - lam)) ∧
      ∑ a : A, (homotopicPQAStep P r hγ₀ hγ₁ η τ π s a).toReal = 1 := by
  rw [homotopicPQAStep_eq_advantage]
  obtain ⟨lam₀, hmax, hsum⟩ := exists_projSimplexPMF_eq_max_add fun a ↦
    (1 / (1 + η * τ)) * (π s a).toReal + (η / (1 + η * τ)) * advantage P r hγ₀ hγ₁ π s a
  refine ⟨- (1 + η * τ) * lam₀, fun a ↦ ?_, hsum⟩
  rw [hmax a, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1 / (1 + η * τ)), mul_zero]
  congr 1; field_simp [hc.ne']; ring

/-- Water-filling characterization of `homotopicPQAStep` under fixed homotopy scaling
`1 + η * τ = 1 / γ` with `0 < γ < 1`. -/
lemma exists_homotopicPQAStep_eq_gamma_mul_max [Nonempty A]
    {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    (hγ_pos : 0 < γ) {η τ : ℝ} (hτ : 1 + η * τ = 1 / γ) (π : S → PMF A) (s : S) :
    ∃ lam : ℝ,
      (∀ a : A, (homotopicPQAStep P r hγ₀ hγ₁ η τ π s a).toReal =
        γ * max 0 ((π s a).toReal + η * advantage P r hγ₀ hγ₁ π s a - lam)) ∧
      ∑ a : A, max 0 ((π s a).toReal + η * advantage P r hγ₀ hγ₁ π s a - lam) = 1 / γ := by
  have hc : 0 < 1 + η * τ := by rw [hτ]; positivity
  obtain ⟨lam, hmax, hsum⟩ :=
    exists_homotopicPQAStep_eq_div_mul_max (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) hc π s
  have hinv : 1 / (1 + η * τ) = γ := by rw [hτ, one_div_one_div]
  refine ⟨lam, fun a ↦ by rw [hmax a, hinv], ?_⟩
  have hsum' : γ * ∑ a : A,
      max 0 ((π s a).toReal + η * advantage P r hγ₀ hγ₁ π s a - lam) = 1 := by
    rw [Finset.mul_sum, ← hsum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hmax a, hinv]
  exact eq_one_div_of_mul_eq_one_right hsum'

/-- Two-action bandit stage reward on `Unit × Fin 2` giving reward `δ` to action `0` and `0` to
action `1`. -/
def banditReward (δ : ℝ) : Unit → Fin 2 → Unit → ℝ :=
  fun _ a _ ↦ if a = 0 then δ else 0

lemma banditReward_def (δ : ℝ) :
    banditReward δ = fun _ a _ ↦ if a = 0 then δ else 0 := by rfl

@[simp, grind =]
lemma banditReward_apply (δ : ℝ) (s : Unit) (a : Fin 2) (s' : Unit) :
    banditReward δ s a s' = if a = 0 then δ else 0 := by rfl

/-- When `δ ∈ [0, 1]`, `banditReward δ` satisfies the bounded-reward condition `r ∈ [0, 1]`. -/
lemma banditReward_mem_Icc {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (s : Unit) (a : Fin 2) (s' : Unit) :
    banditReward δ s a s' ∈ Set.Icc 0 1 := by
  rw [banditReward_apply]; split_ifs
  · exact ⟨hδ₀, hδ₁⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma pmf_unit_toReal (p : PMF Unit) : (p ()).toReal = 1 := by
  have h := PMF.sum_toReal_eq_one p; simpa using h

private lemma expectedReward_bandit (P : Unit → Fin 2 → PMF Unit) (δ : ℝ) (a : Fin 2) :
    expectedReward P (banditReward δ) () a = if a = 0 then δ else 0 := by
  rw [expectedReward_apply, Fintype.sum_unique, pmf_unit_toReal, one_mul, banditReward_apply]

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma pmf_pure_zero_toReal_zero : ((PMF.pure (0 : Fin 2)) 0).toReal = 1 := by
  simp [PMF.pure_apply]

private lemma pmf_pure_zero_toReal_one : ((PMF.pure (0 : Fin 2)) 1).toReal = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [PMF.pure_apply, h10]

private lemma optStateVal_bandit (P : Unit → Fin 2 → PMF Unit) {γ δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ : 0 < δ) :
    optStateVal P (banditReward δ) hγ₀ hγ₁ () = δ / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heq : (fun _ : Unit ↦ δ / (1 - γ)) =
      ProbabilityTheory.optValue P (expectedReward P (banditReward δ)) hγ₀ hγ₁ := by
    refine ProbabilityTheory.optValue_unique P (expectedReward P (banditReward δ)) hγ₀ hγ₁ ?_
    ext ⟨⟩; rw [ProbabilityTheory.optBellmanOp_apply]; apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [ProbabilityTheory.bellmanActionVal_def, Fintype.sum_unique, pmf_unit_toReal, one_mul,
        expectedReward_bandit]
      rcases fin_two_cases a with rfl | rfl
      · simp only [↓reduceIte]
        have h : δ + γ * (δ / (1 - γ)) = δ / (1 - γ) := by field_simp [h1γ.ne']; ring
        linarith
      · simp only [h10, ↓reduceIte, zero_add]
        linarith [mul_le_mul_of_nonneg_right hγ₁.le (div_nonneg hδ.le h1γ.le)]
    · have h0 := Finset.le_sup'
        (fun a : Fin 2 ↦ ProbabilityTheory.bellmanActionVal P
          (expectedReward P (banditReward δ)) γ (fun _ ↦ δ / (1 - γ)) () a)
        (Finset.mem_univ (0 : Fin 2))
      rw [ProbabilityTheory.bellmanActionVal_def, Fintype.sum_unique, pmf_unit_toReal, one_mul,
        expectedReward_bandit] at h0
      simp only [↓reduceIte] at h0
      have h : δ + γ * (δ / (1 - γ)) = δ / (1 - γ) := by field_simp [h1γ.ne']; ring
      linarith
  rw [optStateVal_apply, ← congr_fun heq ()]

private lemma optAdvantage_bandit (P : Unit → Fin 2 → PMF Unit) {γ δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ : 0 < δ) (a : Fin 2) :
    optAdvantage P (banditReward δ) hγ₀ hγ₁ () a = if a = 0 then 0 else -δ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [optAdvantage_apply, optActionVal_def, ProbabilityTheory.bellmanActionVal_def,
    Fintype.sum_unique, pmf_unit_toReal, one_mul, expectedReward_bandit,
    optStateVal_bandit P hγ₀ hγ₁ hδ]
  rcases fin_two_cases a with rfl | rfl
  · simp only [↓reduceIte]; field_simp [h1γ.ne']; ring
  · simp only [h10, ↓reduceIte, zero_add]; field_simp [h1γ.ne']; ring

/-- On the two-action bandit with `δ > 0`, action `0` is the unique optimal action. -/
lemma optActions_bandit (P : Unit → Fin 2 → PMF Unit) {γ δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ : 0 < δ) :
    optActions P (banditReward δ) hγ₀ hγ₁ () = {0} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext a
  rw [mem_optActions_iff_optAdvantage, optAdvantage_bandit P hγ₀ hγ₁ hδ, Finset.mem_singleton]
  rcases fin_two_cases a with rfl | rfl <;> simp [h10, hδ.ne']

/-- On the two-action bandit with `δ > 0`, the optimal advantage gap equals `δ`. -/
lemma optAdvantageGap_bandit (P : Unit → Fin 2 → PMF Unit) {γ δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ : 0 < δ) :
    optAdvantageGap P (banditReward δ) hγ₀ hγ₁ = δ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hpair : suboptPairs P (banditReward δ) hγ₀ hγ₁ = {((), 1)} := by
    ext ⟨⟨⟩, a⟩
    rw [mem_suboptPairs_iff, optActions_bandit P hγ₀ hγ₁ hδ]
    rcases fin_two_cases a with rfl | rfl <;> simp [h10]
  rw [optAdvantageGap_def]; split_ifs with hne
  · simp only [hpair, Finset.inf'_singleton]
    rw [optAdvantage_bandit P hγ₀ hγ₁ hδ]; simp [h10, abs_of_pos hδ]
  · exact False.elim (hne (hpair ▸ Finset.singleton_nonempty _))

/-- On the two-action bandit with `δ > 0`, the deterministic policy `fun _ ↦ PMF.pure 0` is
optimal. -/
lemma isOptimalPolicy_bandit_pure_zero (P : Unit → Fin 2 → PMF Unit) {γ δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hδ : 0 < δ) :
    IsOptimalPolicy P (banditReward δ) hγ₀ hγ₁ (fun _ ↦ PMF.pure 0) := by
  rw [isOptimalPolicy_iff_support_subset_optActions]
  intro ⟨⟩ a ha
  rw [optActions_bandit P hγ₀ hγ₁ hδ, Finset.mem_singleton] at ha
  simp [PMF.pure_apply, ha]

/-- Explicit dual-root analysis of `(1 - lam)_+ + (-η * δ - lam)_+ = 1 / γ`: for `0 < γ < 1`,
`0 < η`, and `0 < δ`, the dual variable satisfies `lam < 0`, and whenever `η * δ < 1 / γ - 1`,
both branches are active with `lam = (1 - 1 / γ - η * δ) / 2 > 1 - 1 / γ` and
`γ * max 0 (1 - lam) = γ * (1 + 1 / γ + η * δ) / 2 < 1`. -/
lemma bandit_dual_root_eq_and_lt_one {γ η δ lam : ℝ}
    (hγ_pos : 0 < γ) (hγ₁ : γ < 1) (hη : 0 < η) (hδ : 0 < δ)
    (hroot : max 0 (1 - lam) + max 0 (-η * δ - lam) = 1 / γ) :
    lam < 0 ∧
      (η * δ < 1 / γ - 1 →
        η * δ < -lam ∧
        lam = (1 - 1 / γ - η * δ) / 2 ∧
        1 - 1 / γ < lam ∧
        γ * max 0 (1 - lam) = γ * (1 + 1 / γ + η * δ) / 2 ∧
        γ * max 0 (1 - lam) < 1) := by
  have h1_lt_inv : 1 < 1 / γ := (one_lt_div hγ_pos).mpr hγ₁
  have hηδ : 0 < η * δ := mul_pos hη hδ
  have hlam_neg : lam < 0 := by
    by_contra hge; push Not at hge
    have hm1 : max 0 (1 - lam) ≤ 1 := max_le zero_le_one (by linarith)
    have hm2 : max 0 (-η * δ - lam) = 0 := max_eq_left (by linarith)
    linarith
  refine ⟨hlam_neg, fun hsmall ↦ ?_⟩
  have hact2 : η * δ < -lam := by
    by_contra hle; push Not at hle
    have hm2 : max 0 (-η * δ - lam) = 0 := max_eq_left (by linarith)
    have hm1 : max 0 (1 - lam) = 1 - lam := max_eq_right (by linarith)
    linarith
  have hm1 : max 0 (1 - lam) = 1 - lam := max_eq_right (by linarith)
  have hm2 : max 0 (-η * δ - lam) = -η * δ - lam := max_eq_right (by linarith)
  have hlam_eq : lam = (1 - 1 / γ - η * δ) / 2 := by linarith
  have hval_eq : γ * max 0 (1 - lam) = γ * (1 + 1 / γ + η * δ) / 2 := by
    rw [hm1, hlam_eq]; ring
  have hval_lt : γ * max 0 (1 - lam) < 1 := by
    rw [hm1]
    calc γ * (1 - lam) < γ * (1 / γ) := mul_lt_mul_of_pos_left (by linarith) hγ_pos
      _ = 1 := mul_one_div_cancel hγ_pos.ne'
  exact ⟨hact2, hlam_eq, by linarith, hval_eq, hval_lt⟩

private lemma exists_bandit_homotopic_dual
    (P : Unit → Fin 2 → PMF Unit) {γ η τ δ : ℝ}
    (hγ_pos : 0 < γ) (hγ₁ : γ < 1) (hδ : 0 < δ) (hτ : 1 + η * τ = 1 / γ) :
    ∃ lam : ℝ,
      (homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ
          (fun _ ↦ PMF.pure 0) () 0).toReal = γ * max 0 (1 - lam) ∧
      (homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ
          (fun _ ↦ PMF.pure 0) () 1).toReal = γ * max 0 (-η * δ - lam) ∧
      max 0 (1 - lam) + max 0 (-η * δ - lam) = 1 / γ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set πOpt : Unit → PMF (Fin 2) := fun _ ↦ PMF.pure 0
  have hopt := isOptimalPolicy_bandit_pure_zero P hγ_pos.le hγ₁ hδ
  have hadv0 : advantage P (banditReward δ) hγ_pos.le hγ₁ πOpt () 0 = 0 := by
    rw [advantage_apply, actionVal_def, isOptimalPolicy_iff.mp hopt, ← optActionVal_def,
      ← optAdvantage_apply, optAdvantage_bandit P hγ_pos.le hγ₁ hδ]; simp
  have hadv1 : advantage P (banditReward δ) hγ_pos.le hγ₁ πOpt () 1 = -δ := by
    rw [advantage_apply, actionVal_def, isOptimalPolicy_iff.mp hopt, ← optActionVal_def,
      ← optAdvantage_apply, optAdvantage_bandit P hγ_pos.le hγ₁ hδ]; simp [h10]
  obtain ⟨lam, hmax, hsum⟩ := exists_homotopicPQAStep_eq_gamma_mul_max
    (P := P) (r := banditReward δ) (hγ₀ := hγ_pos.le) (hγ₁ := hγ₁) hγ_pos hτ πOpt ()
  rw [Fin.sum_univ_two] at hsum
  have he0 : (πOpt () 0).toReal + η * advantage P (banditReward δ) hγ_pos.le hγ₁ πOpt () 0 -
      lam = 1 - lam := by simp only [πOpt, pmf_pure_zero_toReal_zero, hadv0]; ring
  have he1 : (πOpt () 1).toReal + η * advantage P (banditReward δ) hγ_pos.le hγ₁ πOpt () 1 -
      lam = -η * δ - lam := by simp only [πOpt, pmf_pure_zero_toReal_one, hadv1]; ring
  rw [he0, he1] at hsum
  exact ⟨lam, by rw [hmax 0, he0], by rw [hmax 1, he1], hsum⟩

/-- On the two-action bandit starting from the optimal policy `fun _ ↦ PMF.pure 0` under
`1 + η * τ = 1 / γ`, whenever `0 < η < (1 / γ - 1) / δ`, one step of homotopic PQA assigns mass
`γ * (1 + 1 / γ + η * δ) / 2 < 1` to the optimal action `0`. -/
lemma homotopicPQAStep_bandit_toReal_zero_of_lt
    (P : Unit → Fin 2 → PMF Unit) {γ η τ δ : ℝ}
    (hγ_pos : 0 < γ) (hγ₁ : γ < 1) (hδ : 0 < δ) (hη : 0 < η)
    (hτ : 1 + η * τ = 1 / γ) (hη_lt : η < (1 / γ - 1) / δ) :
    (homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ
        (fun _ ↦ PMF.pure 0) () 0).toReal =
      γ * (1 + 1 / γ + η * δ) / 2 ∧
    (homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ
        (fun _ ↦ PMF.pure 0) () 0).toReal < 1 := by
  obtain ⟨lam, h0, _, hsum⟩ := exists_bandit_homotopic_dual P hγ_pos hγ₁ hδ hτ
  have hsmall : η * δ < 1 / γ - 1 := (lt_div_iff₀ hδ).mp hη_lt
  obtain ⟨_, hinfo⟩ := bandit_dual_root_eq_and_lt_one hγ_pos hγ₁ hη hδ hsum
  obtain ⟨_, _, _, hval_eq, hval_lt⟩ := hinfo hsmall
  rw [h0]; exact ⟨hval_eq, hval_lt⟩

/-- Sharp step-size characterization for homotopic PQA on the two-action bandit starting from
the optimal policy `fun _ ↦ PMF.pure 0` under `1 + η * τ = 1 / γ`: the updated policy remains
optimal if and only if `(1 / γ - 1) / δ ≤ η`. -/
theorem isOptimalPolicy_homotopicPQAStep_bandit_iff
    (P : Unit → Fin 2 → PMF Unit) {γ η τ δ : ℝ}
    (hγ_pos : 0 < γ) (hγ₁ : γ < 1) (hδ : 0 < δ) (hη : 0 < η)
    (hτ : 1 + η * τ = 1 / γ) :
    IsOptimalPolicy P (banditReward δ) hγ_pos.le hγ₁
        (homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ (fun _ ↦ PMF.pure 0)) ↔
      (1 / γ - 1) / δ ≤ η := by
  set πNext := homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ (fun _ ↦ PMF.pure 0)
  constructor
  · intro hopt_next
    by_contra hlt; push Not at hlt
    obtain ⟨_, hlt1⟩ := homotopicPQAStep_bandit_toReal_zero_of_lt P hγ_pos hγ₁ hδ hη hτ hlt
    have h1_zero : (πNext () 1).toReal = 0 := by
      refine (isOptimalPolicy_iff_support_subset_optActions.mp hopt_next) () 1 ?_
      rw [optActions_bandit P hγ_pos.le hγ₁ hδ]; decide
    have hsum := PMF.sum_toReal_eq_one (πNext ())
    rw [Fin.sum_univ_two, h1_zero, add_zero] at hsum
    linarith
  · intro hge
    obtain ⟨lam, _, h1, hsum⟩ := exists_bandit_homotopic_dual P hγ_pos hγ₁ hδ hτ
    have hlarge : 1 / γ - 1 ≤ η * δ := (div_le_iff₀ hδ).mp hge
    have hnonpos : -η * δ - lam ≤ 0 := by
      by_contra hpos; push Not at hpos
      have h1_gt : 1 / γ < 1 - lam := by linarith
      have h1_pos : 0 < 1 - lam := (div_pos one_pos hγ_pos).trans h1_gt
      have hm1 : max 0 (1 - lam) = 1 - lam := max_eq_right h1_pos.le
      have hm2 : max 0 (-η * δ - lam) = -η * δ - lam := max_eq_right hpos.le
      linarith
    have h1_eq : (πNext () 1).toReal = 0 := by rw [h1, max_eq_left hnonpos, mul_zero]
    rw [isOptimalPolicy_iff_support_subset_optActions]
    intro ⟨⟩ a ha
    rw [optActions_bandit P hγ_pos.le hγ₁ hδ, Finset.mem_singleton] at ha
    rcases fin_two_cases a with rfl | rfl
    · exact absurd rfl ha
    · exact h1_eq

/-- On the two-action bandit starting from the optimal policy `fun _ ↦ PMF.pure 0` under
`1 + η * τ = 1 / γ`, any positive step size `η < (1 / γ - 1) / δ` moves homotopic PQA away from
optimality in a single step. -/
lemma not_isOptimalPolicy_homotopicPQAStep_bandit_of_lt
    (P : Unit → Fin 2 → PMF Unit) {γ η τ δ : ℝ}
    (hγ_pos : 0 < γ) (hγ₁ : γ < 1) (hδ : 0 < δ) (hη : 0 < η)
    (hτ : 1 + η * τ = 1 / γ) (hη_lt : η < (1 / γ - 1) / δ) :
    ¬ IsOptimalPolicy P (banditReward δ) hγ_pos.le hγ₁
        (homotopicPQAStep P (banditReward δ) hγ_pos.le hγ₁ η τ (fun _ ↦ PMF.pure 0)) := by
  rw [isOptimalPolicy_homotopicPQAStep_bandit_iff P hγ_pos hγ₁ hδ hη hτ]
  exact not_le.mpr hη_lt

end HomotopicPQADiscussion

end Papers.arxiv_2311_01104

end
end
