module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2304_11369.Setup
public import Papers.arxiv_2304_11369.StrongUniqueness

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2304_11369.HusimiCliques

/-!
# Quenched Uniqueness and Global Markov Property for Random Interactions (Section 3.2)

This module formalizes Section 3.2 and the proof of Theorem `\label{2tm}` of
Kępa-Maksymowicz–Kozitsky (`arXiv:2304.11369`):

1. **Random-oscillation MGF regularity**:
   - The shifted exponential moment generating function `randomOscMGF`
     (`τ(K) = E[exp (2 * K * C) - 1]`) under the finite exponential moment condition `(c-e)`.
   - Monotonicity `monotoneOn_randomOscMGF`, continuity `continuousOn_randomOscMGF`, right-hand
     limit at zero `tendsto_randomOscMGF_zero`, threshold existence `exists_K_star_randomOscMGF`,
     and the exact threshold dichotomy `randomOscMGF_threshold_dichotomy`.
2. **Expectation bound and almost-sure vanishing**:
   - Exact expectation factorization along simple paths and geometric tail bound
     `integral_pathOscWeightSum_le` (`(Ab3)`).
   - Summable Lebesgue-integral / Tonelli almost-sure vanishing `ae_tendsto_pathOscWeightSum_zero`
     simultaneously across all hyperedges.
3. **Quenched uniqueness and global Markov theorem**:
   - `ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`: for a countable vertex set `V`,
     standard Borel spin space `S`, locally finite hypergraph `H` with finite edges and
     `(g, a)`-tempered locally finite line graph (`g n ≥ log n` for `n ≥ 1`), and random
     potentials `φ ω e` with i.i.d. oscillation bounds `c e = b_e - a_e` having all positive
     exponential moments finite, there exists `K_* > 0` such that for every `0 ≤ K < K_*`, for
     `P`-almost every disorder realization `ω`, the quenched specification admits a unique
     DLR-compatible probability measure `μ`, and `μ` satisfies `IsCylinderGlobalMarkov H μ`.
4. **Intended-domain joint non-vacuity witness**:
   - `exists_nontrivial_random_interactions_witness`: constructs a concrete infinite
     unbounded-degree tempered Husimi hypergraph with genuinely non-degenerate i.i.d.
     Bernoulli(1/2) random many-body interactions on `↥E(H) → Bool` (under `Measure.infinitePi`),
     verifies all hypotheses of `ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`
     simultaneously, and instantiates its quenched uniqueness and global Markov conclusion.

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `randomOscMGF`, `randomOscMGF_def`, `randomOscMGF_zero`, `randomOscMGF_nonneg`,
  `monotoneOn_randomOscMGF`, `continuousOn_randomOscMGF`, `tendsto_randomOscMGF_zero`,
  `exists_K_star_randomOscMGF`, `randomOscMGF_threshold_dichotomy`
- `integral_pathOscWeightSum_le`, `ae_tendsto_pathOscWeightSum_zero`
- `ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`
- `exists_nontrivial_random_interactions_witness`

## Source correspondence

In `main.tex` (Section 3.2 and Section 4):
- `\label{c-e}`: finite exponential moment hypothesis in
  `Papers.arxiv_2304_11369.randomOscMGF` regularity theorems,
  `Papers.arxiv_2304_11369.integral_pathOscWeightSum_le`,
  `Papers.arxiv_2304_11369.ae_tendsto_pathOscWeightSum_zero`, and
  `Papers.arxiv_2304_11369.ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`.
- `\label{Ab1}`, `\label{Ab2}`: `Papers.arxiv_2304_11369.pathOscWeightSum` applied to the random
  oscillation family `fun e ↦ K * c e ω` in
  `Papers.arxiv_2304_11369.integral_pathOscWeightSum_le` and
  `Papers.arxiv_2304_11369.ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`.
- `\label{Ab3}`: `Papers.arxiv_2304_11369.integral_pathOscWeightSum_le`.
- `\label{2tm}`: `Papers.arxiv_2304_11369.ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`
  (and its joint intended-domain witness
  `Papers.arxiv_2304_11369.exists_nontrivial_random_interactions_witness`).

## Formalization Notes

* **Erratum 3**: The proof of Theorem `\label{2tm}` in `main.tex` invokes the false
  Proposition `1pn` to deduce uniqueness from almost-sure convergence of
  single-site oscillation bounds (disproved in `Papers/arxiv_2304_11369/ErratumSingleSite.lean`;
  see `README.md#formalization-notes`, Erratum 3). Here Proposition `1pn` is bypassed completely by
  proving
  almost-sure vanishing of `pathOscWeightSum` along the tempered sequence `N e₀ k` simultaneously
  for all `e₀ : ↥E(H)` via Tonelli's theorem on the summable geometric series
  `∑_k (e^a τ(K))^{N(e₀, k)} < ∞`, and then applying
  `eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum`, DLR existence
  (`exists_isVolDLRCompatible_preModKernel`), and Föllmer's global Markov theorem
  (`isCylinderGlobalMarkov_of_strong_uniqueness`).
* **Erratum 6**: In `main.tex`
  (lines 363–368), `(Ga9)` literally asserts `μ(A | F_{Λ^c}) = μ(A | F_{∂Λ})` for all `A ∈ F`,
  which is false even for i.i.d. product measures (`K = 0`, `h_e ≡ 1`) when `A` depends on spins in
  `Λ^c \ ∂Λ` (disproved in `Papers/arxiv_2304_11369/ErrataWitnesses.lean`; see
  `README.md#formalization-notes`,
  Erratum 6). In Theorem `\label{2tm}` (`ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`),
  the global Markov conclusion holds sharply for cylinder events `A ∈ cylinderEvents Δ` via
  `ProbabilityTheory.IsCylinderGlobalMarkov`, matching Föllmer's identity `(A4)` (`\label{A4}`,
  line 1441).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology MeasureTheory Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Section 1: Moment generating function regularity -/

section RandomOscMGF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shifted exponential moment generating function `τ(K) = ∫ ω, (exp (2 * K * C ω) - 1) ∂P`
associated with a random oscillation bound `C : Ω → ℝ`. -/
noncomputable def randomOscMGF (P : Measure Ω) (C : Ω → ℝ) (K : ℝ) : ℝ :=
  ∫ ω, (Real.exp (2 * K * C ω) - 1) ∂P

/-- Definitional unfolding of `randomOscMGF`. -/
lemma randomOscMGF_def (P : Measure Ω) (C : Ω → ℝ) (K : ℝ) :
    randomOscMGF P C K = ∫ ω, (Real.exp (2 * K * C ω) - 1) ∂P := rfl

/-- At `K = 0`, `randomOscMGF P C 0 = 0`. -/
@[simp, grind =]
theorem randomOscMGF_zero (P : Measure Ω) (C : Ω → ℝ) :
    randomOscMGF P C 0 = 0 := by
  simp [randomOscMGF_def]

/-- For a nonnegative random variable `C` and `K ≥ 0`, `randomOscMGF P C K` is nonnegative. -/
theorem randomOscMGF_nonneg {P : Measure Ω} {C : Ω → ℝ} (hC_nn : ∀ ω, 0 ≤ C ω) {K : ℝ}
    (hK : 0 ≤ K) :
    0 ≤ randomOscMGF P C K := by
  rw [randomOscMGF_def]
  refine integral_nonneg fun ω ↦ ?_
  have h1 : (1 : ℝ) ≤ Real.exp (2 * K * C ω) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hK) (hC_nn ω))
  change (0 : ℝ) ≤ Real.exp (2 * K * C ω) - 1
  linarith

private lemma integrable_exp_two_mul_sub_one {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → ℝ} (hC_exp : ∀ K : ℝ, 0 < K → Integrable (fun ω ↦ Real.exp (K * C ω)) P)
    {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun ω ↦ Real.exp (2 * K * C ω) - 1) P := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · simp
  · exact (hC_exp (2 * K) (by positivity)).sub (integrable_const (1 : ℝ))

/-- `randomOscMGF P C` is monotone on `[0, ∞)` when `C ≥ 0` has all positive exponential moments
finite. -/
theorem monotoneOn_randomOscMGF {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → ℝ}
    (hC_nn : ∀ ω, 0 ≤ C ω)
    (hC_exp : ∀ K : ℝ, 0 < K → Integrable (fun ω ↦ Real.exp (K * C ω)) P) :
    MonotoneOn (randomOscMGF P C) (Set.Ici 0) := by
  intro K₁ hK₁ K₂ hK₂ hle
  rw [randomOscMGF_def, randomOscMGF_def]
  refine integral_mono (integrable_exp_two_mul_sub_one hC_exp hK₁)
    (integrable_exp_two_mul_sub_one hC_exp hK₂) fun ω ↦ ?_
  have hmul : 2 * K₁ * C ω ≤ 2 * K₂ * C ω := by
    have hnn := hC_nn ω
    nlinarith
  linarith [Real.exp_le_exp.mpr hmul]

/-- `randomOscMGF P C` is continuous on `[0, ∞)` when `C ≥ 0` is measurable and has all positive
exponential moments finite. -/
theorem continuousOn_randomOscMGF {P : Measure Ω} {C : Ω → ℝ}
    (hC_meas : Measurable C) (hC_nn : ∀ ω, 0 ≤ C ω)
    (hC_exp : ∀ K : ℝ, 0 < K → Integrable (fun ω ↦ Real.exp (K * C ω)) P) :
    ContinuousOn (randomOscMGF P C) (Set.Ici 0) := by
  intro K₀ hK₀
  change Tendsto (fun K ↦ ∫ ω, (Real.exp (2 * K * C ω) - 1) ∂P)
    (𝓝[Set.Ici 0] K₀) (𝓝 (∫ ω, (Real.exp (2 * K₀ * C ω) - 1) ∂P))
  let R : ℝ := K₀ + 1
  have hR_pos : 0 < R := by linarith [Set.mem_Ici.mp hK₀]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun ω ↦ Real.exp (2 * R * C ω)) ?_ ?_ (hC_exp (2 * R) (by positivity)) ?_
  · refine Eventually.of_forall fun K ↦ ?_
    exact ((Real.continuous_exp.measurable.comp
      (measurable_const.mul hC_meas)).sub measurable_const).aestronglyMeasurable
  · have hmem : Set.Ico 0 R ∈ 𝓝[Set.Ici 0] K₀ := by
      have hIio : Set.Iio R ∈ 𝓝[Set.Ici 0] K₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : K₀ < R))
      exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIio)
        fun K ⟨hK0, hKR⟩ ↦ ⟨hK0, hKR⟩
    filter_upwards [hmem] with K ⟨hK0, hKR⟩
    refine Eventually.of_forall fun ω ↦ ?_
    have hnn := hC_nn ω
    have hge : 0 ≤ Real.exp (2 * K * C ω) - 1 := by
      have : (1 : ℝ) ≤ Real.exp (2 * K * C ω) := Real.one_le_exp (by positivity)
      linarith
    rw [Real.norm_of_nonneg hge]
    have hexp_le : Real.exp (2 * K * C ω) ≤ Real.exp (2 * R * C ω) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · refine Eventually.of_forall fun ω ↦ ?_
    have hcont : Continuous (fun K : ℝ ↦ Real.exp (2 * K * C ω) - 1) :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)).sub
        continuous_const
    exact hcont.continuousWithinAt

/-- Right-hand limit at zero: `randomOscMGF P C K → 0` as `K → 0⁺`. -/
theorem tendsto_randomOscMGF_zero {P : Measure Ω} {C : Ω → ℝ}
    (hC_meas : Measurable C) (hC_nn : ∀ ω, 0 ≤ C ω)
    (hC_exp : ∀ K : ℝ, 0 < K → Integrable (fun ω ↦ Real.exp (K * C ω)) P) :
    Tendsto (randomOscMGF P C) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hcont : Tendsto (randomOscMGF P C) (𝓝[Set.Ici 0] 0) (𝓝 (randomOscMGF P C 0)) :=
    continuousOn_randomOscMGF hC_meas hC_nn hC_exp 0 (Set.mem_Ici.mpr le_rfl)
  rw [randomOscMGF_zero] at hcont
  exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Existence of a strictly positive coupling threshold `K_* > 0` such that
`Real.exp a * randomOscMGF P C K < 1` for all `K ∈ [0, K_*)`. -/
theorem exists_K_star_randomOscMGF {P : Measure Ω} {C : Ω → ℝ}
    (hC_meas : Measurable C) (hC_nn : ∀ ω, 0 ≤ C ω)
    (hC_exp : ∀ K : ℝ, 0 < K → Integrable (fun ω ↦ Real.exp (K * C ω)) P) (a : ℝ) :
    ∃ K_star > 0, ∀ K : ℝ, 0 ≤ K → K < K_star → Real.exp a * randomOscMGF P C K < 1 := by
  have hlim : Tendsto (fun K ↦ Real.exp a * randomOscMGF P C K) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa using (tendsto_randomOscMGF_zero hC_meas hC_nn hC_exp).const_mul (Real.exp a)
  have hev : ∀ᶠ K in 𝓝[Set.Ioi 0] 0, Real.exp a * randomOscMGF P C K < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun K hK0 hKδ ↦ ?_⟩
  rcases eq_or_lt_of_le hK0 with rfl | hK_pos
  · simp
  · refine hδ ?_ hK_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hK_pos]
    exact hKδ

/-- Exact threshold dichotomy for `randomOscMGF P C` against `Real.exp (-a)`: either
`randomOscMGF P C K < Real.exp (-a)` for all `K ≥ 0`, or there exists a unique `K_* > 0` such that
`randomOscMGF P C K_* = Real.exp (-a)` and `randomOscMGF P C K < Real.exp (-a)` for all
`0 ≤ K < K_*`. -/
theorem randomOscMGF_threshold_dichotomy {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → ℝ}
    (hC_meas : Measurable C) (hC_nn : ∀ ω, 0 ≤ C ω)
    (hC_exp : ∀ K : ℝ, 0 < K → Integrable (fun ω ↦ Real.exp (K * C ω)) P) (a : ℝ) :
    (∀ K : ℝ, 0 ≤ K → randomOscMGF P C K < Real.exp (-a)) ∨
      ∃ K_star > 0,
        randomOscMGF P C K_star = Real.exp (-a) ∧
        (∀ K : ℝ, 0 ≤ K → K < K_star → randomOscMGF P C K < Real.exp (-a)) ∧
        (∀ K' : ℝ, 0 ≤ K' → randomOscMGF P C K' = Real.exp (-a) → K' = K_star) := by
  by_cases hall : ∀ K : ℝ, 0 ≤ K → randomOscMGF P C K < Real.exp (-a)
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨K₁, hK₁0, hK₁ge⟩ := hall
    have hcont : ContinuousOn (randomOscMGF P C) (Set.Icc 0 K₁) :=
      (continuousOn_randomOscMGF hC_meas hC_nn hC_exp).mono Set.Icc_subset_Ici_self
    have hmem : Real.exp (-a) ∈ Set.Icc (randomOscMGF P C 0) (randomOscMGF P C K₁) := by
      rw [randomOscMGF_zero]
      exact ⟨(Real.exp_pos _).le, hK₁ge⟩
    obtain ⟨K_star, hK_star_mem, hK_star_eq⟩ := intermediate_value_Icc hK₁0 hcont hmem
    have hK_star_pos : 0 < K_star := by
      rcases eq_or_lt_of_le hK_star_mem.1 with h0 | hpos
      · rw [← h0, randomOscMGF_zero] at hK_star_eq
        linarith [Real.exp_pos (-a)]
      · exact hpos
    have hnot_ae_zero : ¬ (∀ᵐ ω ∂P, C ω = 0) := by
      intro hzero
      have h0 : randomOscMGF P C K_star = 0 := by
        rw [randomOscMGF_def]
        have heq : (fun ω ↦ Real.exp (2 * K_star * C ω) - 1) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hzero] with ω hω
          simp [hω]
        rw [integral_congr_ae heq, integral_zero]
      linarith [Real.exp_pos (-a)]
    have hstrict : StrictMonoOn (randomOscMGF P C) (Set.Ici 0) := by
      intro x hx y hy hxy
      have hle := monotoneOn_randomOscMGF hC_nn hC_exp hx hy hxy.le
      refine lt_of_le_of_ne hle fun heq ↦ hnot_ae_zero ?_
      have hdiff_int : Integrable (fun ω ↦ (Real.exp (2 * y * C ω) - 1) -
          (Real.exp (2 * x * C ω) - 1)) P :=
        (integrable_exp_two_mul_sub_one hC_exp hy).sub (integrable_exp_two_mul_sub_one hC_exp hx)
      have hdiff_nn : 0 ≤ᵐ[P] fun ω ↦ (Real.exp (2 * y * C ω) - 1) -
          (Real.exp (2 * x * C ω) - 1) := Eventually.of_forall fun ω ↦ by
        have hnn := hC_nn ω
        have hmul : 2 * x * C ω ≤ 2 * y * C ω := by nlinarith
        change (0 : ℝ) ≤ (Real.exp (2 * y * C ω) - 1) - (Real.exp (2 * x * C ω) - 1)
        linarith [Real.exp_le_exp.mpr hmul]
      have hdiff_zero : ∫ ω, ((Real.exp (2 * y * C ω) - 1) -
          (Real.exp (2 * x * C ω) - 1)) ∂P = 0 := by
        rw [integral_sub (integrable_exp_two_mul_sub_one hC_exp hy)
          (integrable_exp_two_mul_sub_one hC_exp hx)]
        rw [randomOscMGF_def, randomOscMGF_def] at heq
        linarith
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
      filter_upwards [hae0] with ω hω
      have hexp_eq : Real.exp (2 * y * C ω) = Real.exp (2 * x * C ω) := by
        change (Real.exp (2 * y * C ω) - 1) - (Real.exp (2 * x * C ω) - 1) = 0 at hω
        linarith
      have hmul_eq : 2 * y * C ω = 2 * x * C ω := Real.exp_injective hexp_eq
      nlinarith
    refine ⟨K_star, hK_star_pos, hK_star_eq,
      fun K hK0 hKlt ↦ hK_star_eq ▸ hstrict hK0 hK_star_mem.1 hKlt, fun K' hK'0 hK'eq ↦ ?_⟩
    rcases lt_trichotomy K' K_star with hlt | rfl | hgt
    · exact absurd (hK'eq.trans hK_star_eq.symm) (hstrict hK'0 hK_star_mem.1 hlt).ne
    · rfl
    · exact absurd (hK_star_eq.trans hK'eq.symm) (hstrict hK_star_mem.1 hK'0 hgt).ne

end RandomOscMGF

/-! ### Section 2: Expectation bound and almost-sure vanishing -/

section ExpectationAndAlmostSureVanishing

variable {Ω V : Type*} [MeasurableSpace Ω]

private lemma integrable_finset_prod_of_iIndepFun {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_int : ∀ i, Integrable (X i) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ i ∈ s, X i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hprod_eq : (fun ω ↦ ∏ i ∈ insert j s, X i ω) =
        (fun ω ↦ X j ω) * (fun ω ↦ ∏ i ∈ s, X i ω) := funext fun ω ↦ by
      simp [Finset.prod_insert hj]
    rw [hprod_eq]
    have hind : IndepFun (X j) (fun ω ↦ ∏ i ∈ s, X i ω) P := by
      have h1 := hX_indep.indepFun_finsetProd_of_notMem hX_meas hj
      have hfun : (∏ i ∈ s, X i) = fun ω ↦ ∏ i ∈ s, X i ω := funext fun ω ↦ Finset.prod_apply ω s X
      rw [hfun] at h1
      exact h1.symm
    exact hind.integrable_mul (hX_int j) ih

private lemma integral_finset_prod_of_iIndepFun {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (s : Finset ι) :
    ∫ ω, (∏ i ∈ s, X i ω) ∂P = ∏ i ∈ s, ∫ ω, X i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hprod_eq : (fun ω ↦ ∏ i ∈ insert j s, X i ω) =
        fun ω ↦ X j ω * ∏ i ∈ s, X i ω := funext fun ω ↦ Finset.prod_insert hj
    rw [hprod_eq, Finset.prod_insert hj]
    have hind : IndepFun (X j) (fun ω ↦ ∏ i ∈ s, X i ω) P := by
      have h1 := hX_indep.indepFun_finsetProd_of_notMem hX_meas hj
      have hfun : (∏ i ∈ s, X i) = fun ω ↦ ∏ i ∈ s, X i ω := funext fun ω ↦ Finset.prod_apply ω s X
      rw [hfun] at h1
      exact h1.symm
    have hprod_meas : Measurable (fun ω ↦ ∏ i ∈ s, X i ω) :=
      Finset.measurable_prod s fun i _ ↦ hX_meas i
    rw [hind.integral_fun_mul_eq_mul_integral (hX_meas j).aestronglyMeasurable
      hprod_meas.aestronglyMeasurable, ih]

private lemma measurable_pathOscWeightSum {H : Hypergraph V} [H.lineGraph.LocallyFinite]
    {c : ↥E(H) → Ω → ℝ} (hc_meas : ∀ e, Measurable (c e)) (K : ℝ) (e₀ : ↥E(H)) (r : ℕ) :
    Measurable (fun ω ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ r) := by
  classical
  have hfun : (fun ω ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ r) =
      fun ω ↦ ∑ ϑ ∈ (H.lineGraph.finite_ballSimplePaths e₀ r).toFinset,
        ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * (K * c e ω)) - 1) :=
    funext fun ω ↦ pathOscWeightSum_def H (fun e ↦ K * c e ω) e₀ r
  rw [hfun]
  refine Finset.measurable_sum _ fun ϑ _ ↦ Finset.measurable_prod _ fun e _ ↦ ?_
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_const.mul (hc_meas e)))).sub measurable_const

private lemma integrable_pathOscWeightSum {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Hypergraph V} [H.lineGraph.LocallyFinite] {c : ↥E(H) → Ω → ℝ}
    (hc_meas : ∀ e, Measurable (c e))
    (hc_indep : iIndepFun c P)
    (hc_exp : ∀ K : ℝ, 0 < K → ∀ e, Integrable (fun ω ↦ Real.exp (K * c e ω)) P)
    {K : ℝ} (hK : 0 ≤ K) (e₀ : ↥E(H)) (r : ℕ) :
    Integrable (fun ω ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ r) P := by
  classical
  let X : ↥E(H) → Ω → ℝ := fun e ω ↦ Real.exp (2 * K * c e ω) - 1
  have hg_meas : Measurable (fun x : ℝ ↦ Real.exp (2 * K * x) - 1) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub measurable_const
  have hX_meas : ∀ e, Measurable (X e) := fun e ↦ hg_meas.comp (hc_meas e)
  have hX_indep : iIndepFun X P := hc_indep.comp (fun _ ↦ fun x : ℝ ↦ Real.exp (2 * K * x) - 1)
    (fun _ ↦ hg_meas)
  have hX_int : ∀ e, Integrable (X e) P := fun e ↦
    integrable_exp_two_mul_sub_one (fun L hL ↦ hc_exp L hL e) hK
  have hfun : (fun ω ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ r) =
      fun ω ↦ ∑ ϑ ∈ (H.lineGraph.finite_ballSimplePaths e₀ r).toFinset,
        ∏ e ∈ ϑ.2.support.toFinset, X e ω := funext fun ω ↦ by
    rw [pathOscWeightSum_def]
    refine Finset.sum_congr rfl fun ϑ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [X, mul_assoc]
  rw [hfun]
  exact integrable_finsetSum _ fun ϑ _ ↦
    integrable_finset_prod_of_iIndepFun hX_indep hX_meas hX_int ϑ.2.support.toFinset

/-- **Expectation bound for random path oscillation sums**:
under `g n ≥ Real.log n` for `n ≥ 1`, a `(g, a)`-tempered sequence `N` at `e₀`, and an i.i.d.
family of nonnegative random oscillation bounds `c : ↥E(H) → Ω → ℝ` with all positive exponential
moments finite, for every `K ≥ 0` satisfying `Real.exp a * randomOscMGF P (c e₀) K < 1` and every
`k : ℕ`,
`∫ ω, pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k) ∂P ≤
  (Real.exp a * randomOscMGF P (c e₀) K) ^ (N k) / (1 - Real.exp a * randomOscMGF P (c e₀) K)`. -/
theorem integral_pathOscWeightSum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Hypergraph V} [H.lineGraph.LocallyFinite] {g : ℕ → ℝ} {a : ℝ} {e₀ : ↥E(H)} {N : ℕ → ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hN : H.lineGraph.IsTemperedSequence g a e₀ N)
    {c : ↥E(H) → Ω → ℝ}
    (hc_meas : ∀ e, Measurable (c e))
    (hc_nn : ∀ e ω, 0 ≤ c e ω)
    (hc_indep : iIndepFun c P)
    (hc_ident : ∀ e₁ e₂, IdentDistrib (c e₁) (c e₂) P P)
    (hc_exp : ∀ K : ℝ, 0 < K → ∀ e, Integrable (fun ω ↦ Real.exp (K * c e ω)) P)
    {K : ℝ} (hK : 0 ≤ K) (hτ : Real.exp a * randomOscMGF P (c e₀) K < 1) (k : ℕ) :
    ∫ ω, pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k) ∂P ≤
      (Real.exp a * randomOscMGF P (c e₀) K) ^ (N k) /
        (1 - Real.exp a * randomOscMGF P (c e₀) K) := by
  classical
  let X : ↥E(H) → Ω → ℝ := fun e ω ↦ Real.exp (2 * K * c e ω) - 1
  have hg_meas : Measurable (fun x : ℝ ↦ Real.exp (2 * K * x) - 1) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub measurable_const
  have hX_meas : ∀ e, Measurable (X e) := fun e ↦ hg_meas.comp (hc_meas e)
  have hX_indep : iIndepFun X P := hc_indep.comp (fun _ ↦ fun x : ℝ ↦ Real.exp (2 * K * x) - 1)
    (fun _ ↦ hg_meas)
  have hX_int : ∀ e, Integrable (X e) P := fun e ↦
    integrable_exp_two_mul_sub_one (fun L hL ↦ hc_exp L hL e) hK
  let τ : ℝ := randomOscMGF P (c e₀) K
  have hτ_nn : 0 ≤ τ := randomOscMGF_nonneg (hc_nn e₀) hK
  have hX_exp_eq : ∀ e, ∫ ω, X e ω ∂P = τ := fun e ↦ by
    have hid : IdentDistrib (X e) (X e₀) P P := (hc_ident e e₀).comp hg_meas
    simpa only [τ, randomOscMGF_def, X] using hid.integral_eq
  let Θ := (H.lineGraph.finite_ballSimplePaths e₀ (N k)).toFinset
  have hsum_eq :
      ∫ ω, pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k) ∂P =
        ∑ ϑ ∈ Θ, τ ^ (ϑ.2.support.toFinset.card) := by
    have hfun : (fun ω ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k)) =
        fun ω ↦ ∑ ϑ ∈ Θ, ∏ e ∈ ϑ.2.support.toFinset, X e ω := funext fun ω ↦ by
      rw [pathOscWeightSum_def]
      refine Finset.sum_congr rfl fun ϑ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
      simp only [X, mul_assoc]
    rw [hfun, integral_finsetSum _ fun ϑ _ ↦
      integrable_finset_prod_of_iIndepFun hX_indep hX_meas hX_int ϑ.2.support.toFinset]
    refine Finset.sum_congr rfl fun ϑ _ ↦ ?_
    rw [integral_finset_prod_of_iIndepFun hX_indep hX_meas ϑ.2.support.toFinset]
    simp [hX_exp_eq]
  rw [hsum_eq]
  let Mmax : ℕ := (H.lineGraph.metricBall e₀ (N k)).ncard + 2
  have hΘ_maps : ∀ ϑ ∈ Θ, ϑ.2.length + 1 ∈ Finset.Ico (N k + 1) Mmax := by
    intro ϑ hϑ
    have hmem := (H.lineGraph.finite_ballSimplePaths e₀ (N k)).mem_toFinset.mp hϑ
    have hball := SimpleGraph.mem_ballSimplePaths_iff.mp hmem
    have hcard : ({v | v ∈ ϑ.2.support} : Set ↥E(H)).ncard ≤
        (H.lineGraph.metricBall e₀ (N k)).ncard :=
      Set.ncard_le_ncard (fun v hv ↦ hball.2.2 v hv) (H.lineGraph.finite_metricBall e₀ (N k))
    rw [SimpleGraph.ncard_support_of_isPath hball.1] at hcard
    exact Finset.mem_Ico.mpr ⟨Nat.add_le_add_right hball.2.1 1, by omega⟩
  have hfib : ∑ ϑ ∈ Θ, τ ^ (ϑ.2.support.toFinset.card) =
      ∑ M ∈ Finset.Ico (N k + 1) Mmax,
        ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M), τ ^ (ϑ.2.support.toFinset.card) :=
    (Finset.sum_fiberwise_of_maps_to hΘ_maps _).symm
  let r : ℝ := Real.exp a * τ
  have hr_nn : 0 ≤ r := mul_nonneg (Real.exp_pos a).le hτ_nn
  have hr_lt : r < 1 := hτ
  have hslice_le : ∀ M ∈ Finset.Ico (N k + 1) Mmax,
      ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M), τ ^ (ϑ.2.support.toFinset.card) ≤ r ^ M := by
    intro M _
    have hfilt_eq : Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M) =
        (H.lineGraph.finite_ballSimplePathsCard e₀ (N k) M).toFinset := by
      ext ϑ
      simp [Θ, SimpleGraph.mem_ballSimplePathsCard_iff]
    have hterm_eq : ∀ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M),
        τ ^ (ϑ.2.support.toFinset.card) = τ ^ M := by
      intro ϑ hϑ
      have hmem := (H.lineGraph.finite_ballSimplePaths e₀ (N k)).mem_toFinset.mp
        (Finset.mem_filter.mp hϑ).1
      have hpath : ϑ.2.IsPath := (SimpleGraph.mem_ballSimplePaths_iff.mp hmem).1
      have hlen : ϑ.2.length + 1 = M := (Finset.mem_filter.mp hϑ).2
      rw [List.toFinset_card_of_nodup hpath.support_nodup, ϑ.2.length_support, hlen]
    have hcard_eq : ((Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M)).card : ℝ) =
        ((H.lineGraph.ballSimplePathsCard e₀ (N k) M).ncard : ℝ) := by
      rw [hfilt_eq, ← Set.ncard_coe_finset,
        (H.lineGraph.finite_ballSimplePathsCard e₀ (N k) M).coe_toFinset]
    calc ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M), τ ^ (ϑ.2.support.toFinset.card)
        = ∑ _ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M), τ ^ M := Finset.sum_congr rfl hterm_eq
      _ = ((H.lineGraph.ballSimplePathsCard e₀ (N k) M).ncard : ℝ) * τ ^ M := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
      _ ≤ Real.exp (a * (M : ℝ)) * τ ^ M :=
          mul_le_mul_of_nonneg_right (H.lineGraph.ncard_ballSimplePathsCard_le hg hN k M)
            (pow_nonneg hτ_nn M)
      _ = r ^ M := by
          rw [mul_comm a (M : ℝ), Real.exp_nat_mul, ← mul_pow]
  rw [hfib]
  let shifted : Finset ℕ := Finset.range (Mmax - (N k + 1))
  have hbij : ∑ M ∈ Finset.Ico (N k + 1) Mmax, r ^ M =
      ∑ j ∈ shifted, r ^ (N k + 1) * r ^ j := by
    refine Finset.sum_bij (fun M _ ↦ M - (N k + 1)) ?_ ?_ ?_ ?_
    · intro M hM
      have h := Finset.mem_Ico.mp hM
      exact Finset.mem_range.mpr (by omega)
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 := Finset.mem_Ico.mp hM₁
      have h2 := Finset.mem_Ico.mp hM₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨N k + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro M hM
      have h := Finset.mem_Ico.mp hM
      rw [← pow_add, Nat.add_sub_of_le h.1]
  calc ∑ M ∈ Finset.Ico (N k + 1) Mmax,
        ∑ ϑ ∈ Θ.filter (fun ϑ ↦ ϑ.2.length + 1 = M), τ ^ (ϑ.2.support.toFinset.card)
      ≤ ∑ M ∈ Finset.Ico (N k + 1) Mmax, r ^ M := Finset.sum_le_sum hslice_le
    _ = r ^ (N k + 1) * ∑ j ∈ shifted, r ^ j := by rw [hbij, ← Finset.mul_sum]
    _ ≤ r ^ (N k + 1) * (1 - r)⁻¹ := by
        gcongr
        calc ∑ j ∈ shifted, r ^ j
            ≤ ∑' j : ℕ, r ^ j :=
              (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum shifted
                (fun j _ ↦ pow_nonneg hr_nn j)
          _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_nn hr_lt
    _ ≤ r ^ (N k) * (1 - r)⁻¹ := by
        have h1r : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
        have hpow_le : r ^ (N k + 1) ≤ r ^ (N k) := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hr_nn _) hr_lt.le
        exact mul_le_mul_of_nonneg_right hpow_le h1r
    _ = r ^ (N k) / (1 - r) := by rw [div_eq_mul_inv]

/-- **Simultaneous almost-sure vanishing of random path oscillation sums**:
on a countable vertex set `V` and locally finite hypergraph `H` with finite edges and `(g, a)`-
tempered locally finite line graph (`g n ≥ Real.log n` for `n ≥ 1`), for an i.i.d. nonnegative
oscillation family `c` with all positive exponential moments finite and any `K ≥ 0` with
`Real.exp a * randomOscMGF P (c e) K < 1` for all `e`, for `P`-almost every `ω`, every hyperedge
`e₀ : ↥E(H)` admits a radius sequence `r : ℕ → ℕ` along which
`pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (r k) → 0`. -/
theorem ae_tendsto_pathOscWeightSum_zero [Countable V] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Hypergraph V} (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite]
    {g : ℕ → ℝ} {a : ℝ} (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hT : H.lineGraph.IsTempered g a)
    {c : ↥E(H) → Ω → ℝ}
    (hc_meas : ∀ e, Measurable (c e))
    (hc_nn : ∀ e ω, 0 ≤ c e ω)
    (hc_indep : iIndepFun c P)
    (hc_ident : ∀ e₁ e₂, IdentDistrib (c e₁) (c e₂) P P)
    (hc_exp : ∀ K : ℝ, 0 < K → ∀ e, Integrable (fun ω ↦ Real.exp (K * c e ω)) P)
    {K : ℝ} (hK : 0 ≤ K)
    (hτ : ∀ e₀ : ↥E(H), Real.exp a * randomOscMGF P (c e₀) K < 1) :
    ∀ᵐ ω ∂P, ∀ e₀ : ↥E(H), ∃ N : ℕ → ℕ,
      Tendsto (fun k ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k)) atTop (𝓝 0) := by
  have hcnt : Countable ↥E(H) := countable_edgeSet_of_hasFiniteEdges hfin
  have hae_each : ∀ e₀ : ↥E(H), ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ,
      Tendsto (fun k ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k)) atTop (𝓝 0) := by
    intro e₀
    obtain ⟨N, hN⟩ := hT e₀
    let f : ℕ → Ω → ℝ := fun k ω ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k)
    have hf_meas : ∀ k, Measurable (f k) := fun k ↦ measurable_pathOscWeightSum hc_meas K e₀ (N k)
    have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω ↦
      pathOscWeightSum_nonneg H (fun e ↦ mul_nonneg hK (hc_nn e ω)) e₀ (N k)
    have hf_int : ∀ k, Integrable (f k) P := fun k ↦
      integrable_pathOscWeightSum hc_meas hc_indep hc_exp hK e₀ (N k)
    let r : ℝ := Real.exp a * randomOscMGF P (c e₀) K
    have hr_nn : 0 ≤ r := mul_nonneg (Real.exp_pos a).le (randomOscMGF_nonneg (hc_nn e₀) hK)
    have hr_lt : r < 1 := hτ e₀
    have h1r_pos : 0 < 1 - r := by linarith
    have hint_le : ∀ k : ℕ, ∫ ω, f k ω ∂P ≤ r ^ k / (1 - r) := fun k ↦ by
      have h1 := integral_pathOscWeightSum_le hg hN hc_meas hc_nn hc_indep hc_ident hc_exp hK
        (hτ e₀) k
      have hpow : r ^ (N k) ≤ r ^ k := pow_le_pow_of_le_one hr_nn hr_lt.le (hN.1.id_le k)
      exact h1.trans (div_le_div_of_nonneg_right hpow h1r_pos.le)
    have hlint_eq : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P = ENNReal.ofReal (∫ ω, f k ω ∂P) :=
      fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int k)
        (Eventually.of_forall (hf_nn k))).symm
    have htsum_ne_top : (∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P) ≠ ⊤ := by
      have hle : ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≤
          ENNReal.ofReal (1 / (1 - r)) * ∑' k : ℕ, (ENNReal.ofReal r) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k ↦ ?_
        rw [hlint_eq k, ← ENNReal.ofReal_pow hr_nn,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 - r))]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [div_eq_mul_inv, mul_comm] using hint_le k
      have hgeom_lt_top : (∑' k : ℕ, (ENNReal.ofReal r) ^ k) < ⊤ := by
        rw [ENNReal.tsum_geometric]
        have hr_lt_one : ENNReal.ofReal r < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt
        exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt_one)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgeom_lt_top.ne) hle
    have hlint_tsum_ne_top : (∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (f k ω) ∂P) ≠ ⊤ := by
      rw [lintegral_tsum (f := fun k ω ↦ ENNReal.ofReal (f k ω))
        fun k ↦ (ENNReal.continuous_ofReal.measurable.comp (hf_meas k)).aemeasurable]
      exact htsum_ne_top
    have hae_fin : ∀ᵐ ω ∂P, (∑' k : ℕ, ENNReal.ofReal (f k ω)) < ⊤ :=
      ae_lt_top (Measurable.tsum fun k ↦
        ENNReal.continuous_ofReal.measurable.comp (hf_meas k)) hlint_tsum_ne_top
    filter_upwards [hae_fin] with ω hω
    refine ⟨N, ?_⟩
    have hlim_enn : Tendsto (fun k ↦ ENNReal.ofReal (f k ω)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have hlim_real : Tendsto (fun k ↦ (ENNReal.ofReal (f k ω)).toReal) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enn
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h
    refine hlim_real.congr fun k ↦ ENNReal.toReal_ofReal (hf_nn k ω)
  exact ae_all_iff.mpr hae_each

end ExpectationAndAlmostSureVanishing

/-! ### Section 3: Quenched uniqueness and global Markov theorem -/

section MainTheorem

private def randomUnivDomEquiv (V S : Type*) [MeasurableSpace S] :
    (V → S) ≃ᵐ (↥(Set.univ : Set V) → S) where
  toFun := (Set.univ : Set V).domRestrict
  invFun := fun σU v ↦ σU ⟨v, trivial⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.1
  measurable_invFun :=
    measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (⟨v, trivial⟩ : ↥(Set.univ : Set V))

private lemma eq_of_isVolDLRCompatible_of_strong_uniqueness {V S : Type*} [MeasurableSpace S]
    {γ : Finset V → Kernel (V → S) (V → S)} (ω₀ : V → S)
    (hstrong : ∀ (Δ : Set V) (ω : V → S) {ν₁ ν₂ : Measure (↥Δ → S)},
      IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
      IsVolDLRCompatible (boundarySpecKernel γ Δ ω) ν₁ →
      IsVolDLRCompatible (boundarySpecKernel γ Δ ω) ν₂ → ν₁ = ν₂)
    {μ₁ μ₂ : Measure (V → S)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : IsVolDLRCompatible γ μ₁) (hμ₂ : IsVolDLRCompatible γ μ₂) :
    μ₁ = μ₂ := by
  let Φ : (V → S) ≃ᵐ (↥(Set.univ : Set V) → S) := randomUnivDomEquiv V S
  have hmap_dlr : ∀ (μ : Measure (V → S)), IsVolDLRCompatible γ μ →
      IsVolDLRCompatible (boundarySpecKernel γ Set.univ ω₀) (μ.map Φ) := by
    intro μ hμ_dlr
    rw [isVolDLRCompatible_iff]
    intro Λ g hg ⟨M₀, hM₀⟩
    let ΛV : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdlr := (isVolDLRCompatible_iff.mp hμ_dlr) ΛV (g ∘ Φ) (hg.comp Φ.measurable)
      ⟨M₀, fun σ ↦ hM₀ (Φ σ)⟩
    rw [integral_map_equiv Φ, integral_map_equiv Φ]
    refine hdlr.trans (integral_congr_ae (Eventually.of_forall fun σ ↦ ?_))
    have hsp_id : spliceSet Set.univ (Φ σ) ω₀ = σ := funext fun v ↦ by
      rw [spliceSet_of_mem _ _ (Set.mem_univ v)]; rfl
    have hker : boundarySpecKernel γ Set.univ ω₀ Λ (Φ σ) = (γ ΛV σ).map Φ := by
      rw [boundarySpecKernel_apply, hsp_id]; rfl
    dsimp only
    rw [hker, integral_map_equiv Φ]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    refine congrArg g (funext fun d ↦ ?_)
    change spliceConfig ΛV τ σ d.1 = spliceConfig Λ (Φ τ) (Φ σ) d
    by_cases hd : d ∈ Λ
    · have hdV : d.1 ∈ ΛV := Finset.mem_map.mpr ⟨d, hd, rfl⟩
      rw [spliceConfig_of_mem hd, spliceConfig_of_mem hdV]; rfl
    · have hdV : d.1 ∉ ΛV := fun hmem ↦ by
        obtain ⟨d', hd', heq⟩ := Finset.mem_map.mp hmem
        exact hd ((Subtype.ext heq) ▸ hd')
      rw [spliceConfig_of_notMem hd, spliceConfig_of_notMem hdV]; rfl
  have heq_map : μ₁.map Φ = μ₂.map Φ :=
    hstrong Set.univ ω₀
      ((Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).mpr inferInstance)
      ((Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).mpr inferInstance)
      (hmap_dlr μ₁ hμ₁) (hmap_dlr μ₂ hμ₂)
  exact Φ.map_measurableEquiv_injective heq_map

/-- **Quenched uniqueness and global Markov property for random interactions**:
on a countable vertex set `V` and standard Borel single-spin space `S`, let `H` be a locally finite
hypergraph with finite edges whose locally finite line graph `H.lineGraph` is `(g, a)`-tempered
with `Real.log n ≤ g n` for all `n ≥ 1`, and let `χ` be a reference probability measure on `S`.
Given random `cylinderEvents e.1`-measurable interaction potentials `φ ω e` bounded by
`a_bd e ω ≤ φ ω e σ ≤ b_bd e ω` such that the random oscillations `c e ω = b_bd e ω - a_bd e ω`
are measurable, i.i.d., and have finite exponential moments `E[exp (K * c e)] < ∞` for all `K > 0`,
there exists a deterministic threshold `K_* > 0` such that for every `0 ≤ K < K_*`, for `P`-almost
every disorder realization `ω`, the quenched pre-modification specification
`preModKernel H hH (expPotentialWeight K (φ ω)) χ` admits a unique DLR-compatible probability
measure `μ`, and `μ` satisfies the global cylinder Markov property `IsCylinderGlobalMarkov H μ`. -/
theorem ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random
    {Ω V S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Countable V] [MeasurableSpace S] [StandardBorelSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    [H.lineGraph.LocallyFinite]
    (χ : Measure S) [IsProbabilityMeasure χ]
    {g : ℕ → ℝ} {a : ℝ} (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hT : H.lineGraph.IsTempered g a)
    {φ : Ω → ↥E(H) → (V → S) → ℝ} {a_bd b_bd : ↥E(H) → Ω → ℝ}
    (hφ_meas : ∀ ω (e : ↥E(H)),
      Measurable[cylinderEvents (X := fun _ : V ↦ S) e.1, inferInstance] (φ ω e))
    (hφ_bd : ∀ ω (e : ↥E(H)) (σ : V → S), a_bd e ω ≤ φ ω e σ ∧ φ ω e σ ≤ b_bd e ω)
    (hc_meas : ∀ e : ↥E(H), Measurable (fun ω ↦ b_bd e ω - a_bd e ω))
    (hc_indep : iIndepFun (fun e ω ↦ b_bd e ω - a_bd e ω) P)
    (hc_ident : ∀ e₁ e₂ : ↥E(H),
      IdentDistrib (fun ω ↦ b_bd e₁ ω - a_bd e₁ ω) (fun ω ↦ b_bd e₂ ω - a_bd e₂ ω) P P)
    (hc_exp : ∀ K : ℝ, 0 < K → ∀ e : ↥E(H),
      Integrable (fun ω ↦ Real.exp (K * (b_bd e ω - a_bd e ω))) P) :
    ∃ K_star > 0, ∀ K : ℝ, 0 ≤ K → K < K_star →
      ∀ᵐ ω ∂P,
        ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
          IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K (φ ω)) χ) μ ∧
          IsCylinderGlobalMarkov H μ ∧
          ∀ μ' : Measure (V → S), IsProbabilityMeasure μ' →
            IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K (φ ω)) χ) μ' → μ' = μ := by
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure χ
  let ω₀ : V → S := fun _ ↦ s₀
  let c : ↥E(H) → Ω → ℝ := fun e ω ↦ b_bd e ω - a_bd e ω
  have hc_nn : ∀ e ω, 0 ≤ c e ω := fun e ω ↦ by
    have hbd := hφ_bd ω e ω₀
    dsimp only [c]
    linarith
  have hstep : ∀ (K : ℝ) (hK : 0 ≤ K) (ω : Ω),
      (∀ e₀ : ↥E(H), ∃ N : ℕ → ℕ,
        Tendsto (fun k ↦ pathOscWeightSum H (fun e ↦ K * c e ω) e₀ (N k)) atTop (𝓝 0)) →
      ∃ μ : Measure (V → S), IsProbabilityMeasure μ ∧
        IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K (φ ω)) χ) μ ∧
        IsCylinderGlobalMarkov H μ ∧
        ∀ μ' : Measure (V → S), IsProbabilityMeasure μ' →
          IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K (φ ω)) χ) μ' → μ' = μ := by
    intro K hK ω htend
    let hw : IsPreModWeights H (expPotentialWeight K (φ ω))
        (expPotentialBound K (fun e ↦ a_bd e ω)) (expPotentialBound K (fun e ↦ b_bd e ω)) :=
      isPreModWeights_expPotentialWeight hK (hφ_meas ω) (hφ_bd ω)
    have hosc_eq : (fun e : ↥E(H) ↦ preModLogOsc
        (expPotentialBound K (fun e ↦ a_bd e ω) e) (expPotentialBound K (fun e ↦ b_bd e ω) e)) =
        fun e ↦ K * c e ω := funext fun e ↦
      preModLogOsc_expPotentialBound K (fun e ↦ a_bd e ω) (fun e ↦ b_bd e ω) e
    have htend' : ∀ e₀ : ↥E(H), ∃ N : ℕ → ℕ,
        Tendsto (fun k ↦ pathOscWeightSum H
          (fun e ↦ preModLogOsc (expPotentialBound K (fun e ↦ a_bd e ω) e)
            (expPotentialBound K (fun e ↦ b_bd e ω) e)) e₀ (N k)) atTop (𝓝 0) := by
      simpa only [hosc_eq] using htend
    have hstrong : ∀ (Δ : Set V) (η : V → S) {ν₁ ν₂ : Measure (↥Δ → S)},
        IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        IsVolDLRCompatible (boundarySpecKernel
          (preModKernel H hH (expPotentialWeight K (φ ω)) χ) Δ η) ν₁ →
        IsVolDLRCompatible (boundarySpecKernel
          (preModKernel H hH (expPotentialWeight K (φ ω)) χ) Δ η) ν₂ → ν₁ = ν₂ := by
      intro Δ η ν₁ ν₂ _ _ h1 h2
      exact eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum
        hH hfin hw χ htend' Δ η h1 h2
    obtain ⟨μ, hμ_prob, hμ_dlr⟩ := exists_isVolDLRCompatible_preModKernel hH hfin hw χ
    have hmk : ∀ Λ, IsMarkovKernel (preModKernel H hH (expPotentialWeight K (φ ω)) χ Λ) :=
      fun Λ ↦ isMarkovKernel_preModKernel hH hw χ Λ
    have hgm : IsCylinderGlobalMarkov H μ :=
      isCylinderGlobalMarkov_of_strong_uniqueness
        (fun Λ _ _ heq ↦ preModKernel_map_domRestrict_eq_of_eqOn_vertexBoundary hH hw χ Λ heq)
        (fun Λ η ↦ preModKernel_map_spliceConfig_eq hH hw χ Λ η)
        (fun Δ η _ _ h1p h2p h1 h2 ↦ hstrong Δ η h1p h2p h1 h2) hμ_dlr
    refine ⟨μ, hμ_prob, hμ_dlr, hgm, fun μ' hμ'_prob hμ'_dlr ↦ ?_⟩
    exact eq_of_isVolDLRCompatible_of_strong_uniqueness ω₀ hstrong hμ'_dlr hμ_dlr
  by_cases hE : IsEmpty ↥E(H)
  · refine ⟨1, zero_lt_one, fun K hK _ ↦ Eventually.of_forall fun ω ↦
      hstep K hK ω fun e₀ ↦ hE.elim e₀⟩
  · rw [not_isEmpty_iff] at hE
    obtain ⟨e_ref⟩ := hE
    obtain ⟨K_star, hK_star_pos, hK_star⟩ :=
      exists_K_star_randomOscMGF (hc_meas e_ref) (hc_nn e_ref)
        (fun L hL ↦ hc_exp L hL e_ref) a
    refine ⟨K_star, hK_star_pos, fun K hK0 hKlt ↦ ?_⟩
    have hτ_all : ∀ e₀ : ↥E(H), Real.exp a * randomOscMGF P (c e₀) K < 1 := by
      intro e₀
      have hg_meas : Measurable (fun x : ℝ ↦ Real.exp (2 * K * x) - 1) :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)).sub measurable_const
      have hmgf_eq : randomOscMGF P (c e₀) K = randomOscMGF P (c e_ref) K :=
        ((hc_ident e₀ e_ref).comp hg_meas).integral_eq
      rw [hmgf_eq]
      exact hK_star K hK0 hKlt
    have hae := ae_tendsto_pathOscWeightSum_zero hfin hg hT hc_meas hc_nn hc_indep hc_ident hc_exp
      hK0 hτ_all
    filter_upwards [hae] with ω hω
    exact hstep K hK0 ω hω

end MainTheorem

/-! ### Section 4: Intended-domain joint non-vacuity witness -/

section Witness

private def witnessHubStep (s : ℕ) : ℕ := 2 ^ (2 ^ (s + 3))

private lemma one_le_witnessHubStep (s : ℕ) : 1 ≤ witnessHubStep s :=
  Nat.one_le_pow _ _ (by decide)

private noncomputable def witnessDegSeq (d : ℕ) : ℕ := by
  classical
  exact if h : ∃ s, d = hubDepths witnessHubStep s
    then 2 ^ (Classical.choose h + 2) else 2

private lemma witnessDegSeq_hub (s : ℕ) :
    witnessDegSeq (hubDepths witnessHubStep s) = 2 ^ (s + 2) := by
  classical
  have h : ∃ t, hubDepths witnessHubStep s = hubDepths witnessHubStep t :=
    ⟨s, rfl⟩
  have hc : Classical.choose h = s :=
    (strictMono_hubDepths one_le_witnessHubStep).injective
      (Classical.choose_spec h).symm
  simp only [witnessDegSeq, h, ↓reduceDIte, hc]

private lemma witnessDegSeq_not_hub {d : ℕ}
    (hd : d ∉ Set.range (hubDepths witnessHubStep)) :
    witnessDegSeq d = 2 := by
  classical
  have h : ¬ ∃ s, d = hubDepths witnessHubStep s := fun ⟨s, hs⟩ ↦ hd ⟨s, hs.symm⟩
  simp only [witnessDegSeq, h, ↓reduceDIte]

private lemma two_le_witnessDegSeq (d : ℕ) : 2 ≤ witnessDegSeq d := by
  classical
  by_cases h : ∃ s, d = hubDepths witnessHubStep s
  · simp only [witnessDegSeq, h, ↓reduceDIte]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ Classical.choose h + 2)
    omega
  · simp only [witnessDegSeq, h, ↓reduceDIte]; omega

private lemma hasSparseHubs_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (iso : G₁ ≃g G₂) {φ : ℕ → ℝ} {n₀ : ℕ}
    (hG₂ : G₂.HasSparseHubs φ n₀) : G₁.HasSparseHubs φ n₀ := by
  rw [SimpleGraph.hasSparseHubs_iff] at hG₂ ⊢
  intro x y hxy hmin p
  rw [← iso.degree_eq x, ← iso.degree_eq y] at hmin ⊢
  simpa [SimpleGraph.Walk.length_map] using
    hG₂ (iso x) (iso y) (iso.injective.ne hxy) hmin (p.map iso.toHom)

private lemma exists_isTempered_husimiHypergraph_witness :
    ∃ a : ℝ, (husimiHypergraph witnessDegSeq).lineGraph.IsTempered
      (fun n : ℕ ↦ Real.log n) a := by
  have hsparse_tree : (husimiTree witnessDegSeq).HasSparseHubs
      (fun k : ℕ ↦ (2 : ℝ) ^ k) 3 := by
    refine hasSparseHubs_husimiTree_repaired two_le_witnessDegSeq
      one_le_witnessHubStep (fun _ hd ↦ witnessDegSeq_not_hub hd) ?_ ?_
    · intro _ _ hle
      exact pow_le_pow_right₀ (by norm_num) hle
    · intro s
      rw [witnessDegSeq_hub (s + 1)]
      dsimp only [witnessHubStep]
      have hcast : ((2 ^ (2 ^ (s + 3)) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (s + 3)) := by norm_cast
      rw [hcast, show s + 1 + 2 = s + 3 by omega]
  have hsparse := hasSparseHubs_of_iso (husimiLineGraphEquiv two_le_witnessDegSeq)
    hsparse_tree
  have h2k : ∀ k : ℕ, 2 * k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have h2 : 2 ≤ 2 ^ k := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pos_of_ne_zero hk)
        calc 2 * (k + 1) = 2 * k + 2 := by ring
          _ ≤ 2 ^ k + 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
  have hsumm : Summable fun k : ℕ ↦ max ((2 ^ (k + 1) : ℕ) : ℝ) 0 / (2 : ℝ) ^ (2 ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_two).mul_left 2)
    rw [max_eq_left (Nat.cast_nonneg _)]
    have hpow_le : (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (2 ^ k) :=
      pow_le_pow_right₀ (by norm_num) (h2k k)
    calc (((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (2 ^ k)
        = (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 ^ k) := by norm_cast
      _ ≤ (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = 2 * (1 / 2 : ℝ) ^ k := by
          have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ', show 2 * k = k + k from two_mul k, pow_add, one_div, inv_pow]
          field_simp [hpos]
  have htemp_id := SimpleGraph.exists_isTempered_of_hasSparseHubs (g := fun n : ℕ ↦ (n : ℝ))
    (t := fun k : ℕ ↦ 2 ^ k) hsparse (fun _ _ h ↦ Nat.cast_le.mpr h)
    (fun _ _ h ↦ pow_le_pow_right₀ (by norm_num) h) (fun _ ↦ by positivity)
    (fun _ _ h ↦ Nat.pow_lt_pow_right (by norm_num) h) hsumm
  refine ⟨_, htemp_id.mono_fun fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    exact (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).trans
      (by linarith)

private lemma isHusimiNode_replicate_zero_witness :
    ∀ k : ℕ, IsHusimiNode witnessDegSeq (List.replicate k 0)
  | 0 => trivial
  | k + 1 => by
    refine ⟨isHusimiNode_replicate_zero_witness k, ?_⟩
    cases k with
    | zero =>
      have h2 := two_le_witnessDegSeq 0
      simp only [List.replicate_zero, husimiChildCount_nil]
      omega
    | succ k' =>
      have h2 := two_le_witnessDegSeq (k' + 1)
      simp only [List.replicate_succ, husimiChildCount_cons, List.length_replicate]
      omega

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [ENNReal.add_halves]

/-- **Intended-domain joint non-vacuity witness for quenched uniqueness and global Markov**:
there exists an infinite locally finite hypergraph `H` on a countable vertex set with finite edges
and an unbounded-degree `(Real.log, a)`-tempered locally finite line graph, a non-degenerate
product probability space `(Ω, P)` (`Measure.infinitePi` of fair Bernoulli(1/2) laws over `↥E(H)`),
a fair Bernoulli reference measure `χ` on `Bool`, and random `cylinderEvents e.1`-measurable
many-body interaction potentials `φ ω e` with genuinely random (non-constant) i.i.d. oscillation
bounds `c e ω ∈ {0, 1}` satisfying all hypotheses and the conclusion of
`ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random` simultaneously. -/
theorem exists_nontrivial_random_interactions_witness :
    ∃ (V Ω : Type) (_ : Countable V) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (χ : Measure Bool) (_ : IsProbabilityMeasure χ)
      (H : Hypergraph V) (hH : H.IsLocallyFinite) (_ : ∀ e ∈ E(H), e.Finite)
      (_ : H.lineGraph.LocallyFinite) (a : ℝ)
      (φ : Ω → ↥E(H) → (V → Bool) → ℝ) (a_bd b_bd : ↥E(H) → Ω → ℝ),
      Infinite V ∧
      (∀ d : ℕ, ∃ e : ↥E(H), d ≤ H.lineGraph.degree e) ∧
      H.lineGraph.IsTempered (fun n : ℕ ↦ Real.log n) a ∧
      (∀ e : ↥E(H), 0 < P {ω | b_bd e ω - a_bd e ω = 0} ∧
        0 < P {ω | b_bd e ω - a_bd e ω = 1}) ∧
      (∀ ω (e : ↥E(H)),
        Measurable[cylinderEvents (X := fun _ : V ↦ Bool) e.1, inferInstance] (φ ω e)) ∧
      (∀ ω (e : ↥E(H)) (σ : V → Bool), a_bd e ω ≤ φ ω e σ ∧ φ ω e σ ≤ b_bd e ω) ∧
      (∀ e : ↥E(H), Measurable (fun ω ↦ b_bd e ω - a_bd e ω)) ∧
      iIndepFun (fun e ω ↦ b_bd e ω - a_bd e ω) P ∧
      (∀ e₁ e₂ : ↥E(H),
        IdentDistrib (fun ω ↦ b_bd e₁ ω - a_bd e₁ ω) (fun ω ↦ b_bd e₂ ω - a_bd e₂ ω) P P) ∧
      (∀ K : ℝ, 0 < K → ∀ e : ↥E(H),
        Integrable (fun ω ↦ Real.exp (K * (b_bd e ω - a_bd e ω))) P) ∧
      (∃ K_star > 0, ∀ K : ℝ, 0 ≤ K → K < K_star →
        ∀ᵐ ω ∂P,
          ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧
            IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K (φ ω)) χ) μ ∧
            IsCylinderGlobalMarkov H μ ∧
            ∀ μ' : Measure (V → Bool), IsProbabilityMeasure μ' →
              IsVolDLRCompatible (preModKernel H hH (expPotentialWeight K (φ ω)) χ) μ' →
                μ' = μ) := by
  classical
  let V := HusimiVertex witnessDegSeq
  let H : Hypergraph V := husimiHypergraph witnessDegSeq
  have hH : H.IsLocallyFinite := isLocallyFinite_husimiHypergraph witnessDegSeq
  have hfin : ∀ e ∈ E(H), e.Finite := hasFiniteEdges_husimiHypergraph witnessDegSeq
  have hV_cnt : Countable V := inferInstance
  have hV_inf : Infinite V := by
    refine Infinite.of_injective (fun k : ℕ ↦
      (⟨⟨List.replicate (k + 1) 0, isHusimiNode_replicate_zero_witness (k + 1)⟩,
        by simp⟩ : V)) fun k₁ k₂ heq ↦ ?_
    have hlen := congrArg (fun v : V ↦ v.1.1.length) heq
    simp only [List.length_replicate, Nat.add_right_cancel_iff] at hlen
    exact hlen
  have hdeg_unbdd : ∀ d : ℕ, ∃ e : ↥E(husimiHypergraph witnessDegSeq),
      d ≤ (husimiHypergraph witnessDegSeq).lineGraph.degree e := by
    intro d
    let u : HusimiNode witnessDegSeq :=
      ⟨List.replicate (hubDepths witnessHubStep d) 0,
        isHusimiNode_replicate_zero_witness (hubDepths witnessHubStep d)⟩
    refine ⟨⟨husimiHyperedge witnessDegSeq u, ⟨u, rfl⟩⟩, ?_⟩
    rw [lineGraph_degree_husimiHypergraph two_le_witnessDegSeq u]
    have hlen : u.1.length = hubDepths witnessHubStep d := List.length_replicate
    rw [hlen, witnessDegSeq_hub d]
    have hlt := Nat.lt_two_pow_self (n := d + 2)
    omega
  obtain ⟨a, hT⟩ := exists_isTempered_husimiHypergraph_witness
  have hbool_prob : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let Ω := ↥E(H) → Bool
  let P : Measure Ω := Measure.infinitePi fun _ : ↥E(H) ↦ fairBoolMeasure
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let b2r : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hb2r_meas : Measurable b2r := measurable_of_countable b2r
  have hb2r_01 : ∀ b : Bool, 0 ≤ b2r b ∧ b2r b ≤ 1 := fun b ↦ by cases b <;> simp [b2r]
  let φ : Ω → ↥E(H) → (V → Bool) → ℝ := fun ω e σ ↦
    b2r (ω e) * ∏ v ∈ H.edgeVertexFinset hfin e, b2r (σ v)
  let a_bd : ↥E(H) → Ω → ℝ := fun _ _ ↦ 0
  let b_bd : ↥E(H) → Ω → ℝ := fun e ω ↦ b2r (ω e)
  have hc_eq : ∀ e : ↥E(H), (fun ω : Ω ↦ b_bd e ω - a_bd e ω) = fun ω ↦ b2r (ω e) :=
    fun e ↦ funext fun ω ↦ by simp [a_bd, b_bd]
  have hpos_prob : ∀ e : ↥E(H),
      0 < P {ω | b_bd e ω - a_bd e ω = 0} ∧ 0 < P {ω | b_bd e ω - a_bd e ω = 1} := by
    intro e
    have heval : P.map (fun ω : Ω ↦ ω e) = fairBoolMeasure :=
      Measure.infinitePi_map_eval (fun _ : ↥E(H) ↦ fairBoolMeasure) e
    have hpre0 : {ω : Ω | b_bd e ω - a_bd e ω = 0} = (fun ω : Ω ↦ ω e) ⁻¹' {false} := by
      ext ω
      cases hωe : ω e <;> simp [a_bd, b_bd, b2r, hωe]
    have hpre1 : {ω : Ω | b_bd e ω - a_bd e ω = 1} = (fun ω : Ω ↦ ω e) ⁻¹' {true} := by
      ext ω
      cases hωe : ω e <;> simp [a_bd, b_bd, b2r, hωe]
    rw [hpre0, hpre1, ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton false),
      ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true), heval]
    have hfalse : fairBoolMeasure {false} = (1 / 2 : ℝ≥0∞) := by simp [fairBoolMeasure]
    have htrue : fairBoolMeasure {true} = (1 / 2 : ℝ≥0∞) := by simp [fairBoolMeasure]
    rw [hfalse, htrue]
    have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
    exact ⟨hhalf_pos, hhalf_pos⟩
  have hφ_meas : ∀ ω (e : ↥E(H)),
      Measurable[cylinderEvents (X := fun _ : V ↦ Bool) e.1, inferInstance] (φ ω e) := by
    intro ω e
    refine measurable_const.mul (Finset.measurable_prod _ fun v hv ↦ ?_)
    exact hb2r_meas.comp (measurable_cylinderEvent_apply (H.mem_edgeVertexFinset_iff.mp hv))
  have hφ_bd : ∀ ω (e : ↥E(H)) (σ : V → Bool),
      a_bd e ω ≤ φ ω e σ ∧ φ ω e σ ≤ b_bd e ω := by
    intro ω e σ
    have hprod_nn : 0 ≤ ∏ v ∈ H.edgeVertexFinset hfin e, b2r (σ v) :=
      Finset.prod_nonneg fun v _ ↦ (hb2r_01 (σ v)).1
    have hprod_le1 : ∏ v ∈ H.edgeVertexFinset hfin e, b2r (σ v) ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (s := H.edgeVertexFinset hfin e) (g := fun _ ↦ (1 : ℝ))
        (fun v _ ↦ (hb2r_01 (σ v)).1) (fun v _ ↦ (hb2r_01 (σ v)).2)
    refine ⟨mul_nonneg (hb2r_01 (ω e)).1 hprod_nn, ?_⟩
    exact mul_le_of_le_one_right (hb2r_01 (ω e)).1 hprod_le1
  have hc_meas : ∀ e : ↥E(H), Measurable (fun ω ↦ b_bd e ω - a_bd e ω) := fun e ↦ by
    rw [hc_eq e]
    exact hb2r_meas.comp (measurable_pi_apply e)
  have hc_indep : iIndepFun (fun e ω ↦ b_bd e ω - a_bd e ω) P := by
    have hfun : (fun (e : ↥E(H)) (ω : Ω) ↦ b_bd e ω - a_bd e ω) =
        fun e ω ↦ b2r (ω e) := funext fun e ↦ hc_eq e
    rw [hfun]
    exact iIndepFun_infinitePi (P := fun _ : ↥E(H) ↦ fairBoolMeasure)
      (X := fun _ ↦ b2r) (fun _ ↦ hb2r_meas)
  have hc_ident : ∀ e₁ e₂ : ↥E(H),
      IdentDistrib (fun ω ↦ b_bd e₁ ω - a_bd e₁ ω) (fun ω ↦ b_bd e₂ ω - a_bd e₂ ω) P P := by
    intro e₁ e₂
    rw [hc_eq e₁, hc_eq e₂]
    refine ⟨(hb2r_meas.comp (measurable_pi_apply e₁)).aemeasurable,
      (hb2r_meas.comp (measurable_pi_apply e₂)).aemeasurable, ?_⟩
    have h1 : P.map (fun ω : Ω ↦ b2r (ω e₁)) = fairBoolMeasure.map b2r := by
      change P.map (b2r ∘ fun ω : Ω ↦ ω e₁) = _
      rw [← Measure.map_map hb2r_meas (measurable_pi_apply e₁),
        Measure.infinitePi_map_eval (fun _ : ↥E(H) ↦ fairBoolMeasure) e₁]
    have h2 : P.map (fun ω : Ω ↦ b2r (ω e₂)) = fairBoolMeasure.map b2r := by
      change P.map (b2r ∘ fun ω : Ω ↦ ω e₂) = _
      rw [← Measure.map_map hb2r_meas (measurable_pi_apply e₂),
        Measure.infinitePi_map_eval (fun _ : ↥E(H) ↦ fairBoolMeasure) e₂]
    rw [h1, h2]
  have hc_exp : ∀ K : ℝ, 0 < K → ∀ e : ↥E(H),
      Integrable (fun ω ↦ Real.exp (K * (b_bd e ω - a_bd e ω))) P := by
    intro K hK e
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hc_meas e))).aestronglyMeasurable)
      (Real.exp K) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hle1 : b_bd e ω - a_bd e ω ≤ 1 := by
      cases hωe : ω e <;> simp [a_bd, b_bd, b2r, hωe]
    nlinarith
  have hconcl := ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random
    (H := husimiHypergraph witnessDegSeq) hH hfin fairBoolMeasure
    (fun _ _ ↦ le_rfl) hT hφ_meas hφ_bd hc_meas hc_indep hc_ident hc_exp
  exact ⟨V, Ω, hV_cnt, inferInstance, P, hP_prob, fairBoolMeasure, hbool_prob, H, hH, hfin,
    instLocallyFiniteLineGraphHusimiHypergraph witnessDegSeq, a, φ, a_bd, b_bd,
    hV_inf, hdeg_unbdd, hT, hpos_prob, hφ_meas, hφ_bd, hc_meas, hc_indep, hc_ident, hc_exp,
    hconcl⟩

end Witness

end Papers.arxiv_2304_11369
