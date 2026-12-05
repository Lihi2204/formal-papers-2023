module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14176.GraphicalModel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kolmogorov Forward Equation and First-Moment Random Walk Duality

Establishes the Dynkin and Kolmogorov forward differential and integral equations for continuous
observables of the graphical averaging process $\mathrm{Avg}(\mathbb{T}^d_N)$, and proves the
first-moment duality $\mathbb{E}[\eta_t^\xi(x)] = \pi_t^\xi(x)$ identifying the annealed mean
with the continuous-time lazy simple random walk heat flow on $\mathbb{T}^d_N$.

## Main declarations

* `Papers.«arxiv-2311.14176».matrixAvgGenerator`: matrix-level averaging generator on
  `Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ`.
* `Papers.«arxiv-2311.14176».hasDerivWithinAt_integral_etaTransition`,
  `Papers.«arxiv-2311.14176».hasDerivWithinAt_integral_etaProcess`: Kolmogorov forward equations
  on $[0, \infty)$.
* `Papers.«arxiv-2311.14176».avgGenerator_eval`: action of $\mathcal{L}$ on linear coordinate
  evaluations equals `jumpGenerator (torusSrwRate d N)`.
* `Papers.«arxiv-2311.14176».integral_etaProcess_eq_vecMul_heatKernelMatrix`,
  `Papers.«arxiv-2311.14176».integral_etaKernel_eq_heatKernelMatrix`: annealed mean identity
  $\mathbb{E}[\eta_t^\xi] = \pi_t^\xi$.

## Source correspondence

* `main.tex` (`arXiv:2311.14176`), Section 1.3 (`eq:generator-RW`,
  `eq:mean`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Bornology MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-- Discrete measurable space on `ZMod N`. -/
local instance instMeasurableSpaceZModKD (N : ℕ) : MeasurableSpace (ZMod N) := ⊤

/-- Discrete measurable-singleton structure on `ZMod N`. -/
local instance instDiscreteMeasurableSpaceZModKD (N : ℕ) : DiscreteMeasurableSpace (ZMod N) :=
  ⟨fun _ ↦ trivial⟩

private def avgEnvMarginalKD (d N : ℕ) [NeZero N] (e : Sym2 (Fin d → ZMod N)) :
    Measure (PointConfig ℝ) :=
  if e ∈ (discreteTorusGraph d N).edgeFinset then poissonConfigMeasure 1 (volume : Measure ℝ)
  else Measure.dirac PointConfig.empty

private instance instIsProbabilityMeasureAvgEnvMarginalKD (d N : ℕ) [NeZero N]
    (e : Sym2 (Fin d → ZMod N)) : IsProbabilityMeasure (avgEnvMarginalKD d N e) := by
  unfold avgEnvMarginalKD; split_ifs <;> infer_instance

/-! ### 3. Kolmogorov Forward Equation, First-Moment Duality, and $L^2$ Dissipation -/
/-- Matrix-level infinitesimal generator of $\mathrm{Avg}(\mathbb{T}^d_N)$ on matrix observables. -/
def matrixAvgGenerator (d N : ℕ) [NeZero N] (F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ)
    (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) : ℝ :=
  ∑ e ∈ (discreteTorusGraph d N).edgeFinset, (F (M * sym2EdgeAvgMatrix e) - F M)
/-- Definitional expansion of `matrixAvgGenerator`. -/
theorem matrixAvgGenerator_def (d N : ℕ) [NeZero N]
    (F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ)
    (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) : matrixAvgGenerator d N F M =
      ∑ e ∈ (discreteTorusGraph d N).edgeFinset, (F (M * sym2EdgeAvgMatrix e) - F M) := by rfl
/-- Compatibility of `matrixAvgGenerator` with `avgGenerator` along `M ↦ f (ξ ᵥ* M)`. -/
theorem matrixAvgGenerator_vecMul (d N : ℕ) [NeZero N]
    (f : ((Fin d → ZMod N) → ℝ) → ℝ) (ξ : (Fin d → ZMod N) → ℝ)
    (M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) :
    matrixAvgGenerator d N (fun A ↦ f (ξ ᵥ* A)) M = avgGenerator d N f (ξ ᵥ* M) := by
  rw [matrixAvgGenerator_def, avgGenerator_eq_sum_edgeFinset]; simp_rw [Matrix.vecMul_vecMul]
private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integrable_and_integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧ ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨his, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s); simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add his, (integral_add hfa his).trans (by rw [hsum])⟩
private def clampUnitMatrix {V : Type*} (M : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ max 0 (min 1 (M x y))
private lemma continuous_clampUnitMatrix {V : Type*} : Continuous (clampUnitMatrix (V := V)) :=
  continuous_pi fun x ↦ continuous_pi fun y ↦ by
    simp only [clampUnitMatrix, Matrix.of_apply]; fun_prop
private lemma clampUnitMatrix_of_isStochasticMatrix {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) : clampUnitMatrix M = M := by
  ext x y; have hle1 : M x y ≤ 1 := (hM.row_sum x) ▸
    Finset.single_le_sum (fun z _ ↦ hM.nonneg x z) (Finset.mem_univ y)
  simp [clampUnitMatrix, min_eq_right hle1, max_eq_right (hM.nonneg x y)]
private lemma exists_global_bound_comp_clampUnitMatrix {d N : ℕ}
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M, ‖F (clampUnitMatrix M)‖ ≤ B := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d → ZMod N ↦
      Set.univ.pi fun _ : Fin d → ZMod N ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun M ↦ (hC (clampUnitMatrix M) ?_).trans (le_max_left C 0)⟩
  intro x _ y _; simp only [clampUnitMatrix, Matrix.of_apply, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
/-- Every continuous observable of `etaTransition d N s t` is integrable under `avgEnvLaw d N`. -/
theorem integrable_comp_etaTransition (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) (s t : ℝ) :
    Integrable (fun ω ↦ F (etaTransition d N s t ω)) (avgEnvLaw d N) := by
  obtain ⟨B, _, hB⟩ := exists_global_bound_comp_clampUnitMatrix (d := d) (N := N) hF
  refine Integrable.of_bound
    (hF.measurable.comp (measurable_etaTransition d N s t)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [clampUnitMatrix_of_isStochasticMatrix (isStochasticMatrix_etaTransition d N s t ω)]
    using hB (etaTransition d N s t ω)
private lemma continuous_matrixAvgGenerator (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) :
    Continuous (matrixAvgGenerator d N F) :=
  continuous_sum_finset _ _ fun _ _ ↦ Continuous.sub
    (hF.comp (continuous_pi fun x ↦ continuous_pi fun y ↦ by
      simp only [Matrix.mul_apply]; fun_prop)) hF
private lemma poissonConfigMeasure_ncard_Ioc_eq {s t : ℝ} (hst : s ≤ t) (k : ℕ) :
    poissonConfigMeasure 1 (volume : Measure ℝ) {γ | (γ.pts ∩ Set.Ioc s t).ncard = k} =
      ENNReal.ofReal (Real.exp (-(t - s)) * (t - s) ^ k / (Nat.factorial k : ℝ)) := by
  have hvol : ((1 : ℝ≥0) • (volume : Measure ℝ)) (Set.Ioc s t) = ENNReal.ofReal (t - s) := by
    simp [Real.volume_Ioc]
  have hlaw := (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1
    (volume : Measure ℝ)).hasLaw_natFloor measurableSet_Ioc (hvol ▸ ENNReal.ofReal_lt_top)
  have hcnt : (fun γ : PointConfig ℝ ↦ ⌊(γ.toMeasure (Set.Ioc s t)).toNNReal⌋₊) =
      fun γ ↦ (γ.pts ∩ Set.Ioc s t).ncard := funext fun γ ↦ by
    rw [PointConfig.toMeasure_apply _ measurableSet_Ioc,
      ← (γ.finite_inter (Metric.isBounded_Ioc s t)).cast_ncard_eq]; simp
  have hmap := hlaw.map_eq
  rw [hcnt, show (((1 : ℝ≥0) • (volume : Measure ℝ)) (Set.Ioc s t)).toNNReal = (t - s).toNNReal by
    rw [hvol]; rfl] at hmap
  have hm_cnt : Measurable fun γ : PointConfig ℝ ↦ (γ.pts ∩ Set.Ioc s t).ncard :=
    measurable_ncard_inter_of_isBounded (Metric.isBounded_Ioc s t) measurableSet_Ioc
  rw [show {γ : PointConfig ℝ | (γ.pts ∩ Set.Ioc s t).ncard = k} =
      (fun γ : PointConfig ℝ ↦ (γ.pts ∩ Set.Ioc s t).ncard) ⁻¹' {k} from rfl,
    ← Measure.map_apply hm_cnt (measurableSet_singleton k), hmap,
    poissonMeasure_singleton, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
private def avgJumpCountSet (d N : ℕ) [NeZero N] (s t : ℝ)
    (k : Sym2 (Fin d → ZMod N) → ℕ) : Set (AvgEnv d N) :=
  Set.univ.pi fun e ↦ if e ∈ (discreteTorusGraph d N).edgeFinset then
    {γ | (γ.pts ∩ Set.Ioc s t).ncard = k e} else Set.univ
private lemma measurableSet_avgJumpCountSet (d N : ℕ) [NeZero N] (s t : ℝ)
    (k : Sym2 (Fin d → ZMod N) → ℕ) : MeasurableSet (avgJumpCountSet d N s t k) := by
  refine MeasurableSet.univ_pi fun e ↦ ?_; split_ifs
  · exact (measurable_ncard_inter_of_isBounded (Metric.isBounded_Ioc s t) measurableSet_Ioc)
      (measurableSet_singleton (k e))
  · exact MeasurableSet.univ
private lemma ncard_of_mem_avgJumpCountSet {d N : ℕ} [NeZero N] {s t : ℝ}
    {k : Sym2 (Fin d → ZMod N) → ℕ} {e : Sym2 (Fin d → ZMod N)}
    (he : e ∈ (discreteTorusGraph d N).edgeFinset) {ω : AvgEnv d N}
    (hω : ω ∈ avgJumpCountSet d N s t k) : ((ω e).pts ∩ Set.Ioc s t).ncard = k e := by
  have hm := hω e trivial; simp only [he, ↓reduceIte] at hm; exact hm
private lemma measureReal_avgJumpCountSet (d N : ℕ) [NeZero N] {s t : ℝ} (hst : s ≤ t)
    (k : Sym2 (Fin d → ZMod N) → ℕ) : (avgEnvLaw d N).real (avgJumpCountSet d N s t k) =
      ∏ e ∈ (discreteTorusGraph d N).edgeFinset,
        (Real.exp (-(t - s)) * (t - s) ^ k e / (Nat.factorial (k e) : ℝ)) := by
  have hnn : ∀ e, 0 ≤ Real.exp (-(t - s)) * (t - s) ^ k e / (Nat.factorial (k e) : ℝ) := fun _ ↦
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (sub_nonneg.mpr hst) _))
      (Nat.cast_nonneg _)
  have hmeas : avgEnvLaw d N (avgJumpCountSet d N s t k) = ENNReal.ofReal
      (∏ e ∈ (discreteTorusGraph d N).edgeFinset,
        (Real.exp (-(t - s)) * (t - s) ^ k e / (Nat.factorial (k e) : ℝ))) := by
    have hlaw_eq : avgEnvLaw d N = Measure.pi (avgEnvMarginalKD d N) := by
      rw [avgEnvLaw_def]; rfl
    rw [hlaw_eq, avgJumpCountSet, Measure.pi_pi]
    have hterm : ∀ e : Sym2 (Fin d → ZMod N),
        avgEnvMarginalKD d N e (if e ∈ (discreteTorusGraph d N).edgeFinset then
          {γ | (γ.pts ∩ Set.Ioc s t).ncard = k e} else Set.univ) =
        if e ∈ (discreteTorusGraph d N).edgeFinset then ENNReal.ofReal
          (Real.exp (-(t - s)) * (t - s) ^ k e / (Nat.factorial (k e) : ℝ)) else 1 := fun e ↦ by
      unfold avgEnvMarginalKD; split_ifs
      · exact poissonConfigMeasure_ncard_Ioc_eq hst (k e)
      · exact measure_univ
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_univ_mem]
    exact (ENNReal.ofReal_prod_of_nonneg fun e _ ↦ hnn e).symm
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ hnn e)]
private lemma etaTransition_eq_one_of_mem_zeroJump (d N : ℕ) [NeZero N] {s t : ℝ}
    {ω : AvgEnv d N} (hω : ω ∈ avgJumpCountSet d N s t 0) : etaTransition d N s t ω = 1 :=
  etaTransition_eq_one_of_forall_ncard_eq_zero d N fun _ he ↦
    ncard_of_mem_avgJumpCountSet he hω
private lemma measureReal_zeroJump (d N : ℕ) [NeZero N] {s t : ℝ} (hst : s ≤ t) :
    (avgEnvLaw d N).real (avgJumpCountSet d N s t 0) =
      Real.exp (-((discreteTorusGraph d N).edgeFinset.card : ℝ) * (t - s)) := by
  rw [measureReal_avgJumpCountSet d N hst 0]
  simp only [Pi.zero_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    Finset.prod_const, ← Real.exp_nat_mul]
  congr 1; ring
/-- Continuity of `t ↦ ∫ ω, F (etaTransition d N 0 t ω) ∂avgEnvLaw d N` on `[0, ∞)`. -/
theorem continuousOn_integral_etaTransition (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) :
    ContinuousOn (fun t ↦ ∫ ω, F (etaTransition d N 0 t ω) ∂avgEnvLaw d N) (Set.Ici 0) := by
  obtain ⟨B, _, hB⟩ := exists_global_bound_comp_clampUnitMatrix (d := d) (N := N) hF
  have hFb : ∀ s t ω, ‖F (etaTransition d N s t ω)‖ ≤ B := fun s t ω ↦ by
    simpa only [clampUnitMatrix_of_isStochasticMatrix (isStochasticMatrix_etaTransition d N s t ω)]
      using hB (etaTransition d N s t ω)
  have hlip_le : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ‖(∫ ω, F (etaTransition d N 0 t ω) ∂avgEnvLaw d N) -
        ∫ ω, F (etaTransition d N 0 s ω) ∂avgEnvLaw d N‖ ≤
      2 * B * (1 - Real.exp (-((discreteTorusGraph d N).edgeFinset.card : ℝ) * (t - s))) := by
    intro s t hs hst; rw [← integral_sub (integrable_comp_etaTransition d N hF 0 t)
      (integrable_comp_etaTransition d N hF 0 s)]
    have hAm := measurableSet_avgJumpCountSet d N s t 0; have hint_diff : Integrable
        (fun ω ↦ F (etaTransition d N 0 t ω) - F (etaTransition d N 0 s ω)) (avgEnvLaw d N) :=
      (integrable_comp_etaTransition d N hF 0 t).sub (integrable_comp_etaTransition d N hF 0 s)
    rw [← integral_add_compl hAm hint_diff,
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
        rw [etaTransition_mul_etaTransition d N hs hst ω,
          etaTransition_eq_one_of_mem_zeroJump d N hω, mul_one, sub_self], zero_add]
    exact (norm_setIntegral_le_of_norm_le_const (C := 2 * B) (measure_lt_top (avgEnvLaw d N) _)
      fun ω _ ↦ (norm_sub_le _ _).trans (by linarith [hFb 0 t ω, hFb 0 s ω])).trans_eq
      (by rw [probReal_compl_eq_one_sub hAm, measureReal_zeroJump d N hst])
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let E : ℝ := (discreteTorusGraph d N).edgeFinset.card
  have hcont_bound : Continuous fun u : ℝ ↦ 2 * B * (1 - Real.exp (-E * |u - t₀|)) := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hcont_bound.continuousAt) ε hε
  refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
  have hub : ‖(∫ ω, F (etaTransition d N 0 u ω) ∂avgEnvLaw d N) -
      ∫ ω, F (etaTransition d N 0 t₀ ω) ∂avgEnvLaw d N‖ ≤
      2 * B * (1 - Real.exp (-E * |u - t₀|)) := by
    rcases le_total t₀ u with hle | hle
    · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hlip_le ht₀ hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hlip_le hu hle
  have hlt := hclose hdist
  simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, Real.dist_0_eq_abs] at hlt
  exact lt_of_le_of_lt hub ((le_abs_self _).trans_lt hlt)
private lemma etaTransition_eq_of_mem_singleJump (d N : ℕ) [NeZero N] {h : ℝ}
    {e₀ : Sym2 (Fin d → ZMod N)} (he₀ : e₀ ∈ (discreteTorusGraph d N).edgeFinset)
    {ω : AvgEnv d N} (hω : ω ∈ avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))) :
    etaTransition d N 0 h ω = sym2EdgeAvgMatrix e₀ :=
  etaTransition_eq_of_single_edge_ncard_eq_one d N he₀
    (by simpa using ncard_of_mem_avgJumpCountSet he₀ hω)
    (fun e he hne ↦ by
      have hnc := ncard_of_mem_avgJumpCountSet he hω
      simpa [Pi.single_eq_of_ne hne] using hnc)
private lemma measureReal_singleJump (d N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    {e₀ : Sym2 (Fin d → ZMod N)} (he₀ : e₀ ∈ (discreteTorusGraph d N).edgeFinset) :
    (avgEnvLaw d N).real (avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))) =
      h * Real.exp (-((discreteTorusGraph d N).edgeFinset.card : ℝ) * h) := by
  let E := (discreteTorusGraph d N).edgeFinset; let k : Sym2 (Fin d → ZMod N) → ℕ := Pi.single e₀ 1
  rw [measureReal_avgJumpCountSet d N hh k, ← Finset.mul_prod_erase E _ he₀]
  have hrest : ∏ e ∈ E.erase e₀, (Real.exp (-(h - 0)) * (h - 0) ^ k e /
      (Nat.factorial (k e) : ℝ)) = Real.exp (-((E.erase e₀).card : ℝ) * h) := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ Real.exp (-h))
        (fun e he ↦ by simp [k, Finset.ne_of_mem_erase he]),
      Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  have hc : ((E.erase e₀).card : ℝ) + 1 = (E.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one he₀
  rw [hrest]; simp only [k, Pi.single_eq_same, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    sub_zero]
  rw [show Real.exp (-h) * h * Real.exp (-((E.erase e₀).card : ℝ) * h) =
    h * (Real.exp (-h) * Real.exp (-((E.erase e₀).card : ℝ) * h)) by ring, ← Real.exp_add]
  congr 2; linear_combination -hc * h
private lemma integral_etaTransition_sub_eq_nested (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : ∀ M, ‖F (clampUnitMatrix M)‖ ≤ B) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    let μ := avgEnvLaw d N
    let φ : AvgEnv d N → ℝ := fun ω' ↦
      ∫ ω, (F (etaTransition d N 0 t ω * etaTransition d N 0 (u - t) ω') -
        F (etaTransition d N 0 t ω)) ∂μ
    Integrable φ μ ∧ (∀ ω', ‖φ ω'‖ ≤ 2 * B) ∧
      (∫ ω, F (etaTransition d N 0 u ω) ∂μ) - (∫ ω, F (etaTransition d N 0 t ω) ∂μ) =
        ∫ ω', φ ω' ∂μ := by
  let _ : SecondCountableTopology (Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) :=
    inferInstanceAs (SecondCountableTopology ((Fin d → ZMod N) → (Fin d → ZMod N) → ℝ))
  let μ := avgEnvLaw d N; let F' := F ∘ clampUnitMatrix
  have hF' : Continuous F' := hF.comp continuous_clampUnitMatrix
  let G : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ×
      Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ := fun p ↦ F' (p.1 * p.2) - F' p.1
  have hG_cont : Continuous G := Continuous.sub
    (hF'.comp (continuous_pi fun x ↦ continuous_pi fun y ↦ by
      simp only [Matrix.mul_apply]; fun_prop)) (hF'.comp continuous_fst)
  have hG_bound : ∀ p, ‖G p‖ ≤ 2 * B := fun p ↦ (norm_sub_le _ _).trans
    (by dsimp only [F', Function.comp_apply]; linarith [hB (p.1 * p.2), hB p.1])
  have hmU := measurable_etaTransition d N 0 t; have hmV := measurable_etaTransition d N t u
  have hmW := measurable_etaTransition d N 0 (u - t)
  let H : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ :=
    fun M₂ ↦ ∫ ω, G (etaTransition d N 0 t ω, M₂) ∂μ
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun M₂ ↦
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * B)
      (Filter.Eventually.of_forall fun _ ↦
        (hG_cont.measurable.comp (hmU.prodMk measurable_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ hG_bound _)
      (integrable_const _) (Filter.Eventually.of_forall fun _ ↦
        (hG_cont.comp (continuous_const.prodMk continuous_id)).continuousAt)
  have hH_bound : ∀ M₂, ‖H M₂‖ ≤ 2 * B := fun M₂ ↦ (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (2 * B)) (Filter.Eventually.of_forall fun _ ↦ hG_bound _)).trans (by simp)
  have hφ_eq : (fun ω' ↦ ∫ ω, (F (etaTransition d N 0 t ω * etaTransition d N 0 (u - t) ω') -
      F (etaTransition d N 0 t ω)) ∂μ) = H ∘ etaTransition d N 0 (u - t) := funext fun ω' ↦
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simp only [G, F', Function.comp_apply,
        clampUnitMatrix_of_isStochasticMatrix ((isStochasticMatrix_etaTransition d N 0 t ω).mul
          (isStochasticMatrix_etaTransition d N 0 (u - t) ω')),
        clampUnitMatrix_of_isStochasticMatrix (isStochasticMatrix_etaTransition d N 0 t ω)])
  refine ⟨hφ_eq ▸ Integrable.of_bound (hH_cont.measurable.comp hmW).aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun _ ↦ hH_bound _), fun ω' ↦ ?_, ?_⟩
  · have hpt := congrFun hφ_eq ω'; dsimp only [Function.comp_apply] at hpt ⊢
    rw [hpt]; exact hH_bound _
  · rw [← integral_sub (integrable_comp_etaTransition d N hF 0 u)
      (integrable_comp_etaTransition d N hF 0 t)]
    have heq1 : (fun ω ↦ F (etaTransition d N 0 u ω) - F (etaTransition d N 0 t ω)) =
        fun ω ↦ G (etaTransition d N 0 t ω, etaTransition d N t u ω) := funext fun ω ↦ by
      simp only [G, F', Function.comp_apply, ← etaTransition_mul_etaTransition d N ht htu ω,
        clampUnitMatrix_of_isStochasticMatrix (isStochasticMatrix_etaTransition d N 0 u ω),
        clampUnitMatrix_of_isStochasticMatrix (isStochasticMatrix_etaTransition d N 0 t ω)]
    have hmap_prod : μ.map (fun ω ↦ (etaTransition d N 0 t ω, etaTransition d N t u ω)) =
        (μ.map (etaTransition d N 0 t)).prod (μ.map (etaTransition d N 0 (u - t))) := by
      rw [(indepFun_etaTransition_of_le d N 0 le_rfl u).map_prod_eq_prod_map_map
        hmU.aemeasurable hmV.aemeasurable, map_etaTransition_eq_sub d N t u]
    have : IsProbabilityMeasure (μ.map (etaTransition d N 0 t)) :=
      ⟨by rw [Measure.map_apply hmU MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (μ.map (etaTransition d N 0 (u - t))) :=
      ⟨by rw [Measure.map_apply hmW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hG_int : Integrable G
        ((μ.map (etaTransition d N 0 t)).prod (μ.map (etaTransition d N 0 (u - t)))) :=
      Integrable.of_bound hG_cont.measurable.aestronglyMeasurable (2 * B)
        (Filter.Eventually.of_forall hG_bound)
    have hH_map : ∀ M₂, ∫ M₁, G (M₁, M₂) ∂(μ.map (etaTransition d N 0 t)) = H M₂ := fun M₂ ↦
      integral_map hmU.aemeasurable
        (hG_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    rw [heq1, ← integral_map (hmU.prodMk hmV).aemeasurable hG_cont.aestronglyMeasurable,
      hmap_prod, integral_prod_symm _ hG_int]
    simp_rw [hH_map]
    rw [integral_map hmW.aemeasurable hH_cont.aestronglyMeasurable, hφ_eq]; rfl
private lemma hasDerivWithinAt_Ioi_integral_etaTransition (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ ω, F (etaTransition d N 0 s ω) ∂avgEnvLaw d N)
      (∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 t ω) ∂avgEnvLaw d N) (Set.Ioi t) t := by
  let μ := avgEnvLaw d N; let E := (discreteTorusGraph d N).edgeFinset
  obtain ⟨B, _, hB⟩ := exists_global_bound_comp_clampUnitMatrix (d := d) (N := N) hF
  let g : ℝ → ℝ := fun s ↦ ∫ ω, F (etaTransition d N 0 s ω) ∂μ
  let L : ℝ := ∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 t ω) ∂μ
  rw [hasDerivWithinAt_iff_tendsto_slope, show Set.Ioi t \ {t} = Set.Ioi t by
    ext u; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp];
    exact ne_of_gt]
  have hstep : ∀ u : ℝ, t < u → ‖slope g t u - Real.exp (-(E.card : ℝ) * (u - t)) * L‖ ≤
      2 * B * ((1 - Real.exp (-(E.card : ℝ) * (u - t)) -
        (E.card : ℝ) * (u - t) * Real.exp (-(E.card : ℝ) * (u - t))) / (u - t)) := by
    intro u htu; let h := u - t; have hh : 0 < h := sub_pos.mpr htu
    obtain ⟨hφ_int, hφ_bound, hfub⟩ := integral_etaTransition_sub_eq_nested d N hF hB ht htu.le
    let φ : AvgEnv d N → ℝ := fun ω' ↦
      ∫ ω, (F (etaTransition d N 0 t ω * etaTransition d N 0 h ω') - F (etaTransition d N 0 t ω)) ∂μ
    let B₀ := avgJumpCountSet d N 0 h 0
    let B₁ := ⋃ e₀ ∈ E, avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))
    have hB₀m := measurableSet_avgJumpCountSet d N 0 h 0
    have hB₁m : MeasurableSet B₁ := Finset.measurableSet_biUnion E fun e₀ _ ↦
        measurableSet_avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))
    have hdisj01 : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun ω' h0 h1 ↦ by
      rcases Set.mem_iUnion₂.mp h1 with ⟨e₀, he₀, h1e⟩
      have hc0 := ncard_of_mem_avgJumpCountSet he₀ h0
      have hc1 := ncard_of_mem_avgJumpCountSet he₀ h1e
      simp only [Pi.zero_apply, Pi.single_eq_same] at hc0 hc1; omega
    have hdisj1 : Set.PairwiseDisjoint (↑E : Set _)
        (fun e₀ ↦ avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))) :=
      fun e₁ he₁ e₂ _ hne ↦ Set.disjoint_left.mpr fun ω' h1 h2 ↦ by
        have hc1 := ncard_of_mem_avgJumpCountSet (Finset.mem_coe.mp he₁) h1
        have hc2 := ncard_of_mem_avgJumpCountSet (Finset.mem_coe.mp he₁) h2
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hc1 hc2; omega
    have hint_B₀ : ∫ ω' in B₀, φ ω' ∂μ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun ω' hω' ↦ by
      simp [φ, etaTransition_eq_one_of_mem_zeroJump d N hω']
    have hint_B₁ : ∫ ω' in B₁, φ ω' ∂μ = h * Real.exp (-(E.card : ℝ) * h) * L := by
      rw [integral_biUnion_finset E
        (fun e₀ _ ↦ measurableSet_avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))) hdisj1
        (fun _ _ ↦ hφ_int.integrableOn)]
      have hterm : ∀ e₀ ∈ E, ∫ ω' in avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ)), φ ω' ∂μ =
          h * Real.exp (-(E.card : ℝ) * h) *
            ∫ ω, (F (etaTransition d N 0 t ω * sym2EdgeAvgMatrix e₀) -
              F (etaTransition d N 0 t ω)) ∂μ := fun e₀ he₀ ↦ by
        have heq_on : Set.EqOn φ (fun _ ↦ ∫ ω, (F (etaTransition d N 0 t ω * sym2EdgeAvgMatrix e₀) -
              F (etaTransition d N 0 t ω)) ∂μ)
            (avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))) := fun ω' hω' ↦ by
          simp only [φ, etaTransition_eq_of_mem_singleJump d N he₀ hω']
        rw [setIntegral_congr_fun
            (measurableSet_avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))) heq_on,
          setIntegral_const, smul_eq_mul, measureReal_singleJump d N hh.le he₀]
      have hint_e : ∀ e₀, Integrable (fun ω ↦ F (etaTransition d N 0 t ω * sym2EdgeAvgMatrix e₀) -
            F (etaTransition d N 0 t ω)) μ := fun e₀ ↦
        (integrable_comp_etaTransition d N (F := fun M ↦ F (M * sym2EdgeAvgMatrix e₀))
          (hF.comp (continuous_pi fun x ↦ continuous_pi fun y ↦ by
            simp only [Matrix.mul_apply]; fun_prop)) 0 t).sub
          (integrable_comp_etaTransition d N hF 0 t)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← (integrable_and_integral_sum_finset E
          (fun e₀ ω ↦ F (etaTransition d N 0 t ω * sym2EdgeAvgMatrix e₀) -
            F (etaTransition d N 0 t ω)) fun e₀ _ ↦ hint_e e₀).2]; rfl
    let R := (B₀ ∪ B₁)ᶜ
    have hsplit : ∫ ω', φ ω' ∂μ = h * Real.exp (-(E.card : ℝ) * h) * L + ∫ ω' in R, φ ω' ∂μ := by
      rw [← integral_add_compl (hB₀m.union hB₁m) hφ_int,
        setIntegral_union hdisj01 hB₁m hφ_int.integrableOn hφ_int.integrableOn,
        hint_B₀, zero_add, hint_B₁]
    have hprob_R : μ.real R =
        1 - Real.exp (-(E.card : ℝ) * h) - (E.card : ℝ) * h * Real.exp (-(E.card : ℝ) * h) := by
      rw [probReal_compl_eq_one_sub (hB₀m.union hB₁m),
        measureReal_union hdisj01 hB₁m (measure_ne_top μ _) (measure_ne_top μ _),
        measureReal_zeroJump d N hh.le, sub_zero, measureReal_biUnion_finset hdisj1
          (fun e₀ _ ↦ measurableSet_avgJumpCountSet d N 0 h (Pi.single e₀ (1 : ℕ))),
        Finset.sum_congr rfl fun e₀ he₀ ↦ measureReal_singleJump d N hh.le he₀,
        Finset.sum_const, nsmul_eq_mul]; ring
    have hslope_eq : slope g t u - Real.exp (-(E.card : ℝ) * h) * L = (∫ ω' in R, φ ω' ∂μ) / h := by
      rw [slope_def_field, hfub, hsplit]; dsimp only [h]; field_simp [hh.ne']; ring
    rw [hslope_eq, Real.norm_eq_abs, abs_div, abs_of_pos hh, ← Real.norm_eq_abs]
    have hR_le : ‖∫ ω' in R, φ ω' ∂μ‖ ≤ 2 * B * μ.real R :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun ω' _ ↦ hφ_bound ω'
    rw [hprob_R] at hR_le
    exact (div_le_div_of_nonneg_right hR_le hh.le).trans_eq (mul_div_assoc _ _ _)
  let ψ : ℝ → ℝ := fun r ↦ 1 - Real.exp (-(E.card : ℝ) * (r - t)) -
    (E.card : ℝ) * (r - t) * Real.exp (-(E.card : ℝ) * (r - t))
  have hψ_deriv : HasDerivAt ψ 0 t := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ -(E.card : ℝ) * (r - t)) (-(E.card : ℝ)) t := by
      simpa using ((hasDerivAt_id t).sub_const t).const_mul (-(E.card : ℝ))
    have hlin : HasDerivAt (fun r : ℝ ↦ (E.card : ℝ) * (r - t)) (E.card : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const t).const_mul (E.card : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd1.exp).sub (hlin.mul hd1.exp) using 1; simp
  have hrem0 : Filter.Tendsto (fun u : ℝ ↦ 2 * B * ((1 - Real.exp (-(E.card : ℝ) * (u - t)) -
        (E.card : ℝ) * (u - t) * Real.exp (-(E.card : ℝ) * (u - t))) / (u - t)))
      (nhdsWithin t (Set.Ioi t)) (nhds 0) := by
    have hsl : Filter.Tendsto (slope ψ t) (nhdsWithin t (Set.Ioi t)) (nhds 0) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv.hasDerivWithinAt).mono_left
        (nhdsWithin_mono t fun x hx ↦ ⟨hx, ne_of_gt hx⟩)
    rw [show (fun u : ℝ ↦ 2 * B * ((1 - Real.exp (-(E.card : ℝ) * (u - t)) -
        (E.card : ℝ) * (u - t) * Real.exp (-(E.card : ℝ) * (u - t))) / (u - t))) =
        fun u ↦ 2 * B * slope ψ t u from
          funext fun _ ↦ by simp [slope_def_field, ψ, div_eq_inv_mul],
      show (0 : ℝ) = 2 * B * 0 by ring]
    exact tendsto_const_nhds.mul hsl
  have hmain_tendsto : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-(E.card : ℝ) * (u - t)) * L)
      (nhdsWithin t (Set.Ioi t)) (nhds L) := by
    have hc : Continuous fun u : ℝ ↦ Real.exp (-(E.card : ℝ) * (u - t)) * L := by fun_prop
    simpa using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using (squeeze_zero_norm'
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hstep)) hrem0).add hmain_tendsto
/-- Dynkin / Kolmogorov forward integral identity for continuous matrix observables (`0 ≤ t`). -/
theorem integral_etaTransition_sub_eq_integral (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, F (etaTransition d N 0 t ω) ∂avgEnvLaw d N) - F 1 = ∫ s in (0 : ℝ)..t,
        (∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 s ω) ∂avgEnvLaw d N) := by
  have h0 : ∫ ω, F (etaTransition d N 0 0 ω) ∂avgEnvLaw d N = F 1 := by simp [etaTransition_self]
  have hci : IntervalIntegrable
      (fun s ↦ ∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 s ω) ∂avgEnvLaw d N) volume 0 t :=
    ((continuousOn_integral_etaTransition d N (continuous_matrixAvgGenerator d N hF)).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [← h0]; exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((continuousOn_integral_etaTransition d N hF).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hasDerivWithinAt_Ioi_integral_etaTransition d N hF hs.1.le) hci).symm
/-- Kolmogorov forward derivative of `s ↦ ∫ ω, F (etaTransition d N 0 s ω) ∂avgEnvLaw d N` within
`[0, ∞)` at any `t ≥ 0`. -/
theorem hasDerivWithinAt_integral_etaTransition (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ ω, F (etaTransition d N 0 s ω) ∂avgEnvLaw d N)
      (∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 t ω) ∂avgEnvLaw d N) (Set.Ici 0) t := by
  let f' : ℝ → ℝ := fun s ↦ ∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 s ω) ∂avgEnvLaw d N
  let g' : ℝ → ℝ := fun s ↦ f' (max 0 s)
  have hg' : Continuous g' := (continuousOn_integral_etaTransition d N
      (continuous_matrixAvgGenerator d N hF)).comp_continuous
      (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s
  have hftc : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g' s) (f' t) (Set.Ici 0) t := by
    simpa only [g', max_eq_right ht] using
      (intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable 0 t)
        (hg'.stronglyMeasurableAtFilter volume (nhds t)) hg'.continuousAt).hasDerivWithinAt
  have hadd := (hasDerivWithinAt_const t (Set.Ici 0) (F 1)).add hftc; rw [zero_add] at hadd
  have heq_int : ∀ {u : ℝ}, 0 ≤ u → ∫ s in (0 : ℝ)..u, g' s = ∫ s in (0 : ℝ)..u, f' s :=
    fun {u} hu ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hu] at hs; simp [g', max_eq_right hs.1]
  refine hadd.congr (fun s hs ↦ ?_) ?_
  · dsimp only [Pi.add_apply]; rw [heq_int hs]
    linarith [integral_etaTransition_sub_eq_integral d N hF hs]
  · dsimp only [Pi.add_apply]; rw [heq_int ht]
    linarith [integral_etaTransition_sub_eq_integral d N hF ht]
/-- Two-sided Kolmogorov forward derivative for matrix observables at any `t > 0`. -/
theorem hasDerivAt_integral_etaTransition (d N : ℕ) [NeZero N]
    {F : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ → ℝ} (hF : Continuous F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ ω, F (etaTransition d N 0 s ω) ∂avgEnvLaw d N)
      (∫ ω, matrixAvgGenerator d N F (etaTransition d N 0 t ω) ∂avgEnvLaw d N) t :=
  (hasDerivWithinAt_integral_etaTransition d N hF ht.le).hasDerivAt (Ici_mem_nhds ht)
/-- Dynkin / Kolmogorov forward integral identity for continuous observables of `etaProcess`. -/
theorem integral_etaProcess_sub_eq_integral_avgGenerator (d N : ℕ) [NeZero N]
    {f : ((Fin d → ZMod N) → ℝ) → ℝ} (hf : Continuous f) (ξ : (Fin d → ZMod N) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : (∫ ω, f (etaProcess d N ξ t ω) ∂avgEnvLaw d N) - f ξ =
      ∫ s in (0 : ℝ)..t, (∫ ω, avgGenerator d N f (etaProcess d N ξ s ω) ∂avgEnvLaw d N) := by
  have hF : Continuous fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦ f (ξ ᵥ* M) :=
    hf.comp (continuous_pi fun y ↦ by simp only [Matrix.vecMul, dotProduct]; fun_prop)
  simpa only [etaProcess_def, Matrix.vecMul_one, matrixAvgGenerator_vecMul] using
    integral_etaTransition_sub_eq_integral d N hF ht
/-- Kolmogorov forward derivative for continuous observables of `etaProcess` within `[0, ∞)`. -/
theorem hasDerivWithinAt_integral_etaProcess (d N : ℕ) [NeZero N]
    {f : ((Fin d → ZMod N) → ℝ) → ℝ} (hf : Continuous f) (ξ : (Fin d → ZMod N) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ ∫ ω, f (etaProcess d N ξ s ω) ∂avgEnvLaw d N)
      (∫ ω, avgGenerator d N f (etaProcess d N ξ t ω) ∂avgEnvLaw d N) (Set.Ici 0) t := by
  have hF : Continuous fun M : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ ↦ f (ξ ᵥ* M) :=
    hf.comp (continuous_pi fun y ↦ by simp only [Matrix.vecMul, dotProduct]; fun_prop)
  simpa only [etaProcess_def, matrixAvgGenerator_vecMul] using
    hasDerivWithinAt_integral_etaTransition d N hF ht
/-- Two-sided Kolmogorov forward derivative for continuous observables of `etaProcess` (`t > 0`). -/
theorem hasDerivAt_integral_etaProcess (d N : ℕ) [NeZero N]
    {f : ((Fin d → ZMod N) → ℝ) → ℝ} (hf : Continuous f) (ξ : (Fin d → ZMod N) → ℝ)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s ↦ ∫ ω, f (etaProcess d N ξ s ω) ∂avgEnvLaw d N)
      (∫ ω, avgGenerator d N f (etaProcess d N ξ t ω) ∂avgEnvLaw d N) t :=
  (hasDerivWithinAt_integral_etaProcess d N hf ξ ht.le).hasDerivAt (Ici_mem_nhds ht)
/-- Action of `avgGenerator` on linear coordinate evaluations equals `jumpGenerator` of
`torusSrwRate` (`eq:generator-RW`, `main.tex` line 202). -/
theorem avgGenerator_eval (d N : ℕ) [NeZero N] (x : Fin d → ZMod N) (η : (Fin d → ZMod N) → ℝ) :
    avgGenerator d N (fun ζ ↦ ζ x) η = jumpGenerator (torusSrwRate d N) η x := by
  let G := discreteTorusGraph d N
  rw [avgGenerator_def, jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
  have hterm : ∀ u : Fin d → ZMod N, ∀ v ∈ G.neighborFinset u, edgeAvgUpdate u v η x - η x =
        (if x = u then (η v - η x) / 2 else 0) + (if x = v then (η u - η x) / 2 else 0) := by
    intro u v hv; have huv : u ≠ v := G.ne_of_adj ((mem_neighborFinset G u v).mp hv)
    rw [edgeAvgUpdate_apply]; by_cases hxu : x = u
    · subst hxu; simp [huv]; ring
    · by_cases hxv : x = v
      · subst hxv; simp [huv.symm]; ring
      · simp [hxu, hxv]
  have hsum1 : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u,
      (if x = u then (η v - η x) / 2 else 0) = ∑ v ∈ G.neighborFinset x, (η v - η x) / 2 := by
    rw [Finset.sum_eq_single x (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hu h.symm))
      (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]; simp
  have hsum2 : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u,
      (if x = v then (η u - η x) / 2 else 0) = ∑ u ∈ G.neighborFinset x, (η u - η x) / 2 := by
    have hinner : ∀ u : Fin d → ZMod N,
        ∑ v ∈ G.neighborFinset u, (if x = v then (η u - η x) / 2 else 0) =
          if u ∈ G.neighborFinset x then (η u - η x) / 2 else 0 := fun u ↦ by
      by_cases hux : u ∈ G.neighborFinset x
      · have hxu : x ∈ G.neighborFinset u :=
          (mem_neighborFinset G u x).mpr ((mem_neighborFinset G x u).mp hux).symm
        simp only [hux, ↓reduceIte]; rw [Finset.sum_eq_single x
          (fun v _ hv ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hv h.symm))
          (fun hx ↦ False.elim (hx hxu))]; simp
      · simp only [hux, ↓reduceIte]
        exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun hxv ↦ False.elim (hux
          ((mem_neighborFinset G x u).mpr ((mem_neighborFinset G u x).mp (hxv ▸ hv)).symm))
    simp_rw [hinner, ← Finset.sum_filter, Finset.filter_univ_mem]
  have htot : ∑ u : Fin d → ZMod N, ∑ v ∈ G.neighborFinset u, (edgeAvgUpdate u v η x - η x) =
      (∑ v ∈ G.neighborFinset x, (η v - η x) / 2) + ∑ u ∈ G.neighborFinset x, (η u - η x) / 2 := by
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl (hterm u)]
    simp_rw [Finset.sum_add_distrib]; rw [hsum1, hsum2]
  rw [htot, ← two_mul, ← Finset.sum_div]; ring
/-- Annealed mean of the averaging process equals the continuous-time simple random walk heat flow
(`eq:mean`, `main.tex` line 207). -/
theorem integral_etaProcess_eq_vecMul_heatKernelMatrix (d N : ℕ) [NeZero N]
    (ξ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ZMod N) :
    ∫ ω, etaProcess d N ξ t ω x ∂avgEnvLaw d N =
      (ξ ᵥ* heatKernelMatrix (torusSrwRate d N) t) x := by
  let q := torusSrwRate d N
  let m : ℝ → (Fin d → ZMod N) → ℝ := fun s y ↦ ∫ ω, etaProcess d N ξ s ω y ∂avgEnvLaw d N
  let u : ℝ → (Fin d → ZMod N) → ℝ := fun s ↦ if 0 ≤ s then m s else jumpSemigroup q s ξ
  have hm0 : m 0 = ξ := by funext y; simp [m, etaProcess_zero]
  have hu0 : u 0 = ξ := by simp [u, hm0]
  have hint_coord : ∀ s z, Integrable (fun ω ↦ etaProcess d N ξ s ω z) (avgEnvLaw d N) :=
    fun s z ↦ by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N (F := fun M ↦ (ξ ᵥ* M) z)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
  have hm_deriv_Ici : ∀ {s : ℝ}, 0 ≤ s → ∀ y,
      HasDerivWithinAt (fun r ↦ m r y) (jumpGenerator q (m s) y) (Set.Ici 0) s := by
    intro s hs y; have hd := hasDerivWithinAt_integral_etaProcess d N (continuous_apply y) ξ hs
    have hlin : ∫ ω, avgGenerator d N (fun ζ ↦ ζ y) (etaProcess d N ξ s ω) ∂avgEnvLaw d N =
        jumpGenerator q (m s) y := by
      simp_rw [avgGenerator_eval]; dsimp only [q]
      simp_rw [jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
      rw [integral_const_mul, (integrable_and_integral_sum_finset _
        (fun z ω ↦ etaProcess d N ξ s ω z - etaProcess d N ξ s ω y)
        fun z _ ↦ (hint_coord s z).sub (hint_coord s y)).2]
      congr 1; exact Finset.sum_congr rfl fun z _ ↦ integral_sub (hint_coord s z) (hint_coord s y)
    rwa [hlin] at hd
  have hu_deriv : ∀ s y, HasDerivAt (fun r ↦ u r y) (jumpGenerator q (u s) y) s := fun s y ↦ by
    rcases lt_trichotomy 0 s with hs | rfl | hs
    · have heq : (fun r ↦ u r y) =ᶠ[nhds s] fun r ↦ m r y := by
        filter_upwards [Ioi_mem_nhds hs] with r hr; simp [u, hr.le]
      simpa only [u, hs.le, ↓reduceIte] using
        ((hm_deriv_Ici hs.le y).hasDerivAt (Ici_mem_nhds hs)).congr_of_eventuallyEq heq
    · have h1 : HasDerivWithinAt (fun r ↦ u r y) (jumpGenerator q (u 0) y) (Set.Ici 0) 0 := by
        have hd := hm_deriv_Ici le_rfl y; rw [hm0, ← hu0] at hd
        exact hd.congr (fun r hr ↦ by simp [u, Set.mem_Ici.mp hr]) (by simp [u])
      have h2 : HasDerivWithinAt (fun r ↦ u r y) (jumpGenerator q (u 0) y) (Set.Iic 0) 0 := by
        have hd : HasDerivWithinAt (fun r ↦ jumpSemigroup q r ξ y)
            (jumpGenerator q (u 0) y) (Set.Iic 0) 0 := by
          have h0 : jumpGenerator q (u 0) y = jumpGenerator q (jumpSemigroup q 0 ξ) y := by
            rw [hu0, jumpSemigroup_zero_apply]
          rw [h0]; exact (hasDerivAt_jumpSemigroup q ξ y 0).hasDerivWithinAt
        refine hd.congr (fun r hr ↦ ?_) (by simp [u, hm0])
        rcases eq_or_lt_of_le hr with rfl | hneg
        · simp [u, hm0]
        · simp [u, not_le.mpr hneg]
      have hunion := h1.union h2; rwa [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    · have heq : (fun r ↦ u r y) =ᶠ[nhds s] fun r ↦ jumpSemigroup q r ξ y := by
        filter_upwards [Iio_mem_nhds hs] with r hr; simp [u, not_le.mpr hr]
      simpa only [u, not_le.mpr hs, ↓reduceIte] using
        (hasDerivAt_jumpSemigroup q ξ y s).congr_of_eventuallyEq heq
  have heq_semi := congrFun (eq_jumpSemigroup_of_hasDerivAt q u hu_deriv t) x
  dsimp only [u] at heq_semi
  simp only [ht, le_rfl, ↓reduceIte, hm0, ← heatKernelMatrix_mulVec] at heq_semi
  dsimp only [m] at heq_semi; rw [heq_semi]; simp only [Matrix.mulVec, Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [heatKernelMatrix_torusSrwRate_symm, mul_comm]
/-- Annealed mean of `etaKernel d N t x y` equals `heatKernelMatrix (torusSrwRate d N) t x y`
(`eq:mean` for `ξ = 1_x`, `main.tex` line 207). -/
theorem integral_etaKernel_eq_heatKernelMatrix (d N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin d → ZMod N) : ∫ ω, etaKernel d N t x y ω ∂avgEnvLaw d N =
      heatKernelMatrix (torusSrwRate d N) t x y := by
  have h := integral_etaProcess_eq_vecMul_heatKernelMatrix d N (Pi.single x 1) ht y
  simp only [etaProcess_pi_single, Matrix.vecMul, dotProduct] at h
  rw [h, Finset.sum_eq_single x (fun z _ hz ↦ by simp [hz])
    (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]; simp

end Papers.arxiv_2311_14176
end
