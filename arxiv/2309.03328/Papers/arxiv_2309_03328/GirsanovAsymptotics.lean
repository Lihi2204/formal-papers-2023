module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.GirsanovExpansion
import PaperLib.Probability.Distributions.GaussianTrigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Asymptotic Vanishing of Finite-Time Girsanov Discrepancies (Section 2, Eq. (26))

This module complements `Papers/arxiv-2309.03328/GirsanovExpansion.lean` by proving the
`t → ∞` asymptotics for the uncoupled Ornstein–Uhlenbeck perturbative expansion of
`arXiv:2309.03328v1` strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Exponential Decay of `⟨Ω(φ(t))⟩₀`**: via Gaussian Stein trigonometric integration
   (`integral_mul_sin_of_hasGaussianLaw`) and exponential convergence of `ouSameTimeCov` to
   `stationaryCov`, `|∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P| ≤ C * exp (-δ * t)`
   and hence converges to `0` as `t → ∞`.
2. **Vanishing Covariance-Centering Discrepancy**: using uniform-in-`t` OU second-moment
   bounds and Fubini's theorem (`integral_integral_swap`), the finite-`t` centering discrepancy
   `(∫ Ω_ε) * (∫ ΔF_ε + ∫ I₁₂₃,ε)` is bounded by `C * ε² * (1 + t) * exp (-δ * t)` and
   vanishes as `t → ∞`.
3. **Concrete `N = 2` Witness**: exhibits non-degenerate parameters on `MultiWienerSpace (Fin 2)`
   linking `exists_rotorLangevinSolution_zero_under_girsanov`, the coupled `O(|ε|³)` Eq. (26)
   expansion, and the `t → ∞` vanishing results.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

/-! ### 1. Gaussian Coordinate Bounds and Fubini Time-Integral Bounds -/

section AsymptoticHelpers

private lemma isBrownianReal_multiWienerCoord {N : ℕ} (j : Fin N) :
    IsBrownianReal (multiWienerCoord j) (multiWienerMeasure (Fin N)) :=
  ⟨(isFilteredPreBrownianReal_multiWienerCoord j).toIsPreBrownianReal,
    .of_forall (continuous_multiWienerCoord j)⟩

private lemma iIndepFun_multiWienerCoord {N : ℕ} :
    iIndepFun (fun (j : Fin N) (ω : MultiWienerSpace (Fin N)) t ↦ multiWienerCoord j t ω)
      (multiWienerMeasure (Fin N)) := by
  rw [multiWienerMeasure_def]
  exact iIndepFun_pi fun j ↦ (measurable_pi_iff.mpr fun t ↦
    measurable_gluedWienerProcess t).aemeasurable

private def coordProjCLM {N : ℕ} (x : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  ⟨⟨⟨fun v ↦ v.ofLp x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply x).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩

private lemma hasGaussianLaw_ouCoord {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0)
    (x : Fin N ⊕ Fin N) :
    HasGaussianLaw (fun ω ↦
      (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x)
      (multiWienerMeasure (Fin N)) :=
  (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
    iIndepFun_multiWienerCoord s).map_fun (coordProjCLM x)

private lemma integral_ouCoord_eq_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0)
    (x : Fin N ⊕ Fin N) :
    ∫ ω, (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x
      ∂(multiWienerMeasure (Fin N)) = 0 := by
  have hint := (memLp_ouDuhamelProcess_any m M ζ T s 2).integrable one_le_two
  change ∫ ω, coordProjCLM x (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω)
      ∂(multiWienerMeasure (Fin N)) = 0
  rw [(coordProjCLM x).integral_comp_comm hint,
    integral_ouDuhamelProcess_zero_eq_zero m M ζ T isBrownianReal_multiWienerCoord s, map_zero]

private lemma variance_ouCoord_eq {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0) (x : Fin N ⊕ Fin N) :
    Var[fun ω ↦ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x;
      multiWienerMeasure (Fin N)] = ouSameTimeCov m M ζ T s x x := by
  rw [← covariance_self (hasGaussianLaw_ouCoord m M ζ T s x).aemeasurable]
  exact covariance_ouDuhamelProcess_same_time m M ζ T isBrownianReal_multiWienerCoord
    iIndepFun_multiWienerCoord s x x

private lemma integral_ouCoord_sq_eq {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0) (x : Fin N ⊕ Fin N) :
    ∫ ω, ((ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x) ^ 2
      ∂(multiWienerMeasure (Fin N)) = ouSameTimeCov m M ζ T s x x := by
  let P := multiWienerMeasure (Fin N)
  let Z : MultiWienerSpace (Fin N) → ℝ :=
    fun ω ↦ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x
  have hmem : MemLp Z 2 P := (hasGaussianLaw_ouCoord m M ζ T s x).memLp_two
  have hcov := covariance_eq_sub hmem hmem
  rw [covariance_self (hasGaussianLaw_ouCoord m M ζ T s x).aemeasurable, variance_ouCoord_eq,
    integral_ouCoord_eq_zero, mul_zero, sub_zero] at hcov
  simpa only [Pi.mul_apply, ← sq] using hcov.symm

private lemma exists_uniform_ouCoord_sq_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j) :
    ∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ s : ℝ≥0, ∀ x : Fin N ⊕ Fin N,
      ∫ ω, ((ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x) ^ 2
        ∂(multiWienerMeasure (Fin N)) ≤ V₀ := by
  obtain ⟨K, δ, hK_pos, hδ_pos, hbd⟩ := exists_ouTwoTimeCov_asymptotic_bound hm hM hζ hT
  let V₀ : ℝ := ∑ x : Fin N ⊕ Fin N, (|stationaryCov m M T x x| + K)
  have hV₀ : 0 ≤ V₀ := Finset.sum_nonneg fun x _ ↦ by positivity
  refine ⟨V₀, hV₀, fun s x ↦ ?_⟩
  rw [integral_ouCoord_sq_eq]
  have h1 : |ouSameTimeCov m M ζ T s x x - stationaryCov m M T x x| ≤ K := by
    have h2 := (hbd s s x x).1 le_rfl
    rw [ouTwoTimeCov_self, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul] at h2
    have hexp : Real.exp (-δ * ((s : ℝ) + (s : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, s.coe_nonneg])
    exact h2.trans (mul_le_of_le_one_right hK_pos.le hexp)
  have hle : ouSameTimeCov m M ζ T s x x ≤ |stationaryCov m M T x x| + K := by
    linarith [le_abs_self (stationaryCov m M T x x),
      (le_abs_self (ouSameTimeCov m M ζ T s x x - stationaryCov m M T x x)).trans h1]
  exact hle.trans (Finset.single_le_sum (f := fun y ↦ |stationaryCov m M T y y| + K)
    (fun y _ ↦ by positivity) (Finset.mem_univ x))

private lemma continuous_posCoord {N : ℕ} (j : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ posCoord v j) := by
  rw [posCoord_def]
  exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_momCoord {N : ℕ} (j : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ momCoord v j) := by
  rw [momCoord_def]
  exact (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_girsanovBoundaryF {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovBoundaryF m ζ T lam κ) := by
  simp_rw [girsanovBoundaryF_def, pairForce_apply]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      ((continuous_posCoord j).sub (continuous_posCoord l)))))).mul (continuous_momCoord j)

private lemma continuous_girsanovW123 {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (fun v : PhaseSpace N ↦
      girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v + girsanovW3 m ζ T lam κ v) := by
  have hc1 : Continuous (girsanovW1 m M ζ T lam κ) := by
    simp_rw [girsanovW1_def]
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
      ((continuous_const.mul (continuous_posCoord j)).div_const _).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l))))
  have hc2 : Continuous (girsanovW2 m ζ T lam κ) := by
    simp_rw [girsanovW2_def]
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
      ((continuous_const.mul (continuous_momCoord j)).div_const _).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l))))
  have hc3 : Continuous (girsanovW3 m ζ T lam κ) := by
    simp_rw [girsanovW3_def]
    exact (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
      (((continuous_const.mul (continuous_momCoord j)).div_const _).mul
        (Real.continuous_cos.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l))))).mul
        (((continuous_momCoord j).div_const _).sub ((continuous_momCoord l).div_const _))).neg
  exact (hc1.add hc2).add hc3

private lemma abs_coord_le_one_add_sumSq {N : ℕ} (v : PhaseSpace N) (x : Fin N ⊕ Fin N) :
    |v.ofLp x| ≤ 1 + ∑ y : Fin N ⊕ Fin N, (v.ofLp y) ^ 2 := by
  have h1 : |v.ofLp x| ≤ 1 + (v.ofLp x) ^ 2 := by
    nlinarith [sq_nonneg (|v.ofLp x| - 1), sq_abs (v.ofLp x)]
  have h2 : (v.ofLp x) ^ 2 ≤ ∑ y : Fin N ⊕ Fin N, (v.ofLp y) ^ 2 :=
    Finset.single_le_sum (fun y _ ↦ sq_nonneg _) (Finset.mem_univ x)
  linarith

private lemma abs_coord_mul_le_sumSq {N : ℕ} (v : PhaseSpace N) (x y : Fin N ⊕ Fin N) :
    |v.ofLp x * v.ofLp y| ≤ 2 * (1 + ∑ z : Fin N ⊕ Fin N, (v.ofLp z) ^ 2) := by
  have h1 : |v.ofLp x * v.ofLp y| ≤ (v.ofLp x) ^ 2 + (v.ofLp y) ^ 2 := by
    rw [abs_mul]
    have h := two_mul_le_add_sq |v.ofLp x| |v.ofLp y|
    rw [sq_abs, sq_abs] at h
    linarith [mul_nonneg (abs_nonneg (v.ofLp x)) (abs_nonneg (v.ofLp y))]
  have hx : (v.ofLp x) ^ 2 ≤ ∑ z : Fin N ⊕ Fin N, (v.ofLp z) ^ 2 :=
    Finset.single_le_sum (fun z _ ↦ sq_nonneg _) (Finset.mem_univ x)
  have hy : (v.ofLp y) ^ 2 ≤ ∑ z : Fin N ⊕ Fin N, (v.ofLp z) ^ 2 :=
    Finset.single_le_sum (fun z _ ↦ sq_nonneg _) (Finset.mem_univ y)
  linarith

private lemma abs_girsanovBoundaryF_le_quad {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N,
      |girsanovBoundaryF m ζ T lam κ v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
  let A : ℝ := ∑ j : Fin N, |(1 / (2 * ζ j * m j * T j))| * ∑ l ∈ Finset.univ.erase j, |lam j l * κ|
  refine ⟨A, Finset.sum_nonneg fun j _ ↦ by positivity, fun v ↦ ?_⟩
  rw [girsanovBoundaryF_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  have hs : |∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord v j - posCoord v l)| ≤
      ∑ l ∈ Finset.univ.erase j, |lam j l * κ| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ abs_pairForce_le _ _ _ _ _)
  have hp : |momCoord v j| ≤ 1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2 := by
    rw [momCoord_apply]; exact abs_coord_le_one_add_sumSq v (Sum.inr j)
  calc |1 / (2 * ζ j * m j * T j)| *
        |∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord v j - posCoord v l)| *
        |momCoord v j|
      ≤ |1 / (2 * ζ j * m j * T j)| * (∑ l ∈ Finset.univ.erase j, |lam j l * κ|) *
          (1 + ∑ x, (v.ofLp x) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hp (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma abs_girsanovW123_le_quad {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N,
      |girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v + girsanovW3 m ζ T lam κ v| ≤
        A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
  let A1 : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |lam j l * κ * M j / (2 * ζ j * m j * T j)|
  let A2 : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |lam j l * κ * ζ j / (2 * ζ j * m j * T j)|
  let A3 : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| * (2 * (|(m j)⁻¹| + |(m l)⁻¹|))
  have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA3 : 0 ≤ A3 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨A1 + A2 + A3, by positivity, fun v ↦ ?_⟩
  let S := 1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2
  have hS : 0 ≤ S := by positivity
  have hw1 : |girsanovW1 m M ζ T lam κ v| ≤ A1 * S := by
    rw [girsanovW1_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [show lam j l * κ * M j * posCoord v j / (2 * ζ j * m j * T j) *
        Real.sin (κ * (posCoord v j - posCoord v l)) =
        (lam j l * κ * M j / (2 * ζ j * m j * T j)) *
        (posCoord v j * Real.sin (κ * (posCoord v j - posCoord v l))) by ring, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_sin_le_one _)).trans ?_) (abs_nonneg _)
    rw [posCoord_apply]; exact abs_coord_le_one_add_sumSq v (Sum.inl j)
  have hw2 : |girsanovW2 m ζ T lam κ v| ≤ A2 * S := by
    rw [girsanovW2_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [show lam j l * κ * ζ j * momCoord v j / (2 * ζ j * m j * T j) *
        Real.sin (κ * (posCoord v j - posCoord v l)) =
        (lam j l * κ * ζ j / (2 * ζ j * m j * T j)) *
        (momCoord v j * Real.sin (κ * (posCoord v j - posCoord v l))) by ring, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_sin_le_one _)).trans ?_) (abs_nonneg _)
    rw [momCoord_apply]; exact abs_coord_le_one_add_sumSq v (Sum.inr j)
  have hw3 : |girsanovW3 m ζ T lam κ v| ≤ A3 * S := by
    rw [girsanovW3_apply, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [show lam j l * κ ^ 2 * momCoord v j / (2 * ζ j * m j * T j) *
        Real.cos (κ * (posCoord v j - posCoord v l)) * (momCoord v j / m j - momCoord v l / m l) =
        (lam j l * κ ^ 2 / (2 * ζ j * m j * T j)) *
        (Real.cos (κ * (posCoord v j - posCoord v l)) *
          ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
            (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)))) by
      simp [momCoord_apply]; ring, abs_mul,
      mul_assoc (|lam j l * κ ^ 2 / (2 * ζ j * m j * T j)|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul]
    have hc : |Real.cos (κ * (posCoord v j - posCoord v l))| ≤ 1 := Real.abs_cos_le_one _
    have hp : |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
        (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))| ≤
        2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S := by
      have hjj := mul_le_mul_of_nonneg_left (abs_coord_mul_le_sumSq v (Sum.inr j) (Sum.inr j))
        (abs_nonneg (m j)⁻¹)
      have hjl := mul_le_mul_of_nonneg_left (abs_coord_mul_le_sumSq v (Sum.inr j) (Sum.inr l))
        (abs_nonneg (m l)⁻¹)
      calc |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
            (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
          ≤ |(m j)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| +
              |(m l)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)| := by
            simpa [abs_mul] using abs_sub
              ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)))
              ((m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)))
        _ ≤ |(m j)⁻¹| * (2 * S) + |(m l)⁻¹| * (2 * S) := by linarith
        _ = 2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S := by ring
    calc |Real.cos (κ * (posCoord v j - posCoord v l))| *
          |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
            (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
        ≤ 1 * (2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S) := mul_le_mul hc hp (abs_nonneg _) zero_le_one
      _ = 2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S := one_mul _
  linarith [abs_add_le (girsanovW1 m M ζ T lam κ v) (girsanovW2 m ζ T lam κ v),
    abs_add_le (girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v)
      (girsanovW3 m ζ T lam κ v)]

private lemma girsanovBoundaryF_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovBoundaryF m ζ T (fun j l ↦ ε * lam₀ j l) κ v =
      ε * girsanovBoundaryF m ζ T lam₀ κ v := by
  simp only [girsanovBoundaryF_apply, pairForce_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma girsanovW1_scale {N : ℕ} (m M ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW1 m M ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε * girsanovW1 m M ζ T lam₀ κ v := by
  simp only [girsanovW1_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma girsanovW2_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW2 m ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε * girsanovW2 m ζ T lam₀ κ v := by
  simp only [girsanovW2_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma girsanovW3_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW3 m ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε * girsanovW3 m ζ T lam₀ κ v := by
  simp only [girsanovW3_apply, mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)

private lemma bulkObservableOmega_scale {N : ℕ} (m : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (α : Fin N) (v : PhaseSpace N) :
    bulkObservableOmega m (fun j l ↦ ε * lam₀ j l) κ α v =
      ε * bulkObservableOmega m lam₀ κ α v := by
  simp only [bulkObservableOmega_apply, rightHeatFlux_apply, pairForce_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma integral_abs_quad_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    {g : PhaseSpace N → ℝ} (hg_cont : Continuous g) {A : ℝ} (hA : 0 ≤ A)
    (hg_bd : ∀ v : PhaseSpace N, |g v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ s : ℝ≥0,
      Integrable (fun ω ↦ g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω))
        (multiWienerMeasure (Fin N)) ∧
      ∫ ω, |g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω)|
        ∂(multiWienerMeasure (Fin N)) ≤ B₁ := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  obtain ⟨V₀, hV₀, hV⟩ := exists_uniform_ouCoord_sq_bound hm hM hζ hT
  let B₁ : ℝ := A * (1 + (Fintype.card (Fin N ⊕ Fin N) : ℝ) * V₀)
  refine ⟨B₁, by positivity, fun s ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ g (φ s ω)) P :=
    hg_cont.comp_aestronglyMeasurable
      (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
        iIndepFun_multiWienerCoord s).aemeasurable.aestronglyMeasurable
  have hsq_int (x : Fin N ⊕ Fin N) : Integrable (fun ω ↦ ((φ s ω).ofLp x) ^ 2) P := by
    have h := (hasGaussianLaw_ouCoord m M ζ T s x).memLp_two.integrable_sq
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hdom_int : Integrable (fun ω ↦ A * (1 + ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ 2)) P :=
    ((integrable_const 1).add (integrable_finsetSum Finset.univ fun x _ ↦ hsq_int x)).const_mul A
  have hint : Integrable (fun ω ↦ g (φ s ω)) P := hdom_int.mono' hmeas (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hg_bd (φ s ω))
  have hle : ∫ ω, |g (φ s ω)| ∂P ≤ B₁ := by
    calc ∫ ω, |g (φ s ω)| ∂P
        ≤ ∫ ω, A * (1 + ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ 2) ∂P :=
          integral_mono hint.norm hdom_int fun ω ↦ hg_bd (φ s ω)
      _ = A * (1 + ∑ x : Fin N ⊕ Fin N, ∫ ω, ((φ s ω).ofLp x) ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const 1)
            (integrable_finsetSum Finset.univ fun x _ ↦ hsq_int x),
            integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
            mul_one, integral_finsetSum Finset.univ fun x _ ↦ hsq_int x]
      _ ≤ A * (1 + ∑ _ : Fin N ⊕ Fin N, V₀) := by
          gcongr with x _
          exact hV s x
      _ = B₁ := by simp [B₁, nsmul_eq_mul]
  exact ⟨hint, hle⟩

private lemma abs_integral_timeIntegral_le_mul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    {g : PhaseSpace N → ℝ} (hg_cont : Continuous g) {A : ℝ} (hA : 0 ≤ A)
    (hg_bd : ∀ v : PhaseSpace N, |g v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2)) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ t : ℝ≥0,
      |∫ ω, ∫ s in Set.Ioc 0 t,
          g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω) ∂nnvolume
        ∂(multiWienerMeasure (Fin N))| ≤ (t : ℝ) * B₁ := by
  let P := multiWienerMeasure (Fin N)
  let ℱ := multiWienerFiltration (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  obtain ⟨B₁, hB₁, hbd⟩ := integral_abs_quad_bound hm hM hζ hT hg_cont hA hg_bd
  have hsol : IsUncoupledOUSolution ℱ (fun j ↦ multiWienerCoord j) P
      isFilteredPreBrownianReal_multiWienerCoord m M ζ T 0 φ :=
    isUncoupledOUSolution_ouDuhamelProcess isFilteredPreBrownianReal_multiWienerCoord
      (fun j ω ↦ continuous_multiWienerCoord j ω) m M ζ T stronglyMeasurable_zero MemLp.zero
  have hpred : IsStronglyPredictable ℱ φ :=
    (isUncoupledOUSolution_iff.mp hsol).isStronglyPredictable
  have hsm_φ : StronglyMeasurable (Function.uncurry φ) := hpred.mono ℱ.predictable_le_prod
  have hsm_g : StronglyMeasurable (Function.uncurry fun s ω ↦ g (φ s ω)) :=
    hg_cont.comp_stronglyMeasurable hsm_φ
  refine ⟨B₁, hB₁, fun t ↦ ?_⟩
  let μt : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 t)
  have hμt_fin : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hprod_int : Integrable (Function.uncurry fun s ω ↦ g (φ s ω)) (μt.prod P) := by
    rw [integrable_prod_iff hsm_g.aestronglyMeasurable]
    refine ⟨.of_forall fun s ↦ (hbd s).1, ?_⟩
    have hsm_norm : StronglyMeasurable (fun s ↦ ∫ ω, ‖g (φ s ω)‖ ∂P) :=
      hsm_g.norm.integral_prod_right
    exact Integrable.of_bound hsm_norm.aestronglyMeasurable B₁ (.of_forall fun s ↦ by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [Real.norm_eq_abs] using (hbd s).2)
  rw [← integral_integral_swap hprod_int]
  calc |∫ s in Set.Ioc 0 t, ∫ ω, g (φ s ω) ∂P ∂nnvolume|
      ≤ ∫ s in Set.Ioc 0 t, ‖∫ ω, g (φ s ω) ∂P‖ ∂nnvolume := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc 0 t, B₁ ∂nnvolume := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s _ ↦ ?_
        · refine IntegrableOn.of_bound (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            (hsm_g.integral_prod_right).norm.aestronglyMeasurable B₁ (.of_forall fun s ↦ ?_)
          rw [Real.norm_eq_abs, abs_norm]
          exact (norm_integral_le_integral_norm _).trans (by
            simpa only [Real.norm_eq_abs] using (hbd s).2)
        · exact integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top)
        · exact (norm_integral_le_integral_norm _).trans (by
            simpa only [Real.norm_eq_abs] using (hbd s).2)
    _ = (t : ℝ) * B₁ := by
        rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, smul_eq_mul]

end AsymptoticHelpers

/-! ### 2. Asymptotic Vanishing of `⟨Ω(φ(t))⟩₀` and Centering Discrepancy -/

section AsymptoticDiscrepancy

/-- **Exponential decay of the uncoupled flux expectation `⟨Ω(φ(t))⟩₀`**: under `m, M, ζ > 0`
and `0 ≤ T`, there exist `C ≥ 0` and `δ > 0` such that
`|∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P| ≤ C * exp (-δ * t)` for all `t : ℝ≥0`. -/
theorem exists_abs_integral_bulkObservableOmega_ou_le {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ≥0,
      |∫ ω, bulkObservableOmega m lam κ α
          (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 t ω)
          ∂(multiWienerMeasure (Fin N))| ≤
        C * Real.exp (-δ * (t : ℝ)) := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  obtain ⟨K, δ₀, hK_pos, hδ₀_pos, hbd⟩ := exists_ouTwoTimeCov_asymptotic_bound hm hM hζ hT
  let δ : ℝ := 2 * δ₀
  have hδ_pos : 0 < δ := by positivity
  let C : ℝ := (1 / 2 : ℝ) * ∑ β ∈ Finset.univ.filter (α < ·),
    |lam α β * κ| * (|(m α)⁻¹| + |(m β)⁻¹|) * (2 * |κ| * K)
  refine ⟨C, δ, Finset.sum_nonneg (fun _ _ ↦ by positivity) |> (mul_nonneg (by norm_num) ·),
    hδ_pos, fun t ↦ ?_⟩
  have hG (t : ℝ≥0) := hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
    iIndepFun_multiWienerCoord t
  let U₁ : MultiWienerSpace (Fin N) → ℝ := fun ω ↦ (m α)⁻¹ * (φ t ω).ofLp (Sum.inr α)
  let U₂ (β : Fin N) : MultiWienerSpace (Fin N) → ℝ := fun ω ↦ (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)
  let Z (β : Fin N) : MultiWienerSpace (Fin N) → ℝ :=
    fun ω ↦ κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))
  have hZ_aemeas (β : Fin N) : AEMeasurable (Z β) P :=
    ((hasGaussianLaw_ouCoord m M ζ T t (Sum.inl α)).aemeasurable.sub
      (hasGaussianLaw_ouCoord m M ζ T t (Sum.inl β)).aemeasurable).const_mul κ
  have hU₁_gauss : HasGaussianLaw U₁ P :=
    (hG t).map_fun ((m α)⁻¹ • coordProjCLM (Sum.inr α))
  have hU₂_gauss (β : Fin N) : HasGaussianLaw (U₂ β) P :=
    (hG t).map_fun ((m β)⁻¹ • coordProjCLM (Sum.inr β))
  have hU₁Z_gauss (β : Fin N) : HasGaussianLaw (fun ω ↦ (U₁ ω, Z β ω)) P :=
    (hG t).map_fun (((m α)⁻¹ • coordProjCLM (Sum.inr α)).prod
      (κ • (coordProjCLM (Sum.inl α) - coordProjCLM (Sum.inl β))))
  have hU₂Z_gauss (β : Fin N) : HasGaussianLaw (fun ω ↦ (U₂ β ω, Z β ω)) P :=
    (hG t).map_fun (((m β)⁻¹ • coordProjCLM (Sum.inr β)).prod
      (κ • (coordProjCLM (Sum.inl α) - coordProjCLM (Sum.inl β))))
  have hU₁_mean : ∫ ω, U₁ ω ∂P = 0 := by
    rw [integral_const_mul, integral_ouCoord_eq_zero, mul_zero]
  have hU₂_mean (β : Fin N) : ∫ ω, U₂ β ω ∂P = 0 := by
    rw [integral_const_mul, integral_ouCoord_eq_zero, mul_zero]
  have hZ_mean (β : Fin N) : ∫ ω, Z β ω ∂P = 0 := by
    have ha := (hasGaussianLaw_ouCoord m M ζ T t (Sum.inl α)).integrable
    have hb := (hasGaussianLaw_ouCoord m M ζ T t (Sum.inl β)).integrable
    rw [integral_const_mul, integral_sub ha hb, integral_ouCoord_eq_zero,
      integral_ouCoord_eq_zero, sub_zero, mul_zero]
  have hcov_bd (j a : Fin N) :
      |ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl a)| ≤ K * Real.exp (-δ * (t : ℝ)) := by
    have hst0 : stationaryCov m M T (Sum.inr j) (Sum.inl a) = 0 := by
      simp [stationaryCov_apply]
    have h2 := (hbd t t (Sum.inr j) (Sum.inl a)).1 le_rfl
    rw [ouTwoTimeCov_self, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul, hst0, sub_zero] at h2
    exact h2.trans_eq (by dsimp only [δ]; congr 1; ring)
  have hterm_bd (j β : Fin N) :
      |∫ ω, ((m j)⁻¹ * (φ t ω).ofLp (Sum.inr j)) * Real.sin (Z β ω) ∂P| ≤
        |(m j)⁻¹| * (2 * |κ| * K * Real.exp (-δ * (t : ℝ))) := by
    have hgauss : HasGaussianLaw (fun ω ↦ ((m j)⁻¹ * (φ t ω).ofLp (Sum.inr j), Z β ω)) P :=
      (hG t).map_fun (((m j)⁻¹ • coordProjCLM (Sum.inr j)).prod
        (κ • (coordProjCLM (Sum.inl α) - coordProjCLM (Sum.inl β))))
    have hmean : ∫ ω, (m j)⁻¹ * (φ t ω).ofLp (Sum.inr j) ∂P = 0 := by
      rw [integral_const_mul, integral_ouCoord_eq_zero, mul_zero]
    rw [integral_mul_sin_of_hasGaussianLaw hgauss hmean (hZ_mean β), abs_mul]
    have hexp_le : |Real.exp (-Var[Z β; P] / 2)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [variance_nonneg (Z β) P]
    have hcov_eq : cov[fun ω ↦ (m j)⁻¹ * (φ t ω).ofLp (Sum.inr j), Z β; P] =
        (m j)⁻¹ * (κ * ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl α) -
          κ * ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl β)) := by
      have hXa := (hasGaussianLaw_ouCoord m M ζ T t (Sum.inl α)).memLp_two
      have hXb := (hasGaussianLaw_ouCoord m M ζ T t (Sum.inl β)).memLp_two
      have hXj := (hasGaussianLaw_ouCoord m M ζ T t (Sum.inr j)).memLp_two
      rw [covariance_const_mul_left,
        show Z β = fun ω ↦ κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)) from rfl,
        covariance_const_mul_right,
        show (fun ω ↦ (φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)) =
          (fun ω ↦ (φ t ω).ofLp (Sum.inl α)) - (fun ω ↦ (φ t ω).ofLp (Sum.inl β)) from rfl,
        covariance_sub_right hXj hXa hXb,
        covariance_ouDuhamelProcess_same_time m M ζ T isBrownianReal_multiWienerCoord
          iIndepFun_multiWienerCoord t (Sum.inr j) (Sum.inl α),
        covariance_ouDuhamelProcess_same_time m M ζ T isBrownianReal_multiWienerCoord
          iIndepFun_multiWienerCoord t (Sum.inr j) (Sum.inl β), mul_sub]
    have hcov_le : |cov[fun ω ↦ (m j)⁻¹ * (φ t ω).ofLp (Sum.inr j), Z β; P]| ≤
        |(m j)⁻¹| * (2 * |κ| * K * Real.exp (-δ * (t : ℝ))) := by
      rw [hcov_eq, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |κ * ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl α) -
              κ * ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl β)|
          ≤ |κ * ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl α)| +
              |κ * ouSameTimeCov m M ζ T t (Sum.inr j) (Sum.inl β)| := abs_sub _ _
        _ ≤ |κ| * (K * Real.exp (-δ * (t : ℝ))) + |κ| * (K * Real.exp (-δ * (t : ℝ))) := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (hcov_bd j α) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hcov_bd j β) (abs_nonneg _))
        _ = 2 * |κ| * K * Real.exp (-δ * (t : ℝ)) := by ring
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le).trans hcov_le
  have hsum_eq : (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) =
      fun ω ↦ (1 / 2 : ℝ) * ∑ β ∈ Finset.univ.filter (α < ·),
        lam α β * κ * (U₁ ω * Real.sin (Z β ω) + U₂ β ω * Real.sin (Z β ω)) := by
    ext ω
    simp only [bulkObservableOmega_apply, rightHeatFlux_apply, pairForce_apply, posCoord_apply,
      momCoord_apply, U₁, U₂, Z, div_eq_mul_inv]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
  have hint_term (β : Fin N) :
      Integrable (fun ω ↦ lam α β * κ * (U₁ ω * Real.sin (Z β ω) + U₂ β ω * Real.sin (Z β ω))) P :=
    ((integrable_mul_sin_of_hasGaussianLaw hU₁_gauss (hZ_aemeas β)).add
      (integrable_mul_sin_of_hasGaussianLaw (hU₂_gauss β) (hZ_aemeas β))).const_mul _
  rw [hsum_eq, integral_const_mul, integral_finsetSum _ fun β _ ↦ hint_term β,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  dsimp only [C]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [integral_const_mul, integral_add
    (integrable_mul_sin_of_hasGaussianLaw hU₁_gauss (hZ_aemeas β))
    (integrable_mul_sin_of_hasGaussianLaw (hU₂_gauss β) (hZ_aemeas β)),
    abs_mul]
  have hadd : |∫ ω, U₁ ω * Real.sin (Z β ω) ∂P + ∫ ω, U₂ β ω * Real.sin (Z β ω) ∂P| ≤
      (|(m α)⁻¹| + |(m β)⁻¹|) * (2 * |κ| * K * Real.exp (-δ * (t : ℝ))) := by
    calc |∫ ω, U₁ ω * Real.sin (Z β ω) ∂P + ∫ ω, U₂ β ω * Real.sin (Z β ω) ∂P|
        ≤ |∫ ω, U₁ ω * Real.sin (Z β ω) ∂P| + |∫ ω, U₂ β ω * Real.sin (Z β ω) ∂P| :=
          abs_add_le _ _
      _ ≤ |(m α)⁻¹| * (2 * |κ| * K * Real.exp (-δ * (t : ℝ))) +
            |(m β)⁻¹| * (2 * |κ| * K * Real.exp (-δ * (t : ℝ))) :=
          add_le_add (hterm_bd α β) (hterm_bd β β)
      _ = (|(m α)⁻¹| + |(m β)⁻¹|) * (2 * |κ| * K * Real.exp (-δ * (t : ℝ))) := by ring
  calc |lam α β * κ| * |∫ ω, U₁ ω * Real.sin (Z β ω) ∂P + ∫ ω, U₂ β ω * Real.sin (Z β ω) ∂P|
      ≤ |lam α β * κ| * ((|(m α)⁻¹| + |(m β)⁻¹|) * (2 * |κ| * K * Real.exp (-δ * (t : ℝ)))) :=
        mul_le_mul_of_nonneg_left hadd (abs_nonneg _)
    _ = |lam α β * κ| * (|(m α)⁻¹| + |(m β)⁻¹|) * (2 * |κ| * K) * Real.exp (-δ * (t : ℝ)) := by
        ring

/-- **Long-time vanishing of `⟨Ω(φ(t))⟩₀`**:
`Tendsto (fun t ↦ ∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) atTop (𝓝 0)`. -/
theorem tendsto_integral_bulkObservableOmega_ou_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, bulkObservableOmega m lam κ α
        (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 t ω)
        ∂(multiWienerMeasure (Fin N)))
      atTop (𝓝 0) := by
  obtain ⟨C, δ, _, hδ_pos, hbd⟩ :=
    exists_abs_integral_bulkObservableOmega_ou_le hm hM hζ hT lam κ α
  refine squeeze_zero_norm' (a := fun t : ℝ≥0 ↦ C * Real.exp (-δ * (t : ℝ)))
    (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hbd t) ?_
  have hneg : Tendsto (fun t : ℝ≥0 ↦ -δ * (t : ℝ)) atTop atBot :=
    (tendsto_neg_atBot_iff.mpr
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hδ_pos)).congr
      fun t ↦ by simp only [id_eq, neg_mul]
  simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp hneg).const_mul C

/-- **Exponential decay bound on the finite-`t` covariance-centering discrepancy**:
for all `t : ℝ≥0` and `ε : ℝ` with `lam j l := ε * lam₀ j l`, the mean-product term
`(∫ Ω_ε) * (∫ ΔF_ε + ∫ I₁₂₃,ε)` in `exists_girsanov_perturb_cov_expansion_bound` is bounded by
`C * ε² * (1 + t) * exp (-δ * t)`. -/
theorem exists_girsanov_cov_discrepancy_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ≥0, ∀ ε : ℝ,
      let P := multiWienerMeasure (Fin N)
      let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
      let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
      |(∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
          ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
              girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
            ∫ ω, ∫ s in Set.Ioc 0 t,
              girsanovW1 m M ζ T lam κ (φ s ω) + girsanovW2 m ζ T lam κ (φ s ω) +
                girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P)| ≤
        C * ε ^ 2 * (1 + (t : ℝ)) * Real.exp (-δ * (t : ℝ)) := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  obtain ⟨CΩ, δ, hCΩ, hδ_pos, hbdΩ⟩ :=
    exists_abs_integral_bulkObservableOmega_ou_le hm hM hζ hT lam₀ κ α
  obtain ⟨AF, hAF, hAF_bd⟩ := abs_girsanovBoundaryF_le_quad m ζ T lam₀ κ
  obtain ⟨BF, hBF, hF_bd⟩ :=
    integral_abs_quad_bound hm hM hζ hT (continuous_girsanovBoundaryF m ζ T lam₀ κ) hAF hAF_bd
  obtain ⟨AW, hAW, hAW_bd⟩ := abs_girsanovW123_le_quad m M ζ T lam₀ κ
  obtain ⟨BW, hBW, hW_bd⟩ :=
    abs_integral_timeIntegral_le_mul hm hM hζ hT (continuous_girsanovW123 m M ζ T lam₀ κ) hAW hAW_bd
  let M₁ : ℝ := max (2 * BF) BW
  have hM₁ : 0 ≤ M₁ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨CΩ * M₁, δ, mul_nonneg hCΩ hM₁, hδ_pos, fun t ε ↦ ?_⟩
  intro P₁ lam φ₁
  have hΩ_sc : ∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P =
      ε * ∫ ω, bulkObservableOmega m lam₀ κ α (φ t ω) ∂P := by
    rw [show (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) =
        fun ω ↦ ε * bulkObservableOmega m lam₀ κ α (φ t ω) from
      funext fun ω ↦ bulkObservableOmega_scale m lam₀ κ ε α (φ t ω), integral_const_mul]
  have hF_sc : ∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
      girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P =
      ε * ∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
        girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P := by
    rw [show (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
          girsanovBoundaryF m ζ T lam κ (φ 0 ω)) =
        fun ω ↦ ε * (girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
          girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω)) from
      funext fun ω ↦ by simp only [lam, girsanovBoundaryF_scale]; ring, integral_const_mul]
  have hI_sc : ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
        girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P =
      ε * ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
        girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume ∂P := by
    rw [show (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
          girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) =
        fun ω ↦ ε * ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
          girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume from
      funext fun ω ↦ by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        simp only [lam, girsanovW1_scale, girsanovW2_scale, girsanovW3_scale]; ring,
      integral_const_mul]
  have hΔF_bd : |∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
      girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P| ≤ 2 * BF := by
    rw [integral_sub (hF_bd t).1 (hF_bd 0).1]
    have ht_le : |∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) ∂P| ≤ BF := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (by
        simpa only [Real.norm_eq_abs] using (hF_bd t).2)
    have h0_le : |∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P| ≤ BF := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (by
        simpa only [Real.norm_eq_abs] using (hF_bd 0).2)
    exact (abs_sub _ _).trans (by linarith)
  have hlin_bd : |(∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
        girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P) +
      ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
        girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume ∂P| ≤
      M₁ * (1 + (t : ℝ)) := by
    calc |∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
            girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P +
          ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
            girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume ∂P|
        ≤ |∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
              girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P| +
            |∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
              girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume ∂P| :=
          abs_add_le _ _
      _ ≤ 2 * BF + (t : ℝ) * BW := add_le_add hΔF_bd (hW_bd t)
      _ ≤ M₁ * 1 + M₁ * (t : ℝ) := add_le_add
          (by simpa only [mul_one] using le_max_left (2 * BF) BW)
          ((mul_le_mul_of_nonneg_left (le_max_right (2 * BF) BW) t.coe_nonneg).trans_eq
            (mul_comm _ _))
      _ = M₁ * (1 + (t : ℝ)) := by ring
  dsimp only [P₁, φ₁]
  rw [hΩ_sc, hF_sc, hI_sc, ← mul_add, abs_mul, abs_mul, abs_mul]
  calc |ε| * |∫ ω, bulkObservableOmega m lam₀ κ α (φ t ω) ∂P| *
        (|ε| * |∫ ω, girsanovBoundaryF m ζ T lam₀ κ (φ t ω) -
            girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω) ∂P +
          ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
            girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume ∂P|)
      ≤ |ε| * (CΩ * Real.exp (-δ * (t : ℝ))) * (|ε| * (M₁ * (1 + (t : ℝ)))) := by
        gcongr
        exact hbdΩ t
    _ = CΩ * M₁ * ε ^ 2 * (1 + (t : ℝ)) * Real.exp (-δ * (t : ℝ)) := by
        rw [show |ε| * (CΩ * Real.exp (-δ * (t : ℝ))) * (|ε| * (M₁ * (1 + (t : ℝ)))) =
          CΩ * M₁ * (|ε| * |ε|) * (1 + (t : ℝ)) * Real.exp (-δ * (t : ℝ)) by ring,
          ← abs_mul, ← sq, abs_sq]

/-- **Long-time vanishing of the covariance-centering discrepancy**: for every fixed coupling `ε`,
`(∫ Ω_ε(φ t)) * (∫ ΔF_ε + ∫ I₁₂₃,ε) → 0` as `t → ∞`. -/
theorem tendsto_girsanov_cov_discrepancy_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (ε : ℝ) :
    let P := multiWienerMeasure (Fin N)
    let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
    let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
    Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
        ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
            girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
          ∫ ω, ∫ s in Set.Ioc 0 t,
            girsanovW1 m M ζ T lam κ (φ s ω) + girsanovW2 m ζ T lam κ (φ s ω) +
              girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P))
      atTop (𝓝 0) := by
  obtain ⟨C, δ, _, hδ_pos, hbd⟩ :=
    exists_girsanov_cov_discrepancy_bound hm hM hζ hT lam₀ κ α
  refine squeeze_zero_norm'
    (a := fun t : ℝ≥0 ↦ C * ε ^ 2 * (1 + (t : ℝ)) * Real.exp (-δ * (t : ℝ)))
    (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hbd t ε) ?_
  have hδt : Tendsto (fun t : ℝ≥0 ↦ δ * (t : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hδ_pos
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr tendsto_id)
  have hxexp0 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h1 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-δ * (t : ℝ))) atTop (𝓝 0) :=
    (hexp0.comp hδt).congr fun t ↦ by rw [Function.comp_apply, neg_mul]
  have h2 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) * Real.exp (-δ * (t : ℝ))) atTop (𝓝 0) := by
    have h := (hxexp0.comp hδt).const_mul δ⁻¹
    rw [mul_zero] at h
    exact h.congr fun t ↦ by simp only [Function.comp_apply, neg_mul]; field_simp [hδ_pos.ne']
  have hsum : Tendsto (fun t : ℝ≥0 ↦ (1 + (t : ℝ)) * Real.exp (-δ * (t : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero, add_mul, one_mul] using h1.add h2
  simpa only [mul_zero] using hsum.const_mul (C * ε ^ 2) |>.congr fun t ↦ by ring

end AsymptoticDiscrepancy

/-! ### 3. Concrete `N = 2` Non-Degenerate Expansion Witness -/

section ExpansionWitness

/-- Concrete non-degenerate `N = 2` witness on `MultiWienerSpace (Fin 2)` with distinct site
masses and temperatures (`m = ![1, 2]`, `M = ![2, 5]`, `ζ = ![2, 2]`, `T = ![1, 3]`),
exhibiting an actual coupled `IsRotorLangevinSolution` under `Q_ε`, verifying its `O(|ε|³)`
Eq. (26) expansion, and confirming `t → ∞` decay of both `⟨Ω⟩₀` and the centering
discrepancy. -/
theorem exists_girsanov_expansion_fin2_witness :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![2, 5]
    let ζ : Fin 2 → ℝ := ![2, 2]
    let T : Fin 2 → ℝ := ![1, 3]
    let lam₀ : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 1
    let α : Fin 2 := 0
    let P := multiWienerMeasure (Fin 2)
    let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
    (∀ j : Fin 2, 0 < 2 * m j * ζ j * T j) ∧
      lam₀ 0 1 ≠ 0 ∧
      (∀ t : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
        let lam : Fin 2 → Fin 2 → ℝ := fun j l ↦ ε * lam₀ j l
        let Q := rotorGirsanovMeasure m M ζ T lam κ 0 t
        let WQ := multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ 0) t
        ∃ (hWQ : ∀ j : Fin 2, IsFilteredPreBrownianReal (multiWienerFiltration (Fin 2)) (WQ j) Q)
          (ψ : ℝ≥0 → MultiWienerSpace (Fin 2) → PhaseSpace 2),
          IsRotorLangevinSolution (multiWienerFiltration (Fin 2)) WQ Q hWQ m M ζ T lam κ 0 ψ ∧
            Integrable (fun ω ↦ bulkObservableOmega m lam κ α (ψ t ω)) Q ∧
            |∫ ω, bulkObservableOmega m lam κ α (ψ t ω) ∂Q -
                ((∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) -
                  cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
                    fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
                      girsanovBoundaryF m ζ T lam κ (φ 0 ω); P] -
                  cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
                    fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                      girsanovW2 m ζ T lam κ (φ s ω) +
                      girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume; P] -
                  (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
                    ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
                        girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
                      ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                        girsanovW2 m ζ T lam κ (φ s ω) +
                        girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P))| ≤
              C * |ε| ^ 3) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, bulkObservableOmega m lam₀ κ α (φ t ω) ∂P) atTop (𝓝 0) ∧
      ∀ ε : ℝ,
        let lam : Fin 2 → Fin 2 → ℝ := fun j l ↦ ε * lam₀ j l
        Tendsto (fun t : ℝ≥0 ↦
          (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
            ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
                girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
              ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                girsanovW2 m ζ T lam κ (φ s ω) +
                girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P))
          atTop (𝓝 0) := by
  intro m M ζ T lam₀ κ α P φ
  have hm : ∀ j : Fin 2, 0 < m j := fun j ↦ by fin_cases j <;> norm_num [m]
  have hM : ∀ j : Fin 2, 0 < M j := fun j ↦ by fin_cases j <;> norm_num [M]
  have hζ : ∀ j : Fin 2, 0 < ζ j := fun j ↦ by fin_cases j <;> norm_num [ζ]
  have hT : ∀ j : Fin 2, 0 ≤ T j := fun j ↦ by fin_cases j <;> norm_num [T]
  have hpos : ∀ j : Fin 2, 0 < 2 * m j * ζ j * T j := fun j ↦ by fin_cases j <;> norm_num [m, ζ, T]
  have hlam : lam₀ 0 1 ≠ 0 := by norm_num [lam₀]
  refine ⟨hpos, hlam, fun t ↦ ?_,
    tendsto_integral_bulkObservableOmega_ou_atTop hm hM hζ hT lam₀ κ α,
    fun ε ↦ tendsto_girsanov_cov_discrepancy_atTop hm hM hζ hT lam₀ κ α ε⟩
  obtain ⟨C, hC_nn, hC⟩ := exists_girsanov_perturb_coupled_expansion_bound (M := M) hpos lam₀ κ α t
  refine ⟨C, hC_nn, fun ε hε ↦ ?_⟩
  intro lam Q WQ
  obtain ⟨hWQ, ψ, hψ⟩ := exists_rotorLangevinSolution_zero_under_girsanov m M ζ T lam κ t
  obtain ⟨hint, hbd⟩ := hC ε hε hψ
  exact ⟨hWQ, ψ, hψ, hint, hbd⟩

end ExpansionWitness

end

end

end Papers.arxiv_2309_03328
