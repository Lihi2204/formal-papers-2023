module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.Probability.Concentration.SubGamma
public import Papers.arxiv_2307_13750.StatisticalFoundation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.OrderClosed

/-!
# Kernel Estimator, Interior Bias, and Sub-Gamma Concentration

Formalizes the general kernel-averaging foundations of Section 6.3 of Salar Fattahi and Andrés
Gómez, *"Solution Path of Time-varying Markov Random Fields with Discrete Regularization"*
(`arXiv:2307.13750v1`).

## Main declarations

- `kernelWeight`, `kernelEmpiricalMean`, `HasBoundedMeanDerivatives`, `IsSmoothingKernel`,
  `triweightKernel`, `triweightKernel_isSmoothingKernel`: kernel-averaged estimator, Assumptions 4
  and 5, and triweight kernel witness.
- `kernelMeanBiasConst`, `kernelEmpiricalMean_expectation`, `kernel_bias_continuous`,
  `kernel_bias_trapezoidal`, `kernel_expectation_bias`: interior expectation bias (Lemma 14).
- `kernelDevConst`, `kernel_mean_deviation`, `kernel_mean_error`,
  `kernel_backward_mapping_deviation`: sub-gamma deviation (Lemma 15), $O(T^{-1/4})$ rate
  (Lemma 16), and backward-mapping concentration (Proposition 4).

## Source correspondence

- Equation `eq_ker` (`main_arXiv.tex:1017-1018`) -> `kernelWeight`, `kernelEmpiricalMean`.
- Assumptions `asp_bounded_der`, `asp_kernel` (`main_arXiv.tex:1023-1037`) ->
  `HasBoundedMeanDerivatives`, `IsSmoothingKernel`.
- Lemmas `lem_ker_exp`, `lem_ker_dev`, `lem_backward_ker` (`main_arXiv.tex:1045-1121`) ->
  `kernel_expectation_bias`, `kernel_mean_deviation`, `kernel_mean_error`.
- Proposition `lem_back_dev_ker` (`main_arXiv.tex:1126-1132`) ->
  `kernel_backward_mapping_deviation`.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open MeasureTheory ProbabilityTheory Real Set
open Function (uncurry curry support mem_support)
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace

/-! ### Kernel estimator, Assumptions 4 and 5, and triweight witness -/

/-- Kernel weight $w(s, t) = \frac{1}{T h} K\left(\frac{s - t}{T h}\right)$ (`\eqref{eq_ker}`). -/
noncomputable def kernelWeight (K : ℝ → ℝ) (T : ℕ) (h : ℝ) (s t : Fin (T + 1)) : ℝ :=
  (1 / ((T : ℝ) * h)) * K (((s : ℝ) - (t : ℝ)) / ((T : ℝ) * h))
lemma kernelWeight_def (K : ℝ → ℝ) (T : ℕ) (h : ℝ) (s t : Fin (T + 1)) :
    kernelWeight K T h s t = (1 / ((T : ℝ) * h)) * K (((s : ℝ) - (t : ℝ)) / ((T : ℝ) * h)) := rfl
/-- Kernel-averaged empirical mean parameter
$\widehat{\mu}^{\mathrm{ker}}_t = \sum_{s=0}^T w(s, t) \phi(x_s)$ (`\eqref{eq_ker}`). -/
noncomputable def kernelEmpiricalMean {X ι : Type*} (K : ℝ → ℝ) (h : ℝ) (ϕ : X → ι → ℝ)
    {T : ℕ} (x : Fin (T + 1) → X) (t : Fin (T + 1)) : ι → ℝ :=
  fun i ↦ ∑ s : Fin (T + 1), kernelWeight K T h s t * ϕ (x s) i
lemma kernelEmpiricalMean_def {X ι : Type*} (K : ℝ → ℝ) (h : ℝ) (ϕ : X → ι → ℝ)
    {T : ℕ} (x : Fin (T + 1) → X) (t : Fin (T + 1)) : kernelEmpiricalMean K h ϕ x t =
      fun i ↦ ∑ s : Fin (T + 1), kernelWeight K T h s t * ϕ (x s) i := rfl
@[simp] lemma kernelEmpiricalMean_apply {X ι : Type*} (K : ℝ → ℝ) (h : ℝ) (ϕ : X → ι → ℝ)
    {T : ℕ} (x : Fin (T + 1) → X) (t : Fin (T + 1)) (i : ι) :
    kernelEmpiricalMean K h ϕ x t i = ∑ s : Fin (T + 1), kernelWeight K T h s t * ϕ (x s) i := rfl
/-- Assumption 4 (`asp_bounded_der`): $\mu : [0, 1] \to \mathbb{R}^\iota$ is $C^2$ with
$\|\mu(x)\|_\infty \le \Gamma_0$, $\|\mu'(x)\|_\infty \le \Gamma_1$, and
$\|\mu''(x)\|_\infty \le \Gamma_2$ on $[0, 1]$. -/
def HasBoundedMeanDerivatives {ι : Type*} [Fintype ι] (μ μ' μ'' : ℝ → ι → ℝ) (Γ₀ Γ₁ Γ₂ : ℝ) :
    Prop := 0 ≤ Γ₀ ∧ 0 ≤ Γ₁ ∧ 0 ≤ Γ₂ ∧ (∀ i : ι, ContinuousOn (fun y ↦ μ'' y i) (Icc 0 1)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (∀ i : ι, HasDerivAt (fun y ↦ μ y i) (μ' x i) x ∧
        HasDerivAt (fun y ↦ μ' y i) (μ'' x i) x) ∧ ‖μ x‖ ≤ Γ₀ ∧ ‖μ' x‖ ≤ Γ₁ ∧ ‖μ'' x‖ ≤ Γ₂
@[simp] lemma hasBoundedMeanDerivatives_iff {ι : Type*} [Fintype ι] {μ μ' μ'' : ℝ → ι → ℝ}
    {Γ₀ Γ₁ Γ₂ : ℝ} : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂ ↔ 0 ≤ Γ₀ ∧ 0 ≤ Γ₁ ∧ 0 ≤ Γ₂ ∧
      (∀ i : ι, ContinuousOn (fun y ↦ μ'' y i) (Icc 0 1)) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        (∀ i : ι, HasDerivAt (fun y ↦ μ y i) (μ' x i) x ∧ HasDerivAt (fun y ↦ μ' y i) (μ'' x i) x) ∧
        ‖μ x‖ ≤ Γ₀ ∧ ‖μ' x‖ ≤ Γ₁ ∧ ‖μ'' x‖ ≤ Γ₂ := Iff.rfl
/-- Assumption 5 (`asp_kernel`, repaired): symmetric nonnegative $C^2$ smoothing kernel $K$
supported on $[-1, 1]$ with $\int_{-1}^1 K = 1$, $0 \le K \le K_u$, $|K'| \le K_1$, and
$|K''| \le K_2$. -/
def IsSmoothingKernel (K K' K'' : ℝ → ℝ) (K_u K₁ K₂ : ℝ) : Prop :=
  0 < K_u ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ (∀ u : ℝ, K (-u) = K u) ∧ (∀ u : ℝ, 0 ≤ K u ∧ K u ≤ K_u) ∧
    (∀ u : ℝ, 1 ≤ |u| → K u = 0) ∧ (∫ u in (-1 : ℝ)..1, K u) = 1 ∧
    (∀ u : ℝ, HasDerivAt K (K' u) u) ∧ (∀ u : ℝ, HasDerivAt K' (K'' u) u) ∧ Continuous K'' ∧
    (∀ u : ℝ, |K' u| ≤ K₁) ∧ (∀ u : ℝ, |K'' u| ≤ K₂)
@[simp] lemma isSmoothingKernel_iff {K K' K'' : ℝ → ℝ} {K_u K₁ K₂ : ℝ} :
    IsSmoothingKernel K K' K'' K_u K₁ K₂ ↔ 0 < K_u ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ u : ℝ, K (-u) = K u) ∧ (∀ u : ℝ, 0 ≤ K u ∧ K u ≤ K_u) ∧ (∀ u : ℝ, 1 ≤ |u| → K u = 0) ∧
      (∫ u in (-1 : ℝ)..1, K u) = 1 ∧ (∀ u : ℝ, HasDerivAt K (K' u) u) ∧
      (∀ u : ℝ, HasDerivAt K' (K'' u) u) ∧ Continuous K'' ∧ (∀ u : ℝ, |K' u| ≤ K₁) ∧
      (∀ u : ℝ, |K'' u| ≤ K₂) := Iff.rfl
/-- Triweight smoothing kernel $K(u) = \frac{35}{32} (1 - u^2)^3 \mathbf{1}_{[-1, 1]}(u)$. -/
noncomputable def triweightKernel (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (35 / 32 : ℝ) * (1 - u ^ 2) ^ 3 else 0
/-- First derivative of `triweightKernel`. -/
noncomputable def triweightKernel' (u : ℝ) : ℝ :=
  if |u| ≤ 1 then -(105 / 16 : ℝ) * u * (1 - u ^ 2) ^ 2 else 0
/-- Second derivative of `triweightKernel`. -/
noncomputable def triweightKernel'' (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (105 / 16 : ℝ) * (5 * u ^ 2 - 1) * (1 - u ^ 2) else 0
private lemma hasDerivAt_if_abs_le_one {p p' : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (p' x) x)
    (hp1 : p 1 = 0) (hpm1 : p (-1) = 0) (hp'1 : p' 1 = 0) (hp'm1 : p' (-1) = 0) (u : ℝ) :
    HasDerivAt (fun x ↦ if |x| ≤ 1 then p x else 0) (if |u| ≤ 1 then p' u else 0) u := by
  let g : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then p x else 0
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · exact ((hp u).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds (abs_lt.mp hlt).1
      (abs_lt.mp hlt).2) fun x hx ↦ by simp [abs_le.mpr ⟨hx.1.le, hx.2.le⟩])).congr_deriv
      (by simp [hlt.le])
  · have hpu : p u = 0 ∧ p' u = 0 := by
      rcases (abs_eq (zero_le_one' ℝ)).mp heq with rfl | rfl <;> simp [hp1, hpm1, hp'1, hp'm1]
    have hle : ∀ x', ‖g x' - g u - (x' - u) • (0 : ℝ)‖ ≤ ‖p x' - p u - (x' - u) • (0 : ℝ)‖ :=
      fun x' ↦ by
        simp only [g, heq, le_rfl, ↓reduceIte, hpu.1, sub_zero, smul_zero]
        split_ifs; · exact le_rfl
        · simp only [norm_zero, norm_nonneg]
    exact (hasDerivAt_iff_tendsto.mpr (squeeze_zero (fun _ ↦ by positivity)
      (fun x' ↦ mul_le_mul_of_nonneg_left (hle x') (inv_nonneg.mpr (norm_nonneg _)))
      (hasDerivAt_iff_tendsto.mp (hpu.2 ▸ hp u)))).congr_deriv (by simp [heq, hpu.2])
  · exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun x (hx : 1 < |x|) ↦ by
        simp [not_le_of_gt hx])).congr_deriv (by simp [not_le_of_gt hgt])
/-- The triweight kernel satisfies Assumption 5 (`IsSmoothingKernel`) with
$K_u = 35/32$, $K_1 = 105/16$, and $K_2 = 105/4$. -/
theorem triweightKernel_isSmoothingKernel : IsSmoothingKernel triweightKernel
    triweightKernel' triweightKernel'' (35 / 32) (105 / 16) (105 / 4) := by
  have hp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (35 / 32 : ℝ) * (1 - y ^ 2) ^ 3)
      (-(105 / 16 : ℝ) * x * (1 - x ^ 2) ^ 2) x := fun x ↦
    (((((hasDerivAt_id' x).pow 2).const_sub 1).pow 3).const_mul (35 / 32 : ℝ)).congr_deriv
      (by dsimp only [Pi.pow_apply]; ring)
  have hp' : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -(105 / 16 : ℝ) * y * (1 - y ^ 2) ^ 2)
      ((105 / 16 : ℝ) * (5 * x ^ 2 - 1) * (1 - x ^ 2)) x := fun x ↦
    (((hasDerivAt_id' x).const_mul (-(105 / 16 : ℝ))).mul
      ((((hasDerivAt_id' x).pow 2).const_sub 1).pow 2)).congr_deriv
      (by dsimp only [Pi.pow_apply]; ring)
  refine ⟨by norm_num, by norm_num, by norm_num, fun u ↦ by simp [triweightKernel], fun u ↦ ?_,
    fun u hu ↦ ?_, ?_, fun u ↦ hasDerivAt_if_abs_le_one hp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) u, fun u ↦ hasDerivAt_if_abs_le_one hp' (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) u, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · by_cases h : |u| ≤ 1
    · have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
      have hc : 0 ≤ (1 - u ^ 2) ^ 3 ∧ (1 - u ^ 2) ^ 3 ≤ 1 :=
        ⟨pow_nonneg (by linarith) 3, pow_le_one₀ (by linarith) (by linarith [sq_nonneg u])⟩
      simp only [triweightKernel, h, ↓reduceIte]; constructor <;> linarith
    · simp only [triweightKernel, h, ↓reduceIte]; norm_num
  · rcases lt_or_eq_of_le hu with hlt | heq
    · simp [triweightKernel, not_le_of_gt hlt]
    · simp [triweightKernel, heq, show u ^ 2 = 1 by rw [← sq_abs, ← heq]; norm_num]
  · let F : ℝ → ℝ := fun u ↦ (35 / 32 : ℝ) * (u - u ^ 3 + (3 / 5) * u ^ 5 - (1 / 7) * u ^ 7)
    have hF : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((35 / 32 : ℝ) * (1 - u ^ 2) ^ 3) u := fun u _ ↦
      (((((hasDerivAt_id' u).sub ((hasDerivAt_id' u).pow 3)).add
        (((hasDerivAt_id' u).pow 5).const_mul (3 / 5 : ℝ))).sub
        (((hasDerivAt_id' u).pow 7).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ)).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ (35 / 32 : ℝ) * (1 - u ^ 2) ^ 3)
      fun u hu ↦ by rw [uIcc_of_le (by norm_num)] at hu; simp [triweightKernel, abs_le.mpr hu]]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((continuous_const.mul
      ((continuous_const.sub (continuous_pow 2)).pow 3)).intervalIntegrable (-1) 1)]; norm_num [F]
  · exact (by fun_prop : Continuous fun u : ℝ ↦ (105 / 16 : ℝ) * (5 * u ^ 2 - 1) *
      (1 - u ^ 2)).if_le continuous_const continuous_abs continuous_const fun u hu ↦ by
        simp [show u ^ 2 = 1 by rw [← sq_abs, hu, one_pow]]
  · by_cases h : |u| ≤ 1
    · have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith [abs_le.mp h]⟩
      have h1 : (1 - u ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      simp only [triweightKernel', h, ↓reduceIte, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 105 / 16), abs_sq]; nlinarith [sq_nonneg (1 - u ^ 2)]
    · simp only [triweightKernel', h, ↓reduceIte, abs_zero]; norm_num
  · by_cases h : |u| ≤ 1
    · have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith [abs_le.mp h]⟩
      have h5 : |5 * u ^ 2 - 1| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |1 - u ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [triweightKernel'', h, ↓reduceIte, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 105 / 16)]
      nlinarith [abs_nonneg (5 * u ^ 2 - 1), abs_nonneg (1 - u ^ 2)]
    · simp only [triweightKernel'', h, ↓reduceIte, abs_zero]; norm_num

/-! ### Lemma 14: Repaired interior kernel expectation bias -/

private lemma abs_taylor_remainder_le {μ μ' μ'' : ℝ → ℝ} {Γ₂ : ℝ} (c d : ℝ)
    (hc : c ∈ Icc (0 : ℝ) 1) (hcd : c + d ∈ Icc (0 : ℝ) 1)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt μ (μ' x) x ∧ HasDerivAt μ' (μ'' x) x)
    (hΓ₂ : ∀ x ∈ Icc (0 : ℝ) 1, |μ'' x| ≤ Γ₂) :
    |μ (c + d) - μ c - d * μ' c| ≤ (Γ₂ / 2) * d ^ 2 := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, c + s * d ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨by nlinarith [hc.1, hcd.1, hs.1, hs.2], by nlinarith [hc.2, hcd.2, hs.1, hs.2]⟩
  let f : ℝ → ℝ := fun s ↦ μ (c + s * d) - μ c - (s * d) * μ' c
  let f' : ℝ → ℝ := fun s ↦ d * (μ' (c + s * d) - μ' c)
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs ↦
    ((((hderiv _ (hmem s hs)).1.comp s
      (by simpa using ((hasDerivAt_id' s).mul_const d).const_add c)).sub_const (μ c)).sub
      (by simpa using (((hasDerivAt_id' s).mul_const d).mul_const (μ' c)))).congr_deriv
      (by dsimp only [f']; ring)
  obtain ⟨ξ, hξ, hC⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' zero_lt_one
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf s (Ioo_subset_Icc_self hs)) (fun s ↦ s ^ 2) (fun s ↦ 2 * s)
    (continuous_pow 2).continuousOn
    (fun s _ ↦ (hasDerivAt_pow 2 s).congr_deriv (by push_cast; ring))
  have hg : ∀ s ∈ Icc (0 : ℝ) ξ, HasDerivAt (fun t ↦ μ' (c + t * d)) (d * μ'' (c + s * d)) s :=
    fun s hs ↦ (((hderiv _ (hmem s ⟨hs.1, hs.2.trans hξ.2.le⟩)).2).comp s
      (by simpa using ((hasDerivAt_id' s).mul_const d).const_add c)).congr_deriv (by ring)
  obtain ⟨η, hη, hL⟩ := exists_hasDerivAt_eq_slope (fun t ↦ μ' (c + t * d))
    (fun s ↦ d * μ'' (c + s * d)) hξ.1 (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg s (Ioo_subset_Icc_self hs))
  have hval : μ (c + d) - μ c - d * μ' c = (μ'' (c + η * d) / 2) * d ^ 2 := by
    dsimp only [f, f'] at hC
    simp only [one_pow, zero_pow two_ne_zero, one_mul, zero_mul, add_zero, sub_self, sub_zero]
      at hC hL
    rw [eq_div_iff hξ.1.ne'] at hL; rw [← hL] at hC
    exact mul_right_cancel₀ hξ.1.ne' (by linarith)
  rw [hval, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sq]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hΓ₂ _ (hmem η ⟨hη.1.le, (hη.2.trans hξ.2).le⟩)) zero_le_two) (sq_nonneg d)
private lemma kernel_integral_symm_mul_eq_zero {K : ℝ → ℝ} (hSymm : ∀ u, K (-u) = K u)
    (hCont : Continuous K) : (∫ u in (-1 : ℝ)..1, u * K u) = 0 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_id.mul hCont).intervalIntegrable (μ := volume) (-1) 0)
    ((continuous_id.mul hCont).intervalIntegrable (μ := volume) 0 1)).symm
  have hneg := intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ u * K u) (a := 0) (b := 1)
  simp only [neg_zero, neg_mul, hSymm, intervalIntegral.integral_neg] at hneg
  dsimp only [Pi.mul_apply, id_eq] at hsplit; linarith
/-- Repaired kernel-bias prefactor $\mathcal{C}^{\mathrm{ker}} = \frac{\Gamma_2}{2} +
\frac{\Gamma_2 K_u + 2 \Gamma_1 K_1 + \Gamma_0 K_2}{12}$. -/
noncomputable def kernelMeanBiasConst (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ) : ℝ :=
  Γ₂ / 2 + (Γ₂ * K_u + 2 * Γ₁ * K₁ + Γ₀ * K₂) / 12
lemma kernelMeanBiasConst_def (Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ) : kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ =
    Γ₂ / 2 + (Γ₂ * K_u + 2 * Γ₁ * K₁ + Γ₀ * K₂) / 12 := rfl
/-- Expectation identity $\mathbb{E}[\widehat{\mu}^{\mathrm{ker}}_{t;i}] =
\sum_{s=0}^T w(s, t) \mu^\star_{s;i}$. -/
theorem kernelEmpiricalMean_expectation {Ω X ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K : ℝ → ℝ) (h : ℝ) (ϕ : X → ι → ℝ) {T : ℕ} {x : Fin (T + 1) → Ω → X}
    {μStar : Fin (T + 1) → ι → ℝ} (t : Fin (T + 1)) (i : ι)
    (hInt : ∀ s, Integrable (fun ω ↦ ϕ (x s ω) i) P)
    (hMean : ∀ s, ∫ ω, ϕ (x s ω) i ∂P = μStar s i) :
    ∫ ω, kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t i ∂P =
      ∑ s : Fin (T + 1), kernelWeight K T h s t * μStar s i := by
  simp_rw [kernelEmpiricalMean_apply]
  rw [integral_finsetSum Finset.univ fun s _ ↦ (hInt s).const_mul _]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, hMean s]

section KernelBias
variable {ι : Type*} [Fintype ι] {μ μ' μ'' : ℝ → ι → ℝ} {Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ} {K K' K'' : ℝ → ℝ}
/-- Continuous convolution bias $\mathcal{A} \le \frac{\Gamma_2}{2} h^2$ of Lemma 14 at interior
points $h \le t / T \le 1 - h$. -/
theorem kernel_bias_continuous (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) {T : ℕ} {h : ℝ} (hh₀ : 0 < h)
    (t : Fin (T + 1)) (ht_lo : h ≤ (t : ℝ) / T) (ht_hi : (t : ℝ) / T ≤ 1 - h) :
    ‖μ ((t : ℝ) / T) - (fun i ↦ ∫ x in (0 : ℝ)..1, (1 / h) * K ((x - (t : ℝ) / T) / h) * μ x i)‖ ≤
      (Γ₂ / 2) * h ^ 2 := by
  obtain ⟨_, _, hΓ₂, _, hμd⟩ := hDer
  obtain ⟨_, _, _, hSymm, hBdd, hSupp, hUnit, hKd, _, _, _, _⟩ := hKer
  set c : ℝ := (t : ℝ) / T
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨hh₀.le.trans ht_lo, ht_hi.trans (by linarith)⟩
  have hK_cont : Continuous K := continuous_iff_continuousAt.mpr fun u ↦ (hKd u).continuousAt
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  let g : ℝ → ℝ := fun x ↦ (1 / h) * K ((x - c) / h) * μ x i
  have hμ_cont : ContinuousOn (fun x ↦ μ x i) (Icc 0 1) := fun x hx ↦
    ((hμd x hx).1 i).1.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable g volume 0 1 := ((continuousOn_const.mul (hK_cont.comp
    (by fun_prop)).continuousOn).mul hμ_cont).intervalIntegrable_of_Icc zero_le_one
  have hsub_i : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g volume a b :=
    fun a b ha hab hb ↦ hint.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  have hzero : ∀ a b, a ≤ b → (∀ x ∈ Ioc a b, h ≤ |x - c|) → (∫ x in a..b, g x) = 0 :=
    fun a b hab hout ↦ by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hge : 1 ≤ |(x - c) / h| := by
        rw [abs_div, abs_of_pos hh₀, one_le_div hh₀]; exact hout x hx
      dsimp only [g]; rw [hSupp _ hge]; ring
  have hc1 : 0 ≤ c - h := sub_nonneg.mpr ht_lo; have hc2 : c - h ≤ c + h := by linarith
  have hc3 : c + h ≤ 1 := by linarith
  have hleft0 := hzero 0 (c - h) hc1 fun x hx ↦ by
    rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
  have hright0 := hzero (c + h) 1 hc3 fun x hx ↦ by
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have hsplit : (∫ x in (0 : ℝ)..1, g x) = ∫ x in (c - h)..(c + h), g x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hsub_i 0 (c - h) le_rfl hc1 (hc2.trans hc3)) (hsub_i (c - h) (c + h) hc1 hc2 hc3)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hsub_i 0 (c + h) le_rfl (hc1.trans hc2) hc3) (hsub_i (c + h) 1 (hc1.trans hc2) hc3 le_rfl)
    linarith
  have hchg : (∫ x in (c - h)..(c + h), g x) = ∫ u in (-1 : ℝ)..1, K u * μ (c + h * u) i := by
    have hs := intervalIntegral.smul_integral_comp_mul_add g h c (a := -1) (b := 1)
    rw [show h * (-1) + c = c - h by ring, show h * 1 + c = c + h by ring, smul_eq_mul,
      ← intervalIntegral.integral_const_mul] at hs
    rw [← hs]; refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp only [g]
    rw [show (h * u + c - c) / h = u by field_simp [hh₀.ne']; ring,
      show h * u + c = c + h * u by ring]; field_simp [hh₀.ne']
  have hlin : (∫ u in (-1 : ℝ)..1, K u * (μ c i + h * u * μ' c i)) = μ c i := by
    have hKi : IntervalIntegrable K volume (-1) 1 := hK_cont.intervalIntegrable (-1) 1
    have huKi : IntervalIntegrable (fun u ↦ u * K u) volume (-1) 1 :=
      (continuous_id.mul hK_cont).intervalIntegrable (-1) 1
    rw [show (fun u : ℝ ↦ K u * (μ c i + h * u * μ' c i)) =
        fun u ↦ (μ c i * K u) + (h * μ' c i) * (u * K u) by ext u; ring,
      intervalIntegral.integral_add (hKi.const_mul _) (huKi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hUnit, kernel_integral_symm_mul_eq_zero hSymm hK_cont]; ring
  have hI1 : IntervalIntegrable (fun u ↦ K u * μ (c + h * u) i) volume (-1) 1 :=
    (hK_cont.continuousOn.mul (hμ_cont.comp (by fun_prop) fun u hu ↦
      ⟨by nlinarith [hu.1, ht_lo, hh₀],
        by nlinarith [hu.2, ht_hi, hh₀]⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hI2 : IntervalIntegrable (fun u ↦ K u * (μ c i + h * u * μ' c i)) volume (-1) 1 :=
    (hK_cont.mul (continuous_const.add ((continuous_const.mul continuous_id).mul
      continuous_const))).intervalIntegrable (-1) 1
  have hdiff : μ c i - ∫ x in (0 : ℝ)..1, g x =
      -(∫ u in (-1 : ℝ)..1, K u * (μ (c + h * u) i - μ c i - h * u * μ' c i)) := by
    symm; rw [hsplit, hchg, intervalIntegral.integral_congr
      (g := fun u ↦ K u * μ (c + h * u) i - K u * (μ c i + h * u * μ' c i)) fun _ _ ↦ by ring,
      intervalIntegral.integral_sub hI1 hI2, hlin]; ring
  rw [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_neg]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    ((intervalIntegral.integral_mono_on (by norm_num)
      ((hI1.sub hI2).abs.congr fun u _ ↦ congr_arg abs (by ring))
      ((continuous_const.mul hK_cont).intervalIntegrable (-1) 1)
      (g := fun u ↦ ((Γ₂ / 2) * h ^ 2) * K u) fun u hu ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const_mul, hUnit, mul_one]))
  have hrem := abs_taylor_remainder_le c (h * u) hc_mem
    ⟨by nlinarith [hu.1, ht_lo, hh₀], by nlinarith [hu.2, ht_hi, hh₀]⟩
    (fun x hx ↦ (hμd x hx).1 i) fun x hx ↦ (norm_le_pi_norm (μ'' x) i).trans (hμd x hx).2.2.2
  rw [mul_pow] at hrem; rw [abs_mul, abs_of_nonneg (hBdd u).1]
  exact (mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sq_nonneg h) (by nlinarith [hu.1, hu.2])) (by positivity)))
    (hBdd u).1).trans_eq (by ring)
/-- Quadrature discretization error
$\mathcal{B} \le \frac{\Gamma_2 K_u h^{-1} + 2 \Gamma_1 K_1 h^{-2} + \Gamma_0 K_2 h^{-3}}{12 T^2}$
of Lemma 14 at interior points $h \le t / T \le 1 - h$. -/
theorem kernel_bias_trapezoidal (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh₀ : 0 < h)
    (t : Fin (T + 1)) (ht_lo : h ≤ (t : ℝ) / T) (ht_hi : (t : ℝ) / T ≤ 1 - h) :
    ‖(fun i ↦ ∫ x in (0 : ℝ)..1, (1 / h) * K ((x - (t : ℝ) / T) / h) * μ x i) -
        (fun i ↦ ∑ s : Fin (T + 1), kernelWeight K T h s t * μ ((s : ℝ) / T) i)‖ ≤
      (Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹) / (12 * (T : ℝ) ^ 2) := by
  obtain ⟨hΓ₀, hΓ₁, hΓ₂, hμ''c, hμd⟩ := hDer
  obtain ⟨hKu, hK₁, hK₂, _, hBdd, hSupp, _, hKd, hK'd, hK''c, hK'b, hK''b⟩ := hKer
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  set c : ℝ := (t : ℝ) / T
  set M : ℝ := Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹
  have hK_cont : Continuous K := continuous_iff_continuousAt.mpr fun u ↦ (hKd u).continuousAt
  have hK'_cont : Continuous K' := continuous_iff_continuousAt.mpr fun u ↦ (hK'd u).continuousAt
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  let f : ℝ → ℝ := fun x ↦ (1 / h) * K ((x - c) / h) * μ x i
  let f' : ℝ → ℝ := fun x ↦
    (1 / h ^ 2) * K' ((x - c) / h) * μ x i + (1 / h) * K ((x - c) / h) * μ' x i
  let f'' : ℝ → ℝ := fun x ↦ (1 / h ^ 3) * K'' ((x - c) / h) * μ x i +
    2 * (1 / h ^ 2) * K' ((x - c) / h) * μ' x i + (1 / h) * K ((x - c) / h) * μ'' x i
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y - c) / h) (1 / h) x := fun x ↦ by
    simpa [one_div] using ((hasDerivAt_id' x).sub_const c).div_const h
  have hf_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x hx ↦
    ((((hKd _).comp x (hu x)).const_mul (1 / h)).mul ((hμd x hx).1 i).1).congr_deriv
      (by simp only [Function.comp_apply, f']; ring)
  have hf'_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x := fun x hx ↦
    (((((hK'd _).comp x (hu x)).const_mul (1 / h ^ 2)).mul ((hμd x hx).1 i).1).add
      ((((hKd _).comp x (hu x)).const_mul (1 / h)).mul ((hμd x hx).1 i).2)).congr_deriv
      (by simp only [Function.comp_apply, f'']; ring)
  have hf''_int : IntervalIntegrable f'' volume 0 1 :=
    ((((continuousOn_const.mul (hK''c.comp (by fun_prop)).continuousOn).mul
      (fun x hx ↦ ((hμd x hx).1 i).1.continuousAt.continuousWithinAt)).add
      ((continuousOn_const.mul (hK'_cont.comp (by fun_prop)).continuousOn).mul
        (fun x hx ↦ ((hμd x hx).1 i).2.continuousAt.continuousWithinAt))).add
      ((continuousOn_const.mul (hK_cont.comp (by fun_prop)).continuousOn).mul
        (hμ''c i))).intervalIntegrable_of_Icc zero_le_one
  have hmul : ∀ {a b d B D : ℝ}, 0 ≤ a → |b| ≤ B → |d| ≤ D → |a * b * d| ≤ D * B * a :=
    fun ha hb hd ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hb ha) hd (abs_nonneg _)
        (mul_nonneg ha ((abs_nonneg _).trans hb))).trans_eq (by ring)
  have hf''_bnd : ∀ x ∈ Icc (0 : ℝ) 1, |f'' x| ≤ M := fun x hx ↦ by
    set u : ℝ := (x - c) / h
    have ht1 := hmul (show 0 ≤ 1 / h ^ 3 by positivity) (hK''b u)
      ((norm_le_pi_norm (μ x) i).trans (hμd x hx).2.1)
    have ht2 := hmul (show 0 ≤ 2 * (1 / h ^ 2) by positivity) (hK'b u)
      ((norm_le_pi_norm (μ' x) i).trans (hμd x hx).2.2.1)
    have ht3 := hmul (B := K_u) (show 0 ≤ 1 / h by positivity)
      (abs_of_nonneg (hBdd u).1 ▸ (hBdd u).2)
      ((norm_le_pi_norm (μ'' x) i).trans (hμd x hx).2.2.2)
    dsimp only [f'', M]; simp only [one_div] at ht1 ht2 ht3 ⊢
    linarith [abs_add_le ((h ^ 3)⁻¹ * K'' u * μ x i + 2 * (h ^ 2)⁻¹ * K' u * μ' x i)
      (h⁻¹ * K u * μ'' x i), abs_add_le ((h ^ 3)⁻¹ * K'' u * μ x i) (2 * (h ^ 2)⁻¹ * K' u * μ' x i)]
  have hf0 : f 0 = 0 := by
    have hge : 1 ≤ |(0 - c) / h| := by
      rw [zero_sub, abs_div, abs_neg, abs_of_pos hh₀, abs_of_nonneg (hh₀.le.trans ht_lo),
        one_le_div hh₀]
      exact ht_lo
    dsimp only [f]; rw [hSupp _ hge]; ring
  have hf1 : f 1 = 0 := by
    have hge : 1 ≤ |(1 - c) / h| := by
      rw [abs_div, abs_of_pos hh₀, abs_of_nonneg (by linarith), one_le_div hh₀]; linarith
    dsimp only [f]; rw [hSupp _ hge]; ring
  have hsum_eq : (∑ s : Fin (T + 1), kernelWeight K T h s t * μ ((s : ℝ) / T) i) =
      intervalIntegral.compositeTrapezoidal f 0 1 T := by
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 1 (Nat.ne_of_gt hT),
      intervalIntegral.trapezoidalStep_def, hf0, hf1]
    simp only [sub_zero, add_zero, zero_div, zero_add]
    have hnode : ∀ k : ℕ, intervalIntegral.trapezoidalNode 0 1 T k = (k : ℝ) / T := fun k ↦ by
      rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]; ring
    have hterm : ∀ s : Fin (T + 1), kernelWeight K T h s t * μ ((s : ℝ) / T) i =
        (1 / (T : ℝ)) * f ((s : ℝ) / T) := fun s ↦ by
      rw [kernelWeight_def]; dsimp only [f, c]
      rw [show ((s : ℝ) - (t : ℝ)) / ((T : ℝ) * h) = ((s : ℝ) / T - (t : ℝ) / T) / h by
        field_simp [hTp.ne', hh₀.ne']]; ring
    simp_rw [hnode, hterm, ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_range (fun k : ℕ ↦ f ((k : ℝ) / T))]
    refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (by linarith [(Finset.mem_Ico.mp hk).2])) fun k hk hnot ↦ ?_).symm
    have hk_lt : k < T + 1 := Finset.mem_range.mp hk
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
    rcases hnot with hk0 | hkT
    · obtain rfl : k = 0 := by omega
      simpa using hf0
    · obtain rfl : k = T := by omega
      rw [div_self hTp.ne']; exact hf1
  rw [Pi.sub_apply, Real.norm_eq_abs, hsum_eq]
  exact (intervalIntegral.abs_integral_sub_compositeTrapezoidal_le zero_le_one hT hf_d hf'_d
    hf''_int hf''_bnd).trans_eq (by ring)
/-- Lemma 14 (`lem_ker_exp`, repaired at interior times $h \le t / T \le 1 - h$): expected kernel
bias bound combining continuous bias $\mathcal{A}$ and trapezoidal error $\mathcal{B}$. -/
theorem kernel_expectation_bias {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) {T : ℕ} (hT : 1 ≤ T) {h : ℝ} (hh₀ : 0 < h)
    (t : Fin (T + 1)) (ht_lo : h ≤ (t : ℝ) / T) (ht_hi : (t : ℝ) / T ≤ 1 - h) {ϕ : X → ι → ℝ}
    {x : Fin (T + 1) → Ω → X} (hInt : ∀ s i, Integrable (fun ω ↦ ϕ (x s ω) i) P)
    (hMean : ∀ s i, ∫ ω, ϕ (x s ω) i ∂P = μ ((s : ℝ) / T) i) :
    ‖μ ((t : ℝ) / T) - (fun i ↦ ∫ ω, kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t i ∂P)‖ ≤
      (Γ₂ / 2) * h ^ 2 +
        (Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹) / (12 * (T : ℝ) ^ 2) := by
  rw [show (fun i ↦ ∫ ω, kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t i ∂P) =
      fun i ↦ ∑ s : Fin (T + 1), kernelWeight K T h s t * μ ((s : ℝ) / T) i from
    funext fun i ↦ kernelEmpiricalMean_expectation K h ϕ t i (fun s ↦ hInt s i) (fun s ↦ hMean s i)]
  set I : ι → ℝ := fun i ↦ ∫ y in (0 : ℝ)..1, (1 / h) * K ((y - (t : ℝ) / T) / h) * μ y i
  set S : ι → ℝ := fun i ↦ ∑ s : Fin (T + 1), kernelWeight K T h s t * μ ((s : ℝ) / T) i
  exact ((by abel_nf : ‖μ ((t : ℝ) / T) - S‖ = ‖(μ ((t : ℝ) / T) - I) + (I - S)‖).trans_le
    (norm_add_le _ _)).trans (add_le_add (kernel_bias_continuous hDer hKer hh₀ t ht_lo ht_hi)
    (kernel_bias_trapezoidal hDer hKer hT hh₀ t ht_lo ht_hi))
end KernelBias

/-! ### Lemmas 15 & 16 and Proposition 4: Sub-gamma kernel concentration & backward deviation -/

/-- Sub-gamma deviation prefactor $C_{\mathrm{dev}}(v_0) = \sqrt{8 v_0}$. -/
noncomputable def kernelDevConst (v₀ : ℝ) : ℝ := sqrt (8 * v₀)
lemma kernelDevConst_def (v₀ : ℝ) : kernelDevConst v₀ = sqrt (8 * v₀) := rfl
private lemma measureReal_compl_iUnion_ge {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {bad : ι → Set Ω} {target : Set Ω} {b : ℝ}
    (hmeas : ∀ i, NullMeasurableSet (bad i) P) (hb : ∀ i, P.real (bad i) ≤ b)
    (hsub : (⋃ i, bad i)ᶜ ⊆ target) : 1 - (Fintype.card ι : ℝ) * b ≤ P.real target := by
  have hu : P.real (⋃ i, bad i) ≤ (Fintype.card ι : ℝ) * b :=
    ((measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum fun i _ ↦ hb i)).trans_eq
      (by simp)
  have hc : P.real (⋃ i, bad i)ᶜ = 1 - P.real (⋃ i, bad i) := by
    rw [measureReal_compl₀ (NullMeasurableSet.iUnion hmeas), probReal_univ]
  linarith [measureReal_mono hsub (measure_ne_top P _)]
private lemma subGamma_integrable_and_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {m : ℝ} {v c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF (fun ω ↦ Y ω - m) v c P) : Integrable Y P ∧ ∫ ω, Y ω ∂P = m := by
  have hi : Integrable Y P :=
    (h.integrable.add (integrable_const m)).congr (.of_forall fun _ ↦ by simp)
  have hz := h.integral_eq_zero
  rw [integral_sub hi (integrable_const m), integral_const, probReal_univ, one_smul] at hz
  exact ⟨hi, sub_eq_zero.mp hz⟩
private lemma kernel_bias_at_rpow_neg_quarter {Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ}
    (hΓ₀ : 0 ≤ Γ₀) (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) (hKu : 0 < K_u) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {T : ℕ} (hT : 1 ≤ T) :
    let h := (T : ℝ) ^ (-1 / 4 : ℝ)
    (Γ₂ / 2) * h ^ 2 + (Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹) /
      (12 * (T : ℝ) ^ 2) ≤ kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ / (T : ℝ) ^ (1 / 4 : ℝ) := by
  intro h; have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT; have hh : 0 < h := rpow_pos_of_pos hTp _
  have hh_inv : h = 1 / (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div, ← rpow_neg hTp.le]; dsimp [h]; congr 1; ring
  have hh1 : h ≤ 1 := hh_inv ▸ div_le_one_of_le₀
    (one_le_rpow (Nat.one_le_cast.mpr hT) (by norm_num)) (by positivity)
  have hhT : h ^ 4 * (T : ℝ) = 1 := by
    rw [← rpow_natCast h 4, ← rpow_mul hTp.le, show (-1 / 4 : ℝ) * (4 : ℕ) = -1 by norm_num,
      rpow_neg_one, inv_mul_cancel₀ hTp.ne']
  have hpow : ∀ k : ℕ, 1 ≤ k → h ^ k ≤ h := fun k hk ↦ by
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    rw [pow_add, pow_one]; exact mul_le_of_le_one_right hh.le (pow_le_one₀ hh.le hh1)
  have hquad : (Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹) /
      (12 * (T : ℝ) ^ 2) = (Γ₂ * K_u * h ^ 7 + 2 * Γ₁ * K₁ * h ^ 6 + Γ₀ * K₂ * h ^ 5) / 12 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    calc (Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹) * 12
        = (Γ₂ * K_u * h⁻¹ + 2 * Γ₁ * K₁ * (h ^ 2)⁻¹ + Γ₀ * K₂ * (h ^ 3)⁻¹) *
            (12 * (h ^ 8 * (T : ℝ) ^ 2)) := by
          rw [show h ^ 8 * (T : ℝ) ^ 2 = (h ^ 4 * (T : ℝ)) ^ 2 by ring, hhT]; ring
      _ = (Γ₂ * K_u * h ^ 7 + 2 * Γ₁ * K₁ * h ^ 6 + Γ₀ * K₂ * h ^ 5) * (12 * (T : ℝ) ^ 2) := by
          field_simp [hh.ne']
  rw [hquad, div_eq_mul_one_div (kernelMeanBiasConst _ _ _ _ _ _), ← hh_inv,
    kernelMeanBiasConst_def]
  nlinarith [mul_le_mul_of_nonneg_left (hpow 2 (by omega)) hΓ₂,
    mul_le_mul_of_nonneg_left (hpow 7 (by omega)) (mul_nonneg hΓ₂ hKu.le),
    mul_le_mul_of_nonneg_left (hpow 6 (by omega)) (mul_nonneg (mul_nonneg zero_le_two hΓ₁) hK₁),
    mul_le_mul_of_nonneg_left (hpow 5 (by omega)) (mul_nonneg hΓ₀ hK₂)]

section KernelConcentration
variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P] [Fintype ι]
/-- Lemma 15 (`lem_ker_dev`, repaired via `HasTwoSidedSubGammaMGF`): concentration of the
kernel-averaged estimator around its expectation under independent sub-gamma observations. -/
theorem kernel_mean_deviation (hp : 2 ≤ Fintype.card ι) {T : ℕ} (hT : 1 ≤ T) {h K_u : ℝ}
    (hh : 0 < h) (hKu : 0 < K_u) {K : ℝ → ℝ} (hKb : ∀ u, |K u| ≤ K_u) {ϕ : X → ι → ℝ}
    (hϕ : ∀ i, Measurable (fun z ↦ ϕ z i)) {x : Fin (T + 1) → Ω → X} {μStar : Fin (T + 1) → ι → ℝ}
    (hIndep : iIndepFun x P) {v₀ c₀ : ℝ≥0} (hv₀ : 0 < v₀)
    (hSub : ∀ s i, HasTwoSidedSubGammaMGF (fun ω ↦ ϕ (x s ω) i - μStar s i) v₀ c₀ P)
    (t : Fin (T + 1)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hT_sub : 2 * ((c₀ : ℝ) ^ 2 / (v₀ : ℝ)) * (τ + 1) * log (Fintype.card ι) ≤ (T : ℝ)) :
    1 - 2 * (Fintype.card ι : ℝ) ^ (-τ) ≤
      P.real {ω | ‖kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t -
          fun i ↦ ∫ ω', kernelEmpiricalMean K h ϕ (fun s ↦ x s ω') t i ∂P‖ ≤
        kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log (Fintype.card ι)) /
          ((T : ℝ) ^ (1 / 2 : ℝ) * h)} := by
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT; have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hv₀' : (0 : ℝ) < v₀ := hv₀
  have hTh : ((T : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = T := by
    rw [← rpow_natCast, ← rpow_mul hTp.le]; norm_num
  set p : ℝ := (Fintype.card ι : ℝ)
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp; have hlp : 0 < log p := log_pos (by linarith)
  set δ := kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log p) / ((T : ℝ) ^ (1 / 2 : ℝ) * h)
  have hδ : 0 < δ := by dsimp [δ]; rw [kernelDevConst_def]; positivity
  have hIM := fun s i ↦ subGamma_integrable_and_mean (hSub s i)
  have hw_le : ∀ s, |kernelWeight K T h s t| ≤ K_u / ((T : ℝ) * h) := fun s ↦ by
    rw [kernelWeight_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((T : ℝ) * h))]
    exact (mul_le_mul_of_nonneg_left (hKb _) (by positivity)).trans_eq (by ring)
  set vt : ℝ≥0 := toNNReal (2 * K_u ^ 2 * (v₀ : ℝ) / ((T : ℝ) * h ^ 2))
  set ct : ℝ≥0 := toNNReal (K_u * (c₀ : ℝ) / ((T : ℝ) * h))
  have hvt : (vt : ℝ) = 2 * K_u ^ 2 * (v₀ : ℝ) / ((T : ℝ) * h ^ 2) :=
    coe_toNNReal _ (by positivity)
  have hct : (ct : ℝ) = K_u * (c₀ : ℝ) / ((T : ℝ) * h) := coe_toNNReal _ (by positivity)
  let Z : ι → Ω → ℝ := fun i ω ↦
    ∑ s : Fin (T + 1), kernelWeight K T h s t * (ϕ (x s ω) i - μStar s i)
  have hZ_eq : ∀ i ω, kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t i -
      (∫ ω', kernelEmpiricalMean K h ϕ (fun s ↦ x s ω') t i ∂P) = Z i ω := fun i ω ↦ by
    rw [kernelEmpiricalMean_expectation K h ϕ t i (fun s ↦ (hIM s i).1) (fun s ↦ (hIM s i).2),
      kernelEmpiricalMean_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hZ_sg : ∀ i, HasTwoSidedSubGammaMGF (Z i) vt ct P := fun i ↦ by
    refine (HasTwoSidedSubGammaMGF.sum_of_iIndepFun
      (hIndep.comp (fun s z ↦ kernelWeight K T h s t * (ϕ z i - μStar s i))
        fun s ↦ ((hϕ i).sub measurable_const).const_mul _) (s := Finset.univ)
      fun s _ ↦ (hSub s i).const_mul (kernelWeight K T h s t)).mono (NNReal.coe_le_coe.mp ?_)
      (Finset.sup_le fun s _ ↦ NNReal.coe_le_coe.mp ?_)
    · rw [hvt, NNReal.coe_sum]
      have hterm : ∀ s : Fin (T + 1), ((‖kernelWeight K T h s t‖₊ ^ 2 * v₀ : ℝ≥0) : ℝ) ≤
          (K_u / ((T : ℝ) * h)) ^ 2 * (v₀ : ℝ) := fun s ↦ by
        push_cast; rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw_le s) 2) hv₀'.le
      refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      rw [show ((T : ℝ) + 1) * ((K_u / ((T : ℝ) * h)) ^ 2 * (v₀ : ℝ)) =
        ((T : ℝ) + 1) / T * (K_u ^ 2 * (v₀ : ℝ) / ((T : ℝ) * h ^ 2)) by
          field_simp [hTp.ne', hh.ne']]
      exact (mul_le_mul_of_nonneg_right (((div_le_iff₀ hTp).mpr (by linarith)) :
        ((T : ℝ) + 1) / T ≤ 2) (by positivity)).trans_eq (by ring)
    · rw [hct]; push_cast; rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hw_le s) c₀.2).trans_eq (div_mul_eq_mul_div _ _ _)
  have hcδ : (ct : ℝ) * δ ≤ vt := by
    rw [hct, hvt]
    have hsq : ((c₀ : ℝ) * kernelDevConst (v₀ : ℝ) * sqrt ((τ + 1) * log p) /
        (T : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * (v₀ : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, kernelDevConst_def, sq_sqrt (by positivity),
        sq_sqrt (by positivity), hTh, div_le_iff₀ hTp]
      nlinarith [mul_le_mul_of_nonneg_left hT_sub (show (0 : ℝ) ≤ 4 * (v₀ : ℝ) ^ 2 by positivity),
        show 4 * (v₀ : ℝ) ^ 2 * (2 * ((c₀ : ℝ) ^ 2 / (v₀ : ℝ)) * (τ + 1) * log p) =
          (c₀ : ℝ) ^ 2 * (8 * (v₀ : ℝ)) * ((τ + 1) * log p) by field_simp [hv₀'.ne']; ring]
    exact (by dsimp [δ]; field_simp [hTp.ne', hh.ne'] : K_u * (c₀ : ℝ) / ((T : ℝ) * h) * δ =
      (K_u ^ 2 / ((T : ℝ) * h ^ 2)) * ((c₀ : ℝ) * kernelDevConst (v₀ : ℝ) *
        sqrt ((τ + 1) * log p) / (T : ℝ) ^ (1 / 2 : ℝ))).trans_le
      ((mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
        (by positivity) hsq) (by positivity)).trans_eq (by ring))
  have htail : ∀ i, P.real {ω | δ ≤ |Z i ω|} ≤ 2 * p ^ (-(τ + 1)) := fun i ↦ by
    refine ((hZ_sg i).measureReal_abs_ge_le hδ.le).trans ?_
    rw [rpow_def_of_pos (by linarith : 0 < p), show log p * -(τ + 1) = -((τ + 1) * log p) by ring]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two
    have hδ2 : δ ^ 2 = 4 * (vt : ℝ) * ((τ + 1) * log p) := by
      dsimp only [δ]; rw [hvt, div_pow, mul_pow, mul_pow, mul_pow, kernelDevConst_def,
        sq_sqrt (by positivity), sq_sqrt (by positivity), hTh]; field_simp [hTp.ne', hh.ne']; ring
    have hvtp : 0 < (vt : ℝ) := by rw [hvt]; positivity
    rw [neg_div, neg_le_neg_iff]
    exact (by rw [hδ2]; field_simp [hvtp.ne'] : (τ + 1) * log p = δ ^ 2 / (4 * (vt : ℝ))).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  refine (?_ : 1 - 2 * p ^ (-τ) = 1 - p * (2 * p ^ (-(τ + 1)))).trans_le
    (measureReal_compl_iUnion_ge (fun i ↦ (hZ_sg i).right.aemeasurable.norm.nullMeasurable
      measurableSet_Ici) htail fun ω hω ↦ ?_)
  · have hp1 : p * p ^ (-(τ + 1)) = p ^ (-τ) := by
      nth_rw 1 [← rpow_one p]; rw [← rpow_add (by linarith : 0 < p)]; congr 1; ring
    rw [← mul_left_comm, hp1]
  · simp only [mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq] at hω ⊢
    exact (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs, hZ_eq]; exact (lt_of_not_ge (hω i)).le

omit [IsProbabilityMeasure P] in
private lemma back_good_event_of_mean_error {μK : Ω → ι → ℝ} {μS θStar : ι → ℝ}
    {R : Set (ι → ℝ)} {FStarTilde : (ι → ℝ) → (ι → ℝ)} {b ε L α : ℝ} (hε : 0 ≤ ε)
    (hKM : ∀ i, AEMeasurable (fun ω ↦ μK ω i) P) (hErr : 1 - b ≤ P.real {ω | ‖μK ω - μS‖ ≤ ε})
    (hLip : IsLocallyLipschitzBackMap R μS L α FStarTilde) (hμR : μS ∈ R)
    (hKerR : ∀ᵐ ω ∂P, μK ω ∈ R) (hε_α : ε ≤ α) :
    ∃ E : Set Ω, NullMeasurableSet E P ∧ 1 - b ≤ P.real E ∧ E ⊆ {ω |
      ‖μK ω - μS‖ ≤ ε ∧ ‖μK ω - μS‖ ≤ α ∧
      ‖θStar - FStarTilde (μK ω)‖ ≤ backwardApproxBias θStar FStarTilde μS + L * ε} := by
  have ⟨hL, hα, hLipB⟩ := hLip
  let E₁ : Set Ω := {ω | ‖μK ω - μS‖ ≤ ε}; let E₂ : Set Ω := {ω | μK ω ∈ R}
  have hE₁_nm : NullMeasurableSet E₁ P := by
    rw [show E₁ = ⋂ i : ι, {ω | |μK ω i - μS i| ≤ ε} by
      ext ω; simp [E₁, pi_norm_le_iff_of_nonneg hε]]
    exact .iInter fun i ↦ ((hKM i).sub_const _).norm.nullMeasurable measurableSet_Iic
  have hE₂c : P E₂ᶜ = 0 := hKerR
  have hP_eq : P.real (E₁ ∩ E₂) = P.real E₁ := by
    have hu : P E₁ ≤ P (E₁ ∩ E₂) + P E₂ᶜ :=
      (measure_mono fun ω hω ↦ by_cases (fun h2 : ω ∈ E₂ ↦ Or.inl ⟨hω, h2⟩) Or.inr).trans
        (measure_union_le _ _)
    rw [hE₂c, add_zero] at hu
    rw [measureReal_def, measureReal_def, le_antisymm (measure_mono inter_subset_left) hu]
  refine ⟨E₁ ∩ E₂, hE₁_nm.inter (compl_compl E₂ ▸ (NullMeasurableSet.of_null hE₂c).compl),
    hErr.trans_eq hP_eq.symm, fun ω ⟨hω₁, hω₂⟩ ↦ ⟨hω₁, hω₁.trans hε_α, ?_⟩⟩
  have hls := hLipB (μK ω) hω₂ (hω₁.trans hε_α) μS hμR (by rw [sub_self, norm_zero]; exact hα.le)
  exact ((by abel_nf : ‖θStar - FStarTilde (μK ω)‖ =
      ‖(θStar - FStarTilde μS) + (FStarTilde μS - FStarTilde (μK ω))‖).trans_le
    (norm_add_le _ _)).trans ((by rw [backwardApproxBias_def, norm_sub_rev (FStarTilde μS)] :
      ‖θStar - FStarTilde μS‖ + ‖FStarTilde μS - FStarTilde (μK ω)‖ =
        backwardApproxBias θStar FStarTilde μS + ‖FStarTilde (μK ω) - FStarTilde μS‖).trans_le
    (add_le_add le_rfl (hls.trans (mul_le_mul_of_nonneg_left hω₁ hL.le))))

section KernelRate
variable {μ μ' μ'' : ℝ → ι → ℝ} {Γ₀ Γ₁ Γ₂ K_u K₁ K₂ : ℝ} {K K' K'' : ℝ → ℝ} {T : ℕ}
  {ϕ : X → ι → ℝ} {x : Fin (T + 1) → Ω → X} {v₀ c₀ : ℝ≥0}
/-- Lemma 16 (`lem_backward_ker`, repaired at interior steps): setting $h = T^{-1/4}$ balances
kernel bias and sub-gamma concentration at rate $O(T^{-1/4})$. -/
theorem kernel_mean_error (hp : 2 ≤ Fintype.card ι)
    (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) (hT : 1 ≤ T) (t : Fin (T + 1))
    (ht_lo : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t : ℝ) / T)
    (ht_hi : (t : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ)) (hϕ : ∀ i, Measurable (fun z ↦ ϕ z i))
    (hIndep : iIndepFun x P) (hv₀ : 0 < v₀)
    (hSub : ∀ s i, HasTwoSidedSubGammaMGF (fun ω ↦ ϕ (x s ω) i - μ ((s : ℝ) / T) i) v₀ c₀ P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hT_sub : 2 * ((c₀ : ℝ) ^ 2 / (v₀ : ℝ)) * (τ + 1) * log (Fintype.card ι) ≤ (T : ℝ)) :
    let h := (T : ℝ) ^ (-1 / 4 : ℝ)
    1 - 2 * (Fintype.card ι : ℝ) ^ (-τ) ≤
      P.real {ω | ‖kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t - μ ((t : ℝ) / T)‖ ≤
        (kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ +
          kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log (Fintype.card ι))) /
          (T : ℝ) ^ (1 / 4 : ℝ)} := by
  intro h; have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT; have hh : 0 < h := rpow_pos_of_pos hTp _
  have ⟨hΓ₀, hΓ₁, hΓ₂, _, _⟩ := hDer; have ⟨hKu, hK₁, hK₂, _, hBdd, _, _, _, _, _, _, _⟩ := hKer
  have hIM := fun s i ↦ subGamma_integrable_and_mean (hSub s i)
  have hbias := (kernel_expectation_bias hDer hKer hT hh t ht_lo ht_hi (fun s i ↦ (hIM s i).1)
    (fun s i ↦ (hIM s i).2)).trans (kernel_bias_at_rpow_neg_quarter hΓ₀ hΓ₁ hΓ₂ hKu hK₁ hK₂ hT)
  have hdev := kernel_mean_deviation hp hT hh hKu
    (fun u ↦ by rw [abs_of_nonneg (hBdd u).1]; exact (hBdd u).2) hϕ hIndep hv₀ hSub t hτ hT_sub
  refine hdev.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [mem_ofPred_eq] at hω ⊢
  rw [show (T : ℝ) ^ (1 / 2 : ℝ) * h = (T : ℝ) ^ (1 / 4 : ℝ) by
    dsimp [h]; rw [← rpow_add hTp]; congr 1; norm_num] at hω
  set mK := kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t
  set mExp : ι → ℝ := fun i ↦ ∫ ω', kernelEmpiricalMean K h ϕ (fun s ↦ x s ω') t i ∂P
  rw [norm_sub_rev] at hbias
  exact ((by abel_nf : ‖mK - μ ((t : ℝ) / T)‖ = ‖(mK - mExp) + (mExp - μ ((t : ℝ) / T))‖).trans_le
    (norm_add_le _ _)).trans ((add_le_add hω hbias).trans_eq (by ring))
/-- Measurable high-probability event for backward-mapping concentration under kernel averaging. -/
lemma kernel_back_step (hp : 2 ≤ Fintype.card ι)
    (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) (hT : 1 ≤ T) (t : Fin (T + 1))
    (ht_lo : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t : ℝ) / T)
    (ht_hi : (t : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ)) (hϕ : ∀ i, Measurable (fun z ↦ ϕ z i))
    (hIndep : iIndepFun x P) (hv₀ : 0 < v₀)
    (hSub : ∀ s i, HasTwoSidedSubGammaMGF (fun ω ↦ ϕ (x s ω) i - μ ((s : ℝ) / T) i) v₀ c₀ P)
    {R : Set (ι → ℝ)} {FStarTilde : (ι → ℝ) → (ι → ℝ)} {θStar : ι → ℝ} {L α τ : ℝ}
    (hLip : IsLocallyLipschitzBackMap R (μ ((t : ℝ) / T)) L α FStarTilde)
    (hμR : μ ((t : ℝ) / T) ∈ R)
    (hKerR : ∀ᵐ ω ∂P, kernelEmpiricalMean K ((T : ℝ) ^ (-1 / 4 : ℝ)) ϕ (fun s ↦ x s ω) t ∈ R)
    (hτ : 0 ≤ τ)
    (hT_sub : 2 * ((c₀ : ℝ) ^ 2 / (v₀ : ℝ)) * (τ + 1) * log (Fintype.card ι) ≤ (T : ℝ))
    (hT_lip : ((kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ +
      kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log (Fintype.card ι))) / α) ^ 4 ≤ (T : ℝ)) :
    let h := (T : ℝ) ^ (-1 / 4 : ℝ)
    let A := kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ +
      kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log (Fintype.card ι))
    ∃ E : Set Ω, NullMeasurableSet E P ∧ 1 - 2 * (Fintype.card ι : ℝ) ^ (-τ) ≤ P.real E ∧
      E ⊆ {ω | ‖kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t - μ ((t : ℝ) / T)‖ ≤
          A / (T : ℝ) ^ (1 / 4 : ℝ) ∧
        ‖kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t - μ ((t : ℝ) / T)‖ ≤ α ∧
        ‖θStar - FStarTilde (kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t)‖ ≤
          backwardApproxBias θStar FStarTilde (μ ((t : ℝ) / T)) +
            L * A / (T : ℝ) ^ (1 / 4 : ℝ)} := by
  intro h A; have ⟨hΓ₀, hΓ₁, hΓ₂, _, _⟩ := hDer
  have ⟨hKu, hK₁, hK₂, _, _, _, _, _, _, _, _, _⟩ := hKer
  have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hA₀ : 0 ≤ A := by
    dsimp [A]; rw [kernelMeanBiasConst_def, kernelDevConst_def]
    have hp2 : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hp
    have hlp : 0 ≤ log (Fintype.card ι) := (log_pos (by linarith)).le
    have hv₀' : (0 : ℝ) ≤ v₀ := v₀.2; positivity
  have hT4 : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = T := by
    rw [← rpow_natCast, ← rpow_mul hTp.le]; norm_num
  have hε_α : A / (T : ℝ) ^ (1 / 4 : ℝ) ≤ α := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' hLip.2.1).mp (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
      (hT_lip.trans_eq hT4.symm)))
  have hKM : ∀ i, AEMeasurable (fun ω ↦ kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t i) P :=
    fun i ↦ by
      simp_rw [kernelEmpiricalMean_apply]
      exact Finset.aemeasurable_fun_sum Finset.univ fun s _ ↦
        ((((hSub s i).right.aemeasurable.add_const (μ ((s : ℝ) / T) i)).congr
          (.of_forall fun _ ↦ sub_add_cancel _ _))).const_mul _
  obtain ⟨E, hEn, hEp, hEs⟩ := back_good_event_of_mean_error (θStar := θStar) (by positivity) hKM
    (kernel_mean_error hp hDer hKer hT t ht_lo ht_hi hϕ hIndep hv₀ hSub hτ hT_sub) hLip hμR hKerR
    hε_α
  exact ⟨E, hEn, hEp, fun ω hω ↦ ⟨(hEs hω).1, (hEs hω).2.1,
    (hEs hω).2.2.trans_eq (by ring)⟩⟩
/-- Proposition 4 (`lem_back_dev_ker`, repaired): backward-mapping concentration for the
kernel-averaged estimator at interior steps $T^{-1/4} \le t / T \le 1 - T^{-1/4}$. -/
theorem kernel_backward_mapping_deviation (hp : 2 ≤ Fintype.card ι)
    (hDer : HasBoundedMeanDerivatives μ μ' μ'' Γ₀ Γ₁ Γ₂)
    (hKer : IsSmoothingKernel K K' K'' K_u K₁ K₂) (hT : 1 ≤ T) (t : Fin (T + 1))
    (ht_lo : (T : ℝ) ^ (-1 / 4 : ℝ) ≤ (t : ℝ) / T)
    (ht_hi : (t : ℝ) / T ≤ 1 - (T : ℝ) ^ (-1 / 4 : ℝ)) (hϕ : ∀ i, Measurable (fun z ↦ ϕ z i))
    (hIndep : iIndepFun x P) (hv₀ : 0 < v₀)
    (hSub : ∀ s i, HasTwoSidedSubGammaMGF (fun ω ↦ ϕ (x s ω) i - μ ((s : ℝ) / T) i) v₀ c₀ P)
    {R : Set (ι → ℝ)} {FStarTilde : (ι → ℝ) → (ι → ℝ)} {θStar : ι → ℝ} {L α τ : ℝ}
    (hLip : IsLocallyLipschitzBackMap R (μ ((t : ℝ) / T)) L α FStarTilde)
    (hμR : μ ((t : ℝ) / T) ∈ R)
    (hKerR : ∀ᵐ ω ∂P, kernelEmpiricalMean K ((T : ℝ) ^ (-1 / 4 : ℝ)) ϕ (fun s ↦ x s ω) t ∈ R)
    (hτ : 0 ≤ τ)
    (hT_sub : 2 * ((c₀ : ℝ) ^ 2 / (v₀ : ℝ)) * (τ + 1) * log (Fintype.card ι) ≤ (T : ℝ))
    (hT_lip : ((kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ +
      kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log (Fintype.card ι))) / α) ^ 4 ≤ (T : ℝ)) :
    let h := (T : ℝ) ^ (-1 / 4 : ℝ)
    1 - 2 * (Fintype.card ι : ℝ) ^ (-τ) ≤
      P.real {ω | ‖θStar - FStarTilde (kernelEmpiricalMean K h ϕ (fun s ↦ x s ω) t)‖ ≤
        backwardApproxBias θStar FStarTilde (μ ((t : ℝ) / T)) +
          L * (kernelMeanBiasConst Γ₀ Γ₁ Γ₂ K_u K₁ K₂ +
            kernelDevConst (v₀ : ℝ) * K_u * sqrt ((τ + 1) * log (Fintype.card ι))) /
            (T : ℝ) ^ (1 / 4 : ℝ)} := by
  intro h; obtain ⟨E, _, hP, hsub⟩ := kernel_back_step hp hDer hKer hT t ht_lo ht_hi hϕ hIndep hv₀
    hSub hLip hμR hKerR hτ hT_sub hT_lip
  exact hP.trans (measureReal_mono (fun ω hω ↦ (hsub hω).2.2) (measure_ne_top P _))
end KernelRate
end KernelConcentration

end Papers.arxiv_2307_13750
