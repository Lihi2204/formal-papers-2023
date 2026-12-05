module

public import Papers.arxiv_2301_06806.PerturbedIterate

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2301_06806.InexactSGD

/-!
# Bounded Meta-Gradient Variance and Nonconvex Convergence (`arXiv:2301.06806v1`)

Formalization of the nonconvex stationarity convergence theory and non-vacuity witnesses from
Konstantin Mishchenko, Slavomír Hanzely, and Peter Richtárik, *Convergence of First-Order
Algorithms for Meta-Learning with Moreau Envelopes* (`arXiv:2301.06806v1`,
`arxiv.tex`):

1. **Bounded meta-gradient variance**: defines `metaGradVariance`, establishes its integral form
   under `uniformOn Set.univ`, and relates it to `gradVarianceAt` at any global minimizer of
   `metaLoss`.
2. **Nonconvex stationarity convergence**: establishes `O(1 / (β * k))` stationarity convergence
   of `Papers.arxiv_2301_06806.inexactProxIter`, `Papers.arxiv_2301_06806.foMumlIter`, and
   `Papers.arxiv_2301_06806.foMamlIter` up to an
   `O((α * L) ^ 2 * δ ^ 2 * σ ^ 2 + β * L * (1 / τ + (α * L) ^ 2 * δ ^ 2) * σ ^ 2)` neighborhood
   on arbitrary real Hilbert spaces `H` without convexity or Hessian smoothness assumptions.
3. **Non-vacuity witnesses**: constructs both a strongly convex witness (`β = 1 / 4`, `0 < σ_*^2`)
   and a genuinely nonconvex trigonometric witness (`∀ i, ¬ ConvexOn ℝ univ (f i)`) on any
   nontrivial real Hilbert space `H`.

## Main declarations

* `Papers.arxiv_2301_06806.metaGradVariance`,
  `Papers.arxiv_2301_06806.metaGradVariance_def`,
  `Papers.arxiv_2301_06806.metaGradVariance_apply`,
  `Papers.arxiv_2301_06806.metaGradVariance_nonneg`,
  `Papers.arxiv_2301_06806.metaGradVariance_eq_integral_uniformOn`,
  `Papers.arxiv_2301_06806.metaGradVariance_eq_gradVarianceAt_of_isMinOn`.
* `Papers.arxiv_2301_06806.nonconvex_convergence_of_inexactProxIter`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_inexactProxIter_minibatchMeasure`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMumlIter`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMumlIter_minibatchMeasure`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMamlIter`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMamlIter_minibatchMeasure`.
* `Papers.arxiv_2301_06806.exists_nontrivial_perturbed_strongConvex_witness`,
  `Papers.arxiv_2301_06806.exists_nontrivial_nonconvex_foMaml_witness`.

## Source correspondence

* `\label{as:bounded_var}`, `\label{th:nonconvex_fo_maml}` (lines 528–543,
  proof lines 1305–1391):
  `Papers.arxiv_2301_06806.metaGradVariance`,
  `Papers.arxiv_2301_06806.metaGradVariance_eq_integral_uniformOn`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_inexactProxIter`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_inexactProxIter_minibatchMeasure`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMumlIter`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMumlIter_minibatchMeasure`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMamlIter`,
  `Papers.arxiv_2301_06806.nonconvex_convergence_of_foMamlIter_minibatchMeasure`.

## Formalization Notes

* In `\label{th:nonconvex_fo_maml}` (lines 541, 1310, 1371–1388), dividing line 1382 by `β / 4`
  gives `16 * β * L * (1 / τ + (α * L) ^ 2 * δ ^ 2) * σ ^ 2` in place of the printed `(α * L) ^ 2`
  factor (`Papers.arxiv_2301_06806.errata_thm6_fomaml_variance_scale`), and general `δ` requires
  `0 ≤ δ ≤ 1` (`Papers.arxiv_2301_06806.errata_thm6_delta_unconstrained`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2301_06806

/-! ### Bounded Meta-Gradient Variance and Nonconvex Convergence -/

section MetaGradVarianceDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Empirical meta-loss gradient variance
`(#S)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x - ∇ (metaLoss S f α) x‖ ^ 2` across task indices
`S : Finset ι`. -/
def metaGradVariance {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x - ∇ (metaLoss S f α) x‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2301_06806.metaGradVariance`. -/
theorem metaGradVariance_def {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) :
    metaGradVariance S f α =
      fun x ↦ (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x - ∇ (metaLoss S f α) x‖ ^ 2 := rfl

@[simp, grind =]
theorem metaGradVariance_apply {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) :
    metaGradVariance S f α x =
      (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (moreauEnv (f i) α) x - ∇ (metaLoss S f α) x‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2301_06806.metaGradVariance`. -/
theorem metaGradVariance_nonneg {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (α : ℝ) (x : H) :
    0 ≤ metaGradVariance S f α x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Over a finite measurable-singleton task type `ι`, `metaGradVariance Finset.univ f α x` equals
`∫ i : ι, ‖∇ (moreauEnv (f i) α) x - ∇ (metaLoss Finset.univ f α) x‖ ^ 2 ∂(uniformOn Set.univ)`. -/
theorem metaGradVariance_eq_integral_uniformOn {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : ι → H → ℝ) (α : ℝ) (x : H) :
    metaGradVariance Finset.univ f α x =
      ∫ i : ι, ‖∇ (moreauEnv (f i) α) x - ∇ (metaLoss Finset.univ f α) x‖ ^ 2
        ∂(uniformOn (Set.univ : Set ι)) := by
  rw [integral_uniformOn_univ_eq, metaGradVariance_apply, Finset.card_univ, smul_eq_mul]

/-- At any global minimizer `xStar` of `metaLoss S f α` where the task envelopes are differentiable,
`metaGradVariance S f α xStar` equals `gradVarianceAt S f α xStar`. -/
theorem metaGradVariance_eq_gradVarianceAt_of_isMinOn {ι : Type*} {S : Finset ι}
    {f : ι → H → ℝ} {α : ℝ} {xStar : H} (hmin : IsMinOn (metaLoss S f α) univ xStar)
    (hd : ∀ i ∈ S, DifferentiableAt ℝ (moreauEnv (f i) α) xStar) :
    metaGradVariance S f α xStar = gradVarianceAt S f α xStar :=
  (gradVarianceAt_eq_variance_of_isMinOn hmin hd).symm

end MetaGradVarianceDefs

section NonconvexHelpers

private lemma avg_fintype_le {α : Type*} [Fintype α] {u v : α → ℝ} (h : ∀ a, u a ≤ v a) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, u a ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a : α, v a :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h a) (inv_nonneg.2 (Nat.cast_nonneg _))

private lemma avg_fintype_quad {α : Type*} [Fintype α] [Nonempty α] (c₀ c₁ c₂ c₃ : ℝ)
    (s₁ s₂ s₃ : α → ℝ) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (c₀ + c₁ * s₁ a - c₂ * s₂ a + c₃ * s₃ a) =
      c₀ + c₁ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, s₁ a) -
        c₂ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, s₂ a) +
        c₃ * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, s₃ a) := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn]

private lemma avg_norm_minibatchMean_sq_eq {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℕ} (hτ : 0 < τ) (v : ι → H) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ * ∑ b : Fin τ → ι, ‖minibatchMean v b‖ ^ 2 =
      ‖taskMean v‖ ^ 2 +
        (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2) := by
  have hpt : ∀ b : Fin τ → ι, ‖minibatchMean v b‖ ^ 2 =
      ‖taskMean v‖ ^ 2 +
        2 * ⟪taskMean v, minibatchMean v b - taskMean v⟫ +
        ‖minibatchMean v b - taskMean v‖ ^ 2 := fun b ↦ by
    have hsp : minibatchMean v b = taskMean v + (minibatchMean v b - taskMean v) := by abel
    conv_lhs => rw [hsp]
    exact norm_add_sq_real _ _
  have hn : (Fintype.card (Fin τ → ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hzero : ∑ b : Fin τ → ι, (minibatchMean v b - taskMean v) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have hs := congr_arg ((Fintype.card (Fin τ → ι) : ℝ) • ·) (sum_minibatchMean_eq hτ v)
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul] at hs
    rw [hs, sub_self]
  rw [Finset.sum_congr rfl fun b _ ↦ hpt b]
  have hq := avg_fintype_quad (‖taskMean v‖ ^ 2) 2 0 1
    (fun b : Fin τ → ι ↦ ⟪taskMean v, minibatchMean v b - taskMean v⟫)
    (fun _ ↦ 0) (fun b ↦ ‖minibatchMean v b - taskMean v‖ ^ 2)
  simp only [zero_mul, sub_zero, one_mul] at hq
  rw [hq, ← inner_sum, hzero, inner_zero_right, mul_zero, mul_zero, add_zero,
    sum_norm_minibatchMean_sub_taskMean_sq_eq hτ v]

private lemma integral_inexactProxIter_succ_le {Ω ι H : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [AddCommGroup H] [Module ℝ H] {τ : ℕ}
    (gf : ι → H → H) (proxEst : ℕ → ι → H → H) (β : ℝ)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) (m : ℕ) {h ψ : H → ℝ}
    (hstep : ∀ x : H, (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, h (inexactProxStep gf (proxEst m) β b x) ≤ ψ x) :
    ∫ ω, h (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ (m + 1)) ∂μ_prob ≤
      ∫ ω, ψ (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m) ∂μ_prob := by
  let φ : (Fin τ → ι) × (Fin m → Fin τ → ι) → ℝ := fun p ↦
    h (inexactProxStep gf (proxEst m) β p.1
      (inexactProxPrefixMap gf proxEst β x₀ m p.2))
  have hstep_eq : (fun ω ↦
        h (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ (m + 1))) =
      fun ω ↦ φ (T m ω, minibatchPrefix T m ω) := by
    ext ω
    simp only [φ, inexactProxIter_succ, inexactProxIter_eq_prefixMap]
  have hφ_int : ∀ b : Fin τ → ι,
      Integrable (fun ω ↦ φ (b, minibatchPrefix T m ω)) μ_prob := fun b ↦ by
    have heq : (fun ω ↦ φ (b, minibatchPrefix T m ω)) =
        fun ω ↦ h (inexactProxStep gf (proxEst m) β b
          (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m)) := by
      ext ω; simp only [φ, inexactProxIter_eq_prefixMap]
    rw [heq]
    exact integrable_comp_inexactProxIter (F := ℝ) (μ := μ_prob) gf proxEst β
      hT_meas x₀ m (fun y ↦ h (inexactProxStep gf (proxEst m) β b y))
  rw [hstep_eq, integral_comp_indepFun_uniformOn_eq (hT_meas m)
    (indepFun_minibatchPrefix hT_meas hT_indep m) (hT_map m)
    (fun _ ↦ Measurable.of_discrete) hφ_int]
  simp only [smul_eq_mul]
  refine integral_mono ((integrable_finsetSum Finset.univ fun b _ ↦ hφ_int b).const_mul _)
    (integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β hT_meas x₀ m ψ)
    fun ω ↦ ?_
  simpa only [φ, inexactProxIter_eq_prefixMap] using
    hstep (inexactProxIter gf proxEst β (fun j ↦ T j ω) x₀ m)

variable {ι H : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma avg_norm_minibatchMean_nonconvex_le {L α δ σ : ℝ} {g gF : ι → H} {gMean : H}
    {τ : ℕ} (hτ : 0 < τ) (htm : taskMean gF = gMean)
    (hg_err_sq : ∀ i, ‖g i - gF i‖ ^ 2 ≤ (α * L) ^ 2 * δ ^ 2 * ‖gF i‖ ^ 2)
    (hvar_le : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i - gMean‖ ^ 2 ≤ σ ^ 2)
    (havg_gF_sq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2 ≤ ‖gMean‖ ^ 2 + σ ^ 2)
    (hαLδ_sq : (α * L) ^ 2 * δ ^ 2 ≤ 1 / 16) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2 ≤
      3 * ‖gMean‖ ^ 2 + 4 * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by
  have hpt_mb : ∀ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2 ≤
      0 + 2 * ‖minibatchMean gF b‖ ^ 2 - 0 * 0 +
        (2 * (α * L) ^ 2 * δ ^ 2) * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) := fun b ↦ by
    have hsp : minibatchMean g b =
        minibatchMean gF b + minibatchMean (fun i ↦ g i - gF i) b := by
      rw [← minibatchMean_add]; congr 1; ext i; abel
    have h2 := norm_add_sq_le (minibatchMean gF b)
      (minibatchMean (fun i ↦ g i - gF i) b)
    rw [← hsp] at h2
    have hj : ‖minibatchMean (fun i ↦ g i - gF i) b‖ ^ 2 ≤
        (τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖g (b j) - gF (b j)‖ ^ 2 := by
      simpa only [minibatchMean_def, Finset.card_univ, Fintype.card_fin] using
        norm_avg_sq_le (Finset.univ : Finset (Fin τ)) (fun j ↦ g (b j) - gF (b j))
    have hsum_j : ∑ j : Fin τ, ‖g (b j) - gF (b j)‖ ^ 2 ≤
        (α * L) ^ 2 * δ ^ 2 * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hg_err_sq (b j)
    have havg_j := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ (τ : ℝ)⁻¹)
    linarith [show (τ : ℝ)⁻¹ * ((α * L) ^ 2 * δ ^ 2 * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) =
      (α * L) ^ 2 * δ ^ 2 * ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) by ring]
  have havg_mb := avg_fintype_le hpt_mb
  rw [avg_fintype_quad, avg_norm_minibatchMean_sq_eq hτ gF, htm] at havg_mb
  have hscal_gF : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, ((τ : ℝ)⁻¹ * ∑ j : Fin τ, ‖gF (b j)‖ ^ 2) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2 := by
    simpa only [minibatchMean_def, taskMean_def, smul_eq_mul] using
      sum_minibatchMean_eq (E := ℝ) hτ (fun i ↦ ‖gF i‖ ^ 2)
  rw [hscal_gF, ← one_div (τ : ℝ)] at havg_mb
  simp only [zero_mul, sub_zero, zero_add] at havg_mb
  calc
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ * ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2
        ≤ 2 * (‖gMean‖ ^ 2 +
              1 / (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i - gMean‖ ^ 2)) +
            2 * (α * L) ^ 2 * δ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2) := havg_mb
    _ ≤ 2 * (‖gMean‖ ^ 2 + 1 / (τ : ℝ) * σ ^ 2) +
          2 * (α * L) ^ 2 * δ ^ 2 * (‖gMean‖ ^ 2 + σ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hvar_le (by positivity))) (by norm_num))
          (mul_le_mul_of_nonneg_left havg_gF_sq (by positivity))
    _ = 2 * ‖gMean‖ ^ 2 + 2 * ((α * L) ^ 2 * δ ^ 2 * ‖gMean‖ ^ 2) +
          2 * ((1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2) := by ring
    _ ≤ 2 * ‖gMean‖ ^ 2 + 2 * ((1 / 16) * ‖gMean‖ ^ 2) +
          4 * ((1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2) := by
        have hv3 := mul_le_mul_of_nonneg_right hαLδ_sq (sq_nonneg ‖gMean‖)
        have hσ_nn : 0 ≤ (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by positivity
        linarith
    _ ≤ 3 * ‖gMean‖ ^ 2 + 4 * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by
        linarith [sq_nonneg ‖gMean‖]

variable [CompleteSpace H]

private lemma one_step_avg_metaLoss_nonconvex_le {L α β δ σ : ℝ}
    {f : ι → H → ℝ} {gf prox : ι → H → H}
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hprox : ∀ i x, ‖(1 / α) • (x - prox i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖) (x : H) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, metaLoss Finset.univ f α (inexactProxStep gf prox β b x) ≤
      metaLoss Finset.univ f α x - (β / 4) * ‖∇ (metaLoss Finset.univ f α) x‖ ^ 2 +
        β * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 +
        4 * β ^ 2 * L * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by
  have hαL_quarter : α * L ≤ 1 / 4 := by linarith [(le_div_iff₀ (by positivity : 0 < 4 * L)).1 hαL]
  have hαL_lt1 : α * L < 1 := by linarith
  have hF_sm_i : ∀ i, TauCeti.HasLipschitzGrad (2 * L) (moreauEnv (f i) α)
      (∇ (moreauEnv (f i) α)) := fun i ↦
    hasLipschitzGrad_two_mul_moreauEnv_of_hasLipschitzGrad (hf_sm i) hα (by linarith)
  have hF_sm : TauCeti.HasLipschitzGrad (2 * L) (metaLoss Finset.univ f α)
      (∇ (metaLoss Finset.univ f α)) :=
    hasLipschitzGrad_metaLoss (by positivity) fun i _ ↦ hF_sm_i i
  let F := metaLoss Finset.univ f α
  let g : ι → H := fun i ↦ gf i (prox i x)
  let gF : ι → H := fun i ↦ ∇ (moreauEnv (f i) α) x
  have htm_gF : taskMean gF = ∇ F x := by
    have hd : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ (moreauEnv (f i) α) x :=
      fun i _ ↦ ((hF_sm_i i).hasFDerivAt x).differentiableAt
    rw [gradient_metaLoss hd, taskMean_def, Finset.card_univ]
  have hg_err_sq : ∀ i : ι, ‖g i - gF i‖ ^ 2 ≤ (α * L) ^ 2 * δ ^ 2 * ‖gF i‖ ^ 2 := fun i ↦ by
    have hp := moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad (hf_sm i) hα hαL_lt1 x
    have hgp := (gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad
      (hf_sm i) hα hαL_lt1 x).symm
    have hzp : prox i x - moreauProx (f i) α x = -(α • ((1 / α) • (x - prox i x) - gF i)) := by
      dsimp only [gF]; rw [hp, smul_sub, smul_smul, mul_one_div_cancel hα.ne', one_smul]; abel
    have h1 : ‖g i - gF i‖ ≤ α * L * δ * ‖gF i‖ := by
      calc
        ‖g i - gF i‖ = ‖gf i (prox i x) - gf i (moreauProx (f i) α x)‖ := by rw [hgp]
        _ ≤ L * ‖prox i x - moreauProx (f i) α x‖ := (hf_sm i).lipschitz _ _
        _ = α * L * ‖(1 / α) • (x - prox i x) - gF i‖ := by
            rw [hzp, norm_neg, norm_smul, Real.norm_of_nonneg hα.le]; ring
        _ ≤ α * L * (δ * ‖gF i‖) := mul_le_mul_of_nonneg_left (hprox i x) (by positivity)
        _ = α * L * δ * ‖gF i‖ := by ring
    nlinarith [norm_nonneg (g i - gF i), show 0 ≤ α * L * δ * ‖gF i‖ by positivity]
  have hv_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i - ∇ F x‖ ^ 2 =
      metaGradVariance Finset.univ f α x := by rw [metaGradVariance_apply, Finset.card_univ]
  have havg_gF_sq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2 ≤ ‖∇ F x‖ ^ 2 + σ ^ 2 := by
    have hpyth := inv_card_mul_sum_norm_sub_taskMean_sq_eq gF
    rw [htm_gF] at hpyth; linarith [hvar x]
  have hαLδ_sq : (α * L) ^ 2 * δ ^ 2 ≤ 1 / 16 := by
    have : (α * L) ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hα hL]
    nlinarith [sq_nonneg δ, show δ ^ 2 ≤ 1 by nlinarith]
  have hbias_sq : ‖∇ F x - taskMean g‖ ^ 2 ≤
      (1 / 16) * ‖∇ F x‖ ^ 2 + (α * L) ^ 2 * δ ^ 2 * σ ^ 2 := by
    have hsub_tm : ∇ F x - taskMean g =
        (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (gF i - g i) := by
      rw [← htm_gF, ← taskMean_sub, taskMean_def]
    have hj := norm_avg_sq_le (Finset.univ : Finset ι) (fun i ↦ gF i - g i)
    rw [Finset.card_univ, ← hsub_tm] at hj
    have ha := avg_fintype_le (u := fun i ↦ ‖gF i - g i‖ ^ 2)
      (v := fun i ↦ (α * L) ^ 2 * δ ^ 2 * ‖gF i‖ ^ 2) fun i ↦ by
      rw [norm_sub_rev (gF i) (g i)]; exact hg_err_sq i
    rw [← Finset.mul_sum] at ha
    have hb := mul_le_mul_of_nonneg_left havg_gF_sq (by positivity : 0 ≤ (α * L) ^ 2 * δ ^ 2)
    have hc := mul_le_mul_of_nonneg_right hαLδ_sq (sq_nonneg ‖∇ F x‖)
    linarith [show (Fintype.card ι : ℝ)⁻¹ * ((α * L) ^ 2 * δ ^ 2 * ∑ i : ι, ‖gF i‖ ^ 2) =
      (α * L) ^ 2 * δ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gF i‖ ^ 2) by ring]
  have hmb_sq := avg_norm_minibatchMean_nonconvex_le hτ htm_gF hg_err_sq
    (hv_eq.trans_le (hvar x)) havg_gF_sq hαLδ_sq
  have hpt_F : ∀ b : Fin τ → ι,
      F (inexactProxStep gf prox β b x) ≤
        F x + 0 * 0 - β * ⟪∇ F x, minibatchMean g b⟫ +
          (β ^ 2 * L) * ‖minibatchMean g b‖ ^ 2 := fun b ↦ by
    have hsm := apply_le_add_inner_add_half_norm_sq_of_hasLipschitzGrad hF_sm x
      (inexactProxStep gf prox β b x)
    have hdiff : inexactProxStep gf prox β b x - x = -(β • minibatchMean g b) := by
      rw [inexactProxStep_eq_sub_smul_minibatchMean]; abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hβ0.le, mul_pow] at hsm
    linarith
  have havg_F := avg_fintype_le hpt_F
  rw [avg_fintype_quad] at havg_F
  simp only [zero_mul, add_zero] at havg_F
  have havg_inner : (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
      ∑ b : Fin τ → ι, ⟪∇ F x, minibatchMean g b⟫ =
      ⟪∇ F x, taskMean g⟫ := by
    rw [← inner_sum, ← real_inner_smul_right, sum_minibatchMean_eq hτ g]
  rw [havg_inner] at havg_F
  have hyoung : -β * ⟪∇ F x, taskMean g⟫ ≤
      -(β / 2) * ‖∇ F x‖ ^ 2 + (β / 2) * ‖∇ F x - taskMean g‖ ^ 2 := by
    have hsplit : ⟪∇ F x, taskMean g⟫ = ‖∇ F x‖ ^ 2 - ⟪∇ F x, ∇ F x - taskMean g⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hy := young_inner_le zero_lt_one (∇ F x) (∇ F x - taskMean g)
    rw [one_mul, inv_one, one_mul] at hy
    rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ β / 2)]
  calc
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, F (inexactProxStep gf prox β b x)
        ≤ F x - β * ⟪∇ F x, taskMean g⟫ +
            β ^ 2 * L * ((Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
              ∑ b : Fin τ → ι, ‖minibatchMean g b‖ ^ 2) := havg_F
    _ ≤ F x + (-(β / 2) * ‖∇ F x‖ ^ 2 + (β / 2) * ‖∇ F x - taskMean g‖ ^ 2) +
          β ^ 2 * L * (3 * ‖∇ F x‖ ^ 2 + 4 * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hmb_sq (by positivity))
    _ ≤ F x + (-(β / 2) * ‖∇ F x‖ ^ 2 +
          (β / 2) * ((1 / 16) * ‖∇ F x‖ ^ 2 + (α * L) ^ 2 * δ ^ 2 * σ ^ 2)) +
          β ^ 2 * L * (3 * ‖∇ F x‖ ^ 2 + 4 * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2) :=
        add_le_add (add_le_add le_rfl
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbias_sq (by positivity)))) le_rfl
    _ = F x + (-(β / 2) + (β / 2) * (1 / 16) + 3 * (β ^ 2 * L)) * ‖∇ F x‖ ^ 2 +
          (β / 2) * ((α * L) ^ 2 * δ ^ 2 * σ ^ 2) +
          4 * β ^ 2 * L * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by ring
    _ ≤ F x - (β / 4) * ‖∇ F x‖ ^ 2 + β * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 +
          4 * β ^ 2 * L * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by
        have hβL : β * L ≤ 1 / 16 := by linarith [(le_div_iff₀ (by positivity : 0 < 16 * L)).1 hβ]
        have hcg : -(β / 2) + (β / 2) * (1 / 16) + 3 * (β ^ 2 * L) ≤ -(β / 4) := by nlinarith
        have hgt := mul_le_mul_of_nonneg_right hcg (sq_nonneg ‖∇ F x‖)
        have hσh : (β / 2) * ((α * L) ^ 2 * δ ^ 2 * σ ^ 2) ≤
            β * ((α * L) ^ 2 * δ ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [show β * ((α * L) ^ 2 * δ ^ 2 * σ ^ 2) = β * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 by ring,
          show F x + -(β / 4) * ‖∇ F x‖ ^ 2 = F x - (β / 4) * ‖∇ F x‖ ^ 2 by ring]

private lemma sum_range_sub_succ (E : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (E t - E (t + 1)) = E 0 - E k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

end NonconvexHelpers

section NonconvexTheorems

variable {Ω ι H : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Nonconvex stationarity convergence of general inexact-proximal meta-learning**: for
`L`-smooth task losses (`0 < L`) on a real Hilbert space `H` with lower-bounded
`metaLoss Finset.univ f α`, uniformly bounded `metaGradVariance Finset.univ f α x ≤ σ ^ 2`,
`0 < α ≤ 1 / (4 * L)`, `0 < β ≤ 1 / (16 * L)`, `0 ≤ δ ≤ 1`, and `0 < k`,
`min_{t ≤ k} 𝔼[‖∇ F(x^t)‖ ^ 2] ≤ 4 / (β * k) * (F(x₀) - FStar) + 4 * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 +
16 * β * L * (1 / τ + (α * L) ^ 2 * δ ^ 2) * σ ^ 2`. -/
theorem nonconvex_convergence_of_inexactProxIter [IsProbabilityMeasure μ_prob]
    {L α β δ FStar σ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H} (proxEst : ℕ → ι → H → H)
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hF_low : ∀ x : H, FStar ≤ metaLoss Finset.univ f α x)
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hprox : ∀ m i x, ‖(1 / α) • (x - proxEst m i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) {k : ℕ} (hk : 0 < k) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f α)
          (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ t)‖ ^ 2 ∂μ_prob) ≤
      4 / (β * (k : ℝ)) * (metaLoss Finset.univ f α x₀ - FStar) +
        4 * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 +
        16 * β * L * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 := by
  let F := metaLoss Finset.univ f α
  let E : ℕ → ℝ := fun t ↦
    ∫ ω, F (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ t) ∂μ_prob
  let G : ℕ → ℝ := fun t ↦
    ∫ ω, ‖∇ F (inexactProxIter gf proxEst β (fun m ↦ T m ω) x₀ t)‖ ^ 2 ∂μ_prob
  let noise : ℝ := β * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 +
    4 * β ^ 2 * L * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2
  have hstep : ∀ t : ℕ, (β / 4) * G t ≤ (E t - E (t + 1)) + noise := fun t ↦ by
    have h1 := integral_inexactProxIter_succ_le gf proxEst β hT_meas hT_indep hT_map x₀ t
      (h := F) (ψ := fun x ↦ F x - (β / 4) * ‖∇ F x‖ ^ 2 + noise)
      (fun x ↦ (one_step_avg_metaLoss_nonconvex_le hL hf_sm hvar hτ hα hαL hβ0 hβ hδ0 hδ
        (hprox t) x).trans_eq (by dsimp only [F, noise]; ring))
    have hintF := integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β hT_meas x₀ t F
    have hintG := integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β
      hT_meas x₀ t (fun x ↦ ‖∇ F x‖ ^ 2)
    have hintFG := integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β
      hT_meas x₀ t (fun x ↦ F x - (β / 4) * ‖∇ F x‖ ^ 2)
    rw [integral_add hintFG (integrable_const noise),
      integral_sub hintF (hintG.const_mul (β / 4)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h1
    dsimp only [E, G] at h1 ⊢; linarith
  have htele : (β / 4) * ∑ t ∈ Finset.range k, G t ≤ (E 0 - E k) + (k : ℝ) * noise := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) ↦ hstep t
    rwa [← Finset.mul_sum, Finset.sum_add_distrib, sum_range_sub_succ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
  have hE0 : E 0 = F x₀ := by simp [E]
  have hEk : FStar ≤ E k := by
    have hintEk := integrable_comp_inexactProxIter (μ := μ_prob) gf proxEst β hT_meas x₀ k F
    simpa [E] using integral_mono (integrable_const FStar) hintEk fun _ ↦ hF_low _
  set mInf := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one G
  have hinf_sum : (k : ℝ) * mInf ≤ ∑ t ∈ Finset.range k, G t := by
    have hs := Finset.sum_le_sum (f := fun _ ↦ mInf) (g := G) fun t ht ↦
      Finset.inf'_le G (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 ht)))
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hcomb : ((β / 4) * (k : ℝ)) * mInf ≤ (F x₀ - FStar) + (k : ℝ) * noise := by
    linarith [mul_le_mul_of_nonneg_left hinf_sum (by positivity : 0 ≤ β / 4), hE0]
  refine ((le_div_iff₀' (by positivity : 0 < (β / 4) * (k : ℝ))).2 hcomb).trans_eq ?_
  dsimp only [noise, F]; field_simp [hβ0.ne', hk_pos.ne']; ring

/-- Concrete instantiation of `nonconvex_convergence_of_inexactProxIter` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem nonconvex_convergence_of_inexactProxIter_minibatchMeasure
    {L α β δ FStar σ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H} (proxEst : ℕ → ι → H → H)
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hF_low : ∀ x : H, FStar ≤ metaLoss Finset.univ f α x)
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hprox : ∀ m i x, ‖(1 / α) • (x - proxEst m i x) - ∇ (moreauEnv (f i) α) x‖ ≤
      δ * ‖∇ (moreauEnv (f i) α) x‖)
    (x₀ : H) {k : ℕ} (hk : 0 < k) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f α)
          (inexactProxIter gf proxEst β ω x₀ t)‖ ^ 2
            ∂(minibatchMeasure ι τ)) ≤
      4 / (β * (k : ℝ)) * (metaLoss Finset.univ f α x₀ - FStar) +
        4 * (α * L) ^ 2 * δ ^ 2 * σ ^ 2 +
        16 * β * L * (1 / (τ : ℝ) + (α * L) ^ 2 * δ ^ 2) * σ ^ 2 :=
  nonconvex_convergence_of_inexactProxIter proxEst hL hf_sm hF_low hvar hτ hα hαL hβ0 hβ hδ0 hδ
    hprox measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ hk

/-- **Nonconvex stationarity convergence of `s`-step `FO-MuML`**: for any `s : ℕ`, `foMumlIter`
achieves accuracy `δ = (α * L) ^ s` under `0 < α ≤ 1 / (4 * L)` and `0 < β ≤ 1 / (16 * L)` without
convexity or extra assumptions on `s`. -/
theorem nonconvex_convergence_of_foMumlIter [IsProbabilityMeasure μ_prob]
    {L α β FStar σ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hF_low : ∀ x : H, FStar ≤ metaLoss Finset.univ f α x)
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ) (s : ℕ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) {k : ℕ} (hk : 0 < k) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f α)
          (foMumlIter gf α β s (fun m ↦ T m ω) x₀ t)‖ ^ 2 ∂μ_prob) ≤
      4 / (β * (k : ℝ)) * (metaLoss Finset.univ f α x₀ - FStar) +
        4 * (α * L) ^ 2 * ((α * L) ^ s) ^ 2 * σ ^ 2 +
        16 * β * L * (1 / (τ : ℝ) + (α * L) ^ 2 * ((α * L) ^ s) ^ 2) * σ ^ 2 := by
  have hαL_lt1 : α * L < 1 := by linarith [(le_div_iff₀ (by positivity : 0 < 4 * L)).1 hαL]
  simp_rw [foMumlIter_eq_inexactProxIter]
  exact nonconvex_convergence_of_inexactProxIter
    (fun _ i y ↦ innerGradLoop (gf i) α s y) hL hf_sm hF_low hvar hτ hα hαL hβ0 hβ
    (by positivity) (pow_le_one₀ (by positivity) hαL_lt1.le)
    (fun _ i x ↦ by
      simpa only [one_div] using
        norm_inv_smul_sub_innerGradLoop_sub_gradient_moreauEnv_le_of_hasLipschitzGrad
          (hf_sm i) hα hαL_lt1 s x)
    hT_meas hT_indep hT_map x₀ hk

/-- Concrete instantiation of `nonconvex_convergence_of_foMumlIter` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem nonconvex_convergence_of_foMumlIter_minibatchMeasure
    {L α β FStar σ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hF_low : ∀ x : H, FStar ≤ metaLoss Finset.univ f α x)
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ) (s : ℕ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    (x₀ : H) {k : ℕ} (hk : 0 < k) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f α)
          (foMumlIter gf α β s ω x₀ t)‖ ^ 2 ∂(minibatchMeasure ι τ)) ≤
      4 / (β * (k : ℝ)) * (metaLoss Finset.univ f α x₀ - FStar) +
        4 * (α * L) ^ 2 * ((α * L) ^ s) ^ 2 * σ ^ 2 +
        16 * β * L * (1 / (τ : ℝ) + (α * L) ^ 2 * ((α * L) ^ s) ^ 2) * σ ^ 2 :=
  nonconvex_convergence_of_foMumlIter hL hf_sm hF_low hvar hτ s hα hαL hβ0 hβ
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ hk

/-- **Nonconvex stationarity convergence of `FO-MAML`**: under `0 < α ≤ 1 / (4 * L)` and
`0 < β ≤ 1 / (16 * L)`, `foMamlIter` reaches an
`O((α * L) ^ 4 * σ ^ 2 + β * L * (1 / τ + (α * L) ^ 4) * σ ^ 2)` stationarity neighborhood without
convexity or Hessian smoothness assumptions. -/
theorem nonconvex_convergence_of_foMamlIter [IsProbabilityMeasure μ_prob]
    {L α β FStar σ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hF_low : ∀ x : H, FStar ≤ metaLoss Finset.univ f α x)
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    {T : ℕ → Ω → Fin τ → ι} (hT_meas : ∀ m, Measurable (T m)) (hT_indep : iIndepFun T μ_prob)
    (hT_map : ∀ m, μ_prob.map (T m) = uniformOn (Set.univ : Set (Fin τ → ι)))
    (x₀ : H) {k : ℕ} (hk : 0 < k) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f α)
          (foMamlIter gf α β (fun m ↦ T m ω) x₀ t)‖ ^ 2 ∂μ_prob) ≤
      4 / (β * (k : ℝ)) * (metaLoss Finset.univ f α x₀ - FStar) +
        4 * (α * L) ^ 2 * (α * L) ^ 2 * σ ^ 2 +
        16 * β * L * (1 / (τ : ℝ) + (α * L) ^ 2 * (α * L) ^ 2) * σ ^ 2 := by
  simpa only [foMamlIter_eq_foMumlIter_one, pow_one] using
    nonconvex_convergence_of_foMumlIter hL hf_sm hF_low hvar hτ 1 hα hαL hβ0 hβ
      hT_meas hT_indep hT_map x₀ hk

/-- Concrete instantiation of `nonconvex_convergence_of_foMamlIter` on
`(MinibatchSampleSpace ι τ, minibatchMeasure ι τ)`. -/
theorem nonconvex_convergence_of_foMamlIter_minibatchMeasure
    {L α β FStar σ : ℝ} {f : ι → H → ℝ} {gf : ι → H → H}
    (hL : 0 < L) (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gf i))
    (hF_low : ∀ x : H, FStar ≤ metaLoss Finset.univ f α x)
    (hvar : ∀ x : H, metaGradVariance Finset.univ f α x ≤ σ ^ 2) {τ : ℕ} (hτ : 0 < τ)
    (hα : 0 < α) (hαL : α ≤ 1 / (4 * L)) (hβ0 : 0 < β) (hβ : β ≤ 1 / (16 * L))
    (x₀ : H) {k : ℕ} (hk : 0 < k) :
    (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f α)
          (foMamlIter gf α β ω x₀ t)‖ ^ 2 ∂(minibatchMeasure ι τ)) ≤
      4 / (β * (k : ℝ)) * (metaLoss Finset.univ f α x₀ - FStar) +
        4 * (α * L) ^ 2 * (α * L) ^ 2 * σ ^ 2 +
        16 * β * L * (1 / (τ : ℝ) + (α * L) ^ 2 * (α * L) ^ 2) * σ ^ 2 :=
  nonconvex_convergence_of_foMamlIter hL hf_sm hF_low hvar hτ hα hαL hβ0 hβ
    measurable_minibatchCoord (iIndepFun_minibatchCoord ι τ)
    (map_minibatchCoord ι τ) x₀ hk

end NonconvexTheorems

/-! ### Intended-Domain Non-Vacuity Witnesses on Nontrivial Hilbert Spaces -/

section NonVacuityWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Strongly convex perturbed-iterate non-vacuity witness**: on any nontrivial real Hilbert space
`H`, there exist two `1`-strongly convex, `1`-smooth task losses with `0 < gradVarianceAt`
simultaneously instantiating `convergence_of_foMamlIter_perturbed_minibatchMeasure` and
`convergence_of_foMumlIter_perturbed_minibatchMeasure` (`s = 2`, `τ = 2`, `α = 1 / 4`, `β = 1 / 4`).
-/
theorem exists_nontrivial_perturbed_strongConvex_witness [Nontrivial H] :
    ∃ (f : Fin 2 → H → ℝ) (gf : Fin 2 → H → H) (xStar : H),
      (∀ i, StrongConvexOn univ 1 (f i)) ∧ (∀ i, TauCeti.HasLipschitzGrad 1 (f i) (gf i)) ∧
      IsMinOn (metaLoss Finset.univ f (1 / 4)) univ xStar ∧
      0 < gradVarianceAt Finset.univ f (1 / 4) xStar ∧
      (∀ (x₀ : H) (k : ℕ),
        ∫ ω, ‖foMamlIter gf (1 / 4) (1 / 4) ω x₀ k - xStar‖ ^ 2
            ∂(minibatchMeasure (Fin 2) 2) ≤
          (1 - (1 / 4 : ℝ) * 1 / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
            6 * ((1 / 4 : ℝ) / (2 : ℕ) + 3 * ((1 / 4 : ℝ) * 1) ^ 2 * (1 / 4 : ℝ) ^ 2 * 1) *
              gradVarianceAt Finset.univ f (1 / 4) xStar / 1) ∧
      (∀ (x₀ : H) (k : ℕ),
        ∫ ω, ‖foMumlIter gf (1 / 4) (1 / 4) 2 ω x₀ k - xStar‖ ^ 2
            ∂(minibatchMeasure (Fin 2) 2) ≤
          (1 - (1 / 4 : ℝ) * 1 / 12) ^ k * ‖x₀ - xStar‖ ^ 2 +
            6 * ((1 / 4 : ℝ) / (2 : ℕ) + 3 * (((1 / 4 : ℝ) * 1) ^ 2) ^ 2 * (1 / 4 : ℝ) ^ 2 * 1) *
              gradVarianceAt Finset.univ f (1 / 4) xStar / 1) := by
  obtain ⟨f, gf, xStar, hsc, hsm, hmin, -, hvar_pos⟩ :=
    exists_nontrivial_metaLoss_witness (H := H) (α := 1 / 4) (by norm_num)
  have hαL : (1 / 4 : ℝ) ≤ 1 / (Real.sqrt 6 * 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hs : Real.sqrt 6 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  refine ⟨f, gf, xStar, hsc, hsm, hmin, hvar_pos, fun x₀ k ↦ ?_, fun x₀ k ↦ ?_⟩
  · exact convergence_of_foMamlIter_perturbed_minibatchMeasure zero_lt_one zero_lt_one hsm hsc
      (by decide) (by norm_num) hαL (by norm_num) (by norm_num) hmin x₀ k
  · exact convergence_of_foMumlIter_perturbed_minibatchMeasure zero_lt_one zero_lt_one hsm hsc
      (by decide) 2 (by norm_num) hαL (by norm_num) (by norm_num) hmin x₀ k

end NonVacuityWitnesses

section TrigSmoothHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasLipschitzGrad_half_norm_sq_add_mul_cos {v₀ : H} (hv₀ : ‖v₀‖ = 1)
    {c : ℝ} (hc : |c| = 2) :
    TauCeti.HasLipschitzGrad 3 (fun x : H ↦ (1 / 2) * ‖x‖ ^ 2 + c * Real.cos ⟪v₀, x⟫)
      (fun x : H ↦ x - (c * Real.sin ⟪v₀, x⟫) • v₀) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcos : HasFDerivAt (fun w : H ↦ c * Real.cos ⟪v₀, w⟫)
        (c • ((-Real.sin ⟪v₀, x⟫) • innerSL ℝ v₀)) x :=
      ((Real.hasDerivAt_cos ⟪v₀, x⟫).comp_hasFDerivAt x (innerSL ℝ v₀).hasFDerivAt).const_mul c
    refine ((hasFDerivAt_half_norm_sq x).add hcos).congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
      real_inner_smul_left, smul_eq_mul]; ring
  · have hdiff : (x - (c * Real.sin ⟪v₀, x⟫) • v₀) - (y - (c * Real.sin ⟪v₀, y⟫) • v₀) =
        (x - y) - (c * (Real.sin ⟪v₀, x⟫ - Real.sin ⟪v₀, y⟫)) • v₀ := by module
    have hsin : |Real.sin ⟪v₀, x⟫ - Real.sin ⟪v₀, y⟫| ≤ ‖x - y‖ :=
      (Real.abs_sin_sub_sin_le _ _).trans <| by
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm v₀ (x - y)).trans_eq (by rw [hv₀, one_mul])
    calc
      ‖(x - (c * Real.sin ⟪v₀, x⟫) • v₀) - (y - (c * Real.sin ⟪v₀, y⟫) • v₀)‖
          ≤ ‖x - y‖ + ‖(c * (Real.sin ⟪v₀, x⟫ - Real.sin ⟪v₀, y⟫)) • v₀‖ := by
            rw [hdiff]; exact norm_sub_le _ _
      _ = ‖x - y‖ + 2 * |Real.sin ⟪v₀, x⟫ - Real.sin ⟪v₀, y⟫| := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hc, hv₀, mul_one]
      _ ≤ 3 * ‖x - y‖ := by linarith

end TrigSmoothHelper

section NonconvexWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Genuinely nonconvex `FO-MAML` and `FO-MuML` non-vacuity witness**: on any nontrivial real
Hilbert space `H`, the `3`-smooth task pair `f 0 x = (1 / 2) * ‖x‖ ^ 2 + 2 * cos ⟪v₀, x⟫`,
`f 1 x = (1 / 2) * ‖x‖ ^ 2 - 2 * cos ⟪v₀, x⟫` (`‖v₀‖ = 1`) satisfies `¬ ConvexOn ℝ univ (f i)` for
every `i`, `-2 ≤ metaLoss Finset.univ f (1 / 12) x`, and `metaGradVariance Finset.univ f (1 / 12) x
≤ 2 ^ 2`, simultaneously instantiating `nonconvex_convergence_of_foMamlIter_minibatchMeasure` and
`nonconvex_convergence_of_foMumlIter_minibatchMeasure` (`s = 2`, `τ = 2`, `α = 1 / 12`,
`β = 1 / 48`). -/
theorem exists_nontrivial_nonconvex_foMaml_witness [Nontrivial H] :
    ∃ (f : Fin 2 → H → ℝ) (gf : Fin 2 → H → H),
      (∀ i, ¬ ConvexOn ℝ univ (f i)) ∧ (∀ i, TauCeti.HasLipschitzGrad 3 (f i) (gf i)) ∧
      (∀ x, -2 ≤ metaLoss Finset.univ f (1 / 12) x) ∧
      (∀ x, metaGradVariance Finset.univ f (1 / 12) x ≤ 2 ^ 2) ∧
      (∀ (x₀ : H) {k : ℕ}, 0 < k →
        (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
            (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f (1 / 12))
              (foMamlIter gf (1 / 12) (1 / 48) ω x₀ t)‖ ^ 2
                ∂(minibatchMeasure (Fin 2) 2)) ≤
          4 / ((1 / 48 : ℝ) * (k : ℝ)) * (metaLoss Finset.univ f (1 / 12) x₀ - (-2)) +
            4 * ((1 / 12 : ℝ) * 3) ^ 2 * ((1 / 12 : ℝ) * 3) ^ 2 * 2 ^ 2 +
            16 * (1 / 48 : ℝ) * 3 *
              (1 / (2 : ℕ) + ((1 / 12 : ℝ) * 3) ^ 2 * ((1 / 12 : ℝ) * 3) ^ 2) * 2 ^ 2) ∧
      (∀ (x₀ : H) {k : ℕ}, 0 < k →
        (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
            (fun t ↦ ∫ ω, ‖∇ (metaLoss Finset.univ f (1 / 12))
              (foMumlIter gf (1 / 12) (1 / 48) 2 ω x₀ t)‖ ^ 2
                ∂(minibatchMeasure (Fin 2) 2)) ≤
          4 / ((1 / 48 : ℝ) * (k : ℝ)) * (metaLoss Finset.univ f (1 / 12) x₀ - (-2)) +
            4 * ((1 / 12 : ℝ) * 3) ^ 2 * (((1 / 12 : ℝ) * 3) ^ 2) ^ 2 * 2 ^ 2 +
            16 * (1 / 48 : ℝ) * 3 *
              (1 / (2 : ℕ) + ((1 / 12 : ℝ) * 3) ^ 2 * (((1 / 12 : ℝ) * 3) ^ 2) ^ 2) * 2 ^ 2) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  let v₀ : H := ‖w‖⁻¹ • w
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hv₀_in : ∀ r : ℝ, ⟪v₀, r • v₀⟫ = r := fun r ↦ by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one]
  let sgn : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -2
  let f : Fin 2 → H → ℝ := fun i x ↦ (1 / 2) * ‖x‖ ^ 2 + sgn i * Real.cos ⟪v₀, x⟫
  let gf : Fin 2 → H → H := fun i x ↦ x - (sgn i * Real.sin ⟪v₀, x⟫) • v₀
  have hsgn_abs : ∀ i : Fin 2, |sgn i| = 2 := fun i ↦ by fin_cases i <;> simp [sgn]
  have hsm : ∀ i, TauCeti.HasLipschitzGrad 3 (f i) (gf i) := fun i ↦
    hasLipschitzGrad_half_norm_sq_add_mul_cos hv₀ (hsgn_abs i)
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hnot_conv : ∀ i : Fin 2, ¬ ConvexOn ℝ univ (f i) := fun i hc ↦ by
    match i with
    | 0 =>
      let u : H := (Real.pi / 2) • v₀
      let v : H := -(Real.pi / 2) • v₀
      have hmid := hc.2 (mem_univ u) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by dsimp only [u, v]; module
      have hf0 : f 0 0 = 2 := by simp [f, sgn]
      have hfu : f 0 u = Real.pi ^ 2 / 8 := by
        dsimp only [f, u, sgn]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hv₀, mul_one, hv₀_in,
          Real.cos_pi_div_two]; simp; ring
      have hfv : f 0 v = Real.pi ^ 2 / 8 := by
        dsimp only [f, v, sgn]
        rw [show -(Real.pi / 2) • v₀ = (-(Real.pi / 2)) • v₀ by simp, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_nonneg (by positivity), hv₀, mul_one, hv₀_in, Real.cos_neg,
          Real.cos_pi_div_two]; simp; ring
      rw [hcomb, smul_eq_mul, smul_eq_mul, hf0, hfu, hfv] at hmid; linarith
    | 1 =>
      let u : H := (Real.pi / 2) • v₀
      let v : H := (3 * Real.pi / 2) • v₀
      have hmid := hc.2 (mem_univ u) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = Real.pi • v₀ := by dsimp only [u, v]; module
      have hsgn1 : sgn 1 = -2 := by simp [sgn]
      have hf_mid : f 1 (Real.pi • v₀) = Real.pi ^ 2 / 2 + 2 := by
        dsimp only [f]
        rw [hsgn1, norm_smul, Real.norm_of_nonneg Real.pi_pos.le, hv₀, mul_one, hv₀_in,
          Real.cos_pi]; ring
      have hfu : f 1 u = Real.pi ^ 2 / 8 := by
        dsimp only [f, u]
        rw [hsgn1, norm_smul, Real.norm_of_nonneg (by positivity), hv₀, mul_one, hv₀_in,
          Real.cos_pi_div_two]; ring
      have hfv : f 1 v = 9 * Real.pi ^ 2 / 8 := by
        dsimp only [f, v]
        have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_two, neg_zero]
        rw [hsgn1, norm_smul, Real.norm_of_nonneg (by positivity), hv₀, mul_one, hv₀_in,
          hcos3]; ring
      rw [hcomb, smul_eq_mul, smul_eq_mul, hf_mid, hfu, hfv] at hmid; linarith
  have hα_pos : (0 : ℝ) < 1 / 12 := by norm_num
  have hαL_lt1 : (1 / 12 : ℝ) * 3 < 1 := by norm_num
  have hF_low : ∀ x : H, -2 ≤ metaLoss Finset.univ f (1 / 12) x := fun x ↦ by
    have hi : ∀ i : Fin 2, -2 ≤ moreauEnv (f i) (1 / 12) x := fun i ↦ by
      rw [moreauEnv_eq_moreauObj_of_hasLipschitzGrad (hsm i) hα_pos hαL_lt1 x, moreauObj_apply]
      set z := moreauProx (f i) (1 / 12) x
      have habs : |sgn i * Real.cos ⟪v₀, z⟫| ≤ 2 := by
        rw [abs_mul, hsgn_abs i]; nlinarith [Real.abs_cos_le_one ⟪v₀, z⟫]
      dsimp only [f]
      linarith [neg_le_of_abs_le habs, show 0 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 by positivity,
        show 0 ≤ 1 / (2 * (1 / 12 : ℝ)) * ‖z - x‖ ^ 2 by positivity]
    rw [metaLoss_apply, Fin.sum_univ_two, show (#(Finset.univ : Finset (Fin 2)) : ℝ)⁻¹ = 1 / 2
      by simp]
    linarith [hi 0, hi 1]
  have hvar : ∀ x : H, metaGradVariance Finset.univ f (1 / 12) x ≤ 2 ^ 2 := fun x ↦ by
    set g0 := ∇ (moreauEnv (f 0) (1 / 12)) x
    set g1 := ∇ (moreauEnv (f 1) (1 / 12)) x
    set z0 := moreauProx (f 0) (1 / 12) x
    set z1 := moreauProx (f 1) (1 / 12) x
    have hrel : ∀ i : Fin 2, (13 / 12 : ℝ) • ∇ (moreauEnv (f i) (1 / 12)) x =
        x - (sgn i * Real.sin ⟪v₀, moreauProx (f i) (1 / 12) x⟫) • v₀ := fun i ↦ by
      have hp := moreauProx_eq_sub_smul_gradient_moreauEnv_of_hasLipschitzGrad (hsm i)
        hα_pos hαL_lt1 x
      have hg := gradient_moreauEnv_eq_grad_moreauProx_of_hasLipschitzGrad (hsm i) hα_pos hαL_lt1 x
      dsimp only [gf] at hg
      calc
        (13 / 12 : ℝ) • ∇ (moreauEnv (f i) (1 / 12)) x
            = ∇ (moreauEnv (f i) (1 / 12)) x + (1 / 12 : ℝ) • ∇ (moreauEnv (f i) (1 / 12)) x := by
              module
        _ = (moreauProx (f i) (1 / 12) x -
              (sgn i * Real.sin ⟪v₀, moreauProx (f i) (1 / 12) x⟫) • v₀) +
              (1 / 12 : ℝ) • ∇ (moreauEnv (f i) (1 / 12)) x := by rw [← hg]
        _ = x - (sgn i * Real.sin ⟪v₀, moreauProx (f i) (1 / 12) x⟫) • v₀ := by rw [hp]; module
    have hsub_g : (13 / 12 : ℝ) • (g0 - g1) =
        -((2 * Real.sin ⟪v₀, z0⟫ + 2 * Real.sin ⟪v₀, z1⟫) • v₀) := by
      have h0 := hrel 0; have h1 := hrel 1
      have hs0 : sgn 0 = 2 := by simp [sgn]
      have hs1 : sgn 1 = -2 := by simp [sgn]
      rw [hs0] at h0; rw [hs1] at h1
      rw [smul_sub, h0, h1]; module
    have hnorm_diff : ‖g0 - g1‖ ≤ 4 := by
      have hn := congr_arg norm hsub_g
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 12), norm_neg, norm_smul,
        Real.norm_eq_abs, hv₀, mul_one] at hn
      have htri := abs_add_le (2 * Real.sin ⟪v₀, z0⟫) (2 * Real.sin ⟪v₀, z1⟫)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      linarith [Real.abs_sin_le_one ⟪v₀, z0⟫, Real.abs_sin_le_one ⟪v₀, z1⟫]
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        DifferentiableAt ℝ (moreauEnv (f i) (1 / 12)) x := fun i _ ↦
      ((hasLipschitzGrad_moreauEnv_of_hasLipschitzGrad (hsm i) hα_pos hαL_lt1).hasFDerivAt
        x).differentiableAt
    have hc : (#(Finset.univ : Finset (Fin 2)) : ℝ)⁻¹ = (1 / 2 : ℝ) := by simp
    have hg_meta : ∇ (metaLoss Finset.univ f (1 / 12)) x = (1 / 2 : ℝ) • (g0 + g1) := by
      rw [gradient_metaLoss hd, Fin.sum_univ_two, hc]
    have hd0 : g0 - (1 / 2 : ℝ) • (g0 + g1) = (1 / 2 : ℝ) • (g0 - g1) := by module
    have hd1 : g1 - (1 / 2 : ℝ) • (g0 + g1) = -((1 / 2 : ℝ) • (g0 - g1)) := by module
    rw [metaGradVariance_apply, Fin.sum_univ_two, hg_meta, hc, hd0, hd1, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [norm_nonneg (g0 - g1)]
  refine ⟨f, gf, hnot_conv, hsm, hF_low, hvar, fun x₀ {k} hk ↦ ?_, fun x₀ {k} hk ↦ ?_⟩
  · exact nonconvex_convergence_of_foMamlIter_minibatchMeasure (by norm_num) hsm hF_low hvar
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x₀ hk
  · exact nonconvex_convergence_of_foMumlIter_minibatchMeasure (by norm_num) hsm hF_low hvar
      (by decide) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x₀ hk

end NonconvexWitness

end Papers.arxiv_2301_06806

end
