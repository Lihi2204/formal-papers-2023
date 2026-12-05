module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Francesca R. Crucinio, Anna
   Korba, "A connection between Tempering and Entropic Mirror Descent", arXiv:2310.11914 (v1),
   https://arxiv.org/abs/2310.11914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_11914.Defs
public import Papers.arxiv_2310_11914.MirrorDescentRate
public import Papers.arxiv_2310_11914.TemperingConnections
public import Papers.arxiv_2310_11914.TemperingFDivergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Papers.arxiv_2310_11914.ExamplesAndAlgorithms
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Joint non-vacuity witnesses for *A connection between Tempering and Entropic Mirror Descent*
(`arXiv:2310.11914v1`) under standard Lean axioms, verifying simultaneous satisfiability of all
hypotheses on genuine non-degenerate measure domains:

* `exists_prop_rate_md_gaussian_witness`: Gaussian witness (`N(0, 1) → N(1, 1)`) for
  Proposition 1 (`prop_rate_md`).
* `exists_prop_fdiv_gaussian_witness`: Gaussian `χ²`-divergence witness (`N(0, 1) → N(1, 1)`) for
  Proposition 2 (`tendsto_fDiv_temperedMeasure_sub_quadratic`,
  `isBigO_fDiv_temperedMeasure_sub_quadratic`).
* `exists_klDiv_decrease_mirrorDescent_witness`: continuous `[0, 1]` probability-density witness for
  `HasFirstVariationOn` of `negEntropy`, `IsMirrorDescentStep`, and one-step KL descent
  (`klDiv_decrease_of_mirrorDescent`).
-/

open MeasureTheory Filter Topology Asymptotics InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11914

public section

noncomputable section

section JointWitnesses

private lemma gaussian_rnDeriv_gaussianReal_zero_ae (m : ℝ) :
    (fun x : ℝ ↦ ((gaussianReal m 1).rnDeriv (gaussianReal 0 1) x).toReal)
      =ᵐ[gaussianReal 0 1] fun x ↦ Real.exp (m * x - m ^ 2 / 2) := by
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (m * x - m ^ 2 / 2)) :=
    ((measurable_const.mul measurable_id).sub measurable_const).exp.ennreal_ofReal
  have hwd : gaussianReal m 1 = (gaussianReal 0 1).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (m * x - m ^ 2 / 2)) := by
    rw [gaussianReal_of_var_ne_zero m one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul volume (measurable_gaussianPDF 0 1) hmeas]
    congr 1; ext x
    simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hrn : (gaussianReal m 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ ENNReal.ofReal (Real.exp (m * x - m ^ 2 / 2)) := by
    rw [hwd]; exact Measure.rnDeriv_withDensity (gaussianReal 0 1) hmeas
  filter_upwards [hrn] with x hx
  simp only [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma gaussian_ll_int (m₁ m₂ : ℝ) :
    Integrable (llr (gaussianReal m₁ 1) (gaussianReal 0 1)) (gaussianReal m₂ 1) := by
  have hac : gaussianReal m₂ 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous m₂ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hint : Integrable (fun x : ℝ ↦ m₁ * x - m₁ ^ 2 / 2) (gaussianReal m₂ 1) :=
    (((memLp_id_gaussianReal (μ := m₂) (v := 1) 1).integrable le_rfl).const_mul m₁).sub
      (integrable_const _)
  refine hint.congr (hac.ae_eq ?_).symm
  filter_upwards [gaussian_rnDeriv_gaussianReal_zero_ae m₁] with x hx
  change Real.log ((gaussianReal m₁ 1).rnDeriv (gaussianReal 0 1) x).toReal = _
  rw [hx, Real.log_exp]

/-- Joint intended-domain non-vacuity witness for Proposition 1 (`prop_rate_md`):
for `ref = N(0, 1)`, `π = N(1, 1)`, `γ_k = 1 / 2`, and `μ_k = N(1 - (1 / 2)^k, 1)`, all
hypotheses of `prop_rate_md` hold simultaneously and yield a nontrivial convergence bound. -/
theorem exists_prop_rate_md_gaussian_witness (n : ℕ) (hn : 1 ≤ n) :
    let ref : Measure ℝ := gaussianReal 0 1
    let π : Measure ℝ := gaussianReal 1 1
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    let μ : ℕ → Measure ℝ := fun k ↦ gaussianReal (1 - (1 / 2 : ℝ) ^ k) 1
    (∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1) ∧
      (∀ k ≤ n, IsProbabilityMeasure (μ k)) ∧ (π ≪ ref) ∧
      (∀ k ≤ n, μ k ≪ π) ∧ (∀ k ≤ n, π ≪ μ k) ∧
      (∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = μ k) → (m₂ = π ∨ ∃ k ≤ n, m₂ = μ k) →
        Integrable (llr m₁ ref) m₂) ∧
      (∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μ (k + 1)).rnDeriv ref x).toReal =
        Z * ((μ k).rnDeriv ref x).toReal ^ (1 - γ (k + 1)) *
          (π.rnDeriv ref x).toReal ^ γ (k + 1)) ∧
      (klDiv (μ n) π).toReal ≤
        (rateCoeffGeneral 1 γ n / γ 1) * (klDiv π (μ 0)).toReal := by
  intro ref π γ μ
  have hγ : ∀ k ∈ Finset.Icc 1 n, 0 < γ k ∧ γ k < 1 := fun _ _ ↦ by norm_num [γ]
  have hprob : ∀ k ≤ n, IsProbabilityMeasure (μ k) := fun k _ ↦ by dsimp [μ]; infer_instance
  have hπ_ref : π ≪ ref :=
    (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hμ_π : ∀ k ≤ n, μ k ≪ π := fun k _ ↦
    (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 1 one_ne_zero)
  have hπ_μ : ∀ k ≤ n, π ≪ μ k := fun k _ ↦
    (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  have hint_ref : ∀ m₁ m₂, (m₁ = π ∨ ∃ k ≤ n, m₁ = μ k) → (m₂ = π ∨ ∃ k ≤ n, m₂ = μ k) →
      Integrable (llr m₁ ref) m₂ := by
    intro m₁ m₂ hm₁ hm₂
    rcases hm₁ with rfl | ⟨k₁, _, rfl⟩ <;> rcases hm₂ with rfl | ⟨k₂, _, rfl⟩ <;>
      exact gaussian_ll_int _ _
  have hstep : ∀ k < n, ∃ Z : ℝ, 0 < Z ∧ ∀ᵐ x ∂ref, ((μ (k + 1)).rnDeriv ref x).toReal =
      Z * ((μ k).rnDeriv ref x).toReal ^ (1 - γ (k + 1)) *
        (π.rnDeriv ref x).toReal ^ γ (k + 1) := fun k _ ↦ by
    set m₀ : ℝ := 1 - (1 / 2 : ℝ) ^ k
    set m₁ : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 1)
    let Z : ℝ := Real.exp (-m₁ ^ 2 / 2 + (1 / 2 : ℝ) * m₀ ^ 2 / 2 + 1 / 4)
    refine ⟨Z, Real.exp_pos _, ?_⟩
    filter_upwards [gaussian_rnDeriv_gaussianReal_zero_ae m₁,
      gaussian_rnDeriv_gaussianReal_zero_ae m₀,
      gaussian_rnDeriv_gaussianReal_zero_ae 1] with x hx₁ hx₀ hxπ
    rw [show μ (k + 1) = gaussianReal m₁ 1 from rfl, show μ k = gaussianReal m₀ 1 from rfl,
      hx₁, hx₀, hxπ]
    simp only [γ, ← Real.exp_mul]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hm : m₁ = (1 - (1 / 2 : ℝ)) * m₀ + (1 / 2 : ℝ) := by simp only [m₀, m₁]; ring
    simp only [hm]
    ring
  exact ⟨hγ, hprob, hπ_ref, hμ_π, hπ_μ, hint_ref, hstep,
    prop_rate_md hn hγ hprob hπ_ref hμ_π hπ_μ hint_ref hstep⟩

private lemma convexOn_sq_sub_one : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
      a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  change (a * x + b * y - 1) ^ 2 ≤ a * (x - 1) ^ 2 + b * (y - 1) ^ 2
  linarith

private lemma deriv_exp_quad (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t * a - t ^ 2 / 2))
      ((a - u) * Real.exp (u * a - u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * a - t ^ 2 / 2) (a - u) u :=
    (((hasDerivAt_id' u).mul_const a).sub (((hasDerivAt_id' u).fun_pow 2).div_const 2)).congr_deriv
      (by norm_num)
  convert h1.exp using 1; ring

private lemma deriv2_exp_quad (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a - t) * Real.exp (t * a - t ^ 2 / 2))
      (((a - u) ^ 2 - 1) * Real.exp (u * a - u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a - t) (-1) u := (hasDerivAt_id' u).const_sub a
  convert h1.mul (deriv_exp_quad a u) using 1; ring

private lemma deriv3_exp_quad (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((a - t) ^ 2 - 1) * Real.exp (t * a - t ^ 2 / 2))
      (((a - u) ^ 3 - 3 * (a - u)) * Real.exp (u * a - u ^ 2 / 2)) u := by
  have hsub : HasDerivAt (fun t : ℝ ↦ a - t) (-1) u := (hasDerivAt_id' u).const_sub a
  have h1 : HasDerivAt (fun t : ℝ ↦ (a - t) ^ 2 - 1) (-2 * (a - u)) u :=
    ((hsub.fun_pow 2).sub_const 1).congr_deriv (by norm_num)
  convert h1.mul (deriv_exp_quad a u) using 1; ring

private lemma deriv_exp_quad_sq (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t * a - t ^ 2))
      (2 * (a - u) * Real.exp (2 * u * a - u ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t * a - t ^ 2) (2 * (a - u)) u :=
    ((((hasDerivAt_id' u).const_mul 2).mul_const a).sub
      ((hasDerivAt_id' u).fun_pow 2)).congr_deriv (by norm_num; ring)
  convert h1.exp using 1; ring

private lemma deriv2_exp_quad_sq (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * (a - t) * Real.exp (2 * t * a - t ^ 2))
      ((4 * (a - u) ^ 2 - 2) * Real.exp (2 * u * a - u ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (a - t)) (-2) u :=
    (((hasDerivAt_id' u).const_sub a).const_mul 2).congr_deriv (by ring)
  convert h1.mul (deriv_exp_quad_sq a u) using 1; ring

private lemma deriv3_exp_quad_sq (a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (4 * (a - t) ^ 2 - 2) * Real.exp (2 * t * a - t ^ 2))
      ((8 * (a - u) ^ 3 - 12 * (a - u)) * Real.exp (2 * u * a - u ^ 2)) u := by
  have hsub : HasDerivAt (fun t : ℝ ↦ a - t) (-1) u := (hasDerivAt_id' u).const_sub a
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * (a - t) ^ 2 - 2) (-8 * (a - u)) u :=
    (((hsub.fun_pow 2).const_mul 4).sub_const 2).congr_deriv (by norm_num; ring)
  convert h1.mul (deriv_exp_quad_sq a u) using 1; ring

private lemma abs_pow_le_factorial_mul_exp (x : ℝ) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h
  have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg hx]; linarith [Real.exp_pos x]
  exact h.trans ((mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))

/-- Joint intended-domain non-vacuity witness for Proposition 2
(`tendsto_fDiv_temperedMeasure_sub_quadratic` and `isBigO_fDiv_temperedMeasure_sub_quadratic`) on
`μ₀ = N(0, 1)`, `π = N(1, 1)`, and `χ²`-divergence `f(t) = (t - 1)^2` at `λ = 0` (`δ = 1 / 2`,
`a = -1`, `b = 1`). -/
theorem exists_prop_fdiv_gaussian_witness :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let π : Measure ℝ := gaussianReal 1 1
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let lam : ℝ := 0
    let δ : ℝ := 1 / 2
    let a : ℝ := -1
    let b : ℝ := 1
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
      (∀ u > 0, DifferentiableAt ℝ f u) ∧
      (∀ u > 0, DifferentiableAt ℝ (deriv f) u) ∧
      (∀ u > 0, DifferentiableAt ℝ (deriv (deriv f)) u) ∧
      0 < δ ∧ Metric.ball lam δ ⊆ Set.Ioo a b ∧
      Integrable (fun x ↦ Real.exp (a * logDensityRatio π μ₀ x)) μ₀ ∧
      Integrable (fun x ↦ Real.exp (b * logDensityRatio π μ₀ x)) μ₀ ∧
      (∀ t ∈ Metric.ball lam δ, Integrable (fun x ↦ f (Real.exp
        ((t - lam) * logDensityRatio π μ₀ x - (logPartition π μ₀ t - logPartition π μ₀ lam))))
        (temperedMeasure π μ₀ lam)) ∧
      (∃ bound₁ : ℝ → ℝ, Integrable bound₁ (temperedMeasure π μ₀ lam) ∧
        ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ, ‖deriv (fun u ↦
          f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
            (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ bound₁ x) ∧
      (∃ bound₂ : ℝ → ℝ, Integrable bound₂ (temperedMeasure π μ₀ lam) ∧
        ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ, ‖iteratedDeriv 2 (fun u ↦
          f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
            (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ bound₂ x) ∧
      (∃ bound₃ : ℝ → ℝ, Integrable bound₃ (temperedMeasure π μ₀ lam) ∧
        ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ, ‖iteratedDeriv 3 (fun u ↦
          f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
            (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ bound₃ x) ∧
      Tendsto (fun h ↦ ((fDiv f (temperedMeasure π μ₀ (lam + h))
        (temperedMeasure π μ₀ lam)).toReal -
        (deriv (deriv f) 1 * temperingFisherInfo π μ₀ lam / 2) * h ^ 2) / h ^ 2)
        (𝓝[≠] 0) (𝓝 0) ∧
      ((fun h ↦ (fDiv f (temperedMeasure π μ₀ (lam + h)) (temperedMeasure π μ₀ lam)).toReal -
        (deriv (deriv f) 1 * temperingFisherInfo π μ₀ lam / 2) * h ^ 2) =O[𝓝 0]
        fun h ↦ h ^ 3) := by
  intro μ₀ π f lam δ a b
  have hf : ConvexOn ℝ (Set.Ioi 0) f := convexOn_sq_sub_one
  have hf1 : f 1 = 0 := by simp [f]
  have hfdiff : ∀ u > 0, DifferentiableAt ℝ f u := fun u _ ↦
    ((differentiableAt_id.sub_const 1).pow 2)
  have hderiv_f : deriv f = fun u : ℝ ↦ 2 * (u - 1) := funext fun u ↦ by
    change deriv (fun t : ℝ ↦ (t - 1) ^ 2) u = 2 * (u - 1)
    simp
  have hfdiff₂ : ∀ u > 0, DifferentiableAt ℝ (deriv f) u := fun u _ ↦ by
    rw [hderiv_f]; exact (differentiableAt_id.sub_const 1).const_mul 2
  have hderiv2_f : deriv (deriv f) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hderiv_f]; ext u; simp
  have hfdiff₃ : ∀ u > 0, DifferentiableAt ℝ (deriv (deriv f)) u := fun u _ ↦ by
    rw [hderiv2_f]; exact differentiableAt_const _
  have hδ : 0 < δ := by norm_num [δ]
  have hball : Metric.ball lam δ ⊆ Set.Ioo a b := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    dsimp only [lam, δ, a, b] at ht ⊢
    rw [sub_zero, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hint_exp : ∀ c : ℝ, Integrable (fun x ↦ Real.exp (c * logDensityRatio π μ₀ x)) μ₀ :=
    fun c ↦ by
      refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).const_mul
        (Real.exp (-(c / 2)))).congr ?_
      filter_upwards [logDensityRatio_gaussian_mean 1] with x hx
      rw [hx]; simp only [one_mul, ← Real.exp_add]; congr 1; ring
  have ha := hint_exp a
  have hb := hint_exp b
  have htemp : temperedMeasure π μ₀ lam = μ₀ := by simp [lam, temperedMeasure_zero]
  have hpsi : ∀ t : ℝ, logPartition π μ₀ t = (t ^ 2 - t) / 2 := fun t ↦ by
    simpa using logPartition_gaussian_mean 1 t
  have hs : ∀ᵐ x ∂μ₀, logDensityRatio π μ₀ x = x - 1 / 2 := by
    filter_upwards [logDensityRatio_gaussian_mean 1] with x hx; simpa using hx
  have hfun_eq : ∀ᵐ x ∂μ₀, ∀ t : ℝ,
      f (Real.exp ((t - lam) * logDensityRatio π μ₀ x -
          (logPartition π μ₀ t - logPartition π μ₀ lam))) =
        Real.exp (2 * t * x - t ^ 2) - 2 * Real.exp (t * x - t ^ 2 / 2) + 1 := by
    filter_upwards [hs] with x hx t
    rw [hx, hpsi t, hpsi lam]
    simp only [f, lam, sub_zero, zero_pow two_ne_zero, zero_div]
    have hexp2 : (Real.exp (t * (x - 1 / 2) - (t ^ 2 - t) / 2)) ^ 2 =
        Real.exp (2 * t * x - t ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp1 : Real.exp (t * (x - 1 / 2) - (t ^ 2 - t) / 2) =
        Real.exp (t * x - t ^ 2 / 2) := by congr 1; ring
    rw [sub_sq, hexp2, hexp1, one_pow, mul_one]
  have hfInt : ∀ t ∈ Metric.ball lam δ, Integrable (fun x ↦ f (Real.exp
      ((t - lam) * logDensityRatio π μ₀ x - (logPartition π μ₀ t - logPartition π μ₀ lam))))
      (temperedMeasure π μ₀ lam) := fun t _ ↦ by
    rw [htemp]
    have hi2 : Integrable (fun x : ℝ ↦ Real.exp (2 * t * x - t ^ 2)) μ₀ := by
      refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * t)).const_mul
        (Real.exp (-t ^ 2))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hi1 : Integrable (fun x : ℝ ↦ Real.exp (t * x - t ^ 2 / 2)) μ₀ := by
      refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t).const_mul
        (Real.exp (-t ^ 2 / 2))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    refine (((hi2.sub (hi1.const_mul 2)).add (integrable_const 1))).congr ?_
    filter_upwards [hfun_eq] with x hx; exact (hx t).symm
  let B : ℝ → ℝ := fun x ↦ 3000 * (Real.exp (2 * x) + Real.exp (-2 * x) + 1)
  have hB_int : Integrable B (temperedMeasure π μ₀ lam) := by
    rw [htemp]
    exact (((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 2).add
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-2))).add
      (integrable_const 1)).const_mul 3000
  have hbound_aux : ∀ x : ℝ, ∀ t ∈ Metric.ball lam δ,
      (Real.exp (2 * t * x - t ^ 2) ≤ Real.exp x + Real.exp (-x) ∧
        Real.exp (t * x - t ^ 2 / 2) ≤ Real.exp x + Real.exp (-x)) ∧
      (|x - t| ≤ |x| + 1) := fun x t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    dsimp only [lam, δ] at ht
    rw [sub_zero, abs_lt] at ht
    have htx : t * x ≤ |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; nlinarith [ht.1, ht.2]
      · rw [abs_of_neg hx]; nlinarith [ht.1, ht.2]
    have h2tx : 2 * t * x ≤ |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; nlinarith [ht.1, ht.2]
      · rw [abs_of_neg hx]; nlinarith [ht.1, ht.2]
    have hexp_abs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_neg hx]; linarith [Real.exp_pos x]
    have h1 : Real.exp (2 * t * x - t ^ 2) ≤ Real.exp x + Real.exp (-x) :=
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])).trans hexp_abs
    have h2 : Real.exp (t * x - t ^ 2 / 2) ≤ Real.exp x + Real.exp (-x) :=
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])).trans hexp_abs
    have h3 : |x - t| ≤ |x| + 1 :=
      (abs_sub x t).trans (by linarith [abs_lt.mpr ht])
    exact ⟨⟨h1, h2⟩, h3⟩
  have hpoly_exp : ∀ x : ℝ, ∀ k : ℕ, k ≤ 3 →
      (|x| + 1) ^ k * (Real.exp x + Real.exp (-x)) ≤
        100 * (Real.exp (2 * x) + Real.exp (-2 * x) + 1) := fun x k hk ↦ by
    have hpow : (|x| + 1) ^ k ≤ (|x| + 1) ^ 3 :=
      pow_le_pow_right₀ (by linarith [abs_nonneg x]) hk
    have hcube : (|x| + 1) ^ 3 ≤ 4 * (|x| ^ 3 + 1) := by
      have hx : 0 ≤ |x| := abs_nonneg x
      nlinarith [sq_nonneg (|x| - 1)]
    have h3 := abs_pow_le_factorial_mul_exp x 3
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac] at h3
    have hexp_sq :
        (Real.exp x + Real.exp (-x)) ^ 2 = Real.exp (2 * x) + Real.exp (-2 * x) + 2 := by
      have hmul : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2x : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
        rw [← Real.exp_nat_mul]; simp
      have h2nx : (Real.exp (-x)) ^ 2 = Real.exp (-2 * x) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [show (Real.exp x + Real.exp (-x)) ^ 2 =
        (Real.exp x) ^ 2 + 2 * (Real.exp x * Real.exp (-x)) + (Real.exp (-x)) ^ 2 by ring]
    have h1 : (1 : ℝ) ≤ Real.exp x + Real.exp (-x) := by
      have := Real.add_one_le_exp x
      have := Real.add_one_le_exp (-x)
      linarith
    have hE_nn : 0 ≤ Real.exp x + Real.exp (-x) := by positivity
    have hprod_le : (|x| ^ 3 + 1) * (Real.exp x + Real.exp (-x)) ≤
        7 * (Real.exp x + Real.exp (-x)) ^ 2 := by
      have hsum_le : |x| ^ 3 + 1 ≤ 7 * (Real.exp x + Real.exp (-x)) := by linarith
      exact (mul_le_mul_of_nonneg_right hsum_le hE_nn).trans_eq (by ring)
    calc (|x| + 1) ^ k * (Real.exp x + Real.exp (-x))
        ≤ 4 * ((|x| ^ 3 + 1) * (Real.exp x + Real.exp (-x))) := by
          nlinarith [hpow, hcube]
      _ ≤ 4 * (7 * (Real.exp x + Real.exp (-x)) ^ 2) := by linarith
      _ = 28 * (Real.exp (2 * x) + Real.exp (-2 * x) + 2) := by rw [hexp_sq]; ring
      _ ≤ 100 * (Real.exp (2 * x) + Real.exp (-2 * x) + 1) := by
          nlinarith [Real.exp_pos (2 * x), Real.exp_pos (-2 * x)]
  have hB1 : ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ,
      ‖deriv (fun u ↦ f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ B x := by
    rw [htemp]; filter_upwards [hfun_eq] with x hx t ht
    have hfn : (fun u ↦ f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) =
        fun u ↦ Real.exp (2 * u * x - u ^ 2) - 2 * Real.exp (u * x - u ^ 2 / 2) + 1 :=
      funext hx
    rw [hfn]
    have hd :
        deriv (fun u ↦ Real.exp (2 * u * x - u ^ 2) - 2 * Real.exp (u * x - u ^ 2 / 2) + 1) t =
          2 * (x - t) * Real.exp (2 * t * x - t ^ 2) -
            2 * ((x - t) * Real.exp (t * x - t ^ 2 / 2)) :=
      (((deriv_exp_quad_sq x t).sub ((deriv_exp_quad x t).const_mul 2)).add_const 1).deriv
    rw [hd, Real.norm_eq_abs]
    obtain ⟨⟨he2, he1⟩, hxt⟩ := hbound_aux x t ht
    have h1 := hpoly_exp x 1 (by omega)
    simp only [pow_one] at h1
    have htri : |2 * (x - t) * Real.exp (2 * t * x - t ^ 2) -
        2 * ((x - t) * Real.exp (t * x - t ^ 2 / 2))| ≤
        2 * |x - t| * Real.exp (2 * t * x - t ^ 2) +
          2 * |x - t| * Real.exp (t * x - t ^ 2 / 2) := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      linarith
    have hle : 2 * |x - t| * Real.exp (2 * t * x - t ^ 2) +
        2 * |x - t| * Real.exp (t * x - t ^ 2 / 2) ≤
        4 * ((|x| + 1) * (Real.exp x + Real.exp (-x))) := by
      nlinarith [abs_nonneg x, Real.exp_pos (2 * t * x - t ^ 2), Real.exp_pos (t * x - t ^ 2 / 2)]
    have hBge : 4 * (100 * (Real.exp (2 * x) + Real.exp (-2 * x) + 1)) ≤ B x := by
      have : (0 : ℝ) ≤ Real.exp (2 * x) + Real.exp (-2 * x) + 1 := by positivity
      simp only [B]; linarith
    exact htri.trans (hle.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans hBge))
  have hB2 : ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ,
      ‖iteratedDeriv 2 (fun u ↦ f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ B x := by
    rw [htemp]; filter_upwards [hfun_eq] with x hx t ht
    have hfn : (fun u ↦ f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) =
        fun u ↦ Real.exp (2 * u * x - u ^ 2) - 2 * Real.exp (u * x - u ^ 2 / 2) + 1 :=
      funext hx
    rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun u ↦ Real.exp (2 * u * x - u ^ 2) -
        2 * Real.exp (u * x - u ^ 2 / 2) + 1) =
        fun u ↦ 2 * (x - u) * Real.exp (2 * u * x - u ^ 2) -
          2 * ((x - u) * Real.exp (u * x - u ^ 2 / 2)) := funext fun u ↦
      (((deriv_exp_quad_sq x u).sub ((deriv_exp_quad x u).const_mul 2)).add_const 1).deriv
    rw [hd1]
    have hd2 : deriv (fun u ↦ 2 * (x - u) * Real.exp (2 * u * x - u ^ 2) -
        2 * ((x - u) * Real.exp (u * x - u ^ 2 / 2))) t =
        (4 * (x - t) ^ 2 - 2) * Real.exp (2 * t * x - t ^ 2) -
          2 * (((x - t) ^ 2 - 1) * Real.exp (t * x - t ^ 2 / 2)) :=
      ((deriv2_exp_quad_sq x t).sub ((deriv2_exp_quad x t).const_mul 2)).deriv
    rw [hd2, Real.norm_eq_abs]
    obtain ⟨⟨he2, he1⟩, hxt⟩ := hbound_aux x t ht
    have h2 := hpoly_exp x 2 (by omega)
    have hxt2 : (x - t) ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs (x - t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hxt 2
    have htri : |(4 * (x - t) ^ 2 - 2) * Real.exp (2 * t * x - t ^ 2) -
        2 * (((x - t) ^ 2 - 1) * Real.exp (t * x - t ^ 2 / 2))| ≤
        (4 * (|x| + 1) ^ 2 + 2) * Real.exp (2 * t * x - t ^ 2) +
          (2 * (|x| + 1) ^ 2 + 2) * Real.exp (t * x - t ^ 2 / 2) := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      have ha1 : |4 * (x - t) ^ 2 - 2| ≤ 4 * (|x| + 1) ^ 2 + 2 :=
        (abs_sub _ _).trans (by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith)
      have ha2 : |(x - t) ^ 2 - 1| ≤ (|x| + 1) ^ 2 + 1 :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_one]
          linarith)
      nlinarith [Real.exp_pos (2 * t * x - t ^ 2), Real.exp_pos (t * x - t ^ 2 / 2)]
    have hge1 : (1 : ℝ) ≤ (|x| + 1) ^ 2 :=
      one_le_pow₀ (by linarith [abs_nonneg x])
    have hle : (4 * (|x| + 1) ^ 2 + 2) * Real.exp (2 * t * x - t ^ 2) +
        (2 * (|x| + 1) ^ 2 + 2) * Real.exp (t * x - t ^ 2 / 2) ≤
        10 * ((|x| + 1) ^ 2 * (Real.exp x + Real.exp (-x))) := by
      nlinarith [Real.exp_pos (2 * t * x - t ^ 2), Real.exp_pos (t * x - t ^ 2 / 2),
        Real.exp_pos x, Real.exp_pos (-x)]
    have hBge : 10 * (100 * (Real.exp (2 * x) + Real.exp (-2 * x) + 1)) ≤ B x := by
      have : (0 : ℝ) ≤ Real.exp (2 * x) + Real.exp (-2 * x) + 1 := by positivity
      simp only [B]; linarith
    exact htri.trans (hle.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans hBge))
  have hB3 : ∀ᵐ x ∂(temperedMeasure π μ₀ lam), ∀ t ∈ Metric.ball lam δ,
      ‖iteratedDeriv 3 (fun u ↦ f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) t‖ ≤ B x := by
    rw [htemp]; filter_upwards [hfun_eq] with x hx t ht
    have hfn : (fun u ↦ f (Real.exp ((u - lam) * logDensityRatio π μ₀ x -
        (logPartition π μ₀ u - logPartition π μ₀ lam)))) =
        fun u ↦ Real.exp (2 * u * x - u ^ 2) - 2 * Real.exp (u * x - u ^ 2 / 2) + 1 :=
      funext hx
    rw [hfn, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun u ↦ Real.exp (2 * u * x - u ^ 2) -
        2 * Real.exp (u * x - u ^ 2 / 2) + 1) =
        fun u ↦ 2 * (x - u) * Real.exp (2 * u * x - u ^ 2) -
          2 * ((x - u) * Real.exp (u * x - u ^ 2 / 2)) := funext fun u ↦
      (((deriv_exp_quad_sq x u).sub ((deriv_exp_quad x u).const_mul 2)).add_const 1).deriv
    have hd2 : deriv (fun u ↦ 2 * (x - u) * Real.exp (2 * u * x - u ^ 2) -
        2 * ((x - u) * Real.exp (u * x - u ^ 2 / 2))) =
        fun u ↦ (4 * (x - u) ^ 2 - 2) * Real.exp (2 * u * x - u ^ 2) -
          2 * (((x - u) ^ 2 - 1) * Real.exp (u * x - u ^ 2 / 2)) := funext fun u ↦
      ((deriv2_exp_quad_sq x u).sub ((deriv2_exp_quad x u).const_mul 2)).deriv
    rw [hd1, hd2]
    have hd3 : deriv (fun u ↦ (4 * (x - u) ^ 2 - 2) * Real.exp (2 * u * x - u ^ 2) -
        2 * (((x - u) ^ 2 - 1) * Real.exp (u * x - u ^ 2 / 2))) t =
        (8 * (x - t) ^ 3 - 12 * (x - t)) * Real.exp (2 * t * x - t ^ 2) -
          2 * (((x - t) ^ 3 - 3 * (x - t)) * Real.exp (t * x - t ^ 2 / 2)) :=
      ((deriv3_exp_quad_sq x t).sub ((deriv3_exp_quad x t).const_mul 2)).deriv
    rw [hd3, Real.norm_eq_abs]
    obtain ⟨⟨he2, he1⟩, hxt⟩ := hbound_aux x t ht
    have h3 := hpoly_exp x 3 (by omega)
    have hge1 : (1 : ℝ) ≤ (|x| + 1) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg x])
    have hge1' : |x - t| ≤ (|x| + 1) ^ 3 := by
      calc |x - t| ≤ |x| + 1 := hxt
        _ = (|x| + 1) * 1 := (mul_one _).symm
        _ ≤ (|x| + 1) * (|x| + 1) ^ 2 := mul_le_mul_of_nonneg_left hge1 (by linarith [abs_nonneg x])
        _ = (|x| + 1) ^ 3 := by ring
    have hxt3 : |x - t| ^ 3 ≤ (|x| + 1) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hxt 3
    have ha1 : |8 * (x - t) ^ 3 - 12 * (x - t)| ≤ 20 * (|x| + 1) ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      linarith
    have ha2 : |(x - t) ^ 3 - 3 * (x - t)| ≤ 4 * (|x| + 1) ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have htri : |(8 * (x - t) ^ 3 - 12 * (x - t)) * Real.exp (2 * t * x - t ^ 2) -
        2 * (((x - t) ^ 3 - 3 * (x - t)) * Real.exp (t * x - t ^ 2 / 2))| ≤
        20 * (|x| + 1) ^ 3 * Real.exp (2 * t * x - t ^ 2) +
          8 * (|x| + 1) ^ 3 * Real.exp (t * x - t ^ 2 / 2) := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (2 * t * x - t ^ 2), Real.exp_pos (t * x - t ^ 2 / 2)]
    have hpow3_nn : 0 ≤ (|x| + 1) ^ 3 := by positivity
    have hle : 20 * (|x| + 1) ^ 3 * Real.exp (2 * t * x - t ^ 2) +
        8 * (|x| + 1) ^ 3 * Real.exp (t * x - t ^ 2 / 2) ≤
        28 * ((|x| + 1) ^ 3 * (Real.exp x + Real.exp (-x))) := by
      nlinarith [mul_le_mul_of_nonneg_left he2 hpow3_nn,
        mul_le_mul_of_nonneg_left he1 hpow3_nn]
    have hBge : 28 * (100 * (Real.exp (2 * x) + Real.exp (-2 * x) + 1)) ≤ B x := by
      have : (0 : ℝ) ≤ Real.exp (2 * x) + Real.exp (-2 * x) + 1 := by positivity
      simp only [B]; linarith
    exact htri.trans (hle.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans hBge))
  exact ⟨hf, hf1, hfdiff, hfdiff₂, hfdiff₃, hδ, hball, ha, hb, hfInt,
    ⟨B, hB_int, hB1⟩, ⟨B, hB_int, hB2⟩, ⟨B, hB_int, hB3⟩,
    tendsto_fDiv_temperedMeasure_sub_quadratic hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt
      hB_int hB1 hB_int hB2,
    isBigO_fDiv_temperedMeasure_sub_quadratic hf hf1 hfdiff hfdiff₂ hδ hball ha hb hfInt
      hB_int hB1 hB_int hB2 hfdiff₃ hB_int hB3⟩

private lemma ac_of_ae_rnDeriv_pos {α : Type*} [MeasurableSpace α] {π μ₀ : Measure α}
    (hpos : ∀ᵐ x ∂μ₀, 0 < π.rnDeriv μ₀ x) : μ₀ ≪ π := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hπs ↦ ?_
  have hle : ∫⁻ x in s, π.rnDeriv μ₀ x ∂μ₀ ≤ π s := Measure.setLIntegral_rnDeriv_le s
  rw [hπs, nonpos_iff_eq_zero, lintegral_eq_zero_iff (Measure.measurable_rnDeriv π μ₀)] at hle
  have hzero : ∀ᵐ x ∂μ₀, x ∈ s → π.rnDeriv μ₀ x = 0 :=
    (ae_restrict_iff' hs).mp hle
  have hnot : ∀ᵐ x ∂μ₀, x ∉ s := by
    filter_upwards [hpos, hzero] with x hx_pos hx_z hxs
    exact hx_pos.ne' (hx_z hxs)
  exact measure_mono_null (show s ⊆ {x | ¬ x ∉ s} from fun x hx hxn ↦ hxn hx) (ae_iff.mp hnot)

private lemma hasFirstVariationOn_negEntropy_of_bounded {α : Type*} [MeasurableSpace α]
    {ref : Measure α} [IsProbabilityMeasure ref] {C : Set (Measure α)}
    (hC : ∀ m ∈ C, IsProbabilityMeasure m ∧ m ≪ ref ∧
      ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
        ∀ᵐ x ∂ref, c ≤ (m.rnDeriv ref x).toReal ∧ (m.rnDeriv ref x).toReal ≤ M)
    {ν : Measure α} (hν : ν ∈ C) :
    HasFirstVariationOn (negEntropy ref) C ν (fun x ↦ llr ν ref x) := by
  rw [hasFirstVariationOn_iff]; intro μ hμ
  obtain ⟨hνP, hνR, c₁, M₁, hc₁, hcM₁, hbd₁⟩ := hC ν hν
  obtain ⟨hμP, hμR, c₂, M₂, hc₂, hcM₂, hbd₂⟩ := hC μ hμ
  set c : ℝ := min c₁ c₂
  set M : ℝ := max M₁ M₂
  have hc_pos : 0 < c := lt_min hc₁ hc₂
  have hcM : c ≤ M := (min_le_left _ _).trans (hcM₁.trans (le_max_left _ _))
  have hM_pos : 0 < M := lt_of_lt_of_le hc_pos hcM
  let q : α → ℝ := fun x ↦ (ν.rnDeriv ref x).toReal
  let p : α → ℝ := fun x ↦ (μ.rnDeriv ref x).toReal
  have hq_m : Measurable q := (Measure.measurable_rnDeriv ν ref).ennreal_toReal
  have hp_m : Measurable p := (Measure.measurable_rnDeriv μ ref).ennreal_toReal
  have hbd : ∀ᵐ x ∂ref, c ≤ q x ∧ q x ≤ M ∧ c ≤ p x ∧ p x ≤ M := by
    filter_upwards [hbd₁, hbd₂] with x h1 h2
    exact ⟨(min_le_left _ _).trans h1.1, h1.2.trans (le_max_left _ _),
      (min_le_right _ _).trans h2.1, h2.2.trans (le_max_right _ _)⟩
  let G : ℝ → ℝ := fun ε ↦
    ∫ x, ((1 - ε) * q x + ε * p x) * Real.log ((1 - ε) * q x + ε * p x) ∂ref
  have hG_eq : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 2),
      negEntropy ref (ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • μ) = G ε := fun ε hε ↦ by
    set mε := ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • μ
    have : IsFiniteMeasure (ENNReal.ofReal (1 - ε) • ν) :=
      ⟨by rw [smul_apply, hνP.measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (ENNReal.ofReal ε • μ) :=
      ⟨by rw [smul_apply, hμP.measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure mε := by dsimp only [mε]; infer_instance
    have hmε_ref : mε ≪ ref :=
      Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by simp [mε, hνR hs0, hμR hs0]
    have hrn1 := Measure.rnDeriv_add (ENNReal.ofReal (1 - ε) • ν) (ENNReal.ofReal ε • μ) ref
    have hrn2 : (ENNReal.ofReal (1 - ε) • ν).rnDeriv ref =ᵐ[ref]
        (1 - ε).toNNReal • ν.rnDeriv ref := Measure.rnDeriv_smul_left ν ref (1 - ε).toNNReal
    have hrn3 : (ENNReal.ofReal ε • μ).rnDeriv ref =ᵐ[ref]
        ε.toNNReal • μ.rnDeriv ref := Measure.rnDeriv_smul_left μ ref ε.toNNReal
    have hrn_ae : (fun x ↦ (mε.rnDeriv ref x).toReal) =ᵐ[ref]
        fun x ↦ (1 - ε) * q x + ε * p x := by
      filter_upwards [hrn1, hrn2, hrn3, ν.rnDeriv_lt_top ref,
        μ.rnDeriv_lt_top ref] with x h1 h2 h3 hνt hμt
      have ht2 : (1 - ε).toNNReal • ν.rnDeriv ref x ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top hνt.ne
      have ht3 : ε.toNNReal • μ.rnDeriv ref x ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top hμt.ne
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply,
        ENNReal.toReal_add ht2 ht3, ENNReal.toReal_smul, ENNReal.toReal_smul, NNReal.smul_def,
        NNReal.smul_def, Real.coe_toNNReal _ (by linarith [hε.2]), Real.coe_toNNReal _ hε.1,
        smul_eq_mul, smul_eq_mul]
    have hmε_eq : mε = ref.withDensity (mε.rnDeriv ref) :=
      (Measure.withDensity_rnDeriv_eq mε ref hmε_ref).symm
    calc negEntropy ref mε
        = ∫ x, llr mε ref x ∂mε := negEntropy_apply ref mε
      _ = ∫ x, llr mε ref x ∂(ref.withDensity (mε.rnDeriv ref)) :=
          congrArg (fun m ↦ ∫ x, llr mε ref x ∂m) hmε_eq
      _ = ∫ x, (mε.rnDeriv ref x).toReal • llr mε ref x ∂ref :=
          integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv mε ref)
            (mε.rnDeriv_lt_top ref) (fun x ↦ llr mε ref x)
      _ = G ε := by
          refine integral_congr_ae ?_
          filter_upwards [hrn_ae] with x hx
          simp only [smul_eq_mul, llr_def, hx]
  set δ : ℝ := min (1 / 4) (c / (4 * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  set B : ℝ := M * (max (|Real.log (c / 2)|) (|Real.log (2 * M)|) + 1)
  have hball_bd : ∀ {u qx px : ℝ}, u ∈ Metric.ball (0 : ℝ) δ →
      c ≤ qx → qx ≤ M → c ≤ px → px ≤ M →
      c / 2 ≤ (1 - u) * qx + u * px ∧ (1 - u) * qx + u * px ≤ 2 * M ∧
        |(px - qx) * (Real.log ((1 - u) * qx + u * px) + 1)| ≤ B := by
    intro u qx px hu hcq hqM hcp hpM
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
    have hu_le : |u| ≤ c / (4 * M) := hu.le.trans (min_le_right _ _)
    have hpq : |px - qx| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod : |u * (px - qx)| ≤ c / 4 := by
      rw [abs_mul]
      calc |u| * |px - qx| ≤ (c / (4 * M)) * M :=
            mul_le_mul hu_le hpq (abs_nonneg _) (by positivity)
        _ = c / 4 := by field_simp [hM_pos.ne']
    have hr : (1 - u) * qx + u * px = qx + u * (px - qx) := by ring
    have hr_lo : c / 2 ≤ (1 - u) * qx + u * px := by linarith [(abs_le.mp hprod).1]
    have hr_hi : (1 - u) * qx + u * px ≤ 2 * M := by linarith [(abs_le.mp hprod).2]
    have hlog_lo : Real.log (c / 2) ≤ Real.log ((1 - u) * qx + u * px) :=
      Real.log_le_log (by positivity) hr_lo
    have hlog_hi : Real.log ((1 - u) * qx + u * px) ≤ Real.log (2 * M) :=
      Real.log_le_log (by linarith) hr_hi
    have hlog_abs : |Real.log ((1 - u) * qx + u * px)| ≤
        max (|Real.log (c / 2)|) (|Real.log (2 * M)|) :=
      abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (c / 2)),
          le_max_left (|Real.log (c / 2)|) (|Real.log (2 * M)|)],
        by linarith [le_abs_self (Real.log (2 * M)),
          le_max_right (|Real.log (c / 2)|) (|Real.log (2 * M)|)]⟩
    refine ⟨hr_lo, hr_hi, ?_⟩
    rw [abs_mul]
    exact mul_le_mul hpq ((abs_add_le _ _).trans (by simp only [abs_one]; linarith))
      (abs_nonneg _) (by linarith)
  have haesm_F : ∀ u : ℝ, AEStronglyMeasurable (fun x ↦
      ((1 - u) * q x + u * p x) * Real.log ((1 - u) * q x + u * p x)) ref := fun u ↦
    (((hq_m.const_mul (1 - u)).add (hp_m.const_mul u)).mul
      (((hq_m.const_mul (1 - u)).add (hp_m.const_mul u)).log)).aestronglyMeasurable
  have haesm_F' : AEStronglyMeasurable
      (fun x ↦ (p x - q x) * (Real.log ((1 - 0) * q x + 0 * p x) + 1)) ref :=
    ((hp_m.sub hq_m).mul
      (((((hq_m.const_mul (1 - 0)).add (hp_m.const_mul 0)).log)).add_const 1)).aestronglyMeasurable
  have hF0_int : Integrable (fun x ↦
      ((1 - 0) * q x + 0 * p x) * Real.log ((1 - 0) * q x + 0 * p x)) ref := by
    refine (integrable_const (M * max (|Real.log c|) (|Real.log M|))).mono' (haesm_F 0) ?_
    filter_upwards [hbd] with x ⟨hcq, hqM, _, _⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by linarith)]
    have h1 := Real.log_le_log hc_pos hcq
    have h2 := Real.log_le_log (by linarith) hqM
    have habs : |Real.log (q x)| ≤ max (|Real.log c|) (|Real.log M|) :=
      abs_le.mpr ⟨by linarith [neg_le_abs (Real.log c),
          le_max_left (|Real.log c|) (|Real.log M|)],
        by linarith [le_abs_self (Real.log M), le_max_right (|Real.log c|) (|Real.log M|)]⟩
    exact mul_le_mul hqM habs (abs_nonneg _) (by linarith)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    (Filter.Eventually.of_forall haesm_F) hF0_int haesm_F'
    (by filter_upwards [hbd] with x ⟨hcq, hqM, hcp, hpM⟩ u hu
        rw [Real.norm_eq_abs]; exact (hball_bd hu hcq hqM hcp hpM).2.2)
    (integrable_const B)
    (by filter_upwards [hbd] with x ⟨hcq, hqM, hcp, hpM⟩ u hu
        have hr_pos : 0 < (1 - u) * q x + u * p x := by linarith [(hball_bd hu hcq hqM hcp hpM).1]
        have hlin : HasDerivAt (fun v : ℝ ↦ (1 - v) * q x + v * p x) (p x - q x) u :=
          ((((hasDerivAt_id' u).const_sub 1).mul_const (q x)).fun_add
            ((hasDerivAt_id' u).mul_const (p x))).congr_deriv (by ring)
        exact (hlin.fun_mul (hlin.log hr_pos.ne')).congr_deriv
          (by rw [mul_div_cancel₀ _ hr_pos.ne']; ring))).2
  have hG_deriv : HasDerivAt G (∫ x, llr ν ref x ∂μ - ∫ x, llr ν ref x ∂ν) 0 := by
    convert hderiv using 1
    have h1 : ∀ x, (1 - (0 : ℝ)) * q x + 0 * p x = q x := fun x ↦ by ring
    simp_rw [h1]
    have hpl : Integrable (fun x ↦ p x * Real.log (q x)) ref := by
      refine (integrable_const (M * max (|Real.log c|) (|Real.log M|))).mono'
        (hp_m.mul hq_m.log).aestronglyMeasurable ?_
      filter_upwards [hbd] with x ⟨hcq, hqM, hcp, hpM⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
      have hl1 := Real.log_le_log hc_pos hcq
      have hl2 := Real.log_le_log (by linarith) hqM
      have habs : |Real.log (q x)| ≤ max (|Real.log c|) (|Real.log M|) :=
        abs_le.mpr ⟨by linarith [neg_le_abs (Real.log c),
            le_max_left (|Real.log c|) (|Real.log M|)],
          by linarith [le_abs_self (Real.log M), le_max_right (|Real.log c|) (|Real.log M|)]⟩
      exact mul_le_mul hpM habs (abs_nonneg _) (by linarith)
    have hql : Integrable (fun x ↦ q x * Real.log (q x)) ref := by
      refine (integrable_const (M * max (|Real.log c|) (|Real.log M|))).mono'
        (hq_m.mul hq_m.log).aestronglyMeasurable ?_
      filter_upwards [hbd] with x ⟨hcq, hqM, _, _⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
      have hl1 := Real.log_le_log hc_pos hcq
      have hl2 := Real.log_le_log (by linarith) hqM
      have habs : |Real.log (q x)| ≤ max (|Real.log c|) (|Real.log M|) :=
        abs_le.mpr ⟨by linarith [neg_le_abs (Real.log c),
            le_max_left (|Real.log c|) (|Real.log M|)],
          by linarith [le_abs_self (Real.log M), le_max_right (|Real.log c|) (|Real.log M|)]⟩
      exact mul_le_mul hqM habs (abs_nonneg _) (by linarith)
    have hp_int : Integrable p ref := Measure.integrable_toReal_rnDeriv
    have hq_int : Integrable q ref := Measure.integrable_toReal_rnDeriv
    have hdiff_int : ∫ x, (p x - q x) ∂ref = 0 := by
      rw [integral_sub hp_int hq_int, Measure.integral_toReal_rnDeriv hμR,
        Measure.integral_toReal_rnDeriv hνR, Measure.real_def, hμP.measure_univ, Measure.real_def,
        hνP.measure_univ, sub_self]
    have hiμ : ∫ x, llr ν ref x ∂μ = ∫ x, p x * Real.log (q x) ∂ref := by
      rw [← Measure.withDensity_rnDeriv_eq μ ref hμR,
        integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ref)
          (μ.rnDeriv_lt_top ref)]
      rfl
    have hiν : ∫ x, llr ν ref x ∂ν = ∫ x, q x * Real.log (q x) ∂ref := by
      have hν_eq : ν = ref.withDensity (ν.rnDeriv ref) :=
        (Measure.withDensity_rnDeriv_eq ν ref hνR).symm
      calc ∫ x, llr ν ref x ∂ν
          = ∫ x, llr ν ref x ∂(ref.withDensity (ν.rnDeriv ref)) :=
              congrArg (fun m ↦ ∫ x, llr ν ref x ∂m) hν_eq
        _ = ∫ x, (ν.rnDeriv ref x).toReal • llr ν ref x ∂ref :=
            integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν ref)
              (ν.rnDeriv_lt_top ref) (fun x ↦ llr ν ref x)
        _ = ∫ x, q x * Real.log (q x) ∂ref := rfl
    calc ∫ x, llr ν ref x ∂μ - ∫ x, llr ν ref x ∂ν
        = (∫ x, p x * Real.log (q x) ∂ref - ∫ x, q x * Real.log (q x) ∂ref) + 0 := by
            rw [hiμ, hiν, add_zero]
      _ = ∫ x, (p x * Real.log (q x) - q x * Real.log (q x)) ∂ref + ∫ x, (p x - q x) ∂ref := by
            rw [hdiff_int, integral_sub hpl hql]
      _ = ∫ x, ((p x * Real.log (q x) - q x * Real.log (q x)) + (p x - q x)) ∂ref :=
            (integral_add (hpl.sub hql) (hp_int.sub hq_int)).symm
      _ = ∫ x, (p x - q x) * (Real.log (q x) + 1) ∂ref := by
            congr 1; ext x; ring
  exact hG_deriv.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)) hG_eq)
    (hG_eq 0 ⟨le_rfl, by norm_num⟩)

/-- Joint intended-domain non-vacuity witness for `klDiv_decrease_of_mirrorDescent` (and
`HasFirstVariationOn` for `negEntropy`): on `ref = volume.restrict [0, 1]`,
`π = ref.withDensity (1 / 2 + x)`, `μCurr = ref`, `μNext = temperedMeasure π ref (1 / 2)`, and the
convex class `C` of probability measures with densities bounded away from `0` and `∞` w.r.t.
`ref`, all hypotheses of `klDiv_decrease_of_mirrorDescent` hold jointly and yield KL descent. -/
theorem exists_klDiv_decrease_mirrorDescent_witness :
    let ref : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let π : Measure ℝ := ref.withDensity (fun x ↦ ENNReal.ofReal (1 / 2 + x))
    let μCurr : Measure ℝ := ref
    let μNext : Measure ℝ := temperedMeasure π μCurr (1 / 2)
    let C : Set (Measure ℝ) :=
      {m | IsProbabilityMeasure m ∧ m ≪ ref ∧
        ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
          ∀ᵐ x ∂ref, c ≤ (m.rnDeriv ref x).toReal ∧ (m.rnDeriv ref x).toReal ≤ M}
    let γ : ℝ := 1 / 2
    IsProbabilityMeasure π ∧ 0 < γ ∧ γ ≤ 1 ∧ μCurr ∈ C ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - ε) • μNext + ENNReal.ofReal ε • μCurr ∈ C) ∧
      (∀ m ∈ C, IsProbabilityMeasure m) ∧
      (∀ m ∈ C, m ≪ ref) ∧ (∀ m ∈ C, m ≪ π) ∧
      (∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≪ m₂) ∧
      (∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ ref) m₁) ∧
      (∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ π) m₁) ∧
      HasFirstVariationOn (negEntropy ref) C μNext (fun x ↦ llr μNext ref x) ∧
      IsMirrorDescentStep (fun m ↦ (klDiv m π).toReal) (negEntropy ref)
        (fun m x ↦ llr m π x) (fun m x ↦ llr m ref x) C γ μCurr μNext ∧
      0 ≤ (klDiv μCurr μNext).toReal ∧
      (klDiv μCurr μNext).toReal ≤ (klDiv μCurr π).toReal - (klDiv μNext π).toReal := by
  intro ref π μCurr μNext C γ
  have hrefP : IsProbabilityMeasure ref := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hp_m : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 / 2 + x)) :=
    (measurable_const.add measurable_id).ennreal_ofReal
  have hp_int : Integrable (fun x : ℝ ↦ 1 / 2 + x) ref := by
    refine (integrable_const (3 / 2 : ℝ)).mono'
      (measurable_const.add measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  have hp_one : ∫ x, (1 / 2 + x) ∂ref = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (by simp) (by simp), intervalIntegral.integral_const,
      integral_id]
    norm_num
  have hπP : IsProbabilityMeasure π := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        change (0 : ℝ) ≤ 1 / 2 + x; linarith [hx.1]),
      hp_one, ENNReal.ofReal_one]⟩
  have hπ_ref : π ≪ ref := withDensity_absolutelyContinuous ref _
  have hπ_rn : (fun x ↦ (π.rnDeriv ref x).toReal) =ᵐ[ref] fun x ↦ 1 / 2 + x := by
    filter_upwards [Measure.rnDeriv_withDensity ref hp_m,
      ae_restrict_mem measurableSet_Icc] with x hx hmem
    rw [hx, ENNReal.toReal_ofReal (by linarith [hmem.1])]
  have hπC : π ∈ C := by
    refine ⟨hπP, hπ_ref, 1 / 2, 3 / 2, by norm_num, by norm_num, ?_⟩
    filter_upwards [hπ_rn, ae_restrict_mem measurableSet_Icc] with x hx hmem
    rw [hx]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hCurrC : μCurr ∈ C := by
    refine ⟨hrefP, .rfl, 1, 1, zero_lt_one, le_rfl, ?_⟩
    filter_upwards [Measure.rnDeriv_self ref] with x hx; rw [hx]; norm_num
  have hIntExp : Integrable (fun x ↦ Real.exp (γ * logDensityRatio π ref x)) ref := by
    have hbd_e : (fun x ↦ Real.exp (γ * logDensityRatio π ref x)) =ᵐ[ref]
        fun x ↦ (1 / 2 + x) ^ (1 / 2 : ℝ) := by
      filter_upwards [hπ_rn, ae_restrict_mem measurableSet_Icc] with x hx hmem
      rw [logDensityRatio_apply, llr_def]; dsimp only
      rw [hx, Real.rpow_def_of_pos (by linarith [hmem.1]), mul_comm]
    refine ((integrable_const ((3 / 2 : ℝ) ^ (1 / 2 : ℝ))).mono'
      ((measurable_const.mul (measurable_llr π ref)).exp.aestronglyMeasurable) ?_)
    filter_upwards [hbd_e, ae_restrict_mem measurableSet_Icc] with x hx hmem
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hx]
    exact Real.rpow_le_rpow (by linarith [hmem.1]) (by linarith [hmem.2]) (by norm_num)
  have hNextP : IsProbabilityMeasure μNext := isProbabilityMeasure_temperedMeasure hIntExp
  have hNext_ref : μNext ≪ ref := temperedMeasure_absolutelyContinuous π μCurr γ
  have hNext_dens : ∀ᵐ x ∂ref, (μNext.rnDeriv ref x).toReal =
      Real.exp (-logPartition π ref γ) * (μCurr.rnDeriv ref x).toReal ^ (1 - γ) *
        (π.rnDeriv ref x).toReal ^ γ := by
    have h_m : Measurable fun x ↦
        ENNReal.ofReal (Real.exp (γ * logDensityRatio π ref x - logPartition π ref γ)) :=
      (((measurable_const.mul (measurable_llr π ref)).sub measurable_const).exp).ennreal_ofReal
    have hrn := Measure.rnDeriv_withDensity ref h_m
    filter_upwards [hrn, Measure.rnDeriv_self ref, hπ_rn,
      ae_restrict_mem measurableSet_Icc] with x hx href1 hπx hmem
    rw [show μNext = ref.withDensity _ from temperedMeasure_def π μCurr γ, hx,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, sub_eq_add_neg, Real.exp_add,
      show (μCurr.rnDeriv ref x).toReal = 1 from by rw [href1]; simp,
      Real.one_rpow, mul_one, logDensityRatio_apply, llr_def]
    dsimp only
    rw [hπx, Real.rpow_def_of_pos (by linarith [hmem.1]), mul_comm γ _, mul_comm]
  have hNextC : μNext ∈ C := by
    set Z : ℝ := Real.exp (-logPartition π ref γ)
    have hZ : 0 < Z := Real.exp_pos _
    refine ⟨hNextP, hNext_ref, Z * (1 / 2 : ℝ) ^ γ, Z * (3 / 2 : ℝ) ^ γ,
      by positivity, by gcongr; norm_num, ?_⟩
    filter_upwards [hNext_dens, Measure.rnDeriv_self ref, hπ_rn,
      ae_restrict_mem measurableSet_Icc] with x hx href1 hπx hmem
    rw [hx, show (μCurr.rnDeriv ref x).toReal = 1 from by rw [href1]; simp, Real.one_rpow,
      mul_one, hπx]
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by linarith [hmem.1])
        (by norm_num)) hZ.le,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hmem.1]) (by linarith [hmem.2])
        (by norm_num)) hZ.le⟩
  have hC_prob : ∀ m ∈ C, IsProbabilityMeasure m := fun _ hm ↦ hm.1
  have hC_ref : ∀ m ∈ C, m ≪ ref := fun _ hm ↦ hm.2.1
  have hC_mut : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≪ m₂ := fun m₁ hm₁ m₂ hm₂ ↦ by
    obtain ⟨_, _, c₂, _, hc₂, _, hbd₂⟩ := hm₂
    refine hm₁.2.1.trans (ac_of_ae_rnDeriv_pos ?_)
    filter_upwards [hbd₂, m₂.rnDeriv_lt_top ref] with x hbx _
    exact pos_iff_ne_zero.mpr fun hz ↦ by
      have : (m₂.rnDeriv ref x).toReal = 0 := by simp [hz]
      linarith [hbx.1]
  have hC_π : ∀ m ∈ C, m ≪ π := fun m hm ↦ hC_mut m hm π hπC
  have hC_seg : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ε) • μNext + ENNReal.ofReal ε • μCurr ∈ C := fun ε hε ↦ by
    set mε := ENNReal.ofReal (1 - ε) • μNext + ENNReal.ofReal ε • μCurr
    have : IsFiniteMeasure (ENNReal.ofReal (1 - ε) • μNext) :=
      ⟨by rw [smul_apply, hNextP.measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (ENNReal.ofReal ε • μCurr) :=
      ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hmεP : IsProbabilityMeasure mε := ⟨by
      simp only [mε, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by linarith [hε.2]) hε.1.le, sub_add_cancel, ENNReal.ofReal_one]⟩
    have hmε_ref : mε ≪ ref :=
      Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
        simp [mε, hNext_ref hs0, hC_ref μCurr hCurrC hs0]
    obtain ⟨_, _, c₁, M₁, hc₁, hcM₁, hbd₁⟩ := hNextC
    obtain ⟨_, _, c₂, M₂, hc₂, hcM₂, hbd₂⟩ := hCurrC
    refine ⟨hmεP, hmε_ref, min c₁ c₂, max M₁ M₂, lt_min hc₁ hc₂,
      (min_le_left _ _).trans (hcM₁.trans (le_max_left _ _)), ?_⟩
    have hrn1 := Measure.rnDeriv_add (ENNReal.ofReal (1 - ε) • μNext) (ENNReal.ofReal ε • μCurr) ref
    have hrn2 : (ENNReal.ofReal (1 - ε) • μNext).rnDeriv ref =ᵐ[ref]
        (1 - ε).toNNReal • μNext.rnDeriv ref := Measure.rnDeriv_smul_left μNext ref (1 - ε).toNNReal
    have hrn3 : (ENNReal.ofReal ε • μCurr).rnDeriv ref =ᵐ[ref]
        ε.toNNReal • μCurr.rnDeriv ref := Measure.rnDeriv_smul_left μCurr ref ε.toNNReal
    filter_upwards [hrn1, hrn2, hrn3, μNext.rnDeriv_lt_top ref,
      μCurr.rnDeriv_lt_top ref, hbd₁, hbd₂] with x h1 h2 h3 hnt hct hb1 hb2
    have htn : (1 - ε).toNNReal • μNext.rnDeriv ref x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hnt.ne
    have htc : ε.toNNReal • μCurr.rnDeriv ref x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hct.ne
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, ENNReal.toReal_add htn htc,
      ENNReal.toReal_smul, ENNReal.toReal_smul, NNReal.smul_def, NNReal.smul_def,
      Real.coe_toNNReal _ (by linarith [hε.2]), Real.coe_toNNReal _ hε.1.le,
      smul_eq_mul, smul_eq_mul]
    exact ⟨by nlinarith [min_le_left c₁ c₂, min_le_right c₁ c₂, hε.1, hε.2],
      by nlinarith [le_max_left M₁ M₂, le_max_right M₁ M₂, hε.1, hε.2]⟩
  have hint_ref : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ ref) m₁ := fun m₁ hm₁ m₂ hm₂ ↦ by
    obtain ⟨_, _, c₂, M₂, hc₂, hcM₂, hbd₂⟩ := hm₂
    have hP := hC_prob m₁ hm₁
    refine (integrable_const (max (|Real.log c₂|) (|Real.log M₂|))).mono'
      (measurable_llr m₂ ref).aestronglyMeasurable ?_
    filter_upwards [hC_ref m₁ hm₁ hbd₂] with x hx
    rw [llr_def, Real.norm_eq_abs]; dsimp only
    have h1 := Real.log_le_log hc₂ hx.1
    have h2 := Real.log_le_log (by linarith) hx.2
    have hlo : -max (|Real.log c₂|) (|Real.log M₂|) ≤ Real.log ((m₂.rnDeriv ref x).toReal) := by
      linarith [neg_le_abs (Real.log c₂), le_max_left (|Real.log c₂|) (|Real.log M₂|)]
    have hhi : Real.log ((m₂.rnDeriv ref x).toReal) ≤ max (|Real.log c₂|) (|Real.log M₂|) := by
      linarith [le_abs_self (Real.log M₂), le_max_right (|Real.log c₂|) (|Real.log M₂|)]
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hint_π : ∀ m₁ ∈ C, ∀ m₂ ∈ C, Integrable (llr m₂ π) m₁ := fun m₁ hm₁ m₂ hm₂ ↦ by
    have := hC_prob m₂ hm₂
    refine ((hint_ref m₁ hm₁ m₂ hm₂).sub (hint_ref m₁ hm₁ π hπC)).congr ?_
    filter_upwards [hC_mut m₁ hm₁ m₂ hm₂ (TauCeti.llr_add_llr (hC_π m₂ hm₂)
      (hC_ref m₂ hm₂))] with x hx
    exact (eq_sub_of_add_eq hx).symm
  have hφ_var : HasFirstVariationOn (negEntropy ref) C μNext (fun x ↦ llr μNext ref x) :=
    hasFirstVariationOn_negEntropy_of_bounded (fun _ hm ↦ hm) hNextC
  have hstep : IsMirrorDescentStep (fun m ↦ (klDiv m π).toReal) (negEntropy ref)
      (fun m x ↦ llr m π x) (fun m x ↦ llr m ref x) C γ μCurr μNext := by
    refine isMirrorDescentStep_of_dual_iter (by norm_num) hNextC hNextP hC_prob
      (fun ν hν ↦ hC_mut ν hν μNext hNextC)
      (dual_iter_of_kl_rnDeriv_toReal_ae (Real.exp_pos _) (hC_mut μNext hNextC μCurr hCurrC)
        (hC_π μNext hNextC) (hC_π μCurr hCurrC) (hC_ref μCurr hCurrC) hπ_ref hNext_dens)
      (fun ν hν ↦ dual_iter_of_kl_rnDeriv_toReal_ae (Real.exp_pos _) (hC_mut ν hν μCurr hCurrC)
        (hC_π ν hν) (hC_π μCurr hCurrC) (hC_ref μCurr hCurrC) hπ_ref hNext_dens)
      (hint_π μNext hNextC μCurr hCurrC) (fun ν hν ↦ hint_π ν hν μCurr hCurrC)
      (hint_ref μNext hNextC μNext hNextC) (hint_ref μNext hNextC μCurr hCurrC)
      (fun ν hν ↦ hint_ref ν hν ν hν) (fun ν hν ↦ hint_ref ν hν μNext hNextC)
      (fun ν hν ↦ hint_ref ν hν μCurr hCurrC) hC_ref
  have hkl := klDiv_decrease_of_mirrorDescent (by norm_num) (by norm_num) hCurrC hC_seg
    hC_prob hC_ref hC_π hC_mut hint_ref hint_π hφ_var hstep
  exact ⟨hπP, by norm_num, by norm_num, hCurrC, hC_seg, hC_prob, hC_ref, hC_π, hC_mut,
    hint_ref, hint_π, hφ_var, hstep, hkl.1, hkl.2⟩

end JointWitnesses

end

end

end Papers.arxiv_2310_11914
