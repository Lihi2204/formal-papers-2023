module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wafa Ahmedi, Akram Ben Aissa,
   "Stabilization of a locally transmission problems of two strongly-weakly coupled wave
   systems", arXiv:2310.08290, https://arxiv.org/abs/2310.08290. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Analysis.Semigroups.ArendtBatty
public import PaperLib.Analysis.Semigroups.BorichevTomilov
public import PaperLib.Analysis.Semigroups.GearhartPruss
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2310_08290.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Normed.Operator.Dense
/-!
# Appendix A Semigroup Stability Characterizations and Statement Counterexamples
Appendix A contraction semigroup stability definitions and spectral theorems (Definition A.1,
Theorems A.2--A.4) and counterexamples for all four items in `Papers/arxiv_2310_08290/README.md`
(`## Formalization Notes`).
-/
public section
noncomputable section
namespace Papers.arxiv_2310_08290
open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-! ### Section 1: Appendix A Stability Definitions and Spectral Characterizations -/
section AppendixADefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Strong stability of a contraction `C₀`-semigroup on `H` (Definition A.1(1)). -/
def IsStronglyStableContractionSemigroup (S : ContractionSemigroup H) : Prop :=
  ∀ x₀ : H, Tendsto (fun t : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator t x₀) atTop (𝓝 0)
theorem isStronglyStableContractionSemigroup_def (S : ContractionSemigroup H) :
    IsStronglyStableContractionSemigroup S = ∀ x₀ : H,
      Tendsto (fun t : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator t x₀) atTop (𝓝 0) := by rfl
@[simp] theorem isStronglyStableContractionSemigroup_iff (S : ContractionSemigroup H) :
    IsStronglyStableContractionSemigroup S ↔ ∀ x₀ : H,
      Tendsto (fun t : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator t x₀) atTop (𝓝 0) := by
  exact Iff.rfl
theorem isStronglyStableContractionSemigroup_iff_norm (S : ContractionSemigroup H) :
    IsStronglyStableContractionSemigroup S ↔ ∀ x₀ : H,
      Tendsto (fun t : ℝ ↦ ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖) atTop (𝓝 0) :=
  forall_congr' fun _ ↦ tendsto_zero_iff_norm_tendsto_zero
theorem isStronglyStableContractionSemigroup_iff_isStronglyStable (S : ContractionSemigroup H) :
    IsStronglyStableContractionSemigroup S ↔ S.toStronglyContinuousSemigroup.IsStronglyStable := by
  exact Iff.rfl

/-- Exponential stability of a contraction `C₀`-semigroup on `H` (Definition A.1(2)). -/
def IsExponentiallyStableContractionSemigroup (S : ContractionSemigroup H) : Prop :=
  ∃ M > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t > (0 : ℝ), ∀ x₀ : H,
    ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖ ≤ M * Real.exp (-ε * t) * ‖x₀‖
theorem isExponentiallyStableContractionSemigroup_def (S : ContractionSemigroup H) :
    IsExponentiallyStableContractionSemigroup S = (∃ M > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ x₀ : H, ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖ ≤
        M * Real.exp (-ε * t) * ‖x₀‖) := by rfl
@[simp] theorem isExponentiallyStableContractionSemigroup_iff (S : ContractionSemigroup H) :
    IsExponentiallyStableContractionSemigroup S ↔ ∃ M > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ x₀ : H, ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖ ≤
        M * Real.exp (-ε * t) * ‖x₀‖ := by exact Iff.rfl
theorem isExponentiallyStableContractionSemigroup_iff_isUniformlyExponentiallyStable
    (S : ContractionSemigroup H) : IsExponentiallyStableContractionSemigroup S ↔
      S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  let S₀ := S.toStronglyContinuousSemigroup
  rw [isExponentiallyStableContractionSemigroup_iff, S₀.isUniformlyExponentiallyStable_iff]
  refine ⟨fun ⟨M, _, ε, hε, hbound⟩ ↦ ⟨ε, hε, max M 1,
    StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_right M 1) fun t ht ↦ ?_⟩,
    fun ⟨ε, hε, M, hb⟩ ↦ ⟨M, zero_lt_one.trans_le hb.one_le, ε, hε, fun t ht x₀ ↦
      ((S₀.realOperator t).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (hb.bound t ht.le) (norm_nonneg x₀))⟩⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [S₀.realOperator_zero] using ContinuousLinearMap.norm_id_le.trans (le_max_right M 1)
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x₀ ↦
      (hbound t ht_pos x₀).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_nonneg _)) (norm_nonneg x₀))

/-- Literal uniform polynomial decay condition from Definition A.1(3) of `arXiv:2310.08290v1`. -/
def IsUniformPolynomiallyStableLiteral (S : ContractionSemigroup H) : Prop :=
  ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t > (0 : ℝ), ∀ x₀ : H,
    ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖ ≤ C * t ^ (-α) * ‖x₀‖
theorem isUniformPolynomiallyStableLiteral_def (S : ContractionSemigroup H) :
    IsUniformPolynomiallyStableLiteral S = (∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ x₀ : H, ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖ ≤
        C * t ^ (-α) * ‖x₀‖) := by rfl
@[simp] theorem isUniformPolynomiallyStableLiteral_iff (S : ContractionSemigroup H) :
    IsUniformPolynomiallyStableLiteral S ↔ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ x₀ : H, ‖S.toStronglyContinuousSemigroup.realOperator t x₀‖ ≤
        C * t ^ (-α) * ‖x₀‖ := by exact Iff.rfl

/-- Graph-norm polynomial stability on `D(A)` (repaired Definition A.1(3), Theorems 4.2 & A.4). -/
def IsPolynomiallyStableContractionSemigroup (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) : Prop :=
  ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t > (0 : ℝ),
    ∀ x₀ : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
      ‖S.toStronglyContinuousSemigroup.realOperator t (x₀ : H)‖ ≤ C * t ^ (-α) *
        Real.sqrt (‖(x₀ : H)‖ ^ 2 + ‖S.toStronglyContinuousSemigroup.complexGenerator hS x₀‖ ^ 2)
theorem isPolynomiallyStableContractionSemigroup_def (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    IsPolynomiallyStableContractionSemigroup S hS = (∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ x₀ : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖S.toStronglyContinuousSemigroup.realOperator t (x₀ : H)‖ ≤ C * t ^ (-α) * Real.sqrt
          (‖(x₀ : H)‖ ^ 2 + ‖S.toStronglyContinuousSemigroup.complexGenerator hS x₀‖ ^ 2)) := by
  rfl
@[simp] theorem isPolynomiallyStableContractionSemigroup_iff (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    IsPolynomiallyStableContractionSemigroup S hS ↔ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ x₀ : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖S.toStronglyContinuousSemigroup.realOperator t (x₀ : H)‖ ≤ C * t ^ (-α) * Real.sqrt
          (‖(x₀ : H)‖ ^ 2 + ‖S.toStronglyContinuousSemigroup.complexGenerator hS x₀‖ ^ 2) := by
  exact Iff.rfl
end AppendixADefs

section AppendixATheorems
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Appendix Theorem A.2 (`\label{fort}`, Arendt--Batty)**: no imaginary eigenvalues and countable
`σ(A) ∩ i ℝ` imply strong stability of `(e^{tA})_{t ≥ 0}`. -/
theorem appendix_arendt_batty (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_no_eig : ∀ (μ : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      S.toStronglyContinuousSemigroup.complexGenerator hS x = ((μ : ℂ) * I) • (x : H) → (x : H) = 0)
    (hcount : ((S.toStronglyContinuousSemigroup.complexGenerator hS).spectrum ∩
      Set.range fun μ : ℝ ↦ (μ : ℂ) * I).Countable) : IsStronglyStableContractionSemigroup S :=
  (isStronglyStableContractionSemigroup_iff_isStronglyStable S).mpr
    (S.isStronglyStable_of_countable_spectrum_inter_imag hS hcount h_no_eig)

/-- **Appendix Theorem A.3 (`\label{expo}`, Huang--Prüss)**: for `i ℝ ⊆ ρ(A)`, exponential stability
holds iff `sup_{μ ∈ ℝ} ‖(i μ I - A)⁻¹‖ < +∞`. -/
theorem appendix_huang_pruss (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_imag : ∀ μ : ℝ,
      (μ : ℂ) * I ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    IsExponentiallyStableContractionSemigroup S ↔ BddAbove (Set.range fun μ : ℝ ↦
      ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
        ((μ : ℂ) * I)‖) := by
  rw [isExponentiallyStableContractionSemigroup_iff_isUniformlyExponentiallyStable,
    S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bddAbove_imag
      hS S.hasGrowthBound]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h_imag, h⟩⟩

/-- **Appendix Theorem A.4 (`\label{poly}`, Borichev--Tomilov)**: for `ℓ > 0` and `i ℝ ⊆ ρ(A)`,
`‖(i μ I - A)⁻¹‖ ≤ K (1 + |μ|)^ℓ` iff `‖e^{tA} U₀‖² ≤ (C / t^{2/ℓ}) (‖U₀‖² + ‖A U₀‖²)`. -/
theorem appendix_borichev_tomilov (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_imag : ∀ μ : ℝ,
      (μ : ℂ) * I ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∃ K > (0 : ℝ), ∀ μ : ℝ,
      ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
        ((μ : ℂ) * I)‖ ≤ K * (1 + |μ|) ^ ℓ) ↔
    (∃ C > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ U₀ : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖S.toStronglyContinuousSemigroup.realOperator t (U₀ : H)‖ ^ 2 ≤ (C / t ^ (2 / ℓ)) *
          (‖(U₀ : H)‖ ^ 2 + ‖S.toStronglyContinuousSemigroup.complexGenerator hS U₀‖ ^ 2)) := by
  let S₀ := S.toStronglyContinuousSemigroup; let A := S₀.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.resolventSet := by simpa using h_imag 0
  have hα : 0 < 1 / ℓ := one_div_pos.mpr hℓ
  have hbt := S₀.isPolynomiallyStableOfOrder_iff_resolvent_poly_imag hS S.hasGrowthBound hα
  rw [one_div_one_div] at hbt
  have hrpow_sq {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / ℓ))) ^ 2 = (t ^ (2 / ℓ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      show -(1 / ℓ) * ((2 : ℕ) : ℝ) = -(2 / ℓ) by push_cast; ring, Real.rpow_neg ht.le]
  constructor
  · rintro ⟨K, _, hK⟩; obtain ⟨_, _, C₁, hC₁⟩ := hbt.mpr ⟨h_imag, K, hK⟩
    set C' : ℝ := max C₁ 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
    refine ⟨C' ^ 2, sq_pos_of_pos hC'_pos, fun t ht U₀ ↦ ?_⟩
    have hU₀_dom : (U₀ : H) ∈ S₀.generator.domain := by
      rw [S₀.generator_domain, ← S₀.mem_complexDomain_iff hS, ← S₀.complexGenerator_domain hS]
      exact U₀.2
    have hpow_le := Real.rpow_le_rpow_of_nonpos ht (by linarith : t ≤ 1 + t) (neg_nonpos.mpr hα.le)
    have h1 : ‖S₀.realOperator t (U₀ : H)‖ ≤ C' * t ^ (-(1 / ℓ)) * ‖A U₀‖ := by
      have h0_le := hC₁ t ht.le ⟨(U₀ : H), hU₀_dom⟩
      rw [(S₀.complexGenerator_apply hS U₀).symm] at h0_le
      exact h0_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left C₁ 1) hpow_le (by positivity) hC'_pos.le) (norm_nonneg _))
    calc ‖S₀.realOperator t (U₀ : H)‖ ^ 2
        ≤ (C' * t ^ (-(1 / ℓ)) * ‖A U₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (C' ^ 2 / t ^ (2 / ℓ)) * ‖A U₀‖ ^ 2 := by
          rw [mul_pow, mul_pow, hrpow_sq ht, div_eq_mul_inv]; ring
      _ ≤ (C' ^ 2 / t ^ (2 / ℓ)) * (‖(U₀ : H)‖ ^ 2 + ‖A U₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  · rintro ⟨C, hC_pos, hdecay⟩
    suffices hpoly : S₀.IsPolynomiallyStableOfOrder (1 / ℓ) by
      obtain ⟨_, K, hK⟩ := hbt.mp hpoly
      exact ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun μ ↦
        (hK μ).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))⟩
    set R₀_fac : ℝ := Real.sqrt (‖A.resolvent 0‖ ^ 2 + 1)
    have hR₀_pos : 0 < R₀_fac := Real.sqrt_pos.mpr (by positivity)
    set C₂ : ℝ := max 1 (Real.sqrt C) * (R₀_fac * (2 : ℝ) ^ (1 / ℓ))
    refine ⟨⟨1, S.hasGrowthBound⟩, hα, C₂, fun t ht x ↦ ?_⟩
    have hx_A : (x : H) ∈ A.domain := by
      rw [S₀.complexGenerator_domain hS, S₀.mem_complexDomain_iff hS, ← S₀.generator_domain]
      exact x.2
    let U₀ : A.domain := ⟨(x : H), hx_A⟩
    have hU₀_le : ‖(U₀ : H)‖ ≤ ‖A.resolvent 0‖ * ‖A U₀‖ := by
      rw [← (by simpa [A] using LinearPMap.resolvent_smul_sub_apply h0 U₀ :
        A.resolvent 0 (-A U₀) = (U₀ : H))]
      simpa only [norm_neg] using (A.resolvent 0).le_opNorm (-A U₀)
    have hgraph_le : ‖(U₀ : H)‖ ^ 2 + ‖A U₀‖ ^ 2 ≤ R₀_fac ^ 2 * ‖A U₀‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ ‖A.resolvent 0‖ ^ 2 + 1)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hU₀_le 2; rw [mul_pow] at hsq; linarith
    have hrpow_step {u : ℝ} (hu : 0 < u) (htu : 1 + t ≤ 2 * u) :
        u ^ (-(1 / ℓ)) ≤ (2 : ℝ) ^ (1 / ℓ) * (1 + t) ^ (-(1 / ℓ)) := by
      calc u ^ (-(1 / ℓ)) = (2 : ℝ) ^ (1 / ℓ) * (2 * u) ^ (-(1 / ℓ)) := by
            rw [Real.mul_rpow zero_le_two hu.le, ← mul_assoc, ← Real.rpow_add two_pos,
              add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (1 / ℓ) * (1 + t) ^ (-(1 / ℓ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) htu (neg_nonpos.mpr hα.le)) (by positivity)
    rw [← S₀.complexGenerator_apply hS U₀]
    by_cases ht1 : t ≤ 1
    · have hcont_le : ‖S₀.realOperator t (x : H)‖ ≤ R₀_fac * ‖A U₀‖ :=
        (((S₀.realOperator t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (by simpa using S.hasGrowthBound.bound t ht) (norm_nonneg _))).trans
          (by rw [one_mul]; exact hU₀_le.trans (mul_le_mul_of_nonneg_right
            (Real.le_sqrt_of_sq_le (by linarith)) (norm_nonneg _)))
      have h1t := hrpow_step zero_lt_one (by linarith); rw [Real.one_rpow] at h1t
      exact ((by simpa only [one_mul, mul_one] using hcont_le :
          ‖S₀.realOperator t (x : H)‖ ≤ 1 * (R₀_fac * 1) * ‖A U₀‖).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left 1 (Real.sqrt C))
          (mul_le_mul_of_nonneg_left h1t hR₀_pos.le) (by positivity) (by positivity))
          (norm_nonneg _))).trans_eq (by dsimp [C₂]; ring)
    · have ht_pos : 0 < t := zero_lt_one.trans (not_le.mp ht1)
      have hnorm_le := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
        ((hdecay t ht_pos U₀).trans (mul_le_mul_of_nonneg_left hgraph_le (by positivity))).trans_eq
          (show (C / t ^ (2 / ℓ)) * (R₀_fac ^ 2 * ‖A U₀‖ ^ 2) =
            (Real.sqrt C * R₀_fac * t ^ (-(1 / ℓ)) * ‖A U₀‖) ^ 2 by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, hrpow_sq ht_pos,
              div_eq_mul_inv]; ring)
      exact ((by simpa only [mul_assoc] using hnorm_le :
          ‖S₀.realOperator t (x : H)‖ ≤ Real.sqrt C * (R₀_fac * t ^ (-(1 / ℓ))) * ‖A U₀‖).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right 1 (Real.sqrt C))
          (mul_le_mul_of_nonneg_left (hrpow_step ht_pos (by linarith [not_le.mp ht1])) hR₀_pos.le)
          (by positivity) (by positivity)) (norm_nonneg _))).trans_eq (by dsimp [C₂]; ring)

/-- Asymptotic `O(|μ|^ℓ)` formulation of **Appendix Theorem A.4** (A.39). -/
theorem appendix_borichev_tomilov_isBigO (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_imag : ∀ μ : ℝ,
      (μ : ℂ) * I ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ((fun μ : ℝ ↦ ‖LinearPMap.resolvent (S.toStronglyContinuousSemigroup.complexGenerator hS)
      ((μ : ℂ) * I)‖) =O[cocompact ℝ] fun μ : ℝ ↦ |μ| ^ ℓ) ↔
    (∃ C > (0 : ℝ), ∀ t > (0 : ℝ),
      ∀ U₀ : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖S.toStronglyContinuousSemigroup.realOperator t (U₀ : H)‖ ^ 2 ≤ (C / t ^ (2 / ℓ)) *
          (‖(U₀ : H)‖ ^ 2 + ‖S.toStronglyContinuousSemigroup.complexGenerator hS U₀‖ ^ 2)) := by
  rw [← appendix_borichev_tomilov S hS h_imag hℓ]
  let A := S.toStronglyContinuousSemigroup.complexGenerator hS
  constructor
  · intro hbig; obtain ⟨c, _, hc⟩ := hbig.exists_pos
    rw [Asymptotics.isBigOWith_iff, cocompact_eq_atBot_atTop, eventually_sup] at hc
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := eventually_atBot.mp hc.1, eventually_atTop.mp hc.2
    set R : ℝ := max (max (-a) b) 1
    have hcont : Continuous (fun μ : ℝ ↦ ‖LinearPMap.resolvent A ((μ : ℂ) * I)‖) :=
      continuous_norm.comp <| continuous_iff_continuousAt.mpr fun μ ↦
        ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
          (LinearPMap.analyticOnNhd_resolvent A _ (h_imag μ)).continuousAt
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt)
    obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
      hcont.continuousOn
    refine ⟨max (max K₀ c) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun μ ↦ ?_⟩
    by_cases hμ : μ ∈ Icc (-R) R
    · have h1 := hK₀ μ hμ; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact (h1.trans_eq (mul_one K₀).symm).trans
        (mul_le_mul ((le_max_left K₀ c).trans (le_max_left _ 1))
          (Real.one_le_rpow (by linarith [abs_nonneg μ]) hℓ.le) zero_le_one (by positivity))
    · have hout : μ ≤ a ∨ b ≤ μ := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hμ
        exact hμ.elim
          (fun _ ↦ Or.inl (by linarith [le_max_left (-a) b, le_max_left (max (-a) b) 1]))
          (fun _ ↦ Or.inr (by linarith [le_max_right (-a) b, le_max_left (max (-a) b) 1]))
      have hcμ := hout.elim (ha μ) (hb μ)
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg μ) ℓ)] at hcμ
      exact hcμ.trans (mul_le_mul ((le_max_right K₀ c).trans (le_max_left _ 1))
        (Real.rpow_le_rpow (abs_nonneg μ) (by linarith) hℓ.le) (by positivity) (by positivity))
  · rintro ⟨K, hK_pos, hK⟩
    rw [Asymptotics.isBigO_iff]; refine ⟨K * (2 : ℝ) ^ ℓ, ?_⟩
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    have hbound : ∀ μ : ℝ, 1 ≤ |μ| →
        ‖‖LinearPMap.resolvent A ((μ : ℂ) * I)‖‖ ≤ (K * (2 : ℝ) ^ ℓ) * ‖|μ| ^ ℓ‖ := fun μ hμ1 ↦ by
      have hμ_pos : 0 < |μ| := lt_of_lt_of_le zero_lt_one hμ1
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact ((hK μ).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (by positivity) (by linarith : 1 + |μ| ≤ 2 * |μ|) hℓ.le).trans_eq
          (Real.mul_rpow zero_le_two hμ_pos.le)) hK_pos.le)).trans_eq (by ring)
    exact ⟨(eventually_le_atBot (-1)).mono fun μ hμ ↦ hbound μ (by linarith [neg_le_abs μ]),
      (eventually_ge_atTop 1).mono fun μ hμ ↦ hbound μ (hμ.trans (le_abs_self μ))⟩
end AppendixATheorems

/-! ### Section 2: Genuine-Carrier Counterexamples for Formalization Notes Items 1--4 -/

/-- Literal quadratic energy expression from p. 4, line 219 of `arXiv:2310.08290v1`. -/
def literalEnergySq {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL : L₀ < L) (a₁ a₂ : ℝ) (c₁Fun : ℝ → ℝ)
    (u : ↥(h1LeftSubmodule hL₀)) (v : L2Interval 0 L₀)
    (y : ↥(h1LeftSubmodule hL₀)) (z : L2Interval 0 L₀)
    (φ : ↥(h1RightSubmodule hL)) (η : L2Interval L₀ L)
    (ψ : ↥(h1RightSubmodule hL)) (ξ : L2Interval L₀ L) : ℝ :=
  a₁ * ‖derivIntervalL 0 L₀ u.1‖ ^ 2 + ‖v‖ ^ 2 + ‖derivIntervalL 0 L₀ y.1‖ ^ 2 + ‖z‖ ^ 2 +
    2 * (∫ x in Ioo 0 L₀, (c₁Fun x : ℂ) *
      (valueIntervalL 0 L₀ u.1 x * starRingEnd ℂ (valueIntervalL 0 L₀ y.1 x))).re +
    a₂ * ‖derivIntervalL L₀ L φ.1‖ ^ 2 + ‖η‖ ^ 2 + ‖derivIntervalL L₀ L ψ.1‖ ^ 2 + ‖ξ‖ ^ 2

theorem literalEnergySq_eq_energyNorm_sq (P : TransmissionCoefficients) (U : EnergySpace P) :
    literalEnergySq P.L₀_pos P.L₀_lt_L P.a₁ P.a₂ P.c₁Fun
      U.u U.v U.y U.z U.φ U.η U.ψ U.ξ = ‖U‖ ^ 2 := (energyNorm_sq_eq P U).symm

private lemma coupling_indicator_re_eq (c₁ α₁ α₃ : ℝ) (hα₁ : 0 < α₁) (hα₁₃ : α₁ ≤ α₃)
    (hα₃ : α₃ < 1) (u y : H1Interval 0 1) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu_rep : ∀ x ∈ Icc 0 1, repFun zero_lt_one u x = (f x : ℂ))
    (hy_rep : ∀ x ∈ Icc 0 1, repFun zero_lt_one y x = (g x : ℂ)) :
    (∫ x in Ioo (0 : ℝ) 1, ((Set.indicator (Ioo α₁ α₃) (fun _ ↦ c₁) x : ℝ) : ℂ) *
      (valueIntervalL 0 1 u x * starRingEnd ℂ (valueIntervalL 0 1 y x))).re =
      ∫ x in α₁..α₃, c₁ * (f x * g x) := by
  have hsub : Ioo α₁ α₃ ⊆ Ioo 0 1 := Ioo_subset_Ioo hα₁.le hα₃.le
  let F : ℝ → ℂ := fun x ↦
    (c₁ : ℂ) * (valueIntervalL 0 1 u x * starRingEnd ℂ (valueIntervalL 0 1 y x))
  have hind : (∫ x in Ioo (0 : ℝ) 1, ((Set.indicator (Ioo α₁ α₃) (fun _ ↦ c₁) x : ℝ) : ℂ) *
      (valueIntervalL 0 1 u x * starRingEnd ℂ (valueIntervalL 0 1 y x))) =
      ∫ x in Ioo α₁ α₃, F x := by
    rw [show (fun x : ℝ ↦ ((Set.indicator (Ioo α₁ α₃) (fun _ ↦ c₁) x : ℝ) : ℂ) *
        (valueIntervalL 0 1 u x * starRingEnd ℂ (valueIntervalL 0 1 y x))) =
        Set.indicator (Ioo α₁ α₃) F
      from funext fun x ↦ by by_cases hx : x ∈ Ioo α₁ α₃ <;> simp [hx, F],
      MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub]
  rw [hind, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hα₁₃]
  have hcongr : (∫ x in α₁..α₃, F x) = ∫ x in α₁..α₃, ((c₁ * (f x * g x) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (value_ae_eq_repFun zero_lt_one u),
      (ae_restrict_iff' measurableSet_Ioo).mp (value_ae_eq_repFun zero_lt_one y),
      volume.ae_ne α₃] with x hvu hvy hne hxI
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := hsub ⟨(uIoc_of_le hα₁₃ ▸ hxI).1,
      lt_of_le_of_ne (uIoc_of_le hα₁₃ ▸ hxI).2 hne⟩
    dsimp [F]; rw [hvu hx01, hvy hx01, hu_rep x (Ioo_subset_Icc_self hx01),
      hy_rep x (Ioo_subset_Icc_self hx01)]; push_cast; simp [Complex.conj_ofReal]
  rw [hcongr]
  exact (Complex.reCLM.intervalIntegral_comp_comm ((Complex.continuous_ofReal.comp
    (continuous_const.mul (hf.mul hg))).intervalIntegrable _ _)).symm.trans (by simp)

private lemma norm_deriv_ofHasDerivAtH1_real_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x : ℂ) x)
    (hg : ContinuousOn (fun x ↦ (g x : ℂ)) (Icc a b)) :
    ‖derivIntervalL a b (ofHasDerivAtH1 hab hf hg)‖ ^ 2 = ∫ x in a..b, g x ^ 2 := by
  rw [norm_l2Interval_sq_eq_intervalIntegral hab.le]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [
    (ae_restrict_iff' measurableSet_Ioo).mp (derivIntervalL_ofHasDerivAtH1_ae hab hf hg),
    volume.ae_ne b] with x hx hneb hxI
  rw [hx ⟨(uIoc_of_le hab.le ▸ hxI).1, lt_of_le_of_ne (uIoc_of_le hab.le ▸ hxI).2 hneb⟩,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
private lemma linLeft_hasDeriv (b : ℝ) :
    ∀ x ∈ Icc 0 b, HasDerivAt (fun t : ℝ ↦ ((t / b : ℝ) : ℂ)) ((b⁻¹ : ℝ) : ℂ) x :=
  fun x _ ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).div_const b)).congr_deriv (by simp [one_div])
private def linLeft {b : ℝ} (hb : 0 < b) : ↥(h1LeftSubmodule hb) :=
  ⟨ofHasDerivAtH1 hb (linLeft_hasDeriv b) continuousOn_const, (mem_h1LeftSubmodule_iff hb _).mpr <|
    by rw [evalLeftL_apply, repFun_ofHasDerivAtH1 hb (linLeft_hasDeriv b)
      continuousOn_const (left_mem_Icc.2 hb.le)]; simp⟩
private lemma evalRight_linLeft {b : ℝ} (hb : 0 < b) : evalRightL hb (linLeft hb).1 = 1 := by
  dsimp [linLeft]; rw [evalRightL_apply, repFun_ofHasDerivAtH1 hb (linLeft_hasDeriv b)
    continuousOn_const (right_mem_Icc.2 hb.le), div_self hb.ne', Complex.ofReal_one]
private lemma norm_deriv_linLeft_sq {b : ℝ} (hb : 0 < b) :
    ‖derivIntervalL 0 b (linLeft hb).1‖ ^ 2 = b⁻¹ := by
  dsimp [linLeft]; rw [norm_deriv_ofHasDerivAtH1_real_sq hb (linLeft_hasDeriv b)
    continuousOn_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hb.ne']
private lemma linRight_hasDeriv (a b : ℝ) :
    ∀ x ∈ Icc a b, HasDerivAt (fun t : ℝ ↦ (((b - t) / (b - a) : ℝ) : ℂ))
      ((-(b - a)⁻¹ : ℝ) : ℂ) x :=
  fun x _ ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_id' x).const_sub b).div_const (b - a))).congr_deriv
      (by simp only [Complex.ofRealCLM_apply, div_eq_mul_inv]; push_cast; ring)
private def linRight {a b : ℝ} (hab : a < b) : ↥(h1RightSubmodule hab) :=
  ⟨ofHasDerivAtH1 hab (linRight_hasDeriv a b) continuousOn_const,
    (mem_h1RightSubmodule_iff hab _).mpr <| by
      rw [evalRightL_apply, repFun_ofHasDerivAtH1 hab (linRight_hasDeriv a b)
        continuousOn_const (right_mem_Icc.2 hab.le)]; simp⟩
private lemma evalLeft_linRight {a b : ℝ} (hab : a < b) : evalLeftL hab (linRight hab).1 = 1 := by
  dsimp [linRight]; rw [evalLeftL_apply, repFun_ofHasDerivAtH1 hab (linRight_hasDeriv a b)
    continuousOn_const (left_mem_Icc.2 hab.le), div_self (sub_ne_zero.mpr hab.ne'),
    Complex.ofReal_one]
private lemma norm_deriv_linRight_sq {a b : ℝ} (hab : a < b) :
    ‖derivIntervalL a b (linRight hab).1‖ ^ 2 = (b - a)⁻¹ := by
  dsimp [linRight]; rw [norm_deriv_ofHasDerivAtH1_real_sq hab (linRight_hasDeriv a b)
    continuousOn_const, intervalIntegral.integral_const, smul_eq_mul, neg_sq]
  field_simp [sub_ne_zero.mpr hab.ne']
private lemma nine_lt_inv_poincareConstZero_one : (9 : ℝ) < 1 / poincareConstZero 1 := by
  rw [poincareConstZero_def, one_pow, one_div_div, div_one]; nlinarith [Real.pi_gt_three]

/-- **Errata 1(i) (`errata1_counterexample_poincare_factor`)**: even for `a₁ = a₂ = 1`, `L₀ = 1`,
`L = 2`, there exist `c₁ = -9` (`|c₁| < 1 / poincareConstZero 1 = π²`), `0 < α₁ < α₃ < 1`, and a
nonzero transmission state with `u(1) = φ(1)`, `y(1) = ψ(1)` and `literalEnergySq < 0`. -/
theorem errata1_counterexample_poincare_factor :
    ∃ (c₁ α₁ α₃ : ℝ) (u y : ↥(h1LeftSubmodule zero_lt_one))
      (φ ψ : ↥(h1RightSubmodule one_lt_two)),
      c₁ ≠ 0 ∧ |c₁| < 1 / poincareConstZero 1 ∧ 0 < α₁ ∧ α₁ < α₃ ∧ α₃ < 1 ∧
      evalRightL zero_lt_one u.1 = evalLeftL one_lt_two φ.1 ∧
      evalRightL zero_lt_one y.1 = evalLeftL one_lt_two ψ.1 ∧ (u : H1Interval 0 1) ≠ 0 ∧
      literalEnergySq zero_lt_one one_lt_two 1 1
        (Set.indicator (Ioo α₁ α₃) (fun _ ↦ c₁)) u 0 y 0 φ 0 ψ 0 < 0 := by
  have htr : evalRightL zero_lt_one (linLeft zero_lt_one).1 =
      evalLeftL one_lt_two (linRight one_lt_two).1 :=
    (evalRight_linLeft zero_lt_one).trans (evalLeft_linRight one_lt_two).symm
  have hrep1 : ∀ x ∈ Icc (0 : ℝ) 1, repFun zero_lt_one (linLeft zero_lt_one).1 x = (x : ℂ) :=
    fun x hx ↦ by
      dsimp [linLeft]
      rw [repFun_ofHasDerivAtH1 zero_lt_one (linLeft_hasDeriv 1) continuousOn_const hx, div_one]
  refine ⟨-9, 1 / 10, 9 / 10, linLeft zero_lt_one, linLeft zero_lt_one, linRight one_lt_two,
    linRight one_lt_two, by norm_num, ?_, by norm_num, by norm_num, by norm_num, htr, htr,
    fun h0 ↦ zero_ne_one (by have h1 := evalRight_linLeft zero_lt_one; rwa [h0, map_zero] at h1),
    ?_⟩
  · rw [show |(-9 : ℝ)| = 9 by norm_num]; exact nine_lt_inv_poincareConstZero_one
  · unfold literalEnergySq
    rw [norm_deriv_linLeft_sq zero_lt_one, norm_deriv_linRight_sq one_lt_two,
      coupling_indicator_re_eq (-9) (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
        (linLeft zero_lt_one).1 (linLeft zero_lt_one).1 continuous_id' continuous_id' hrep1 hrep1]
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -3 * t ^ 3) ((-9 : ℝ) * (x * x)) x := fun x ↦
      (((hasDerivAt_pow 3 x).const_mul (-3))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((continuous_const.mul (continuous_id'.mul continuous_id')).intervalIntegrable _ _)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; norm_num
private lemma quadZero01_hasDeriv :
    ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ ((t - t ^ 2 : ℝ) : ℂ))
      (((1 - 2 * x : ℝ) : ℂ)) x := fun x _ ↦
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x))).congr_deriv
      (by simp only [Complex.ofRealCLM_apply]; push_cast; ring)
private lemma quadZero01_deriv_contOn :
    ContinuousOn (fun x : ℝ ↦ (((1 - 2 * x : ℝ) : ℂ))) (Icc 0 1) :=
  (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id'))
    ).continuousOn
private def quadZero01 : ↥(h1ZeroSubmodule zero_lt_one) :=
  ⟨ofHasDerivAtH1 zero_lt_one quadZero01_hasDeriv quadZero01_deriv_contOn,
    (mem_h1ZeroSubmodule_iff zero_lt_one _).mpr ⟨by
      rw [evalLeftL_apply, repFun_ofHasDerivAtH1 zero_lt_one quadZero01_hasDeriv
        quadZero01_deriv_contOn (left_mem_Icc.2 zero_le_one)]; norm_num, by
      rw [evalRightL_apply, repFun_ofHasDerivAtH1 zero_lt_one quadZero01_hasDeriv
        quadZero01_deriv_contOn (right_mem_Icc.2 zero_le_one)]; norm_num⟩⟩
private lemma norm_deriv_quadZero01_sq : ‖derivIntervalL 0 1 quadZero01.1‖ ^ 2 = 1 / 3 := by
  dsimp [quadZero01]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - 2 * t ^ 2 + 4 / 3 * t ^ 3)
      ((1 - 2 * x) ^ 2) x := fun x ↦
    ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul 2)).add
      ((hasDerivAt_pow 3 x).const_mul (4 / 3)))).congr_deriv (by ring)
  rw [norm_deriv_ofHasDerivAtH1_real_sq zero_lt_one quadZero01_hasDeriv quadZero01_deriv_contOn,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (((continuous_const.sub (continuous_const.mul continuous_id')).pow 2).intervalIntegrable _ _)]
  norm_num

/-- **Errata 1(ii) (`errata1_counterexample_wave_speed`)**: even on `H¹_0(0, 1)` (`φ = ψ = 0`),
omitting `√a₁` fails for `a₁ = 1 / 900 > 0`, `c₁ = -1` (`|c₁| < π² = 1 / poincareConstZero 1`),
and `α₁ = 1 / 10`, `α₃ = 9 / 10`: nonzero `u, y ∈ H¹_0(0, 1)` yield `literalEnergySq < 0`. -/
theorem errata1_counterexample_wave_speed :
    ∃ (a₁ c₁ α₁ α₃ : ℝ) (u y : ↥(h1ZeroSubmodule zero_lt_one)),
      0 < a₁ ∧ c₁ ≠ 0 ∧ |c₁| < 1 / poincareConstZero 1 ∧ 0 < α₁ ∧ α₁ < α₃ ∧ α₃ < 1 ∧
      (u : H1Interval 0 1) ≠ 0 ∧
      literalEnergySq zero_lt_one one_lt_two a₁ 1 (Set.indicator (Ioo α₁ α₃) (fun _ ↦ c₁))
        ⟨u.1, (mem_h1LeftSubmodule_iff zero_lt_one u.1).mpr
          ((mem_h1ZeroSubmodule_iff zero_lt_one u.1).mp u.2).1⟩ 0
        ⟨y.1, (mem_h1LeftSubmodule_iff zero_lt_one y.1).mpr
          ((mem_h1ZeroSubmodule_iff zero_lt_one y.1).mp y.2).1⟩ 0 0 0 0 0 < 0 := by
  have hnorm30 : ‖derivIntervalL 0 1 ((30 : ℂ) • quadZero01.1)‖ ^ 2 = 300 := by
    rw [map_smul, norm_smul, mul_pow, show ‖(30 : ℂ)‖ = 30 by norm_num,
      norm_deriv_quadZero01_sq]; norm_num
  refine ⟨1 / 900, -1, 1 / 10, 9 / 10, (30 : ℂ) • quadZero01, quadZero01,
    by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [show |(-1 : ℝ)| = 1 by norm_num]
    exact lt_trans (by norm_num : (1 : ℝ) < 9) nine_lt_inv_poincareConstZero_one
  · intro h0; rw [Submodule.coe_smul] at h0
    rw [h0, map_zero, norm_zero] at hnorm30; norm_num at hnorm30
  · unfold literalEnergySq
    have hq_cont : Continuous fun x : ℝ ↦ x - x ^ 2 := continuous_id'.sub (continuous_id'.pow 2)
    rw [Submodule.coe_smul, hnorm30, norm_deriv_quadZero01_sq,
      coupling_indicator_re_eq (-1) (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
        ((30 : ℂ) • quadZero01.1) quadZero01.1
        (f := fun x ↦ 30 * (x - x ^ 2)) (g := fun x ↦ x - x ^ 2) (continuous_const.mul hq_cont)
        hq_cont (fun x hx ↦ by
          dsimp [quadZero01]; rw [repFun_smul, repFun_ofHasDerivAtH1 zero_lt_one
            quadZero01_hasDeriv quadZero01_deriv_contOn hx]; push_cast; rfl)
        (fun x hx ↦ by
          dsimp [quadZero01]
          exact repFun_ofHasDerivAtH1 zero_lt_one quadZero01_hasDeriv quadZero01_deriv_contOn hx)]
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5)
        ((-1 : ℝ) * ((30 * (x - x ^ 2)) * (x - x ^ 2))) x := fun x ↦
      (((((hasDerivAt_pow 3 x).const_mul (-10)).add ((hasDerivAt_pow 4 x).const_mul 15)).sub
        ((hasDerivAt_pow 5 x).const_mul 6))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((continuous_const.mul ((continuous_const.mul hq_cont).mul hq_cont)).intervalIntegrable _ _),
      Submodule.coe_zero, map_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; norm_num

/-- Literal displayed domain membership from p. 5, lines 240--242 of `arXiv:2310.08290v1`. -/
def InLiteralOperatorDomain (P : TransmissionCoefficients) (U : EnergySpace P) : Prop :=
  ∃ (_hu : IsInH2 0 P.L₀ U.u.1) (_hy : IsInH2 0 P.L₀ U.y.1)
    (_hφ : IsInH2 P.L₀ P.L U.φ.1) (_hψ : IsInH2 P.L₀ P.L U.ψ.1)
    (vH1 zH1 : ↥(h1LeftSubmodule P.L₀_pos)) (ηH1 ξH1 : ↥(h1RightSubmodule P.L₀_lt_L)),
    valueIntervalL 0 P.L₀ vH1.1 = U.v ∧ valueIntervalL 0 P.L₀ zH1.1 = U.z ∧
    valueIntervalL P.L₀ P.L ηH1.1 = U.η ∧ valueIntervalL P.L₀ P.L ξH1.1 = U.ξ
theorem inLiteralOperatorDomain_def (P : TransmissionCoefficients) (U : EnergySpace P) :
    InLiteralOperatorDomain P U = ∃ (_hu : IsInH2 0 P.L₀ U.u.1) (_hy : IsInH2 0 P.L₀ U.y.1)
      (_hφ : IsInH2 P.L₀ P.L U.φ.1) (_hψ : IsInH2 P.L₀ P.L U.ψ.1)
      (vH1 zH1 : ↥(h1LeftSubmodule P.L₀_pos)) (ηH1 ξH1 : ↥(h1RightSubmodule P.L₀_lt_L)),
      valueIntervalL 0 P.L₀ vH1.1 = U.v ∧ valueIntervalL 0 P.L₀ zH1.1 = U.z ∧
      valueIntervalL P.L₀ P.L ηH1.1 = U.η ∧ valueIntervalL P.L₀ P.L ξH1.1 = U.ξ := by rfl
private lemma isInH2_of_const_deriv {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} {c : ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f c x) :
    ∃ hu : IsInH2 a b (ofHasDerivAtH1 hab hf continuousOn_const), deriv2H2 hu = 0 := by
  let w : H1Interval a b := primitiveH1 hab c 0
  have hw : valueIntervalL a b w = derivIntervalL a b (ofHasDerivAtH1 hab hf continuousOn_const) :=
    Lp.ext <| by
      filter_upwards [value_ae_eq_repFun hab w,
        derivIntervalL_ofHasDerivAtH1_ae hab hf continuousOn_const,
        ae_restrict_mem measurableSet_Ioo] with x hv hd hxI
      rw [hv, repFun_primitiveH1 hab c 0 (Ioo_subset_Icc_self hxI), hd]
      rw [(intervalIntegral.integral_congr_ae <| by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
            (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))), volume.ae_ne x] with s hs hnes hsI
          exact hs ⟨(uIoc_of_le hxI.1.le ▸ hsI).1,
            (lt_of_le_of_ne (uIoc_of_le hxI.1.le ▸ hsI).2 hnes).trans hxI.2⟩).trans
        intervalIntegral.integral_zero, add_zero]
  have hu : IsInH2 a b (ofHasDerivAtH1 hab hf continuousOn_const) := (isInH2_iff a b _).mpr ⟨w, hw⟩
  exact ⟨hu, by
    rw [deriv2H2_def, deriv1H2_eq_of_valueIntervalL_eq hu hw, derivIntervalL_primitiveH1]⟩

/-- **Errata 2 (`errata2_counterexample_literal_domain`)**: on `P := exampleCoeffsExp`, (i) an
element of the literal domain has `vH1(L₀) ≠ ηH1(L₀)`, and (ii) even with `vH1(L₀) = ηH1(L₀)` and
`zH1(L₀) = ξH1(L₀)`, omitting `a₁ u_x(L₀) = a₂ φ_x(L₀)` yields `Re ⟪AU₂, U₂⟫_{\mathcal{H}} > 0`. -/
theorem errata2_counterexample_literal_domain :
    let P := exampleCoeffsExp
    (∃ (U₁ : EnergySpace P) (vH1 : ↥(h1LeftSubmodule P.L₀_pos))
        (ηH1 : ↥(h1RightSubmodule P.L₀_lt_L)), InLiteralOperatorDomain P U₁ ∧
      valueIntervalL 0 P.L₀ vH1.1 = U₁.v ∧ valueIntervalL P.L₀ P.L ηH1.1 = U₁.η ∧
      evalRightL P.L₀_pos vH1.1 ≠ evalLeftL P.L₀_lt_L ηH1.1) ∧
    (∃ (U₂ AU₂ : EnergySpace P) (hu : IsInH2 0 P.L₀ U₂.u.1) (hy : IsInH2 0 P.L₀ U₂.y.1)
        (hφ : IsInH2 P.L₀ P.L U₂.φ.1) (hψ : IsInH2 P.L₀ P.L U₂.ψ.1)
        (vH1 zH1 : ↥(h1LeftSubmodule P.L₀_pos)) (ηH1 ξH1 : ↥(h1RightSubmodule P.L₀_lt_L)),
      InLiteralOperatorDomain P U₂ ∧ valueIntervalL 0 P.L₀ vH1.1 = U₂.v ∧
      valueIntervalL 0 P.L₀ zH1.1 = U₂.z ∧ valueIntervalL P.L₀ P.L ηH1.1 = U₂.η ∧
      valueIntervalL P.L₀ P.L ξH1.1 = U₂.ξ ∧ AU₂.u = vH1 ∧
      AU₂.v = (P.a₁ : ℂ) • deriv2H2 hu - c₁MulL P (valueIntervalL 0 P.L₀ U₂.y.1) ∧
      AU₂.y = zH1 ∧ AU₂.z = deriv2H2 hy - c₁MulL P (valueIntervalL 0 P.L₀ U₂.u.1) ∧
      AU₂.φ = ηH1 ∧ AU₂.η = (P.a₂ : ℂ) • deriv2H2 hφ - c₂MulL P U₂.ξ - d₂MulL P U₂.η ∧
      AU₂.ψ = ξH1 ∧ AU₂.ξ = deriv2H2 hψ + c₂MulL P U₂.η ∧ 0 < (⟪AU₂, U₂⟫_ℂ).re) := by
  let P := exampleCoeffsExp; let wL := linLeft P.L₀_pos; let wR := linRight P.L₀_lt_L
  constructor
  · let U₁ : EnergySpace P :=
      { u := 0, v := valueIntervalL 0 P.L₀ wL.1, y := 0, z := 0
        φ := 0, η := 0, ψ := 0, ξ := 0, u_trans := by simp, y_trans := by simp }
    refine ⟨U₁, wL, 0, ⟨IsInH2.zero _ _, IsInH2.zero _ _, IsInH2.zero _ _, IsInH2.zero _ _,
      wL, 0, 0, 0, rfl, map_zero _, map_zero _, map_zero _⟩, rfl, map_zero _, ?_⟩
    rw [evalRight_linLeft P.L₀_pos, Submodule.coe_zero, map_zero]; exact one_ne_zero
  · have htr1 : evalRightL P.L₀_pos wL.1 = evalLeftL P.L₀_lt_L wR.1 :=
      (evalRight_linLeft P.L₀_pos).trans (evalLeft_linRight P.L₀_lt_L).symm
    obtain ⟨hu₀, hdu₀⟩ := isInH2_of_const_deriv P.L₀_pos (linLeft_hasDeriv P.L₀)
    obtain ⟨hφ₀, hdφ₀⟩ := isInH2_of_const_deriv P.L₀_lt_L (linRight_hasDeriv P.L₀ P.L)
    have hu₀' : IsInH2 0 P.L₀ wL.1 := hu₀; have hφ₀' : IsInH2 P.L₀ P.L wR.1 := hφ₀
    have hdu₀' : deriv2H2 hu₀' = 0 := hdu₀; have hdφ₀' : deriv2H2 hφ₀' = 0 := hdφ₀
    let η₂ : L2Interval P.L₀ P.L := valueIntervalL P.L₀ P.L wR.1
    let K : ℝ := ‖d₂MulL P η₂‖ * ‖η₂‖ + 1; let M : ℝ := K * P.L₀ / P.a₁
    have hM_pos : 0 < M := div_pos (mul_pos (by positivity) P.L₀_pos) P.a₁_pos
    have htrM : evalRightL P.L₀_pos (((M : ℂ) • wL).1) =
        evalLeftL P.L₀_lt_L (((M : ℂ) • wR).1) := by
      rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, htr1]
    have hu : IsInH2 0 P.L₀ ((M : ℂ) • wL.1) := hu₀'.smul (M : ℂ)
    have hφ : IsInH2 P.L₀ P.L ((M : ℂ) • wR.1) := hφ₀'.smul (M : ℂ)
    have hdu2 : deriv2H2 hu = 0 := by rw [deriv2H2_smul (M : ℂ) hu₀' hu, hdu₀', smul_zero]
    have hdφ2 : deriv2H2 hφ = 0 := by rw [deriv2H2_smul (M : ℂ) hφ₀' hφ, hdφ₀', smul_zero]
    let U₂ : EnergySpace P :=
      { u := (M : ℂ) • wL, v := valueIntervalL 0 P.L₀ wL.1, y := 0, z := 0
        φ := (M : ℂ) • wR, η := η₂, ψ := 0, ξ := 0, u_trans := htrM, y_trans := by simp }
    let AU₂ : EnergySpace P :=
      { u := wL, v := 0, y := 0, z := -c₁MulL P (valueIntervalL 0 P.L₀ U₂.u.1)
        φ := wR, η := -d₂MulL P η₂, ψ := 0, ξ := c₂MulL P η₂, u_trans := htr1, y_trans := by simp }
    refine ⟨U₂, AU₂, hu, IsInH2.zero _ _, hφ, IsInH2.zero _ _, wL, 0, wR, 0,
      ⟨hu, IsInH2.zero _ _, hφ, IsInH2.zero _ _, wL, 0, wR, 0, rfl, map_zero _, rfl, map_zero _⟩,
      rfl, map_zero _, rfl, map_zero _, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, ?_⟩
    · dsimp only [AU₂, U₂]; rw [hdu2, smul_zero, Submodule.coe_zero, map_zero, map_zero, sub_zero]
    · dsimp only [AU₂, U₂]; rw [deriv2H2_zero, zero_sub]
    · dsimp only [AU₂, U₂]; rw [hdφ2, smul_zero, map_zero, sub_zero, zero_sub]
    · dsimp only [AU₂, U₂]; rw [deriv2H2_zero, zero_add]
    · have h_eq : ⟪AU₂, U₂⟫_ℂ = ((P.a₁ * (M * ‖derivIntervalL 0 P.L₀ wL.1‖ ^ 2) +
          P.a₂ * (M * ‖derivIntervalL P.L₀ P.L wR.1‖ ^ 2) : ℝ) : ℂ) - ⟪d₂MulL P η₂, η₂⟫_ℂ := by
        rw [energyInner_eq P AU₂ U₂]; dsimp only [AU₂, U₂]
        simp only [Submodule.coe_zero, Submodule.coe_smul, map_zero, map_smul, inner_smul_right,
          inner_zero_left, inner_zero_right, inner_neg_left, inner_self_eq_norm_sq_to_K, norm_zero,
          RCLike.ofReal_eq_complex_ofReal]
        push_cast; ring
      rw [h_eq, Complex.sub_re, Complex.ofReal_re]
      have ht1 : P.a₁ * (M * ‖derivIntervalL 0 P.L₀ wL.1‖ ^ 2) = K := by
        rw [norm_deriv_linLeft_sq P.L₀_pos]; dsimp [M]; field_simp [P.a₁_pos.ne', P.L₀_pos.ne']
      have ht2 : 0 ≤ P.a₂ * (M * ‖derivIntervalL P.L₀ P.L wR.1‖ ^ 2) :=
        mul_nonneg P.a₂_pos.le (mul_nonneg hM_pos.le (sq_nonneg _))
      have hd2_le : (⟪d₂MulL P η₂, η₂⟫_ℂ).re ≤ ‖d₂MulL P η₂‖ * ‖η₂‖ :=
        ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
      dsimp [K] at ht1; linarith

/-- **Errata 3 (`errata3_counterexample_cutoff_step`)**: for every `P : TransmissionCoefficients`
and `δ : ℝ` satisfying `max P.β₂ ((P.β₃ - P.β₂) / 5) < δ < P.β₄`, `P.β₃ - 2 δ < P.β₂ + 3 δ` and no
`θ₄ : ℝ → ℝ` satisfies both `θ₄ = 1` on `[L₀, β₂ + 3 δ]` and `θ₄ = 0` on `[β₃ - 2 δ, L]`. -/
theorem errata3_counterexample_cutoff_step :
    (∀ (P : TransmissionCoefficients) (δ : ℝ),
      max P.β₂ ((P.β₃ - P.β₂) / 5) < δ ∧ δ < P.β₄ → P.β₃ - 2 * δ < P.β₂ + 3 * δ ∧
        ¬ ∃ θ₄ : ℝ → ℝ, (∀ x ∈ Icc P.L₀ (P.β₂ + 3 * δ), θ₄ x = 1) ∧
          (∀ x ∈ Icc (P.β₃ - 2 * δ) P.L, θ₄ x = 0)) ∧
    (∀ P : TransmissionCoefficients, ∃ δ : ℝ, max P.β₂ ((P.β₃ - P.β₂) / 5) < δ ∧ δ < P.β₄) := by
  refine ⟨fun P δ ⟨hδ_lo, _⟩ ↦ ?_, fun P ↦ exists_between (max_lt (P.β₂_lt_β₃.trans P.β₃_lt_β₄)
    (by linarith [P.L₀_pos, P.L₀_lt_β₁, P.β₁_lt_β₂, P.β₂_lt_β₃, P.β₃_lt_β₄]))⟩
  obtain ⟨hβ2_δ, h5_δ⟩ := max_lt_iff.mp hδ_lo
  have hinv : P.β₃ - 2 * δ < P.β₂ + 3 * δ := by linarith
  have hδ_pos : 0 < δ := ((P.L₀_pos.trans P.L₀_lt_β₁).trans P.β₁_lt_β₂).trans hβ2_δ
  refine ⟨hinv, fun ⟨θ₄, hθ1, hθ0⟩ ↦ one_ne_zero ((hθ1 (max P.L₀ (P.β₃ - 2 * δ))
    ⟨le_max_left _ _, max_le (by linarith [P.L₀_lt_β₁, P.β₁_lt_β₂]) hinv.le⟩).symm.trans
    (hθ0 (max P.L₀ (P.β₃ - 2 * δ))
      ⟨le_max_right _ _, max_le P.L₀_lt_L.le (by linarith [P.β₃_lt_β₄, P.β₄_lt_L])⟩))⟩

/-- **Errata 4(a) (`errata4_literal_poly_forces_exponential`)**: on any complex Hilbert space `H`,
`IsUniformPolynomiallyStableLiteral S` forces `IsExponentiallyStableContractionSemigroup S`. -/
theorem errata4_literal_poly_forces_exponential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : ContractionSemigroup H)
    (h : IsUniformPolynomiallyStableLiteral S) : IsExponentiallyStableContractionSemigroup S := by
  obtain ⟨C, hC, α, hα, hbound⟩ := h; set t₀ : ℝ := (2 * C + 1) ^ (1 / α) + 1
  have ht₀_pos : 0 < t₀ := add_pos_of_pos_of_nonneg (by positivity) zero_le_one
  have ht₀_pow : 2 * C + 1 ≤ t₀ ^ α := (show 2 * C + 1 = ((2 * C + 1) ^ (1 / α)) ^ α by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]).trans_le
    (Real.rpow_le_rpow (by positivity) (by dsimp [t₀]; linarith) hα.le)
  have hCt₀ : C * t₀ ^ (-α) ≤ 1 / 2 := by
    rw [Real.rpow_neg ht₀_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hop_le : ‖S t₀.toNNReal‖ ≤ 1 / 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    fun x₀ ↦ by
      have h1 := hbound t₀ ht₀_pos x₀
      rw [S.toStronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hCt₀ (norm_nonneg x₀))
  exact (isExponentiallyStableContractionSemigroup_iff_isUniformlyExponentiallyStable S).mpr <|
    S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_of_exists_norm_lt_one
      ⟨t₀.toNNReal, Real.toNNReal_pos.mpr ht₀_pos, hop_le.trans_lt (by norm_num)⟩

private def errata4Eig (n : ℕ) : ℂ := ⟨-((n : ℝ) + 1)⁻¹, (n : ℝ) + 1⟩
private lemma norm_exp_errata4Eig (t : ℝ) (n : ℕ) :
    ‖Complex.exp ((t : ℂ) * errata4Eig n)‖ = Real.exp (-t / ((n : ℝ) + 1)) := by
  rw [Complex.norm_exp]; congr 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; change t * -((n : ℝ) + 1)⁻¹ - _ = _
  ring
private lemma norm_exp_errata4Eig_clm_le (t : ℝ≥0) (n : ℕ) :
    ‖Complex.exp ((t : ℂ) * errata4Eig n) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_exp_errata4Eig]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg)
    (by positivity))
private def errata4OpCLM (t : ℝ≥0) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun n ↦ Complex.exp ((t : ℂ) * errata4Eig n) • ContinuousLinearMap.id ℂ ℂ)
    zero_le_one (norm_exp_errata4Eig_clm_le t)
private lemma errata4OpCLM_apply (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    errata4OpCLM t x n = Complex.exp ((t : ℂ) * errata4Eig n) * x n := by simp [errata4OpCLM]
private lemma errata4OpCLM_norm_le (t : ℝ≥0) : ‖(errata4OpCLM t).restrictScalars ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul, ContinuousLinearMap.coe_restrictScalars'] using
      ((errata4OpCLM t).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (lp.norm_mapCLM_le 2 _ zero_le_one (norm_exp_errata4Eig_clm_le t)) (norm_nonneg x))
private def errata4Semigroup : ContractionSemigroup (lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun t := (errata4OpCLM t).restrictScalars ℝ
  map_zero' := by ext x n; simp [errata4OpCLM_apply]
  map_add' s t := by
    ext x n; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      errata4OpCLM_apply, NNReal.coe_add, Complex.ofReal_add]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  continuousAt_zero' x := by
    have hD : Dense {y : lp (fun _ : ℕ ↦ ℂ) 2 |
        ∃ (s : Finset ℕ) (a : ℕ → ℂ), y = ∑ i ∈ s, lp.single 2 i (a i)} :=
      fun y ↦ mem_closure_of_tendsto (lp.hasSum_single (by norm_num) y)
        (Eventually.of_forall fun s ↦ ⟨s, y, rfl⟩)
    have hsingle (n : ℕ) (a : ℂ) :
        ContinuousAt (fun t : ℝ≥0 ↦ (errata4OpCLM t).restrictScalars ℝ (lp.single 2 n a)) 0 := by
      rw [show (fun t : ℝ≥0 ↦ (errata4OpCLM t).restrictScalars ℝ (lp.single 2 n a)) =
          fun t : ℝ≥0 ↦ lp.single 2 n (Complex.exp ((t : ℂ) * errata4Eig n) * a) from by
        ext t j; by_cases hj : j = n <;> simp [errata4OpCLM_apply, lp.single_apply, hj] ]
      exact (lp.isometry_single (E := fun _ : ℕ ↦ ℂ) (p := 2) n).continuous.continuousAt.comp
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          NNReal.continuous_coe).mul continuous_const)).mul continuous_const).continuousAt)
    have hzero : (errata4OpCLM 0).restrictScalars ℝ = ContinuousLinearMap.id ℝ _ := by
      ext y n; simp [errata4OpCLM_apply]
    rw [ContinuousAt, hzero]; refine ContinuousLinearMap.tendsto_apply_of_dense hD
      (Eventually.of_forall errata4OpCLM_norm_le) ?_ x
    rintro y ⟨s, a, rfl⟩; simp_rw [map_sum]; simpa only [hzero, ContinuousLinearMap.id_apply] using
      tendsto_finsetSum s fun i _ ↦ (hsingle i (a i)).tendsto
  contracting := errata4OpCLM_norm_le
private lemma isComplexLinear_errata4Semigroup :
    errata4Semigroup.toStronglyContinuousSemigroup.IsComplexLinear :=
  errata4Semigroup.toStronglyContinuousSemigroup.isComplexLinear_iff.mpr fun t c x ↦
    (errata4OpCLM t).map_smul c x
private lemma errata4_complexGenerator_apply
    (x₀ : (errata4Semigroup.toStronglyContinuousSemigroup.complexGenerator
      isComplexLinear_errata4Semigroup).domain) (n : ℕ) :
    (errata4Semigroup.toStronglyContinuousSemigroup.complexGenerator
      isComplexLinear_errata4Semigroup x₀) n = errata4Eig n * (x₀ : lp (fun _ : ℕ ↦ ℂ) 2) n := by
  let S₀ := errata4Semigroup.toStronglyContinuousSemigroup
  let hS := isComplexLinear_errata4Semigroup
  have hx_dom : (x₀ : lp (fun _ : ℕ ↦ ℂ) 2) ∈ S₀.domain :=
    (S₀.mem_complexDomain_iff hS _).mp ((S₀.complexGenerator_domain hS) ▸ x₀.2)
  let evR : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).restrictScalars ℝ
  have hlim1 : Tendsto (fun t : ℝ ↦ evR ((1 / t) • (S₀.realOperator t (x₀ : _) - (x₀ : _))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((S₀.complexGenerator hS x₀) n)) := by
    have h := (evR.continuous.tendsto _).comp (S₀.generator_tendsto ⟨(x₀ : _), hx_dom⟩)
    have hgen_eq : evR (S₀.generator ⟨(x₀ : _), (S₀.generator_domain ▸ hx_dom)⟩) =
        (S₀.complexGenerator hS x₀) n := congrArg evR (S₀.complexGenerator_apply hS x₀).symm
    exact hgen_eq ▸ h
  have hder0 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * errata4Eig n)) (errata4Eig n) 0 :=
    (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id' 0)).mul_const
      (errata4Eig n)).cexp).congr_deriv (by simp)
  have hslope : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) * (Complex.exp ((t : ℂ) * errata4Eig n) - 1) *
      (x₀ : lp (fun _ : ℕ ↦ ℂ) 2) n) (𝓝[>] (0 : ℝ))
      (𝓝 (errata4Eig n * (x₀ : lp (fun _ : ℕ ↦ ℂ) 2) n)) := by
    refine (((hasDerivAt_iff_tendsto_slope.mp hder0).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht))
        ).mul_const ((x₀ : lp (fun _ : ℕ ↦ ℂ) 2) n)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_module, Complex.real_smul]
  refine tendsto_nhds_unique hlim1 (hslope.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); symm
  change ((1 / t : ℝ) • (S₀.realOperator t (x₀ : _) - (x₀ : _))) n = _
  rw [S₀.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  change ((1 / t : ℝ) • ((errata4OpCLM t.toNNReal) (x₀ : _) - (x₀ : _))) n = _
  simp only [lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, errata4OpCLM_apply,
    Real.coe_toNNReal t ht.le, Complex.real_smul, one_div]; ring

/-- **Errata 4(b) (`errata4_counterexample_semigroup`)**: diagonal `(S(t) x)_n =
e^{(-1/(n+1) + i(n+1)) t} x_n` on `ℓ²(ℕ; ℂ)` is polynomially stable (`C = 1, α = 1`) yet fails
exponential and literal uniform polynomial decay. -/
theorem errata4_counterexample_semigroup :
    ∃ (S : ContractionSemigroup (lp (fun _ : ℕ ↦ ℂ) 2))
      (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      IsPolynomiallyStableContractionSemigroup S hS ∧
      ¬ IsExponentiallyStableContractionSemigroup S ∧ ¬ IsUniformPolynomiallyStableLiteral S := by
  have hpoly : IsPolynomiallyStableContractionSemigroup errata4Semigroup
      isComplexLinear_errata4Semigroup := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht x₀ ↦ ?_⟩
    let S₀ := errata4Semigroup.toStronglyContinuousSemigroup
    let A := S₀.complexGenerator isComplexLinear_errata4Semigroup
    have hnorm_le : ‖S₀.realOperator t (x₀ : _)‖ ≤ ‖(t⁻¹ : ℝ) • A x₀‖ :=
      lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ by
        rw [S₀.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
        change ‖errata4OpCLM t.toNNReal (x₀ : _) n‖ ≤ _
        rw [errata4OpCLM_apply, Real.coe_toNNReal t ht.le, norm_mul, norm_exp_errata4Eig,
          lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
          errata4_complexGenerator_apply x₀ n, norm_mul]
        have hexp_le : Real.exp (-t / ((n : ℝ) + 1)) ≤ t⁻¹ * ((n : ℝ) + 1) := by
          have h1 := (by linarith : t / ((n : ℝ) + 1) ≤ t / ((n : ℝ) + 1) + 1).trans
            (Real.add_one_le_exp _)
          rw [show -t / ((n : ℝ) + 1) = -(t / ((n : ℝ) + 1)) by ring, Real.exp_neg,
            inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          exact (show (1 : ℝ) = (t⁻¹ * ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1)) by
            field_simp [ht.ne', show ((n : ℝ) + 1) ≠ 0 by positivity]).trans_le
            (mul_le_mul_of_nonneg_left h1 (by positivity))
        have hn_le_eig : (n : ℝ) + 1 ≤ ‖errata4Eig n‖ := by
          simpa only [errata4Eig, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] using
            Complex.abs_im_le_norm (errata4Eig n)
        exact (mul_le_mul_of_nonneg_right
          (hexp_le.trans (mul_le_mul_of_nonneg_left hn_le_eig (inv_nonneg.mpr ht.le)))
          (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hnorm_le
    exact (hnorm_le.trans_eq (by rw [one_mul, Real.rpow_neg_one])).trans
      (mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖(x₀ : _)‖))) (by positivity))
  have hnot_exp : ¬ IsExponentiallyStableContractionSemigroup errata4Semigroup := by
    rintro ⟨M, hM, ε, hε, hbound⟩; set t : ℝ := (Real.log (M + 1) + 2) / ε
    have ht_pos : 0 < t := div_pos (by linarith [Real.log_nonneg (by linarith : 1 ≤ M + 1)]) hε
    set n : ℕ := ⌈t⌉₊; let e_n : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n 1
    have hSe_ge : Real.exp (-1) ≤
        ‖errata4Semigroup.toStronglyContinuousSemigroup.realOperator t e_n‖ := by
      rw [StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      have hcoord_le := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (errata4Semigroup t.toNNReal e_n) n
      change ‖errata4OpCLM t.toNNReal e_n n‖ ≤ _ at hcoord_le
      rw [errata4OpCLM_apply, Real.coe_toNNReal t ht_pos.le, lp.single_apply_self, mul_one,
        norm_exp_errata4Eig] at hcoord_le
      exact (Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        (by linarith [Nat.le_ceil t]))).trans hcoord_le
    have hup := hbound t ht_pos e_n; rw [show ‖e_n‖ = 1 by simp [e_n], mul_one] at hup
    have hMe_lt : M * Real.exp (-ε * t) < Real.exp (-1) := by
      rw [show -ε * t = -(Real.log (M + 1) + 2) by dsimp [t]; field_simp [hε.ne'],
        neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), ← mul_assoc]
      have hM_div : M * (M + 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
      nlinarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1), Real.exp_pos (-2)]
    exact lt_irrefl _ ((hSe_ge.trans hup).trans_lt hMe_lt)
  exact ⟨errata4Semigroup, isComplexLinear_errata4Semigroup, hpoly, hnot_exp,
    fun hlit ↦ hnot_exp (errata4_literal_poly_forces_exponential errata4Semigroup hlit)⟩

end Papers.arxiv_2310_08290
end
