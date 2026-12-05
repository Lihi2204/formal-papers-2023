module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_19807.MdpValues

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Natural Policy Gradient, Expected KL Divergence, and Federated NPG

Policy gradient visitation formula and norm bound, expected Kullback-Leibler divergence,
trust-region natural policy gradient (NPG) optimality, federated NPG averaging/summing equivalence,
and per-round uplink scalar counts (`O(d^2)` vs. `O(d)`).

## Main declarations

- **Policy gradient and score bound**: `policyGradFromVisitation`,
  `norm_policyGradFromVisitation_le`.
- **Expected KL divergence**: `expectedKLDivergence`, `expectedKLDivergence_self`,
  `expectedKLDivergence_nonneg`.
- **Trust-region NPG and Federated NPG**: `npgUpdate`, `npg_trust_region_constraint`,
  `npg_trust_region_optimality`, `fedNpgAveragedUpdate`, `fedNpgSummedUpdate`,
  `fedNpgAveragedUpdate_eq_fedNpgSummedUpdate`, `fedNpgUplinkScalars`,
  `fedNpgAdmmUplinkScalars`, `fedNpgAdmmUplinkScalars_le`, `fedNpgAdmmUplinkScalars_lt`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Section 2 and
Appendix A):

- `\label{gradient}`, `\label{lemma:j_value}` (gradient bound): `policyGradFromVisitation`,
  `norm_policyGradFromVisitation_le`.
- `\label{natural_target}`, `\label{taylor_solution}`:
  `expectedKLDivergence`, `expectedKLDivergence_self`, `expectedKLDivergence_nonneg`, `npgUpdate`,
  `npg_trust_region_constraint`, `npg_trust_region_optimality`.
- `\label{fed_server_grad}`, `\label{fed_npg}`: `fedNpgAveragedUpdate`,
  `fedNpgSummedUpdate`, `fedNpgAveragedUpdate_eq_fedNpgSummedUpdate`, `fedNpgUplinkScalars`,
  `fedNpgAdmmUplinkScalars`, `fedNpgAdmmUplinkScalars_le`, `fedNpgAdmmUplinkScalars_lt`.

## Formalization Notes

None in Section 2; see `Papers/arxiv_2310_19807/README.md` (`## Formalization Notes`) for Section 4
and Appendix A items.
-/

public section

open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Policy gradient representation and gradient norm bound -/

section PolicyGradientBound

open MeasureTheory

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}

/-- Policy gradient expressed via the discounted visitation measure `ν` on `S × A`:
`∇_θ J(θ) = (1 - γ)⁻¹ • ∫ p : S × A, A_π(p.1, p.2) • score(p.1, p.2) ∂ν`. -/
noncomputable def policyGradFromVisitation (γ : ℝ) (ν : Measure (S × A))
    (adv : S → A → ℝ) (score : S → A → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - γ)⁻¹ • ∫ p : S × A, adv p.1 p.2 • score p.1 p.2 ∂ν

theorem policyGradFromVisitation_def (γ : ℝ) (ν : Measure (S × A)) (adv : S → A → ℝ)
    (score : S → A → EuclideanSpace ℝ (Fin d)) :
    policyGradFromVisitation γ ν adv score =
      (1 - γ)⁻¹ • ∫ p : S × A, adv p.1 p.2 • score p.1 p.2 ∂ν := by rfl

/-- Policy gradient norm bound `‖∇ J(θ)‖ ≤ G * R / (1 - γ)^2` when `‖score s a‖ ≤ G`,
`|adv s a| ≤ R / (1 - γ)`, and `ν` is a probability measure on `S × A`. -/
theorem norm_policyGradFromVisitation_le {γ G R : ℝ} (hγ1 : γ < 1)
    {ν : Measure (S × A)} [IsProbabilityMeasure ν]
    {adv : S → A → ℝ} (hadv : ∀ s a, |adv s a| ≤ R / (1 - γ))
    {score : S → A → EuclideanSpace ℝ (Fin d)} (hscore : ∀ s a, ‖score s a‖ ≤ G) :
    ‖policyGradFromVisitation γ ν adv score‖ ≤ G * R / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨p₀⟩ := Measure.nonempty_of_neZero ν
  have h0 : 0 ≤ R / (1 - γ) := (abs_nonneg _).trans (hadv p₀.1 p₀.2)
  rw [policyGradFromVisitation_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1γ)]
  have hint : ‖∫ p : S × A, adv p.1 p.2 • score p.1 p.2 ∂ν‖ ≤ R / (1 - γ) * G := by
    calc ‖∫ p : S × A, adv p.1 p.2 • score p.1 p.2 ∂ν‖
        ≤ (R / (1 - γ) * G) * ν.real Set.univ := by
          refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun p ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hadv p.1 p.2) (hscore p.1 p.2) (norm_nonneg _) h0
      _ = R / (1 - γ) * G := by simp
  calc (1 - γ)⁻¹ * ‖∫ p : S × A, adv p.1 p.2 • score p.1 p.2 ∂ν‖
      ≤ (1 - γ)⁻¹ * (R / (1 - γ) * G) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h1γ.le)
    _ = G * R / (1 - γ) ^ 2 := by field_simp [h1γ.ne']

end PolicyGradientBound

/-! ### Expected KL divergence, trust-region NPG subproblem, and Federated NPG equivalence -/

section ExpectedKL

open MeasureTheory

variable {S A : Type*} [MeasurableSpace S] [Fintype A]

/-- Expected Kullback-Leibler divergence
`D̄(π ‖ πOld) = ∫ s, ∑ a, π(a|s) log(π(a|s) / πOld(a|s)) ∂μ` under state measure `μ`. -/
noncomputable def expectedKLDivergence (μ : Measure S) (π πOld : S → PMF A) : ℝ :=
  ∫ s : S, ∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (πOld s a).toReal) ∂μ

theorem expectedKLDivergence_def (μ : Measure S) (π πOld : S → PMF A) :
    expectedKLDivergence μ π πOld =
      ∫ s : S, ∑ a : A, (π s a).toReal *
        Real.log ((π s a).toReal / (πOld s a).toReal) ∂μ := by rfl

@[simp]
theorem expectedKLDivergence_self (μ : Measure S) (π : S → PMF A) :
    expectedKLDivergence μ π π = 0 := by
  rw [expectedKLDivergence_def]
  have hzero : ∀ s : S,
      (∑ a : A, (π s a).toReal * Real.log ((π s a).toReal / (π s a).toReal)) = 0 := by
    intro s
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hp : (π s a).toReal = 0
    · simp [hp]
    · simp [div_self hp]
  simp_rw [hzero]
  exact integral_zero S ℝ

/-- Nonnegativity (Gibbs' inequality) `0 ≤ expectedKLDivergence μ π πOld` when
`(πOld s a).toReal > 0` for all `s, a`. -/
theorem expectedKLDivergence_nonneg (μ : Measure S) (π : S → PMF A)
    {πOld : S → PMF A} (hπOld : ∀ s a, 0 < (πOld s a).toReal) :
    0 ≤ expectedKLDivergence μ π πOld := by
  rw [expectedKLDivergence_def]
  refine integral_nonneg fun s ↦ ?_
  have hterm : ∀ a : A, (π s a).toReal - (πOld s a).toReal ≤
      (π s a).toReal * Real.log ((π s a).toReal / (πOld s a).toReal) := by
    intro a
    by_cases hp : (π s a).toReal = 0
    · simp [hp, (hπOld s a).le]
    · have hp_pos : 0 < (π s a).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hπOld s a) hp_pos)
      have hinv : Real.log ((πOld s a).toReal / (π s a).toReal) =
          -Real.log ((π s a).toReal / (πOld s a).toReal) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hrhs : (π s a).toReal * ((πOld s a).toReal / (π s a).toReal - 1) =
          (πOld s a).toReal - (π s a).toReal := by
        field_simp [hp_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
  rw [Finset.sum_sub_distrib, sum_pmf_toReal, sum_pmf_toReal, sub_self] at hsum
  exact hsum

end ExpectedKL

section TrustRegionNpg

variable {d : ℕ}

/-- Exact natural policy gradient ascent iterate
`θ + √(2 * δ / ⟪g, H⁻¹ g⟫) • H⁻¹ g`. -/
noncomputable def npgUpdate (H : Matrix (Fin d) (Fin d) ℝ)
    (g θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  θ + Real.sqrt (2 * δ / ⟪g, matVec H⁻¹ g⟫) • matVec H⁻¹ g

/-- Definitional unfolding of `npgUpdate`. -/
theorem npgUpdate_def (H : Matrix (Fin d) (Fin d) ℝ)
    (g θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    npgUpdate H g θ δ = θ + Real.sqrt (2 * δ / ⟪g, matVec H⁻¹ g⟫) • matVec H⁻¹ g := by rfl

/-- The NPG update satisfies the trust-region quadratic constraint
`(1 / 2) * ⟪θ' - θ, H (θ' - θ)⟫ = δ` when `H.PosDef`, `g ≠ 0`, and `0 ≤ δ`. -/
theorem npg_trust_region_constraint {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) (θ : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 / 2 : ℝ) * ⟪npgUpdate H g θ δ - θ, matVec H (npgUpdate H g θ δ - θ)⟫ = δ := by
  have hq : 0 < ⟪g, matVec H⁻¹ g⟫ := inner_matVec_pos hH.inv hg
  have hnonneg : 0 ≤ 2 * δ / ⟪g, matVec H⁻¹ g⟫ := div_nonneg (by positivity) hq.le
  rw [npgUpdate_def, add_sub_cancel_left, matVec_smul, matVec_mulVec_inv hH,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm (matVec H⁻¹ g) g]
  have hsq : Real.sqrt (2 * δ / ⟪matVec H⁻¹ g, g⟫) * Real.sqrt (2 * δ / ⟪matVec H⁻¹ g, g⟫) =
      2 * δ / ⟪matVec H⁻¹ g, g⟫ :=
    Real.mul_self_sqrt (by rw [real_inner_comm]; exact hnonneg)
  calc (1 / 2 : ℝ) * (Real.sqrt (2 * δ / ⟪matVec H⁻¹ g, g⟫) *
        (Real.sqrt (2 * δ / ⟪matVec H⁻¹ g, g⟫) * ⟪matVec H⁻¹ g, g⟫))
      = (1 / 2 : ℝ) * (Real.sqrt (2 * δ / ⟪matVec H⁻¹ g, g⟫) *
          Real.sqrt (2 * δ / ⟪matVec H⁻¹ g, g⟫)) * ⟪matVec H⁻¹ g, g⟫ := by ring
    _ = (1 / 2 : ℝ) * (2 * δ / ⟪matVec H⁻¹ g, g⟫) * ⟪matVec H⁻¹ g, g⟫ := by rw [hsq]
    _ = δ := by rw [real_inner_comm] at hq; field_simp [hq.ne']

/-- Global optimality of `npgUpdate` for the linearized trust-region subproblem:
for any `θ'` satisfying `(1 / 2) * ⟪θ' - θ, H (θ' - θ)⟫ ≤ δ`,
`⟪g, θ' - θ⟫ ≤ ⟪g, npgUpdate H g θ δ - θ⟫`. -/
theorem npg_trust_region_optimality {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) (θ θ' : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 ≤ δ) (hfeas : (1 / 2 : ℝ) * ⟪θ' - θ, matVec H (θ' - θ)⟫ ≤ δ) :
    ⟪g, θ' - θ⟫ ≤ ⟪g, npgUpdate H g θ δ - θ⟫ := by
  have hq : 0 < ⟪g, matVec H⁻¹ g⟫ := inner_matVec_pos hH.inv hg
  have hnonneg : 0 ≤ 2 * δ / ⟪g, matVec H⁻¹ g⟫ := div_nonneg (by positivity) hq.le
  let c : ℝ := Real.sqrt (2 * δ / ⟪g, matVec H⁻¹ g⟫)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 * ⟪g, matVec H⁻¹ g⟫ = 2 * δ := by
    dsimp only [c]
    rw [Real.sq_sqrt hnonneg]
    field_simp [hq.ne']
  have hobj : ⟪g, npgUpdate H g θ δ - θ⟫ = c * ⟪g, matVec H⁻¹ g⟫ := by
    rw [npgUpdate_def, add_sub_cancel_left, inner_smul_right]
  rw [hobj]
  by_cases hc : c = 0
  · have hδ0 : δ = 0 := by rw [hc] at hc_sq; linarith
    have hquad0 : ⟪θ' - θ, matVec H (θ' - θ)⟫ ≤ 0 := by linarith
    have hdiff0 : θ' - θ = 0 := by
      by_contra hne
      linarith [inner_matVec_pos hH hne]
    simp [hc, hdiff0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    let u : EuclideanSpace ℝ (Fin d) := (θ' - θ) - c • matVec H⁻¹ g
    have hpsd : 0 ≤ ⟪u, matVec H u⟫ := inner_matVec_nonneg hH.posSemidef u
    have hexp : ⟪u, matVec H u⟫ = ⟪θ' - θ, matVec H (θ' - θ)⟫ -
        2 * c * ⟪g, θ' - θ⟫ + c ^ 2 * ⟪g, matVec H⁻¹ g⟫ := by
      dsimp only [u]
      rw [matVec_sub, matVec_smul, matVec_mulVec_inv hH, inner_sub_left, inner_sub_right,
        inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← inner_matVec_comm hH.isHermitian (matVec H⁻¹ g) (θ' - θ),
        matVec_mulVec_inv hH, real_inner_comm (θ' - θ) g, real_inner_comm (matVec H⁻¹ g) g]
      ring
    nlinarith

/-- Standard averaged FedNPG update using `H = (1 / N) ∑ H_i` and `g = (1 / N) ∑ g_i`. -/
noncomputable def fedNpgAveragedUpdate {ι : Type*} [Fintype ι]
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (g : ι → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let N : ℝ := Fintype.card ι
  npgUpdate (N⁻¹ • ∑ i : ι, H i) (N⁻¹ • ∑ i : ι, g i) θ δ

theorem fedNpgAveragedUpdate_def {ι : Type*} [Fintype ι]
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (g : ι → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    fedNpgAveragedUpdate H g θ δ =
      npgUpdate ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, H i)
        ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i) θ δ := by rfl

/-- Summed FedNPG update `θ + √(2 * N * δ / ⟪∑ g_i, (∑ H_i)⁻¹ (∑ g_i)⟫) • (∑ H_i)⁻¹ (∑ g_i)`. -/
noncomputable def fedNpgSummedUpdate {ι : Type*} [Fintype ι]
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (g : ι → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let N : ℝ := Fintype.card ι
  let Hsum := ∑ i : ι, H i
  let gsum := ∑ i : ι, g i
  θ + Real.sqrt (2 * N * δ / ⟪gsum, matVec Hsum⁻¹ gsum⟫) • matVec Hsum⁻¹ gsum

theorem fedNpgSummedUpdate_def {ι : Type*} [Fintype ι]
    (H : ι → Matrix (Fin d) (Fin d) ℝ) (g : ι → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    fedNpgSummedUpdate H g θ δ =
      θ + Real.sqrt (2 * (Fintype.card ι : ℝ) * δ / ⟪∑ i : ι, g i, matVec (∑ i : ι, H i)⁻¹
        (∑ i : ι, g i)⟫) • matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i) := by rfl

/-- Exact algebraic equivalence between the averaged FedNPG update and the summed FedNPG
update for any nonempty finite set of `N` agents (`[Fintype ι] [Nonempty ι]`) when `∑ H_i` is
positive definite. -/
theorem fedNpgAveragedUpdate_eq_fedNpgSummedUpdate {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : ι → Matrix (Fin d) (Fin d) ℝ} (hHsum : (∑ i : ι, H i).PosDef)
    (g : ι → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    fedNpgAveragedUpdate H g θ δ = fedNpgSummedUpdate H g θ δ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fedNpgAveragedUpdate_def, fedNpgSummedUpdate_def, npgUpdate_def]
  set N : ℝ := (Fintype.card ι : ℝ)
  set Hsum := ∑ i : ι, H i
  set gsum := ∑ i : ι, g i
  have := hHsum.isUnit.invertible
  have hinv : (N⁻¹ • Hsum)⁻¹ = N • Hsum⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hN, one_smul,
      Matrix.inv_mul_of_invertible]
  have hdir : matVec (N⁻¹ • Hsum)⁻¹ (N⁻¹ • gsum) = matVec Hsum⁻¹ gsum := by
    rw [hinv, smul_matVec, matVec_smul, smul_smul, mul_inv_cancel₀ hN, one_smul]
  have hquad : ⟪N⁻¹ • gsum, matVec Hsum⁻¹ gsum⟫ =
      N⁻¹ * ⟪gsum, matVec Hsum⁻¹ gsum⟫ := by
    rw [inner_smul_left, RCLike.conj_to_real]
  rw [hdir, hquad]
  congr 2
  field_simp [hN]

/-- Per-agent uplink scalar count in standard FedNPG (transmitting `H_i ∈ ℝ^{d×d}` and
`g_i ∈ ℝ^d`). -/
def fedNpgUplinkScalars (d : ℕ) : ℕ := d ^ 2 + d

theorem fedNpgUplinkScalars_def (d : ℕ) : fedNpgUplinkScalars d = d ^ 2 + d := by rfl

/-- Per-agent uplink scalar count in FedNPG-ADMM (transmitting `y_i ∈ ℝ^d` and `g_i ∈ ℝ^d`). -/
def fedNpgAdmmUplinkScalars (d : ℕ) : ℕ := 2 * d

theorem fedNpgAdmmUplinkScalars_def (d : ℕ) : fedNpgAdmmUplinkScalars d = 2 * d := by rfl

/-- FedNPG-ADMM never transmits more scalars per round than standard FedNPG (`2d ≤ d^2 + d`). -/
theorem fedNpgAdmmUplinkScalars_le (d : ℕ) :
    fedNpgAdmmUplinkScalars d ≤ fedNpgUplinkScalars d := by
  rw [fedNpgAdmmUplinkScalars_def, fedNpgUplinkScalars_def]
  nlinarith

/-- For `d ≥ 2`, FedNPG-ADMM strictly reduces per-round uplink communication (`2d < d^2 + d`). -/
theorem fedNpgAdmmUplinkScalars_lt {d : ℕ} (hd : 2 ≤ d) :
    fedNpgAdmmUplinkScalars d < fedNpgUplinkScalars d := by
  rw [fedNpgAdmmUplinkScalars_def, fedNpgUplinkScalars_def]
  nlinarith

end TrustRegionNpg

end Papers.arxiv_2310_19807
