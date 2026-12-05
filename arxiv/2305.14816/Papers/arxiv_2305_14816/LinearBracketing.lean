module

public import PaperLib.Statistics.Nonparametric.BracketedMLE
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2305_14816.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Linear Reward Bracketing Bound

Bracketing number bounds for the linear reward class under the Bradley–Terry–Luce (`Real.sigmoid`)
preference model (`arXiv:2305.14816v2`, *Provable Offline Preference-Based Reinforcement Learning*).

## Main declarations

- `Papers.arxiv_2305_14816.linearRewardClass`: linear trajectory reward class
  `{r | ∃ θ, ‖θ‖ ≤ B ∧ ∀ τ, r τ = ⟪φ τ, θ⟫_ℝ}`, with `linearRewardClass_def` and
  `mem_linearRewardClass_iff`.
- `Papers.arxiv_2305_14816.abs_sigmoid_diff_le_exp_sub`: preference sensitivity bound
  `|σ(r τ₁ - r τ₀) - σ(r' τ₁ - r' τ₀)| ≤ exp (2 * M) - 1` when `‖r - r'‖_∞ ≤ M`.
- `Papers.arxiv_2305_14816.abs_sigmoid_linear_sub_le`: `ε / 4` preference perturbation bound
  under parameter proximity `‖θ - θ'‖ ≤ ε / (10 * R)` for `0 < ε ≤ 1`.
- `Papers.arxiv_2305_14816.condBracketingNumber_linear_le`: finiteness and explicit cardinality
  bound `condBracketingNumber ≤ (1 + 20 * B * R / ε) ^ d`.
- `Papers.arxiv_2305_14816.prop_bracket_linear`: logarithmic bracketing bound
  `log N ≤ d * log (1 + 20 * B * R / ε)`.
- `Papers.arxiv_2305_14816.prop_bracket_linear_asymptotic`: asymptotic bound
  `log N ≤ 2 * d * log (B * R / ε)` when `21 ≤ B * R / ε`.
- `Papers.arxiv_2305_14816.prop_bracket_linear_unoffset_boundary_witness`: lower-bound witness
  at `B = R = ε = d = 1` with `N ≥ 2` and `log (B * R / ε) = 0`.

## Source correspondence

Corresponds to `preliminary.tex` (`\label{prop:bracket-linear}`,
lines 89–96) and `appendix_bracket.tex`
(`\label{proof:prop-bracket-linear}`, lines 3–58) of `arXiv:2305.14816v2`.

## Formalization notes

In `appendix_bracket.tex` (line 56), the proof uses Euclidean ball covering radius
`(2 * log 2 / R) * ε`, for which `exp (2 * R * ε₁) - 1 = 16 ^ ε - 1` exceeds `ε / 4` (for
instance at `ε = 1`). Using covering radius `ε / (10 * R)` ensures
`2 * R * (ε / (10 * R)) = ε / 5 ≤ log (1 + ε / 4)` for all `0 < ε ≤ 1`, yielding the explicit
non-asymptotic bound `log N ≤ d * log (1 + 20 * B * R / ε)` (`prop_bracket_linear`) and the
`O(d * log (B * R / ε))` bound `log N ≤ 2 * d * log (B * R / ε)` for `21 ≤ B * R / ε`
(`prop_bracket_linear_asymptotic`). At `B = R = ε = 1`,
`prop_bracket_linear_unoffset_boundary_witness` shows `N ≥ 2` while `log (B * R / ε) = 0`,
explaining the offset or large-ratio requirement.
-/

public section

noncomputable section

open Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Linear Reward Class and Sigmoid Sensitivity Bounds -/

section LinearReward

/-- Linear trajectory reward class `{r | ∃ θ, ‖θ‖ ≤ B ∧ ∀ τ, r τ = inner ℝ (φ τ) θ}`
parameterized by feature map `φ : Traj S A H → EuclideanSpace ℝ (Fin d)` and `ℓ₂`-radius `B`. -/
def linearRewardClass {S : Type u} {A : Type v} {H d : ℕ}
    (φ : Traj S A H → EuclideanSpace ℝ (Fin d)) (B : ℝ) : Set (Traj S A H → ℝ) :=
  {r | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ B ∧ ∀ τ, r τ = inner ℝ (φ τ) θ}

/-- Definitional unfolding of `linearRewardClass`. -/
lemma linearRewardClass_def {S : Type u} {A : Type v} {H d : ℕ}
    (φ : Traj S A H → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    linearRewardClass φ B =
      {r | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ B ∧ ∀ τ, r τ = inner ℝ (φ τ) θ} := by
  rw [linearRewardClass]

/-- Membership characterization for `linearRewardClass`. -/
@[simp] lemma mem_linearRewardClass_iff {S : Type u} {A : Type v} {H d : ℕ}
    (φ : Traj S A H → EuclideanSpace ℝ (Fin d)) (B : ℝ) (r : Traj S A H → ℝ) :
    r ∈ linearRewardClass φ B ↔
      ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ B ∧ ∀ τ, r τ = inner ℝ (φ τ) θ := Iff.rfl

private lemma sigmoid_sub_eq_exp_div (a b : ℝ) :
    Real.sigmoid (a - b) = Real.exp a / (Real.exp b + Real.exp a) := by
  rw [Real.sigmoid_def]
  have hden1 : 0 < 1 + Real.exp (-(a - b)) := by positivity
  have hden2 : 0 < Real.exp b + Real.exp a := by positivity
  rw [inv_eq_one_div, div_eq_div_iff hden1.ne' hden2.ne']
  calc
    1 * (Real.exp b + Real.exp a)
        = Real.exp (b - a) * Real.exp a + Real.exp a := by
          rw [← Real.exp_add, sub_add_cancel, one_mul]
    _ = Real.exp a * (1 + Real.exp (-(a - b))) := by
          rw [neg_sub]; ring

private lemma exp_sub_exp_neg_le_exp_two_mul_sub_one {M : ℝ} (hM : 0 ≤ M) :
    Real.exp M - Real.exp (-M) ≤ Real.exp (2 * M) - 1 := by
  have hexp2_ge : 1 ≤ Real.exp (2 * M) := Real.one_le_exp (by linarith)
  have hneg_le : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hfac : Real.exp M - Real.exp (-M) = Real.exp (-M) * (Real.exp (2 * M) - 1) := by
    rw [mul_sub_one, ← Real.exp_add]
    ring_nf
  rw [hfac]
  calc
    Real.exp (-M) * (Real.exp (2 * M) - 1)
        ≤ 1 * (Real.exp (2 * M) - 1) :=
          mul_le_mul_of_nonneg_right hneg_le (sub_nonneg.mpr hexp2_ge)
    _ = Real.exp (2 * M) - 1 := one_mul _

/-- Pointwise Bradley–Terry–Luce preference difference bound from uniform reward error: if
`|r τ - r' τ| ≤ M` for all `τ` (`0 ≤ M`), then
`|σ(r τ₁ - r τ₀) - σ(r' τ₁ - r' τ₀)| ≤ exp (2 * M) - 1`. -/
theorem abs_sigmoid_diff_le_exp_sub {S : Type u} {A : Type v} {H : ℕ}
    {r r' : Traj S A H → ℝ} {M : ℝ} (hM : 0 ≤ M) (hdiff : ∀ τ, |r τ - r' τ| ≤ M)
    (τ₀ τ₁ : Traj S A H) :
    |Real.sigmoid (r τ₁ - r τ₀) - Real.sigmoid (r' τ₁ - r' τ₀)| ≤ Real.exp (2 * M) - 1 := by
  wlog hden : Real.exp (r τ₀) + Real.exp (r τ₁) ≤
      Real.exp (r' τ₀) + Real.exp (r' τ₁) generalizing r r'
  · rw [abs_sub_comm]
    exact this (fun τ ↦ by rw [abs_sub_comm]; exact hdiff τ) (le_of_not_ge hden)
  have h0_lo : -M ≤ r τ₀ - r' τ₀ := (abs_le.mp (hdiff τ₀)).1
  rcases abs_le.mp (hdiff τ₁) with ⟨h1_lo, h1_hi⟩
  have he0_hi : Real.exp (r' τ₀) ≤ Real.exp M * Real.exp (r τ₀) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have he1_hi : Real.exp (r' τ₁) ≤ Real.exp M * Real.exp (r τ₁) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have he1_lo : Real.exp (-M) * Real.exp (r τ₁) ≤ Real.exp (r' τ₁) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  set D : ℝ := Real.exp (r τ₀) + Real.exp (r τ₁)
  set D' : ℝ := Real.exp (r' τ₀) + Real.exp (r' τ₁)
  have hD_pos : 0 < D := by positivity
  have hD'_pos : 0 < D' := by positivity
  have hD'_le : D' ≤ Real.exp M * D := by
    dsimp [D, D']
    linarith
  have hsig :
      Real.sigmoid (r τ₁ - r τ₀) - Real.sigmoid (r' τ₁ - r' τ₀) =
        (Real.exp (r τ₁) * D' - Real.exp (r' τ₁) * D) / (D * D') := by
    rw [sigmoid_sub_eq_exp_div, sigmoid_sub_eq_exp_div]
    change Real.exp (r τ₁) / D - Real.exp (r' τ₁) / D' = _
    rw [div_sub_div _ _ hD_pos.ne' hD'_pos.ne']
    ring
  have hnum_abs :
      |Real.exp (r τ₁) * D' - Real.exp (r' τ₁) * D| ≤
        (Real.exp M - Real.exp (-M)) * Real.exp (r τ₁) * D := by
    have hupper :
        Real.exp (r τ₁) * D' - Real.exp (r' τ₁) * D ≤
          (Real.exp M - Real.exp (-M)) * Real.exp (r τ₁) * D := by
      have hA : Real.exp (r τ₁) * D' ≤ Real.exp (r τ₁) * (Real.exp M * D) :=
        mul_le_mul_of_nonneg_left hD'_le (Real.exp_pos _).le
      have hB : Real.exp (-M) * Real.exp (r τ₁) * D ≤ Real.exp (r' τ₁) * D :=
        mul_le_mul_of_nonneg_right he1_lo hD_pos.le
      linarith
    have hlower :
        Real.exp (r' τ₁) * D - Real.exp (r τ₁) * D' ≤
          (Real.exp M - Real.exp (-M)) * Real.exp (r τ₁) * D := by
      have hA : Real.exp (r' τ₁) * D ≤ (Real.exp M * Real.exp (r τ₁)) * D :=
        mul_le_mul_of_nonneg_right he1_hi hD_pos.le
      have hB : Real.exp (r τ₁) * D ≤ Real.exp (r τ₁) * D' :=
        mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
      have hneg_le : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hC : Real.exp (-M) * Real.exp (r τ₁) * D ≤ Real.exp (r τ₁) * D := by
        have hp : 0 ≤ Real.exp (r τ₁) * D := mul_nonneg (Real.exp_pos _).le hD_pos.le
        calc
          Real.exp (-M) * Real.exp (r τ₁) * D
              = Real.exp (-M) * (Real.exp (r τ₁) * D) := by ring
          _ ≤ 1 * (Real.exp (r τ₁) * D) := mul_le_mul_of_nonneg_right hneg_le hp
          _ = Real.exp (r τ₁) * D := one_mul _
      linarith
    exact abs_le.mpr ⟨by linarith, hupper⟩
  have hdiff_nonneg : 0 ≤ Real.exp M - Real.exp (-M) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hratio_le : Real.exp (r τ₁) / D' ≤ 1 := by
    rw [div_le_one hD'_pos]
    have he1_le_D : Real.exp (r τ₁) ≤ D := by
      dsimp [D]
      linarith [Real.exp_pos (r τ₀)]
    exact he1_le_D.trans hden
  rw [hsig, abs_div, abs_of_pos (mul_pos hD_pos hD'_pos)]
  calc
    |Real.exp (r τ₁) * D' - Real.exp (r' τ₁) * D| / (D * D')
        ≤ ((Real.exp M - Real.exp (-M)) * Real.exp (r τ₁) * D) / (D * D') :=
          div_le_div_of_nonneg_right hnum_abs (mul_pos hD_pos hD'_pos).le
    _ = (Real.exp M - Real.exp (-M)) * (Real.exp (r τ₁) / D') := by
          field_simp [hD_pos.ne', hD'_pos.ne']
    _ ≤ (Real.exp M - Real.exp (-M)) * 1 :=
          mul_le_mul_of_nonneg_left hratio_le hdiff_nonneg
    _ ≤ Real.exp (2 * M) - 1 := by
          rw [mul_one]
          exact exp_sub_exp_neg_le_exp_two_mul_sub_one hM

private lemma exp_div_five_le_one_add_div_four {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (ε / 5) ≤ 1 + ε / 4 := by
  have hexp_neg : 1 - ε / 5 ≤ Real.exp (-(ε / 5)) := by
    linarith [Real.add_one_le_exp (-(ε / 5))]
  have hpos1 : 0 < 1 - ε / 5 := by linarith
  have hrecip : Real.exp (ε / 5) ≤ (1 - ε / 5)⁻¹ := by
    rw [← inv_inv (Real.exp (ε / 5)), ← Real.exp_neg]
    exact (inv_anti₀ hpos1 hexp_neg)
  have hquad : 1 ≤ (1 + ε / 4) * (1 - ε / 5) := by
    have hprod : 0 ≤ ε * (1 - ε) := mul_nonneg hε (sub_nonneg.mpr hε1)
    nlinarith
  have hrat : (1 - ε / 5)⁻¹ ≤ 1 + ε / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos1]
    exact hquad
  exact hrecip.trans hrat

/-- Preference-model `L^∞` perturbation bound for linear rewards: if `‖φ τ‖ ≤ R` (`0 < R`),
`0 < ε ≤ 1`, and `‖θ - θ'‖ ≤ ε / (10 * R)`, then for all trajectory pairs `(τ₀, τ₁)`,
`|σ(⟪φ τ₁, θ⟫_ℝ - ⟪φ τ₀, θ⟫_ℝ) - σ(⟪φ τ₁, θ'⟫_ℝ - ⟪φ τ₀, θ'⟫_ℝ)| ≤ ε / 4`. -/
theorem abs_sigmoid_linear_sub_le {S : Type u} {A : Type v} {H d : ℕ}
    {φ : Traj S A H → EuclideanSpace ℝ (Fin d)} {R ε : ℝ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hφ : ∀ τ, ‖φ τ‖ ≤ R) (hR : 0 < R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : ‖θ - θ'‖ ≤ ε / (10 * R))
    (τ₀ τ₁ : Traj S A H) :
    |Real.sigmoid (⟪φ τ₁, θ⟫_ℝ - ⟪φ τ₀, θ⟫_ℝ) -
        Real.sigmoid (⟪φ τ₁, θ'⟫_ℝ - ⟪φ τ₀, θ'⟫_ℝ)| ≤ ε / 4 := by
  have hr_diff : ∀ τ, |⟪φ τ, θ⟫_ℝ - ⟪φ τ, θ'⟫_ℝ| ≤ ε / 10 := fun τ ↦ by
    rw [← inner_sub_right]
    calc
      |⟪φ τ, θ - θ'⟫_ℝ| ≤ ‖φ τ‖ * ‖θ - θ'‖ := abs_real_inner_le_norm _ _
      _ ≤ R * (ε / (10 * R)) :=
          mul_le_mul (hφ τ) hθ (norm_nonneg _) hR.le
      _ = ε / 10 := by field_simp [hR.ne']
  have hlog : ε / 5 ≤ Real.log (1 + ε / 4) := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < 1 + ε / 4)]
    exact exp_div_five_le_one_add_div_four hε.le hε1
  have hbound := abs_sigmoid_diff_le_exp_sub (r := fun τ ↦ ⟪φ τ, θ⟫_ℝ)
    (r' := fun τ ↦ ⟪φ τ, θ'⟫_ℝ) (by positivity : 0 ≤ ε / 10) hr_diff τ₀ τ₁
  have hexp_le : Real.exp (2 * (ε / 10)) ≤ 1 + ε / 4 := by
    have h2 : 2 * (ε / 10) = ε / 5 := by ring
    rw [h2]
    exact (Real.le_log_iff_exp_le (by linarith : 0 < 1 + ε / 4)).mp hlog
  linarith

end LinearReward

/-! ### 2. Bracketing Number Bounds for Linear Rewards -/

section BracketingBound

/-- Finiteness and explicit covering-number bound on the conditional `L^1`-`ε`-bracketing number
of the BTL preference class induced by any subset `𝒢r ⊆ linearRewardClass φ B`. -/
theorem condBracketingNumber_linear_le {S : Type u} {A : Type v} {H d : ℕ}
    {φ : Traj S A H → EuclideanSpace ℝ (Fin d)} {R B ε : ℝ}
    {𝒢r : Set (Traj S A H → ℝ)} (hφ : ∀ τ, ‖φ τ‖ ≤ R) (hR : 0 < R) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h𝒢r : 𝒢r ⊆ linearRewardClass φ B) :
    condBracketingNumber (prefClass Real.sigmoid
        (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) 𝒢r) ε ≠ ⊤ ∧
      ((condBracketingNumber (prefClass Real.sigmoid
        (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) 𝒢r) ε).toNat :
        ℝ) ≤ (1 + 20 * B * R / ε) ^ d := by
  classical
  let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  let η : ℝ≥0 := ⟨ε / (10 * R), by positivity⟩
  let r₀ : ℝ≥0 := ⟨B, hB.le⟩
  have hη_ne : η ≠ 0 := by
    change (⟨ε / (10 * R), _⟩ : ℝ≥0) ≠ 0
    exact ne_of_gt (Subtype.mk_lt_mk.mpr (by positivity))
  obtain ⟨N, _, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := EuclideanSpace ℝ (Fin d)) (A := closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)
      (x := 0) (r := r₀) hη_ne Subset.rfl
  let mkPref : EuclideanSpace ℝ (Fin d) → (Traj S A H × Traj S A H) → ℝ :=
    fun θ q ↦ Real.sigmoid (⟪φ q.2, θ⟫_ℝ - ⟪φ q.1, θ⟫_ℝ)
  let F₀ : Finset ((Traj S A H × Traj S A H) → ℝ) := N.image mkPref
  have hcov :
      ∀ p ∈ prefClass Real.sigmoid hΦ 𝒢r,
        ∃ f ∈ F₀, ∀ q, |(p q true).toReal - f q| ≤ ε / 4 := by
    intro p hp
    rw [mem_prefClass_iff] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨θ, hθ_norm, hr_eq⟩ := h𝒢r hr
    have hθ_ball : θ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ := by
      rw [mem_closedBall_zero_iff]
      exact hθ_norm
    obtain ⟨θ', hθ'N, hdist⟩ := hN_cov hθ_ball
    refine ⟨mkPref θ', Finset.mem_image_of_mem mkPref hθ'N, fun q ↦ ?_⟩
    have hθ_dist : ‖θ - θ'‖ ≤ ε / (10 * R) := by
      have hed : edist θ θ' ≤ (η : ℝ≥0∞) := hdist
      rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist,
        dist_eq_norm] at hed
      exact hed
    have hp_val :
        (prefPairPMF Real.sigmoid hΦ r q true).toReal =
          Real.sigmoid (⟪φ q.2, θ⟫_ℝ - ⟪φ q.1, θ⟫_ℝ) := by
      rw [prefPairPMF_apply, prefPMF_true_toReal, hr_eq q.2, hr_eq q.1]
    rw [hp_val]
    exact abs_sigmoid_linear_sub_le hφ hR hε hε1 hθ_dist q.1 q.2
  have hcb_le :
      condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) ε ≤ F₀.card :=
    condBracketingNumber_bool_le_of_linfCover _ hε.le F₀ hcov
  have hne_top :
      condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) ε ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top F₀.card) hcb_le
  refine ⟨hne_top, ?_⟩
  have htoNat :
      (condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) ε).toNat ≤
        F₀.card := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_top]
    exact hcb_le
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
      Fintype.card_fin]
  have hratio : (1 + 2 * (r₀ : ℝ) / (η : ℝ)) = 1 + 20 * B * R / ε := by
    change 1 + 2 * B / (ε / (10 * R)) = 1 + 20 * B * R / ε
    field_simp [hR.ne', hε.ne']
    ring
  calc
    ((condBracketingNumber (prefClass Real.sigmoid hΦ 𝒢r) ε).toNat : ℝ)
        ≤ (F₀.card : ℝ) := Nat.cast_le.mpr htoNat
    _ ≤ (N.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    _ ≤ (1 + 2 * (r₀ : ℝ) / (η : ℝ)) ^
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hN_card
    _ = (1 + 20 * B * R / ε) ^ d := by rw [hratio, hdim]

/-- Non-asymptotic logarithmic bracketing bound for linear BTL preferences with explicit offset:
`log (condBracketingNumber (prefClass Real.sigmoid 𝒢r) ε).toNat ≤ d * log (1 + 20 * B * R / ε)`.
-/
theorem prop_bracket_linear {S : Type u} {A : Type v} {H d : ℕ}
    {φ : Traj S A H → EuclideanSpace ℝ (Fin d)} {R B ε : ℝ}
    {𝒢r : Set (Traj S A H → ℝ)} (hφ : ∀ τ, ‖φ τ‖ ≤ R) (hR : 0 < R) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h𝒢r : 𝒢r ⊆ linearRewardClass φ B) :
    Real.log ((condBracketingNumber (prefClass Real.sigmoid
        (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) 𝒢r) ε).toNat :
        ℝ) ≤
      (d : ℝ) * Real.log (1 + 20 * B * R / ε) := by
  have hbound := (condBracketingNumber_linear_le hφ hR hB hε hε1 h𝒢r).2
  set n : ℕ := (condBracketingNumber (prefClass Real.sigmoid
    (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) 𝒢r) ε).toNat
  have hbase_gt : 1 < 1 + 20 * B * R / ε := by
    have hpos : 0 < 20 * B * R / ε := by positivity
    linarith
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hbase_gt.le)
  · calc
      Real.log (n : ℝ) ≤ Real.log ((1 + 20 * B * R / ε) ^ d) :=
        Real.log_le_log (Nat.cast_pos.mpr hn_pos) hbound
      _ = (d : ℝ) * Real.log (1 + 20 * B * R / ε) := Real.log_pow _ _

/-- Large-ratio `O(d * log (B * R / ε))` bracketing bound for linear BTL preferences: when
`21 ≤ B * R / ε`, `1 + 20 * B * R / ε ≤ (B * R / ε) ^ 2`, giving
`log (condBracketingNumber (prefClass Real.sigmoid 𝒢r) ε).toNat ≤ 2 * d * log (B * R / ε)`. -/
theorem prop_bracket_linear_asymptotic {S : Type u} {A : Type v} {H d : ℕ}
    {φ : Traj S A H → EuclideanSpace ℝ (Fin d)} {R B ε : ℝ}
    {𝒢r : Set (Traj S A H → ℝ)} (hφ : ∀ τ, ‖φ τ‖ ≤ R) (hR : 0 < R) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h𝒢r : 𝒢r ⊆ linearRewardClass φ B)
    (hbig : 21 ≤ B * R / ε) :
    Real.log ((condBracketingNumber (prefClass Real.sigmoid
        (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) 𝒢r) ε).toNat :
        ℝ) ≤
      2 * (d : ℝ) * Real.log (B * R / ε) := by
  have hbase := prop_bracket_linear hφ hR hB hε hε1 h𝒢r
  have hpos_arg : 0 < 1 + 20 * B * R / ε := by positivity
  have hsq : 1 + 20 * B * R / ε ≤ (B * R / ε) ^ 2 := by
    have hmul : 20 * (B * R / ε) = 20 * B * R / ε := by ring
    nlinarith
  have hlog_le : Real.log (1 + 20 * B * R / ε) ≤ 2 * Real.log (B * R / ε) := by
    calc
      Real.log (1 + 20 * B * R / ε)
          ≤ Real.log ((B * R / ε) ^ 2) := Real.log_le_log hpos_arg hsq
      _ = ((2 : ℕ) : ℝ) * Real.log (B * R / ε) := Real.log_pow _ 2
      _ = 2 * Real.log (B * R / ε) := by norm_num
  have hd_le :
      (d : ℝ) * Real.log (1 + 20 * B * R / ε) ≤
        (d : ℝ) * (2 * Real.log (B * R / ε)) :=
    mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg d)
  linarith

private lemma three_fourths_lt_sigmoid_two : (3 / 4 : ℝ) < Real.sigmoid 2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hexp_neg2 : Real.exp (-2) < 1 / 3 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  rw [Real.sigmoid_def, inv_eq_one_div, lt_div_iff₀ (by positivity)]
  linarith

private lemma not_cover_both_two {X : Type*} (x₀ : X)
    {b : (X → Bool → ℝ) × (X → Bool → ℝ)} (hb : IsL1CondBracket 1 b.1 b.2)
    {p₀ p₁ : X → PMF Bool}
    (hp₀_true : (p₀ x₀ true).toReal < 1 / 4)
    (hp₀_false : (3 / 4 : ℝ) < (p₀ x₀ false).toReal)
    (hp₁_true : (3 / 4 : ℝ) < (p₁ x₀ true).toReal)
    (hp₁_false : (p₁ x₀ false).toReal < 1 / 4)
    (h0 : ∀ x y, b.1 x y ≤ (p₀ x y).toReal ∧ (p₀ x y).toReal ≤ b.2 x y)
    (h1 : ∀ x y, b.1 x y ≤ (p₁ x y).toReal ∧ (p₁ x y).toReal ≤ b.2 x y) :
    False := by
  have ht_lo : b.1 x₀ true < 1 / 4 := (h0 x₀ true).1.trans_lt hp₀_true
  have ht_hi : 3 / 4 < b.2 x₀ true := hp₁_true.trans_le (h1 x₀ true).2
  have hf_lo : b.1 x₀ false < 1 / 4 := (h1 x₀ false).1.trans_lt hp₁_false
  have hf_hi : 3 / 4 < b.2 x₀ false := hp₀_false.trans_le (h0 x₀ false).2
  have hwidth := ((isL1CondBracket_iff 1 b.1 b.2).mp hb).2 x₀
  simp only [Fintype.sum_bool] at hwidth
  linarith

/-- Boundary witness showing that at `B = R = ε = d = 1` on `S = Fin 2`, `A = Fin 1`, `H = 1`,
there is a unit-bounded featurization `φ` whose `1`-bracketing number is at least `2`
(`0 < log N`), whereas `log (B * R / ε) = 0`. -/
theorem prop_bracket_linear_unoffset_boundary_witness :
    ∃ φ : Traj (Fin 2) (Fin 1) 1 → EuclideanSpace ℝ (Fin 1),
      (∀ τ, ‖φ τ‖ ≤ (1 : ℝ)) ∧
        condBracketingNumber (prefClass Real.sigmoid
          (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
          (linearRewardClass φ 1)) 1 ≠ ⊤ ∧
        (2 : ℕ∞) ≤ condBracketingNumber (prefClass Real.sigmoid
          (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
          (linearRewardClass φ 1)) 1 ∧
        (0 : ℝ) < Real.log ((condBracketingNumber (prefClass Real.sigmoid
          (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
          (linearRewardClass φ 1)) 1).toNat : ℝ) ∧
        Real.log ((1 : ℝ) * 1 / 1) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  let φ : Traj (Fin 2) (Fin 1) 1 → EuclideanSpace ℝ (Fin 1) :=
    fun τ ↦ if (τ 0).1 = 0 then -e₀ else e₀
  have hφ : ∀ τ, ‖φ τ‖ ≤ 1 := fun τ ↦ by
    dsimp [φ]
    split_ifs <;> simp [he₀_norm]
  have hlin := condBracketingNumber_linear_le hφ zero_lt_one zero_lt_one zero_lt_one le_rfl
    Subset.rfl
  let rPos : Traj (Fin 2) (Fin 1) 1 → ℝ := fun τ ↦ ⟪φ τ, e₀⟫_ℝ
  let rNeg : Traj (Fin 2) (Fin 1) 1 → ℝ := fun τ ↦ ⟪φ τ, -e₀⟫_ℝ
  have hrPos_mem : rPos ∈ linearRewardClass φ 1 :=
    (mem_linearRewardClass_iff _ _ _).mpr ⟨e₀, he₀_norm.le, fun _ ↦ rfl⟩
  have hrNeg_mem : rNeg ∈ linearRewardClass φ 1 :=
    (mem_linearRewardClass_iff _ _ _).mpr ⟨-e₀, by simp [he₀_norm], fun _ ↦ rfl⟩
  let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  let pPos := prefPairPMF Real.sigmoid hΦ rPos
  let pNeg := prefPairPMF Real.sigmoid hΦ rNeg
  have hpPos_mem : pPos ∈ prefClass Real.sigmoid hΦ (linearRewardClass φ 1) :=
    (mem_prefClass_iff _ _ _ _).mpr ⟨rPos, hrPos_mem, rfl⟩
  have hpNeg_mem : pNeg ∈ prefClass Real.sigmoid hΦ (linearRewardClass φ 1) :=
    (mem_prefClass_iff _ _ _ _).mpr ⟨rNeg, hrNeg_mem, rfl⟩
  let τ₀ : Traj (Fin 2) (Fin 1) 1 := fun _ ↦ (0, 0)
  let τ₁ : Traj (Fin 2) (Fin 1) 1 := fun _ ↦ (1, 0)
  have hφ₀ : φ τ₀ = -e₀ := by simp [φ, τ₀]
  have hφ₁ : φ τ₁ = e₀ := by simp [φ, τ₁]
  have hrPos_diff : rPos τ₁ - rPos τ₀ = 2 := by
    dsimp [rPos]
    rw [hφ₁, hφ₀, inner_neg_left, he₀_inner]
    norm_num
  have hrNeg_diff : rNeg τ₁ - rNeg τ₀ = -2 := by
    dsimp [rNeg]
    rw [hφ₁, hφ₀, inner_neg_left, inner_neg_right, he₀_inner]
    norm_num
  have hsig_gt : (3 / 4 : ℝ) < Real.sigmoid 2 := three_fourths_lt_sigmoid_two
  have hsig_lt : Real.sigmoid (-2) < 1 / 4 := by
    rw [Real.sigmoid_neg]
    linarith
  have hpPos_true : (3 / 4 : ℝ) < (pPos (τ₀, τ₁) true).toReal := by
    simpa [pPos, hrPos_diff] using hsig_gt
  have hpPos_false : (pPos (τ₀, τ₁) false).toReal < 1 / 4 := by
    simpa [pPos, hrPos_diff] using show 1 - Real.sigmoid 2 < 1 / 4 by linarith
  have hpNeg_true : (pNeg (τ₀, τ₁) true).toReal < 1 / 4 := by
    simpa [pNeg, hrNeg_diff] using hsig_lt
  have hpNeg_false : (3 / 4 : ℝ) < (pNeg (τ₀, τ₁) false).toReal := by
    simpa [pNeg, hrNeg_diff] using show 1 - Real.sigmoid (-2) > 3 / 4 by linarith
  have hge2 :
      (2 : ℕ∞) ≤ condBracketingNumber
        (prefClass Real.sigmoid hΦ (linearRewardClass φ 1)) 1 := by
    rw [condBracketingNumber_def]
    refine le_iInf fun F ↦ le_iInf fun hcov ↦ Nat.cast_le.mpr ?_
    have hcov' := (isCondBracketingCover_iff _ _ _).mp hcov
    obtain ⟨b₀, hb₀, hb₀_cov⟩ := hcov'.2 pNeg hpNeg_mem
    obtain ⟨b₁, hb₁, hb₁_cov⟩ := hcov'.2 pPos hpPos_mem
    have hne : b₀ ≠ b₁ := by
      intro heq
      subst heq
      exact not_cover_both_two (τ₀, τ₁) (hcov'.1 b₀ hb₀)
        hpNeg_true hpNeg_false hpPos_true hpPos_false hb₀_cov hb₁_cov
    exact Finset.one_lt_card.mpr ⟨b₀, hb₀, b₁, hb₁, hne⟩
  have htoNat_ge2 :
      2 ≤ (condBracketingNumber
        (prefClass Real.sigmoid hΦ (linearRewardClass φ 1)) 1).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hlin.1]
    exact hge2
  have hlog_pos :
      0 < Real.log ((condBracketingNumber
        (prefClass Real.sigmoid hΦ (linearRewardClass φ 1)) 1).toNat : ℝ) := by
    have h2_le :
        (2 : ℝ) ≤ ((condBracketingNumber
          (prefClass Real.sigmoid hΦ (linearRewardClass φ 1)) 1).toNat : ℝ) :=
      Nat.cast_le.mpr htoNat_ge2
    exact (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two h2_le)
  exact ⟨φ, hφ, hlin.1, hge2, hlog_pos, by norm_num⟩

end BracketingBound

end Papers.arxiv_2305_14816

end
end
