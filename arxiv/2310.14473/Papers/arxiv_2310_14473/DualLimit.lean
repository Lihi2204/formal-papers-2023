module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Irreducible
public import Papers.arxiv_2310_14473.Defs

import PaperLib.Analysis.Convex.ConvexSubdifferential1D
import PaperLib.MeasureTheory.Function.ForwardConvexCombination
import PaperLib.Probability.ConvexOrder.IrreducibleCompactness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Forward-Convex Dual Compactness and Lower Semicontinuous Convex Envelope Selection

Local uniform boundedness of gauge-normalized convex dual envelopes `χ_n` on compact exhaustions
of the irreducible component `I = \{x \mid u_\mu(x) < u_\nu(x)\}` and on `ν`-atoms of `\partial I`,
together with the `HasDualApproximantLimits` bundle consumed by forward-convex extraction and
measurable subgradient selection (Section 3, Steps 1–3 of Tongseok Lim, *Optimal exercise decision
of American options under model uncertainty*, `arXiv:2310.14473v2`).

## Main declarations

* `Papers.arxiv_2310_14473.HasDualApproximantLimits`: bundle recording an approximating dual
  sequence `(\phi_n, \psi_n, \theta_n)` with gauge-normalized convex envelopes `\chi_n`, pointwise
  limits `(\phi, \psi, \chi)` on full-measure sets `A_\phi \subseteq I` and `A_\psi`, compact
  exhaustion `(c_k, d_k)` of `I`, and Borel measurable multipliers `\theta_l` satisfying
  `c_l(x, y) \le \phi(x) + \psi(y) + \theta_l(x)(y - x)` everywhere.
* `Papers.arxiv_2310_14473.exists_compact_exhaustion_and_bound_of_isIrreducibleConvexOrder`:
  compact interval exhaustion `(c_k, d_k)` of `I` with uniform local upper bounds on `\chi_n`.
* `Papers.arxiv_2310_14473.exists_bound_at_right_endpoint`,
  `Papers.arxiv_2310_14473.exists_bound_at_left_endpoint`: uniform upper bounds on `\chi_n` at
  finite boundary atoms of `\partial I`.

## Source correspondence

* Section 3 (`arXiv:2310.14473v2`, Proof of Proposition 2.2, Steps 1–3,
  `\eqref{boundconvex}`–`\eqref{duallimit}`):
  `Papers.arxiv_2310_14473.HasDualApproximantLimits`,
  `Papers.arxiv_2310_14473.exists_compact_exhaustion_and_bound_of_isIrreducibleConvexOrder`,
  `Papers.arxiv_2310_14473.exists_bound_at_right_endpoint`,
  `Papers.arxiv_2310_14473.exists_bound_at_left_endpoint`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_14473

/-- Bundle capturing a forward-convex approximating dual sequence `(φₙ, ψₙ, θₙ)` with convex
envelopes `χₙ`, pointwise limits `(φ, ψ, χ)` on full-measure sets `A_φ ⊆ potentialStrictSet μ ν`
and `A_ψ`, compact interval exhaustion `(cI, dI)` of `potentialStrictSet μ ν`, and Borel measurable
multipliers `θ l` satisfying the pointwise dual inequality everywhere. -/
def HasDualApproximantLimits {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (φ ψ : ℝ → EReal) (θ : Fin L → ℝ → ℝ) : Prop :=
  ∃ (φₙ : ℕ → ℝ → ℝ) (ψₙ : ℕ → ℝ → ℝ) (θₙ : ℕ → Fin L → ℝ → ℝ)
    (χₙ : ℕ → ℝ → ℝ) (χ χ_ν : ℝ → ℝ) (A_φ A_ψ : Set ℝ)
    (cI dI MI : ℕ → ℝ) (C : ℝ),
    0 ≤ C ∧
    (∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φₙ n) (ψₙ n) (θₙ n)) ∧
    (∀ n : ℕ, (∫ x, φₙ n x ∂μ) + (∫ y, ψₙ n y ∂ν) ≤
      relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1)) ∧
    (∀ n : ℕ, ConvexOn ℝ Set.univ (χₙ n)) ∧
    (∀ (n : ℕ) (y : ℝ), 0 ≤ χₙ n y) ∧
    (∀ (n : ℕ) (y : ℝ), -φₙ n y ≤ χₙ n y) ∧
    (∀ (n : ℕ) (y : ℝ), χₙ n y ≤ ψₙ n y) ∧
    (∀ n : ℕ, Integrable (χₙ n) μ) ∧
    (∀ n : ℕ, Integrable (χₙ n) ν) ∧
    (∀ n : ℕ, (∫ y, χₙ n y ∂ν) - (∫ x, χₙ n x ∂μ) ≤ C) ∧
    MeasurableSet A_φ ∧ A_φ ⊆ potentialStrictSet μ ν ∧ μ A_φᶜ = 0 ∧
    MeasurableSet A_ψ ∧ ν A_ψᶜ = 0 ∧
    Measurable φ ∧ (∀ x : ℝ, φ x ≠ ⊥) ∧ (∀ x : ℝ, x ∉ A_φ → φ x = ⊤) ∧
    (∀ x ∈ A_φ, φ x ≠ ⊤ ∧ Tendsto (fun n : ℕ ↦ φₙ n x) atTop (𝓝 ((φ x).toReal))) ∧
    Measurable ψ ∧ (∀ y : ℝ, ψ y ≠ ⊥) ∧ (∀ y : ℝ, y ∉ A_ψ → ψ y = ⊤) ∧
    (∀ y ∈ A_ψ, ψ y ≠ ⊤ ∧ Tendsto (fun n : ℕ ↦ ψₙ n y) atTop (𝓝 ((ψ y).toReal))) ∧
    (∀ y ∈ potentialStrictSet μ ν, Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ y))) ∧
    (∀ y ∈ A_ψ, Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ_ν y))) ∧
    (∀ y ∈ A_ψ, 0 ≤ χ_ν y ∧ χ_ν y ≤ (ψ y).toReal) ∧
    (∀ x ∈ A_φ, 0 ≤ χ x ∧ -(χ x) ≤ (φ x).toReal) ∧
    (∀ k : ℕ, cI k ≤ dI k) ∧
    (∀ k : ℕ, Set.Icc (cI k) (dI k) ⊆ potentialStrictSet μ ν) ∧
    (⋃ k : ℕ, Set.Icc (cI k) (dI k)) = potentialStrictSet μ ν ∧
    (∀ k : ℕ, 0 ≤ MI k) ∧
    (∀ (k n : ℕ), ∀ y ∈ Set.Icc (cI k) (dI k), χₙ n y ≤ MI k) ∧
    (∀ l : Fin L, Measurable (θ l)) ∧
    (∀ (l : Fin L) (x y : ℝ),
      ((c l (x, y) : ℝ) : EReal) ≤ φ x + ψ y + ((θ l x * (y - x) : ℝ) : EReal))

/-- Definitional characterization of `HasDualApproximantLimits`. -/
lemma hasDualApproximantLimits_iff {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    {φ ψ : ℝ → EReal} {θ : Fin L → ℝ → ℝ} :
    HasDualApproximantLimits c μ ν φ ψ θ ↔
      ∃ (φₙ : ℕ → ℝ → ℝ) (ψₙ : ℕ → ℝ → ℝ) (θₙ : ℕ → Fin L → ℝ → ℝ)
        (χₙ : ℕ → ℝ → ℝ) (χ χ_ν : ℝ → ℝ) (A_φ A_ψ : Set ℝ)
        (cI dI MI : ℕ → ℝ) (C : ℝ),
        0 ≤ C ∧
        (∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φₙ n) (ψₙ n) (θₙ n)) ∧
        (∀ n : ℕ, (∫ x, φₙ n x ∂μ) + (∫ y, ψₙ n y ∂ν) ≤
          relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1)) ∧
        (∀ n : ℕ, ConvexOn ℝ Set.univ (χₙ n)) ∧
        (∀ (n : ℕ) (y : ℝ), 0 ≤ χₙ n y) ∧
        (∀ (n : ℕ) (y : ℝ), -φₙ n y ≤ χₙ n y) ∧
        (∀ (n : ℕ) (y : ℝ), χₙ n y ≤ ψₙ n y) ∧
        (∀ n : ℕ, Integrable (χₙ n) μ) ∧
        (∀ n : ℕ, Integrable (χₙ n) ν) ∧
        (∀ n : ℕ, (∫ y, χₙ n y ∂ν) - (∫ x, χₙ n x ∂μ) ≤ C) ∧
        MeasurableSet A_φ ∧ A_φ ⊆ potentialStrictSet μ ν ∧ μ A_φᶜ = 0 ∧
        MeasurableSet A_ψ ∧ ν A_ψᶜ = 0 ∧
        Measurable φ ∧ (∀ x : ℝ, φ x ≠ ⊥) ∧ (∀ x : ℝ, x ∉ A_φ → φ x = ⊤) ∧
        (∀ x ∈ A_φ, φ x ≠ ⊤ ∧ Tendsto (fun n : ℕ ↦ φₙ n x) atTop (𝓝 ((φ x).toReal))) ∧
        Measurable ψ ∧ (∀ y : ℝ, ψ y ≠ ⊥) ∧ (∀ y : ℝ, y ∉ A_ψ → ψ y = ⊤) ∧
        (∀ y ∈ A_ψ, ψ y ≠ ⊤ ∧ Tendsto (fun n : ℕ ↦ ψₙ n y) atTop (𝓝 ((ψ y).toReal))) ∧
        (∀ y ∈ potentialStrictSet μ ν, Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ y))) ∧
        (∀ y ∈ A_ψ, Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ_ν y))) ∧
        (∀ y ∈ A_ψ, 0 ≤ χ_ν y ∧ χ_ν y ≤ (ψ y).toReal) ∧
        (∀ x ∈ A_φ, 0 ≤ χ x ∧ -(χ x) ≤ (φ x).toReal) ∧
        (∀ k : ℕ, cI k ≤ dI k) ∧
        (∀ k : ℕ, Set.Icc (cI k) (dI k) ⊆ potentialStrictSet μ ν) ∧
        (⋃ k : ℕ, Set.Icc (cI k) (dI k)) = potentialStrictSet μ ν ∧
        (∀ k : ℕ, 0 ≤ MI k) ∧
        (∀ (k n : ℕ), ∀ y ∈ Set.Icc (cI k) (dI k), χₙ n y ≤ MI k) ∧
        (∀ l : Fin L, Measurable (θ l)) ∧
        (∀ (l : Fin L) (x y : ℝ),
          ((c l (x, y) : ℝ) : EReal) ≤ φ x + ψ y + ((θ l x * (y - x) : ℝ) : EReal)) := by
  rfl

/-! ### 1. Convexity of piecewise truncations and potential-gap hinge bounds -/

private lemma convexOn_ite_le_of_nonneg {f : ℝ → ℝ} {a : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfa : f a = 0) (hnn : ∀ z : ℝ, z ≤ a → 0 ≤ f z) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ if z ≤ a then f z else 0) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  simp only [smul_eq_mul] at hconv
  by_cases hx : x ≤ a <;> by_cases hy : y ≤ a
  · have hw : u * x + v * y ≤ a := by
      calc u * x + v * y ≤ u * a + v * a :=
            add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
        _ = (u + v) * a := by ring
        _ = a := by rw [huv, one_mul]
    simp only [hx, hy, hw, ↓reduceIte]
    exact hconv
  · push Not at hy
    simp only [hx, not_le.mpr hy, ↓reduceIte, mul_zero, add_zero]
    by_cases hw : u * x + v * y ≤ a
    · simp only [hw, ↓reduceIte]
      rcases eq_or_lt_of_le hx with hxa_eq | hxa
      · rw [hxa_eq] at hw ⊢
        have hle : a ≤ u * a + v * y := by
          calc a = (u + v) * a := by rw [huv, one_mul]
            _ = u * a + v * a := by ring
            _ ≤ u * a + v * y := by nlinarith
        have heq : u * a + v * y = a := le_antisymm hw hle
        rw [heq, hfa, mul_zero]
      · let w := u * x + v * y
        let α := (a - w) / (a - x)
        have hden : 0 < a - x := sub_pos.mpr hxa
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hw) hden.le
        have hα_le : α ≤ u := by
          rw [div_le_iff₀ hden]
          have hsub : a - w = u * (a - x) + v * (a - y) := by
            calc a - (u * x + v * y) = (u + v) * a - (u * x + v * y) := by rw [huv, one_mul]
              _ = u * (a - x) + v * (a - y) := by ring
          nlinarith [sub_neg.mpr hy]
        have h1α0 : 0 ≤ 1 - α := by linarith [hα_le, show u ≤ 1 by linarith]
        have hw_comb : α * x + (1 - α) * a = w := by
          dsimp only [α]; field_simp [hden.ne']; ring
        have hcv := hf.2 (Set.mem_univ x) (Set.mem_univ a) hα0 h1α0 (by ring)
        simp only [smul_eq_mul, hfa, mul_zero, add_zero, hw_comb] at hcv
        exact hcv.trans (mul_le_mul_of_nonneg_right hα_le (hnn x hx))
    · simp only [hw, ↓reduceIte]
      exact mul_nonneg hu (hnn x hx)
  · push Not at hx
    simp only [not_le.mpr hx, hy, ↓reduceIte, mul_zero, zero_add]
    by_cases hw : u * x + v * y ≤ a
    · simp only [hw, ↓reduceIte]
      rcases eq_or_lt_of_le hy with hya_eq | hya
      · rw [hya_eq] at hw ⊢
        have hle : a ≤ u * x + v * a := by
          calc a = (u + v) * a := by rw [huv, one_mul]
            _ = u * a + v * a := by ring
            _ ≤ u * x + v * a := by nlinarith
        have heq : u * x + v * a = a := le_antisymm hw hle
        rw [heq, hfa, mul_zero]
      · let w := u * x + v * y
        let β := (a - w) / (a - y)
        have hden : 0 < a - y := sub_pos.mpr hya
        have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hw) hden.le
        have hβ_le : β ≤ v := by
          rw [div_le_iff₀ hden]
          have hsub : a - w = u * (a - x) + v * (a - y) := by
            calc a - (u * x + v * y) = (u + v) * a - (u * x + v * y) := by rw [huv, one_mul]
              _ = u * (a - x) + v * (a - y) := by ring
          nlinarith [sub_neg.mpr hx]
        have h1β0 : 0 ≤ 1 - β := by linarith [hβ_le, show v ≤ 1 by linarith]
        have hw_comb : β * y + (1 - β) * a = w := by
          dsimp only [β]; field_simp [hden.ne']; ring
        have hcv := hf.2 (Set.mem_univ y) (Set.mem_univ a) hβ0 h1β0 (by ring)
        simp only [smul_eq_mul, hfa, mul_zero, add_zero, hw_comb] at hcv
        exact hcv.trans (mul_le_mul_of_nonneg_right hβ_le (hnn y hy))
    · simp only [hw, ↓reduceIte]
      exact mul_nonneg hv (hnn y hy)
  · push Not at hx hy
    have hw : ¬ u * x + v * y ≤ a := by
      push Not
      calc a = (u + v) * a := by rw [huv, one_mul]
        _ = u * a + v * a := by ring
        _ < u * x + v * y := by
            rcases eq_or_lt_of_le hu with rfl | hu_pos
            · simp only [zero_add, zero_mul] at huv ⊢
              rw [huv, one_mul, one_mul]; exact hy
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hu_pos)
                (mul_le_mul_of_nonneg_left hy.le hv)
    simp only [not_le.mpr hx, not_le.mpr hy, hw, ↓reduceIte, mul_zero, add_zero, le_rfl]

private lemma convexOn_ite_ge_of_nonneg {f : ℝ → ℝ} {b : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfb : f b = 0) (hnn : ∀ z : ℝ, b ≤ z → 0 ≤ f z) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ if b ≤ z then f z else 0) := by
  let g : ℝ → ℝ := fun z ↦ f (-z)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := hf.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) hu hv huv
    simp only [smul_eq_mul, g] at h ⊢
    convert h using 2; ring
  have h1 := convexOn_ite_le_of_nonneg hg_conv (a := -b) (by simp [g, hfb])
    (fun z hz ↦ hnn (-z) (by linarith))
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := h1.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) hu hv huv
  simp only [smul_eq_mul, g] at h ⊢
  have hx : (-x ≤ -b) ↔ (b ≤ x) := neg_le_neg_iff
  have hy : (-y ≤ -b) ↔ (b ≤ y) := neg_le_neg_iff
  have hw : (u * -x + v * -y ≤ -b) ↔ (b ≤ u * x + v * y) := by
    constructor <;> intro hle <;> linarith
  simp only [hx, hy, hw] at h
  have hid : -(u * -x + v * -y) = u * x + v * y := by ring
  rw [hid, neg_neg, neg_neg] at h
  convert h using 2

private lemma measurePotential_sub_eq_two_mul_integral_max {μ ν : Measure ℝ}
    (hμν : ConvexOrder μ ν) (t : ℝ) :
    measurePotential ν t - measurePotential μ t =
      2 * ((∫ z, max (z - t) 0 ∂ν) - (∫ x, max (x - t) 0 ∂μ)) := by
  have : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ_id : Integrable (fun x : ℝ ↦ x) μ := hμν.hasFiniteFirstMoment_left.integrable_id
  have hν_id : Integrable (fun z : ℝ ↦ z) ν := hμν.hasFiniteFirstMoment_right.integrable_id
  have h_id : ∀ z : ℝ, |z - t| = 2 * max (z - t) 0 - (z - t) := fun z ↦ by
    rcases le_or_gt t z with htz | hzt
    · rw [abs_of_nonneg (sub_nonneg.mpr htz), max_eq_left (sub_nonneg.mpr htz)]; ring
    · rw [abs_of_neg (sub_neg.mpr hzt), max_eq_right (sub_nonpos.mpr hzt.le)]; ring
  have h_int : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (hξ : Integrable (fun z : ℝ ↦ z) ξ),
      measurePotential ξ t = 2 * (∫ z, max (z - t) 0 ∂ξ) - ((∫ z, z ∂ξ) - t) := by
    intro ξ _ hξ
    have hsub : Integrable (fun z : ℝ ↦ z - t) ξ := hξ.sub (integrable_const t)
    have hmax : Integrable (fun z : ℝ ↦ max (z - t) 0) ξ := hsub.pos_part
    rw [measurePotential_apply]
    simp_rw [h_id]
    rw [integral_sub (hmax.const_mul 2) hsub, integral_const_mul]
    simp [integral_sub hξ (integrable_const t)]
  rw [h_int ν hν_id, h_int μ hμ_id, hμν.integral_id_eq]
  ring

private lemma convexOn_nonneg_zero_le_of_le {f : ℝ → ℝ} {x₀ z y : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hx₀ : f x₀ = 0) (hnn : ∀ w : ℝ, 0 ≤ f w)
    (hx₀z : x₀ ≤ z) (hzy : z ≤ y) : f z ≤ f y := by
  rcases eq_or_lt_of_le hx₀z with rfl | hlt
  · rw [hx₀]; exact hnn y
  · have hxy : 0 < y - x₀ := by linarith
    let t : ℝ := (z - x₀) / (y - x₀)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx₀z) hxy.le
    have ht1 : t ≤ 1 := (div_le_one hxy).mpr (sub_le_sub_right hzy x₀)
    have hz_comb : (1 - t) * x₀ + t * y = z := by
      dsimp only [t]; field_simp [hxy.ne']; ring
    have hcv := hf.2 (Set.mem_univ x₀) (Set.mem_univ y) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, hx₀, mul_zero, zero_add, hz_comb] at hcv
    exact hcv.trans (mul_le_of_le_one_left (hnn y) ht1)

/-- Pointwise upper bound on `f y` for `x₀ < y` in `potentialStrictSet μ ν`, where `f` is convex on
`ℝ`, `f x₀ = 0`, `f ≥ 0`, and `∫ f dν - ∫ f dμ ≤ C`. -/
private lemma exists_bound_of_gt_mem_potentialStrictSet {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) {x₀ y : ℝ}
    (hx₀ : x₀ ∈ potentialStrictSet μ ν) (hy : y ∈ potentialStrictSet μ ν) (hxy : x₀ < y)
    (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → f x₀ = 0 → (∀ z : ℝ, 0 ≤ f z) →
      Integrable f μ → Integrable f ν → (∫ z, f z ∂ν) - (∫ x, f x ∂μ) ≤ C → f y ≤ M := by
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have hμ_id : Integrable id μ := h_irr.convexOrder.hasFiniteFirstMoment_left.integrable_id
  have hν_id : Integrable id ν := h_irr.convexOrder.hasFiniteFirstMoment_right.integrable_id
  have hsub_Icc : Set.Icc x₀ y ⊆ potentialStrictSet μ ν := h_irr.ordConnected.out hx₀ hy
  have hcont_pot : Continuous (fun t : ℝ ↦ measurePotential ν t - measurePotential μ t) :=
    (continuous_measurePotential hν_id).sub (continuous_measurePotential hμ_id)
  obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
    IsCompact.exists_isMinOn isCompact_Icc ⟨x₀, left_mem_Icc.mpr hxy.le⟩ hcont_pot.continuousOn
  have hpot_pos : 0 < measurePotential ν tmin - measurePotential μ tmin :=
    sub_pos.mpr (mem_potentialStrictSet_iff.mp (hsub_Icc htmin_mem))
  let δ : ℝ := (measurePotential ν tmin - measurePotential μ tmin) / 2
  have hδ_pos : 0 < δ := half_pos hpot_pos
  have hhinge_ge : ∀ t ∈ Set.Icc x₀ y,
      δ ≤ (∫ z, max (z - t) 0 ∂ν) - (∫ x, max (x - t) 0 ∂μ) := by
    intro t ht
    have h1 : 2 * δ ≤ measurePotential ν t - measurePotential μ t := by
      have hmin : measurePotential ν tmin - measurePotential μ tmin ≤
          measurePotential ν t - measurePotential μ t := htmin_le ht
      dsimp only [δ]; linarith
    rw [measurePotential_sub_eq_two_mul_integral_max h_irr.convexOrder t] at h1
    linarith
  let M : ℝ := max C 0 * (y - x₀) / δ
  refine ⟨M, div_nonneg (mul_nonneg (le_max_right C 0) (sub_nonneg.mpr hxy.le)) hδ_pos.le,
    fun f hf_conv hfx₀ hf_nn hf_intμ hf_intν hgap ↦ ?_⟩
  rcases eq_or_lt_of_le (hf_nn y) with hfy0 | hfy_pos
  · rw [← hfy0]
    exact div_nonneg (mul_nonneg (le_max_right C 0) (sub_nonneg.mpr hxy.le)) hδ_pos.le
  · have hf_cont : Continuous f := by
      have h := hf_conv.continuousOn_interior
      rwa [interior_univ, continuousOn_univ] at h
    let h : ℕ → ℝ := fun m ↦ (y - x₀) / ((m : ℝ) + 1)
    have hh_pos : ∀ m : ℕ, 0 < h m := fun m ↦ div_pos (sub_pos.mpr hxy) (by positivity)
    let t : ℕ → ℕ → ℝ := fun m j ↦ x₀ + (j : ℝ) * h m
    have ht0 : ∀ m : ℕ, t m 0 = x₀ := fun m ↦ by simp [t]
    have ht_succ : ∀ (m j : ℕ), t m (j + 1) = t m j + h m := fun m j ↦ by
      dsimp only [t]; push_cast; ring
    have ht_end : ∀ m : ℕ, t m (m + 1) = y := fun m ↦ by
      dsimp only [t, h]; push_cast
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    have ht_mono : ∀ m : ℕ, StrictMono (t m) := fun m i j hij ↦ by
      dsimp only [t]
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      linarith [mul_lt_mul_of_pos_right this (hh_pos m)]
    have ht_mem : ∀ (m j : ℕ), j ≤ m + 1 → t m j ∈ Set.Icc x₀ y := fun m j hj ↦ by
      refine ⟨?_, ?_⟩
      · rw [← ht0 m]; exact (ht_mono m).monotone (Nat.zero_le j)
      · rw [← ht_end m]; exact (ht_mono m).monotone hj
    let s : ℕ → ℕ → ℝ := fun m j ↦ (f (t m (j + 1)) - f (t m j)) / h m
    have hs0_nn : ∀ m : ℕ, 0 ≤ s m 0 := fun m ↦ by
      dsimp only [s]; rw [ht0 m, hfx₀, sub_zero]
      exact div_nonneg (hf_nn _) (hh_pos m).le
    have hs_mono_j : ∀ m : ℕ, Monotone (s m) := by
      intro m
      refine monotone_nat_of_le_succ fun j ↦ ?_
      have hsl := hf_conv.slope_mono_adjacent (Set.mem_univ (t m j)) (Set.mem_univ (t m (j + 2)))
        ((ht_mono m) (Nat.lt_succ_self j)) ((ht_mono m) (Nat.lt_succ_self (j + 1)))
      have hd1 : t m (j + 1) - t m j = h m := by rw [ht_succ]; ring
      have hd2 : t m (j + 2) - t m (j + 1) = h m := by rw [ht_succ]; ring
      dsimp only [s]; rw [hd1, hd2] at hsl; exact hsl
    have hsm_ge : ∀ m : ℕ, f y / (y - x₀) ≤ s m m := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · dsimp only [s, h]; rw [ht0 0, ht_end 0, hfx₀, sub_zero]
        simp
      · have h0m : t m 0 < t m m := (ht_mono m) (Nat.pos_of_ne_zero hm0)
        have hmy : t m m < t m (m + 1) := (ht_mono m) (Nat.lt_succ_self m)
        have hsl := hf_conv.slope_mono_adjacent (Set.mem_univ (t m 0))
          (Set.mem_univ (t m (m + 1))) h0m hmy
        rw [ht0 m] at hsl h0m
        rw [ht_end m] at hsl hmy
        have hcross := (div_le_div_iff₀ (sub_pos.mpr h0m) (sub_pos.mpr hmy)).mp hsl
        have h_all : (f y - f x₀) / (y - x₀) ≤ (f y - f (t m m)) / (y - t m m) := by
          rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hmy)]
          nlinarith
        have hd : y - t m m = h m := by rw [← ht_end m, ht_succ]; ring
        rw [hfx₀, sub_zero, hd] at h_all
        dsimp only [s]; rw [ht_end m]; exact h_all
    let α : ℕ → ℕ → ℝ := fun m j ↦ if j = 0 then s m 0 else s m j - s m (j - 1)
    have hα_nn : ∀ (m j : ℕ), 0 ≤ α m j := fun m j ↦ by
      dsimp only [α]; split_ifs with hj
      · exact hs0_nn m
      · exact sub_nonneg.mpr ((hs_mono_j m) (Nat.sub_le j 1))
    have hα_sum : ∀ (m k : ℕ), ∑ j ∈ Finset.range (k + 1), α m j = s m k := by
      intro m k
      induction k with
      | zero => simp [α]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [α]; simp
    let L : ℕ → ℝ → ℝ := fun m z ↦
      ∑ j ∈ Finset.range (m + 1), α m j * max (z - t m j) 0
    have hL_eval_tk : ∀ (m k : ℕ), k ≤ m + 1 → L m (t m k) = f (t m k) := by
      intro m k hk
      induction k with
      | zero =>
        rw [ht0 m, hfx₀]; dsimp only [L]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hle : x₀ ≤ t m j := by rw [← ht0 m]; exact (ht_mono m).monotone (Nat.zero_le j)
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      | succ k ih =>
        have hih := ih (Nat.le_of_succ_le hk)
        have hdiff : L m (t m (k + 1)) - L m (t m k) = f (t m (k + 1)) - f (t m k) := by
          dsimp only [L]
          rw [← Finset.sum_sub_distrib]
          rw [← Finset.sum_range_add_sum_Ico _ hk]
          have htail : ∑ j ∈ Finset.Ico (k + 1) (m + 1),
              (α m j * max (t m (k + 1) - t m j) 0 - α m j * max (t m k - t m j) 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hkj : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have h1 : t m (k + 1) ≤ t m j := (ht_mono m).monotone hkj
            have h2 : t m k ≤ t m j := (ht_mono m).monotone (Nat.le_of_succ_le hkj)
            rw [max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2)]
            ring
          rw [htail, add_zero]
          have hhead : ∑ j ∈ Finset.range (k + 1),
              (α m j * max (t m (k + 1) - t m j) 0 - α m j * max (t m k - t m j) 0) =
              (∑ j ∈ Finset.range (k + 1), α m j) * h m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have h1 : t m j ≤ t m (k + 1) := (ht_mono m).monotone (Nat.le_succ_of_le hjk)
            have h2 : t m j ≤ t m k := (ht_mono m).monotone hjk
            rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2), ht_succ]
            ring
          rw [hhead, hα_sum m k]
          dsimp only [s]; field_simp [(hh_pos m).ne']
        linarith
    have hL_gap : ∀ m : ℕ, (f y / (y - x₀)) * δ ≤ (∫ z, L m z ∂ν) - (∫ x, L m x ∂μ) := by
      intro m
      have hint_term : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ]
          (hξ : Integrable (fun z : ℝ ↦ z) ξ),
          ∫ z, L m z ∂ξ = ∑ j ∈ Finset.range (m + 1), α m j * ∫ z, max (z - t m j) 0 ∂ξ := by
        intro ξ _ hξ
        dsimp only [L]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        · intro j _
          exact ((hξ.sub (integrable_const (t m j))).pos_part).const_mul _
      rw [hint_term ν hν_id, hint_term μ hμ_id, ← Finset.sum_sub_distrib]
      calc (f y / (y - x₀)) * δ
          ≤ s m m * δ := mul_le_mul_of_nonneg_right (hsm_ge m) hδ_pos.le
        _ = (∑ j ∈ Finset.range (m + 1), α m j) * δ := by rw [hα_sum m m]
        _ = ∑ j ∈ Finset.range (m + 1), α m j * δ := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1),
              α m j * ((∫ z, max (z - t m j) 0 ∂ν) - (∫ x, max (x - t m j) 0 ∂μ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left (hhinge_ge (t m j) (ht_mem m j hjm)) (hα_nn m j)
        _ = ∑ j ∈ Finset.range (m + 1),
              (α m j * (∫ z, max (z - t m j) 0 ∂ν) - α m j * (∫ x, max (x - t m j) 0 ∂μ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    let s_inf : ℝ := ⨆ m : ℕ, s m m
    have hsm_mono : Monotone (fun m : ℕ ↦ s m m) := by
      refine monotone_nat_of_le_succ fun m ↦ ?_
      have hlt1 : t (m + 1) (m + 1) < y := by
        rw [← ht_end (m + 1)]; exact (ht_mono (m + 1)) (Nat.lt_succ_self (m + 1))
      have hlt0 : t m m < t (m + 1) (m + 1) := by
        dsimp only [t, h]
        have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (↑(m + 1) : ℝ) + 1 := by positivity
        have h1 : (m : ℝ) * ((y - x₀) / ((m : ℝ) + 1)) <
            (↑(m + 1) : ℝ) * ((y - x₀) / ((↑(m + 1) : ℝ) + 1)) := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hpos1 hpos2]
          push_cast; nlinarith [sub_pos.mpr hxy]
        linarith
      have hsl := hf_conv.slope_mono_adjacent (Set.mem_univ (t m m)) (Set.mem_univ y) hlt0 hlt1
      have hd1 : y - t m m = h m := by rw [← ht_end m, ht_succ]; ring
      have hd2 : y - t (m + 1) (m + 1) = h (m + 1) := by rw [← ht_end (m + 1), ht_succ]; ring
      have hd3 : t (m + 1) (m + 1) - t m m = h m - h (m + 1) := by linarith
      have hcross := (div_le_div_iff₀ (sub_pos.mpr hlt0) (sub_pos.mpr hlt1)).mp hsl
      rw [hd2, hd3] at hcross
      dsimp only [s]; rw [ht_end m, ht_end (m + 1), div_le_div_iff₀ (hh_pos m) (hh_pos (m + 1))]
      nlinarith [hh_pos m, hh_pos (m + 1)]
    have hsm_bdd : BddAbove (Set.range (fun m : ℕ ↦ s m m)) := by
      refine ⟨Convex.rightDeriv1D f y, ?_⟩
      rintro _ ⟨m, rfl⟩
      have hsup := Convex.le_add_rightDeriv1D_mul hf_conv y (t m m)
      have hd : y - t m m = h m := by rw [← ht_end m, ht_succ]; ring
      have hsub : t m m - y = -h m := by linarith
      rw [hsub] at hsup
      dsimp only [s]; rw [ht_end m, div_le_iff₀ (hh_pos m)]
      linarith
    have hsm_tendsto : Tendsto (fun m : ℕ ↦ s m m) atTop (𝓝 s_inf) :=
      tendsto_atTop_ciSup hsm_mono hsm_bdd
    have hs_inf_le_ld : s_inf ≤ Convex.leftDeriv1D f y := by
      refine ciSup_le fun m ↦ ?_
      have hsup := Convex.le_add_leftDeriv1D_mul hf_conv y (t m m)
      have hd : y - t m m = h m := by rw [← ht_end m, ht_succ]; ring
      have hsub : t m m - y = -h m := by linarith
      rw [hsub] at hsup
      dsimp only [s]; rw [ht_end m, div_le_iff₀ (hh_pos m)]
      linarith
    have hL_ge_y : ∀ (m : ℕ) {z : ℝ}, y ≤ z → L m z = f y + s m m * (z - y) := by
      intro m z hyz
      have hdiff : L m z - L m y = s m m * (z - y) := by
        dsimp only [L]
        rw [← Finset.sum_sub_distrib]
        have heq : ∑ j ∈ Finset.range (m + 1),
            (α m j * max (z - t m j) 0 - α m j * max (y - t m j) 0) =
            ∑ j ∈ Finset.range (m + 1), α m j * (z - y) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
          have hjy : t m j ≤ y := (ht_mem m j hjm).2
          rw [max_eq_left (sub_nonneg.mpr (hjy.trans hyz)), max_eq_left (sub_nonneg.mpr hjy)]
          ring
        rw [heq, ← Finset.sum_mul, hα_sum m m]
      have hLy : L m y = f y := by rw [← ht_end m]; exact hL_eval_tk m (m + 1) le_rfl
      linarith
    have hL_Icc : ∀ (m k : ℕ), k ≤ m → ∀ {z : ℝ}, z ∈ Set.Icc (t m k) (t m (k + 1)) →
        L m z = f (t m k) + s m k * (z - t m k) := by
      intro m k hk z hz
      have hdiff : L m z - L m (t m k) = s m k * (z - t m k) := by
        dsimp only [L]
        rw [← Finset.sum_sub_distrib,
          ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hk 1)]
        have htail : ∑ j ∈ Finset.Ico (k + 1) (m + 1),
            (α m j * max (z - t m j) 0 - α m j * max (t m k - t m j) 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hkj : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hz_le : z ≤ t m j := hz.2.trans ((ht_mono m).monotone hkj)
          have htk_le : t m k ≤ t m j := (ht_mono m).monotone (Nat.le_of_succ_le hkj)
          rw [max_eq_right (sub_nonpos.mpr hz_le), max_eq_right (sub_nonpos.mpr htk_le)]
          ring
        rw [htail, add_zero]
        have hhead : ∑ j ∈ Finset.range (k + 1),
            (α m j * max (z - t m j) 0 - α m j * max (t m k - t m j) 0) =
            (∑ j ∈ Finset.range (k + 1), α m j) * (z - t m k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have htj_le : t m j ≤ t m k := (ht_mono m).monotone hjk
          rw [max_eq_left (sub_nonneg.mpr (htj_le.trans hz.1)), max_eq_left (sub_nonneg.mpr htj_le)]
          ring
        rw [hhead, hα_sum m k]
      rw [hL_eval_tk m k (Nat.le_of_succ_le (Nat.lt_succ_of_le hk))] at hdiff
      linarith
    have hL_dom : ∀ (m : ℕ) (z : ℝ), 0 ≤ L m z ∧ L m z ≤ f z + f y := by
      intro m z
      refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα_nn m j) (le_max_right _ _), ?_⟩
      by_cases hzx₀ : z ≤ x₀
      · have h0 : L m z = 0 := by
          dsimp only [L]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_le : j ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
          have hle : z ≤ t m j := hzx₀.trans ((ht_mem m j hj_le).1)
          rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
        rw [h0]; linarith [hf_nn z, hf_nn y]
      · push Not at hzx₀
        by_cases hzy : z ≤ y
        · obtain ⟨k, hkm, hzk⟩ : ∃ k ≤ m, z ∈ Set.Icc (t m k) (t m (k + 1)) := by
            let k := min (Nat.floor ((z - x₀) / h m)) m
            refine ⟨k, min_le_right _ _, ?_, ?_⟩
            · dsimp only [t]
              have hk_le : (k : ℝ) ≤ (z - x₀) / h m :=
                (Nat.cast_le.mpr (min_le_left _ _)).trans
                  (Nat.floor_le (div_nonneg (sub_nonneg.mpr hzx₀.le) (hh_pos m).le))
              have := (le_div_iff₀ (hh_pos m)).mp hk_le
              linarith
            · by_cases hfl : Nat.floor ((z - x₀) / h m) ≤ m
              · have hk_eq : k = Nat.floor ((z - x₀) / h m) := min_eq_left hfl
                dsimp only [t]; rw [hk_eq]; push_cast
                have hlt := Nat.lt_floor_add_one ((z - x₀) / h m)
                have := (div_lt_iff₀ (hh_pos m)).mp hlt
                linarith
              · push Not at hfl
                have hk_eq : k = m := min_eq_right hfl.le
                rw [hk_eq, ht_end m]; exact hzy
          rw [hL_Icc m k hkm hzk]
          have hftk_le : f (t m k) ≤ f z :=
            convexOn_nonneg_zero_le_of_le hf_conv hfx₀ hf_nn (ht_mem m k (by omega)).1 hzk.1
          have hsl_le : s m k * (z - t m k) ≤ f y := by
            have hdiff_le : z - t m k ≤ h m := by linarith [hzk.2, ht_succ m k]
            have hsk_nn : 0 ≤ s m k := (hs0_nn m).trans ((hs_mono_j m) (Nat.zero_le k))
            calc s m k * (z - t m k) ≤ s m k * h m := mul_le_mul_of_nonneg_left hdiff_le hsk_nn
              _ = f (t m (k + 1)) - f (t m k) := by dsimp only [s]; field_simp [(hh_pos m).ne']
              _ ≤ f (t m (k + 1)) := by linarith [hf_nn (t m k)]
              _ ≤ f y := convexOn_nonneg_zero_le_of_le hf_conv hfx₀ hf_nn
                  (ht_mem m (k + 1) (by omega)).1 (ht_mem m (k + 1) (by omega)).2
          linarith
        · push Not at hzy
          rw [hL_ge_y m hzy.le]
          have hlt : t m m < y := by rw [← ht_end m]; exact (ht_mono m) (Nat.lt_succ_self m)
          have hsl := hf_conv.slope_mono_adjacent (Set.mem_univ (t m m)) (Set.mem_univ z) hlt hzy
          have hd : y - t m m = h m := by rw [← ht_end m, ht_succ]; ring
          rw [hd] at hsl
          have hmul := (le_div_iff₀ (sub_pos.mpr hzy)).mp hsl
          dsimp only [s]
          rw [ht_end m]
          linarith [hf_nn y]
    let L_inf : ℝ → ℝ := fun z ↦
      if z ≤ x₀ then 0 else if z ≤ y then f z else f y + s_inf * (z - y)
    have hL_tendsto : ∀ z : ℝ, Tendsto (fun m : ℕ ↦ L m z) atTop (𝓝 (L_inf z)) := by
      intro z
      dsimp only [L_inf]
      by_cases hzx₀ : z ≤ x₀
      · simp only [hzx₀, ↓reduceIte]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩)
        dsimp only [L]
        refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
        have hj_le : j ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
        have hle : z ≤ t m j := hzx₀.trans ((ht_mem m j hj_le).1)
        rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
      · push Not at hzx₀
        simp only [not_le.mpr hzx₀, ↓reduceIte]
        by_cases hzy : z ≤ y
        · simp only [hzy, ↓reduceIte]
          rcases eq_or_lt_of_le hzy with rfl | hzy_lt
          · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩)
            rw [← ht_end m]; exact (hL_eval_tk m (m + 1) le_rfl).symm
          · have hbound_z : ∀ m : ℕ, |L m z - f z| ≤ s_inf * h m := by
              intro m
              obtain ⟨k, hkm, hzk⟩ : ∃ k ≤ m, z ∈ Set.Icc (t m k) (t m (k + 1)) := by
                let k := min (Nat.floor ((z - x₀) / h m)) m
                refine ⟨k, min_le_right _ _, ?_, ?_⟩
                · dsimp only [t]
                  have hk_le : (k : ℝ) ≤ (z - x₀) / h m :=
                    (Nat.cast_le.mpr (min_le_left _ _)).trans
                      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hzx₀.le) (hh_pos m).le))
                  have := (le_div_iff₀ (hh_pos m)).mp hk_le; linarith
                · by_cases hfl : Nat.floor ((z - x₀) / h m) ≤ m
                  · have hk_eq : k = Nat.floor ((z - x₀) / h m) := min_eq_left hfl
                    dsimp only [t]; rw [hk_eq]; push_cast
                    have hlt := Nat.lt_floor_add_one ((z - x₀) / h m)
                    have := (div_lt_iff₀ (hh_pos m)).mp hlt; linarith
                  · push Not at hfl
                    have hk_eq : k = m := min_eq_right hfl.le
                    rw [hk_eq, ht_end m]; exact hzy
              rw [hL_Icc m k hkm hzk]
              have hftk_le : f (t m k) ≤ f z :=
                convexOn_nonneg_zero_le_of_le hf_conv hfx₀ hf_nn (ht_mem m k (by omega)).1 hzk.1
              have hfz_le : f z ≤ f (t m (k + 1)) :=
                convexOn_nonneg_zero_le_of_le hf_conv hfx₀ hf_nn hzx₀.le hzk.2
              have hsk_nn : 0 ≤ s m k := (hs0_nn m).trans ((hs_mono_j m) (Nat.zero_le k))
              have hsk_le : s m k ≤ s_inf :=
                ((hs_mono_j m) hkm).trans (le_ciSup hsm_bdd m)
              have hdiff_le : z - t m k ≤ h m := by linarith [hzk.2, ht_succ m k]
              have hsh : s m k * h m = f (t m (k + 1)) - f (t m k) := by
                dsimp only [s]; field_simp [(hh_pos m).ne']
              rw [abs_le]
              refine ⟨?_, ?_⟩
              · have h1 : f z - f (t m k) ≤ s_inf * h m := by
                  calc f z - f (t m k) ≤ f (t m (k + 1)) - f (t m k) := by linarith
                    _ = s m k * h m := hsh.symm
                    _ ≤ s_inf * h m := mul_le_mul_of_nonneg_right hsk_le (hh_pos m).le
                linarith [mul_nonneg hsk_nn (sub_nonneg.mpr hzk.1)]
              · calc f (t m k) + s m k * (z - t m k) - f z
                    ≤ s m k * (z - t m k) := by linarith
                  _ ≤ s m k * h m := mul_le_mul_of_nonneg_left hdiff_le hsk_nn
                  _ ≤ s_inf * h m := mul_le_mul_of_nonneg_right hsk_le (hh_pos m).le
            have hh_lim : Tendsto (fun m : ℕ ↦ s_inf * h m) atTop (𝓝 0) := by
              have hinv : Tendsto (fun m : ℕ ↦ (y - x₀) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
                have h1 := (tendsto_const_nhds (x := y - x₀)).mul
                  tendsto_one_div_add_atTop_nhds_zero_nat
                rwa [mul_zero] at h1
              have h2 := (tendsto_const_nhds (x := s_inf)).mul hinv
              rw [mul_zero] at h2
              refine h2.congr fun m ↦ ?_
              dsimp only [h]; ring
            rw [tendsto_iff_norm_sub_tendsto_zero]
            exact squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun m ↦ by simpa [Real.norm_eq_abs] using hbound_z m) hh_lim
        · push Not at hzy
          simp only [not_le.mpr hzy, ↓reduceIte]
          have hev : (fun m : ℕ ↦ L m z) =ᶠ[atTop] fun m : ℕ ↦ f y + s m m * (z - y) :=
            eventually_atTop.mpr ⟨0, fun m _ ↦ hL_ge_y m hzy.le⟩
          refine Tendsto.congr' hev.symm ?_
          exact tendsto_const_nhds.add (hsm_tendsto.mul tendsto_const_nhds)
    have hL_meas : ∀ m : ℕ, Measurable (L m) := fun m ↦ by
      dsimp only [L]
      refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
      exact (measurable_id.sub measurable_const).max measurable_const
    have hdom_μ : Integrable (fun z : ℝ ↦ f z + f y) μ := hf_intμ.add (integrable_const (f y))
    have hdom_ν : Integrable (fun z : ℝ ↦ f z + f y) ν := hf_intν.add (integrable_const (f y))
    have hlim_μ : Tendsto (fun m : ℕ ↦ ∫ x, L m x ∂μ) atTop (𝓝 (∫ x, L_inf x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ f z + f y)
        (fun m ↦ (hL_meas m).aestronglyMeasurable) hdom_μ
        (fun m ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hL_dom m z).1]; exact (hL_dom m z).2)
        (ae_of_all _ hL_tendsto)
    have hlim_ν : Tendsto (fun m : ℕ ↦ ∫ z, L m z ∂ν) atTop (𝓝 (∫ z, L_inf z ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ f z + f y)
        (fun m ↦ (hL_meas m).aestronglyMeasurable) hdom_ν
        (fun m ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hL_dom m z).1]; exact (hL_dom m z).2)
        (ae_of_all _ hL_tendsto)
    have h_inf_bound : (f y / (y - x₀)) * δ ≤ (∫ z, L_inf z ∂ν) - (∫ x, L_inf x ∂μ) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim_ν.sub hlim_μ) hL_gap
    let r : ℝ → ℝ := fun z ↦ f z - L_inf z
    have hr_nn : ∀ z : ℝ, 0 ≤ r z := fun z ↦ by
      dsimp only [r, L_inf]
      split_ifs with h1 h2
      · rw [sub_zero]; exact hf_nn z
      · rw [sub_self]
      · push Not at h2
        have hld := Convex.le_add_leftDeriv1D_mul hf_conv y z
        have hmul : s_inf * (z - y) ≤ Convex.leftDeriv1D f y * (z - y) :=
          mul_le_mul_of_nonneg_right hs_inf_le_ld (sub_nonneg.mpr h2.le)
        linarith
    have hr_le : ∀ z : ℝ, r z ≤ f z := fun z ↦ by
      dsimp only [r, L_inf]
      split_ifs with h1 h2
      · simp
      · linarith [hf_nn z]
      · have hs_nn : 0 ≤ s_inf := (hs0_nn 0).trans (le_ciSup hsm_bdd 0)
        push Not at h2
        linarith [hf_nn y, mul_nonneg hs_nn (sub_nonneg.mpr h2.le)]
    have hr_conv : ConvexOn ℝ Set.univ r := by
      have h1 := convexOn_ite_le_of_nonneg hf_conv hfx₀ (fun z _ ↦ hf_nn z)
      let f_aff : ℝ → ℝ := fun z ↦ f z - (f y + s_inf * (z - y))
      have hf_aff_conv : ConvexOn ℝ Set.univ f_aff := by
        refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
        have hc := hf_conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
        simp only [smul_eq_mul, f_aff] at hc ⊢
        have hlin : f y + s_inf * (a * u + b * v - y) =
            a * (f y + s_inf * (u - y)) + b * (f y + s_inf * (v - y)) := by
          calc f y + s_inf * (a * u + b * v - y)
              = (a + b) * f y + s_inf * (a * u + b * v - (a + b) * y) := by
                  simp only [hab, one_mul]
            _ = a * (f y + s_inf * (u - y)) + b * (f y + s_inf * (v - y)) := by ring
        linarith
      have h2 := convexOn_ite_ge_of_nonneg hf_aff_conv (b := y) (by simp [f_aff])
        (fun z hz ↦ by
          dsimp only [f_aff]
          have hld := Convex.le_add_leftDeriv1D_mul hf_conv y z
          have hmul : s_inf * (z - y) ≤ Convex.leftDeriv1D f y * (z - y) :=
            mul_le_mul_of_nonneg_right hs_inf_le_ld (sub_nonneg.mpr hz)
          linarith)
      have hsum : r = (fun z ↦ if z ≤ x₀ then f z else 0) +
          (fun z ↦ if y ≤ z then f_aff z else 0) := by
        ext z; simp only [Pi.add_apply, r, L_inf, f_aff]
        by_cases h1' : z ≤ x₀
        · have h3' : ¬y ≤ z := not_le.mpr (lt_of_le_of_lt h1' hxy)
          simp only [h1', h3', ↓reduceIte]; ring
        · by_cases h2' : z ≤ y
          · by_cases h3' : y ≤ z
            · have hzy_eq : z = y := le_antisymm h2' h3'
              have hyx₀ : ¬y ≤ x₀ := hzy_eq ▸ h1'
              simp only [hzy_eq, hyx₀, le_rfl, ↓reduceIte]; ring
            · simp only [h1', h2', h3', ↓reduceIte]; ring
          · have h3' : y ≤ z := le_of_not_ge h2'
            simp only [h1', h2', h3', ↓reduceIte]; ring
      rw [hsum]; exact h1.add h2
    have hr_cont : Continuous r := by
      have h := hr_conv.continuousOn_interior
      rwa [interior_univ, continuousOn_univ] at h
    have hr_intμ : Integrable r μ := hf_intμ.mono' hr_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn z)]; exact hr_le z)
    have hr_intν : Integrable r ν := hf_intν.mono' hr_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn z)]; exact hr_le z)
    have hr_ord : ∫ x, r x ∂μ ≤ ∫ z, r z ∂ν :=
      h_irr.convexOrder.integral_le hr_conv hr_cont hr_intμ hr_intν
    have hL_inf_intμ : Integrable L_inf μ := (hf_intμ.sub hr_intμ).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply, r]; ring)
    have hL_inf_intν : Integrable L_inf ν := (hf_intν.sub hr_intν).congr
      (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply, r]; ring)
    have h_diff_le : (∫ z, L_inf z ∂ν) - (∫ x, L_inf x ∂μ) ≤ C := by
      have hμ_s : ∫ x, L_inf x ∂μ = (∫ x, f x ∂μ) - ∫ x, r x ∂μ := by
        have := integral_sub hf_intμ hr_intμ
        convert this using 2; ext z; dsimp only [r]; ring
      have hν_s : ∫ z, L_inf z ∂ν = (∫ z, f z ∂ν) - ∫ z, r z ∂ν := by
        have := integral_sub hf_intν hr_intν
        convert this using 2; ext z; dsimp only [r]; ring
      rw [hμ_s, hν_s]; linarith [hr_ord, hgap]
    have hmul_le : f y * δ ≤ max C 0 * (y - x₀) := by
      have h_eq : (f y / (y - x₀)) * δ = (f y * δ) / (y - x₀) := by ring
      have h1 : (f y * δ) / (y - x₀) ≤ max C 0 :=
        h_eq ▸ h_inf_bound.trans (h_diff_le.trans (le_max_left C 0))
      exact (div_le_iff₀ (sub_pos.mpr hxy)).mp h1
    dsimp only [M]; exact (le_div_iff₀ hδ_pos).mpr hmul_le

private lemma isIrreducibleConvexOrder_map_neg {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) :
    IsIrreducibleConvexOrder (μ.map Neg.neg) (ν.map Neg.neg) := by
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (ν.map Neg.neg) :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ]; simp⟩
  have hco_neg_le : IsConvexOrderLe (μ.map Neg.neg) (ν.map Neg.neg) := by
    rw [isConvexOrderLe_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hfin := h_irr.convexOrder.hasFiniteFirstMoment_left
      rw [integrable_map_measure continuous_id.aestronglyMeasurable measurable_neg.aemeasurable]
      exact hfin.integrable_id.neg
    · have hfin := h_irr.convexOrder.hasFiniteFirstMoment_right
      rw [integrable_map_measure continuous_id.aestronglyMeasurable measurable_neg.aemeasurable]
      exact hfin.integrable_id.neg
    · intro f hf_conv hf_μ hf_ν
      have hf_cont : Continuous f := by
        have h := hf_conv.continuousOn_interior
        rwa [interior_univ, continuousOn_univ] at h
      rw [integral_map measurable_neg.aemeasurable hf_cont.aestronglyMeasurable,
        integral_map measurable_neg.aemeasurable hf_cont.aestronglyMeasurable]
      have hf_neg_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ f (-x)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        have h := hf_conv.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
        simp only [smul_eq_mul] at h ⊢; convert h using 2; ring
      have hf_neg_μ : Integrable (fun x : ℝ ↦ f (-x)) μ :=
        (integrable_map_measure hf_cont.aestronglyMeasurable measurable_neg.aemeasurable).mp hf_μ
      have hf_neg_ν : Integrable (fun y : ℝ ↦ f (-y)) ν :=
        (integrable_map_measure hf_cont.aestronglyMeasurable measurable_neg.aemeasurable).mp hf_ν
      exact h_irr.convexOrder.integral_le hf_neg_conv (hf_cont.comp continuous_neg)
        hf_neg_μ hf_neg_ν
  have hco_neg : ConvexOrder (μ.map Neg.neg) (ν.map Neg.neg) := hco_neg_le.convexOrder
  have hpot_neg : ∀ x : ℝ, measurePotential (μ.map Neg.neg) x = measurePotential μ (-x) :=
    fun x ↦ by
      rw [measurePotential_apply, measurePotential_apply,
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have : |-y - x| = |y - -x| := by
        rw [show -y - x = -(y - -x) by ring, abs_neg]
      exact this
  have hpot_neg_ν : ∀ x : ℝ, measurePotential (ν.map Neg.neg) x = measurePotential ν (-x) :=
    fun x ↦ by
      rw [measurePotential_apply, measurePotential_apply,
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have : |-y - x| = |y - -x| := by
        rw [show -y - x = -(y - -x) by ring, abs_neg]
      exact this
  have hset_eq : potentialStrictSet (μ.map Neg.neg) (ν.map Neg.neg) =
      Neg.neg ⁻¹' potentialStrictSet μ ν := by
    ext x
    rw [Set.mem_preimage, mem_potentialStrictSet_iff, mem_potentialStrictSet_iff,
      hpot_neg, hpot_neg_ν]
  refine IsIrreducibleConvexOrder.of_convexOrder hco_neg ?_ ?_
  · rw [hset_eq]
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    simp only [Set.mem_preimage] at hx hy ⊢
    exact h_irr.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  · rw [hset_eq, ← Set.preimage_compl]
    have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' (potentialStrictSet μ ν)ᶜ) =
        (potentialStrictSet μ ν)ᶜ := by ext x; simp
    rw [Measure.map_apply measurable_neg
      (measurableSet_preimage measurable_neg h_irr.isOpen.isClosed_compl.measurableSet), hpre]
    exact h_irr.measure_compl_eq_zero

private lemma exists_bound_mem_potentialStrictSet {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) {x₀ y : ℝ}
    (hx₀ : x₀ ∈ potentialStrictSet μ ν) (hy : y ∈ potentialStrictSet μ ν) (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → f x₀ = 0 → (∀ z : ℝ, 0 ≤ f z) →
      Integrable f μ → Integrable f ν → (∫ z, f z ∂ν) - (∫ x, f x ∂μ) ≤ C → f y ≤ M := by
  rcases lt_trichotomy x₀ y with hlt | rfl | hgt
  · exact exists_bound_of_gt_mem_potentialStrictSet h_irr hx₀ hy hlt C
  · exact ⟨0, le_rfl, fun f _ hfx₀ _ _ _ _ ↦ by rw [hfx₀]⟩
  · have h_neg := isIrreducibleConvexOrder_map_neg h_irr
    have hx₀_neg : -x₀ ∈ potentialStrictSet (μ.map Neg.neg) (ν.map Neg.neg) := by
      rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply,
        integral_map measurable_neg.aemeasurable (by fun_prop),
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      have h1 : (fun z : ℝ ↦ |-z - -x₀|) = fun z ↦ |z - x₀| := by
        ext z; rw [show -z - -x₀ = -(z - x₀) by ring, abs_neg]
      rw [h1, ← measurePotential_apply, ← measurePotential_apply]
      exact mem_potentialStrictSet_iff.mp hx₀
    have hy_neg : -y ∈ potentialStrictSet (μ.map Neg.neg) (ν.map Neg.neg) := by
      rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply,
        integral_map measurable_neg.aemeasurable (by fun_prop),
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      have h1 : (fun z : ℝ ↦ |-z - -y|) = fun z ↦ |z - y| := by
        ext z; rw [show -z - -y = -(z - y) by ring, abs_neg]
      rw [h1, ← measurePotential_apply, ← measurePotential_apply]
      exact mem_potentialStrictSet_iff.mp hy
    obtain ⟨M, hM0, hM⟩ :=
      exists_bound_of_gt_mem_potentialStrictSet h_neg hx₀_neg hy_neg (neg_lt_neg hgt) C
    refine ⟨M, hM0, fun f hf_conv hfx₀ hf_nn hf_intμ hf_intν hgap ↦ ?_⟩
    have hf_cont : Continuous f := by
      have h := hf_conv.continuousOn_interior
      rwa [interior_univ, continuousOn_univ] at h
    have hf_neg_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ f (-z)) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have h := hf_conv.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) ha hb hab
      simp only [smul_eq_mul] at h ⊢; convert h using 2; ring
    have hf_neg_intμ : Integrable (fun z : ℝ ↦ f (-z)) (μ.map Neg.neg) :=
      (integrable_map_measure (hf_cont.comp continuous_neg).aestronglyMeasurable
        measurable_neg.aemeasurable).mpr (by simpa [Function.comp_def] using hf_intμ)
    have hf_neg_intν : Integrable (fun z : ℝ ↦ f (-z)) (ν.map Neg.neg) :=
      (integrable_map_measure (hf_cont.comp continuous_neg).aestronglyMeasurable
        measurable_neg.aemeasurable).mpr (by simpa [Function.comp_def] using hf_intν)
    have hgap_neg :
        (∫ z, f (-z) ∂(ν.map Neg.neg)) - (∫ x, f (-x) ∂(μ.map Neg.neg)) ≤ C := by
      change (∫ z, (f ∘ Neg.neg) z ∂(ν.map Neg.neg)) -
        (∫ x, (f ∘ Neg.neg) x ∂(μ.map Neg.neg)) ≤ C
      rw [integral_map measurable_neg.aemeasurable
          (hf_cont.comp continuous_neg).aestronglyMeasurable,
        integral_map measurable_neg.aemeasurable
          (hf_cont.comp continuous_neg).aestronglyMeasurable]
      dsimp only [Function.comp_def]; simp only [neg_neg]; exact hgap
    have hres := hM (fun z : ℝ ↦ f (-z)) hf_neg_conv (by simp [hfx₀]) (fun z ↦ hf_nn (-z))
      hf_neg_intμ hf_neg_intν hgap_neg
    simpa using hres

/-- Compact exhaustion `(cI, dI)` of `potentialStrictSet μ ν` with uniform upper bounds `MI k`
on `χ₁ n` over `Set.Icc (cI k) (dI k)`. -/
lemma exists_compact_exhaustion_and_bound_of_isIrreducibleConvexOrder {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) {x₀ : ℝ} (hx₀ : x₀ ∈ potentialStrictSet μ ν)
    {χ₁ : ℕ → ℝ → ℝ} (hχ₁_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₁ n))
    (hχ₁_x₀ : ∀ n : ℕ, χ₁ n x₀ = 0) (hχ₁_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₁ n y)
    (hχ₁_intμ : ∀ n : ℕ, Integrable (χ₁ n) μ) (hχ₁_intν : ∀ n : ℕ, Integrable (χ₁ n) ν)
    {C : ℝ} (hχ₁_gap : ∀ n : ℕ, (∫ y, χ₁ n y ∂ν) - (∫ x, χ₁ n x ∂μ) ≤ C) :
    ∃ (cI dI MI : ℕ → ℝ),
      (∀ k : ℕ, cI k ≤ dI k) ∧
      (∀ k : ℕ, Set.Icc (cI k) (dI k) ⊆ potentialStrictSet μ ν) ∧
      (⋃ k : ℕ, Set.Icc (cI k) (dI k)) = potentialStrictSet μ ν ∧
      (∀ k : ℕ, 0 ≤ MI k) ∧
      ∀ (k n : ℕ), ∀ y ∈ Set.Icc (cI k) (dI k), χ₁ n y ≤ MI k := by
  classical
  let I := potentialStrictSet μ ν
  let cI : ℕ → ℝ := fun k ↦ match Encodable.decode₂ ℚ k with
    | some q => if (q : ℝ) ∈ I then min x₀ (q : ℝ) else x₀
    | none => x₀
  let dI : ℕ → ℝ := fun k ↦ match Encodable.decode₂ ℚ k with
    | some q => if (q : ℝ) ∈ I then max x₀ (q : ℝ) else x₀
    | none => x₀
  have hcd : ∀ k : ℕ, cI k ≤ dI k := fun k ↦ by
    dsimp only [cI, dI]
    cases Encodable.decode₂ ℚ k with
    | none => exact le_rfl
    | some q =>
      dsimp only
      split_ifs
      · exact min_le_max
      · exact le_rfl
  have hsub : ∀ k : ℕ, Set.Icc (cI k) (dI k) ⊆ I := fun k ↦ by
    dsimp only [cI, dI]
    cases Encodable.decode₂ ℚ k with
    | none => rw [Set.Icc_self]; exact Set.singleton_subset_iff.mpr hx₀
    | some q =>
      dsimp only
      split_ifs with hqI
      · by_cases hle : x₀ ≤ (q : ℝ)
        · rw [min_eq_left hle, max_eq_right hle]; exact h_irr.ordConnected.out hx₀ hqI
        · push Not at hle
          rw [min_eq_right hle.le, max_eq_left hle.le]; exact h_irr.ordConnected.out hqI hx₀
      · rw [Set.Icc_self]; exact Set.singleton_subset_iff.mpr hx₀
  have hunion : (⋃ k : ℕ, Set.Icc (cI k) (dI k)) = I := by
    refine Set.Subset.antisymm (Set.iUnion_subset hsub) fun y hy ↦ ?_
    rcases lt_trichotomy y x₀ with hyx | rfl | hxy
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_irr.isOpen y hy
      obtain ⟨q, _, hq_hi⟩ := exists_rat_btwn (show y - ε / 2 < y by linarith)
      have hqI : (q : ℝ) ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      refine Set.mem_iUnion.mpr ⟨Encodable.encode q, ?_⟩
      dsimp only [cI, dI]
      rw [Encodable.decode₂_encode]
      dsimp only
      simp only [hqI, ↓reduceIte]
      rw [min_eq_right (hq_hi.trans hyx).le, max_eq_left (hq_hi.trans hyx).le]
      exact ⟨hq_hi.le, hyx.le⟩
    · refine Set.mem_iUnion.mpr ⟨Encodable.encode (0 : ℚ), ?_⟩
      dsimp only [cI, dI]
      rw [Encodable.decode₂_encode]
      dsimp only
      split_ifs
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_irr.isOpen y hy
      obtain ⟨q, hq_lo, _⟩ := exists_rat_btwn (show y < y + ε / 2 by linarith)
      have hqI : (q : ℝ) ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      refine Set.mem_iUnion.mpr ⟨Encodable.encode q, ?_⟩
      dsimp only [cI, dI]
      rw [Encodable.decode₂_encode]
      dsimp only
      simp only [hqI, ↓reduceIte]
      rw [min_eq_left (hxy.trans hq_lo).le, max_eq_right (hxy.trans hq_lo).le]
      exact ⟨hxy.le, hq_lo.le⟩
  have hex_M : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ n : ℕ, ∀ y ∈ Set.Icc (cI k) (dI k), χ₁ n y ≤ M_k := by
    intro k
    obtain ⟨M₁, hM₁0, hM₁⟩ :=
      exists_bound_mem_potentialStrictSet h_irr hx₀ (hsub k ⟨le_rfl, hcd k⟩) C
    obtain ⟨M₂, hM₂0, hM₂⟩ :=
      exists_bound_mem_potentialStrictSet h_irr hx₀ (hsub k ⟨hcd k, le_rfl⟩) C
    refine ⟨max M₁ M₂, le_trans hM₁0 (le_max_left M₁ M₂), fun n y hy ↦ ?_⟩
    have hc_le : χ₁ n (cI k) ≤ M₁ :=
      hM₁ (χ₁ n) (hχ₁_conv n) (hχ₁_x₀ n) (hχ₁_nn n) (hχ₁_intμ n) (hχ₁_intν n) (hχ₁_gap n)
    have hd_le : χ₁ n (dI k) ≤ M₂ :=
      hM₂ (χ₁ n) (hχ₁_conv n) (hχ₁_x₀ n) (hχ₁_nn n) (hχ₁_intμ n) (hχ₁_intν n) (hχ₁_gap n)
    rcases eq_or_lt_of_le (hcd k) with heq | hlt
    · have hy_eq : y = cI k := le_antisymm (heq ▸ hy.2) hy.1
      rw [hy_eq]; exact hc_le.trans (le_max_left M₁ M₂)
    · let t : ℝ := (dI k - y) / (dI k - cI k)
      have hden : 0 < dI k - cI k := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) hden.le
      have h1t0 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left hy.1 (dI k)); linarith
      have hy_comb : t * cI k + (1 - t) * dI k = y := by
        dsimp only [t]; field_simp [hden.ne']; ring
      have hcv := (hχ₁_conv n).2 (Set.mem_univ (cI k)) (Set.mem_univ (dI k)) ht0 h1t0 (by ring)
      simp only [smul_eq_mul, hy_comb] at hcv
      calc χ₁ n y ≤ t * χ₁ n (cI k) + (1 - t) * χ₁ n (dI k) := hcv
        _ ≤ t * max M₁ M₂ + (1 - t) * max M₁ M₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (hc_le.trans (le_max_left M₁ M₂)) ht0)
              (mul_le_mul_of_nonneg_left (hd_le.trans (le_max_right M₁ M₂)) h1t0)
        _ = max M₁ M₂ := by ring
  choose MI hMI0 hMI using hex_M
  exact ⟨cI, dI, MI, hcd, hsub, hunion, hMI0, hMI⟩

/-- Upper bound on `χ₁ n b` at a right endpoint `b` (`∀ x ∈ I, x < b`) with `ν {b} ≠ 0` and
`(a, b) ⊆ I`. -/
lemma exists_bound_at_right_endpoint {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) {x₀ a b : ℝ}
    (hx₀ : x₀ ∈ potentialStrictSet μ ν) (hab : a < b)
    (hsub : Set.Ioo a b ⊆ potentialStrictSet μ ν)
    (hI_lt : ∀ x ∈ potentialStrictSet μ ν, x < b) (hb_nu : ν {b} ≠ 0)
    {χ₁ : ℕ → ℝ → ℝ} (hχ₁_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₁ n))
    (hχ₁_x₀ : ∀ n : ℕ, χ₁ n x₀ = 0) (hχ₁_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₁ n y)
    (hχ₁_intμ : ∀ n : ℕ, Integrable (χ₁ n) μ) (hχ₁_intν : ∀ n : ℕ, Integrable (χ₁ n) ν)
    {C : ℝ} (hχ₁_gap : ∀ n : ℕ, (∫ y, χ₁ n y ∂ν) - (∫ x, χ₁ n x ∂μ) ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, χ₁ n b ≤ M := by
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have hx₀_lt : x₀ < b := hI_lt x₀ hx₀
  have hνb_pos : 0 < ν.real {b} := ENNReal.toReal_pos hb_nu (measure_ne_top ν {b})
  have hseq_null : (⋂ k : ℕ, Set.Ioo (b - 1 / ((k : ℝ) + 1)) b) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_forall,
      not_and_or, not_lt]
    by_cases hxb : x < b
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (b - x))
      refine ⟨k, Or.inl ?_⟩
      have hpos1 : 0 < b - x := sub_pos.mpr hxb
      have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 1 < (k : ℝ) * (b - x) := (div_lt_iff₀ hpos1).mp hk
      have hdiv : 1 / ((k : ℝ) + 1) ≤ b - x := by
        rw [div_le_iff₀ hpos2]; linarith
      linarith
    · exact ⟨0, Or.inr (not_lt.mp hxb)⟩
  have htend : Tendsto (fun k : ℕ ↦ μ (Set.Ioo (b - 1 / ((k : ℝ) + 1)) b)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ), ← hseq_null]
    refine tendsto_measure_iInter_atTop (fun k ↦ measurableSet_Ioo.nullMeasurableSet)
      (fun i j hij ↦ Set.Ioo_subset_Ioo_left ?_) ⟨0, measure_ne_top μ _⟩
    gcongr
  obtain ⟨k₀, hk₀⟩ := (ENNReal.tendsto_atTop_zero.mp htend)
    (ENNReal.ofReal (ν.real {b} / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  let a₀ : ℝ := max ((max x₀ a + b) / 2) (b - 1 / ((k₀ : ℝ) + 1))
  have ha₀_gt : max x₀ a < a₀ := by
    have : max x₀ a < (max x₀ a + b) / 2 := by linarith [max_lt hx₀_lt hab]
    exact lt_of_lt_of_le this (le_max_left _ _)
  have ha₀_lt : a₀ < b :=
    max_lt (by linarith [max_lt hx₀_lt hab])
      (by linarith [show (0 : ℝ) < 1 / ((k₀ : ℝ) + 1) by positivity])
  have hx₀_lt_a₀ : x₀ < a₀ := (le_max_left x₀ a).trans_lt ha₀_gt
  have ha_lt_a₀ : a < a₀ := (le_max_right x₀ a).trans_lt ha₀_gt
  have ha₀I : a₀ ∈ potentialStrictSet μ ν := hsub ⟨ha_lt_a₀, ha₀_lt⟩
  have hμ_tail : μ.real (Set.Ioo a₀ b) ≤ ν.real {b} / 4 := by
    have hsub_ioo : Set.Ioo a₀ b ⊆ Set.Ioo (b - 1 / ((k₀ : ℝ) + 1)) b :=
      Set.Ioo_subset_Ioo_left (le_max_right _ _)
    have hle1 : μ (Set.Ioo a₀ b) ≤ ENNReal.ofReal (ν.real {b} / 4) :=
      (measure_mono hsub_ioo).trans (hk₀ k₀ le_rfl)
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_mem_potentialStrictSet h_irr hx₀ ha₀I C
  let M : ℝ := (4 / (3 * ν.real {b})) * (max C 0 + M₀)
  refine ⟨M, mul_nonneg (by positivity) (by linarith [le_max_right C 0]), fun n ↦ ?_⟩
  have ha₀_le : χ₁ n a₀ ≤ M₀ :=
    hM₀ (χ₁ n) (hχ₁_conv n) (hχ₁_x₀ n) (hχ₁_nn n) (hχ₁_intμ n) (hχ₁_intν n) (hχ₁_gap n)
  have hχ₁_cont : Continuous (χ₁ n) := by
    have h := (hχ₁_conv n).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  let χ_L : ℝ → ℝ := fun z ↦ if z ≤ x₀ then χ₁ n z else 0
  let χ_R : ℝ → ℝ := fun z ↦ if x₀ ≤ z then χ₁ n z else 0
  have hχL_conv : ConvexOn ℝ Set.univ χ_L :=
    convexOn_ite_le_of_nonneg (hχ₁_conv n) (hχ₁_x₀ n) (fun z _ ↦ hχ₁_nn n z)
  have hχL_cont : Continuous χ_L := by
    have h := hχL_conv.continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hχL_intμ : Integrable χ_L μ := (hχ₁_intμ n).mono' hχL_cont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [χ_L]; split_ifs
      · rw [abs_of_nonneg (hχ₁_nn n z)]
      · rw [abs_zero]; exact hχ₁_nn n z)
  have hχL_intν : Integrable χ_L ν := (hχ₁_intν n).mono' hχL_cont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [χ_L]; split_ifs
      · rw [abs_of_nonneg (hχ₁_nn n z)]
      · rw [abs_zero]; exact hχ₁_nn n z)
  have hχL_ord : ∫ x, χ_L x ∂μ ≤ ∫ y, χ_L y ∂ν :=
    h_irr.convexOrder.integral_le hχL_conv hχL_cont hχL_intμ hχL_intν
  have hχR_eq_sub : χ_R = fun z ↦ χ₁ n z - χ_L z := by
    ext z; dsimp only [χ_R, χ_L]
    rcases lt_trichotomy z x₀ with hlt | rfl | hgt
    · simp [hlt.le, not_le.mpr hlt]
    · simp [hχ₁_x₀ n]
    · simp [not_le.mpr hgt, hgt.le]
  have hχR_intμ : Integrable χ_R μ := hχR_eq_sub ▸ (hχ₁_intμ n).sub hχL_intμ
  have hχR_intν : Integrable χ_R ν := hχR_eq_sub ▸ (hχ₁_intν n).sub hχL_intν
  have hχR_gap : (∫ y, χ_R y ∂ν) - (∫ x, χ_R x ∂μ) ≤ C := by
    have h1 : ∫ x, χ_R x ∂μ = (∫ x, χ₁ n x ∂μ) - ∫ x, χ_L x ∂μ := by
      rw [hχR_eq_sub]; exact integral_sub (hχ₁_intμ n) hχL_intμ
    have h2 : ∫ y, χ_R y ∂ν = (∫ y, χ₁ n y ∂ν) - ∫ y, χ_L y ∂ν := by
      rw [hχR_eq_sub]; exact integral_sub (hχ₁_intν n) hχL_intν
    rw [h1, h2]; linarith [hχL_ord, hχ₁_gap n]
  have hχR_b : χ_R b = χ₁ n b := by dsimp only [χ_R]; simp only [hx₀_lt.le, ↓reduceIte]
  have hpw_μ : ∀ᵐ x ∂μ, χ_R x ≤ M₀ + (Set.Ioo a₀ b).indicator (fun _ ↦ χ₁ n b) x := by
    filter_upwards [h_irr.ae_mem_potentialStrictSet] with x hx
    have hxb : x < b := hI_lt x hx
    by_cases hxa₀ : x ≤ a₀
    · have hnot_mem : x ∉ Set.Ioo a₀ b := fun hmem ↦ not_lt.mpr hxa₀ hmem.1
      rw [Set.indicator_of_notMem hnot_mem, add_zero]
      dsimp only [χ_R]
      split_ifs with hx₀x
      · exact (convexOn_nonneg_zero_le_of_le (hχ₁_conv n) (hχ₁_x₀ n) (hχ₁_nn n)
          hx₀x hxa₀).trans ha₀_le
      · exact hM₀0
    · push Not at hxa₀
      have hmem_ioo : x ∈ Set.Ioo a₀ b := ⟨hxa₀, hxb⟩
      rw [Set.indicator_of_mem hmem_ioo]
      have hx₀x : x₀ ≤ x := hx₀_lt_a₀.le.trans hxa₀.le
      have hχRx : χ_R x = χ₁ n x := by dsimp only [χ_R]; simp only [hx₀x, ↓reduceIte]
      rw [hχRx]
      let t : ℝ := (b - x) / (b - a₀)
      have hden : 0 < b - a₀ := sub_pos.mpr ha₀_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb.le) hden.le
      have h1t0 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left hxa₀.le b); linarith
      have hx_comb : t * a₀ + (1 - t) * b = x := by
        dsimp only [t]; field_simp [hden.ne']; ring
      have hcv := (hχ₁_conv n).2 (Set.mem_univ a₀) (Set.mem_univ b) ht0 h1t0 (by ring)
      simp only [smul_eq_mul, hx_comb] at hcv
      calc χ₁ n x ≤ t * χ₁ n a₀ + (1 - t) * χ₁ n b := hcv
        _ ≤ 1 * M₀ + 1 * χ₁ n b := add_le_add
            (mul_le_mul (by linarith) ha₀_le (hχ₁_nn n a₀) zero_le_one)
            (mul_le_mul (by linarith) le_rfl (hχ₁_nn n b) zero_le_one)
        _ = M₀ + χ₁ n b := by ring
  have hint_ind : Integrable ((Set.Ioo a₀ b).indicator (fun _ : ℝ ↦ χ₁ n b)) μ :=
    (integrable_const (χ₁ n b)).indicator measurableSet_Ioo
  have hμ_le : ∫ x, χ_R x ∂μ ≤ M₀ + (ν.real {b} / 4) * χ₁ n b := by
    calc ∫ x, χ_R x ∂μ
        ≤ ∫ x, (M₀ + (Set.Ioo a₀ b).indicator (fun _ ↦ χ₁ n b) x) ∂μ :=
          integral_mono_ae hχR_intμ ((integrable_const M₀).add hint_ind) hpw_μ
      _ = M₀ + χ₁ n b * μ.real (Set.Ioo a₀ b) := by
          simp [integral_add (integrable_const M₀) hint_ind,
            integral_indicator_const _ measurableSet_Ioo, mul_comm]
      _ ≤ M₀ + (ν.real {b} / 4) * χ₁ n b := by
          nlinarith [hχ₁_nn n b, hμ_tail]
  have hν_ge : χ₁ n b * ν.real {b} ≤ ∫ y, χ_R y ∂ν := by
    have h1 := integral_indicator_const (χ₁ n b) (measurableSet_singleton b) (μ := ν)
    rw [smul_eq_mul, mul_comm] at h1
    rw [← h1]
    refine integral_mono ((integrable_const (χ₁ n b)).indicator (measurableSet_singleton b))
      hχR_intν fun y ↦ ?_
    by_cases hyb : y = b
    · subst hyb; simp [hχR_b]
    · simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyb), χ_R]
      split_ifs
      · exact hχ₁_nn n y
      · exact le_rfl
  have h34 : (3 / 4) * ν.real {b} * χ₁ n b ≤ max C 0 + M₀ := by
    linarith [hχR_gap, le_max_left C 0, hμ_le, hν_ge]
  dsimp only [M]
  have hden_pos : 0 < 3 * ν.real {b} := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- Upper bound on `χ₁ n a` at a left endpoint `a` (`∀ x ∈ I, a < x`) with `ν {a} ≠ 0` and
`(a, b) ⊆ I`. -/
lemma exists_bound_at_left_endpoint {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) {x₀ a b : ℝ}
    (hx₀ : x₀ ∈ potentialStrictSet μ ν) (hab : a < b)
    (hsub : Set.Ioo a b ⊆ potentialStrictSet μ ν)
    (hI_gt : ∀ x ∈ potentialStrictSet μ ν, a < x) (ha_nu : ν {a} ≠ 0)
    {χ₁ : ℕ → ℝ → ℝ} (hχ₁_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₁ n))
    (hχ₁_x₀ : ∀ n : ℕ, χ₁ n x₀ = 0) (hχ₁_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₁ n y)
    (hχ₁_intμ : ∀ n : ℕ, Integrable (χ₁ n) μ) (hχ₁_intν : ∀ n : ℕ, Integrable (χ₁ n) ν)
    {C : ℝ} (hχ₁_gap : ∀ n : ℕ, (∫ y, χ₁ n y ∂ν) - (∫ x, χ₁ n x ∂μ) ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, χ₁ n a ≤ M := by
  have h_neg := isIrreducibleConvexOrder_map_neg h_irr
  have hx₀_neg : -x₀ ∈ potentialStrictSet (μ.map Neg.neg) (ν.map Neg.neg) := by
    rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply,
      integral_map measurable_neg.aemeasurable (by fun_prop),
      integral_map measurable_neg.aemeasurable (by fun_prop)]
    have h1 : (fun z : ℝ ↦ |-z - -x₀|) = fun z ↦ |z - x₀| := by
      ext z; rw [show -z - -x₀ = -(z - x₀) by ring, abs_neg]
    rw [h1, ← measurePotential_apply, ← measurePotential_apply]
    exact mem_potentialStrictSet_iff.mp hx₀
  have hsub_neg : Set.Ioo (-b) (-a) ⊆ potentialStrictSet (μ.map Neg.neg) (ν.map Neg.neg) := by
    intro y hy
    rw [mem_potentialStrictSet_iff, measurePotential_apply, measurePotential_apply,
      integral_map measurable_neg.aemeasurable (by fun_prop),
      integral_map measurable_neg.aemeasurable (by fun_prop)]
    have h1 : (fun z : ℝ ↦ |-z - y|) = fun z ↦ |z - -y| := by
      ext z; rw [show -z - y = -(z - -y) by ring, abs_neg]
    rw [h1, ← measurePotential_apply, ← measurePotential_apply]
    exact mem_potentialStrictSet_iff.mp (hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hI_lt_neg : ∀ x ∈ potentialStrictSet (μ.map Neg.neg) (ν.map Neg.neg), x < -a := by
    intro x hx
    have hx' : -x ∈ potentialStrictSet μ ν := by
      rw [mem_potentialStrictSet_iff]
      have h0 := mem_potentialStrictSet_iff.mp hx
      rw [measurePotential_apply, measurePotential_apply,
        integral_map measurable_neg.aemeasurable (by fun_prop),
        integral_map measurable_neg.aemeasurable (by fun_prop)] at h0
      have h1 : (fun z : ℝ ↦ |-z - x|) = fun z ↦ |z - -x| := by
        ext z; rw [show -z - x = -(z - -x) by ring, abs_neg]
      rwa [h1, ← measurePotential_apply, ← measurePotential_apply] at h0
    linarith [hI_gt (-x) hx']
  have ha_nu_neg : (ν.map Neg.neg) {-a} ≠ 0 := by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton (-a))]
    have hpre : Neg.neg ⁻¹' ({-a} : Set ℝ) = {a} := by ext z; simp
    rwa [hpre]
  have hχ₁_neg_cont : ∀ n : ℕ, Continuous (fun z : ℝ ↦ χ₁ n (-z)) := fun n ↦ by
    have h := (hχ₁_conv n).continuousOn_interior
    rw [interior_univ, continuousOn_univ] at h
    exact h.comp continuous_neg
  obtain ⟨M, hM0, hM⟩ := exists_bound_at_right_endpoint h_neg hx₀_neg (neg_lt_neg hab)
    hsub_neg hI_lt_neg ha_nu_neg
    (fun n ↦ ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ by
      have h := (hχ₁_conv n).2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) hp hq hpq
      simp only [smul_eq_mul] at h ⊢; convert h using 2; ring⟩)
    (fun n ↦ by simp [hχ₁_x₀ n])
    (fun n z ↦ hχ₁_nn n (-z))
    (fun n ↦ (integrable_map_measure (hχ₁_neg_cont n).aestronglyMeasurable
      measurable_neg.aemeasurable).mpr (by simpa [Function.comp_def] using hχ₁_intμ n))
    (fun n ↦ (integrable_map_measure (hχ₁_neg_cont n).aestronglyMeasurable
      measurable_neg.aemeasurable).mpr (by simpa [Function.comp_def] using hχ₁_intν n))
    (fun n ↦ by
      rw [integral_map measurable_neg.aemeasurable (hχ₁_neg_cont n).aestronglyMeasurable,
        integral_map measurable_neg.aemeasurable (hχ₁_neg_cont n).aestronglyMeasurable]
      simpa using hχ₁_gap n)
  exact ⟨M, hM0, fun n ↦ by simpa using hM n⟩

end Papers.arxiv_2310_14473
