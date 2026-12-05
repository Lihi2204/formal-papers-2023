module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v1), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# One-Step Stochastic Bounds for ALCOR (arXiv:2311.04600)

This module proves the Hilbert-space, `L²`-integrability, conditional-expectation orthogonality,
minibatch variance, and stochastic one-step descent bounds used in the convergence proof of ALCOR
(Appendix A.1, Appendix A.2, and Lemma `lem:onestep_bounding` of `arXiv:2311.04600v1`):

* `norm_sub_sq_le_young`: Young's inequality in real inner product spaces.
* `onestep_inner_bound_pointwise`: Pointwise inner product bound (`lem:onestep_bounding`).
* `memLp_comp_lipschitz`, `memLp_posPart_comp`, `integrable_norm_sq_of_memLp`,
  `integrable_inner_of_memLp`, `integral_inner_sub_condExp_eq_zero`, and
  `integral_norm_add_sq_of_condExp_zero`: `L²` closure and conditional expectation orthogonality.
* `minibatch_variance_bound`: Variance reduction for uncorrelated minibatch samples
  (`eq:minibatchvar`).
* `integral_onestep_expand`, `integral_h_sub_H_barLam_bound`, `integral_h_sub_barH_lam_bound`,
  `integral_onestep_inner_bound`, and `alcor_stronglyMeasurable_and_memLp`: One-step
  expectation estimates (`eq:onestep`, `eq:u:1`, `eq:u:2`, `eq:onestep_lastterm`,
  `eq:lyapunov_lastterm`, `lem:onestep_bounding`) and filtration adaptedness / `L²`-integrability
  of the Algorithm 1 iterates under standard Lean axioms.
-/

namespace Papers.arxiv_2311_04600

open MeasureTheory (StronglyMeasurable Measure)
open scoped InnerProductSpace BigOperators MeasureTheory

public section

/-! ### Young's Inequality and Pointwise One-Step Inner Product Bound -/

/-- Young's inequality for squared norms in a real inner product space
(`appendix/notation.tex:14`): `‖a - b‖² ≤ (1 + e) ‖a‖² + (1 + 1 / e) ‖b‖²` for `e > 0`. -/
theorem norm_sub_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ℝ} (he : 0 < e) (a b : E) :
    ‖a - b‖ ^ 2 ≤ (1 + e) * ‖a‖ ^ 2 + (1 + 1 / e) * ‖b‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖e • a + b‖ ^ 2 := sq_nonneg _
  have hadd : ‖e • a + b‖ ^ 2 = e ^ 2 * ‖a‖ ^ 2 + 2 * e * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos he, real_inner_smul_left]; ring
  have hsub : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  have hmul : e * ‖a - b‖ ^ 2 ≤ e * ((1 + e) * ‖a‖ ^ 2 + (1 + 1 / e) * ‖b‖ ^ 2) := by
    have hinv : e * (1 / e) = 1 := mul_one_div_cancel (ne_of_gt he)
    nlinarith [hnonneg, hadd, hsub, hinv]
  exact le_of_mul_le_mul_left hmul he

private lemma norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ℝ} (he : 0 < e) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + e) * ‖a‖ ^ 2 + (1 + 1 / e) * ‖b‖ ^ 2 := by
  simpa [sub_neg_eq_add, norm_neg] using norm_sub_sq_le_young he a (-b)

/-- Pointwise inner product bound underlying Lemma `lem:onestep_bounding`
(`appendix/conv.tex:99-107`, following Pethick et al. 2023 eq. (E.7) and (E.9)). -/
theorem onestep_inner_bound_pointwise {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L_F γ ρ ε₁ ε₂ α : ℝ} {Sstar : Set (EuclideanSpace ℝ (Fin N))}
    {lamStar barLam h : EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ‖F barLam - F (posPart h)‖ ≤ L_F * ‖barLam - posPart h‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hΔ : 0 ≤ 1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) (hα : 0 ≤ α) :
    -2 * α * ⟪h - operatorH F γ (posPart h), barLam - lamStar⟫_ℝ ≤
      α * (ε₁ + (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) / ε₂) *
        ‖h - operatorH F γ barLam‖ ^ 2 -
      (α / (1 + ε₂) * (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) + 2 * α * (ρ / γ)) *
        ‖h - operatorH F γ (posPart h)‖ ^ 2 := by
  set lam := posPart h
  set u := h - operatorH F γ lam
  set w := h - operatorH F γ barLam
  set d := barLam - lam
  set e := γ • (F barLam - F lam)
  set Δ := 1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)
  have hSplit : barLam - lamStar = d + (lam - lamStar) := by dsimp [d]; abel
  have hWMVI_bound : -2 * ⟪u, lam - lamStar⟫_ℝ ≤ -2 * (ρ / γ) * ‖u‖ ^ 2 := by
    have hv : γ⁻¹ • u ∈ inclusionOp F lam := resolvent_mem_inclusionOp F hγ h
    have hineq : ρ * ‖γ⁻¹ • u‖ ^ 2 ≤ ⟪γ⁻¹ • u, lam - lamStar⟫_ℝ :=
      (satisfiesWMVI_iff.mp hWMVI).2.2 lamStar hStar lam (γ⁻¹ • u) hv
    have hnorm : ‖γ⁻¹ • u‖ ^ 2 = γ⁻¹ ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, mul_pow]
    have hinner : ⟪γ⁻¹ • u, lam - lamStar⟫_ℝ = γ⁻¹ * ⟪u, lam - lamStar⟫_ℝ :=
      real_inner_smul_left u (lam - lamStar) γ⁻¹
    rw [hnorm, hinner] at hineq
    have hmul :
        2 * γ * (ρ * (γ⁻¹ ^ 2 * ‖u‖ ^ 2)) ≤ 2 * γ * (γ⁻¹ * ⟪u, lam - lamStar⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hineq (by linarith)
    have hγne : γ ≠ 0 := ne_of_gt hγ
    have hlhs : 2 * γ * (ρ * (γ⁻¹ ^ 2 * ‖u‖ ^ 2)) = 2 * (ρ / γ) * ‖u‖ ^ 2 := by
      field_simp [hγne]
    have hrhs : 2 * γ * (γ⁻¹ * ⟪u, lam - lamStar⟫_ℝ) = 2 * ⟪u, lam - lamStar⟫_ℝ := by
      field_simp [hγne]
    linarith
  have hu_eq : u = w + (d + e) := by
    dsimp [u, w, d, e]; rw [operatorH_def, operatorH_def, smul_sub]; abel
  have hd_bound : -2 * ⟪u, d⟫_ℝ ≤ ε₁ * ‖w‖ ^ 2 - Δ * ‖d + e‖ ^ 2 := by
    have hinner_u : ⟪u, d⟫_ℝ = ⟪w, d⟫_ℝ + ‖d‖ ^ 2 + ⟪e, d⟫_ℝ := by
      rw [hu_eq, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq]; ring
    have hwd : -2 * ⟪w, d⟫_ℝ ≤ ε₁ * ‖w‖ ^ 2 + (1 / ε₁) * ‖d‖ ^ 2 := by
      have hsq : 0 ≤ ‖ε₁ • w + d‖ ^ 2 := sq_nonneg _
      have hexp : ‖ε₁ • w + d‖ ^ 2 = ε₁ ^ 2 * ‖w‖ ^ 2 + 2 * ε₁ * ⟪w, d⟫_ℝ + ‖d‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε₁,
          real_inner_smul_left]; ring
      have hdiv : 0 ≤ ε₁ * (ε₁ * ‖w‖ ^ 2 + 2 * ⟪w, d⟫_ℝ + (1 / ε₁) * ‖d‖ ^ 2) := by
        have hε₁ne : ε₁ ≠ 0 := ne_of_gt hε₁
        calc 0 ≤ ε₁ ^ 2 * ‖w‖ ^ 2 + 2 * ε₁ * ⟪w, d⟫_ℝ + ‖d‖ ^ 2 := by linarith
          _ = ε₁ * (ε₁ * ‖w‖ ^ 2 + 2 * ⟪w, d⟫_ℝ + (1 / ε₁) * ‖d‖ ^ 2) := by field_simp [hε₁ne]
      linarith [nonneg_of_mul_nonneg_right hdiv hε₁]
    have he_norm : ‖e‖ ≤ (γ * L_F) * ‖d‖ := by
      dsimp [e, d]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hLip (le_of_lt hγ)
    have hde_sq : ‖e‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      have hγLF_nn : 0 ≤ γ * L_F := mul_nonneg (le_of_lt hγ) hLF
      have hsq1 : ‖e‖ ^ 2 ≤ ((γ * L_F) * ‖d‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg e]) he_norm
      have hγLF_sq : (γ * L_F) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖d‖]
    have hde_lower : (1 - γ * L_F) * ‖d‖ ≤ ‖d + e‖ := by
      have htri : ‖d‖ ≤ ‖d + e‖ + ‖e‖ := by
        calc ‖d‖ = ‖(d + e) - e‖ := by abel_nf
          _ ≤ ‖d + e‖ + ‖e‖ := norm_sub_le (d + e) e
      linarith
    have hde_sq_lower : (1 - γ * L_F) ^ 2 * ‖d‖ ^ 2 ≤ ‖d + e‖ ^ 2 := by
      have h1 : 0 ≤ (1 - γ * L_F) * ‖d‖ :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt hγLF)) (norm_nonneg d)
      nlinarith [sq_le_sq' (by linarith) hde_lower]
    have h1Δ_pos : 0 < 1 - Δ := by
      dsimp [Δ]; linarith [div_pos one_pos (mul_pos hε₁ (sq_pos_of_pos (sub_pos.mpr hγLF)))]
    have h1Δ_bound : (1 / ε₁) * ‖d‖ ^ 2 ≤ (1 - Δ) * ‖d + e‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hde_sq_lower (le_of_lt h1Δ_pos)
      have hne : (1 - γ * L_F) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγLF)
      have hε₁ne : ε₁ ≠ 0 := ne_of_gt hε₁
      have hlhs : (1 - Δ) * ((1 - γ * L_F) ^ 2 * ‖d‖ ^ 2) = (1 / ε₁) * ‖d‖ ^ 2 := by
        dsimp [Δ]; field_simp [hne, hε₁ne]; ring
      linarith
    have hnorm_add : ‖d + e‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪e, d⟫_ℝ + ‖e‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm d e]
    linarith
  have huw_eq : u - w = d + e := by rw [hu_eq]; abel
  have hYoung_uw : -Δ * ‖d + e‖ ^ 2 ≤ (Δ / ε₂) * ‖w‖ ^ 2 - (Δ / (1 + ε₂)) * ‖u‖ ^ 2 := by
    have hY := norm_add_sq_le_young (inv_pos.mpr hε₂) w (u - w)
    have hwu : w + (u - w) = u := by abel
    rw [hwu, one_div, inv_inv] at hY
    have h1ε₂ : 0 < 1 + ε₂ := by linarith
    have hε₂ne : ε₂ ≠ 0 := ne_of_gt hε₂
    have h1ε₂ne : 1 + ε₂ ≠ 0 := ne_of_gt h1ε₂
    have hdiv : (1 / (1 + ε₂)) * ‖u‖ ^ 2 ≤ (1 / ε₂) * ‖w‖ ^ 2 + ‖u - w‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hY (le_of_lt (inv_pos.mpr h1ε₂))
      have hcoef1 : (1 + ε₂⁻¹) * (1 + ε₂)⁻¹ = 1 / ε₂ := by field_simp [hε₂ne, h1ε₂ne]; ring
      have hcoef2 : (1 + ε₂) * (1 + ε₂)⁻¹ = 1 := mul_inv_cancel₀ h1ε₂ne
      have hrewrite : ((1 + ε₂⁻¹) * ‖w‖ ^ 2 + (1 + ε₂) * ‖u - w‖ ^ 2) * (1 + ε₂)⁻¹ =
          ((1 + ε₂⁻¹) * (1 + ε₂)⁻¹) * ‖w‖ ^ 2 + ((1 + ε₂) * (1 + ε₂)⁻¹) * ‖u - w‖ ^ 2 := by
        ring
      rw [hrewrite, hcoef1, hcoef2, one_mul, mul_comm (‖u‖ ^ 2) _, ← one_div] at hmul; exact hmul
    have hneg : -‖d + e‖ ^ 2 ≤ (1 / ε₂) * ‖w‖ ^ 2 - (1 / (1 + ε₂)) * ‖u‖ ^ 2 := by
      rw [← huw_eq]; linarith
    have hmulΔ := mul_le_mul_of_nonneg_left hneg hΔ
    linarith [show Δ * (-‖d + e‖ ^ 2) = -Δ * ‖d + e‖ ^ 2 by ring,
      show Δ * ((1 / ε₂) * ‖w‖ ^ 2 - (1 / (1 + ε₂)) * ‖u‖ ^ 2) =
        (Δ / ε₂) * ‖w‖ ^ 2 - (Δ / (1 + ε₂)) * ‖u‖ ^ 2 by ring]
  have hcombined : -2 * ⟪u, barLam - lamStar⟫_ℝ ≤
      (ε₁ + Δ / ε₂) * ‖w‖ ^ 2 - (Δ / (1 + ε₂) + 2 * (ρ / γ)) * ‖u‖ ^ 2 := by
    rw [hSplit, inner_add_right]; linarith
  have hmulα := mul_le_mul_of_nonneg_left hcombined hα
  linarith [
    show α * (-2 * ⟪u, barLam - lamStar⟫_ℝ) = -2 * α * ⟪u, barLam - lamStar⟫_ℝ by ring,
    show α * ((ε₁ + Δ / ε₂) * ‖w‖ ^ 2 - (Δ / (1 + ε₂) + 2 * (ρ / γ)) * ‖u‖ ^ 2) =
      α * (ε₁ + Δ / ε₂) * ‖w‖ ^ 2 - (α / (1 + ε₂) * Δ + 2 * α * (ρ / γ)) * ‖u‖ ^ 2 by
      ring]

/-! ### `L²` Closure and Conditional Expectation Orthogonality -/

/-- Composition of an `L²` random vector with a globally Lipschitz map on `ℝ^N` stays in `L²`
under a probability measure. -/
theorem memLp_comp_lipschitz {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L_F : ℝ}
    (hLF : 0 ≤ L_F) (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    {X : Ω → EuclideanSpace ℝ (Fin N)} (hX : MeasureTheory.MemLp X 2 P) :
    MeasureTheory.MemLp (fun ω => F (X ω)) 2 P := by
  have hF_lip : LipschitzWith (Real.toNNReal L_F) F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal L_F hLF] using hLip x y
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => F (X ω)) P :=
    hF_lip.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hX_sq : MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) P :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hdom : MeasureTheory.Integrable (fun ω => 2 * (L_F ^ 2 * ‖X ω‖ ^ 2 + ‖F 0‖ ^ 2)) P :=
    ((hX_sq.const_mul (L_F ^ 2)).add (MeasureTheory.integrable_const (‖F 0‖ ^ 2))).const_mul 2
  have hsq_int : MeasureTheory.Integrable (fun ω => ‖F (X ω)‖ ^ 2) P := by
    refine hdom.mono' ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
      (Filter.Eventually.of_forall fun ω => ?_)
    have htri : ‖F (X ω)‖ ≤ L_F * ‖X ω‖ + ‖F 0‖ := by
      have h0 := hLip (X ω) 0
      rw [sub_zero] at h0
      calc
        ‖F (X ω)‖ = ‖(F (X ω) - F 0) + F 0‖ := by abel_nf
        _ ≤ ‖F (X ω) - F 0‖ + ‖F 0‖ := norm_add_le _ _
        _ ≤ L_F * ‖X ω‖ + ‖F 0‖ := by linarith
    have hnn : 0 ≤ ‖F (X ω)‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq1 : ‖F (X ω)‖ ^ 2 ≤ (L_F * ‖X ω‖ + ‖F 0‖) ^ 2 := by nlinarith
    have hsq2 : (L_F * ‖X ω‖ + ‖F 0‖) ^ 2 ≤ 2 * (L_F ^ 2 * ‖X ω‖ ^ 2 + ‖F 0‖ ^ 2) := by
      nlinarith [sq_nonneg (L_F * ‖X ω‖ - ‖F 0‖)]
    exact hsq1.trans hsq2
  exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int

private lemma memLp_posPart_of_memLp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin N)}
    (hX : MeasureTheory.MemLp X 2 P) :
    MeasureTheory.MemLp (fun ω => posPart (X ω)) 2 P := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => posPart (X ω)) P :=
    continuous_posPart.comp_aestronglyMeasurable hX.aestronglyMeasurable
  refine hX.of_le_mul (c := (1 : ℝ)) hmeas (Filter.Eventually.of_forall fun ω => ?_)
  have h0 : posPart (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
    ext i; simp [posPart_apply]
  have hle := norm_posPart_sub_le (X ω) 0
  rw [h0, sub_zero, sub_zero] at hle
  simpa using hle

/-- Componentwise positive part `posPart` preserves `L²`-integrability. -/
theorem memLp_posPart_comp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin N)} (hX : MeasureTheory.MemLp X 2 P) :
    MeasureTheory.MemLp (fun ω => posPart (X ω)) 2 P :=
  memLp_posPart_of_memLp hX

/-- The squared norm `‖X‖²` of an `L²` random vector is integrable. -/
theorem integrable_norm_sq_of_memLp {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → E} (hX : MeasureTheory.MemLp X 2 P) :
    MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) P :=
  (MeasureTheory.memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX

/-- The pointwise inner product `⟨X, Y⟩` of two `L²` random vectors is integrable. -/
theorem integrable_inner_of_memLp {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X Y : Ω → E}
    (hX : MeasureTheory.MemLp X 2 P) (hY : MeasureTheory.MemLp Y 2 P) :
    MeasureTheory.Integrable (fun ω => ⟪X ω, Y ω⟫_ℝ) P := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun ω => ⟪X ω, Y ω⟫_ℝ) P :=
    hX.aestronglyMeasurable.inner hY.aestronglyMeasurable
  have hdom : MeasureTheory.Integrable (fun ω => (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) / 2) P :=
    ((integrable_norm_sq_of_memLp hX).add (integrable_norm_sq_of_memLp hY)).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪X ω, Y ω⟫_ℝ| ≤ ‖X ω‖ * ‖Y ω‖ := abs_real_inner_le_norm (X ω) (Y ω)
  have ham : ‖X ω‖ * ‖Y ω‖ ≤ (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]
  exact hcs.trans ham

/-- Orthogonality to conditional expectation residuals: if `X` and `Z = E[Y | m']` are
`m'`-strongly measurable and `X, Y, Z ∈ L²`, then `E[⟨X, Y - Z⟩] = 0`. -/
theorem integral_inner_sub_condExp_eq_zero {N : ℕ} {Ω : Type*} {m' : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] (hm : m' ≤ m) {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X Y Z : Ω → EuclideanSpace ℝ (Fin N)}
    (hXm : StronglyMeasurable[m'] X) (hX : MeasureTheory.MemLp X 2 P)
    (hY : MeasureTheory.MemLp Y 2 P)
    (hZm : StronglyMeasurable[m'] Z) (hZ : MeasureTheory.MemLp Z 2 P)
    (hCond : MeasureTheory.condExp m' P Y =ᵐ[P] Z) :
    ∫ ω, ⟪X ω, Y ω - Z ω⟫_ℝ ∂P = 0 := by
  set W : Ω → EuclideanSpace ℝ (Fin N) := fun ω => Y ω - Z ω
  have hW : MeasureTheory.MemLp W 2 P := hY.sub hZ
  have hW_int : MeasureTheory.Integrable W P := hW.integrable one_le_two
  have hY_int : MeasureTheory.Integrable Y P := hY.integrable one_le_two
  have hZ_int : MeasureTheory.Integrable Z P := hZ.integrable one_le_two
  have hXW_int : MeasureTheory.Integrable (fun ω => ⟪X ω, W ω⟫_ℝ) P :=
    integrable_inner_of_memLp hX hW
  have hpull : MeasureTheory.condExp m' P (fun ω => ⟪X ω, W ω⟫_ℝ) =ᵐ[P]
      fun ω => ⟪X ω, MeasureTheory.condExp m' P W ω⟫_ℝ :=
    MeasureTheory.condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hXm hXW_int hW_int
  have hcondW : MeasureTheory.condExp m' P W =ᵐ[P] 0 := by
    have hsub : MeasureTheory.condExp m' P W =ᵐ[P]
        MeasureTheory.condExp m' P Y - MeasureTheory.condExp m' P Z :=
      MeasureTheory.condExp_sub hY_int hZ_int m'
    have hZZ : MeasureTheory.condExp m' P Z = Z :=
      MeasureTheory.condExp_of_stronglyMeasurable hm hZm hZ_int
    filter_upwards [hsub, hCond] with ω hω1 hω2
    simp only [Pi.sub_apply, Pi.zero_apply] at hω1 ⊢
    rw [hω1, hω2, hZZ, sub_self]
  have hzero : MeasureTheory.condExp m' P (fun ω => ⟪X ω, W ω⟫_ℝ) =ᵐ[P] 0 := by
    filter_upwards [hpull, hcondW] with ω hω1 hω2
    simp only [Pi.zero_apply] at hω2 ⊢
    rw [hω1, hω2, inner_zero_right]
  have hint :
      ∫ ω, MeasureTheory.condExp m' P (fun ω => ⟪X ω, W ω⟫_ℝ) ω ∂P =
        ∫ ω, ⟪X ω, W ω⟫_ℝ ∂P :=
    MeasureTheory.integral_condExp hm
  rw [← hint, MeasureTheory.integral_congr_ae hzero]
  simp

/-- Conditional variance / Pythagorean identity: if `X` and `Z = E[Y | m']` are `m'`-strongly
measurable and `X, Y, Z ∈ L²`, then `E[‖X + (Y - Z)‖²] = E[‖X‖²] + E[‖Y - Z‖²]`. -/
theorem integral_norm_add_sq_of_condExp_zero {N : ℕ} {Ω : Type*} {m' : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] (hm : m' ≤ m) {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X Y Z : Ω → EuclideanSpace ℝ (Fin N)}
    (hXm : StronglyMeasurable[m'] X) (hX : MeasureTheory.MemLp X 2 P)
    (hY : MeasureTheory.MemLp Y 2 P)
    (hZm : StronglyMeasurable[m'] Z) (hZ : MeasureTheory.MemLp Z 2 P)
    (hCond : MeasureTheory.condExp m' P Y =ᵐ[P] Z) :
    ∫ ω, ‖X ω + (Y ω - Z ω)‖ ^ 2 ∂P =
      ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω - Z ω‖ ^ 2 ∂P := by
  have hW : MeasureTheory.MemLp (fun ω => Y ω - Z ω) 2 P := hY.sub hZ
  have hXsq : MeasureTheory.Integrable (fun ω => ‖X ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hX
  have hWsq : MeasureTheory.Integrable (fun ω => ‖Y ω - Z ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hW
  have hXW : MeasureTheory.Integrable (fun ω => 2 * ⟪X ω, Y ω - Z ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hX hW).const_mul 2
  have hexp :
      (fun ω => ‖X ω + (Y ω - Z ω)‖ ^ 2) =
        fun ω => (‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω - Z ω⟫_ℝ) + ‖Y ω - Z ω‖ ^ 2 := by
    ext ω
    exact norm_add_sq_real (X ω) (Y ω - Z ω)
  rw [hexp,
    MeasureTheory.integral_add (f := fun ω => ‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω - Z ω⟫_ℝ)
      (g := fun ω => ‖Y ω - Z ω‖ ^ 2) (hXsq.add hXW) hWsq,
    MeasureTheory.integral_add (f := fun ω => ‖X ω‖ ^ 2)
      (g := fun ω => 2 * ⟪X ω, Y ω - Z ω⟫_ℝ) hXsq hXW,
    MeasureTheory.integral_const_mul,
    integral_inner_sub_condExp_eq_zero hm hXm hX hY hZm hZ hCond, mul_zero, add_zero]

/-! ### Minibatch Variance Bound -/

/-- Minibatch variance reduction (`eq:minibatchvar`, `appendix/conv.tex:77-80`): for `B > 0`
pairwise orthogonal zero-mean errors each with second moment at most `σ²`, the sample average
`sampleAvgF` has second moment at most `σ² / B`. -/
theorem minibatch_variance_bound {N B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (hB : 0 < B)
    {μ : Ω → EuclideanSpace ℝ (Fin N)} {X : Fin B → Ω → EuclideanSpace ℝ (Fin N)} {σ : ℝ}
    (hMem : ∀ j, MeasureTheory.MemLp (fun ω => X j ω - μ ω) 2 P)
    (hOrth : ∀ i j, i ≠ j → ∫ ω, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ ∂P = 0)
    (hVar : ∀ j, ∫ ω, ‖X j ω - μ ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖sampleAvgF (fun j => X j ω) - μ ω‖ ^ 2 ∂P ≤ σ ^ 2 / B := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
  have hdiff : ∀ ω, sampleAvgF (fun j => X j ω) - μ ω =
      ((B : ℝ)⁻¹) • ∑ j : Fin B, (X j ω - μ ω) := by
    intro ω
    rw [sampleAvgF_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ B (μ ω), smul_sub, smul_smul,
      inv_mul_cancel₀ hB_ne, one_smul]
  have hexpand : ∀ ω, ‖sampleAvgF (fun j => X j ω) - μ ω‖ ^ 2 =
      ((B : ℝ)⁻¹) ^ 2 * ∑ i : Fin B, ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ := by
    intro ω
    rw [hdiff ω, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hB_pos, mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact inner_sum _ _ _
  simp_rw [hexpand, MeasureTheory.integral_const_mul]
  have hint_inner : ∀ i j : Fin B,
      MeasureTheory.Integrable (fun ω => ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ) P :=
    fun i j => integrable_inner_of_memLp (hMem i) (hMem j)
  have hint_sum_inner : ∀ i : Fin B,
      MeasureTheory.Integrable (fun ω => ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ) P := by
    intro i
    have heq : (fun ω => ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ) =
        ∑ j : Fin B, fun ω => ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ := by
      ext ω; simp
    rw [heq]
    exact MeasureTheory.integrable_finsetSum' Finset.univ fun j _ => hint_inner i j
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint_sum_inner i]
  have hrow : ∀ i : Fin B,
      (∫ ω, ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ ∂P) ≤ σ ^ 2 := by
    intro i
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ => hint_inner i j,
      Finset.sum_eq_single i]
    · simpa only [real_inner_self_eq_norm_sq] using hVar i
    · intro j _ hji
      exact hOrth i j (Ne.symm hji)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_le :
      (∑ i : Fin B, ∫ ω, ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ ∂P) ≤
        (B : ℝ) * σ ^ 2 := by
    calc
      (∑ i : Fin B, ∫ ω, ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ ∂P)
          ≤ ∑ _i : Fin B, σ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = (B : ℝ) * σ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    ((B : ℝ)⁻¹) ^ 2 * ∑ i : Fin B, ∫ ω, ∑ j : Fin B, ⟪X i ω - μ ω, X j ω - μ ω⟫_ℝ ∂P
        ≤ ((B : ℝ)⁻¹) ^ 2 * ((B : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / B := by field_simp [hB_ne]

/-- `sampleAvgF` preserves `StronglyMeasurable` with respect to any sub-σ-algebra `m'`. -/
theorem stronglyMeasurable_sampleAvgF {N B : ℕ} {Ω : Type*} {m' : MeasurableSpace Ω}
    {X : Fin B → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : ∀ j, StronglyMeasurable[m'] (X j)) :
    StronglyMeasurable[m'] (fun ω => sampleAvgF (fun j => X j ω)) := by
  have hsum : ∀ s : Finset (Fin B),
      StronglyMeasurable[m'] (fun ω => ∑ j ∈ s, X j ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MeasureTheory.stronglyMeasurable_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hX a).add ih
  have heq : (fun ω => sampleAvgF (fun j => X j ω)) =
      ((B : ℝ)⁻¹) • (fun ω => ∑ j : Fin B, X j ω) := by
    ext ω; simp [sampleAvgF_def]
  rw [heq]
  exact (hsum Finset.univ).const_smul ((B : ℝ)⁻¹)

/-- `sampleAvgF` preserves `L²`-integrability. -/
theorem memLp_sampleAvgF {N B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Fin B → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : ∀ j, MeasureTheory.MemLp (X j) 2 P) :
    MeasureTheory.MemLp (fun ω => sampleAvgF (fun j => X j ω)) 2 P := by
  have hsum : MeasureTheory.MemLp (fun ω => ∑ j : Fin B, X j ω) 2 P :=
    MeasureTheory.memLp_finsetSum Finset.univ fun j _ => hX j
  have heq : (fun ω => sampleAvgF (fun j => X j ω)) =
      ((B : ℝ)⁻¹) • (fun ω => ∑ j : Fin B, X j ω) := by
    ext ω; simp [sampleAvgF_def]
  rw [heq]
  exact hsum.const_smul ((B : ℝ)⁻¹)

/-- Conditional expectation of a finite minibatch sample average equals the common conditional
expectation whenever `0 < B`. -/
theorem condExp_sampleAvgF {N B : ℕ} {Ω : Type*} {m' : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (hB : 0 < B)
    {μ : Ω → EuclideanSpace ℝ (Fin N)} {X : Fin B → Ω → EuclideanSpace ℝ (Fin N)}
    (hInt : ∀ j, MeasureTheory.Integrable (X j) P)
    (hCond : ∀ j, MeasureTheory.condExp m' P (X j) =ᵐ[P] μ) :
    MeasureTheory.condExp m' P (fun ω => sampleAvgF (fun j => X j ω)) =ᵐ[P] μ := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
  have hfun : (fun ω => sampleAvgF (fun j => X j ω)) =
      ((B : ℝ)⁻¹) • (∑ j : Fin B, X j) := by
    ext ω
    simp [sampleAvgF_def, Finset.sum_apply]
  have hsum : MeasureTheory.condExp m' P (∑ j : Fin B, X j) =ᵐ[P]
      ∑ j : Fin B, MeasureTheory.condExp m' P (X j) :=
    MeasureTheory.condExp_finsetSum (fun j _ => hInt j) m'
  have hsmul : MeasureTheory.condExp m' P (((B : ℝ)⁻¹) • (∑ j : Fin B, X j)) =ᵐ[P]
      ((B : ℝ)⁻¹) • MeasureTheory.condExp m' P (∑ j : Fin B, X j) :=
    MeasureTheory.condExp_smul (B : ℝ)⁻¹ (∑ j : Fin B, X j) m'
  have hAll : ∀ᵐ ω ∂P, ∀ j : Fin B, MeasureTheory.condExp m' P (X j) ω = μ ω :=
    MeasureTheory.ae_all_iff.mpr hCond
  rw [hfun]
  filter_upwards [hsmul, hsum, hAll] with ω h1 h2 h3
  rw [h1]
  simp only [Pi.smul_apply, h2, Finset.sum_apply]
  have hsum_eq : (∑ j : Fin B, MeasureTheory.condExp m' P (X j) ω) = (B : ℝ) • μ ω := by
    calc (∑ j : Fin B, MeasureTheory.condExp m' P (X j) ω)
        = ∑ _j : Fin B, μ ω := Finset.sum_congr rfl fun j _ => h3 j
      _ = (B : ℝ) • μ ω := by simp [Nat.cast_smul_eq_nsmul]
  rw [hsum_eq, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]

/-! ### Stochastic One-Step Descent Bounds and Iterates Adaptedness -/

/-- Quadratic expansion of the iterate distance (`eq:onestep`, `appendix/conv.tex:43-45`). -/
theorem integral_onestep_expand {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {γ α : ℝ} {lamStar : EuclideanSpace ℝ (Fin N)}
    {barLamNext barLam h lam G : Ω → EuclideanSpace ℝ (Fin N)}
    (hNext : ∀ ω, barLamNext ω = barLam ω - α • (h ω - lam ω - γ • G ω))
    (hBarLam : MeasureTheory.MemLp barLam 2 P) (hH : MeasureTheory.MemLp h 2 P)
    (hLam : MeasureTheory.MemLp lam 2 P) (hG : MeasureTheory.MemLp G 2 P) :
    ∫ ω, ‖barLamNext ω - lamStar‖ ^ 2 ∂P =
      ∫ ω, ‖barLam ω - lamStar‖ ^ 2 ∂P -
        2 * α * ∫ ω, ⟪h ω - (lam ω + γ • G ω), barLam ω - lamStar⟫_ℝ ∂P +
        α ^ 2 * ∫ ω, ‖h ω - (lam ω + γ • G ω)‖ ^ 2 ∂P := by
  set U : Ω → EuclideanSpace ℝ (Fin N) := fun ω => barLam ω - lamStar
  set V : Ω → EuclideanSpace ℝ (Fin N) := fun ω => h ω - (lam ω + γ • G ω)
  have hU : MeasureTheory.MemLp U 2 P := hBarLam.sub (MeasureTheory.memLp_const lamStar)
  have hV : MeasureTheory.MemLp V 2 P := hH.sub (hLam.add (hG.const_smul γ))
  have hUsq : MeasureTheory.Integrable (fun ω => ‖U ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hU
  have hVsq : MeasureTheory.Integrable (fun ω => α ^ 2 * ‖V ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp hV).const_mul (α ^ 2)
  have hUV : MeasureTheory.Integrable (fun ω => 2 * α * ⟪V ω, U ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hV hU).const_mul (2 * α)
  have hexp : (fun ω => ‖barLamNext ω - lamStar‖ ^ 2) =
      fun ω => (‖U ω‖ ^ 2 - 2 * α * ⟪V ω, U ω⟫_ℝ) + α ^ 2 * ‖V ω‖ ^ 2 := by
    ext ω
    have hvec : barLamNext ω - lamStar = U ω - α • V ω := by
      rw [hNext ω]
      dsimp [U, V]
      abel_nf
    rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (U ω) (V ω)]
    ring
  rw [hexp, MeasureTheory.integral_add (f := fun ω => ‖U ω‖ ^ 2 - 2 * α * ⟪V ω, U ω⟫_ℝ)
      (g := fun ω => α ^ 2 * ‖V ω‖ ^ 2) (hUsq.sub hUV) hVsq,
    MeasureTheory.integral_sub (f := fun ω => ‖U ω‖ ^ 2) (g := fun ω => 2 * α * ⟪V ω, U ω⟫_ℝ)
      hUsq hUV,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Bound on `E[‖h^k - H(λ̄^k)‖²]` in terms of the previous residual, iterate increment,
and oracle variance (`eq:u:1` and `eq:u:2`, `appendix/conv.tex:50-75`). -/
theorem integral_h_sub_H_barLam_bound {N : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] (hm : m₀ ≤ m) {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L_F γ α e σkSq : ℝ}
    {h hPrev barLam barLamPrev barG : Ω → EuclideanSpace ℝ (Fin N)}
    (he : 0 < e) (hLF : 0 ≤ L_F) (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hh : ∀ ω, h ω = barLam ω + γ • barG ω +
      (1 - α) • (hPrev ω - barLamPrev ω - γ • barG ω))
    (hBarLam_m : StronglyMeasurable[m₀] barLam)
    (hBarLam : MeasureTheory.MemLp barLam 2 P)
    (hBarLamPrev_m : StronglyMeasurable[m₀] barLamPrev)
    (hBarLamPrev : MeasureTheory.MemLp barLamPrev 2 P)
    (hhPrev_m : StronglyMeasurable[m₀] hPrev) (hhPrev : MeasureTheory.MemLp hPrev 2 P)
    (hbarG : MeasureTheory.MemLp barG 2 P)
    (hCond : MeasureTheory.condExp m₀ P barG =ᵐ[P] fun ω => F (barLam ω))
    (hVar : ∫ ω, ‖barG ω - F (barLam ω)‖ ^ 2 ∂P ≤ σkSq) :
    ∫ ω, ‖h ω - operatorH F γ (barLam ω)‖ ^ 2 ∂P ≤
      (1 + e) * (1 - α) ^ 2 * ∫ ω, ‖hPrev ω - operatorH F γ (barLamPrev ω)‖ ^ 2 ∂P +
      (1 + 1 / e) * (1 - α) ^ 2 * L_F ^ 2 * γ ^ 2 *
        ∫ ω, ‖barLam ω - barLamPrev ω‖ ^ 2 ∂P +
      γ ^ 2 * α ^ 2 * σkSq := by
  have hF_lip : LipschitzWith (Real.toNNReal L_F) F :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [dist_eq_norm, Real.coe_toNNReal L_F hLF] using hLip x y
  have hF_barLam_m : StronglyMeasurable[m₀] (fun ω => F (barLam ω)) :=
    hF_lip.continuous.comp_stronglyMeasurable hBarLam_m
  have hF_barLam : MeasureTheory.MemLp (fun ω => F (barLam ω)) 2 P :=
    memLp_comp_lipschitz hLF hLip hBarLam
  have hF_barLamPrev : MeasureTheory.MemLp (fun ω => F (barLamPrev ω)) 2 P :=
    memLp_comp_lipschitz hLF hLip hBarLamPrev
  set X : Ω → EuclideanSpace ℝ (Fin N) :=
    fun ω => (1 - α) • (hPrev ω - barLamPrev ω - γ • F (barLam ω))
  set Y : Ω → EuclideanSpace ℝ (Fin N) := fun ω => (α * γ) • barG ω
  set Z : Ω → EuclideanSpace ℝ (Fin N) := fun ω => (α * γ) • F (barLam ω)
  have hXm : StronglyMeasurable[m₀] X :=
    (hhPrev_m.sub hBarLamPrev_m |>.sub (hF_barLam_m.const_smul γ)).const_smul (1 - α)
  have hX : MeasureTheory.MemLp X 2 P :=
    (hhPrev.sub hBarLamPrev |>.sub (hF_barLam.const_smul γ)).const_smul (1 - α)
  have hY : MeasureTheory.MemLp Y 2 P := hbarG.const_smul (α * γ)
  have hZm : StronglyMeasurable[m₀] Z := hF_barLam_m.const_smul (α * γ)
  have hZ : MeasureTheory.MemLp Z 2 P := hF_barLam.const_smul (α * γ)
  have hCondYZ : MeasureTheory.condExp m₀ P Y =ᵐ[P] Z := by
    have hsmul : MeasureTheory.condExp m₀ P Y =ᵐ[P]
        fun ω => (α * γ) • MeasureTheory.condExp m₀ P barG ω :=
      MeasureTheory.condExp_smul (α * γ) barG m₀
    filter_upwards [hsmul, hCond] with ω hω1 hω2
    dsimp [Z]; rw [hω1, hω2]
  have hsplit_eq : (fun ω => ‖h ω - operatorH F γ (barLam ω)‖ ^ 2) =
      fun ω => ‖X ω + (Y ω - Z ω)‖ ^ 2 := by
    ext ω; congr 2; rw [hh ω, operatorH_def]; dsimp [X, Y, Z]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have horth := integral_norm_add_sq_of_condExp_zero hm hXm hX hY hZm hZ hCondYZ
  have hX_norm : ∫ ω, ‖X ω‖ ^ 2 ∂P =
      (1 - α) ^ 2 * ∫ ω, ‖hPrev ω - barLamPrev ω - γ • F (barLam ω)‖ ^ 2 ∂P := by
    have heq : (fun ω => ‖X ω‖ ^ 2) =
        fun ω => (1 - α) ^ 2 * ‖hPrev ω - barLamPrev ω - γ • F (barLam ω)‖ ^ 2 := by
      ext ω; dsimp [X]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq, MeasureTheory.integral_const_mul]
  have hYZ_norm : ∫ ω, ‖Y ω - Z ω‖ ^ 2 ∂P =
      γ ^ 2 * α ^ 2 * ∫ ω, ‖barG ω - F (barLam ω)‖ ^ 2 ∂P := by
    have heq : (fun ω => ‖Y ω - Z ω‖ ^ 2) =
        fun ω => (γ ^ 2 * α ^ 2) * ‖barG ω - F (barLam ω)‖ ^ 2 := by
      ext ω; dsimp [Y, Z]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [heq, MeasureTheory.integral_const_mul]
  have hres1 : MeasureTheory.MemLp (fun ω => hPrev ω - operatorH F γ (barLamPrev ω)) 2 P := by
    have heq : (fun ω => hPrev ω - operatorH F γ (barLamPrev ω)) =
        fun ω => hPrev ω - (barLamPrev ω + γ • F (barLamPrev ω)) := by
      ext ω; rw [operatorH_def]
    rw [heq]; exact hhPrev.sub (hBarLamPrev.add (hF_barLamPrev.const_smul γ))
  have hres2 : MeasureTheory.MemLp (fun ω => barLam ω - barLamPrev ω) 2 P :=
    hBarLam.sub hBarLamPrev
  have hres0 : MeasureTheory.MemLp (fun ω => hPrev ω - barLamPrev ω - γ • F (barLam ω)) 2 P :=
    hhPrev.sub hBarLamPrev |>.sub (hF_barLam.const_smul γ)
  have hpt_young : ∀ ω, ‖hPrev ω - barLamPrev ω - γ • F (barLam ω)‖ ^ 2 ≤
      (1 + e) * ‖hPrev ω - operatorH F γ (barLamPrev ω)‖ ^ 2 +
      (1 + 1 / e) * L_F ^ 2 * γ ^ 2 * ‖barLam ω - barLamPrev ω‖ ^ 2 := by
    intro ω
    have hid : hPrev ω - barLamPrev ω - γ • F (barLam ω) =
        (hPrev ω - operatorH F γ (barLamPrev ω)) - γ • (F (barLam ω) - F (barLamPrev ω)) := by
      rw [operatorH_def, smul_sub]; abel
    have hY0 := norm_sub_sq_le_young he (hPrev ω - operatorH F γ (barLamPrev ω))
      (γ • (F (barLam ω) - F (barLamPrev ω)))
    rw [← hid] at hY0
    have hF_sq : ‖γ • (F (barLam ω) - F (barLamPrev ω))‖ ^ 2 ≤
        L_F ^ 2 * γ ^ 2 * ‖barLam ω - barLamPrev ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h1 := hLip (barLam ω) (barLamPrev ω)
      have hlip_sq : ‖F (barLam ω) - F (barLamPrev ω)‖ ^ 2 ≤
          (L_F * ‖barLam ω - barLamPrev ω‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (F (barLam ω) - F (barLamPrev ω))]) h1
      calc γ ^ 2 * ‖F (barLam ω) - F (barLamPrev ω)‖ ^ 2
          ≤ γ ^ 2 * (L_F * ‖barLam ω - barLamPrev ω‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg γ)
        _ = L_F ^ 2 * γ ^ 2 * ‖barLam ω - barLamPrev ω‖ ^ 2 := by ring
    have hcoef_nn : 0 ≤ 1 + 1 / e := by positivity
    nlinarith [hY0, hF_sq, hcoef_nn]
  have hint0 := integrable_norm_sq_of_memLp hres0
  have hint1 := (integrable_norm_sq_of_memLp hres1).const_mul (1 + e)
  have hint2 := (integrable_norm_sq_of_memLp hres2).const_mul ((1 + 1 / e) * L_F ^ 2 * γ ^ 2)
  have hint12 : MeasureTheory.Integrable
      (fun ω => (1 + e) * ‖hPrev ω - operatorH F γ (barLamPrev ω)‖ ^ 2 +
        (1 + 1 / e) * L_F ^ 2 * γ ^ 2 * ‖barLam ω - barLamPrev ω‖ ^ 2) P := hint1.add hint2
  have hint_young :
      ∫ ω, ‖hPrev ω - barLamPrev ω - γ • F (barLam ω)‖ ^ 2 ∂P ≤
        (1 + e) * ∫ ω, ‖hPrev ω - operatorH F γ (barLamPrev ω)‖ ^ 2 ∂P +
        (1 + 1 / e) * L_F ^ 2 * γ ^ 2 * ∫ ω, ‖barLam ω - barLamPrev ω‖ ^ 2 ∂P := by
    have hmono := MeasureTheory.integral_mono hint0 hint12 hpt_young
    rwa [MeasureTheory.integral_add
        (f := fun ω => (1 + e) * ‖hPrev ω - operatorH F γ (barLamPrev ω)‖ ^ 2)
        (g := fun ω => (1 + 1 / e) * L_F ^ 2 * γ ^ 2 * ‖barLam ω - barLamPrev ω‖ ^ 2)
        hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have h1α_bound := mul_le_mul_of_nonneg_left hint_young (sq_nonneg (1 - α))
  have hvar_bound := mul_le_mul_of_nonneg_left hVar (mul_nonneg (sq_nonneg γ) (sq_nonneg α))
  rw [hsplit_eq, horth, hX_norm, hYZ_norm]; linarith [h1α_bound, hvar_bound]

/-- Conditional variance bound for the stochastic residual `h^k - (λ^k + γ G^k)`
(`eq:onestep_lastterm` and `eq:lyapunov_lastterm`, `appendix/conv.tex:82-96`). -/
theorem integral_h_sub_barH_lam_bound {N : ℕ} {Ω : Type*} {m₁ : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] (hm : m₁ ≤ m) {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {γ σkSq : ℝ} {h lam G : Ω → EuclideanSpace ℝ (Fin N)}
    (hh_m : StronglyMeasurable[m₁] h) (hh : MeasureTheory.MemLp h 2 P)
    (hlam_m : StronglyMeasurable[m₁] lam) (hlam : MeasureTheory.MemLp lam 2 P)
    (hG : MeasureTheory.MemLp G 2 P)
    (hCond : MeasureTheory.condExp m₁ P G =ᵐ[P] fun ω => F (lam ω))
    (hVar : ∫ ω, ‖G ω - F (lam ω)‖ ^ 2 ∂P ≤ σkSq) :
    ∫ ω, ‖h ω - (lam ω + γ • G ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖h ω - operatorH F γ (lam ω)‖ ^ 2 ∂P + γ ^ 2 * σkSq := by
  set F_lam : Ω → EuclideanSpace ℝ (Fin N) := MeasureTheory.condExp m₁ P G
  have hF_lam_m : StronglyMeasurable[m₁] F_lam := MeasureTheory.stronglyMeasurable_condExp
  have hF_lam : MeasureTheory.MemLp F_lam 2 P := hG.condExp one_le_two
  set X : Ω → EuclideanSpace ℝ (Fin N) := fun ω => h ω - (lam ω + γ • F_lam ω)
  set Y : Ω → EuclideanSpace ℝ (Fin N) := fun ω => (-γ) • G ω
  set Z : Ω → EuclideanSpace ℝ (Fin N) := fun ω => (-γ) • F_lam ω
  have hXm : StronglyMeasurable[m₁] X := hh_m.sub (hlam_m.add (hF_lam_m.const_smul γ))
  have hX : MeasureTheory.MemLp X 2 P := hh.sub (hlam.add (hF_lam.const_smul γ))
  have hY : MeasureTheory.MemLp Y 2 P := hG.const_smul (-γ)
  have hZm : StronglyMeasurable[m₁] Z := hF_lam_m.const_smul (-γ)
  have hZ : MeasureTheory.MemLp Z 2 P := hF_lam.const_smul (-γ)
  have hCondYZ : MeasureTheory.condExp m₁ P Y =ᵐ[P] Z := MeasureTheory.condExp_smul (-γ) G m₁
  have hsplit_eq : (fun ω => ‖h ω - (lam ω + γ • G ω)‖ ^ 2) =
      fun ω => ‖X ω + (Y ω - Z ω)‖ ^ 2 := by
    ext ω; congr 2; dsimp [X, Y, Z]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have horth := integral_norm_add_sq_of_condExp_zero hm hXm hX hY hZm hZ hCondYZ
  have hX_ae : (fun ω => ‖X ω‖ ^ 2) =ᵐ[P] fun ω => ‖h ω - operatorH F γ (lam ω)‖ ^ 2 := by
    filter_upwards [hCond] with ω hω; dsimp [X]; rw [operatorH_def, hω]
  have hYZ_ae :
      (fun ω => ‖Y ω - Z ω‖ ^ 2) =ᵐ[P] fun ω => γ ^ 2 * ‖G ω - F (lam ω)‖ ^ 2 := by
    filter_upwards [hCond] with ω hω
    dsimp [Y, Z]; rw [hω, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  rw [hsplit_eq, horth, MeasureTheory.integral_congr_ae hX_ae,
    MeasureTheory.integral_congr_ae hYZ_ae, MeasureTheory.integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hVar (sq_nonneg γ)]

/-- Expectation form of Lemma `lem:onestep_bounding` (`appendix/conv.tex:99-107`). -/
theorem integral_onestep_inner_bound {N : ℕ} {Ω : Type*} {m₁ : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] (hm : m₁ ≤ m) {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L_F γ ρ ε₁ ε₂ α : ℝ} {Sstar : Set (EuclideanSpace ℝ (Fin N))}
    {lamStar : EuclideanSpace ℝ (Fin N)}
    {barLam h G : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hΔ : 0 ≤ 1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) (hα : 0 ≤ α)
    (hBarLam_m : StronglyMeasurable[m₁] barLam)
    (hBarLam : MeasureTheory.MemLp barLam 2 P) (hh : MeasureTheory.MemLp h 2 P)
    (hG : MeasureTheory.MemLp G 2 P)
    (hCond : MeasureTheory.condExp m₁ P G =ᵐ[P] fun ω => F (posPart (h ω))) :
    -2 * α * ∫ ω, ⟪h ω - (posPart (h ω) + γ • G ω), barLam ω - lamStar⟫_ℝ ∂P ≤
      α * (ε₁ + (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) / ε₂) *
        ∫ ω, ‖h ω - operatorH F γ (barLam ω)‖ ^ 2 ∂P -
      (α / (1 + ε₂) * (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) + 2 * α * (ρ / γ)) *
        ∫ ω, ‖h ω - operatorH F γ (posPart (h ω))‖ ^ 2 ∂P := by
  set lam : Ω → EuclideanSpace ℝ (Fin N) := fun ω => posPart (h ω)
  have hlam : MeasureTheory.MemLp lam 2 P := memLp_posPart_comp hh
  have hFlam := memLp_comp_lipschitz hLF hLip hlam
  have hFbarLam := memLp_comp_lipschitz hLF hLip hBarLam
  have hBarLamStar : MeasureTheory.MemLp (fun ω => barLam ω - lamStar) 2 P :=
    hBarLam.sub (MeasureTheory.memLp_const lamStar)
  have hBarLamStar_m : StronglyMeasurable[m₁] (fun ω => barLam ω - lamStar) :=
    hBarLam_m.sub MeasureTheory.stronglyMeasurable_const
  have hResLam : MeasureTheory.MemLp (fun ω => h ω - operatorH F γ (lam ω)) 2 P := by
    have heq : (fun ω => h ω - operatorH F γ (lam ω)) =
        fun ω => h ω - (lam ω + γ • F (lam ω)) := by ext ω; rw [operatorH_def]
    rw [heq]; exact hh.sub (hlam.add (hFlam.const_smul γ))
  have hResBarLam : MeasureTheory.MemLp (fun ω => h ω - operatorH F γ (barLam ω)) 2 P := by
    have heq : (fun ω => h ω - operatorH F γ (barLam ω)) =
        fun ω => h ω - (barLam ω + γ • F (barLam ω)) := by ext ω; rw [operatorH_def]
    rw [heq]; exact hh.sub (hBarLam.add (hFbarLam.const_smul γ))
  have hNoise : MeasureTheory.MemLp (fun ω => γ • (G ω - F (lam ω))) 2 P :=
    (hG.sub hFlam).const_smul γ
  have hNoise_zero : ∫ ω, ⟪γ • (G ω - F (lam ω)), barLam ω - lamStar⟫_ℝ ∂P = 0 := by
    set Z : Ω → EuclideanSpace ℝ (Fin N) := MeasureTheory.condExp m₁ P G
    have horth := integral_inner_sub_condExp_eq_zero hm hBarLamStar_m hBarLamStar hG
      MeasureTheory.stronglyMeasurable_condExp (hG.condExp one_le_two) Filter.EventuallyEq.rfl
    have hae : (fun ω => ⟪γ • (G ω - F (lam ω)), barLam ω - lamStar⟫_ℝ) =ᵐ[P]
        fun ω => γ * ⟪barLam ω - lamStar, G ω - Z ω⟫_ℝ := by
      filter_upwards [hCond] with ω hω
      rw [hω, real_inner_smul_left, real_inner_comm (G ω - F (lam ω)) (barLam ω - lamStar)]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul, horth, mul_zero]
  have hlhs_eq : ∫ ω, ⟪h ω - (lam ω + γ • G ω), barLam ω - lamStar⟫_ℝ ∂P =
      ∫ ω, ⟪h ω - operatorH F γ (lam ω), barLam ω - lamStar⟫_ℝ ∂P := by
    have hsplit : (fun ω => ⟪h ω - (lam ω + γ • G ω), barLam ω - lamStar⟫_ℝ) =
        fun ω => ⟪h ω - operatorH F γ (lam ω), barLam ω - lamStar⟫_ℝ -
          ⟪γ • (G ω - F (lam ω)), barLam ω - lamStar⟫_ℝ := by
      ext ω; rw [← inner_sub_left]; congr 1; rw [operatorH_def, smul_sub]; abel
    rw [hsplit, MeasureTheory.integral_sub (integrable_inner_of_memLp hResLam hBarLamStar)
      (integrable_inner_of_memLp hNoise hBarLamStar), hNoise_zero, sub_zero]
  set c₁ := α * (ε₁ + (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) / ε₂)
  set c₂ := α / (1 + ε₂) * (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) + 2 * α * (ρ / γ)
  have hint_lhs := (integrable_inner_of_memLp hResLam hBarLamStar).const_mul (-2 * α)
  have hint_rhs1 := (integrable_norm_sq_of_memLp hResBarLam).const_mul c₁
  have hint_rhs2 := (integrable_norm_sq_of_memLp hResLam).const_mul c₂
  have hint_rhs12 : MeasureTheory.Integrable
      (fun ω => c₁ * ‖h ω - operatorH F γ (barLam ω)‖ ^ 2 -
        c₂ * ‖h ω - operatorH F γ (lam ω)‖ ^ 2) P := hint_rhs1.sub hint_rhs2
  have hpt : ∀ ω,
      -2 * α * ⟪h ω - operatorH F γ (lam ω), barLam ω - lamStar⟫_ℝ ≤
        c₁ * ‖h ω - operatorH F γ (barLam ω)‖ ^ 2 -
        c₂ * ‖h ω - operatorH F γ (lam ω)‖ ^ 2 := by
    intro ω
    exact onestep_inner_bound_pointwise hLF hγ hγLF (hLip (barLam ω) (lam ω))
      hWMVI hStar hε₁ hε₂ hΔ hα
  have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs12 hpt
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub
      (f := fun ω => c₁ * ‖h ω - operatorH F γ (barLam ω)‖ ^ 2)
      (g := fun ω => c₂ * ‖h ω - operatorH F γ (lam ω)‖ ^ 2)
      hint_rhs1 hint_rhs2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  simpa only [hlhs_eq, lam] using hmono

/-- Inductive measurability and `L²`-integrability of Algorithm 1 iterates along a filtration
`ℱ` (`appendix/conv.tex:29-33`). -/
theorem alcor_stronglyMeasurable_and_memLp {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} (ℱ : MeasureTheory.Filtration ℕ m)
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N))
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P) (k : ℕ) :
    StronglyMeasurable[ℱ (2 * k)] (alcorBarLamPrev α γ barG G barLamInit hInit k) ∧
      MeasureTheory.MemLp (alcorBarLamPrev α γ barG G barLamInit hInit k) 2 P ∧
    StronglyMeasurable[ℱ (2 * k)] (alcorBarLam α γ barG G barLamInit hInit k) ∧
      MeasureTheory.MemLp (alcorBarLam α γ barG G barLamInit hInit k) 2 P ∧
    StronglyMeasurable[ℱ (2 * k)] (alcorHPrev α γ barG G barLamInit hInit k) ∧
      MeasureTheory.MemLp (alcorHPrev α γ barG G barLamInit hInit k) 2 P ∧
    StronglyMeasurable[ℱ (2 * k + 1)] (alcorH α γ barG G barLamInit hInit k) ∧
      MeasureTheory.MemLp (alcorH α γ barG G barLamInit hInit k) 2 P ∧
    StronglyMeasurable[ℱ (2 * k + 1)] (alcorLam α γ barG G barLamInit hInit k) ∧
      MeasureTheory.MemLp (alcorLam α γ barG G barLamInit hInit k) 2 P := by
  set bP := alcorBarLamPrev α γ barG G barLamInit hInit
  set bL := alcorBarLam α γ barG G barLamInit hInit
  set hP := alcorHPrev α γ barG G barLamInit hInit
  set hK := alcorH α γ barG G barLamInit hInit
  set lamK := alcorLam α γ barG G barLamInit hInit
  have step_h_lam : ∀ j,
      StronglyMeasurable[ℱ (2 * j)] (bP j) → MeasureTheory.MemLp (bP j) 2 P →
      StronglyMeasurable[ℱ (2 * j)] (bL j) → MeasureTheory.MemLp (bL j) 2 P →
      StronglyMeasurable[ℱ (2 * j)] (hP j) → MeasureTheory.MemLp (hP j) 2 P →
      StronglyMeasurable[ℱ (2 * j + 1)] (hK j) ∧ MeasureTheory.MemLp (hK j) 2 P ∧
      StronglyMeasurable[ℱ (2 * j + 1)] (lamK j) ∧ MeasureTheory.MemLp (lamK j) 2 P := by
    intro j hblp_m hblp hbl_m hbl hhp_m hhp
    have hm : ℱ (2 * j) ≤ ℱ (2 * j + 1) := ℱ.mono (by omega)
    have hHeq : hK j = fun ω => bL j ω + γ • barG j ω +
        (1 - α j) • (hP j ω - bP j ω - γ • barG j ω) :=
      funext fun ω => alcorH_eq α γ barG G barLamInit hInit j ω
    have hH_m : StronglyMeasurable[ℱ (2 * j + 1)] (hK j) := by
      rw [hHeq]
      exact ((hbl_m.mono hm).add ((hbarG_m j).const_smul γ)).add
        ((((hhp_m.mono hm).sub (hblp_m.mono hm)).sub
          ((hbarG_m j).const_smul γ)).const_smul (1 - α j))
    have hH : MeasureTheory.MemLp (hK j) 2 P := by
      rw [hHeq]
      exact (hbl.add ((hbarG j).const_smul γ)).add
        (((hhp.sub hblp).sub ((hbarG j).const_smul γ)).const_smul (1 - α j))
    have hLameq : lamK j = fun ω => posPart (hK j ω) :=
      funext fun ω => alcorLam_eq α γ barG G barLamInit hInit j ω
    have hLam_m : StronglyMeasurable[ℱ (2 * j + 1)] (lamK j) := by
      rw [hLameq]; exact continuous_posPart.comp_stronglyMeasurable hH_m
    have hLam : MeasureTheory.MemLp (lamK j) 2 P := by
      rw [hLameq]; exact memLp_posPart_of_memLp hH
    exact ⟨hH_m, hH, hLam_m, hLam⟩
  have hprefix : ∀ j,
      StronglyMeasurable[ℱ (2 * j)] (bP j) ∧ MeasureTheory.MemLp (bP j) 2 P ∧
      StronglyMeasurable[ℱ (2 * j)] (bL j) ∧ MeasureTheory.MemLp (bL j) 2 P ∧
      StronglyMeasurable[ℱ (2 * j)] (hP j) ∧ MeasureTheory.MemLp (hP j) 2 P := by
    intro j
    induction j with
    | zero =>
      have h1 : bP 0 = barLamInit :=
        funext fun ω => alcorBarLamPrev_zero α γ barG G barLamInit hInit ω
      have h2 : bL 0 = barLamInit :=
        funext fun ω => alcorBarLam_zero α γ barG G barLamInit hInit ω
      have h3 : hP 0 = hInit := funext fun ω => alcorHPrev_zero α γ barG G barLamInit hInit ω
      rw [mul_zero, h1, h2, h3]
      exact ⟨hBarLamInit_m, hBarLamInit, hBarLamInit_m, hBarLamInit, hHInit_m, hHInit⟩
    | succ j ih =>
      rcases ih with ⟨hblp_m, hblp, hbl_m, hbl, hhp_m, hhp⟩
      rcases step_h_lam j hblp_m hblp hbl_m hbl hhp_m hhp with ⟨hH_m, hH, hLam_m, hLam⟩
      have hm0 : ℱ (2 * j) ≤ ℱ (2 * (j + 1)) := ℱ.mono (by omega)
      have hm1 : ℱ (2 * j + 1) ≤ ℱ (2 * (j + 1)) := ℱ.mono (by omega)
      have hblp_eq : bP (j + 1) = bL j :=
        funext fun ω => alcorBarLamPrev_succ α γ barG G barLamInit hInit j ω
      have hhp_eq : hP (j + 1) = hK j :=
        funext fun ω => alcorHPrev_succ α γ barG G barLamInit hInit j ω
      have hbl_eq : bL (j + 1) = fun ω =>
          bL j ω - α j • (hK j ω - lamK j ω - γ • G j ω) :=
        funext fun ω => alcorBarLam_succ α γ barG G barLamInit hInit j ω
      have hbl_next_m : StronglyMeasurable[ℱ (2 * (j + 1))] (bL (j + 1)) := by
        rw [hbl_eq]
        have hG_m' : StronglyMeasurable[ℱ (2 * (j + 1))] (G j) := by
          simpa [Nat.mul_add] using hG_m j
        exact (hbl_m.mono hm0).sub ((((hH_m.mono hm1).sub (hLam_m.mono hm1)).sub
          (hG_m'.const_smul γ)).const_smul (α j))
      have hbl_next : MeasureTheory.MemLp (bL (j + 1)) 2 P := by
        rw [hbl_eq]
        exact hbl.sub (((hH.sub hLam).sub ((hG j).const_smul γ)).const_smul (α j))
      refine ⟨?_, ?_, hbl_next_m, hbl_next, ?_, ?_⟩
      · rw [hblp_eq]; exact hbl_m.mono hm0
      · rw [hblp_eq]; exact hbl
      · rw [hhp_eq]; exact hH_m.mono hm1
      · rw [hhp_eq]; exact hH
  rcases hprefix k with ⟨hblp_m, hblp, hbl_m, hbl, hhp_m, hhp⟩
  rcases step_h_lam k hblp_m hblp hbl_m hbl hhp_m hhp with ⟨hH_m, hH, hLam_m, hLam⟩
  exact ⟨hblp_m, hblp, hbl_m, hbl, hhp_m, hhp, hH_m, hH, hLam_m, hLam⟩

end

end Papers.arxiv_2311_04600
