/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Saddle-Point Examples, Errata Counterexamples, Euler–Lagrange, and Appendix A Existence

Complements `Papers.arxiv_2303_07175.Basic` with errata counterexamples
(`saddleNESS_state_dep_counterexample`, `saddleNESS_degenerate_top_counterexample`), quadratic and
plasticity examples (`bQuad`, `hasFDerivAt_quadEnergy`, `isDissipPotential_quad`, `dissipConj_quad`,
`bFun_quad_eq`, `convexOn_bQuad_right`, `concaveOn_bQuad_left`, `isGlobalSaddle_bQuad_zero_iff`,
`bQuad_saddle_value_eq_neg_sInf`, `isGlobalSaddle_bQuad_iff`, `isGlobalSaddle_bQuad_of_eq`,
`plasticityR`, `plasticityRStar`, `isDissipPotential_plasticityR`, `hasFDerivAt_plasticityEnergy`,
`dissipConj_plasticityR`, `isGlobalSaddle_plasticity_iff`, `exists_multiple_saddle_plasticity`),
Euler–Lagrange and perturbed gradient systems (`bFun_hasFDerivAt_of_neg_deriv`,
`eulerLagrange_neg_deriv_iff`, `eulerLagrange_neg_deriv_eval_iff`, `bPerturbed`,
`perturbed_eulerLagrange`, `perturbed_sign_mismatch_counterexample`), and Appendix A existence
results (`saddles_minmax_le`, `saddle_minmax_eq`, `saddle_duality_gap_example_tanh`,
`no_saddle_with_zero_gap_example`, `saddle_segment_constancy`, `exists_saddleOn_reflexive_banach`,
`exists_saddle_reflexive_banach`, `existsUnique_saddleOn_reflexive_banach`,
`existsUnique_saddle_reflexive_banach`).

## Source correspondence (from `NESS_saddle20231005.ltx`)
- `\eqref{eq:calLquadr}` (ltx:688–697, 730–738): `bQuad`, `bFun_quad_eq`,
  `isGlobalSaddle_bQuad_iff`, `bQuad_saddle_value_eq_neg_sInf`.
- `\eqref{eq:ExaPlast}` (ltx:741–753): `plasticityR`, `plasticityRStar`,
  `dissipConj_plasticityR`, `isGlobalSaddle_plasticity_iff`, `exists_multiple_saddle_plasticity`.
- `\label{le:EulLag}` & perturbed GS (ltx:806–873): `bFun_hasFDerivAt_of_neg_deriv`,
  `eulerLagrange_neg_deriv_iff`, `bPerturbed`, `perturbed_eulerLagrange`.
- `\label{se:Saddles}` (`\label{le:SimpleFactsSP}`, ltx:2662–2743):
  `saddles_minmax_le`, `saddle_minmax_eq`, `saddle_duality_gap_example_tanh`,
  `no_saddle_with_zero_gap_example`, `saddle_segment_constancy`,
  `exists_saddle_reflexive_banach`, `existsUnique_saddle_reflexive_banach`.

## Formalization Notes
1. `\label{th:SaddleNESS}`(a) (ltx:764–769): `saddleNESS_degenerate_top_counterexample` (`⇒`)
   and `saddleNESS_state_dep_counterexample` (`⇐`).
2. Perturbed gradient systems (ltx:842–871): `perturbed_sign_mismatch_counterexample` shows the
   sign mismatch in ltx:842–843; `bPerturbed` uses `+⟨ξ, V(u)⟩ + ⟨DE(u), V(u)⟩`
   (`perturbed_eulerLagrange`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2303_07175

/-! ### SaddleNESS errata counterexamples -/

section SaddleNESSErrata

private lemma abs_mul_sub_sq_le (r σ ν : ℝ) (hν : 0 < ν) (v : ℝ) :
    r * v - (σ * |v| + (ν / 2) * v ^ 2) ≤ (1 / (2 * ν)) * (max (|r| - σ) 0) ^ 2 := by
  set m := max (|r| - σ) 0
  have hrv : r * v ≤ |r| * |v| := (le_abs_self _).trans_eq (abs_mul r v)
  have hm_le : |r| - σ ≤ m := le_max_left _ _
  have h1 : r * v - σ * |v| ≤ m * |v| := by nlinarith [abs_nonneg v]
  have h2 : m * |v| - (ν / 2) * v ^ 2 =
      (1 / (2 * ν)) * m ^ 2 - (ν / 2) * (|v| - m / ν) ^ 2 := by
    rw [← sq_abs v]; field_simp; ring
  have h3 : 0 ≤ (ν / 2) * (|v| - m / ν) ^ 2 := by positivity
  linarith

private lemma convexOn_abs_add_sq {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun v : ℝ ↦ α * |v| + β * v ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have ha2 : a - a ^ 2 = a * b := by nlinarith [hab]
    have hb2 : b - b ^ 2 = a * b := by nlinarith [hab]
    have h1 : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a - a ^ 2) * x ^ 2 + (b - b ^ 2) * y ^ 2 - 2 * a * b * x * y := by ring
        _ = a * b * x ^ 2 + a * b * y ^ 2 - 2 * a * b * x * y := by rw [ha2, hb2]
        _ = a * b * (x - y) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  simp only [smul_eq_mul]
  nlinarith

/-- Smooth state-dependent counterexample disproving the unguarded converse `⇐` of
`\ref{th:SaddleNESS}`(a): $\mathcal{R}(u, v) = \frac{|v|}{1+u^2} + \frac{1}{2}v^2$ and
$\mathcal{E} \equiv 0$ satisfy the conditions at $(0, 1)$, yet
$\mathfrak{B}(1, 1) = \frac{1}{8} > 0$. -/
theorem saddleNESS_state_dep_counterexample :
    let R : ℝ → ℝ → EReal := fun u v ↦ ((|v| / (1 + u ^ 2) + (1 / 2 : ℝ) * v ^ 2 : ℝ) : EReal)
    let DE : ℝ → StrongDual ℝ ℝ := 0
    let ξBar : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    IsDissipPotential R ∧
      dissipConj R 0 ξBar = 0 ∧
      dissipConj R 0 (-DE 0) ≠ ⊤ ∧
      (∀ u : ℝ, dissipConj R 0 (-DE 0) ≤ dissipConj R u (-DE u)) ∧
      ¬ IsGlobalSaddle (bFun R DE) 0 ξBar := by
  let R : ℝ → ℝ → EReal := fun u v ↦ ((|v| / (1 + u ^ 2) + (1 / 2 : ℝ) * v ^ 2 : ℝ) : EReal)
  let DE : ℝ → StrongDual ℝ ℝ := 0
  let ξBar : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hR : IsDissipPotential R := by
    refine ⟨fun u v ↦ EReal.coe_nonneg.mpr (by positivity), fun u ↦ by simp [R], fun u ↦ ?_,
      fun u ↦ ?_⟩
    · refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
      exact (continuous_abs.div_const (1 + u ^ 2)).add (continuous_const.mul (continuous_pow 2))
    · have hconv := convexOn_abs_add_sq (α := (1 + u ^ 2)⁻¹) (β := (1 / 2 : ℝ))
        (by positivity) (by norm_num)
      simpa only [Set.mem_univ, ite_true, div_eq_inv_mul, R] using
        TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv
  have hξBar_0 : dissipConj R 0 ξBar = 0 := by
    refine le_antisymm ?_ (dissipConj_nonneg hR 0 ξBar)
    rw [dissipConj_apply]
    refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ ?_
    rw [TauCeti.strongDualPairing_apply]
    simp only [ξBar, ContinuousLinearMap.id_apply, R, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      div_one, ← EReal.coe_sub]
    rw [EReal.coe_nonpos]
    have hle := abs_mul_sub_sq_le 1 1 1 zero_lt_one v
    norm_num at hle ⊢
    linarith
  have hDE_eq : ∀ u : ℝ, -DE u = 0 := fun u ↦ by simp [DE]
  have hDE_0 : dissipConj R 0 (-DE 0) = 0 := by rw [hDE_eq 0, dissipConj_zero hR 0]
  have hmin : ∀ u : ℝ, dissipConj R 0 (-DE 0) ≤ dissipConj R u (-DE u) := fun u ↦ by
    rw [hDE_0]; exact dissipConj_nonneg hR u (-DE u)
  have hnot_saddle : ¬ IsGlobalSaddle (bFun R DE) 0 ξBar := by
    intro hs
    rw [isGlobalSaddle_iff] at hs
    have hle := (hs 1 ξBar).1
    have hb0 : bFun R DE 0 ξBar = 0 := by rw [bFun_apply, hξBar_0, hDE_0, sub_zero]
    have h1_ge : ((1 / 8 : ℝ) : EReal) ≤ bFun R DE 1 ξBar := by
      rw [bFun_apply, hDE_eq 1, dissipConj_zero hR 1, sub_zero, dissipConj_apply]
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (R 1) (1 / 2 : ℝ) ξBar
      rw [TauCeti.strongDualPairing_apply] at hsub
      refine le_trans ?_ hsub
      simp only [ξBar, ContinuousLinearMap.id_apply, R, one_pow, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      norm_num
    have hcontr := h1_ge.trans (hle.trans_eq hb0)
    rw [EReal.coe_nonpos] at hcontr
    norm_num at hcontr
  exact ⟨hR, hξBar_0, by rw [hDE_0]; exact EReal.zero_ne_top, hmin, hnot_saddle⟩

/-- Degenerate `⊤`-slope counterexample showing `\ref{th:SaddleNESS}`(a) `⇒` fails if
$\mathcal{R}^*(u, -\mathrm{D}\mathcal{E}(u)) = \top$ everywhere. -/
theorem saddleNESS_degenerate_top_counterexample :
    let R : ℝ → ℝ → EReal := fun _ _ ↦ 0
    let DE : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let ξBar : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    IsDissipPotential R ∧ IsGlobalSaddle (bFun R DE) 0 ξBar ∧ dissipConj R 0 ξBar ≠ 0 := by
  let R : ℝ → ℝ → EReal := fun _ _ ↦ 0
  let DE : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let ξBar : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hR : IsDissipPotential R :=
    ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ ↦ lowerSemicontinuous_const, fun _ ↦ by
      have hconv : ConvexOn ℝ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
      simpa only [Set.mem_univ, ite_true, EReal.coe_zero] using
        TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv⟩
  have htop : ∀ (u : ℝ) (ξ : StrongDual ℝ ℝ), ξ ≠ 0 → dissipConj R u ξ = ⊤ := by
    intro u ξ hne
    rw [dissipConj_apply]
    refine eq_top_iff.mpr (EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_)
    have hξ1 : ξ 1 ≠ 0 := fun h0 ↦ hne (ContinuousLinearMap.ext fun x ↦ by
      have hx : x = x • (1 : ℝ) := by simp
      rw [hx, map_smul, h0, smul_zero, zero_apply])
    let v : ℝ := (|r| + 1) / ξ 1
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (R u) v ξ
    rw [TauCeti.strongDualPairing_apply] at hsub
    refine le_trans ?_ hsub
    have hxv : ξ v = |r| + 1 := by
      have hv : v = v • (1 : ℝ) := by simp
      rw [hv, map_smul, smul_eq_mul, div_mul_cancel₀ _ hξ1]
    simp only [R, sub_zero, hxv, EReal.coe_le_coe_iff]
    linarith [le_abs_self r]
  have hξ_top : dissipConj R 0 ξBar = ⊤ := htop 0 ξBar (fun h0 ↦ by
    have := congrArg (fun f : StrongDual ℝ ℝ ↦ f 1) h0; simp [ξBar] at this)
  have hDE_top : ∀ u : ℝ, dissipConj R u (-DE u) = ⊤ := fun u ↦ htop u (-DE u) (fun h0 ↦ by
    have := congrArg (fun f : StrongDual ℝ ℝ ↦ f 1) h0; simp [DE] at this)
  have hbot : ∀ u ξ, bFun R DE u ξ = ⊥ := fun u ξ ↦ by
    rw [bFun_apply, hDE_top u]; exact EReal.sub_top _
  refine ⟨hR, isGlobalSaddle_iff.mpr fun u ξ ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hbot u ξBar, hbot 0 ξBar]
  · rw [hbot 0 ξBar, hbot 0 ξ]
  · rw [hξ_top]; exact EReal.top_ne_zero

end SaddleNESSErrata

/-! ### Quadratic example (`\eqref{eq:calLquadr}`) and plasticity example (`\eqref{eq:ExaPlast}`) -/

section Examples

section Quadratic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The quadratic B-function `\eqref{eq:calLquadr}`:
$\mathfrak{B}_{\mathrm{quad}}(u, \xi) = \frac{1}{2}\langle \xi, \mathbb{K}\xi\rangle
- \frac{1}{2}\langle \mathbb{A}u - \ell, \mathbb{K}(\mathbb{A}u - \ell)\rangle$. -/
def bQuad (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X) (ℓ : StrongDual ℝ X)
    (u : X) (ξ : StrongDual ℝ X) : ℝ :=
  (1 / 2 : ℝ) * ξ (K ξ) - (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))

/-- Definitional equality for `bQuad`. -/
theorem bQuad_def (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X) (ℓ : StrongDual ℝ X)
    (u : X) (ξ : StrongDual ℝ X) :
    bQuad A K ℓ u ξ = (1 / 2 : ℝ) * ξ (K ξ) - (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ)) := rfl

/-- Pointwise evaluation formula for `bQuad`. -/
@[grind =]
theorem bQuad_apply (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X) (ℓ : StrongDual ℝ X)
    (u : X) (ξ : StrongDual ℝ X) :
    bQuad A K ℓ u ξ = (1 / 2 : ℝ) * ξ (K ξ) - (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ)) := rfl

/-- Fréchet derivative of $\mathcal{E}_{\mathrm{Q}}(u) =
\frac{1}{2}\langle \mathbb{A}u, u\rangle - \langle \ell, u\rangle$ for symmetric $\mathbb{A}$. -/
theorem hasFDerivAt_quadEnergy {A : X →L[ℝ] StrongDual ℝ X} (hAsym : ∀ u v, A u v = A v u)
    (ℓ : StrongDual ℝ X) (u : X) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * A x x - ℓ x) (A u - ℓ) u := by
  have hAA : HasFDerivAt (fun x ↦ A x x) ((2 : ℝ) • A u) u := by
    have hraw := A.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)
    dsimp only [id_eq] at hraw
    have hderiv : A.precompR X u (ContinuousLinearMap.id ℝ X) +
        A.precompL X (ContinuousLinearMap.id ℝ X) u = (2 : ℝ) • A u := by
      ext v; simp [hAsym u v, two_mul]
    rwa [hderiv] at hraw
  have hhalf : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * A x x) (A u) u := by
    convert hAA.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  exact hhalf.sub ℓ.hasFDerivAt

private lemma convex_quadratic_pairing {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hpos : ∀ x, 0 ≤ B x x)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    B (a • x + b • y) (a • x + b • y) ≤ a * B x x + b * B y y := by
  have h1 : a = a ^ 2 + a * b := by nlinarith [hab]
  have h2 : b = b ^ 2 + a * b := by nlinarith [hab]
  have hx : a * B x x = (a ^ 2 + a * b) * B x x := by rw [← h1]
  have hy : b * B y y = (b ^ 2 + a * b) * B y y := by rw [← h2]
  have hdiff : a * B x x + b * B y y - B (a • x + b • y) (a • x + b • y) =
      a * b * B (x - y) (x - y) := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hmul : 0 ≤ a * b * B (x - y) (x - y) := mul_nonneg (mul_nonneg ha hb) (hpos (x - y))
  linarith

/-- For positive `K : StrongDual ℝ X ≃L[ℝ] X`, `(u, v) ↦ (1/2) * (K.symm v) v` satisfies
`IsDissipPotential`. -/
theorem isDissipPotential_quad (K : StrongDual ℝ X ≃L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) :
    IsDissipPotential (fun (_ : X) (v : X) ↦ (((1 / 2 : ℝ) * K.symm v v : ℝ) : EReal)) := by
  refine ⟨fun _ v ↦ ?_, fun _ ↦ by simp, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · refine EReal.coe_nonneg.mpr (mul_nonneg (by norm_num) ?_)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hKpos (K.symm v)
  · refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
    have hB : IsBoundedBilinearMap ℝ (fun p : StrongDual ℝ X × X ↦ p.1 p.2) :=
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).isBoundedBilinearMap
    exact continuous_const.mul (hB.continuous.comp
      ((K.symm.toContinuousLinearMap.continuous).prodMk continuous_id))
  · have hconv : ConvexOn ℝ Set.univ (fun v : X ↦ (1 / 2 : ℝ) * K.symm v v) := by
      let B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ (K.symm v : X →ₗ[ℝ] ℝ)
          map_add' := fun v w ↦ by ext z; simp
          map_smul' := fun c v ↦ by ext z; simp }
      refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
      have hpos_B : ∀ v, 0 ≤ B v v := fun v ↦ by
        simpa only [B, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply] using hKpos (K.symm v)
      have hineq := convex_quadratic_pairing B hpos_B v₁ v₂ ha hb hab
      have hscaled := mul_le_mul_of_nonneg_left hineq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
        smul_eq_mul] at hscaled ⊢
      linarith
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv

/-- Dual conjugate of the quadratic dissipation potential for symmetric positive `K`. -/
theorem dissipConj_quad (K : StrongDual ℝ X ≃L[ℝ] X)
    (hKsym : ∀ ξ η : StrongDual ℝ X, ξ (K η) = η (K ξ))
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) (u : X) (ξ : StrongDual ℝ X) :
    dissipConj (fun (_ : X) (v : X) ↦ (((1 / 2 : ℝ) * K.symm v v : ℝ) : EReal)) u ξ =
      (((1 / 2 : ℝ) * ξ (K ξ) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [dissipConj_apply]
    refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ ?_
    rw [TauCeti.strongDualPairing_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    set η : StrongDual ℝ X := K.symm v
    have hv : v = K η := (K.apply_symm_apply v).symm
    rw [hv]
    have hdiff : 0 ≤ (ξ - η) (K (ξ - η)) := hKpos (ξ - η)
    simp only [map_sub, sub_apply] at hdiff
    have hsym := hKsym ξ η
    linarith
  · rw [dissipConj_apply]
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (fun v ↦ (((1 / 2 : ℝ) * K.symm v v : ℝ) : EReal)) (K ξ) ξ
    rw [TauCeti.strongDualPairing_apply, K.symm_apply_apply, ← EReal.coe_sub] at hsub
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hsub

/-- Compatibility of `bFun` with `bQuad` under quadratic energy and dissipation. -/
theorem bFun_quad_eq (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X ≃L[ℝ] X)
    (hKsym : ∀ ξ η : StrongDual ℝ X, ξ (K η) = η (K ξ))
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) (ℓ : StrongDual ℝ X)
    (u : X) (ξ : StrongDual ℝ X) :
    bFun (fun (_ : X) (v : X) ↦ (((1 / 2 : ℝ) * K.symm v v : ℝ) : EReal))
      (fun x ↦ A x - ℓ) u ξ = (bQuad A K.toContinuousLinearMap ℓ u ξ : EReal) := by
  rw [bFun_apply, dissipConj_quad K hKsym hKpos, dissipConj_quad K hKsym hKpos, bQuad_apply]
  norm_cast
  simp only [map_neg, neg_apply, neg_neg]

private def dualKBilinear (K : StrongDual ℝ X →L[ℝ] X) :
    StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X →ₗ[ℝ] ℝ :=
  { toFun := fun ξ ↦
      { toFun := fun η ↦ ξ (K η)
        map_add' := fun η₁ η₂ ↦ by simp
        map_smul' := fun c η ↦ by simp }
    map_add' := fun ξ₁ ξ₂ ↦ by ext η; simp
    map_smul' := fun c ξ ↦ by ext η; simp }

/-- Convexity of `bQuad A K ℓ u ·` for positive `K`. -/
theorem convexOn_bQuad_right (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) (ℓ : StrongDual ℝ X) (u : X) :
    ConvexOn ℝ Set.univ (fun ξ ↦ bQuad A K ℓ u ξ) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  have hineq := convex_quadratic_pairing (dualKBilinear K) hKpos ξ₁ ξ₂ ha hb hab
  simp only [bQuad_apply, smul_eq_mul]
  have hc : a * ((1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) +
      b * ((1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) =
      (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ)) := by rw [← add_mul, hab, one_mul]
  have hineq' : dualKBilinear K (a • ξ₁ + b • ξ₂) (a • ξ₁ + b • ξ₂) ≤
      a * ξ₁ (K ξ₁) + b * ξ₂ (K ξ₂) := hineq
  change (1 / 2 : ℝ) * dualKBilinear K (a • ξ₁ + b • ξ₂) (a • ξ₁ + b • ξ₂) -
      (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ)) ≤ _
  linarith

/-- Concavity of `bQuad A K ℓ · ξ` for positive `K`. -/
theorem concaveOn_bQuad_left (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) (ℓ : StrongDual ℝ X) (ξ : StrongDual ℝ X) :
    ConcaveOn ℝ Set.univ (fun u ↦ bQuad A K ℓ u ξ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  set w₁ := A u₁ - ℓ
  set w₂ := A u₂ - ℓ
  have hcombo : A (a • u₁ + b • u₂) - ℓ = a • w₁ + b • w₂ := by
    ext x
    simp only [w₁, w₂, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    calc a * (A u₁ x) + b * (A u₂ x) - ℓ x
        = a * (A u₁ x) + b * (A u₂ x) - (a + b) * ℓ x := by rw [hab, one_mul]
      _ = a * ((A u₁) x - ℓ x) + b * ((A u₂) x - ℓ x) := by ring
  have hineq := convex_quadratic_pairing (dualKBilinear K) hKpos w₁ w₂ ha hb hab
  have hc : a * ((1 / 2 : ℝ) * ξ (K ξ)) + b * ((1 / 2 : ℝ) * ξ (K ξ)) = (1 / 2 : ℝ) * ξ (K ξ) := by
    rw [← add_mul, hab, one_mul]
  simp only [bQuad_apply, hcombo, smul_eq_mul]
  have hineq' : dualKBilinear K (a • w₁ + b • w₂) (a • w₁ + b • w₂) ≤
      a * w₁ (K w₁) + b * w₂ (K w₂) := hineq
  change _ ≤ (1 / 2 : ℝ) * ξ (K ξ) -
      (1 / 2 : ℝ) * dualKBilinear K (a • w₁ + b • w₂) (a • w₁ + b • w₂)
  linarith

/-- Characterization of `(uBar, 0)` as a global saddle point of `bQuad A K ℓ` for merely
positive semidefinite `K` (and possibly non-invertible `A`). -/
theorem isGlobalSaddle_bQuad_zero_iff (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) (ℓ : StrongDual ℝ X) (uBar : X) :
    IsGlobalSaddle (fun u ξ ↦ (bQuad A K ℓ u ξ : EReal)) uBar 0 ↔
      IsMinOn (fun u ↦ (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) Set.univ uBar := by
  rw [isGlobalSaddle_iff]
  constructor
  · intro hs
    refine isMinOn_univ_iff.mpr fun u ↦ ?_
    have hle := (hs u 0).1
    simp only [bQuad_apply, map_zero, mul_zero, zero_sub, EReal.coe_le_coe_iff] at hle
    linarith
  · intro hmin u ξ
    have hu := isMinOn_univ_iff.mp hmin u
    simp only [bQuad_apply, map_zero, mul_zero, zero_sub, EReal.coe_le_coe_iff]
    exact ⟨by linarith, by linarith [hKpos ξ]⟩

/-- Non-invertible `A` formula (`ltx:733–738`): if `(uBar, 0)` is a global saddle point of
`bQuad A K ℓ` with `0 ≤ ξ (K ξ)`, then
`bQuad A K ℓ uBar 0 = - sInf ((fun u ↦ (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) '' Set.univ)`. -/
theorem bQuad_saddle_value_eq_neg_sInf (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ)) (ℓ : StrongDual ℝ X) {uBar : X}
    (hs : IsGlobalSaddle (fun u ξ ↦ (bQuad A K ℓ u ξ : EReal)) uBar 0) :
    bQuad A K ℓ uBar 0 =
      -sInf ((fun u ↦ (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) '' Set.univ) := by
  have hmin := (isGlobalSaddle_bQuad_zero_iff A K hKpos ℓ uBar).mp hs
  have hsInf : sInf ((fun u ↦ (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) '' Set.univ) =
      (1 / 2 : ℝ) * (A uBar - ℓ) (K (A uBar - ℓ)) := by
    refine le_antisymm
      (csInf_le ⟨_, fun r ⟨u, _, hr⟩ ↦ by subst hr; exact isMinOn_univ_iff.mp hmin u⟩
        (mem_image_of_mem _ (mem_univ uBar)))
      (le_csInf (Nonempty.image _ ⟨uBar, mem_univ uBar⟩) fun r ⟨u, _, hr⟩ ↦ by
        subst hr; exact isMinOn_univ_iff.mp hmin u)
  rw [hsInf, bQuad_apply, map_zero, zero_apply, mul_zero, zero_sub]

/-- Global saddle-point characterization for `bQuad` when `K` is positive definite. -/
theorem isGlobalSaddle_bQuad_iff (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ))
    (hKpos_def : ∀ ξ : StrongDual ℝ X, ξ ≠ 0 → 0 < ξ (K ξ))
    (ℓ : StrongDual ℝ X) (uBar : X) (ξBar : StrongDual ℝ X) :
    IsGlobalSaddle (fun u ξ ↦ (bQuad A K ℓ u ξ : EReal)) uBar ξBar ↔
      ξBar = 0 ∧ IsMinOn (fun u ↦ (1 / 2 : ℝ) * (A u - ℓ) (K (A u - ℓ))) Set.univ uBar := by
  constructor
  · intro hs
    rw [isGlobalSaddle_iff] at hs
    have hξ0 : ξBar (K ξBar) = 0 := by
      have hle := (hs uBar 0).2
      simp only [bQuad_apply, map_zero, mul_zero, zero_sub, EReal.coe_le_coe_iff] at hle
      exact le_antisymm (by linarith) (hKpos ξBar)
    have hξ_eq : ξBar = 0 := by_contra fun hne ↦ by linarith [hKpos_def ξBar hne]
    refine ⟨hξ_eq, (isGlobalSaddle_bQuad_zero_iff A K hKpos ℓ uBar).mp ?_⟩
    subst hξ_eq
    exact isGlobalSaddle_iff.mpr hs
  · rintro ⟨rfl, hmin⟩
    exact (isGlobalSaddle_bQuad_zero_iff A K hKpos ℓ uBar).mpr hmin

/-- When `A uBar = ℓ`, `(uBar, 0)` is a global saddle point of `bQuad` with value `0`. -/
theorem isGlobalSaddle_bQuad_of_eq (A : X →L[ℝ] StrongDual ℝ X) (K : StrongDual ℝ X →L[ℝ] X)
    (hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ))
    (hKpos_def : ∀ ξ : StrongDual ℝ X, ξ ≠ 0 → 0 < ξ (K ξ))
    (ℓ : StrongDual ℝ X) {uBar : X} (hAu : A uBar = ℓ) :
    IsGlobalSaddle (fun u ξ ↦ (bQuad A K ℓ u ξ : EReal)) uBar 0 ∧
      bQuad A K ℓ uBar 0 = 0 := by
  refine ⟨(isGlobalSaddle_bQuad_iff A K hKpos hKpos_def ℓ uBar 0).mpr ⟨rfl, ?_⟩, ?_⟩
  · refine isMinOn_univ_iff.mpr fun u ↦ ?_
    simp only [hAu, sub_self, map_zero, mul_zero]
    exact mul_nonneg (by norm_num) (hKpos _)
  · simp [bQuad_apply, hAu]

end Quadratic

section Plasticity

/-- The plasticity dissipation potential `\eqref{eq:ExaPlast}` on `EuclideanSpace ℝ (Fin n)`. -/
def plasticityR {n : ℕ} (σ ν : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin n, (σ * |v i| + (ν / 2) * (v i) ^ 2) : ℝ) : EReal)

/-- Definitional equality for `plasticityR`. -/
theorem plasticityR_def {n : ℕ} (σ ν : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    plasticityR σ ν v = ((∑ i : Fin n, (σ * |v i| + (ν / 2) * (v i) ^ 2) : ℝ) : EReal) := rfl

/-- Dual plasticity dissipation potential `\eqref{eq:ExaPlast}`. -/
def plasticityRStar {n : ℕ} (σ ν : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (1 / (2 * ν)) * (max (|y i| - σ) 0) ^ 2

/-- Definitional equality for `plasticityRStar`. -/
theorem plasticityRStar_def {n : ℕ} (σ ν : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    plasticityRStar σ ν y = ∑ i : Fin n, (1 / (2 * ν)) * (max (|y i| - σ) 0) ^ 2 := rfl

/-- `fun _ ↦ plasticityR σ ν` is a dissipation potential whenever `0 ≤ σ` and `0 ≤ ν`. -/
theorem isDissipPotential_plasticityR (n : ℕ) {σ ν : ℝ} (hσ : 0 ≤ σ) (hν : 0 ≤ ν) :
    IsDissipPotential (fun (_ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ↦
      plasticityR σ ν v) := by
  refine ⟨fun _ v ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact EReal.coe_nonneg.mpr (Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg hσ (abs_nonneg _)) (mul_nonneg (by positivity) (sq_nonneg _)))
  · simp [plasticityR_def]
  · refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
    have hc : ∀ i : Fin n, Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    fun_prop
  · have hconv : ConvexOn ℝ Set.univ
        (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (σ * |v i| + (ν / 2) * (v i) ^ 2)) := by
      refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := (convexOn_abs_add_sq hσ (by positivity : 0 ≤ ν / 2)).2
        (mem_univ (v₁ i)) (mem_univ (v₂ i)) ha hb hab
      simpa only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] using hi
    simpa only [Set.mem_univ, ite_true, plasticityR_def] using
      TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv

/-- Fréchet derivative of $\mathcal{E}(u) = \frac{1}{2}\langle A u, u\rangle$ for symmetric $A$. -/
theorem hasFDerivAt_plasticityEnergy {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAsym : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * inner ℝ (A x) x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (A u)) u := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
  let A' : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    e.toContinuousLinearMap.comp A
  have hA'sym : ∀ x y, A' x y = A' y x := fun x y ↦ by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (A x) y =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (A y) x
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, hAsym x y,
      real_inner_comm]
  simpa only [A', e, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    InnerProductSpace.toDual_apply_apply, sub_zero, zero_apply] using
    hasFDerivAt_quadEnergy hA'sym 0 u

/-- Exact conjugate computation for `\eqref{eq:ExaPlast}` when `0 < ν`. -/
theorem dissipConj_plasticityR {n : ℕ} {σ ν : ℝ} (hν : 0 < ν)
    (u : EuclideanSpace ℝ (Fin n)) (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    dissipConj (fun (_ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ↦
      plasticityR σ ν v) u ξ = (plasticityRStar σ ν
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ) : EReal) := by
  set y : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξ
  have hpair : ∀ v : EuclideanSpace ℝ (Fin n), ξ v = ∑ i : Fin n, v i * y i := fun v ↦ by
    have heq : ξ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y := by simp [y]
    rw [heq, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.inner_apply, mul_comm]
  refine le_antisymm ?_ ?_
  · rw [dissipConj_apply]
    refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ ?_
    rw [TauCeti.strongDualPairing_apply, hpair v, plasticityR_def, plasticityRStar_def,
      ← EReal.coe_sub, EReal.coe_le_coe_iff, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := abs_mul_sub_sq_le (y i) σ ν hν (v i)
    linarith [mul_comm (v i) (y i)]
  · rw [dissipConj_apply]
    let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
      if |y i| ≤ σ then 0 else if 0 ≤ y i then (|y i| - σ) / ν else -((|y i| - σ) / ν)
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (plasticityR σ ν) v ξ
    rw [TauCeti.strongDualPairing_apply, hpair v, plasticityR_def, ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsub
    rw [plasticityRStar_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvi : v i = if |y i| ≤ σ then 0
        else if 0 ≤ y i then (|y i| - σ) / ν else -((|y i| - σ) / ν) := rfl
    rw [hvi]
    split_ifs with hle hy0
    · rw [max_eq_right (sub_nonpos.mpr hle)]; simp
    · have hgt : σ < |y i| := lt_of_not_ge hle
      rw [max_eq_left (sub_nonneg.mpr hgt.le)]
      have ht0 : 0 ≤ (y i - σ) / ν := div_nonneg (by linarith [abs_of_nonneg hy0]) hν.le
      rw [abs_of_nonneg hy0, abs_of_nonneg ht0]
      field_simp; ring_nf; rfl
    · have hgt : σ < |y i| := lt_of_not_ge hle
      have hy_neg : y i < 0 := lt_of_not_ge hy0
      rw [max_eq_left (sub_nonneg.mpr hgt.le)]
      have ht0 : 0 ≤ (-y i - σ) / ν := div_nonneg (by linarith [abs_of_neg hy_neg]) hν.le
      rw [abs_of_neg hy_neg, abs_neg, abs_of_nonneg ht0]
      field_simp; ring_nf; rfl

/-- Characterization of global saddle points for `\eqref{eq:ExaPlast}`:
`(uBar, ξBar)` is a global saddle point iff `|ξBar_i| ≤ σ` and `|(A uBar)_i| ≤ σ` for all `i`. -/
theorem isGlobalSaddle_plasticity_iff {n : ℕ} {σ ν : ℝ} (hσ : 0 ≤ σ) (hν : 0 < ν)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin n)) (ξBar : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    let DE : EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      fun u ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (A u)
    IsGlobalSaddle (bFun (fun _ ↦ plasticityR σ ν) DE) uBar ξBar ↔
      (∀ i : Fin n,
        |((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ξBar) i| ≤ σ) ∧
      (∀ i : Fin n, |A uBar i| ≤ σ) := by
  intro DE
  have hR := isDissipPotential_plasticityR n hσ hν.le
  have hzero : ∀ y : EuclideanSpace ℝ (Fin n),
      plasticityRStar σ ν y = 0 ↔ ∀ i : Fin n, |y i| ≤ σ := fun y ↦ by
    rw [plasticityRStar_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by positivity)]
    refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · have hi := h i (Finset.mem_univ i)
      have hsq0 := (mul_eq_zero.mp hi).resolve_left (by positivity : (1 / (2 * ν)) ≠ 0)
      have hm0 := sq_eq_zero_iff.mp hsq0
      have hle0 : |y i| - σ ≤ 0 := hm0 ▸ le_max_left _ _
      linarith
    · simp [max_eq_right (sub_nonpos.mpr (h i))]
  have hfin : ∃ u₀ : EuclideanSpace ℝ (Fin n),
      dissipConj (fun _ ↦ plasticityR σ ν) u₀ (-DE u₀) ≠ ⊤ :=
    ⟨0, by simp only [DE, map_zero, neg_zero, dissipConj_zero hR]; exact EReal.zero_ne_top⟩
  rw [saddleNESS_iff_of_stateIndep hR hfin]
  have hDE_min :
      (dissipConj (fun _ ↦ plasticityR σ ν) uBar (-DE uBar) ≠ ⊤ ∧
        ∀ u, dissipConj (fun _ ↦ plasticityR σ ν) uBar (-DE uBar) ≤
          dissipConj (fun _ ↦ plasticityR σ ν) u (-DE u)) ↔
      ∀ i : Fin n, |A uBar i| ≤ σ := by
    constructor
    · rintro ⟨_, hmin⟩
      have h0 := hmin 0
      simp only [DE, map_zero, neg_zero, dissipConj_zero hR] at h0
      have hle0 := le_antisymm h0 (dissipConj_nonneg hR uBar (-DE uBar))
      rw [dissipConj_plasticityR hν uBar (-DE uBar), EReal.coe_eq_zero] at hle0
      simpa only [DE, map_neg, LinearIsometryEquiv.symm_apply_apply, PiLp.neg_apply, abs_neg]
        using (hzero _).mp hle0
    · intro hle
      have hzero_val : dissipConj (fun _ ↦ plasticityR σ ν) uBar (-DE uBar) = 0 := by
        rw [dissipConj_plasticityR hν uBar (-DE uBar), EReal.coe_eq_zero]
        exact (hzero _).mpr (by simpa only [DE, map_neg, LinearIsometryEquiv.symm_apply_apply,
          PiLp.neg_apply, abs_neg] using hle)
      exact ⟨by rw [hzero_val]; exact EReal.zero_ne_top,
        fun u ↦ hzero_val ▸ dissipConj_nonneg hR u (-DE u)⟩
  rw [dissipConj_plasticityR hν uBar ξBar, EReal.coe_eq_zero, hzero, hDE_min]

/-- Plasticity non-uniqueness witness: `(0, 0)` and `(1, 1)` are distinct global saddle points
for `σ = 1, ν = 1, n = 1, A = id`. -/
theorem exists_multiple_saddle_plasticity :
    let H := EuclideanSpace ℝ (Fin 1)
    let DE : H → StrongDual ℝ H := fun u ↦ InnerProductSpace.toDual ℝ H u
    ∃ u₁ u₂ : H, ∃ ξ₁ ξ₂ : StrongDual ℝ H, u₁ ≠ u₂ ∧ ξ₁ ≠ ξ₂ ∧
      IsGlobalSaddle (bFun (fun _ ↦ plasticityR 1 1) DE) u₁ ξ₁ ∧
      IsGlobalSaddle (bFun (fun _ ↦ plasticityR 1 1) DE) u₂ ξ₂ := by
  let H := EuclideanSpace ℝ (Fin 1)
  let DE : H → StrongDual ℝ H := fun u ↦ InnerProductSpace.toDual ℝ H u
  let u₂ : H := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  let ξ₂ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H u₂
  have hu_ne : (0 : H) ≠ u₂ := fun h ↦ by
    have h0 := congrArg (fun v : H ↦ v 0) h; simp [u₂] at h0
  have hξ_ne : (0 : StrongDual ℝ H) ≠ ξ₂ := fun h ↦ by
    have h0 := congrArg (fun f : StrongDual ℝ H ↦ (InnerProductSpace.toDual ℝ H).symm f) h
    simp only [map_zero, ξ₂, LinearIsometryEquiv.symm_apply_apply] at h0
    exact hu_ne h0
  have hs₁ : IsGlobalSaddle (bFun (fun _ ↦ plasticityR 1 1) DE) 0 0 :=
    (isGlobalSaddle_plasticity_iff zero_le_one zero_lt_one (ContinuousLinearMap.id ℝ H) 0 0).mpr
      ⟨fun i ↦ by simp, fun i ↦ by simp⟩
  have hs₂ : IsGlobalSaddle (bFun (fun _ ↦ plasticityR 1 1) DE) u₂ ξ₂ := by
    refine (isGlobalSaddle_plasticity_iff zero_le_one zero_lt_one
      (ContinuousLinearMap.id ℝ H) u₂ ξ₂).mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [ξ₂]
      rw [LinearIsometryEquiv.symm_apply_apply]
      dsimp only [u₂]
      norm_num
    · rw [ContinuousLinearMap.id_apply]
      dsimp only [u₂]
      norm_num
  exact ⟨0, u₂, 0, ξ₂, hu_ne, hξ_ne, hs₁, hs₂⟩

end Plasticity

end Examples

/-! ### Euler–Lagrange equations for B-functions and perturbed gradient systems -/

section EulerLagrange

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Partial Fréchet derivatives of `B(w, η) = RStar w η - RStar w (-DE w)` at `(u, -DE u)`. -/
theorem bFun_hasFDerivAt_of_neg_deriv {RStar : X → StrongDual ℝ X → ℝ}
    {DE : X → StrongDual ℝ X} {F : X × StrongDual ℝ X →L[ℝ] ℝ}
    {D2E : X →L[ℝ] StrongDual ℝ X} {u : X}
    (hR : HasFDerivAt (Function.uncurry RStar) F (u, -DE u))
    (hDE : HasFDerivAt DE D2E u) :
    let Dξ : StrongDual ℝ X →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inr ℝ X (StrongDual ℝ X))
    HasFDerivAt (fun η ↦ RStar u η - RStar u (-DE u)) Dξ (-DE u) ∧
      HasFDerivAt (fun w ↦ RStar w (-DE u) - RStar w (-DE w)) (Dξ.comp D2E) u := by
  intro Dξ
  have hinr : HasFDerivAt (fun η : StrongDual ℝ X ↦ (u, η))
      (ContinuousLinearMap.inr ℝ X (StrongDual ℝ X)) (-DE u) :=
    (hasFDerivAt_const u (-DE u)).prodMk (hasFDerivAt_id (-DE u))
  have hη : HasFDerivAt (fun η ↦ RStar u η) Dξ (-DE u) :=
    hR.comp (f := fun η : StrongDual ℝ X ↦ (u, η)) (-DE u) hinr
  have hinl : HasFDerivAt (fun w : X ↦ (w, -DE u))
      (ContinuousLinearMap.inl ℝ X (StrongDual ℝ X)) u :=
    (hasFDerivAt_id u).prodMk (hasFDerivAt_const (-DE u) u)
  have hw1 : HasFDerivAt (fun w ↦ RStar w (-DE u))
      (F.comp (ContinuousLinearMap.inl ℝ X (StrongDual ℝ X))) u :=
    hR.comp (f := fun w : X ↦ (w, -DE u)) u hinl
  have hpair : HasFDerivAt (fun w : X ↦ (w, -DE w))
      ((ContinuousLinearMap.id ℝ X).prod (-D2E)) u :=
    (hasFDerivAt_id u).prodMk hDE.neg
  have hw2 : HasFDerivAt (fun w ↦ RStar w (-DE w))
      (F.comp ((ContinuousLinearMap.id ℝ X).prod (-D2E))) u :=
    hR.comp (f := fun w : X ↦ (w, -DE w)) u hpair
  refine ⟨hη.sub_const (RStar u (-DE u)), ?_⟩
  convert hw1.sub hw2 using 1
  ext v
  simp [Dξ, ContinuousLinearMap.comp_apply, ← map_sub]

/-- **Euler–Lagrange characterization (`\ref{le:EulLag}`)**: vanishing of both partial
derivatives at `(u, -DE u)` is equivalent to vanishing of `Dξ`. -/
theorem eulerLagrange_neg_deriv_iff {F : X × StrongDual ℝ X →L[ℝ] ℝ}
    (D2E : X →L[ℝ] StrongDual ℝ X) :
    let Dξ : StrongDual ℝ X →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inr ℝ X (StrongDual ℝ X))
    (Dξ = 0 ∧ Dξ.comp D2E = 0) ↔ Dξ = 0 := ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Predual version of `\ref{le:EulLag}` when `Dξ` is represented by `v ∈ X`. -/
theorem eulerLagrange_neg_deriv_eval_iff {Dξ : StrongDual ℝ X →L[ℝ] ℝ}
    (D2E : X →L[ℝ] StrongDual ℝ X) {v : X}
    (hv : Dξ = NormedSpace.inclusionInDoubleDual ℝ X v) :
    (Dξ = 0 ∧ Dξ.comp D2E = 0) ↔ v = 0 := by
  rw [hv]
  refine ⟨fun ⟨h0, _⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; simp⟩
  obtain ⟨g, _, hgv⟩ := exists_dual_vector'' ℝ v
  have hg0 : NormedSpace.inclusionInDoubleDual ℝ X v g = 0 :=
    congrArg (fun f : StrongDual ℝ X →L[ℝ] ℝ ↦ f g) h0
  rw [NormedSpace.dual_def] at hg0
  rw [hg0] at hgv
  exact hne (norm_eq_zero.mp hgv.symm)

/-- Repaired B-function for perturbed gradient systems
$\dot u = V(u) + \partial_\xi\mathcal{R}^*(u, -\mathrm{D}\mathcal{E}(u))$
(`\eqref{eq:PertGradFlow}`). -/
def bPerturbed (RStar : X → StrongDual ℝ X → ℝ) (DE : X → StrongDual ℝ X) (V : X → X)
    (u : X) (ξ : StrongDual ℝ X) : ℝ :=
  RStar u ξ + ξ (V u) - RStar u (-DE u) + (DE u) (V u)

/-- Definitional equality for `bPerturbed`. -/
theorem bPerturbed_def (RStar : X → StrongDual ℝ X → ℝ) (DE : X → StrongDual ℝ X) (V : X → X)
    (u : X) (ξ : StrongDual ℝ X) :
    bPerturbed RStar DE V u ξ = RStar u ξ + ξ (V u) - RStar u (-DE u) + (DE u) (V u) := rfl

/-- Pointwise evaluation formula for `bPerturbed`. -/
@[grind =]
theorem bPerturbed_apply (RStar : X → StrongDual ℝ X → ℝ) (DE : X → StrongDual ℝ X) (V : X → X)
    (u : X) (ξ : StrongDual ℝ X) :
    bPerturbed RStar DE V u ξ = RStar u ξ + ξ (V u) - RStar u (-DE u) + (DE u) (V u) := rfl

/-- `bPerturbed` vanishes along $\xi = -\mathrm{D}\mathcal{E}(u)$. -/
@[simp]
theorem bPerturbed_neg_deriv (RStar : X → StrongDual ℝ X → ℝ) (DE : X → StrongDual ℝ X) (V : X → X)
    (u : X) : bPerturbed RStar DE V u (-DE u) = 0 := by
  simp only [bPerturbed_apply, neg_apply]; ring

/-- Stationarity of steady states `\eqref{eq:SteadyState}` (`V uStar + v = 0`) for `bPerturbed`. -/
theorem perturbed_eulerLagrange {RStar : X → StrongDual ℝ X → ℝ}
    {DE : X → StrongDual ℝ X} {V : X → X} {F : X × StrongDual ℝ X →L[ℝ] ℝ}
    {D2E : X →L[ℝ] StrongDual ℝ X} {DV : X →L[ℝ] X} {uStar v : X}
    (hR : HasFDerivAt (Function.uncurry RStar) F (uStar, -DE uStar))
    (hDE : HasFDerivAt DE D2E uStar) (hV : HasFDerivAt V DV uStar)
    (hDξ : F.comp (ContinuousLinearMap.inr ℝ X (StrongDual ℝ X)) =
      NormedSpace.inclusionInDoubleDual ℝ X v)
    (hsteady : V uStar + v = 0) :
    HasFDerivAt (𝕜 := ℝ) (fun η ↦ bPerturbed RStar DE V uStar η) 0 (-DE uStar) ∧
      HasFDerivAt (𝕜 := ℝ) (fun w ↦ bPerturbed RStar DE V w (-DE uStar)) 0 uStar := by
  have hv_eq : V uStar = -v := eq_neg_of_add_eq_zero_left hsteady
  obtain ⟨hηB, hwB⟩ := bFun_hasFDerivAt_of_neg_deriv hR hDE
  have hη_lin : HasFDerivAt (𝕜 := ℝ) (fun η : StrongDual ℝ X ↦ η (V uStar))
      (NormedSpace.inclusionInDoubleDual ℝ X (V uStar)) (-DE uStar) :=
    (NormedSpace.inclusionInDoubleDual ℝ X (V uStar)).hasFDerivAt
  have hη : HasFDerivAt (𝕜 := ℝ) (fun η ↦ bPerturbed RStar DE V uStar η) 0 (-DE uStar) := by
    have hfun : (fun η ↦ bPerturbed RStar DE V uStar η) =
        fun η ↦ (RStar uStar η - RStar uStar (-DE uStar)) + η (V uStar) +
          (DE uStar) (V uStar) := by ext η; simp [bPerturbed_apply]; ring
    rw [hfun]
    convert (hηB.add hη_lin).add_const ((DE uStar) (V uStar)) using 1
    ext η; simp [hDξ, hv_eq]
  have hw_ξV : HasFDerivAt (fun w ↦ (-DE uStar) (V w)) ((-DE uStar).comp DV) uStar :=
    (-DE uStar).hasFDerivAt.comp (f := V) uStar hV
  have hw_DEV := (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).hasFDerivAt_of_bilinear hDE hV
  have hw : HasFDerivAt (𝕜 := ℝ) (fun w ↦ bPerturbed RStar DE V w (-DE uStar)) 0 uStar := by
    have hraw := hwB.add (hw_ξV.add hw_DEV)
    have hderiv : ((F.comp (ContinuousLinearMap.inr ℝ X (StrongDual ℝ X))).comp D2E) +
        ((-DE uStar).comp DV +
          ((ContinuousLinearMap.id ℝ (StrongDual ℝ X)).precompR X (DE uStar) DV +
            (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).precompL X D2E (V uStar))) = 0 := by
      ext w
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.id_apply, neg_apply, hDξ, NormedSpace.dual_def, hv_eq, map_neg,
        zero_apply]
      ring
    exact (hraw.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [bPerturbed_apply]; ring)).congr_fderiv hderiv
  exact ⟨hη, hw⟩

/-- Sign-mismatch counterexample for the paper's perturbed B-function (`ltx:842–843`): at
`u_* = 1, ξ = -1`, `deriv (fun ξ ↦ 1/2 * ξ^2 - ξ - 1/2 * 1^2 - 1) (-1) = -2 ≠ 0`. -/
theorem perturbed_sign_mismatch_counterexample :
    let Bpaper : ℝ → ℝ → ℝ := fun u ξ ↦ (1 / 2 : ℝ) * ξ ^ 2 - ξ - (1 / 2 : ℝ) * u ^ 2 - u
    deriv (fun ξ ↦ Bpaper 1 ξ) (-1) ≠ 0 := by
  intro Bpaper
  have hd : HasDerivAt (fun ξ ↦ Bpaper 1 ξ) (-2 : ℝ) (-1) := by
    have hsq : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) (-2 : ℝ) (-1 : ℝ) := by
      have hmul := (hasDerivAt_id (-1 : ℝ)).mul (hasDerivAt_id (-1 : ℝ))
      convert hmul using 1
      · ext ξ; simp [sq]
      · norm_num
    have h1 : HasDerivAt (fun ξ : ℝ ↦ (1 / 2 : ℝ) * ξ ^ 2 - ξ - (1 / 2 : ℝ) * (1 : ℝ) ^ 2 - 1)
        ((1 / 2 : ℝ) * (-2 : ℝ) - 1) (-1 : ℝ) :=
      (((hsq.const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id (-1 : ℝ))).sub_const
        ((1 / 2 : ℝ) * (1 : ℝ) ^ 2)).sub_const 1
    convert h1 using 1
    norm_num
  rw [hd.deriv]
  norm_num

end EulerLagrange

/-! ### Appendix A: Classical saddle-point existence -/

section AppendixSaddles

/-- Weak minimax inequality `\ref{le:SimpleFactsSP}`(a) (`\eqref{eq:SimpleEst}`). -/
theorem saddles_minmax_le {U V : Type*} (L : U → V → EReal) :
    (⨆ y : V, ⨅ x : U, L x y) ≤ (⨅ x : U, ⨆ y : V, L x y) :=
  iSup_le fun y ↦ le_iInf fun x ↦ (iInf_le (fun x' ↦ L x' y) x).trans (le_iSup (L x) y)

/-- Strong minimax equality `\ref{le:SimpleFactsSP}`(b) (`\eqref{eq:Sadd.equal}`). -/
theorem saddle_minmax_eq {U V : Type*} {L : U → V → EReal} {xStar : U} {yStar : V}
    (hs : IsSaddlePointOn Set.univ Set.univ L xStar yStar) :
    (⨆ y : V, ⨅ x : U, L x y) = L xStar yStar ∧ L xStar yStar = (⨅ x : U, ⨆ y : V, L x y) := by
  obtain ⟨hinf_sup, hsup_inf⟩ := isSaddlePointOn_value (mem_univ xStar) (mem_univ yStar) hs
  simp only [mem_univ, iSup_pos, iInf_pos] at hinf_sup hsup_inf
  exact ⟨hsup_inf, hinf_sup.symm⟩

/-- Strict duality gap counterexample `L x y = Real.tanh (x - y)` (`ltx:2691–2693`). -/
theorem saddle_duality_gap_example_tanh :
    let L : ℝ → ℝ → ℝ := fun x y ↦ Real.tanh (x - y)
    (⨆ y : ℝ, ⨅ x : ℝ, (L x y : EReal)) = (-1 : EReal) ∧
      (⨅ x : ℝ, ⨆ y : ℝ, (L x y : EReal)) = (1 : EReal) ∧
      GameTheory.maximinValue Set.univ Set.univ L = -1 ∧
      GameTheory.minimaxValue Set.univ Set.univ L = 1 ∧
      ¬ ∃ x y : ℝ, IsSaddlePointOn Set.univ Set.univ L x y := by
  obtain ⟨_, _, hSI, hIS, hmax, hmin, hno⟩ := Optimization.tanh_sub_no_saddlePoint_witness
  simp only [mem_univ, iSup_pos, iInf_pos] at hSI hIS; exact ⟨hSI, hIS, hmax, hmin, hno⟩

/-- Zero-gap no-saddle counterexample `L x y = Real.exp x - Real.exp (-y)` (`ltx:2695–2699`). -/
theorem no_saddle_with_zero_gap_example :
    let L : ℝ → ℝ → ℝ := fun x y ↦ Real.exp x - Real.exp (-y)
    (⨆ y : ℝ, ⨅ x : ℝ, (L x y : EReal)) = 0 ∧
      (⨅ x : ℝ, ⨆ y : ℝ, (L x y : EReal)) = 0 ∧
      GameTheory.maximinValue Set.univ Set.univ L = 0 ∧
      GameTheory.minimaxValue Set.univ Set.univ L = 0 ∧
      ¬ ∃ x y : ℝ, IsSaddlePointOn Set.univ Set.univ L x y := by
  obtain ⟨_, _, hSI, hIS, hmax, hmin, hno⟩ :=
    Optimization.exp_sub_exp_neg_zero_gap_no_saddlePoint_witness
  simp only [mem_univ, iSup_pos, iInf_pos] at hSI hIS; exact ⟨hSI, hIS, hmax, hmin, hno⟩

/-- Rectangular and segment constancy of convex–concave saddle points (`ltx:2703–2712`). -/
theorem saddle_segment_constancy {U V : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
    {L : U → V → ℝ} {x₁ x₂ : U} {y₁ y₂ : V}
    (h₁ : IsSaddlePointOn Set.univ Set.univ L x₁ y₁)
    (h₂ : IsSaddlePointOn Set.univ Set.univ L x₂ y₂)
    (hconv : ∀ y : V, ConvexOn ℝ Set.univ (fun x ↦ L x y))
    (hconc : ∀ x : U, ConcaveOn ℝ Set.univ (fun y ↦ L x y))
    {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsSaddlePointOn Set.univ Set.univ L ((1 - s) • x₁ + s • x₂) ((1 - r) • y₁ + r • y₂) ∧
      L ((1 - s) • x₁ + s • x₂) ((1 - r) • y₁ + r • y₂) = L x₁ y₁ :=
  Optimization.isSaddlePointOn_rect_eq_of_convexOn_concaveOn (mem_univ x₁) (mem_univ y₁)
    (mem_univ x₂) (mem_univ y₂) h₁ h₂ (fun y _ ↦ hconv y) (fun x _ ↦ hconc x) hs hr

/-- Closed-subset form of `\ref{pr:ExiSaddlePoint}` on reflexive real Banach/normed spaces. -/
theorem exists_saddleOn_reflexive_banach {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U₀ : Set U} {V₀ : Set V} {L : U → V → ℝ} {x₀ : U} {y₀ : V}
    (hU : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U))
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hU₀_closed : IsClosed U₀) (hV₀_closed : IsClosed V₀)
    (hlsc : ∀ y ∈ V₀, LowerSemicontinuousOn (fun x ↦ L x y) U₀)
    (hconv : ∀ y ∈ V₀, ConvexOn ℝ U₀ (fun x ↦ L x y))
    (husc : ∀ x ∈ U₀, UpperSemicontinuousOn (fun y ↦ L x y) V₀)
    (hconc : ∀ x ∈ U₀, ConcaveOn ℝ V₀ (fun y ↦ L x y))
    (hx₀ : x₀ ∈ U₀) (hy₀ : y₀ ∈ V₀)
    (hcoerc_x : Tendsto (fun x ↦ L x y₀) (Bornology.cobounded U ⊓ principal U₀) atTop)
    (hcoerc_y : Tendsto (fun y ↦ -L x₀ y) (Bornology.cobounded V ⊓ principal V₀) atTop) :
    ∃ xStar ∈ U₀, ∃ yStar ∈ V₀,
      IsSaddlePointOn U₀ V₀ L xStar yStar ∧
      (⨆ y : V₀, ⨅ x : U₀, (L x.1 y.1 : EReal)) = (L xStar yStar : EReal) ∧
      (L xStar yStar : EReal) = (⨅ x : U₀, ⨆ y : V₀, (L x.1 y.1 : EReal)) ∧
      sInf ((fun x ↦ L x yStar) '' U₀) = L xStar yStar ∧
      sSup ((fun y ↦ L xStar y) '' V₀) = L xStar yStar := by
  obtain ⟨xStar, hxStar, yStar, hyStar, hsaddle⟩ :=
    Optimization.exists_isSaddlePointOn_of_coercive hU hV hU₀_closed hV₀_closed
      hlsc hconv husc hconc hx₀ hy₀ hcoerc_x hcoerc_y
  have hs_sub : IsSaddlePointOn Set.univ Set.univ
      (fun x : U₀ ↦ fun y : V₀ ↦ (L x.1 y.1 : EReal)) ⟨xStar, hxStar⟩ ⟨yStar, hyStar⟩ :=
    fun x _ y _ ↦ EReal.coe_le_coe_iff.mpr (hsaddle x.1 x.2 y.1 y.2)
  obtain ⟨hmaximin, hminimax⟩ := saddle_minmax_eq hs_sub
  obtain ⟨hsup, hinf⟩ := Optimization.isSaddlePointOn_csSup_csInf_eq hxStar hyStar hsaddle
  exact ⟨xStar, hxStar, yStar, hyStar, hsaddle, hmaximin, hminimax, hinf.symm, hsup⟩

/-- **Existence of saddle points (`\ref{pr:ExiSaddlePoint}`)** on reflexive real Banach spaces. -/
theorem exists_saddle_reflexive_banach {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : U → V → ℝ} {x₀ : U} {y₀ : V}
    (hU : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U))
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hlsc : ∀ y : V, LowerSemicontinuous (fun x ↦ L x y))
    (hconv : ∀ y : V, ConvexOn ℝ Set.univ (fun x ↦ L x y))
    (husc : ∀ x : U, UpperSemicontinuous (fun y ↦ L x y))
    (hconc : ∀ x : U, ConcaveOn ℝ Set.univ (fun y ↦ L x y))
    (hcoerc_x : Tendsto (fun x ↦ L x y₀) (Bornology.cobounded U) atTop)
    (hcoerc_y : Tendsto (fun y ↦ -L x₀ y) (Bornology.cobounded V) atTop) :
    ∃ xStar : U, ∃ yStar : V,
      IsSaddlePointOn Set.univ Set.univ L xStar yStar ∧
      (⨆ y : V, ⨅ x : U, (L x y : EReal)) = (L xStar yStar : EReal) ∧
      (L xStar yStar : EReal) = (⨅ x : U, ⨆ y : V, (L x y : EReal)) ∧
      sInf ((fun x ↦ L x yStar) '' Set.univ) = L xStar yStar ∧
      sSup ((fun y ↦ L xStar y) '' Set.univ) = L xStar yStar := by
  obtain ⟨xStar, _, yStar, _, hsaddle, _, _, hinf, hsup⟩ :=
    exists_saddleOn_reflexive_banach hU hV isClosed_univ isClosed_univ
      (fun y _ ↦ (hlsc y).lowerSemicontinuousOn _) (fun y _ ↦ hconv y)
      (fun x _ ↦ (husc x).upperSemicontinuousOn _) (fun x _ ↦ hconc x)
      (mem_univ x₀) (mem_univ y₀)
      (by simpa only [principal_univ, inf_top_eq] using hcoerc_x)
      (by simpa only [principal_univ, inf_top_eq] using hcoerc_y)
  have hsE : IsSaddlePointOn Set.univ Set.univ (fun x y ↦ (L x y : EReal)) xStar yStar :=
    fun x _ y _ ↦ EReal.coe_le_coe_iff.mpr (hsaddle x (mem_univ x) y (mem_univ y))
  obtain ⟨hmaximin, hminimax⟩ := saddle_minmax_eq hsE
  exact ⟨xStar, yStar, hsaddle, hmaximin, hminimax, hinf, hsup⟩

/-- Closed-subset uniqueness form of `\ref{pr:ExiSaddlePoint}` under strict convexity/concavity. -/
theorem existsUnique_saddleOn_reflexive_banach {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U₀ : Set U} {V₀ : Set V} {L : U → V → ℝ} {x₀ : U} {y₀ : V}
    (hU : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U))
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hU₀_closed : IsClosed U₀) (hV₀_closed : IsClosed V₀)
    (hlsc : ∀ y ∈ V₀, LowerSemicontinuousOn (fun x ↦ L x y) U₀)
    (hsconv : ∀ y ∈ V₀, StrictConvexOn ℝ U₀ (fun x ↦ L x y))
    (husc : ∀ x ∈ U₀, UpperSemicontinuousOn (fun y ↦ L x y) V₀)
    (hsconc : ∀ x ∈ U₀, StrictConcaveOn ℝ V₀ (fun y ↦ L x y))
    (hx₀ : x₀ ∈ U₀) (hy₀ : y₀ ∈ V₀)
    (hcoerc_x : Tendsto (fun x ↦ L x y₀) (Bornology.cobounded U ⊓ principal U₀) atTop)
    (hcoerc_y : Tendsto (fun y ↦ -L x₀ y) (Bornology.cobounded V ⊓ principal V₀) atTop) :
    ∃! p : U × V, p.1 ∈ U₀ ∧ p.2 ∈ V₀ ∧ IsSaddlePointOn U₀ V₀ L p.1 p.2 :=
  Optimization.existsUnique_isSaddlePointOn_of_coercive hU hV hU₀_closed hV₀_closed
    hlsc hsconv husc hsconc hx₀ hy₀ hcoerc_x hcoerc_y

/-- **Unique existence of saddle points (`\ref{pr:ExiSaddlePoint}`)** on reflexive real Banach
spaces under strict convexity in `x` and strict concavity in `y`. -/
theorem existsUnique_saddle_reflexive_banach {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : U → V → ℝ} {x₀ : U} {y₀ : V}
    (hU : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U))
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hlsc : ∀ y : V, LowerSemicontinuous (fun x ↦ L x y))
    (hsconv : ∀ y : V, StrictConvexOn ℝ Set.univ (fun x ↦ L x y))
    (husc : ∀ x : U, UpperSemicontinuous (fun y ↦ L x y))
    (hsconc : ∀ x : U, StrictConcaveOn ℝ Set.univ (fun y ↦ L x y))
    (hcoerc_x : Tendsto (fun x ↦ L x y₀) (Bornology.cobounded U) atTop)
    (hcoerc_y : Tendsto (fun y ↦ -L x₀ y) (Bornology.cobounded V) atTop) :
    ∃! p : U × V, IsSaddlePointOn Set.univ Set.univ L p.1 p.2 := by
  obtain ⟨p, ⟨_, _, hp⟩, huniq⟩ := existsUnique_saddleOn_reflexive_banach hU hV isClosed_univ
    isClosed_univ (fun y _ ↦ (hlsc y).lowerSemicontinuousOn _) (fun y _ ↦ hsconv y)
    (fun x _ ↦ (husc x).upperSemicontinuousOn _) (fun x _ ↦ hsconc x)
    (mem_univ x₀) (mem_univ y₀)
    (by simpa only [principal_univ, inf_top_eq] using hcoerc_x)
    (by simpa only [principal_univ, inf_top_eq] using hcoerc_y)
  exact ⟨p, hp, fun q hq ↦ huniq q ⟨mem_univ q.1, mem_univ q.2, hq⟩⟩

end AppendixSaddles

end Papers.arxiv_2303_07175

end
