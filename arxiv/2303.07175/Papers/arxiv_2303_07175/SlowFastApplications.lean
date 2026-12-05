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

public import Papers.arxiv_2303_07175.SlowFastReduction
public import Papers.arxiv_2303_07175.CoshStructure
public import Papers.arxiv_2303_07175.SaddleExamples
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Slow-Fast Applications: Quadratic Schur Complement and Binary-to-Ternary Reaction

Formalizes Section 4 of `NESS_saddle20231005.ltx`:

1. **Quadratic energy and dissipation (`\label{su:QuadrEnerDiss}`, ltx:1693–1758)**:
   product quadratic energy `quadEnergy`, block Onsager operator `quadBlockK`, Schur complement
   `quadEffK`, quadratic dissipation potential `quadBlockR`, NESS characterization `quad_ness_iff`,
   B-function reduction to `bQuad` with BER structure `quad_bFunRed_eq_bQuad`, and the missing
   factor-of-`1/2` distribution counterexample `quadEnergy_factor_two_counterexample`.
2. **Binary reactions generating one ternary reaction (`\label{suBinaryTernaryReact}`,
   ltx:1761–1944)**: dual and primal dissipation potentials `reactFastRStarDual`,
   `reactFastPrimalR`, effective ternary potentials `reactEffRStarDual`, `reactEffPrimalR`,
   Boltzmann free-energy derivatives `reactSlowBoltzmannDE`, `reactFastBoltzmannDe`, Case 1
   B-function reduction `react_case1_bFun_red_eq_ber`, and gradient-flow algebraic elimination
   `hasGradientAt_reactFastRStar_neg_grad` and `react_gradFlow_elim_eq`.

## Formalization Notes

* `\label{su:QuadrEnerDiss}` (ltx:1700–1703): prints
  `E(U) = (1/2) ⟨A_s U - μ_s, U⟩` and `e(w) = (1/2) ⟨A_f w - μ_f, w⟩`, distributing `1/2` over
  the linear term `μ`; `quadEnergy_factor_two_counterexample` exhibits the derivative mismatch, and
  `quadEnergy` uses `(1/2) ⟨A_s U, U⟩ - ⟨μ_s, U⟩`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2303_07175

section Helpers

private lemma eq_of_forall_dual_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (h : ∀ ξ : StrongDual ℝ X, ξ x = ξ y) : x = y := by
  by_contra hne
  obtain ⟨g, _, hgx⟩ := exists_dual_vector'' ℝ (x - y)
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp
    (by simpa [show g (x - y) = 0 by rw [map_sub, h g, sub_self]] using hgx.symm)))

private lemma fenchel_rep_of_reflexive {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (ℓ : StrongDual ℝ (StrongDual ℝ Z)) :
    ∃ v : Z, ∀ ξ : StrongDual ℝ Z, TauCeti.strongDualPairing.flip ξ v = ℓ ξ := by
  obtain ⟨v, hv⟩ := hZ ℓ
  refine ⟨v, fun ξ ↦ ?_⟩
  rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, ← NormedSpace.dual_def]
  exact congrArg (fun f : StrongDual ℝ (StrongDual ℝ Z) ↦ f ξ) hv

private lemma isDissipPotential_fenchelDual {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (φ : Z → StrongDual ℝ Z → ℝ) (hφ_nonneg : ∀ u ξ, 0 ≤ φ u ξ) (hφ_zero : ∀ u, φ u 0 = 0) :
    IsDissipPotential (fun u v ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun ξ ↦ (φ u ξ : EReal)) v) := by
  have h0 (u : Z) (v : Z) :
      0 ≤ TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun ξ ↦ (φ u ξ : EReal)) v := by
    have h := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun ξ ↦ (φ u ξ : EReal)) 0 v
    simpa [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, hφ_zero u] using h
  refine ⟨h0, fun u ↦ le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing.flip
    fun ξ ↦ ?_) (h0 u 0), fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, zero_sub,
      ← neg_zero, EReal.neg_le_neg_iff, EReal.coe_nonneg]
    exact hφ_nonneg u ξ
  · exact TauCeti.lowerSemicontinuous_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun ξ ↦ ξ.continuous.congr fun x ↦ by rw [LinearMap.flip_apply,
        TauCeti.strongDualPairing_apply]) _
  · exact TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing.flip _

private lemma dissipConj_fenchelDual {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (φ : Z → StrongDual ℝ Z → ℝ) (hφ_cont : ∀ u, Continuous (φ u))
    (hφ_conv : ∀ u, ConvexOn ℝ Set.univ (φ u)) (u : Z) (ξ : StrongDual ℝ Z) :
    dissipConj (fun u' v ↦
        TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun η ↦ (φ u' η : EReal)) v)
      u ξ = (φ u ξ : EReal) := by
  rw [dissipConj_apply]
  have hconv : Convex ℝ {p : StrongDual ℝ Z × ℝ | (φ u p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.mp (hφ_conv u)
  exact congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := TauCeti.strongDualPairing.flip) (fenchel_rep_of_reflexive hZ) hconv
    (continuous_coe_real_ereal.comp (hφ_cont u)).lowerSemicontinuous
    (fun η ↦ EReal.coe_ne_bot _)) ξ

private lemma convexOn_hasFDerivAt_subdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {ℓ : StrongDual ℝ E} {x : E}
    (hderiv : HasFDerivAt f ℓ x) (y : E) : f x + ℓ (y - x) ≤ f y := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hderiv' : HasFDerivAt f ℓ (x + (0 : ℝ) • (y - x)) := by simpa using hderiv
  have hg : HasDerivAt g (ℓ (y - x)) 0 := hderiv'.comp_hasDerivAt 0 hline
  have hle : ℓ (y - x) ≤ f y - f x := by
    refine le_of_tendsto hg.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hf.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hsub : g t - g 0 ≤ t * (f y - f x) := by
      dsimp only [g]; rw [zero_smul, add_zero]; linarith
    rw [zero_add, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul])
  linarith

private lemma convex_quadratic_pairing {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hpos : ∀ x, 0 ≤ B x x)
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    B (a • x + b • y) (a • x + b • y) ≤ a * B x x + b * B y y := by
  have h1 : a - a ^ 2 = a * b := by nlinarith [hab]
  have h2 : b - b ^ 2 = a * b := by nlinarith [hab]
  have hdiff : a * B x x + b * B y y - B (a • x + b • y) (a • x + b • y) =
      a * b * B (x - y) (x - y) := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    calc a * B x x + b * B y y -
          (a * (a * B x x + b * B y x) + b * (a * B x y + b * B y y))
        = (a - a ^ 2) * B x x + (b - b ^ 2) * B y y - a * b * B x y - a * b * B y x := by ring
      _ = a * b * B x x + a * b * B y y - a * b * B x y - a * b * B y x := by rw [h1, h2]
      _ = a * b * (B x x - B y x - (B x y - B y y)) := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (hpos (x - y))]

private lemma convexOn_cosh_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : E ↦ c * coshDissip (L x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_coshDissip.2 (mem_univ (L x)) (mem_univ (L y)) ha hb hab
  simp only [smul_eq_mul, map_add, map_smul] at h ⊢
  linarith [mul_le_mul_of_nonneg_left h hc]

private lemma sqrt_mul_two_sinh_half_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) * (2 * Real.sinh (Real.log (x / y) / 2)) = x - y := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (Real.log (x / y) / 2) = Real.sqrt x / Real.sqrt y := by
    rw [← Real.sqrt_div hx.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hx hy)]; ring_nf
  have h2 : Real.exp (-(Real.log (x / y) / 2)) = Real.sqrt y / Real.sqrt x := by
    rw [Real.exp_neg, h1, inv_div]
  rw [h1, h2, Real.sqrt_mul hx.le]
  have hsx := (Real.sqrt_pos.mpr hx).ne'
  have hsy := (Real.sqrt_pos.mpr hy).ne'
  field_simp
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

end Helpers

/-! ### Section 4.1: Quadratic Energy, Block Dissipation, and Schur Complement -/

section QuadrEnerDiss

variable {X_s X_f : Type*} [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
  [NormedAddCommGroup X_f] [NormedSpace ℝ X_f]

/-- Product quadratic energy `\mathcal{E}_\varepsilon(U, w) = E(U) + \varepsilon e(w)` with
`E(U) = (1/2) ⟨A_s U, U⟩ - ⟨μ_s, U⟩` and `e(w) = (1/2) ⟨A_f w, w⟩ - ⟨μ_f, w⟩`. -/
def quadEnergy (A_s : X_s →L[ℝ] StrongDual ℝ X_s) (A_f : X_f →L[ℝ] StrongDual ℝ X_f)
    (μ_s : StrongDual ℝ X_s) (μ_f : StrongDual ℝ X_f) (ε : ℝ) (p : X_s × X_f) : ℝ :=
  ((1 / 2 : ℝ) * A_s p.1 p.1 - μ_s p.1) + ε * ((1 / 2 : ℝ) * A_f p.2 p.2 - μ_f p.2)

theorem quadEnergy_def (A_s : X_s →L[ℝ] StrongDual ℝ X_s) (A_f : X_f →L[ℝ] StrongDual ℝ X_f)
    (μ_s : StrongDual ℝ X_s) (μ_f : StrongDual ℝ X_f) (ε : ℝ) (p : X_s × X_f) :
    quadEnergy A_s A_f μ_s μ_f ε p =
      ((1 / 2 : ℝ) * A_s p.1 p.1 - μ_s p.1) + ε * ((1 / 2 : ℝ) * A_f p.2 p.2 - μ_f p.2) := by rfl

@[simp, grind =]
theorem quadEnergy_apply (A_s : X_s →L[ℝ] StrongDual ℝ X_s) (A_f : X_f →L[ℝ] StrongDual ℝ X_f)
    (μ_s : StrongDual ℝ X_s) (μ_f : StrongDual ℝ X_f) (ε : ℝ) (p : X_s × X_f) :
    quadEnergy A_s A_f μ_s μ_f ε p =
      ((1 / 2 : ℝ) * A_s p.1 p.1 - μ_s p.1) + ε * ((1 / 2 : ℝ) * A_f p.2 p.2 - μ_f p.2) := by rfl

/-- Fréchet derivative of `quadEnergy` at `(U, w)` for symmetric `A_s, A_f`:
`D E_ε(U, w) = (A_s U - μ_s, ε (A_f w - μ_f))`. -/
theorem hasFDerivAt_quadEnergy_pair {A_s : X_s →L[ℝ] StrongDual ℝ X_s}
    {A_f : X_f →L[ℝ] StrongDual ℝ X_f}
    (hAs : ∀ x y, A_s x y = A_s y x) (hAf : ∀ x y, A_f x y = A_f y x)
    (μ_s : StrongDual ℝ X_s) (μ_f : StrongDual ℝ X_f) (ε : ℝ) (p : X_s × X_f) :
    HasFDerivAt (quadEnergy A_s A_f μ_s μ_f ε)
      ((A_s p.1 - μ_s).coprod (ε • (A_f p.2 - μ_f))) p := by
  have hs := (hasFDerivAt_quadEnergy hAs μ_s p.1).comp p
    (ContinuousLinearMap.fst ℝ X_s X_f).hasFDerivAt
  have hf := ((hasFDerivAt_quadEnergy hAf μ_f p.2).const_mul ε).comp p
    (ContinuousLinearMap.snd ℝ X_s X_f).hasFDerivAt
  rw [show quadEnergy A_s A_f μ_s μ_f ε = fun q : X_s × X_f ↦
      ((1 / 2 : ℝ) * A_s q.1 q.1 - μ_s q.1) + ε * ((1 / 2 : ℝ) * A_f q.2 q.2 - μ_f q.2) from
    funext fun q ↦ quadEnergy_apply _ _ _ _ _ q]
  exact (hs.add hf).congr_fderiv (ContinuousLinearMap.ext fun ⟨v, z⟩ ↦ rfl)

/-- Block Onsager operator `K_block : (X_s × X_f)^* →L[ℝ] X_s × X_f` given by
`ξ ↦ (K_ss (ξ ∘ inl) + K_sf (ξ ∘ inr), K_fs (ξ ∘ inl) + K_ff (ξ ∘ inr))`. -/
def quadBlockK (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f →L[ℝ] X_f) :
    StrongDual ℝ (X_s × X_f) →L[ℝ] X_s × X_f :=
  let π_s := ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ X_s X_f)
  let π_f := ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ X_s X_f)
  (K_ss.comp π_s + K_sf.comp π_f).prod (K_fs.comp π_s + K_ff.comp π_f)

theorem quadBlockK_def (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f →L[ℝ] X_f) :
    quadBlockK K_ss K_sf K_fs K_ff =
      let π_s := ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ X_s X_f)
      let π_f := ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ X_s X_f)
      (K_ss.comp π_s + K_sf.comp π_f).prod (K_fs.comp π_s + K_ff.comp π_f) := by rfl

@[simp, grind =]
theorem quadBlockK_apply (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f →L[ℝ] X_f)
    (ξ : StrongDual ℝ (X_s × X_f)) :
    quadBlockK K_ss K_sf K_fs K_ff ξ =
      (K_ss (ξ.comp (ContinuousLinearMap.inl ℝ X_s X_f)) +
          K_sf (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f)),
        K_fs (ξ.comp (ContinuousLinearMap.inl ℝ X_s X_f)) +
          K_ff (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f))) := by rfl

/-- Evaluation of `quadBlockK` on a product covector `Ξ.coprod ζ`. -/
theorem quadBlockK_coprod (K_ss : StrongDual ℝ X_s →L[ℝ] X_s)
    (K_sf : StrongDual ℝ X_f →L[ℝ] X_s) (K_fs : StrongDual ℝ X_s →L[ℝ] X_f)
    (K_ff : StrongDual ℝ X_f →L[ℝ] X_f) (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) :
    quadBlockK K_ss K_sf K_fs K_ff (Ξ.coprod ζ) = (K_ss Ξ + K_sf ζ, K_fs Ξ + K_ff ζ) := by
  rw [quadBlockK_apply, show (Ξ.coprod ζ).comp (ContinuousLinearMap.inl ℝ X_s X_f) = Ξ by
    ext x; simp, show (Ξ.coprod ζ).comp (ContinuousLinearMap.inr ℝ X_s X_f) = ζ by ext y; simp]

/-- Schur complement effective Onsager operator `K_eff = K_ss - K_sf ∘ K_ff⁻¹ ∘ K_fs`. -/
def quadEffK (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f) :
    StrongDual ℝ X_s →L[ℝ] X_s :=
  K_ss - K_sf.comp (K_ff.symm.toContinuousLinearMap.comp K_fs)

theorem quadEffK_def (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f) :
    quadEffK K_ss K_sf K_fs K_ff =
      K_ss - K_sf.comp (K_ff.symm.toContinuousLinearMap.comp K_fs) := by rfl

@[simp, grind =]
theorem quadEffK_apply (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (Ξ : StrongDual ℝ X_s) :
    quadEffK K_ss K_sf K_fs K_ff Ξ = K_ss Ξ - K_sf (K_ff.symm (K_fs Ξ)) := by rfl

/-- Schur-complement completing-the-square identity for the block quadratic form
`⟨(Ξ, ζ), K_block (Ξ, ζ)⟩ = ⟨Ξ, K_eff Ξ⟩ + ⟨ζ + K_ff⁻¹ K_fs Ξ, K_ff (ζ + K_ff⁻¹ K_fs Ξ)⟩`. -/
theorem quadBlock_schur_identity (K_ss : StrongDual ℝ X_s →L[ℝ] X_s)
    (K_sf : StrongDual ℝ X_f →L[ℝ] X_s) (K_fs : StrongDual ℝ X_s →L[ℝ] X_f)
    (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (hK_ff : ∀ ζ₁ ζ₂ : StrongDual ℝ X_f, ζ₁ (K_ff ζ₂) = ζ₂ (K_ff ζ₁))
    (hK_sf : ∀ (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f), Ξ (K_sf ζ) = ζ (K_fs Ξ))
    (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) :
    (Ξ.coprod ζ) (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap (Ξ.coprod ζ)) =
      Ξ (quadEffK K_ss K_sf K_fs K_ff Ξ) +
        (ζ + K_ff.symm (K_fs Ξ)) (K_ff (ζ + K_ff.symm (K_fs Ξ))) := by
  let η : StrongDual ℝ X_f := K_ff.symm (K_fs Ξ)
  have hη : K_ff η = K_fs Ξ := K_ff.apply_symm_apply (K_fs Ξ)
  have h1 : Ξ (K_sf η) = η (K_ff η) := by rw [hK_sf, hη]
  have h2 : η (K_ff ζ) = Ξ (K_sf ζ) := by rw [hK_ff, hη, hK_sf]
  have h3 : ζ (K_ff η) = ζ (K_fs Ξ) := by rw [hη]
  rw [quadBlockK_coprod, quadEffK_apply, ContinuousLinearMap.coprod_apply]
  simp only [ContinuousLinearEquiv.coe_coe, map_add, map_sub, add_apply]
  change Ξ (K_ss Ξ) + Ξ (K_sf ζ) + (ζ (K_fs Ξ) + ζ (K_ff ζ)) =
    Ξ (K_ss Ξ) - Ξ (K_sf η) +
      (ζ (K_ff ζ) + η (K_ff ζ) + (ζ (K_ff η) + η (K_ff η)))
  rw [h1, h2, h3]; ring

private lemma quadBlockK_symm_components {K_ss : StrongDual ℝ X_s →L[ℝ] X_s}
    {K_sf : StrongDual ℝ X_f →L[ℝ] X_s} {K_fs : StrongDual ℝ X_s →L[ℝ] X_f}
    {K_ff : StrongDual ℝ X_f →L[ℝ] X_f}
    (hKsym : ∀ ξ η : StrongDual ℝ (X_s × X_f),
      ξ (quadBlockK K_ss K_sf K_fs K_ff η) = η (quadBlockK K_ss K_sf K_fs K_ff ξ)) :
    (∀ Ξ₁ Ξ₂ : StrongDual ℝ X_s, Ξ₁ (K_ss Ξ₂) = Ξ₂ (K_ss Ξ₁)) ∧
      (∀ ζ₁ ζ₂ : StrongDual ℝ X_f, ζ₁ (K_ff ζ₂) = ζ₂ (K_ff ζ₁)) ∧
      (∀ (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f), Ξ (K_sf ζ) = ζ (K_fs Ξ)) := by
  refine ⟨fun Ξ₁ Ξ₂ ↦ ?_, fun ζ₁ ζ₂ ↦ ?_, fun Ξ ζ ↦ ?_⟩
  · simpa [quadBlockK_coprod] using hKsym (Ξ₁.coprod 0) (Ξ₂.coprod 0)
  · simpa [quadBlockK_coprod] using
      hKsym ((0 : StrongDual ℝ X_s).coprod ζ₁) ((0 : StrongDual ℝ X_s).coprod ζ₂)
  · simpa [quadBlockK_coprod] using hKsym (Ξ.coprod 0) ((0 : StrongDual ℝ X_s).coprod ζ)

/-- Symmetry of the Schur complement `quadEffK`. -/
theorem quadEffK_symm (K_ss : StrongDual ℝ X_s →L[ℝ] X_s)
    (K_sf : StrongDual ℝ X_f →L[ℝ] X_s) (K_fs : StrongDual ℝ X_s →L[ℝ] X_f)
    (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (hK_ss : ∀ Ξ₁ Ξ₂ : StrongDual ℝ X_s, Ξ₁ (K_ss Ξ₂) = Ξ₂ (K_ss Ξ₁))
    (hK_ff : ∀ ζ₁ ζ₂ : StrongDual ℝ X_f, ζ₁ (K_ff ζ₂) = ζ₂ (K_ff ζ₁))
    (hK_sf : ∀ (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f), Ξ (K_sf ζ) = ζ (K_fs Ξ))
    (Ξ₁ Ξ₂ : StrongDual ℝ X_s) :
    Ξ₁ (quadEffK K_ss K_sf K_fs K_ff Ξ₂) = Ξ₂ (quadEffK K_ss K_sf K_fs K_ff Ξ₁) := by
  rw [quadEffK_apply, quadEffK_apply, map_sub, map_sub, hK_ss Ξ₁ Ξ₂]
  have hcross : Ξ₁ (K_sf (K_ff.symm (K_fs Ξ₂))) = Ξ₂ (K_sf (K_ff.symm (K_fs Ξ₁))) := by
    calc Ξ₁ (K_sf (K_ff.symm (K_fs Ξ₂)))
        = (K_ff.symm (K_fs Ξ₂)) (K_fs Ξ₁) := hK_sf Ξ₁ _
      _ = (K_ff.symm (K_fs Ξ₂)) (K_ff (K_ff.symm (K_fs Ξ₁))) := by rw [K_ff.apply_symm_apply]
      _ = (K_ff.symm (K_fs Ξ₁)) (K_ff (K_ff.symm (K_fs Ξ₂))) := hK_ff _ _
      _ = (K_ff.symm (K_fs Ξ₁)) (K_fs Ξ₂) := by rw [K_ff.apply_symm_apply]
      _ = Ξ₂ (K_sf (K_ff.symm (K_fs Ξ₁))) := (hK_sf Ξ₂ _).symm
  rw [hcross]

/-- Positive semidefiniteness of `quadEffK` inherited from `quadBlockK`. -/
theorem quadEffK_nonneg (K_ss : StrongDual ℝ X_s →L[ℝ] X_s)
    (K_sf : StrongDual ℝ X_f →L[ℝ] X_s) (K_fs : StrongDual ℝ X_s →L[ℝ] X_f)
    (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (hK_ff : ∀ ζ₁ ζ₂ : StrongDual ℝ X_f, ζ₁ (K_ff ζ₂) = ζ₂ (K_ff ζ₁))
    (hK_sf : ∀ (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f), Ξ (K_sf ζ) = ζ (K_fs Ξ))
    (hKpos : ∀ ξ : StrongDual ℝ (X_s × X_f),
      0 ≤ ξ (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap ξ))
    (Ξ : StrongDual ℝ X_s) :
    0 ≤ Ξ (quadEffK K_ss K_sf K_fs K_ff Ξ) := by
  let ζ := -K_ff.symm (K_fs Ξ)
  have hschur := quadBlock_schur_identity K_ss K_sf K_fs K_ff hK_ff hK_sf Ξ ζ
  rw [show ζ + K_ff.symm (K_fs Ξ) = 0 from neg_add_cancel _, map_zero, zero_apply, add_zero]
    at hschur
  simpa only [← hschur] using hKpos (Ξ.coprod ζ)

/-- Positive definiteness of `quadEffK` inherited from strict positivity of `quadBlockK`. -/
theorem quadEffK_pos (K_ss : StrongDual ℝ X_s →L[ℝ] X_s)
    (K_sf : StrongDual ℝ X_f →L[ℝ] X_s) (K_fs : StrongDual ℝ X_s →L[ℝ] X_f)
    (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (hK_ff : ∀ ζ₁ ζ₂ : StrongDual ℝ X_f, ζ₁ (K_ff ζ₂) = ζ₂ (K_ff ζ₁))
    (hK_sf : ∀ (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f), Ξ (K_sf ζ) = ζ (K_fs Ξ))
    (hKpos : ∀ ξ : StrongDual ℝ (X_s × X_f),
      ξ ≠ 0 → 0 < ξ (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap ξ))
    {Ξ : StrongDual ℝ X_s} (hΞ : Ξ ≠ 0) :
    0 < Ξ (quadEffK K_ss K_sf K_fs K_ff Ξ) := by
  let ζ := -K_ff.symm (K_fs Ξ)
  have hne : Ξ.coprod ζ ≠ 0 := fun h ↦ hΞ (ContinuousLinearMap.ext fun x ↦ by
    simpa using congrArg (fun f : StrongDual ℝ (X_s × X_f) ↦ f (x, 0)) h)
  have hschur := quadBlock_schur_identity K_ss K_sf K_fs K_ff hK_ff hK_sf Ξ ζ
  rw [show ζ + K_ff.symm (K_fs Ξ) = 0 from neg_add_cancel _, map_zero, zero_apply, add_zero]
    at hschur
  simpa only [← hschur] using hKpos (Ξ.coprod ζ) hne

section QuadBlockPotential

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Primal quadratic dissipation potential defined by Fenchel conjugation of
`ξ ↦ (1/2) ⟨ξ, K_block ξ⟩`, covering possibly degenerate `K_block`. -/
def quadBlockR (K_block : StrongDual ℝ Z →L[ℝ] Z) (_u v : Z) : EReal :=
  TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
    (fun ξ ↦ (((1 / 2 : ℝ) * ξ (K_block ξ) : ℝ) : EReal)) v

theorem quadBlockR_def (K_block : StrongDual ℝ Z →L[ℝ] Z) (u v : Z) :
    quadBlockR K_block u v = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
      (fun ξ ↦ (((1 / 2 : ℝ) * ξ (K_block ξ) : ℝ) : EReal)) v := by rfl

@[simp, grind =]
theorem quadBlockR_apply (K_block : StrongDual ℝ Z →L[ℝ] Z) (u v : Z) :
    quadBlockR K_block u v = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
      (fun ξ ↦ (((1 / 2 : ℝ) * ξ (K_block ξ) : ℝ) : EReal)) v := by rfl

/-- `quadBlockR K_block` is a dissipation potential whenever `K_block` is positive semidefinite. -/
theorem isDissipPotential_quadBlockR {K_block : StrongDual ℝ Z →L[ℝ] Z}
    (hKpos : ∀ ξ : StrongDual ℝ Z, 0 ≤ ξ (K_block ξ)) :
    IsDissipPotential (quadBlockR K_block) :=
  isDissipPotential_fenchelDual (fun _ ξ ↦ (1 / 2 : ℝ) * ξ (K_block ξ))
    (fun _ ξ ↦ mul_nonneg (by norm_num) (hKpos ξ)) (fun _ ↦ by simp)

/-- Reflexivity of a product `X_s × X_f` of reflexive real normed spaces. -/
theorem surjective_inclusionInDoubleDual_prod
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hXf : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_f)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X_s × X_f)) := by
  intro ℓ
  obtain ⟨u_s, hus⟩ := hXs
    (ℓ.comp (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ X_s X_f)))
  obtain ⟨u_f, huf⟩ := hXf
    (ℓ.comp (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ X_s X_f)))
  refine ⟨(u_s, u_f), ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  have hdecomp : ξ =
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ X_s X_f)
        (ξ.comp (ContinuousLinearMap.inl ℝ X_s X_f)) +
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ X_s X_f)
        (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f)) :=
    ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
      simp only [ContinuousLinearMap.precomp_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inr_apply]
      rw [← map_add]
      simp
  conv_rhs => rw [hdecomp, map_add]
  have hs := congrArg (fun f : StrongDual ℝ (StrongDual ℝ X_s) ↦
    f (ξ.comp (ContinuousLinearMap.inl ℝ X_s X_f))) hus
  have hf := congrArg (fun f : StrongDual ℝ (StrongDual ℝ X_f) ↦
    f (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f))) huf
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at hs hf ⊢
  rw [← hs, ← hf, ← map_add]; simp

/-- Dual dissipation potential `(quadBlockR K_block)^*(u, ξ) = (1/2) ⟨ξ, K_block ξ⟩` on a
reflexive real normed space. -/
theorem dissipConj_quadBlockR
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {K_block : StrongDual ℝ Z →L[ℝ] Z} (hKpos : ∀ ξ : StrongDual ℝ Z, 0 ≤ ξ (K_block ξ))
    (u : Z) (ξ : StrongDual ℝ Z) :
    dissipConj (quadBlockR K_block) u ξ = (((1 / 2 : ℝ) * ξ (K_block ξ) : ℝ) : EReal) := by
  let B : StrongDual ℝ Z →ₗ[ℝ] StrongDual ℝ Z →ₗ[ℝ] ℝ :=
    { toFun := fun η₁ ↦
        { toFun := fun η₂ ↦ η₁ (K_block η₂)
          map_add' := fun a b ↦ by simp
          map_smul' := fun c a ↦ by simp }
      map_add' := fun η₁ η₂ ↦ by ext a; simp
      map_smul' := fun c η₁ ↦ by ext a; simp }
  have hcont : Continuous (fun η : StrongDual ℝ Z ↦ (1 / 2 : ℝ) * η (K_block η)) :=
    continuous_const.mul
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ Z)).isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk K_block.continuous))
  have hconv : ConvexOn ℝ Set.univ (fun η : StrongDual ℝ Z ↦ (1 / 2 : ℝ) * η (K_block η)) := by
    refine ⟨convex_univ, fun η₁ _ η₂ _ a b ha hb hab ↦ ?_⟩
    have hscaled := mul_le_mul_of_nonneg_left (convex_quadratic_pairing B hKpos η₁ η₂ ha hb hab)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hscaled ⊢
    linarith
  exact dissipConj_fenchelDual hZ (fun _ η ↦ (1 / 2 : ℝ) * η (K_block η))
    (fun _ ↦ hcont) (fun _ ↦ hconv) u ξ

/-- Subdifferential characterization of `dissipConj (quadBlockR K_block)` directly from the
quadratic gap: `v ∈ ∂ R^*(u, ξ) ↔ v = K_block ξ`. -/
theorem mem_subdifferential_dissipConj_quadBlockR_iff
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {K_block : StrongDual ℝ Z →L[ℝ] Z}
    (hKsym : ∀ ξ η : StrongDual ℝ Z, ξ (K_block η) = η (K_block ξ))
    (hKpos : ∀ ξ : StrongDual ℝ Z, 0 ≤ ξ (K_block ξ))
    (u v : Z) (ξ : StrongDual ℝ Z) :
    v ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj (quadBlockR K_block) u) ξ ↔ v = K_block ξ := by
  have hconj : dissipConj (quadBlockR K_block) u =
      fun η : StrongDual ℝ Z ↦ (((1 / 2 : ℝ) * η (K_block η) : ℝ) : EReal) :=
    funext fun η ↦ dissipConj_quadBlockR hZ hKpos u η
  rw [hconj, TauCeti.mem_subdifferential_coe_iff]
  simp only [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]
  constructor
  · intro h
    refine (eq_of_forall_dual_eq fun ζ ↦ ?_).symm
    let c : ℝ := ζ (K_block ξ - v)
    let d : ℝ := ζ (K_block ζ)
    have hd : 0 ≤ d := hKpos ζ
    let t : ℝ := -c / (d + 1)
    have ht := h (ξ + t • ζ)
    rw [show ξ + t • ζ - ξ = t • ζ by abel, smul_apply, smul_eq_mul] at ht
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hKsym ξ ζ] at ht
    have hgap : 0 ≤ t * c + (1 / 2 : ℝ) * t ^ 2 * d := by
      dsimp only [c, d]; rw [map_sub] at *; linarith
    have hquad : t * c + (1 / 2 : ℝ) * t ^ 2 * d = -(c ^ 2 * (d + 2) / (2 * (d + 1) ^ 2)) := by
      dsimp only [t]; have : d + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hquad] at hgap
    have hcsq : c ^ 2 ≤ 0 := by
      nlinarith [div_nonneg (mul_nonneg (sq_nonneg c) (by linarith : 0 ≤ d + 2))
        (by positivity : 0 ≤ 2 * (d + 1) ^ 2), show 0 < d + 2 by linarith,
        mul_div_cancel₀ (c ^ 2 * (d + 2)) (by positivity : 2 * (d + 1) ^ 2 ≠ 0)]
    have hc0 : c = 0 := sq_eq_zero_iff.mp (le_antisymm hcsq (sq_nonneg c))
    dsimp only [c] at hc0; rwa [map_sub, sub_eq_zero] at hc0
  · rintro rfl η
    have hdiff : 0 ≤ (η - ξ) (K_block (η - ξ)) := hKpos (η - ξ)
    simp only [map_sub, sub_apply] at hdiff ⊢
    linarith [hKsym ξ η]

end QuadBlockPotential

/-- Rescaled quadratic dissipation potential `case1PrimalR (quadBlockR K_block) ε` is a valid
dissipation potential for all `ε : ℝ`. -/
theorem isDissipPotential_quadBlockR_eps
    {K_block : StrongDual ℝ (X_s × X_f) →L[ℝ] X_s × X_f}
    (hKpos : ∀ ξ : StrongDual ℝ (X_s × X_f), 0 ≤ ξ (K_block ξ)) (ε : ℝ) :
    IsDissipPotential (case1PrimalR (quadBlockR K_block) ε) :=
  isDissipPotential_case1PrimalR (isDissipPotential_quadBlockR hKpos) ε

/-- Exact dual formula for the `ε`-rescaled quadratic dissipation potential when `ε ≠ 0`. -/
theorem dissipConj_quadBlockR_eps
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hXf : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_f))
    {K_block : StrongDual ℝ (X_s × X_f) →L[ℝ] X_s × X_f}
    (hKpos : ∀ ξ : StrongDual ℝ (X_s × X_f), 0 ≤ ξ (K_block ξ))
    {ε : ℝ} (hε : ε ≠ 0) (u : X_s × X_f) (Ξ : StrongDual ℝ X_s) (μ : StrongDual ℝ X_f) :
    dissipConj (case1PrimalR (quadBlockR K_block) ε) u (Ξ.coprod μ) =
      (((1 / 2 : ℝ) * (Ξ.coprod (ε⁻¹ • μ)) (K_block (Ξ.coprod (ε⁻¹ • μ))) : ℝ) : EReal) := by
  rw [dissipConj_case1PrimalR _ hε,
    dissipConj_quadBlockR (surjective_inclusionInDoubleDual_prod hXs hXf) hKpos]

/-- Characterization of the NESS equation `\eqref{eq:NESSeqn}` for the quadratic product system:
`DE_s U = -Ξ`, `A_f w - μ_f = K_ff⁻¹ K_fs Ξ`, and `V = quadEffK K_ss K_sf K_fs K_ff Ξ`. -/
theorem quad_ness_iff
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hXf : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_f))
    (A_s : X_s →L[ℝ] StrongDual ℝ X_s) (A_f : X_f →L[ℝ] StrongDual ℝ X_f)
    (μ_s : StrongDual ℝ X_s) (μ_f : StrongDual ℝ X_f)
    (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (hKsym : ∀ ξ η : StrongDual ℝ (X_s × X_f),
      ξ (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap η) =
        η (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap ξ))
    (hKpos : ∀ ξ : StrongDual ℝ (X_s × X_f),
      0 ≤ ξ (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap ξ))
    (U : X_s) (w : X_f) (V : X_s) (Ξ : StrongDual ℝ X_s) :
    let DE_s : X_s → StrongDual ℝ X_s := fun x ↦ A_s x - μ_s
    let De_f : X_f → StrongDual ℝ X_f := fun y ↦ A_f y - μ_f
    let DE : X_s × X_f → StrongDual ℝ (X_s × X_f) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    IsNESSEqn (quadBlockR (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap)) DE
        (ContinuousLinearMap.inl ℝ X_s X_f) (U, w) V Ξ ↔
      DE_s U = -Ξ ∧ A_f w - μ_f = K_ff.symm (K_fs Ξ) ∧
        V = quadEffK K_ss K_sf K_fs K_ff Ξ := by
  intro DE_s De_f DE
  have hprod := surjective_inclusionInDoubleDual_prod hXs hXf
  dsimp only [DE]
  have hness := isNESSEqn_case1_iff
    (quadBlockR (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap)) DE_s De_f U w V Ξ
  dsimp only at hness
  rw [hness]
  rw [mem_subdifferential_dissipConj_quadBlockR_iff hprod hKsym hKpos, quadBlockK_coprod]
  constructor
  · rintro ⟨hpair, hDEs⟩
    have hV : V = K_ss (-DE_s U) + K_sf (-De_f w) := congrArg Prod.fst hpair
    have h0 : (0 : X_f) = K_fs (-DE_s U) + K_ff.toContinuousLinearMap (-De_f w) :=
      congrArg Prod.snd hpair
    rw [hDEs, neg_neg] at hV h0
    have hwf : De_f w = K_ff.symm (K_fs Ξ) := by
      have hk : K_ff (De_f w) = K_fs Ξ := by
        change K_ff.toContinuousLinearMap (De_f w) = K_fs Ξ
        rw [map_neg] at h0
        exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0.symm)).symm
      rw [← hk, K_ff.symm_apply_apply]
    refine ⟨hDEs, hwf, ?_⟩
    rw [hV, hwf, map_neg, ← sub_eq_add_neg, quadEffK_apply]
  · rintro ⟨hDEs, hwf, hV⟩
    refine ⟨Prod.ext ?_ ?_, hDEs⟩
    · rw [hV, hDEs, neg_neg, show De_f w = K_ff.symm (K_fs Ξ) from hwf,
        map_neg, ← sub_eq_add_neg, quadEffK_apply]
    · rw [hDEs, neg_neg, show De_f w = K_ff.symm (K_fs Ξ) from hwf]
      change (0 : X_f) = K_fs Ξ + K_ff (-K_ff.symm (K_fs Ξ))
      rw [map_neg, K_ff.apply_symm_apply, add_neg_cancel]

/-- Exact Case 1 saddle reduction of the quadratic B-function to `bQuad` with the Schur
complement `quadEffK`, plus existence of the effective BER structure `(DE_s, R_eff)`. -/
theorem quad_bFunRed_eq_bQuad
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hXf : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_f))
    (A_s : X_s →L[ℝ] StrongDual ℝ X_s) (A_f : X_f →L[ℝ] StrongDual ℝ X_f)
    (hAf : Function.Surjective A_f)
    (μ_s : StrongDual ℝ X_s) (μ_f : StrongDual ℝ X_f)
    (K_ss : StrongDual ℝ X_s →L[ℝ] X_s) (K_sf : StrongDual ℝ X_f →L[ℝ] X_s)
    (K_fs : StrongDual ℝ X_s →L[ℝ] X_f) (K_ff : StrongDual ℝ X_f ≃L[ℝ] X_f)
    (hKsym : ∀ ξ η : StrongDual ℝ (X_s × X_f),
      ξ (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap η) =
        η (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap ξ))
    (hKpos : ∀ ξ : StrongDual ℝ (X_s × X_f),
      0 ≤ ξ (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap ξ)) :
    let DE_s : X_s → StrongDual ℝ X_s := fun x ↦ A_s x - μ_s
    let De_f : X_f → StrongDual ℝ X_f := fun y ↦ A_f y - μ_f
    let DE : X_s × X_f → StrongDual ℝ (X_s × X_f) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    let R_bar := quadBlockR (quadBlockK K_ss K_sf K_fs K_ff.toContinuousLinearMap)
    let K_eff := quadEffK K_ss K_sf K_fs K_ff
    (∀ U Ξ, bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f)
      (ContinuousLinearMap.inl ℝ X_s X_f) U Ξ = (bQuad A_s K_eff μ_s U Ξ : EReal)) ∧
    ∃ R_eff : X_s → X_s → EReal,
      HasBERStructure (bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f)
        (ContinuousLinearMap.inl ℝ X_s X_f)) DE_s R_eff ∧
      ∀ U Ξ, dissipConj R_eff U Ξ = (((1 / 2 : ℝ) * Ξ (K_eff Ξ) : ℝ) : EReal) := by
  intro DE_s De_f DE R_bar K_eff
  have hprod := surjective_inclusionInDoubleDual_prod hXs hXf
  obtain ⟨_, hK_ff, hK_sf⟩ := quadBlockK_symm_components hKsym
  have hKff_pos : ∀ ζ : StrongDual ℝ X_f, 0 ≤ ζ (K_ff ζ) := fun ζ ↦ by
    simpa [quadBlockK_coprod] using hKpos ((0 : StrongDual ℝ X_s).coprod ζ)
  have hb (U : X_s) (w : X_f) (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) :
      bFun R_bar DE (U, w) (Ξ.coprod ζ) =
        (((1 / 2 : ℝ) * Ξ (K_eff Ξ) +
            (1 / 2 : ℝ) * (ζ + K_ff.symm (K_fs Ξ)) (K_ff (ζ + K_ff.symm (K_fs Ξ))) -
            ((1 / 2 : ℝ) * (-DE_s U) (K_eff (-DE_s U)) +
              (1 / 2 : ℝ) * (-De_f w + K_ff.symm (K_fs (-DE_s U)))
                (K_ff (-De_f w + K_ff.symm (K_fs (-DE_s U))))) : ℝ) : EReal) := by
    rw [bFun_apply, dissipConj_quadBlockR hprod hKpos, dissipConj_quadBlockR hprod hKpos,
      show -DE (U, w) = (-DE_s U).coprod (-De_f w) from ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        simp only [DE, neg_apply, ContinuousLinearMap.coprod_apply]; ring,
      quadBlock_schur_identity K_ss K_sf K_fs K_ff hK_ff hK_sf Ξ ζ,
      quadBlock_schur_identity K_ss K_sf K_fs K_ff hK_ff hK_sf (-DE_s U) (-De_f w),
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  have hinf (U : X_s) (w : X_f) (Ξ : StrongDual ℝ X_s) :
      (⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)) =
        (((1 / 2 : ℝ) * Ξ (K_eff Ξ) -
            ((1 / 2 : ℝ) * (-DE_s U) (K_eff (-DE_s U)) +
              (1 / 2 : ℝ) * (-De_f w + K_ff.symm (K_fs (-DE_s U)))
                (K_ff (-De_f w + K_ff.symm (K_fs (-DE_s U))))) : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_iInf fun ζ ↦ ?_)
    · have h0 := iInf_le (fun ζ ↦ bFun R_bar DE (U, w) (Ξ.coprod ζ)) (-K_ff.symm (K_fs Ξ))
      rwa [hb, neg_add_cancel, map_zero, zero_apply, mul_zero, add_zero] at h0
    · rw [hb, EReal.coe_le_coe_iff]
      linarith [hKff_pos (ζ + K_ff.symm (K_fs Ξ))]
  have hsup (U : X_s) (Ξ : StrongDual ℝ X_s) :
      (⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)) =
        (bQuad A_s K_eff μ_s U Ξ : EReal) := by
    have hDE_eval : (-DE_s U) (K_eff (-DE_s U)) = (A_s U - μ_s) (K_eff (A_s U - μ_s)) := by
      simp only [DE_s, map_neg, neg_apply, neg_neg]
    refine le_antisymm (iSup_le fun w ↦ ?_) ?_
    · rw [hinf, bQuad_apply, hDE_eval, EReal.coe_le_coe_iff]
      linarith [hKff_pos (-De_f w + K_ff.symm (K_fs (-DE_s U)))]
    · obtain ⟨w₀, hw₀⟩ := hAf (μ_f + K_ff.symm (K_fs (-DE_s U)))
      have hzero : -De_f w₀ + K_ff.symm (K_fs (-DE_s U)) = 0 := by
        dsimp only [De_f]; rw [hw₀]; abel
      refine le_trans (le_of_eq ?_)
        (le_iSup (fun w : X_f ↦ ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)) w₀)
      rw [hinf, hzero, map_zero, zero_apply, mul_zero, add_zero, hDE_eval, bQuad_apply]
  refine ⟨fun U Ξ ↦ by rw [bFunRed_case1_eq, hsup], ?_⟩
  have hzero (U : X_s) :
      (⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) ((-DE_s U).coprod ζ)) = 0 := by
    rw [hsup U (-DE_s U), bQuad_apply]
    simp only [DE_s, map_neg, neg_apply, neg_neg, sub_self, EReal.coe_zero]
  have hlsc (U : X_s) : LowerSemicontinuous (fun Ξ : StrongDual ℝ X_s ↦
      ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)) := by
    rw [show (fun Ξ : StrongDual ℝ X_s ↦
        ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)) =
        fun Ξ ↦ (bQuad A_s K_eff μ_s U Ξ : EReal) from funext (hsup U)]
    refine (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous
    exact (continuous_const.mul ((ContinuousLinearMap.id ℝ
      (StrongDual ℝ X_s)).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk K_eff.continuous))).sub continuous_const
  obtain ⟨R_eff, hBER, hconj⟩ := case1_hasBERStructure (isDissipPotential_quadBlockR hKpos) hXs
    (fun p ξ ↦ by rw [dissipConj_quadBlockR hprod hKpos]; exact EReal.coe_ne_top _)
    hzero hlsc
  have hBER' : HasBERStructure (bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f)
      (ContinuousLinearMap.inl ℝ X_s X_f)) DE_s R_eff := by
    rw [hasBERStructure_iff] at hBER ⊢
    exact ⟨hBER.1, fun U Ξ ↦ by rw [bFunRed_case1_eq, hBER.2 U Ξ]⟩
  refine ⟨R_eff, hBER', fun U Ξ ↦ ?_⟩
  dsimp only [R_bar, DE] at hsup
  rw [hconj U Ξ]; dsimp only
  rw [hsup U Ξ, hsup U 0, bQuad_apply, bQuad_apply, map_zero, zero_apply, mul_zero, zero_sub,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- Counterexample for the §4.1 erratum (`ltx:1700–1703`): distributing `1/2` over `μ` in
`E(u) = (1/2) * (1 * u - 2) * u` gives `deriv E 1 = 0 ≠ -1 = 1 * 1 - 2`. -/
theorem quadEnergy_factor_two_counterexample :
    let E_printed : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 * u - 2) * u
    deriv E_printed 1 = 0 ∧ deriv E_printed 1 ≠ (1 : ℝ) * 1 - 2 := by
  intro E_printed
  have hd : HasDerivAt E_printed 0 1 := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 * u - 2) 1 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (1 : ℝ)).sub_const 2
    convert (hlin.const_mul (1 / 2 : ℝ)).mul (hasDerivAt_id (1 : ℝ)) using 1
    · ext u; simp [E_printed]
    · norm_num
  rw [hd.deriv]
  exact ⟨rfl, by norm_num⟩

end QuadrEnerDiss

/-! ### Section 4.2: Two Binary Reactions Generate One Ternary Reaction -/

section BinaryTernaryReact

private lemma toDual_euclidean_single (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v (EuclideanSpace.single i 1) = v i := by
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp

private lemma dual_prod_coord (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (ζ : StrongDual ℝ ℝ) (i : Fin 3) :
    (Ξ.coprod ζ) (EuclideanSpace.single i 1, 0) = Ξ (EuclideanSpace.single i 1) ∧
      (Ξ.coprod ζ) (0, 1) = ζ 1 := by
  simp [ContinuousLinearMap.coprod_apply]

/-- Dual dissipation potential on `EuclideanSpace ℝ (Fin 3) × ℝ` for the slow-fast binary
reaction system (`\eqref{eq:EBz.R*cosh}`), clamping densities with `max 0 ·`. -/
def reactFastRStarDual (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) : ℝ :=
  reactFastRStar κ₁ κ₂ aStar bStar cStar wStar
    (max 0 (p.1 0)) (max 0 (p.1 1)) (max 0 (p.1 2)) (max 0 p.2)
    (ξ (EuclideanSpace.single 0 1, 0)) (ξ (EuclideanSpace.single 1 1, 0))
    (ξ (EuclideanSpace.single 2 1, 0)) (ξ (0, 1))

theorem reactFastRStarDual_def (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ =
      reactFastRStar κ₁ κ₂ aStar bStar cStar wStar
        (max 0 (p.1 0)) (max 0 (p.1 1)) (max 0 (p.1 2)) (max 0 p.2)
        (ξ (EuclideanSpace.single 0 1, 0)) (ξ (EuclideanSpace.single 1 1, 0))
        (ξ (EuclideanSpace.single 2 1, 0)) (ξ (0, 1)) := by rfl

@[simp, grind =]
theorem reactFastRStarDual_apply (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ =
      reactFastRStar κ₁ κ₂ aStar bStar cStar wStar
        (max 0 (p.1 0)) (max 0 (p.1 1)) (max 0 (p.1 2)) (max 0 p.2)
        (ξ (EuclideanSpace.single 0 1, 0)) (ξ (EuclideanSpace.single 1 1, 0))
        (ξ (EuclideanSpace.single 2 1, 0)) (ξ (0, 1)) := by rfl

/-- Primal dissipation potential for the slow-fast binary reaction system via Fenchel conjugation
of `reactFastRStarDual`. -/
def reactFastPrimalR (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p v : EuclideanSpace ℝ (Fin 3) × ℝ) : EReal :=
  TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
    (fun ξ ↦ (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ : EReal)) v

theorem reactFastPrimalR_def (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar p v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (fun ξ ↦ (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ : EReal)) v := by rfl

@[simp, grind =]
theorem reactFastPrimalR_apply (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar p v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (fun ξ ↦ (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ : EReal)) v := by rfl

private lemma reactFastRStarDual_nonneg {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (aStar bStar cStar wStar : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    0 ≤ reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ := by
  rw [reactFastRStarDual_apply, reactFastRStar_def]
  exact add_nonneg (mul_nonneg (mul_nonneg hκ₁ (Real.sqrt_nonneg _)) (coshDissip_nonneg _))
    (mul_nonneg (mul_nonneg hκ₂ (Real.sqrt_nonneg _)) (coshDissip_nonneg _))

private lemma reactFastRStarDual_continuous (κ₁ κ₂ aStar bStar cStar wStar : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    Continuous (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p) := by
  have hev (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
      Continuous (fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ξ v) :=
    continuous_eval_const v
  simp only [funext (reactFastRStarDual_apply κ₁ κ₂ aStar bStar cStar wStar p), reactFastRStar_def]
  exact (continuous_const.mul (continuous_coshDissip.comp
    (((hev _).add (hev _)).sub (hev _)))).add
    (continuous_const.mul (continuous_coshDissip.comp (((hev _).sub (hev _)).add (hev _))))

private lemma reactFastRStarDual_convexOn {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (aStar bStar cStar wStar : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ConvexOn ℝ Set.univ (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p) := by
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦
        ξ (EuclideanSpace.single 0 1, 0) + ξ (EuclideanSpace.single 1 1, 0) - ξ (0, 1)
      map_add' := fun ξ η ↦ by simp; ring
      map_smul' := fun c ξ ↦ by simp; ring }
  let L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦
        ξ (EuclideanSpace.single 0 1, 0) - ξ (EuclideanSpace.single 2 1, 0) + ξ (0, 1)
      map_add' := fun ξ η ↦ by simp; ring
      map_smul' := fun c ξ ↦ by simp; ring }
  have h1 := convexOn_cosh_linear L₁ (mul_nonneg hκ₁ (Real.sqrt_nonneg
    (max 0 (p.1 0) * max 0 (p.1 1) * max 0 p.2 / (aStar * bStar * wStar))))
  have h2 := convexOn_cosh_linear L₂ (mul_nonneg hκ₂ (Real.sqrt_nonneg
    (max 0 (p.1 0) * max 0 (p.1 2) * max 0 p.2 / (aStar * cStar * wStar))))
  convert h1.add h2 using 1
  ext ξ
  simp [reactFastRStarDual_apply, reactFastRStar_def, L₁, L₂]

/-- `reactFastPrimalR` is a valid dissipation potential for `0 ≤ κ₁, κ₂`. -/
theorem isDissipPotential_reactFastPrimalR {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (aStar bStar cStar wStar : ℝ) :
    IsDissipPotential (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) :=
  isDissipPotential_fenchelDual (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar)
    (fun p ξ ↦ reactFastRStarDual_nonneg hκ₁ hκ₂ aStar bStar cStar wStar p ξ)
    (fun p ↦ by simp [reactFastRStarDual_apply, reactFastRStar_def])

/-- Dual conjugate of `reactFastPrimalR` equals `reactFastRStarDual`. -/
theorem dissipConj_reactFastPrimalR {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (aStar bStar cStar wStar : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ)
    (ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    dissipConj (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) p ξ =
      (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p ξ : EReal) :=
  dissipConj_fenchelDual
    (surjective_inclusionInDoubleDual_prod
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional)
    (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar)
    (reactFastRStarDual_continuous κ₁ κ₂ aStar bStar cStar wStar)
    (reactFastRStarDual_convexOn hκ₁ hκ₂ aStar bStar cStar wStar) p ξ

/-- `ε`-rescaling of `reactFastPrimalR` is a dissipation potential for all `ε : ℝ`. -/
theorem isDissipPotential_reactFastPrimalR_eps {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (aStar bStar cStar wStar ε : ℝ) :
    IsDissipPotential (case1PrimalR (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) ε) :=
  isDissipPotential_case1PrimalR
    (isDissipPotential_reactFastPrimalR hκ₁ hκ₂ aStar bStar cStar wStar) ε

/-- Exact dual formula for the `ε`-rescaled binary-reaction dissipation potential when `ε ≠ 0`. -/
theorem dissipConj_reactFastPrimalR_eps {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (aStar bStar cStar wStar : ℝ) {ε : ℝ} (hε : ε ≠ 0) (p : EuclideanSpace ℝ (Fin 3) × ℝ)
    (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) (μ : StrongDual ℝ ℝ) :
    dissipConj (case1PrimalR (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) ε) p
        (Ξ.coprod μ) =
      (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar p (Ξ.coprod (ε⁻¹ • μ)) : EReal) := by
  rw [dissipConj_case1PrimalR _ hε, dissipConj_reactFastPrimalR hκ₁ hκ₂]

/-- Effective dual dissipation potential on `EuclideanSpace ℝ (Fin 3)` for the limiting ternary
reaction `2A + B ⇌ C`, clamping slow densities with `max 0 ·`. -/
def reactEffRStarDual (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  reactEffRStar κ₁ κ₂ aStar bStar cStar (max 0 (U 0)) (max 0 (U 1)) (max 0 (U 2))
    (Ξ (EuclideanSpace.single 0 1)) (Ξ (EuclideanSpace.single 1 1))
    (Ξ (EuclideanSpace.single 2 1))

theorem reactEffRStarDual_def (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
    reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ =
      reactEffRStar κ₁ κ₂ aStar bStar cStar (max 0 (U 0)) (max 0 (U 1)) (max 0 (U 2))
        (Ξ (EuclideanSpace.single 0 1)) (Ξ (EuclideanSpace.single 1 1))
        (Ξ (EuclideanSpace.single 2 1)) := by rfl

@[simp, grind =]
theorem reactEffRStarDual_apply (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
    reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ =
      reactEffRStar κ₁ κ₂ aStar bStar cStar (max 0 (U 0)) (max 0 (U 1)) (max 0 (U 2))
        (Ξ (EuclideanSpace.single 0 1)) (Ξ (EuclideanSpace.single 1 1))
        (Ξ (EuclideanSpace.single 2 1)) := by rfl

/-- Effective primal dissipation potential for the limiting ternary reaction `2A + B ⇌ C`. -/
def reactEffPrimalR (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) : EReal :=
  TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
    (fun Ξ ↦ (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ : EReal)) v

theorem reactEffPrimalR_def (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) :
    reactEffPrimalR κ₁ κ₂ aStar bStar cStar U v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (fun Ξ ↦ (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ : EReal)) v := by rfl

@[simp, grind =]
theorem reactEffPrimalR_apply (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) :
    reactEffPrimalR κ₁ κ₂ aStar bStar cStar U v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (fun Ξ ↦ (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ : EReal)) v := by rfl

private lemma reactEffRStarDual_nonneg {κ₁ κ₂ aStar : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (haStar : 0 ≤ aStar) (bStar cStar : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ := by
  rw [reactEffRStarDual_apply, reactEffRStar_def, kappaEff_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hκ₁ hκ₂) haStar)
    (add_nonneg (mul_nonneg hκ₁ haStar) (mul_nonneg hκ₂ (le_max_left 0 _))))
    (Real.sqrt_nonneg _)) (coshDissip_nonneg _)

private lemma reactEffRStarDual_continuous (κ₁ κ₂ aStar bStar cStar : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    Continuous (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U) := by
  have hev (v : EuclideanSpace ℝ (Fin 3)) :
      Continuous (fun Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) ↦ Ξ v) :=
    continuous_eval_const v
  simp only [funext (reactEffRStarDual_apply κ₁ κ₂ aStar bStar cStar U), reactEffRStar_def]
  exact continuous_const.mul (continuous_coshDissip.comp
    (((continuous_const.mul (hev _)).add (hev _)).sub (hev _)))

private lemma reactEffRStarDual_convexOn {κ₁ κ₂ aStar : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (haStar : 0 ≤ aStar) (bStar cStar : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    ConvexOn ℝ Set.univ (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
    { toFun := fun Ξ ↦ 2 * Ξ (EuclideanSpace.single 0 1) +
        Ξ (EuclideanSpace.single 1 1) - Ξ (EuclideanSpace.single 2 1)
      map_add' := fun ξ η ↦ by simp; ring
      map_smul' := fun c ξ ↦ by simp; ring }
  have hk : 0 ≤ kappaEff κ₁ κ₂ aStar (max 0 (U 0)) := by
    rw [kappaEff_def]
    exact div_nonneg (mul_nonneg (mul_nonneg hκ₁ hκ₂) haStar)
      (add_nonneg (mul_nonneg hκ₁ haStar) (mul_nonneg hκ₂ (le_max_left 0 _)))
  have h := convexOn_cosh_linear L (mul_nonneg hk (Real.sqrt_nonneg
    (max 0 (U 0) ^ 2 * max 0 (U 1) * max 0 (U 2) / (aStar ^ 2 * bStar * cStar))))
  convert h using 2 with Ξ
  simp only [reactEffRStarDual_apply, reactEffRStar_def, L, LinearMap.coe_mk, AddHom.coe_mk]

/-- `reactEffPrimalR` is a valid dissipation potential for `0 ≤ κ₁, κ₂, aStar`. -/
theorem isDissipPotential_reactEffPrimalR {κ₁ κ₂ aStar : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (haStar : 0 ≤ aStar) (bStar cStar : ℝ) :
    IsDissipPotential (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) :=
  isDissipPotential_fenchelDual (reactEffRStarDual κ₁ κ₂ aStar bStar cStar)
    (fun U Ξ ↦ reactEffRStarDual_nonneg hκ₁ hκ₂ haStar bStar cStar U Ξ)
    (fun U ↦ by simp [reactEffRStarDual_apply, reactEffRStar_def])

/-- Dual conjugate of `reactEffPrimalR` equals `reactEffRStarDual`. -/
theorem dissipConj_reactEffPrimalR {κ₁ κ₂ aStar : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (haStar : 0 ≤ aStar) (bStar cStar : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
    dissipConj (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) U Ξ =
      (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ : EReal) :=
  dissipConj_fenchelDual TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (reactEffRStarDual κ₁ κ₂ aStar bStar cStar)
    (reactEffRStarDual_continuous κ₁ κ₂ aStar bStar cStar)
    (reactEffRStarDual_convexOn hκ₁ hκ₂ haStar bStar cStar) U Ξ

/-- `bFun (reactEffPrimalR ...) DE_s` carries the canonical BER structure
`(DE_s, reactEffPrimalR)`. -/
theorem hasBERStructure_reactEffPrimalR {κ₁ κ₂ aStar : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (haStar : 0 ≤ aStar) (bStar cStar : ℝ)
    (DE_s : EuclideanSpace ℝ (Fin 3) → StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
    HasBERStructure (bFun (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) DE_s) DE_s
      (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) :=
  hasBERStructure_iff.mpr
    ⟨isDissipPotential_reactEffPrimalR hκ₁ hκ₂ haStar bStar cStar, fun _ _ ↦ rfl⟩

/-- Dual differential of the slow Boltzmann free energy `DE_s(U) = (log(a/a_*), log(b/b_*),
log(c/c_*))`. -/
def reactSlowBoltzmannDE (aStar bStar cStar : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
    !₂[Real.log (U 0 / aStar), Real.log (U 1 / bStar), Real.log (U 2 / cStar)]

theorem reactSlowBoltzmannDE_def (aStar bStar cStar : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    reactSlowBoltzmannDE aStar bStar cStar U =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        !₂[Real.log (U 0 / aStar), Real.log (U 1 / bStar), Real.log (U 2 / cStar)] := by rfl

@[simp, grind =]
theorem reactSlowBoltzmannDE_apply (aStar bStar cStar : ℝ)
    (U v : EuclideanSpace ℝ (Fin 3)) :
    reactSlowBoltzmannDE aStar bStar cStar U v =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        !₂[Real.log (U 0 / aStar), Real.log (U 1 / bStar), Real.log (U 2 / cStar)] v := by rfl

/-- Dual differential of the fast Boltzmann free energy `De(w) = log(w/w_*)`. -/
def reactFastBoltzmannDe (wStar w : ℝ) : StrongDual ℝ ℝ :=
  (Real.log (w / wStar)) • ContinuousLinearMap.id ℝ ℝ

theorem reactFastBoltzmannDe_def (wStar w : ℝ) :
    reactFastBoltzmannDe wStar w = (Real.log (w / wStar)) • ContinuousLinearMap.id ℝ ℝ := by rfl

@[simp, grind =]
theorem reactFastBoltzmannDe_apply (wStar w z : ℝ) :
    reactFastBoltzmannDe wStar w z = Real.log (w / wStar) * z := by rfl

/-- Fréchet derivative of `reactSlowE` on the positive orthant equals `reactSlowBoltzmannDE`. -/
theorem hasFDerivAt_reactSlowE_eq_boltzmannDE {aStar bStar cStar : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar)
    {U : EuclideanSpace ℝ (Fin 3)} (hU0 : 0 < U 0) (hU1 : 0 < U 1) (hU2 : 0 < U 2) :
    HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 3) ↦
        reactSlowE aStar bStar cStar (V 0) (V 1) (V 2))
      (reactSlowBoltzmannDE aStar bStar cStar U) U := by
  have hU : !₂[U 0, U 1, U 2] = U := by ext i; fin_cases i <;> rfl
  have hgrad := hasGradientAt_reactSlowE haStar hbStar hcStar hU0 hU1 hU2
  rw [hasGradientAt_iff_hasFDerivAt, hU] at hgrad
  exact hgrad

private lemma reactSlowBoltzmannDE_single (aStar bStar cStar : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    reactSlowBoltzmannDE aStar bStar cStar U (EuclideanSpace.single 0 1) =
        Real.log (U 0 / aStar) ∧
      reactSlowBoltzmannDE aStar bStar cStar U (EuclideanSpace.single 1 1) =
        Real.log (U 1 / bStar) ∧
      reactSlowBoltzmannDE aStar bStar cStar U (EuclideanSpace.single 2 1) =
        Real.log (U 2 / cStar) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [reactSlowBoltzmannDE_def, toDual_euclidean_single] <;> simp

/-- Case 1 B-function evaluation and saddle reduction for the slow-fast binary-to-ternary
reaction system (`\eqref{eq:RRE.bin2.eps0}` → `\eqref{eq:RRE.ter}`):
for positive concentrations `U > 0`, `bFun` matches `reactFastB` for `w > 0`,
`sup_{w > 0} inf_ζ bFun` equals `bFun (reactEffPrimalR ...) (reactSlowBoltzmannDE ...) U Ξ`,
and vanishes at `Ξ = -reactSlowBoltzmannDE ... U`. -/
theorem react_case1_bFun_red_eq_ber {κ₁ κ₂ aStar bStar cStar wStar : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar)
    {U : EuclideanSpace ℝ (Fin 3)} (hU0 : 0 < U 0) (hU1 : 0 < U 1) (hU2 : 0 < U 2) :
    let DE_s := reactSlowBoltzmannDE aStar bStar cStar
    let DE : EuclideanSpace ℝ (Fin 3) × ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      fun p ↦ (DE_s p.1).coprod (reactFastBoltzmannDe wStar p.2)
    let R_fast := reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar
    let R_eff := reactEffPrimalR κ₁ κ₂ aStar bStar cStar
    (∀ w : ℝ, 0 < w → ∀ (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (ζ : StrongDual ℝ ℝ),
      bFun R_fast DE (U, w) (Ξ.coprod ζ) =
        (reactFastB κ₁ κ₂ aStar bStar cStar wStar (U 0) (U 1) (U 2) w
          (Ξ (EuclideanSpace.single 0 1)) (Ξ (EuclideanSpace.single 1 1))
          (Ξ (EuclideanSpace.single 2 1)) (ζ 1) : EReal)) ∧
    (∀ Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)),
      (⨆ w ∈ Set.Ioi (0 : ℝ), ⨅ ζ : StrongDual ℝ ℝ, bFun R_fast DE (U, w) (Ξ.coprod ζ)) =
        bFun R_eff DE_s U Ξ) ∧
    (⨆ w ∈ Set.Ioi (0 : ℝ), ⨅ ζ : StrongDual ℝ ℝ,
      bFun R_fast DE (U, w) ((-DE_s U).coprod ζ)) = 0 := by
  intro DE_s DE R_fast R_eff
  have hDEs := reactSlowBoltzmannDE_single aStar bStar cStar U
  have hb (w : ℝ) (hw : 0 < w) (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
      (ζ : StrongDual ℝ ℝ) :
      bFun R_fast DE (U, w) (Ξ.coprod ζ) =
        (reactFastB κ₁ κ₂ aStar bStar cStar wStar (U 0) (U 1) (U 2) w
          (Ξ (EuclideanSpace.single 0 1)) (Ξ (EuclideanSpace.single 1 1))
          (Ξ (EuclideanSpace.single 2 1)) (ζ 1) : EReal) := by
    rw [bFun_apply, dissipConj_reactFastPrimalR hκ₁.le hκ₂.le,
      dissipConj_reactFastPrimalR hκ₁.le hκ₂.le,
      show -DE (U, w) = (-DE_s U).coprod (-reactFastBoltzmannDe wStar w) from
        ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
          simp only [DE, neg_apply, ContinuousLinearMap.coprod_apply]; ring,
      reactFastRStarDual_apply, reactFastRStarDual_apply,
      max_eq_right hU0.le, max_eq_right hU1.le, max_eq_right hU2.le, max_eq_right hw.le,
      (dual_prod_coord Ξ ζ 0).1, (dual_prod_coord Ξ ζ 1).1, (dual_prod_coord Ξ ζ 2).1,
      (dual_prod_coord Ξ ζ 0).2,
      (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 0).1,
      (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 1).1,
      (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 2).1,
      (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 0).2]
    dsimp only [DE_s]
    simp only [neg_apply, hDEs.1, hDEs.2.1, hDEs.2.2, reactFastBoltzmannDe_apply, mul_one,
      ← EReal.coe_sub, reactFastB_def]
  have hred (Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) :
      (⨆ w ∈ Set.Ioi (0 : ℝ), ⨅ ζ : StrongDual ℝ ℝ, bFun R_fast DE (U, w) (Ξ.coprod ζ)) =
        bFun R_eff DE_s U Ξ := by
    let ξ₁ := Ξ (EuclideanSpace.single 0 1)
    let ξ₂ := Ξ (EuclideanSpace.single 1 1)
    let ξ₃ := Ξ (EuclideanSpace.single 2 1)
    have hinf (w : ℝ) (hw : 0 < w) :
        (⨅ ζ : StrongDual ℝ ℝ, bFun R_fast DE (U, w) (Ξ.coprod ζ)) =
          ((sInf ((fun ζ : ℝ ↦
            reactFastB κ₁ κ₂ aStar bStar cStar wStar (U 0) (U 1) (U 2) w ξ₁ ξ₂ ξ₃ ζ) ''
              Set.univ) : ℝ) : EReal) := by
      have hleast := isLeast_reactFastB hκ₁ hκ₂ haStar hbStar hcStar hwStar hU0 hU1 hU2 hw
        ξ₁ ξ₂ ξ₃
      rw [hleast.csInf_eq]
      obtain ⟨r₀, -, hr₀⟩ := hleast.1
      refine le_antisymm ?_ (le_iInf fun ζ ↦ ?_)
      · let ζ₀ : StrongDual ℝ ℝ := r₀ • ContinuousLinearMap.id ℝ ℝ
        refine (iInf_le (fun ζ ↦ bFun R_fast DE (U, w) (Ξ.coprod ζ)) ζ₀).trans_eq ?_
        dsimp only at hr₀
        rw [hb w hw Ξ ζ₀, show ζ₀ 1 = r₀ by simp [ζ₀], hr₀]
      · rw [hb w hw Ξ ζ, EReal.coe_le_coe_iff]
        exact hleast.2 ⟨ζ 1, Set.mem_univ _, rfl⟩
    have hgreat := isGreatest_sInf_reactFastB hκ₁ hκ₂ haStar hbStar hcStar hwStar hU0 hU1 hU2
      ξ₁ ξ₂ ξ₃
    have hsup : (⨆ w ∈ Set.Ioi (0 : ℝ),
          ⨅ ζ : StrongDual ℝ ℝ, bFun R_fast DE (U, w) (Ξ.coprod ζ)) =
        ((sSup ((fun w : ℝ ↦ sInf ((fun ζ : ℝ ↦
          reactFastB κ₁ κ₂ aStar bStar cStar wStar (U 0) (U 1) (U 2) w ξ₁ ξ₂ ξ₃ ζ) ''
            Set.univ)) '' Set.Ioi 0) : ℝ) : EReal) := by
      rw [hgreat.csSup_eq]
      obtain ⟨w₀, hw₀, hw₀_eq⟩ := hgreat.1
      refine le_antisymm (iSup₂_le fun w hw ↦ ?_) ?_
      · rw [hinf w hw, EReal.coe_le_coe_iff]; exact hgreat.2 ⟨w, hw, rfl⟩
      · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun w _ ↦
          ⨅ ζ : StrongDual ℝ ℝ, bFun R_fast DE (U, w) (Ξ.coprod ζ)) w₀ hw₀)
        dsimp only at hw₀_eq
        rw [hinf w₀ hw₀, hw₀_eq]
    rw [hsup, reactBRed_eq_ber hκ₁ hκ₂ haStar hbStar hcStar hwStar hU0 hU1 hU2 ξ₁ ξ₂ ξ₃,
      bFun_apply, dissipConj_reactEffPrimalR hκ₁.le hκ₂.le haStar.le,
      dissipConj_reactEffPrimalR hκ₁.le hκ₂.le haStar.le,
      reactEffRStarDual_apply, reactEffRStarDual_apply,
      max_eq_right hU0.le, max_eq_right hU1.le, max_eq_right hU2.le]
    dsimp only [DE_s]
    simp only [neg_apply, hDEs.1, hDEs.2.1, hDEs.2.2, EReal.coe_sub]
    rfl
  refine ⟨hb, hred, ?_⟩
  rw [hred (-DE_s U)]
  exact bFun_neg_deriv (isDissipPotential_reactEffPrimalR hκ₁.le hκ₂.le haStar.le bStar cStar)
    DE_s U (by rw [dissipConj_reactEffPrimalR hκ₁.le hκ₂.le haStar.le]; exact EReal.coe_ne_top _)

private lemma reactFast_log1 {aStar bStar wStar a b w : ℝ} (haStar : 0 < aStar)
    (hbStar : 0 < bStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    -Real.log (a / aStar) + -Real.log (b / bStar) - -Real.log (w / wStar) =
      Real.log ((w / wStar) / (a * b / (aStar * bStar))) := by
  have hab : 0 < a * b / (aStar * bStar) := div_pos (mul_pos ha hb) (mul_pos haStar hbStar)
  rw [Real.log_div (div_pos hw hwStar).ne' hab.ne',
    Real.log_div (mul_pos ha hb).ne' (mul_pos haStar hbStar).ne',
    Real.log_mul ha.ne' hb.ne', Real.log_mul haStar.ne' hbStar.ne',
    Real.log_div ha.ne' haStar.ne', Real.log_div hb.ne' hbStar.ne',
    Real.log_div hw.ne' hwStar.ne']
  ring

private lemma reactFast_log2 {aStar cStar wStar a c w : ℝ} (haStar : 0 < aStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hc : 0 < c) (hw : 0 < w) :
    -Real.log (a / aStar) - -Real.log (c / cStar) + -Real.log (w / wStar) =
      Real.log ((c / cStar) / (a * w / (aStar * wStar))) := by
  have haw : 0 < a * w / (aStar * wStar) := div_pos (mul_pos ha hw) (mul_pos haStar hwStar)
  rw [Real.log_div (div_pos hc hcStar).ne' haw.ne',
    Real.log_div (mul_pos ha hw).ne' (mul_pos haStar hwStar).ne',
    Real.log_mul ha.ne' hw.ne', Real.log_mul haStar.ne' hwStar.ne',
    Real.log_div ha.ne' haStar.ne', Real.log_div hc.ne' hcStar.ne',
    Real.log_div hw.ne' hwStar.ne']
  ring

private lemma reactFast_flux1 {κ₁ aStar bStar wStar a b w : ℝ} (haStar : 0 < aStar)
    (hbStar : 0 < bStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)) *
        (2 * Real.sinh (Real.log ((w / wStar) / (a * b / (aStar * bStar))) / 2)) =
      κ₁ * (w / wStar - a * b / (aStar * bStar)) := by
  have hs := sqrt_mul_two_sinh_half_log_div (div_pos hw hwStar)
    (div_pos (mul_pos ha hb) (mul_pos haStar hbStar))
  rw [show (w / wStar) * (a * b / (aStar * bStar)) = a * b * w / (aStar * bStar * wStar) by ring]
    at hs
  rw [mul_assoc, hs]

private lemma reactFast_flux2 {κ₂ aStar cStar wStar a c w : ℝ} (haStar : 0 < aStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hc : 0 < c) (hw : 0 < w) :
    κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar)) *
        (2 * Real.sinh (Real.log ((c / cStar) / (a * w / (aStar * wStar))) / 2)) =
      κ₂ * (c / cStar - a * w / (aStar * wStar)) := by
  have hs := sqrt_mul_two_sinh_half_log_div (div_pos hc hcStar)
    (div_pos (mul_pos ha hw) (mul_pos haStar hwStar))
  rw [show (c / cStar) * (a * w / (aStar * wStar)) = a * c * w / (aStar * cStar * wStar) by ring]
    at hs
  rw [mul_assoc, hs]

private lemma hasGradientAt_reactFastRStar (κ₁ κ₂ aStar bStar cStar wStar a b c w
    ξ₁ ξ₂ ξ₃ ζ : ℝ) :
    HasGradientAt
      (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w (ξ 0) (ξ 1) (ξ 2) (ξ 3))
      ((κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar)) *
          (2 * Real.sinh ((ξ₁ + ξ₂ - ζ) / 2))) • !₂[(1 : ℝ), 1, 0, -1] +
        (κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar)) *
          (2 * Real.sinh ((ξ₁ - ξ₃ + ζ) / 2))) • !₂[(1 : ℝ), 0, -1, 1])
      !₂[ξ₁, ξ₂, ξ₃, ζ] := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g := κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar))
  let h := κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))
  let p (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc1 := ((hasDerivAt_coshDissip (ξ₁ + ξ₂ - ζ)).comp_hasFDerivAt !₂[ξ₁, ξ₂, ξ₃, ζ]
    (((p 0).hasFDerivAt.add (p 1).hasFDerivAt).sub (p 3).hasFDerivAt)).const_mul g
  have hc2 := ((hasDerivAt_coshDissip (ξ₁ - ξ₃ + ζ)).comp_hasFDerivAt !₂[ξ₁, ξ₂, ξ₃, ζ]
    (((p 0).hasFDerivAt.sub (p 2).hasFDerivAt).add (p 3).hasFDerivAt)).const_mul h
  rw [smul_smul] at hc1 hc2
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))
          ((g * (2 * Real.sinh ((ξ₁ + ξ₂ - ζ) / 2))) • !₂[(1 : ℝ), 1, 0, -1] +
            (h * (2 * Real.sinh ((ξ₁ - ξ₃ + ζ) / 2))) • !₂[(1 : ℝ), 0, -1, 1]) =
        (g * (2 * Real.sinh ((ξ₁ + ξ₂ - ζ) / 2))) • (p 0 + p 1 - p 3) +
          (h * (2 * Real.sinh ((ξ₁ - ξ₃ + ζ) / 2))) • (p 0 - p 2 + p 3) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.add_apply, PiLp.smul_apply, add_apply, sub_apply, smul_apply,
      smul_eq_mul, p, EuclideanSpace.coe_proj, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  rw [hdual, show (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w (ξ 0) (ξ 1) (ξ 2) (ξ 3)) =
      fun ξ ↦ g * coshDissip ((p 0) ξ + (p 1) ξ - (p 3) ξ) +
        h * coshDissip ((p 0) ξ - (p 2) ξ + (p 3) ξ) from funext fun ξ ↦ by
    rw [reactFastRStar_def]; rfl]
  exact hc1.add hc2

/-- Exact gradient of the slow-fast binary-reaction dual potential `reactFastRStar` at
`-DE(U, w) = -(log(a/a_*), log(b/b_*), log(c/c_*), log(w/w_*))` (`\eqref{eq:RRE.bin2.eps0}`). -/
theorem hasGradientAt_reactFastRStar_neg_grad {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar) (hwStar : 0 < wStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) :
    HasGradientAt
      (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w (ξ 0) (ξ 1) (ξ 2) (ξ 3))
      ((κ₁ * (w / wStar - a * b / (aStar * bStar))) • !₂[(1 : ℝ), 1, 0, -1] +
        (κ₂ * (c / cStar - a * w / (aStar * wStar))) • !₂[(1 : ℝ), 0, -1, 1])
      !₂[-Real.log (a / aStar), -Real.log (b / bStar), -Real.log (c / cStar),
        -Real.log (w / wStar)] := by
  have hgrad := hasGradientAt_reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w
    (-Real.log (a / aStar)) (-Real.log (b / bStar)) (-Real.log (c / cStar))
    (-Real.log (w / wStar))
  rwa [reactFast_log1 haStar hbStar hwStar ha hb hw, reactFast_log2 haStar hcStar hwStar ha hc hw,
    reactFast_flux1 haStar hbStar hwStar ha hb hw,
    reactFast_flux2 haStar hcStar hwStar ha hc hw] at hgrad

private lemma hasFDerivAt_reactFastRStarDual_neg_grad {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar) (hwStar : 0 < wStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) :
    let U : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]
    let DE_s := reactSlowBoltzmannDE aStar bStar cStar
    let DE : EuclideanSpace ℝ (Fin 3) × ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      fun p ↦ (DE_s p.1).coprod (reactFastBoltzmannDe wStar p.2)
    let V_s : EuclideanSpace ℝ (Fin 3) :=
      (κ₁ * (w / wStar - a * b / (aStar * bStar))) • !₂[(1 : ℝ), 1, 0] +
        (κ₂ * (c / cStar - a * w / (aStar * wStar))) • !₂[(1 : ℝ), 0, -1]
    let v_f : ℝ := -κ₁ * (w / wStar - a * b / (aStar * bStar)) +
      κ₂ * (c / cStar - a * w / (aStar * wStar))
    HasFDerivAt (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar (U, w))
      (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) (V_s, v_f))
      (-DE (U, w)) := by
  intro U DE_s DE V_s v_f
  let c₁ := κ₁ * (w / wStar - a * b / (aStar * bStar))
  let c₂ := κ₂ * (c / cStar - a * w / (aStar * wStar))
  let π₀ := NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
    (EuclideanSpace.single 0 1, 0)
  let π₁ := NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
    (EuclideanSpace.single 1 1, 0)
  let π₂ := NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
    (EuclideanSpace.single 2 1, 0)
  let π₃ := NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) (0, 1)
  have hU0 : U 0 = a := by simp [U]
  have hU1 : U 1 = b := by simp [U]
  have hU2 : U 2 = c := by simp [U]
  have hDEs := reactSlowBoltzmannDE_single aStar bStar cStar U
  rw [hU0, hU1, hU2] at hDEs
  have hneg : -DE (U, w) = (-DE_s U).coprod (-reactFastBoltzmannDe wStar w) :=
    ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
      simp only [DE, neg_apply, ContinuousLinearMap.coprod_apply]; ring
  have hπ0 : (-DE (U, w)) (EuclideanSpace.single 0 1, 0) = -Real.log (a / aStar) := by
    rw [hneg, (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 0).1, neg_apply, hDEs.1]
  have hπ1 : (-DE (U, w)) (EuclideanSpace.single 1 1, 0) = -Real.log (b / bStar) := by
    rw [hneg, (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 1).1, neg_apply,
      hDEs.2.1]
  have hπ2 : (-DE (U, w)) (EuclideanSpace.single 2 1, 0) = -Real.log (c / cStar) := by
    rw [hneg, (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 2).1, neg_apply,
      hDEs.2.2]
  have hπ3 : (-DE (U, w)) (0, 1) = -Real.log (w / wStar) := by
    rw [hneg, (dual_prod_coord (-DE_s U) (-reactFastBoltzmannDe wStar w) 0).2, neg_apply,
      reactFastBoltzmannDe_apply, mul_one]
  let g := κ₁ * Real.sqrt (a * b * w / (aStar * bStar * wStar))
  let h := κ₂ * Real.sqrt (a * c * w / (aStar * cStar * wStar))
  have hπ (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
      HasFDerivAt (fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ξ v)
        (NormedSpace.inclusionInDoubleDual ℝ _ v) (-DE (U, w)) :=
    (NormedSpace.inclusionInDoubleDual ℝ _ v).hasFDerivAt
  have h1 : HasFDerivAt
      (fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        g * coshDissip (ξ (EuclideanSpace.single 0 1, 0) +
          ξ (EuclideanSpace.single 1 1, 0) - ξ (0, 1)))
      (c₁ • (π₀ + π₁ - π₃)) (-DE (U, w)) := by
    have hd1 := ((hasDerivAt_coshDissip _).comp_hasFDerivAt (-DE (U, w))
      (((hπ (EuclideanSpace.single 0 1, 0)).add
        (hπ (EuclideanSpace.single 1 1, 0))).sub (hπ (0, 1)))).const_mul g
    simp only [Pi.add_apply, Pi.sub_apply] at hd1
    rw [hπ0, hπ1, hπ3, reactFast_log1 haStar hbStar hwStar ha hb hw, smul_smul,
      reactFast_flux1 haStar hbStar hwStar ha hb hw] at hd1
    exact hd1
  have h2 : HasFDerivAt
      (fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        h * coshDissip (ξ (EuclideanSpace.single 0 1, 0) -
          ξ (EuclideanSpace.single 2 1, 0) + ξ (0, 1)))
      (c₂ • (π₀ - π₂ + π₃)) (-DE (U, w)) := by
    have hd2 := ((hasDerivAt_coshDissip _).comp_hasFDerivAt (-DE (U, w))
      (((hπ (EuclideanSpace.single 0 1, 0)).sub
        (hπ (EuclideanSpace.single 2 1, 0))).add (hπ (0, 1)))).const_mul h
    simp only [Pi.add_apply, Pi.sub_apply] at hd2
    rw [hπ0, hπ2, hπ3, reactFast_log2 haStar hcStar hwStar ha hc hw, smul_smul,
      reactFast_flux2 haStar hcStar hwStar ha hc hw] at hd2
    exact hd2
  rw [show reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar (U, w) =
      fun ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        g * coshDissip (ξ (EuclideanSpace.single 0 1, 0) +
          ξ (EuclideanSpace.single 1 1, 0) - ξ (0, 1)) +
        h * coshDissip (ξ (EuclideanSpace.single 0 1, 0) -
          ξ (EuclideanSpace.single 2 1, 0) + ξ (0, 1)) from funext fun ξ ↦ by
    rw [reactFastRStarDual_apply, reactFastRStar_def, hU0, hU1, hU2,
      max_eq_right ha.le, max_eq_right hb.le, max_eq_right hc.le, max_eq_right hw.le]]
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ξ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, NormedSpace.dual_def, π₀, π₁, π₂, π₃]
  have hVs_split : (V_s, v_f) =
      (c₁ + c₂) • (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ)) +
        c₁ • (EuclideanSpace.single 1 (1 : ℝ), (0 : ℝ)) +
        (-c₂) • (EuclideanSpace.single 2 (1 : ℝ), (0 : ℝ)) +
        v_f • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
    refine Prod.ext (by ext i; fin_cases i <;> simp [V_s, c₁, c₂]) (by simp [v_f])
  conv_rhs => rw [hVs_split]
  simp only [map_add, map_smul, smul_eq_mul, v_f]
  ring

private lemma hasFDerivAt_reactEffRStarDual_neg_grad {κ₁ κ₂ aStar bStar cStar a b c : ℝ}
    (haStar : 0 < aStar) (hbStar : 0 < bStar) (hcStar : 0 < cStar)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let U : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]
    let DE_s := reactSlowBoltzmannDE aStar bStar cStar
    let V_eff : EuclideanSpace ℝ (Fin 3) :=
      (kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar))) •
        !₂[(2 : ℝ), 1, -1]
    HasFDerivAt (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U)
      (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin 3)) V_eff) (-DE_s U) := by
  intro U DE_s V_eff
  let c_eff := kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar))
  have hU0 : U 0 = a := by simp [U]
  have hU1 : U 1 = b := by simp [U]
  have hU2 : U 2 = c := by simp [U]
  have hDEs := reactSlowBoltzmannDE_single aStar bStar cStar U
  rw [hU0, hU1, hU2] at hDEs
  have hlog : 2 * -Real.log (a / aStar) + -Real.log (b / bStar) - -Real.log (c / cStar) =
      Real.log ((c / cStar) / (a ^ 2 * b / (aStar ^ 2 * bStar))) := by
    have hp : 0 < a ^ 2 * b / (aStar ^ 2 * bStar) :=
      div_pos (mul_pos (sq_pos_of_pos ha) hb) (mul_pos (sq_pos_of_pos haStar) hbStar)
    rw [Real.log_div (div_pos hc hcStar).ne' hp.ne',
      Real.log_div (mul_pos (sq_pos_of_pos ha) hb).ne'
        (mul_pos (sq_pos_of_pos haStar) hbStar).ne',
      Real.log_mul (sq_pos_of_pos ha).ne' hb.ne',
      Real.log_mul (sq_pos_of_pos haStar).ne' hbStar.ne',
      Real.log_pow, Real.log_pow, Real.log_div ha.ne' haStar.ne',
      Real.log_div hb.ne' hbStar.ne', Real.log_div hc.ne' hcStar.ne']
    push_cast; ring
  have hs := sqrt_mul_two_sinh_half_log_div (div_pos hc hcStar)
    (div_pos (mul_pos (sq_pos_of_pos ha) hb) (mul_pos (sq_pos_of_pos haStar) hbStar))
  rw [show (c / cStar) * (a ^ 2 * b / (aStar ^ 2 * bStar)) =
      a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar) by ring] at hs
  let coeff := kappaEff κ₁ κ₂ aStar a * Real.sqrt (a ^ 2 * b * c / (aStar ^ 2 * bStar * cStar))
  have hπ_eff (v : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) ↦ Ξ v)
        (NormedSpace.inclusionInDoubleDual ℝ _ v) (-DE_s U) :=
    (NormedSpace.inclusionInDoubleDual ℝ _ v).hasFDerivAt
  have hc_deriv := ((hasDerivAt_coshDissip _).comp_hasFDerivAt (-DE_s U)
    ((((hπ_eff (EuclideanSpace.single 0 1)).const_mul 2).add
      (hπ_eff (EuclideanSpace.single 1 1))).sub
        (hπ_eff (EuclideanSpace.single 2 1)))).const_mul coeff
  simp only [Pi.add_apply, Pi.sub_apply, neg_apply] at hc_deriv
  dsimp only [DE_s] at hc_deriv
  rw [hDEs.1, hDEs.2.1, hDEs.2.2, hlog, smul_smul] at hc_deriv
  rw [show coeff *
        (2 * Real.sinh (Real.log ((c / cStar) / (a ^ 2 * b / (aStar ^ 2 * bStar))) / 2)) =
      c_eff by dsimp [coeff, c_eff]; rw [mul_assoc, hs]] at hc_deriv
  rw [show reactEffRStarDual κ₁ κ₂ aStar bStar cStar U =
      fun Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) ↦
        coeff * coshDissip (2 * Ξ (EuclideanSpace.single 0 1) + Ξ (EuclideanSpace.single 1 1) -
          Ξ (EuclideanSpace.single 2 1)) from funext fun Ξ ↦ by
    rw [reactEffRStarDual_apply, reactEffRStar_def, hU0, hU1, hU2,
      max_eq_right ha.le, max_eq_right hb.le, max_eq_right hc.le]]
  refine hc_deriv.congr_fderiv (ContinuousLinearMap.ext fun Ξ ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, NormedSpace.dual_def]
  have hVeff : V_eff = (2 * c_eff) • EuclideanSpace.single 0 (1 : ℝ) +
      c_eff • EuclideanSpace.single 1 (1 : ℝ) + (-c_eff) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [V_eff, c_eff]; ring
  conv_rhs => rw [hVeff]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- Algebraic elimination and gradient-flow recovery for the slow-fast binary-reaction system
(`\eqref{eq:RRE.bin2.eps0}` → `\eqref{eq:RRE.ter}`):
1. `V_fast_4` is the exact gradient of `reactFastRStar` at `-DE(U, w)`, with slow part `V_s` and
   fast component `v_f`, and `(V_s, v_f) ∈ ∂ reactFastPrimalR^*(U, w; -DE(U, w))`.
2. Vanishing of `v_f` is equivalent (`binaryReactionAlgebraicElim_iff`) to the algebraic elimination
   formula for `w`.
3. Under `0 = v_f`, `V_s` equals the ternary gradient flow vector field `V_eff`
   (`binaryReactionElim_eq`) matching `hasGradientAt_reactEffRStar_neg_grad_eq`, solving both
   `(V_eff, 0) ∈ ∂ reactFastPrimalR^*(U, w; -DE(U, w))` and
   `V_eff ∈ ∂ reactEffPrimalR^*(U; -DE_s(U))`. -/
theorem react_gradFlow_elim_eq {κ₁ κ₂ aStar bStar cStar wStar a b c w : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (haStar : 0 < aStar) (hbStar : 0 < bStar)
    (hcStar : 0 < cStar) (hwStar : 0 < wStar) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : 0 < w) :
    let U : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]
    let DE_s := reactSlowBoltzmannDE aStar bStar cStar
    let DE : EuclideanSpace ℝ (Fin 3) × ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      fun p ↦ (DE_s p.1).coprod (reactFastBoltzmannDe wStar p.2)
    let V_fast_4 : EuclideanSpace ℝ (Fin 4) :=
      (κ₁ * (w / wStar - a * b / (aStar * bStar))) • !₂[(1 : ℝ), 1, 0, -1] +
        (κ₂ * (c / cStar - a * w / (aStar * wStar))) • !₂[(1 : ℝ), 0, -1, 1]
    let V_s : EuclideanSpace ℝ (Fin 3) :=
      (κ₁ * (w / wStar - a * b / (aStar * bStar))) • !₂[(1 : ℝ), 1, 0] +
        (κ₂ * (c / cStar - a * w / (aStar * wStar))) • !₂[(1 : ℝ), 0, -1]
    let v_f : ℝ := -κ₁ * (w / wStar - a * b / (aStar * bStar)) +
      κ₂ * (c / cStar - a * w / (aStar * wStar))
    let V_eff : EuclideanSpace ℝ (Fin 3) :=
      (kappaEff κ₁ κ₂ aStar a * (c / cStar - a ^ 2 * b / (aStar ^ 2 * bStar))) •
        !₂[(2 : ℝ), 1, -1]
    (HasGradientAt
        (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
          reactFastRStar κ₁ κ₂ aStar bStar cStar wStar a b c w (ξ 0) (ξ 1) (ξ 2) (ξ 3))
        V_fast_4 !₂[-Real.log (a / aStar), -Real.log (b / bStar), -Real.log (c / cStar),
          -Real.log (w / wStar)] ∧
      V_fast_4 3 = v_f ∧ !₂[V_fast_4 0, V_fast_4 1, V_fast_4 2] = V_s ∧
      (V_s, v_f) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
        (dissipConj (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) (U, w)) (-DE (U, w))) ∧
    (0 = v_f ↔
      w = wStar * (κ₁ * (a * b / (aStar * bStar)) + κ₂ * (c / cStar)) /
        (κ₁ + κ₂ * (a / aStar))) ∧
    (0 = v_f →
      V_s = V_eff ∧
      (V_eff, (0 : ℝ)) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
        (dissipConj (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) (U, w)) (-DE (U, w)) ∧
      V_eff ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
        (dissipConj (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) U) (-DE_s U) ∧
      HasGradientAt
        (fun Ξ : EuclideanSpace ℝ (Fin 3) ↦
          reactEffRStar κ₁ κ₂ aStar bStar cStar a b c (Ξ 0) (Ξ 1) (Ξ 2))
        V_eff !₂[-Real.log (a / aStar), -Real.log (b / bStar), -Real.log (c / cStar)]) := by
  intro U DE_s DE V_fast_4 V_s v_f V_eff
  have hgrad4 := hasGradientAt_reactFastRStar_neg_grad (κ₁ := κ₁) (κ₂ := κ₂)
    haStar hbStar hcStar hwStar ha hb hc hw
  have hf3 : V_fast_4 3 = v_f := by simp [V_fast_4, v_f]
  have hfs : !₂[V_fast_4 0, V_fast_4 1, V_fast_4 2] = V_s := by
    ext i; fin_cases i <;> simp [V_fast_4, V_s]
  have hsub_fast : (V_s, v_f) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) (U, w)) (-DE (U, w)) := by
    rw [show dissipConj (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) (U, w) =
        fun ξ ↦ (reactFastRStarDual κ₁ κ₂ aStar bStar cStar wStar (U, w) ξ : EReal) from
      funext (dissipConj_reactFastPrimalR hκ₁.le hκ₂.le aStar bStar cStar wStar (U, w)),
      TauCeti.mem_subdifferential_coe_iff]
    intro ξ
    have hle := convexOn_hasFDerivAt_subdiff
      (reactFastRStarDual_convexOn hκ₁.le hκ₂.le aStar bStar cStar wStar (U, w))
      (hasFDerivAt_reactFastRStarDual_neg_grad haStar hbStar hcStar hwStar ha hb hc hw) ξ
    dsimp only [U, DE_s, DE, V_s, v_f] at hle ⊢
    simp only [LinearMap.flip_apply, TauCeti.strongDualPairing_apply,
      NormedSpace.dual_def] at hle ⊢
    exact hle
  have helim_iff := binaryReactionAlgebraicElim_iff hκ₁ hκ₂ haStar hbStar hcStar hwStar ha.le
    (b := b) (c := c) (w := w)
  refine ⟨⟨hgrad4, hf3, hfs, hsub_fast⟩, helim_iff, fun halg ↦ ?_⟩
  have hVs_eq : V_s = V_eff := binaryReactionElim_eq hκ₁ hκ₂ haStar hbStar hcStar hwStar ha.le halg
  have hsub_fast_0 : (V_eff, (0 : ℝ)) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj (reactFastPrimalR κ₁ κ₂ aStar bStar cStar wStar) (U, w)) (-DE (U, w)) := by
    rwa [← hVs_eq, halg]
  have hsub_eff : V_eff ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) U) (-DE_s U) := by
    rw [show dissipConj (reactEffPrimalR κ₁ κ₂ aStar bStar cStar) U =
        fun Ξ ↦ (reactEffRStarDual κ₁ κ₂ aStar bStar cStar U Ξ : EReal) from
      funext (dissipConj_reactEffPrimalR hκ₁.le hκ₂.le haStar.le bStar cStar U),
      TauCeti.mem_subdifferential_coe_iff]
    intro Ξ
    have hle := convexOn_hasFDerivAt_subdiff
      (reactEffRStarDual_convexOn hκ₁.le hκ₂.le haStar.le bStar cStar U)
      (hasFDerivAt_reactEffRStarDual_neg_grad haStar hbStar hcStar ha hb hc) Ξ
    dsimp only [U, DE_s, V_eff] at hle ⊢
    simp only [LinearMap.flip_apply, TauCeti.strongDualPairing_apply,
      NormedSpace.dual_def] at hle ⊢
    exact hle
  exact ⟨hVs_eq, hsub_fast_0, hsub_eff,
    hasGradientAt_reactEffRStar_neg_grad_eq haStar hbStar hcStar ha hb hc⟩

end BinaryTernaryReact

end Papers.arxiv_2303_07175
