module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v1), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.WeakConcavityConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix B SSOSC Inequivalence (Erratum 5) and Repaired Non-Unique Argmax Witness

Formalizes the remaining Appendix B counterexample and witness:

1. **Erratum 5 (`erratum5_ssosc_vs_literal_inequivalence`)**: proves bidirectional inequivalence
   between the literal full-Hessian SSOSC condition `SecondStageSSOSCLiteral`
   (`zosga_arxiv_revision_1.tex:789`) and the repaired tangential-definiteness condition
   `SecondStageSSOSC` (and bordered KKT invertibility) on explicit smooth polynomial problems over
   `powerBall 1 1 1`.
2. **Repaired General-`(F, H)` Case-2 Witness (`repaired_holder_ssosc_nonunique_witness`)**:
   instantiates `UniformHolderErrorBound`, `SecondStageSSOSC`, and
   `holderErrorBound_secondStageVal_lipschitzGrad_and_weaklyConcave` on a non-degenerate problem
   with two distinct maximizers `±1/2` and non-constant second-stage value.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Private 1D Complex Helpers -/

section Helpers

private lemma norm_sq_eucl_complex_fin1_prod (x : EuclideanSpace ℂ (Fin (1 * 1))) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

private lemma norm_sq_eucl_complex_fin1_re_im (x : EuclideanSpace ℂ (Fin (1 * 1))) :
    ‖x‖ ^ 2 = (x 0).re ^ 2 + (x 0).im ^ 2 := by
  rw [norm_sq_eucl_complex_fin1_prod, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private def projRe1 : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] ℝ :=
  Complex.reCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (1 * 1) ↦ ℂ) 0)

private def projIm1 : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] ℝ :=
  Complex.imCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (1 * 1) ↦ ℂ) 0)

private lemma hasFDerivAt_projRe1 (W : EuclideanSpace ℂ (Fin (1 * 1))) :
    HasFDerivAt (fun W' : EuclideanSpace ℂ (Fin (1 * 1)) ↦ (W' 0).re) projRe1 W :=
  projRe1.hasFDerivAt

private lemma hasFDerivAt_projIm1 (W : EuclideanSpace ℂ (Fin (1 * 1))) :
    HasFDerivAt (fun W' : EuclideanSpace ℂ (Fin (1 * 1)) ↦ (W' 0).im) projIm1 W :=
  projIm1.hasFDerivAt

private def e1C_1 : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)

private def eIC_1 : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ Complex.I

private lemma fin11_eq_zero (i : Fin (1 * 1)) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.1 i.isLt)

private lemma toLp_re_add_im_smul (a b : ℝ) :
    WithLp.toLp 2 (fun _ : Fin (1 * 1) ↦ (a : ℂ) + b • Complex.I) =
      a • e1C_1 + b • eIC_1 := by
  ext i
  have hi : i = 0 := fin11_eq_zero i
  subst hi
  simp [e1C_1, eIC_1, Complex.real_smul]

private lemma toDual_re_im (gx gy : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin (1 * 1))) (gx • e1C_1 + gy • eIC_1) =
      gx • projRe1 + gy • projIm1 := by
  have hu : (Finset.univ : Finset (Fin (1 * 1))) = {0} := by decide
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, hu, Finset.sum_singleton]
  simp only [add_apply, smul_apply, smul_eq_mul, projRe1, projIm1, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, PiLp.add_apply, PiLp.smul_apply,
    e1C_1, eIC_1, Complex.real_smul, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
  ring

private lemma gradient_eq_of_hasFDerivAt_re_im
    {L : EuclideanSpace ℂ (Fin (1 * 1)) → ℝ} {W : EuclideanSpace ℂ (Fin (1 * 1))}
    {gx gy : ℝ}
    (hL : HasFDerivAt L (gx • projRe1 + gy • projIm1) W) :
    gradient L W = gx • e1C_1 + gy • eIC_1 := by
  have hgrad : HasGradientAt L (gx • e1C_1 + gy • eIC_1) W :=
    hasGradientAt_iff_hasFDerivAt.2 (toDual_re_im gx gy ▸ hL)
  exact hgrad.gradient

end Helpers

/-! ### Erratum 5: Inequivalence of `SecondStageSSOSC` and `SecondStageSSOSCLiteral` -/

section Erratum5

/-- **Erratum 5 Counterexample**: the literal source SSOSC (`SecondStageSSOSCLiteral`, requiring
invertibility of the full Lagrangian Hessian `∇²_W L`, `zosga_arxiv_revision_1.tex:789`) and the
repaired tangential-definiteness condition `SecondStageSSOSC` (which yields bordered KKT
invertibility) are inequivalent in both directions on explicit smooth polynomial second-stage
problems over `powerBall 1 1 1`:
1. `F₁ W _ = (W 0).re^3 - 2 (W 0).re^2 + 3 (W 0).re` at unique maximizer `W* = 1, λ* = 1`
   satisfies `SecondStageSSOSC` and `(kktBorderedMap ...).IsInvertible`, yet violates
   `SecondStageSSOSCLiteral` (`fderiv ℝ (gradient L₁) W* W* = 0`).
2. `F₂ W _ = -2((W 0).re - 1)^2 + ((W 0).re - 1)(W 0).im + (1/2)(W 0).im^3 + (‖W‖^2 - 1)` at
   unique maximizer `W* = 1, λ* = 1` satisfies `SecondStageSSOSCLiteral`, yet violates both
   `SecondStageSSOSC` (`v = i • W*`) and `(kktBorderedMap ...).IsInvertible`
   (`(i • W*, 1/2) ∈ ker`). -/
theorem erratum5_ssosc_vs_literal_inequivalence :
    let Wset : Set (EuclideanSpace ℂ (Fin (1 * 1))) := powerBall 1 1 1
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) := fun _ _ ↦ 0
    let θ : EuclideanSpace ℝ (Fin 1) := 0
    let WStar : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let F₁ : EuclideanSpace ℂ (Fin (1 * 1)) → EuclideanSpace ℂ (Fin (1 * 1)) → ℝ :=
      fun W _ ↦ (W 0).re ^ 3 - 2 * (W 0).re ^ 2 + 3 * (W 0).re
    let F₂ : EuclideanSpace ℂ (Fin (1 * 1)) → EuclideanSpace ℂ (Fin (1 * 1)) → ℝ :=
      fun W _ ↦ -2 * ((W 0).re - 1) ^ 2 + ((W 0).re - 1) * (W 0).im +
        (1 / 2) * (W 0).im ^ 3 + (‖W‖ ^ 2 - 1)
    (WStar ∈ secondStageArgmax F₁ Wset H θ () ∧
      (∀ W ∈ secondStageArgmax F₁ Wset H θ (), W = WStar) ∧
      SecondStageSSOSC F₁ H 1 θ () WStar 1 ∧
      (kktBorderedMap (fderiv ℝ (fun W' ↦
        gradient (fun W ↦ ssrmLagrangian F₁ H 1 θ () W 1) W') WStar) WStar).IsInvertible ∧
      ¬ SecondStageSSOSCLiteral F₁ H 1 θ () WStar 1) ∧
    (WStar ∈ secondStageArgmax F₂ Wset H θ () ∧
      (∀ W ∈ secondStageArgmax F₂ Wset H θ (), W = WStar) ∧
      SecondStageSSOSCLiteral F₂ H 1 θ () WStar 1 ∧
      ¬ SecondStageSSOSC F₂ H 1 θ () WStar 1 ∧
      ¬ (kktBorderedMap (fderiv ℝ (fun W' ↦
        gradient (fun W ↦ ssrmLagrangian F₂ H 1 θ () W 1) W') WStar) WStar).IsInvertible) := by
  intro Wset H θ WStar F₁ F₂
  have hWStar_norm : ‖WStar‖ ^ 2 = 1 := by
    rw [norm_sq_eucl_complex_fin1_prod]; simp [WStar]
  have hWStar_mem : WStar ∈ Wset := (mem_powerBall_iff_norm_sq_le zero_le_one).2 hWStar_norm.le
  have hWStar_re : (WStar 0).re = 1 := by simp [WStar]
  have hWStar_im : (WStar 0).im = 0 := by simp [WStar]
  have hWStar_ne : WStar ≠ 0 := by
    intro h0; simp [h0] at hWStar_norm
  let L₁ : EuclideanSpace ℂ (Fin (1 * 1)) → ℝ := fun W ↦ ssrmLagrangian F₁ H 1 θ () W 1
  have hL₁_eq : ∀ W : EuclideanSpace ℂ (Fin (1 * 1)),
      L₁ W = ((W 0).re - 1) ^ 3 - (W 0).im ^ 2 + 2 := fun W ↦ by
    simp only [L₁, ssrmLagrangian_apply, F₁, norm_sq_eucl_complex_fin1_re_im]
    ring
  have hL₁_fd : ∀ W : EuclideanSpace ℂ (Fin (1 * 1)),
      HasFDerivAt L₁ ((3 * ((W 0).re - 1) ^ 2) • projRe1 + (-2 * (W 0).im) • projIm1) W := by
    intro W
    have h1 := ((hasFDerivAt_projRe1 W).sub_const 1).pow 3
    have h2 := (hasFDerivAt_projIm1 W).pow 2
    have hfn : L₁ = fun W' ↦ ((W' 0).re - 1) ^ 3 - (W' 0).im ^ 2 + 2 := funext hL₁_eq
    rw [hfn]
    refine ((h1.sub h2).add_const 2).congr_fderiv ?_
    ext v; simp [projRe1, projIm1]; ring
  have hgradL₁_eq : (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦ gradient L₁ W) =
      fun W ↦ (3 * ((W 0).re - 1) ^ 2) • e1C_1 + (-2 * (W 0).im) • eIC_1 := by
    ext W i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    rw [gradient_eq_of_hasFDerivAt_re_im (hL₁_fd W)]
  let H₁ : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] EuclideanSpace ℂ (Fin (1 * 1)) :=
    ((-2 : ℝ) • projIm1).smulRight eIC_1
  have hgradL₁_fd : HasFDerivAt (fun W ↦ gradient L₁ W) H₁ WStar := by
    rw [hgradL₁_eq]
    have hre_term : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        3 * ((W 0).re - 1) ^ 2) (0 : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] ℝ) WStar := by
      have hd := (((hasFDerivAt_projRe1 WStar).sub_const 1).pow 2).const_mul 3
      refine hd.congr_fderiv ?_
      ext v; simp [hWStar_re]
    have him_term : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦ -2 * (W 0).im)
        ((-2 : ℝ) • projIm1) WStar :=
      (hasFDerivAt_projIm1 WStar).const_mul (-2 : ℝ)
    refine ((hre_term.smul_const e1C_1).add (him_term.smul_const eIC_1)).congr_fderiv ?_
    ext v i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    simp [H₁, eIC_1]
  have hF₁_max : IsMaxOn (fun W' ↦ F₁ W' (H θ ())) Wset WStar := fun W hW ↦ by
    have hsq : (W 0).re ^ 2 + (W 0).im ^ 2 ≤ 1 := by
      rw [← norm_sq_eucl_complex_fin1_re_im]
      exact (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW
    have hx_le : (W 0).re ≤ 1 := by nlinarith [sq_nonneg (W 0).im, sq_nonneg ((W 0).re - 1)]
    have hdiff : F₁ WStar (H θ ()) - F₁ W (H θ ()) =
        (1 - (W 0).re) * (((W 0).re - 1 / 2) ^ 2 + 7 / 4) := by
      simp only [F₁, hWStar_re]; ring
    have hnonneg : 0 ≤ F₁ WStar (H θ ()) - F₁ W (H θ ()) := by
      rw [hdiff]; exact mul_nonneg (by linarith) (by positivity)
    change F₁ W (H θ ()) ≤ F₁ WStar (H θ ())
    linarith
  have hF₁_uniq : ∀ W ∈ secondStageArgmax F₁ Wset H θ (), W = WStar := fun W hW ↦ by
    rcases mem_secondStageArgmax_iff.1 hW with ⟨hW_mem, hW_max⟩
    have hsq : (W 0).re ^ 2 + (W 0).im ^ 2 ≤ 1 := by
      rw [← norm_sq_eucl_complex_fin1_re_im]
      exact (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW_mem
    have hge : F₁ WStar (H θ ()) ≤ F₁ W (H θ ()) := hW_max hWStar_mem
    have hdiff : F₁ WStar (H θ ()) - F₁ W (H θ ()) =
        (1 - (W 0).re) * (((W 0).re - 1 / 2) ^ 2 + 7 / 4) := by
      simp only [F₁, hWStar_re]; ring
    have hle0 : (1 - (W 0).re) * (((W 0).re - 1 / 2) ^ 2 + 7 / 4) ≤ 0 := by linarith
    have hpos : 0 < ((W 0).re - 1 / 2) ^ 2 + 7 / 4 := by positivity
    have h1_le : 1 ≤ (W 0).re := by nlinarith
    have hx_le : (W 0).re ≤ 1 := by nlinarith [sq_nonneg (W 0).im, sq_nonneg ((W 0).re - 1)]
    have hx1 : (W 0).re = 1 := le_antisymm hx_le h1_le
    have hy0 : (W 0).im = 0 := by
      have : (W 0).im ^ 2 ≤ 0 := by nlinarith [hx1]
      exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    ext i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    exact Complex.ext (hx1.trans hWStar_re.symm) (hy0.trans hWStar_im.symm)
  have hL₁_stat : fderiv ℝ L₁ WStar = 0 := by
    rw [(hL₁_fd WStar).fderiv, hWStar_re, hWStar_im]; simp
  have hL₁_tang : ∀ v : EuclideanSpace ℂ (Fin (1 * 1)), v ≠ 0 → ⟪WStar, v⟫_ℝ = 0 →
      ⟪fderiv ℝ (fun W' ↦ gradient L₁ W') WStar v, v⟫_ℝ < 0 := by
    intro v hv horth
    have hu : (Finset.univ : Finset (Fin (1 * 1))) = {0} := by decide
    have hvre : (v 0).re = 0 := by
      rw [PiLp.inner_apply, hu, Finset.sum_singleton] at horth
      simpa [WStar, Complex.inner] using horth
    have hvim : (v 0).im ≠ 0 := by
      intro him0
      exact hv (by
        ext i
        have hi : i = 0 := fin11_eq_zero i
        subst hi
        exact Complex.ext hvre him0)
    rw [hgradL₁_fd.fderiv, PiLp.inner_apply, hu, Finset.sum_singleton]
    simp only [H₁, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, projIm1,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.imCLM_apply, PiLp.smul_apply,
      eIC_1, Complex.real_smul, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, sub_zero, add_zero]
    nlinarith [sq_pos_of_ne_zero hvim]
  have hSSOSC₁ : SecondStageSSOSC F₁ H 1 θ () WStar 1 := by
    rw [secondStageSSOSC_iff]
    exact ⟨zero_lt_one, hWStar_norm.le, zero_le_one, Or.inl hWStar_norm,
      fun hlt ↦ absurd hlt hWStar_norm.not_lt, hL₁_stat, fun _ ↦ zero_lt_one,
      fun hlt ↦ absurd hlt hWStar_norm.not_lt, fun _ ↦ hL₁_tang⟩
  have hBord₁ : (kktBorderedMap (fderiv ℝ (fun W' ↦ gradient L₁ W') WStar) WStar).IsInvertible :=
    isInvertible_kktBorderedMap_of_tangential_neg zero_lt_one hWStar_norm hL₁_tang
  have hNotLit₁ : ¬ SecondStageSSOSCLiteral F₁ H 1 θ () WStar 1 := by
    intro hlit
    rw [secondStageSSOSCLiteral_iff] at hlit
    obtain ⟨e, he⟩ := hlit.2.2.2.2.2.2.2
    have h0 : fderiv ℝ (fun W' ↦ gradient L₁ W') WStar WStar = 0 := by
      rw [hgradL₁_fd.fderiv]
      ext i
      have hi : i = 0 := fin11_eq_zero i
      subst hi
      simp [H₁, projIm1, hWStar_im]
    have he0 : e WStar = 0 := by
      change (e : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] EuclideanSpace ℂ (Fin (1 * 1))) WStar = 0
      rw [he]; exact h0
    exact hWStar_ne (e.injective (he0.trans (map_zero e).symm))
  -- Polynomial 2: F₂ satisfies SecondStageSSOSCLiteral, fails SecondStageSSOSC and bordered KKT
  let L₂ : EuclideanSpace ℂ (Fin (1 * 1)) → ℝ := fun W ↦ ssrmLagrangian F₂ H 1 θ () W 1
  have hL₂_eq : ∀ W : EuclideanSpace ℂ (Fin (1 * 1)),
      L₂ W = -2 * ((W 0).re - 1) ^ 2 + ((W 0).re - 1) * (W 0).im + (1 / 2) * (W 0).im ^ 3 :=
    fun W ↦ by simp only [L₂, ssrmLagrangian_apply, F₂]; ring
  have hL₂_fd : ∀ W : EuclideanSpace ℂ (Fin (1 * 1)),
      HasFDerivAt L₂ ((-4 * ((W 0).re - 1) + (W 0).im) • projRe1 +
        (((W 0).re - 1) + (3 / 2) * (W 0).im ^ 2) • projIm1) W := by
    intro W
    have hre := hasFDerivAt_projRe1 W
    have him := hasFDerivAt_projIm1 W
    have h1 := (((hre.sub_const 1).pow 2).const_mul (-2 : ℝ))
    have h2 := (hre.sub_const 1).mul him
    have h3 := (him.pow 3).const_mul (1 / 2 : ℝ)
    have hfn : L₂ = fun W' ↦
        -2 * ((W' 0).re - 1) ^ 2 + ((W' 0).re - 1) * (W' 0).im + (1 / 2) * (W' 0).im ^ 3 :=
      funext hL₂_eq
    rw [hfn]
    refine ((h1.add h2).add h3).congr_fderiv ?_
    ext v; simp [projRe1, projIm1]; ring
  have hgradL₂_eq : (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦ gradient L₂ W) =
      fun W ↦ (-4 * ((W 0).re - 1) + (W 0).im) • e1C_1 +
        (((W 0).re - 1) + (3 / 2) * (W 0).im ^ 2) • eIC_1 := by
    ext W i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    rw [gradient_eq_of_hasFDerivAt_re_im (hL₂_fd W)]
  let H₂ : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] EuclideanSpace ℂ (Fin (1 * 1)) :=
    ((-4 : ℝ) • projRe1 + projIm1).smulRight e1C_1 + projRe1.smulRight eIC_1
  have hgradL₂_fd : HasFDerivAt (fun W ↦ gradient L₂ W) H₂ WStar := by
    rw [hgradL₂_eq]
    have hgx : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        -4 * ((W 0).re - 1) + (W 0).im) ((-4 : ℝ) • projRe1 + projIm1) WStar :=
      ((hasFDerivAt_projRe1 WStar).sub_const 1 |>.const_mul (-4 : ℝ)).add
        (hasFDerivAt_projIm1 WStar)
    have hgy : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        ((W 0).re - 1) + (3 / 2) * (W 0).im ^ 2) projRe1 WStar := by
      have hsq := ((hasFDerivAt_projIm1 WStar).pow 2).const_mul (3 / 2 : ℝ)
      refine (((hasFDerivAt_projRe1 WStar).sub_const 1).add hsq).congr_fderiv ?_
      ext v; simp [hWStar_im]
    refine ((hgx.smul_const e1C_1).add (hgy.smul_const eIC_1)).congr_fderiv ?_
    ext v i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    simp [H₂, e1C_1, eIC_1]
  have hF₂_id : ∀ W : EuclideanSpace ℂ (Fin (1 * 1)),
      F₂ W (H θ ()) =
        -(2 + (W 0).im / 2) * (1 - (W 0).re) ^ 2 -
          (1 + (W 0).im / 2) * (1 - (W 0).re ^ 2 - (W 0).im ^ 2) := fun W ↦ by
    simp only [F₂, norm_sq_eucl_complex_fin1_re_im]
    ring
  have hF₂_0 : F₂ WStar (H θ ()) = 0 := by simp [F₂, hWStar_re, hWStar_im, hWStar_norm]
  have hF₂_max : IsMaxOn (fun W' ↦ F₂ W' (H θ ())) Wset WStar := fun W hW ↦ by
    have hsq : (W 0).re ^ 2 + (W 0).im ^ 2 ≤ 1 := by
      rw [← norm_sq_eucl_complex_fin1_re_im]
      exact (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW
    have hy_le : |(W 0).im| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (W 0).re]
    have hy_bds := abs_le.1 hy_le
    have hc1 : 0 ≤ 2 + (W 0).im / 2 := by linarith
    have hc2 : 0 ≤ 1 + (W 0).im / 2 := by linarith
    have h1 : 0 ≤ (2 + (W 0).im / 2) * (1 - (W 0).re) ^ 2 := mul_nonneg hc1 (sq_nonneg _)
    have h2 : 0 ≤ (1 + (W 0).im / 2) * (1 - (W 0).re ^ 2 - (W 0).im ^ 2) :=
      mul_nonneg hc2 (by linarith)
    change F₂ W (H θ ()) ≤ F₂ WStar (H θ ())
    rw [hF₂_id W, hF₂_0]
    linarith
  have hF₂_uniq : ∀ W ∈ secondStageArgmax F₂ Wset H θ (), W = WStar := fun W hW ↦ by
    rcases mem_secondStageArgmax_iff.1 hW with ⟨hW_mem, hW_max⟩
    have hsq : (W 0).re ^ 2 + (W 0).im ^ 2 ≤ 1 := by
      rw [← norm_sq_eucl_complex_fin1_re_im]
      exact (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW_mem
    have hy_le : |(W 0).im| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (W 0).re]
    have hy_bds := abs_le.1 hy_le
    have hc1 : 0 < 2 + (W 0).im / 2 := by linarith
    have hc2 : 0 ≤ 1 + (W 0).im / 2 := by linarith
    have hge : 0 ≤ F₂ W (H θ ()) := by simpa [hF₂_0] using hW_max hWStar_mem
    rw [hF₂_id W] at hge
    have h2 : 0 ≤ (1 + (W 0).im / 2) * (1 - (W 0).re ^ 2 - (W 0).im ^ 2) :=
      mul_nonneg hc2 (by linarith)
    have h1_le : (2 + (W 0).im / 2) * (1 - (W 0).re) ^ 2 ≤ 0 := by linarith
    have hsq0 : (1 - (W 0).re) ^ 2 ≤ 0 := by nlinarith
    have hx1 : (W 0).re = 1 := by linarith [sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))]
    have hy0 : (W 0).im = 0 := by
      have : (W 0).im ^ 2 ≤ 0 := by nlinarith [hx1]
      exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    ext i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    exact Complex.ext (hx1.trans hWStar_re.symm) (hy0.trans hWStar_im.symm)
  have hL₂_stat : fderiv ℝ L₂ WStar = 0 := by
    rw [(hL₂_fd WStar).fderiv, hWStar_re, hWStar_im]; simp
  let G₂ : EuclideanSpace ℂ (Fin (1 * 1)) →L[ℝ] EuclideanSpace ℂ (Fin (1 * 1)) :=
    projIm1.smulRight e1C_1 + (projRe1 + (4 : ℝ) • projIm1).smulRight eIC_1
  have hH₂_inv : (fderiv ℝ (fun W' ↦ gradient L₂ W') WStar).IsInvertible := by
    rw [hgradL₂_fd.fderiv]
    let e : EuclideanSpace ℂ (Fin (1 * 1)) ≃L[ℝ] EuclideanSpace ℂ (Fin (1 * 1)) :=
      { toLinearEquiv :=
          { toFun := H₂
            map_add' := H₂.map_add
            map_smul' := H₂.map_smul
            invFun := G₂
            left_inv := fun v ↦ by
              ext i
              have hi : i = 0 := fin11_eq_zero i
              subst hi
              simp [H₂, G₂, e1C_1, eIC_1, projRe1, projIm1, Complex.real_smul]
            right_inv := fun v ↦ by
              ext i
              have hi : i = 0 := fin11_eq_zero i
              subst hi
              simp [H₂, G₂, e1C_1, eIC_1, projRe1, projIm1, Complex.real_smul] }
        continuous_toFun := H₂.continuous
        continuous_invFun := G₂.continuous }
    exact ⟨e, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hLit₂ : SecondStageSSOSCLiteral F₂ H 1 θ () WStar 1 := by
    rw [secondStageSSOSCLiteral_iff]
    exact ⟨zero_lt_one, hWStar_norm.le, zero_le_one, Or.inl hWStar_norm,
      fun hlt ↦ absurd hlt hWStar_norm.not_lt, hL₂_stat, fun _ ↦ zero_lt_one, hH₂_inv⟩
  let vI : EuclideanSpace ℂ (Fin (1 * 1)) := Complex.I • WStar
  have hvI_ne : vI ≠ 0 := by
    intro h0
    exact hWStar_ne ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)
  have hvI_orth : ⟪WStar, vI⟫_ℝ = 0 := by
    have hu : (Finset.univ : Finset (Fin (1 * 1))) = {0} := by decide
    rw [PiLp.inner_apply, hu, Finset.sum_singleton]
    simp [vI, WStar, Complex.inner]
  have hH₂_vI : fderiv ℝ (fun W' ↦ gradient L₂ W') WStar vI = WStar := by
    rw [hgradL₂_fd.fderiv]
    ext i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    simp [H₂, vI, WStar, e1C_1, eIC_1, projRe1, projIm1]
  have hNotSSOSC₂ : ¬ SecondStageSSOSC F₂ H 1 θ () WStar 1 := by
    intro hs
    rw [secondStageSSOSC_iff] at hs
    have hlt := hs.2.2.2.2.2.2.2.2 hWStar_norm vI hvI_ne hvI_orth
    rw [hH₂_vI, hvI_orth] at hlt
    exact (lt_irrefl (0 : ℝ)) hlt
  have hNotBord₂ :
      ¬ (kktBorderedMap (fderiv ℝ (fun W' ↦ gradient L₂ W') WStar) WStar).IsInvertible := by
    intro hinv
    obtain ⟨e, he⟩ := hinv
    have hk : kktBorderedMap (fderiv ℝ (fun W' ↦ gradient L₂ W') WStar) WStar
        (vI, (1 / 2 : ℝ)) = (0, 0) := by
      rw [kktBorderedMap_apply, hH₂_vI, hvI_orth]
      ext
      · simp
      · norm_num
    have he0 : e (vI, (1 / 2 : ℝ)) = 0 := by
      change (e : (EuclideanSpace ℂ (Fin (1 * 1)) × ℝ) →L[ℝ]
        (EuclideanSpace ℂ (Fin (1 * 1)) × ℝ)) (vI, (1 / 2 : ℝ)) = (0, 0)
      rw [he]; exact hk
    have hpair0 : (vI, (1 / 2 : ℝ)) = (0, 0) := e.injective (he0.trans (map_zero e).symm)
    have hhalf : (1 / 2 : ℝ) = 0 := congrArg Prod.snd hpair0
    norm_num at hhalf
  exact ⟨⟨mem_secondStageArgmax_iff.2 ⟨hWStar_mem, hF₁_max⟩, hF₁_uniq, hSSOSC₁, hBord₁,
      hNotLit₁⟩,
    ⟨mem_secondStageArgmax_iff.2 ⟨hWStar_mem, hF₂_max⟩, hF₂_uniq, hLit₂, hNotSSOSC₂,
      hNotBord₂⟩⟩

end Erratum5

/-! ### Repaired General-`(F, H)` Non-Unique Argmax Witness -/

section RepairedCase2Witness

/-- **Non-Vacuity Witness for Repaired General-`(F, H)` Case 2**: for
`F W z = -(((W 0).re^2 - 1/4)^2 + (W 0).im^2) + (z 0).re` and `H θ _ = (1/4) * sin (θ 0)` on
`powerBall 1 1 1` (`Θ = closedBall 0 1`, `Θ' = ball 0 2`, `Θ'' = closedBall 0 2`, `𝒰 = univ`),
`W₁ = 1/2` and `W₂ = -1/2` are BOTH distinct maximizers (`W₁ ≠ W₂`), every maximizer satisfies
`SecondStageSSOSC`, `UniformHolderErrorBound` holds with `C = 2` and `η = 1/2`, `secondStageVal` is
non-constant, and `holderErrorBound_secondStageVal_lipschitzGrad_and_weaklyConcave` fires. -/
theorem repaired_holder_ssosc_nonunique_witness :
    let F : EuclideanSpace ℂ (Fin (1 * 1)) → EuclideanSpace ℂ (Fin (1 * 1)) → ℝ :=
      fun W z ↦ -(((W 0).re ^ 2 - 1 / 4) ^ 2 + (W 0).im ^ 2) + (z 0).re
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun θ _ ↦ WithLp.toLp 2 fun _ ↦ (((1 / 4 : ℝ) * Real.sin (θ 0) : ℝ) : ℂ)
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Θ' : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let Θ'' : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let W₁ : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ ((1 / 2 : ℝ) : ℂ)
    let W₂ : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ ((-1 / 2 : ℝ) : ℂ)
    W₁ ≠ W₂ ∧
      (∀ θ : EuclideanSpace ℝ (Fin 1),
        W₁ ∈ secondStageArgmax F (powerBall 1 1 1) H θ () ∧
        W₂ ∈ secondStageArgmax F (powerBall 1 1 1) H θ () ∧
        ∀ W₀ ∈ secondStageArgmax F (powerBall 1 1 1) H θ (),
          (W₀ = W₁ ∨ W₀ = W₂) ∧ SecondStageSSOSC F H 1 θ () W₀ 0) ∧
      UniformHolderErrorBound F (powerBall 1 1 1) H Θ Θ' Θ'' 𝒰 () ∧
      secondStageVal F (powerBall 1 1 1) H (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) () ≠
        secondStageVal F (powerBall 1 1 1) H 0 () ∧
      DifferentiableOn ℝ (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) Θ ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
          ‖fderiv ℝ (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) θ₁ -
            fderiv ℝ (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
        NonsmoothOptimization.IsWeaklyConvexOn ρ Θ
          (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) ∧
        NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ
          (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) := by
  intro F H Θ Θ' Θ'' 𝒰 W₁ W₂
  have hW_ne : W₁ ≠ W₂ := by
    intro h0
    have hc := congrArg (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦ (W 0).re) h0
    simp [W₁, W₂] at hc
    norm_num at hc
  have hW₁_norm : ‖W₁‖ ^ 2 < 1 := by
    rw [norm_sq_eucl_complex_fin1_re_im]; simp [W₁]; norm_num
  have hW₂_norm : ‖W₂‖ ^ 2 < 1 := by
    rw [norm_sq_eucl_complex_fin1_re_im]; simp [W₂]; norm_num
  have hW₁_mem : W₁ ∈ powerBall 1 1 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).2 hW₁_norm.le
  have hW₂_mem : W₂ ∈ powerBall 1 1 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).2 hW₂_norm.le
  have hH_re : ∀ θ : EuclideanSpace ℝ (Fin 1), (H θ () 0).re = (1 / 4 : ℝ) * Real.sin (θ 0) :=
    fun θ ↦ by simp only [H, Complex.ofReal_re]
  have hmax_char : ∀ (θ : EuclideanSpace ℝ (Fin 1)) (W : EuclideanSpace ℂ (Fin (1 * 1))),
      F W (H θ ()) ≤ (1 / 4 : ℝ) * Real.sin (θ 0) := fun θ W ↦ by
    dsimp only [F]; rw [hH_re θ]
    linarith [sq_nonneg ((W 0).re ^ 2 - 1 / 4), sq_nonneg (W 0).im]
  have hW₁_val : ∀ θ : EuclideanSpace ℝ (Fin 1), F W₁ (H θ ()) = (1 / 4 : ℝ) * Real.sin (θ 0) :=
    fun θ ↦ by dsimp only [F]; rw [hH_re θ]; simp [W₁]; ring
  have hW₂_val : ∀ θ : EuclideanSpace ℝ (Fin 1), F W₂ (H θ ()) = (1 / 4 : ℝ) * Real.sin (θ 0) :=
    fun θ ↦ by dsimp only [F]; rw [hH_re θ]; simp [W₂]; ring
  have hW₁_arg : ∀ θ, W₁ ∈ secondStageArgmax F (powerBall 1 1 1) H θ () := fun θ ↦
    mem_secondStageArgmax_iff.2 ⟨hW₁_mem, fun W _ ↦ by
      change F W (H θ ()) ≤ F W₁ (H θ ())
      rw [hW₁_val θ]; exact hmax_char θ W⟩
  have hW₂_arg : ∀ θ, W₂ ∈ secondStageArgmax F (powerBall 1 1 1) H θ () := fun θ ↦
    mem_secondStageArgmax_iff.2 ⟨hW₂_mem, fun W _ ↦ by
      change F W (H θ ()) ≤ F W₂ (H θ ())
      rw [hW₂_val θ]; exact hmax_char θ W⟩
  have hval_eq : ∀ θ, secondStageVal F (powerBall 1 1 1) H θ () = (1 / 4 : ℝ) * Real.sin (θ 0) :=
    fun θ ↦ (secondStageVal_eq_of_mem_argmax (hW₁_arg θ)).symm.trans (hW₁_val θ)
  have harg_eq : ∀ θ W₀, W₀ ∈ secondStageArgmax F (powerBall 1 1 1) H θ () →
      W₀ = W₁ ∨ W₀ = W₂ := fun θ W₀ hW₀ ↦ by
    rcases mem_secondStageArgmax_iff.1 hW₀ with ⟨_, hmax⟩
    have hge : (1 / 4 : ℝ) * Real.sin (θ 0) ≤ F W₀ (H θ ()) := by
      simpa [hW₁_val θ] using hmax hW₁_mem
    dsimp only [F] at hge; rw [hH_re θ] at hge
    have hsum0 : ((W₀ 0).re ^ 2 - 1 / 4) ^ 2 + (W₀ 0).im ^ 2 = 0 :=
      le_antisymm (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hx_sq : (W₀ 0).re ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have : ((W₀ 0).re ^ 2 - 1 / 4) ^ 2 = 0 := by nlinarith [sq_nonneg (W₀ 0).im]
      linarith [sq_eq_zero_iff.1 this]
    have hy0 : (W₀ 0).im = 0 := by
      have : (W₀ 0).im ^ 2 = 0 := by nlinarith [sq_nonneg ((W₀ 0).re ^ 2 - 1 / 4)]
      exact sq_eq_zero_iff.1 this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx_sq with hpos | hneg
    · left
      ext i
      have hi : i = 0 := fin11_eq_zero i
      subst hi
      exact Complex.ext (by simp [W₁]; linarith) (by simpa [W₁] using hy0)
    · right
      ext i
      have hi : i = 0 := fin11_eq_zero i
      subst hi
      exact Complex.ext (by simp [W₂]; linarith) (by simpa [W₂] using hy0)
  let proj0R : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
  have hH_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ H θ ()) =
      fun θ ↦ ((1 / 4 : ℝ) * Real.sin (θ 0)) • e1C_1 := by
    ext θ i
    have hi : i = 0 := fin11_eq_zero i
    subst hi
    simp only [H, PiLp.smul_apply, e1C_1, Complex.real_smul, mul_one]
  have hH_cd : ContDiff ℝ 2 (fun θ ↦ H θ ()) := by
    rw [hH_eq]
    exact (contDiff_const.mul (Real.contDiff_sin.comp proj0R.contDiff)).smul contDiff_const
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) := by
    let pReW : (EuclideanSpace ℂ (Fin (1 * 1)) × EuclideanSpace ℂ (Fin (1 * 1))) →L[ℝ] ℝ :=
      projRe1.comp (ContinuousLinearMap.fst ℝ _ _)
    let pImW : (EuclideanSpace ℂ (Fin (1 * 1)) × EuclideanSpace ℂ (Fin (1 * 1))) →L[ℝ] ℝ :=
      projIm1.comp (ContinuousLinearMap.fst ℝ _ _)
    let pReZ : (EuclideanSpace ℂ (Fin (1 * 1)) × EuclideanSpace ℂ (Fin (1 * 1))) →L[ℝ] ℝ :=
      projRe1.comp (ContinuousLinearMap.snd ℝ _ _)
    have hfn : Function.uncurry F =
        fun p ↦ -((pReW p ^ 2 - 1 / 4) ^ 2 + pImW p ^ 2) + pReZ p := by
      ext p; rfl
    rw [hfn]
    exact ((((pReW.contDiff.pow 2).sub contDiff_const).pow 2).add (pImW.contDiff.pow 2)).neg.add
      pReZ.contDiff
  have hssosc_pt : ∀ (θ : EuclideanSpace ℝ (Fin 1)) (W₀ : EuclideanSpace ℂ (Fin (1 * 1))),
      (W₀ = W₁ ∨ W₀ = W₂) → SecondStageSSOSC F H 1 θ () W₀ 0 := by
    intro θ W₀ hW₀
    have hW₀_sq : (W₀ 0).re ^ 2 = 1 / 4 ∧ (W₀ 0).im = 0 := by
      rcases hW₀ with rfl | rfl <;> simp [W₁, W₂] <;> norm_num
    have hnorm_lt : ‖W₀‖ ^ 2 < 1 := by
      rcases hW₀ with rfl | rfl <;> [exact hW₁_norm; exact hW₂_norm]
    let E_W := EuclideanSpace ℂ (Fin (1 * 1))
    let J : E_W × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -F p.1 (H p.2 ())
    have hJ_cd : ContDiff ℝ 2 J := by
      have hp : ContDiff ℝ 2 (fun p : E_W × EuclideanSpace ℝ (Fin 1) ↦ (p.1, H p.2 ())) :=
        contDiff_fst.prodMk (hH_cd.comp contDiff_snd)
      exact (hF_cd.comp hp).neg
    have hpartial : ∀ W : E_W, Optimization.paramPartialFDerivM J W θ =
        (4 * (W 0).re * ((W 0).re ^ 2 - 1 / 4)) • projRe1 + (2 * (W 0).im) • projIm1 :=
      fun W ↦ by
        have hdiff_J : DifferentiableAt ℝ J (W, θ) := hJ_cd.differentiable (by norm_num) (W, θ)
        rw [Optimization.paramPartialFDerivM_eq_fderiv hdiff_J]
        have hfn : (fun W' : E_W ↦ J (W', θ)) = fun W' ↦
            (((W' 0).re ^ 2 - 1 / 4) ^ 2 + (W' 0).im ^ 2) - (1 / 4 : ℝ) * Real.sin (θ 0) := by
          ext W'; dsimp only [J, F]; rw [hH_re θ]; ring
        have hre := hasFDerivAt_projRe1 W
        have him := hasFDerivAt_projIm1 W
        have h1 := ((hre.pow 2).sub_const (1 / 4 : ℝ)).pow 2
        have h2 := him.pow 2
        have hfd : HasFDerivAt
            (fun W' : E_W ↦ (((W' 0).re ^ 2 - 1 / 4) ^ 2 + (W' 0).im ^ 2) -
              (1 / 4 : ℝ) * Real.sin (θ 0))
            ((4 * (W 0).re * ((W 0).re ^ 2 - 1 / 4)) • projRe1 + (2 * (W 0).im) • projIm1) W := by
          refine ((h1.add h2).sub_const ((1 / 4 : ℝ) * Real.sin (θ 0))).congr_fderiv ?_
          ext v
          simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
            Nat.reduceSub, pow_one, projRe1, projIm1, ContinuousLinearMap.comp_apply,
            PiLp.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply]
          ring
        rw [hfn, hfd.fderiv]
    have hgrad_eq : (fun W : E_W ↦ Optimization.paramGradM J W θ) =
        fun W ↦ (4 * (W 0).re * ((W 0).re ^ 2 - 1 / 4)) • e1C_1 + (2 * (W 0).im) • eIC_1 := by
      ext W i
      have hi : i = 0 := fin11_eq_zero i
      subst hi
      rw [Optimization.paramGradM_def]
      have hinner : InnerProductSpace.toDual ℝ E_W
          ((4 * (W 0).re * ((W 0).re ^ 2 - 1 / 4)) • e1C_1 + (2 * (W 0).im) • eIC_1) =
          Optimization.paramPartialFDerivM J W θ :=
        (hpartial W) ▸ toDual_re_im _ _
      rw [← hinner, (InnerProductSpace.toDual ℝ E_W).symm_apply_apply]
    have hgx_fd : HasFDerivAt (fun W : E_W ↦ 4 * (W 0).re * ((W 0).re ^ 2 - 1 / 4))
        ((2 : ℝ) • projRe1) W₀ := by
      have hre := hasFDerivAt_projRe1 W₀
      have hd := (hre.const_mul (4 : ℝ)).mul ((hre.pow 2).sub_const (1 / 4 : ℝ))
      refine hd.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, add_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, projRe1, ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.reCLM_apply]
      have hsq : (W₀ 0).re ^ 2 = 1 / 4 := hW₀_sq.1
      calc (4 * (W₀ 0).re) * (2 * (W₀ 0).re * (v 0).re) +
            ((W₀ 0).re ^ 2 - 1 / 4) * (4 * (v 0).re)
          = (8 * (W₀ 0).re ^ 2 + 4 * ((W₀ 0).re ^ 2 - 1 / 4)) * (v 0).re := by ring
        _ = 2 * (v 0).re := by rw [hsq]; norm_num
    have hgy_fd : HasFDerivAt (fun W : E_W ↦ 2 * (W 0).im) ((2 : ℝ) • projIm1) W₀ :=
      (hasFDerivAt_projIm1 W₀).const_mul (2 : ℝ)
    have hop : Optimization.paramHessianOp J W₀ θ = (2 : ℝ) • ContinuousLinearMap.id ℝ E_W := by
      rw [Optimization.paramHessianOp_def, hgrad_eq]
      refine ((hgx_fd.smul_const e1C_1).add (hgy_fd.smul_const eIC_1)).fderiv.trans ?_
      ext v i
      have hi : i = 0 := fin11_eq_zero i
      subst hi
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply,
        projRe1, projIm1, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, e1C_1, eIC_1, Complex.real_smul,
        smul_eq_mul, mul_one]
      calc (((2 : ℝ) * (v 0).re : ℝ) : ℂ) + (((2 : ℝ) * (v 0).im : ℝ) : ℂ) * Complex.I
          = ((2 : ℝ) : ℂ) * (((v 0).re : ℂ) + ((v 0).im : ℂ) * Complex.I) := by
            push_cast; ring
        _ = ((2 : ℝ) : ℂ) * v 0 := by rw [Complex.re_add_im]
    have hhess_inv : (Optimization.paramHessianM J W₀ θ).IsInvertible := by
      refine Optimization.isInvertible_paramHessianM_of_pos_inner fun v hv ↦ ?_
      rw [hop, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.2 hv))
    have hstat : fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 θ () W 0) W₀ = 0 := by
      have hfn : (fun W ↦ ssrmLagrangian F H 1 θ () W 0) = fun W ↦ F W (H θ ()) := by
        ext W; simp [ssrmLagrangian_apply]
      rw [hfn]
      have hloc : IsLocalMax (fun W ↦ F W (H θ ())) W₀ :=
        Filter.Eventually.of_forall fun W ↦ by
          have hv := hW₀.elim (fun h ↦ h ▸ hW₁_val θ) (fun h ↦ h ▸ hW₂_val θ)
          change F W (H θ ()) ≤ F W₀ (H θ ())
          rw [hv]; exact hmax_char θ W
      exact hloc.fderiv_eq_zero
    rw [secondStageSSOSC_iff]
    exact ⟨zero_lt_one, hnorm_lt.le, le_rfl, Or.inr rfl, fun _ ↦ rfl, hstat,
      fun heq ↦ absurd heq hnorm_lt.ne, fun _ ↦ hhess_inv, fun heq ↦ absurd heq hnorm_lt.ne⟩
  have hLoj : UniformHolderErrorBound F (powerBall 1 1 1) H Θ Θ' Θ'' 𝒰 () := by
    rw [uniformHolderErrorBound_iff]
    refine ⟨isOpen_ball, isCompact_closedBall 0 2, Metric.closedBall_subset_ball (by norm_num),
      Metric.ball_subset_closedBall, Set.subset_univ _, 2, by norm_num, 1 / 2, by norm_num, ?_⟩
    intro θ _ W _
    rw [hval_eq θ]
    have hgap_eq : (1 / 4 : ℝ) * Real.sin (θ 0) - F W (H θ ()) =
        ((W 0).re ^ 2 - 1 / 4) ^ 2 + (W 0).im ^ 2 := by
      dsimp only [F]; rw [hH_re θ]; ring
    rw [hgap_eq]
    have hmin_le : min ‖W - W₁‖ ‖W - W₂‖ ≤
        2 * (((W 0).re ^ 2 - 1 / 4) ^ 2 + (W 0).im ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq_pos : (((|((W 0).re)| - 1 / 2) ^ 2 + (W 0).im ^ 2)) ≤
          4 * (((W 0).re ^ 2 - 1 / 4) ^ 2 + (W 0).im ^ 2) := by
        have h1 : (|(W 0).re| - 1 / 2) ^ 2 ≤ 4 * ((W 0).re ^ 2 - 1 / 4) ^ 2 := by
          have hfac : (W 0).re ^ 2 - 1 / 4 = (|(W 0).re| - 1 / 2) * (|(W 0).re| + 1 / 2) := by
            rw [← sq_abs ((W 0).re)]; ring
          rw [hfac, mul_pow]
          have hge : (1 / 4 : ℝ) ≤ (|(W 0).re| + 1 / 2) ^ 2 := by nlinarith [abs_nonneg (W 0).re]
          nlinarith [sq_nonneg (|(W 0).re| - 1 / 2)]
        nlinarith [sq_nonneg (W 0).im]
      have hsqrt_le := Real.sqrt_le_sqrt hsq_pos
      have h4_eq : Real.sqrt (4 * (((W 0).re ^ 2 - 1 / 4) ^ 2 + (W 0).im ^ 2)) =
          2 * (((W 0).re ^ 2 - 1 / 4) ^ 2 + (W 0).im ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow]
      rw [h4_eq] at hsqrt_le
      refine le_trans ?_ hsqrt_le
      by_cases hre : 0 ≤ (W 0).re
      · refine (min_le_left _ _).trans_eq ?_
        rw [← Real.sqrt_sq (norm_nonneg (W - W₁)), norm_sq_eucl_complex_fin1_re_im]
        congr 1
        simp [W₁, abs_of_nonneg hre]
      · refine (min_le_right _ _).trans_eq ?_
        rw [← Real.sqrt_sq (norm_nonneg (W - W₂)), norm_sq_eucl_complex_fin1_re_im]
        congr 1
        simp [W₂, abs_of_neg (lt_of_not_ge hre)]
        ring
    have hinf_le : Metric.infDist W (secondStageArgmax F (powerBall 1 1 1) H θ ()) ≤
        min ‖W - W₁‖ ‖W - W₂‖ := by
      refine le_min ?_ ?_
      · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hW₁_arg θ)
      · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hW₂_arg θ)
    exact hinf_le.trans hmin_le
  have hnonconst :
      secondStageVal F (powerBall 1 1 1) H (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) () ≠
        secondStageVal F (powerBall 1 1 1) H 0 () := by
    rw [hval_eq, hval_eq]
    simp only [PiLp.zero_apply, Real.sin_zero, mul_zero]
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hsin1).ne'
  have hcase2 := holderErrorBound_secondStageVal_lipschitzGrad_and_weaklyConcave zero_lt_one hF_cd
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) isOpen_univ hH_cd.contDiffOn hLoj
    (fun θ _ W₀ hW₀ ↦ ⟨0, hssosc_pt θ W₀ (harg_eq θ W₀ hW₀)⟩)
  refine ⟨hW_ne, fun θ ↦ ⟨hW₁_arg θ, hW₂_arg θ, fun W₀ hW₀ ↦ ?_⟩, hLoj, hnonconst, hcase2⟩
  have hor := harg_eq θ W₀ hW₀
  exact ⟨hor, hssosc_pt θ W₀ hor⟩

end RepairedCase2Witness

end Papers.arxiv_2304_11464

end
