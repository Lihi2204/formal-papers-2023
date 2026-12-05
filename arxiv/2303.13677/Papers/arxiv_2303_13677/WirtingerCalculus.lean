module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Complexified Minkowski Inner Product and Wirtinger Calculus Helpers

This module provides complexified Minkowski inner-product algebra and scalar/vector Wirtinger
derivative calculus rules (`TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`) used throughout
the conformal surface theory and spinor representation of
`spinorI3.tex` (`arXiv:2303.13677`).
-/

namespace Papers.arxiv_2303_13677

public section

open Complex PseudoEuclidean TauCeti

/-! ### 1. Complexified Minkowski Inner Product -/

/-- Complexified Minkowski bilinear pairing `⟨u, v⟩ = -u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on `ℂ⁴`. -/
def complexMinkowskiInner (u v : Fin 4 → ℂ) : ℂ :=
  -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

lemma complexMinkowskiInner_def (u v : Fin 4 → ℂ) :
    complexMinkowskiInner u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by rfl

lemma complexMinkowskiInner_comm (u v : Fin 4 → ℂ) :
    complexMinkowskiInner u v = complexMinkowskiInner v u := by
  rw [complexMinkowskiInner_def, complexMinkowskiInner_def]; ring

@[simp] lemma complexMinkowskiInner_zero_left (v : Fin 4 → ℂ) :
    complexMinkowskiInner 0 v = 0 := by simp [complexMinkowskiInner_def]

@[simp] lemma complexMinkowskiInner_zero_right (u : Fin 4 → ℂ) :
    complexMinkowskiInner u 0 = 0 := by simp [complexMinkowskiInner_def]

lemma complexMinkowskiInner_add_left (u₁ u₂ v : Fin 4 → ℂ) :
    complexMinkowskiInner (u₁ + u₂) v =
      complexMinkowskiInner u₁ v + complexMinkowskiInner u₂ v := by
  simp only [complexMinkowskiInner_def, Pi.add_apply]; ring

lemma complexMinkowskiInner_add_right (u v₁ v₂ : Fin 4 → ℂ) :
    complexMinkowskiInner u (v₁ + v₂) =
      complexMinkowskiInner u v₁ + complexMinkowskiInner u v₂ := by
  simp only [complexMinkowskiInner_def, Pi.add_apply]; ring

lemma complexMinkowskiInner_smul_left (c : ℂ) (u v : Fin 4 → ℂ) :
    complexMinkowskiInner (c • u) v = c * complexMinkowskiInner u v := by
  simp only [complexMinkowskiInner_def, Pi.smul_apply, smul_eq_mul]; ring

lemma complexMinkowskiInner_smul_right (c : ℂ) (u v : Fin 4 → ℂ) :
    complexMinkowskiInner u (c • v) = c * complexMinkowskiInner u v := by
  simp only [complexMinkowskiInner_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma complexMinkowskiInner_ofReal (u v : Fin 4 → ℝ) :
    complexMinkowskiInner (fun i ↦ (u i : ℂ)) (fun i ↦ (v i : ℂ)) =
      (minkowskiInner u v : ℂ) := by
  simp only [complexMinkowskiInner_def, minkowskiInner_apply, ofReal_add, ofReal_neg, ofReal_mul]

lemma complexMinkowskiInner_conj (u v : Fin 4 → ℂ) :
    complexMinkowskiInner (fun i ↦ star (u i)) (fun i ↦ star (v i)) =
      star (complexMinkowskiInner u v) := by
  rw [complexMinkowskiInner_def, complexMinkowskiInner_def]
  simp only [Complex.star_def, map_add, map_neg, map_mul]

/-! ### 2. Wirtinger Operators and Calculus Rules -/

/-- Holomorphic Wirtinger derivative `∂_z f(z)` along `1 : ℂ`. -/
noncomputable def wDz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : E :=
  wirtingerDeriv f z 1

/-- Anti-holomorphic Wirtinger derivative `∂_{z̄} f(z)` along `1 : ℂ`. -/
noncomputable def wDzBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : E :=
  conjWirtingerDeriv f z 1

/-- Holomorphic Wirtinger derivative `∂_z f(z)` of a real-valued function `f : ℂ → ℝ`. -/
noncomputable def wDzR (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  wDz (fun w ↦ (f w : ℂ)) z

/-- Anti-holomorphic Wirtinger derivative `∂_{z̄} f(z)` of a real-valued function `f : ℂ → ℝ`. -/
noncomputable def wDzBarR (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  wDzBar (fun w ↦ (f w : ℂ)) z

lemma wDz_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (z : ℂ) :
    wDz f z = wirtingerDeriv f z 1 := by rfl

lemma wDzBar_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (z : ℂ) :
    wDzBar f z = conjWirtingerDeriv f z 1 := by rfl

lemma wDzR_def (f : ℂ → ℝ) (z : ℂ) : wDzR f z = wDz (fun w ↦ (f w : ℂ)) z := by rfl

lemma wDzBarR_def (f : ℂ → ℝ) (z : ℂ) : wDzBarR f z = wDzBar (fun w ↦ (f w : ℂ)) z := by rfl

lemma wDz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (z : ℂ) :
    wDz f z = (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 - I • fderiv ℝ f z Complex.I) := by
  simpa [wDz_def, Complex.real_smul] using wirtingerDeriv_apply f z (1 : ℂ)

lemma wDzBar_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (z : ℂ) :
    wDzBar f z = (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z Complex.I) := by
  simpa [wDzBar_def, Complex.real_smul] using conjWirtingerDeriv_apply f z (1 : ℂ)

lemma wDz_add_wDzBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (z : ℂ) :
    wDz f z + wDzBar f z = fderiv ℝ f z 1 :=
  wirtingerDeriv_add_conjWirtingerDeriv f z 1

lemma I_smul_wDz_sub_wDzBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) :
    I • (wDz f z - wDzBar f z) = fderiv ℝ f z Complex.I := by
  rw [wDz_apply, wDzBar_apply, ← smul_sub]
  have hsub :
      (fderiv ℝ f z 1 - I • fderiv ℝ f z Complex.I) -
          (fderiv ℝ f z 1 + I • fderiv ℝ f z Complex.I) =
        -((2 : ℂ) • (I • fderiv ℝ f z Complex.I)) := by
    rw [two_smul]; abel
  rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_neg, smul_smul,
    I_mul_I, neg_one_smul, neg_neg]

lemma wDzBarR_eq_star_wDzR (f : ℂ → ℝ) (z : ℂ) :
    wDzBarR f z = star (wDzR f z) :=
  conjWirtingerDeriv_ofReal_comp_apply f z 1

lemma wDzR_eq_star_wDzBarR (f : ℂ → ℝ) (z : ℂ) :
    wDzR f z = star (wDzBarR f z) := by
  rw [wDzBarR_eq_star_wDzR, star_star]

lemma wDz_star (f : ℂ → ℂ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wDz (fun w ↦ star (f w)) z = star (wDzBar f z) := by
  have hdf : HasFDerivAt (fun w ↦ star (f w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [wDz_apply, wDzBar_apply, hdf.fderiv]
  change (2 : ℂ)⁻¹ * (star (fderiv ℝ f z 1) - I * star (fderiv ℝ f z Complex.I)) =
    star ((2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z Complex.I))
  rw [star_mul, star_add, star_mul, show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
    Complex.star_def, Complex.conj_I, starRingEnd_apply]
  ring

lemma wDzBar_star (f : ℂ → ℂ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wDzBar (fun w ↦ star (f w)) z = star (wDz f z) := by
  have hdf : HasFDerivAt (fun w ↦ star (f w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [wDzBar_apply, wDz_apply, hdf.fderiv]
  change (2 : ℂ)⁻¹ * (star (fderiv ℝ f z 1) + I * star (fderiv ℝ f z Complex.I)) =
    star ((2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z Complex.I))
  rw [star_mul, star_sub, star_mul, show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
    Complex.star_def, Complex.conj_I, starRingEnd_apply]
  ring

lemma fderiv_ofReal_comp_apply (f : ℂ → ℝ) {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w ↦ (f w : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have hd : HasFDerivAt (fun w ↦ (f w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

lemma wDzR_apply (f : ℂ → ℝ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wDzR f z = (2 : ℂ)⁻¹ * ((fderiv ℝ f z 1 : ℂ) - I * (fderiv ℝ f z Complex.I : ℂ)) := by
  rw [wDzR_def, wDz_apply, fderiv_ofReal_comp_apply f hf, fderiv_ofReal_comp_apply f hf]; rfl

lemma wDzBarR_apply (f : ℂ → ℝ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wDzBarR f z = (2 : ℂ)⁻¹ * ((fderiv ℝ f z 1 : ℂ) + I * (fderiv ℝ f z Complex.I : ℂ)) := by
  rw [wDzBarR_def, wDzBar_apply, fderiv_ofReal_comp_apply f hf, fderiv_ofReal_comp_apply f hf]; rfl

lemma fderiv_pi_apply (x : ℂ → Fin 4 → ℝ) {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (v : ℂ) (i : Fin 4) :
    fderiv ℝ (fun w ↦ x w i) z v = fderiv ℝ x z v i := by
  rw [(hasFDerivAt_pi'.mp hx.hasFDerivAt i).fderiv]
  rfl

lemma fderiv_piC_apply (u : ℂ → Fin 4 → ℂ) {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (v : ℂ) (i : Fin 4) :
    fderiv ℝ (fun w ↦ u w i) z v = fderiv ℝ u z v i := by
  rw [(hasFDerivAt_pi'.mp hu.hasFDerivAt i).fderiv]
  rfl

lemma wDz_pi_apply (u : ℂ → Fin 4 → ℂ) {z : ℂ} (hu : DifferentiableAt ℝ u z) (i : Fin 4) :
    wDz u z i = wDz (fun w ↦ u w i) z := by
  rw [wDz_apply, wDz_apply, fderiv_piC_apply u hu 1 i, fderiv_piC_apply u hu Complex.I i]; rfl

lemma wDzBar_pi_apply (u : ℂ → Fin 4 → ℂ) {z : ℂ} (hu : DifferentiableAt ℝ u z) (i : Fin 4) :
    wDzBar u z i = wDzBar (fun w ↦ u w i) z := by
  rw [wDzBar_apply, wDzBar_apply, fderiv_piC_apply u hu 1 i, fderiv_piC_apply u hu Complex.I i]; rfl

lemma wDz_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wDz (f + g) z = wDz f z + wDz g z := by
  simp only [wDz_def, wirtingerDeriv_add hf hg, add_apply]

lemma wDzBar_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wDzBar (f + g) z = wDzBar f z + wDzBar g z := by
  simp only [wDzBar_def, conjWirtingerDeriv_add hf hg, add_apply]

lemma wDz_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) :
    wDz (fun w ↦ -f w) z = -wDz f z := by
  have hf : (fun w ↦ -f w) = -f := rfl
  have h : (-(fderiv ℝ f z) 1 - I • -(fderiv ℝ f z) Complex.I) =
      -((fderiv ℝ f z) 1 - I • (fderiv ℝ f z) Complex.I) := by rw [smul_neg]; abel
  rw [wDz_apply, wDz_apply, hf, fderiv_neg]
  simp only [neg_apply]
  rw [h, smul_neg]

lemma wDzBar_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) :
    wDzBar (fun w ↦ -f w) z = -wDzBar f z := by
  have hf : (fun w ↦ -f w) = -f := rfl
  have h : (-(fderiv ℝ f z) 1 + I • -(fderiv ℝ f z) Complex.I) =
      -((fderiv ℝ f z) 1 + I • (fderiv ℝ f z) Complex.I) := by rw [smul_neg]; abel
  rw [wDzBar_apply, wDzBar_apply, hf, fderiv_neg]
  simp only [neg_apply]
  rw [h, smul_neg]

lemma wDz_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : E) (z : ℂ) :
    wDz (fun _ ↦ c) z = 0 := by
  rw [wDz_apply]; simp

lemma wDzBar_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : E) (z : ℂ) :
    wDzBar (fun _ ↦ c) z = 0 := by
  rw [wDzBar_apply]; simp

lemma wDz_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (f : ℂ → E) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wDz (fun w ↦ c • f w) z = c • wDz f z := by
  have h := wirtingerDeriv_smul_apply (differentiableAt_const c) hf (1 : ℂ)
  have hc0 : wirtingerDeriv (fun _ : ℂ ↦ c) z 1 = 0 := wDz_const c z
  simpa [wDz_def, hc0] using h

lemma wDzBar_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (f : ℂ → E) (z : ℂ) :
    wDzBar (fun w ↦ c • f w) z = c • wDzBar f z := by
  have h : (fun w ↦ c • f w) = c • f := rfl
  rw [wDzBar_def, h, conjWirtingerDeriv_const_smul (g := f) (x := z) c]; rfl

lemma wDz_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℂ → ℂ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    wDz (fun w ↦ c w • f w) z = c z • wDz f z + wDz c z • f z :=
  wirtingerDeriv_smul_apply hc hf 1

lemma wDzBar_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℂ → ℂ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    wDzBar (fun w ↦ c w • f w) z = c z • wDzBar f z + wDzBar c z • f z :=
  conjWirtingerDeriv_smul_apply hc hf 1

lemma wDz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wDz (fun w ↦ f w * g w) z = f z * wDz g z + wDz f z * g z := by
  simpa [smul_eq_mul] using wDz_smul hf hg

lemma wDzBar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wDzBar (fun w ↦ f w * g w) z = f z * wDzBar g z + wDzBar f z * g z := by
  simpa [smul_eq_mul] using wDzBar_smul hf hg

lemma wDz_ofReal_exp (h : ℂ → ℝ) {z : ℂ} (hh : DifferentiableAt ℝ h z) :
    wDz (fun w ↦ (Real.exp (h w) : ℂ)) z = (Real.exp (h z) : ℂ) * wDzR h z := by
  have hcomp : HasFDerivAt (fun w ↦ (Real.exp (h w) : ℂ))
      (Complex.ofRealCLM.comp (Real.exp (h z) • fderiv ℝ h z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((Real.hasDerivAt_exp (h z)).comp_hasFDerivAt z hh.hasFDerivAt)
  rw [wDz_apply, hcomp.fderiv, wDzR_apply h hh]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    ofReal_mul]
  ring

lemma wDzBar_ofReal_exp (h : ℂ → ℝ) {z : ℂ} (hh : DifferentiableAt ℝ h z) :
    wDzBar (fun w ↦ (Real.exp (h w) : ℂ)) z = (Real.exp (h z) : ℂ) * wDzBarR h z := by
  have h1 : wDzBar (fun w ↦ (Real.exp (h w) : ℂ)) z =
      star (wDzR (fun w ↦ Real.exp (h w)) z) := by
    simpa [wDzBarR_def, wDzR_def] using (wDzBarR_eq_star_wDzR (fun w ↦ Real.exp (h w)) z)
  rw [h1, wDzR_def, wDz_ofReal_exp h hh, wDzBarR_eq_star_wDzR, Complex.star_def, map_mul,
    Complex.conj_ofReal]

lemma wDz_complexMinkowskiInner {u v : ℂ → Fin 4 → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    wDz (fun w ↦ complexMinkowskiInner (u w) (v w)) z =
      complexMinkowskiInner (wDz u z) (v z) + complexMinkowskiInner (u z) (wDz v z) := by
  have hu_i : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ u w i) z := fun i ↦
    differentiableAt_pi.mp hu i
  have hv_i : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ v w i) z := fun i ↦
    differentiableAt_pi.mp hv i
  have hm : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ u w i * v w i) z := fun i ↦
    (hu_i i).mul (hv_i i)
  have hfn : (fun w ↦ complexMinkowskiInner (u w) (v w)) =
      (-(fun w ↦ u w 0 * v w 0) + (fun w ↦ u w 1 * v w 1)) +
        ((fun w ↦ u w 2 * v w 2) + (fun w ↦ u w 3 * v w 3)) := by
    ext w; simp only [Pi.add_apply, Pi.neg_apply, complexMinkowskiInner_def]; ring
  rw [hfn, wDz_add ((hm 0).neg.add (hm 1)) ((hm 2).add (hm 3)),
    wDz_add (hm 0).neg (hm 1), wDz_add (hm 2) (hm 3),
    show (-(fun w ↦ u w 0 * v w 0)) = (fun w ↦ -(u w 0 * v w 0)) from rfl,
    wDz_neg (fun w ↦ u w 0 * v w 0) z,
    wDz_mul (hu_i 0) (hv_i 0), wDz_mul (hu_i 1) (hv_i 1), wDz_mul (hu_i 2) (hv_i 2),
    wDz_mul (hu_i 3) (hv_i 3)]
  simp only [complexMinkowskiInner_def, wDz_pi_apply u hu, wDz_pi_apply v hv]
  ring

lemma wDzBar_complexMinkowskiInner {u v : ℂ → Fin 4 → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    wDzBar (fun w ↦ complexMinkowskiInner (u w) (v w)) z =
      complexMinkowskiInner (wDzBar u z) (v z) + complexMinkowskiInner (u z) (wDzBar v z) := by
  have hu_i : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ u w i) z := fun i ↦
    differentiableAt_pi.mp hu i
  have hv_i : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ v w i) z := fun i ↦
    differentiableAt_pi.mp hv i
  have hm : ∀ i : Fin 4, DifferentiableAt ℝ (fun w ↦ u w i * v w i) z := fun i ↦
    (hu_i i).mul (hv_i i)
  have hfn : (fun w ↦ complexMinkowskiInner (u w) (v w)) =
      (-(fun w ↦ u w 0 * v w 0) + (fun w ↦ u w 1 * v w 1)) +
        ((fun w ↦ u w 2 * v w 2) + (fun w ↦ u w 3 * v w 3)) := by
    ext w; simp only [Pi.add_apply, Pi.neg_apply, complexMinkowskiInner_def]; ring
  rw [hfn, wDzBar_add ((hm 0).neg.add (hm 1)) ((hm 2).add (hm 3)),
    wDzBar_add (hm 0).neg (hm 1), wDzBar_add (hm 2) (hm 3),
    show (-(fun w ↦ u w 0 * v w 0)) = (fun w ↦ -(u w 0 * v w 0)) from rfl,
    wDzBar_neg (fun w ↦ u w 0 * v w 0) z,
    wDzBar_mul (hu_i 0) (hv_i 0), wDzBar_mul (hu_i 1) (hv_i 1), wDzBar_mul (hu_i 2) (hv_i 2),
    wDzBar_mul (hu_i 3) (hv_i 3)]
  simp only [complexMinkowskiInner_def, wDzBar_pi_apply u hu, wDzBar_pi_apply v hv]
  ring

/-- On `C^2` functions, `∂_{z̄} ∂_z f = (1/4)(f_{uu} + f_{vv})`. -/
theorem wDzBar_wDz_eq_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    wDzBar (wDz f) z =
      (4 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) := by
  have hd1 := hf.hasFDerivAt_fderiv_apply (by norm_num) 1
  have hdI := hf.hasFDerivAt_fderiv_apply (by norm_num) Complex.I
  have hfn : wDz f = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f w 1 - I • fderiv ℝ f w Complex.I) := by
    ext w; exact wDz_apply f w
  have hfd : HasFDerivAt (wDz f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
        I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I)) z := by
    rw [hfn]; exact (hd1.sub (hdI.const_smul I)).const_smul (2 : ℂ)⁻¹
  have hcomm : fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 :=
    fderiv_fderiv_apply_comm hf (by norm_num) 1 Complex.I
  rw [wDzBar_apply, hfd.fderiv]
  simp only [smul_apply, sub_apply, ← hd1.fderiv, ← hdI.fderiv]
  rw [smul_comm I (2 : ℂ)⁻¹, ← smul_add, smul_smul, hcomm]
  have hid : (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 -
        I • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1) +
      I • (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 -
        I • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) =
      fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I := by
    rw [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
    abel
  rw [hid]
  norm_num

/-- On `C^2` functions, `∂_z ∂_{z̄} f = (1/4)(f_{uu} + f_{vv})`. -/
theorem wDz_wDzBar_eq_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    wDz (wDzBar f) z =
      (4 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) := by
  have hd1 := hf.hasFDerivAt_fderiv_apply (by norm_num) 1
  have hdI := hf.hasFDerivAt_fderiv_apply (by norm_num) Complex.I
  have hfn : wDzBar f = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f w 1 + I • fderiv ℝ f w Complex.I) := by
    ext w; exact wDzBar_apply f w
  have hfd : HasFDerivAt (wDzBar f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
        I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I)) z := by
    rw [hfn]; exact (hd1.add (hdI.const_smul I)).const_smul (2 : ℂ)⁻¹
  have hcomm : fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 :=
    fderiv_fderiv_apply_comm hf (by norm_num) 1 Complex.I
  rw [wDz_apply, hfd.fderiv]
  simp only [smul_apply, add_apply, ← hd1.fderiv, ← hdI.fderiv]
  rw [smul_comm I (2 : ℂ)⁻¹, ← smul_sub, smul_smul, hcomm]
  have hid : (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
        I • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1) -
      I • (fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 +
        I • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) =
      fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I := by
    rw [smul_add, smul_smul, I_mul_I, neg_one_smul]
    abel
  rw [hid]
  norm_num

/-- Symmetry of mixed Wirtinger derivatives `∂_{z̄} ∂_z f = ∂_z ∂_{z̄} f` on `C^2` functions. -/
theorem wDzBar_wDz_eq_wDz_wDzBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    wDzBar (wDz f) z = wDz (wDzBar f) z := by
  rw [wDzBar_wDz_eq_laplacian hf, wDz_wDzBar_eq_laplacian hf]

/-- Second holomorphic Wirtinger derivative `∂_z ∂_z f` in terms of `(u, v)` partials. -/
theorem wDz_wDz_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    wDz (wDz f) z =
      (4 : ℂ)⁻¹ • ((fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 -
          fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) -
        ((2 : ℂ) * I) • fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I) := by
  have hd1 := hf.hasFDerivAt_fderiv_apply (by norm_num) 1
  have hdI := hf.hasFDerivAt_fderiv_apply (by norm_num) Complex.I
  have hfn : wDz f = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f w 1 - I • fderiv ℝ f w Complex.I) := by
    ext w; exact wDz_apply f w
  have hfd : HasFDerivAt (wDz f)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
        I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I)) z := by
    rw [hfn]; exact (hd1.sub (hdI.const_smul I)).const_smul (2 : ℂ)⁻¹
  have hcomm : fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 =
      fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I :=
    fderiv_fderiv_apply_comm hf (by norm_num) Complex.I 1
  rw [wDz_apply, hfd.fderiv]
  simp only [smul_apply, sub_apply, ← hd1.fderiv, ← hdI.fderiv]
  rw [smul_comm I (2 : ℂ)⁻¹, ← smul_sub, smul_smul, hcomm]
  have hid : (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 -
        I • fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I) -
      I • (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I -
        I • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) =
      (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 -
          fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I) -
        ((2 : ℂ) * I) • fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I := by
    rw [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_mul, add_smul]
    abel
  rw [hid]
  norm_num

/-- If `f : ℂ → E` is `ContDiffOn ℝ n` on an open set `U` and `m + 1 ≤ n`, then `wDz f` is
`ContDiffOn ℝ m` on `U`. -/
lemma contDiffOn_wDz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {U : Set ℂ} {m n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (wDz f) U := by
  have hfd := hf.fderiv_of_isOpen hU hmn
  have h1 := (ContinuousLinearMap.apply ℝ E (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hI := (ContinuousLinearMap.apply ℝ E Complex.I).contDiff.comp_contDiffOn hfd
  have hfn : wDz f = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f w 1 - I • fderiv ℝ f w Complex.I) := by
    ext w; exact wDz_apply f w
  rw [hfn]
  exact (h1.sub (hI.const_smul I)).const_smul (2 : ℂ)⁻¹

/-- If `f : ℂ → E` is `ContDiffOn ℝ n` on an open set `U` and `m + 1 ≤ n`, then `wDzBar f` is
`ContDiffOn ℝ m` on `U`. -/
lemma contDiffOn_wDzBar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {U : Set ℂ} {m n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (wDzBar f) U := by
  have hfd := hf.fderiv_of_isOpen hU hmn
  have h1 := (ContinuousLinearMap.apply ℝ E (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hI := (ContinuousLinearMap.apply ℝ E Complex.I).contDiff.comp_contDiffOn hfd
  have hfn : wDzBar f = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f w 1 + I • fderiv ℝ f w Complex.I) := by
    ext w; exact wDzBar_apply f w
  rw [hfn]
  exact (h1.add (hI.const_smul I)).const_smul (2 : ℂ)⁻¹

/-- If `f : ℂ → ℝ` is `ContDiffOn ℝ n` on an open set `U` and `m + 1 ≤ n`, then `wDzR f` is
`ContDiffOn ℝ m` on `U`. -/
lemma contDiffOn_wDzR {f : ℂ → ℝ} {U : Set ℂ} {m n : WithTop ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (wDzR f) U :=
  contDiffOn_wDz hU (Complex.ofRealCLM.contDiff.comp_contDiffOn hf) hmn

/-- If `f : ℂ → ℝ` is `ContDiffOn ℝ n` on an open set `U` and `m + 1 ≤ n`, then `wDzBarR f` is
`ContDiffOn ℝ m` on `U`. -/
lemma contDiffOn_wDzBarR {f : ℂ → ℝ} {U : Set ℂ} {m n : WithTop ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (wDzBarR f) U :=
  contDiffOn_wDzBar hU (Complex.ofRealCLM.contDiff.comp_contDiffOn hf) hmn

end

end Papers.arxiv_2303_13677
