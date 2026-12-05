module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Papers.arxiv_2312_12931.OmegaHolomorphic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# The Invariant Laplacian $\Delta_{zw}$ on $\Omega$ and Its Eigenspaces

Formalization of the canonical Laplace operator $\Delta_{zw}$ on $\mathcal{H}(\Omega)$ from
Annika Moucha, *Spectral synthesis of the invariant Laplacian and complexified spherical harmonics*
(`arXiv:2312.12931`), extended holomorphically across all four charts covering $\Omega$, proved
continuous for the compact-open Fr\'echet topology via two-step Cauchy estimates, shown invariant
under the fundamental symmetries $\mathcal{S}$ and $\mathcal{F}$, and equipped with closed
Fr\'echet eigenspaces $X_\lambda(\Omega)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.partialZ`, `partialW`, `mixedPartialZW`,
  `mixedPartialZW_eq_comm`, `mixedPartialZW_swap`, `norm_mixedPartialZW_le_of_ball`.
* `Papers.arxiv_2312_12931.laplaceChart00`, `laplaceChart11`, `laplaceChart01`,
  `laplaceChart10`, `laplaceOmegaFun`, `laplaceOmegaFun_chart00`, `laplaceOmegaFun_chart11`,
  `laplaceOmegaFun_chart01`, `laplaceOmegaFun_chart10`.
* `Papers.arxiv_2312_12931.IsHolomorphicOmega.laplaceOmegaFun`, `laplaceOmega`,
  `laplaceOmega_apply`, `laplaceOmega_chart00`, `laplaceOmega_coeProdOmega`.
* `Papers.arxiv_2312_12931.compOmegaSwapCLM`, `compOmegaFlipCLM`,
  `laplaceOmega_comp_omegaSwap`, `laplaceOmega_comp_omegaFlip`.
* `Papers.arxiv_2312_12931.eigenspaceOmega`, `mem_eigenspaceOmega_iff`,
  `isClosed_eigenspaceOmega`, `instIsFrechetSpaceEigenspaceOmega`.

## Source correspondence

* `\label{eq:Laplacezw}` (Section 1, `l.420–428`): `laplaceChart00`, `laplaceOmegaFun`,
  `laplaceOmega`, `laplaceOmega_coeProdOmega`.
* `\label{eq:swap}` & `\label{lem:MoebiusGenerators}`: `compOmegaSwapCLM`, `compOmegaFlipCLM`,
  `laplaceOmega_comp_omegaSwap`, `laplaceOmega_comp_omegaFlip`.
* `\label{eq:eigenspaceIntro}` (Section 3, `l.535–538`): `eigenspaceOmega`,
  `mem_eigenspaceOmega_iff`, `isClosed_eigenspaceOmega`, `instIsFrechetSpaceEigenspaceOmega`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric OnePoint Set TopologicalSpace
open scoped ContDiff Manifold Topology Uniformity

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Two-variable Wirtinger mixed partials and Cauchy estimates -/

/-- Complex partial derivative $\partial_z f(z, w)$ of `f : ℂ × ℂ → ℂ` in the first
coordinate. -/
def partialZ (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (1, 0)

/-- Complex partial derivative $\partial_w f(z, w)$ of `f : ℂ × ℂ → ℂ` in the second
coordinate. -/
def partialW (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (0, 1)

/-- Mixed complex second partial derivative $\partial_z \partial_w f(z, w)$ of `f : ℂ × ℂ → ℂ`. -/
def mixedPartialZW (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ (fun q ↦ partialW f q) p (1, 0)

theorem partialZ_def (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : partialZ f p = fderiv ℂ f p (1, 0) := by
  rw [partialZ]

theorem partialW_def (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : partialW f p = fderiv ℂ f p (0, 1) := by
  rw [partialW]

theorem mixedPartialZW_def (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    mixedPartialZW f p = fderiv ℂ (fun q ↦ partialW f q) p (1, 0) := by
  rw [mixedPartialZW]

private lemma partialZ_eq_deriv {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : DifferentiableAt ℂ f p) :
    partialZ f p = deriv (fun z ↦ f (z, p.2)) p.1 := by
  have hlin : HasFDerivAt (fun z : ℂ ↦ (z, p.2)) (ContinuousLinearMap.inl ℂ ℂ ℂ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp := (hf.hasFDerivAt.comp p.1 hlin).hasDerivAt
  rw [Function.comp_def] at hcomp
  simpa only [partialZ_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
    hcomp.deriv.symm

/-- On an open set, `partialZ f` equals the slice `deriv` wrt the first coordinate. -/
theorem partialZ_eq_deriv_of_differentiableAt {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : DifferentiableAt ℂ f p) : partialZ f p = deriv (fun z ↦ f (z, p.2)) p.1 :=
  partialZ_eq_deriv hf

/-- On an open set, `partialW f` equals the slice `deriv` wrt the second coordinate. -/
theorem partialW_eq_deriv_of_differentiableAt {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : DifferentiableAt ℂ f p) : partialW f p = deriv (fun w ↦ f (p.1, w)) p.2 := by
  have hlin : HasFDerivAt (fun w : ℂ ↦ (p.1, w)) (ContinuousLinearMap.inr ℂ ℂ ℂ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp := (hf.hasFDerivAt.comp p.2 hlin).hasDerivAt
  rw [Function.comp_def] at hcomp
  simpa only [partialW_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
    hcomp.deriv.symm

/-- `partialZ f` is complex differentiable on any open set where `f` is complex differentiable. -/
theorem differentiableOn_partialZ {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (partialZ f) U := by
  have hcd : ContDiffOn ℂ ω f U := hf.contDiffOn_of_finiteDimensional hU
  have hd1 : ContDiffOn ℂ ω (fderiv ℂ f) U := hcd.fderiv_of_isOpen hU le_top
  have hd2 : DifferentiableOn ℂ (fderiv ℂ f) U := hd1.differentiableOn (by simp)
  exact fun p hp ↦ (hd2 p hp).clm_apply (differentiableWithinAt_const (1, 0))

/-- `partialW f` is complex differentiable on any open set where `f` is complex differentiable. -/
theorem differentiableOn_partialW {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (partialW f) U := by
  have hcd : ContDiffOn ℂ ω f U := hf.contDiffOn_of_finiteDimensional hU
  have hd1 : ContDiffOn ℂ ω (fderiv ℂ f) U := hcd.fderiv_of_isOpen hU le_top
  have hd2 : DifferentiableOn ℂ (fderiv ℂ f) U := hd1.differentiableOn (by simp)
  exact fun p hp ↦ (hd2 p hp).clm_apply (differentiableWithinAt_const (0, 1))

/-- `mixedPartialZW f` is complex differentiable on any open set where `f` is complex
differentiable. -/
theorem differentiableOn_mixedPartialZW {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (mixedPartialZW f) U := by
  have hw := differentiableOn_partialW hU hf
  have hcd : ContDiffOn ℂ ω (partialW f) U := hw.contDiffOn_of_finiteDimensional hU
  have hd1 : ContDiffOn ℂ ω (fderiv ℂ (partialW f)) U := hcd.fderiv_of_isOpen hU le_top
  have hd2 : DifferentiableOn ℂ (fderiv ℂ (partialW f)) U := hd1.differentiableOn (by simp)
  exact fun p hp ↦ (hd2 p hp).clm_apply (differentiableWithinAt_const (1, 0))

/-- Symmetry of mixed complex partial derivatives on open sets (`∂_z ∂_w f = ∂_w ∂_z f`). -/
theorem mixedPartialZW_eq_comm {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {p : ℂ × ℂ} (hp : p ∈ U) :
    mixedPartialZW f p = fderiv ℂ (fun q ↦ partialZ f q) p (0, 1) := by
  have hcd : ContDiffAt ℂ 2 f p :=
    (hf.contDiffOn_of_finiteDimensional (n := 2) hU).contDiffAt (hU.mem_nhds hp)
  have hcd_on : ContDiffOn ℂ 2 f U := hf.contDiffOn_of_finiteDimensional (n := 2) hU
  have hD : DifferentiableAt ℂ (fderiv ℂ f) p :=
    ((hcd_on.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hW := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℂ × ℂ) p)
  have hZ := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℂ × ℂ) p)
  change mixedPartialZW f p = fderiv ℂ (fun q ↦ fderiv ℂ f q (1, 0)) p (0, 1)
  rw [mixedPartialZW_def]
  change fderiv ℂ (fun q ↦ fderiv ℂ f q (0, 1)) p (1, 0) =
    fderiv ℂ (fun q ↦ fderiv ℂ f q (1, 0)) p (0, 1)
  rw [hW.fderiv, hZ.fderiv]
  simpa only [ContinuousLinearMap.comp_zero, zero_add, add_apply, zero_apply,
    ContinuousLinearMap.flip_apply] using
    (hcd.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- Germ congruence for `partialW`. -/
theorem partialW_congr_of_eventuallyEq {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : f =ᶠ[𝓝 p] g) :
    partialW f p = partialW g p := by
  rw [partialW_def, partialW_def, h.fderiv_eq]

/-- Germ congruence for `mixedPartialZW`. -/
theorem mixedPartialZW_congr_of_eventuallyEq {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : f =ᶠ[𝓝 p] g) :
    mixedPartialZW f p = mixedPartialZW g p := by
  have hw : partialW f =ᶠ[𝓝 p] partialW g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    exact partialW_congr_of_eventuallyEq hq
  rw [mixedPartialZW_def, mixedPartialZW_def, hw.fderiv_eq]

/-- Additivity of `mixedPartialZW` on complex differentiable functions. -/
theorem mixedPartialZW_add {f g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {p : ℂ × ℂ} (hp : p ∈ U) :
    mixedPartialZW (fun q ↦ f q + g q) p = mixedPartialZW f p + mixedPartialZW g p := by
  have hev : (fun q ↦ partialW (fun r ↦ f r + g r) q) =ᶠ[𝓝 p]
      fun q ↦ partialW f q + partialW g q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hadd := ((hf.differentiableAt (hU.mem_nhds hq)).hasFDerivAt.add
      (hg.differentiableAt (hU.mem_nhds hq)).hasFDerivAt).fderiv
    rw [Pi.add_def] at hadd
    rw [partialW_def, partialW_def, partialW_def, hadd, add_apply]
  have hadd2 := (((differentiableOn_partialW hU hf).differentiableAt
    (hU.mem_nhds hp)).hasFDerivAt.add
    ((differentiableOn_partialW hU hg).differentiableAt (hU.mem_nhds hp)).hasFDerivAt).fderiv
  rw [Pi.add_def] at hadd2
  rw [mixedPartialZW_def, hev.fderiv_eq, hadd2, add_apply,
    ← mixedPartialZW_def, ← mixedPartialZW_def]

/-- `ℂ`-scalar homogeneity of `mixedPartialZW`. -/
theorem mixedPartialZW_smul {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (c : ℂ) {p : ℂ × ℂ} (hp : p ∈ U) :
    mixedPartialZW (fun q ↦ c * f q) p = c * mixedPartialZW f p := by
  have hev : (fun q ↦ partialW (fun r ↦ c * f r) q) =ᶠ[𝓝 p]
      fun q ↦ c * partialW f q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [partialW_def, partialW_def,
      fderiv_const_mul (hf.differentiableAt (hU.mem_nhds hq)) c, smul_apply, smul_eq_mul]
  rw [mixedPartialZW_def, hev.fderiv_eq,
    fderiv_const_mul ((differentiableOn_partialW hU hf).differentiableAt (hU.mem_nhds hp)) c,
    smul_apply, smul_eq_mul, ← mixedPartialZW_def]

/-- Symmetry of `mixedPartialZW` under coordinate swap `(z, w) ↦ (w, z)`. -/
theorem mixedPartialZW_swap {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z w : ℂ} (hzw : (z, w) ∈ U) :
    mixedPartialZW (fun q ↦ f (q.2, q.1)) (w, z) = mixedPartialZW f (z, w) := by
  let S : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hS_fderiv : ∀ q : ℂ × ℂ, HasFDerivAt (fun r : ℂ × ℂ ↦ (r.2, r.1)) S q := fun q ↦
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hU_swap : IsOpen {q : ℂ × ℂ | (q.2, q.1) ∈ U} :=
    hU.preimage (continuous_snd.prodMk continuous_fst)
  have hev : (fun q ↦ partialW (fun r ↦ f (r.2, r.1)) q) =ᶠ[𝓝 (w, z)]
      fun q ↦ partialZ f (q.2, q.1) := by
    filter_upwards [hU_swap.mem_nhds hzw] with q hq
    have hfq := (hf.differentiableAt (hU.mem_nhds hq)).hasFDerivAt
    have hcomp := hfq.comp q (hS_fderiv q)
    rw [Function.comp_def] at hcomp
    rw [partialW_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, partialZ_def]
    rfl
  have hz_diff := (differentiableOn_partialZ hU hf).differentiableAt (hU.mem_nhds hzw)
  have hcomp2 := hz_diff.hasFDerivAt.comp (w, z) (hS_fderiv (w, z))
  rw [Function.comp_def] at hcomp2
  rw [mixedPartialZW_def, hev.fderiv_eq, hcomp2.fderiv, ContinuousLinearMap.comp_apply]
  have hS10 : S (1, 0) = ((0, 1) : ℂ × ℂ) := rfl
  rw [hS10, ← mixedPartialZW_eq_comm hU hf hzw]

private lemma mixedPartialZW_comp_inv_snd {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z v : ℂ} (hv : v ≠ 0) (hzv : (z, v⁻¹) ∈ U) :
    mixedPartialZW (fun q ↦ f (q.1, q.2⁻¹)) (z, v) =
      -((v ^ 2)⁻¹) * mixedPartialZW f (z, v⁻¹) := by
  have hs : IsOpen {q : ℂ × ℂ | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hφ_cont : ContinuousOn (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) {q : ℂ × ℂ | q.2 ≠ 0} :=
    continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun _ h ↦ h)
  let V : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.2 ≠ 0} ∩ (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) ⁻¹' U
  have hVo : IsOpen V := hφ_cont.isOpen_inter_preimage hs hU
  have hzvV : (z, v) ∈ V := ⟨hv, hzv⟩
  have hW_slice : ∀ q ∈ V, partialW (fun r ↦ f (r.1, r.2⁻¹)) q =
      -((q.2 ^ 2)⁻¹) * partialW f (q.1, q.2⁻¹) := fun q hq ↦ by
    have hdiff_g : DifferentiableAt ℂ (fun r : ℂ × ℂ ↦ f (r.1, r.2⁻¹)) q := by
      have hφ_diff : DifferentiableAt ℂ (fun r : ℂ × ℂ ↦ (r.1, r.2⁻¹)) q :=
        differentiableAt_fst.prodMk (differentiableAt_snd.inv hq.1)
      change DifferentiableAt ℂ (f ∘ fun r : ℂ × ℂ ↦ (r.1, r.2⁻¹)) q
      exact (hf.differentiableAt (hU.mem_nhds hq.2)).comp q hφ_diff
    rw [partialW_eq_deriv_of_differentiableAt hdiff_g,
      partialW_eq_deriv_of_differentiableAt (hf.differentiableAt (hU.mem_nhds hq.2))]
    have h1 : HasDerivAt (fun w : ℂ ↦ f (q.1, w)) (deriv (fun w : ℂ ↦ f (q.1, w)) q.2⁻¹) q.2⁻¹ := by
      have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (q.1, w)) q.2⁻¹ :=
        (differentiableAt_const q.1).prodMk differentiableAt_id
      have hd : DifferentiableAt ℂ (f ∘ fun w : ℂ ↦ (q.1, w)) q.2⁻¹ :=
        (hf.differentiableAt (hU.mem_nhds hq.2)).comp q.2⁻¹ hlin
      exact hd.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(q.2 ^ 2)⁻¹) q.2 := hasDerivAt_inv hq.1
    have hcomp := h1.comp q.2 h2
    rw [Function.comp_def] at hcomp
    rw [hcomp.deriv, mul_comm]
  have hg_diff_V : DifferentiableOn ℂ (fun r : ℂ × ℂ ↦ f (r.1, r.2⁻¹)) V := fun q hq ↦ by
    change DifferentiableWithinAt ℂ (f ∘ fun r : ℂ × ℂ ↦ (r.1, r.2⁻¹)) V q
    exact ((hf.differentiableAt (hU.mem_nhds hq.2)).comp q
      (differentiableAt_fst.prodMk (differentiableAt_snd.inv hq.1))).differentiableWithinAt
  have hW_diff : DifferentiableAt ℂ (partialW (fun r ↦ f (r.1, r.2⁻¹))) (z, v) :=
    (differentiableOn_partialW hVo hg_diff_V).differentiableAt (hVo.mem_nhds hzvV)
  have hW_f_diff : DifferentiableAt ℂ (partialW f) (z, v⁻¹) :=
    (differentiableOn_partialW hU hf).differentiableAt (hU.mem_nhds hzv)
  have h1 : mixedPartialZW (fun q ↦ f (q.1, q.2⁻¹)) (z, v) =
      deriv (fun x : ℂ ↦ partialW (fun r ↦ f (r.1, r.2⁻¹)) (x, v)) z := by
    rw [mixedPartialZW_def, ← partialZ_def, partialZ_eq_deriv hW_diff]
  have h2 : mixedPartialZW f (z, v⁻¹) = deriv (fun x : ℂ ↦ partialW f (x, v⁻¹)) z := by
    rw [mixedPartialZW_def, ← partialZ_def, partialZ_eq_deriv hW_f_diff]
  have hev_x : (fun x : ℂ ↦ partialW (fun r ↦ f (r.1, r.2⁻¹)) (x, v)) =ᶠ[𝓝 z]
      fun x : ℂ ↦ -((v ^ 2)⁻¹) * partialW f (x, v⁻¹) := by
    have hcont_x : Continuous (fun x : ℂ ↦ (x, v)) := continuous_id.prodMk continuous_const
    filter_upwards [hcont_x.continuousAt.preimage_mem_nhds (hVo.mem_nhds hzvV)] with x hx
    exact hW_slice (x, v) hx
  rw [h1, h2, hev_x.deriv_eq, deriv_const_mul]
  change DifferentiableAt ℂ (partialW f ∘ fun x : ℂ ↦ (x, v⁻¹)) z
  exact hW_f_diff.comp z (differentiableAt_id.prodMk (differentiableAt_const v⁻¹))

/-- **Two-step Cauchy estimate**: if `f` is complex differentiable on `ball p r` (`0 < r`) and
bounded there by `M`, then `‖mixedPartialZW f p‖ ≤ 16 * M / r ^ 2`. -/
theorem norm_mixedPartialZW_le_of_ball {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {r M : ℝ}
    (hf : DifferentiableOn ℂ f (ball p r)) (hr : 0 < r) (hM : ∀ q ∈ ball p r, ‖f q‖ ≤ M) :
    ‖mixedPartialZW f p‖ ≤ 16 * M / r ^ 2 := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hW_diff : DifferentiableOn ℂ (partialW f) (ball p (r / 2)) :=
    (differentiableOn_partialW isOpen_ball hf).mono (ball_subset_ball (half_le_self hr.le))
  have hW_bd : ∀ q ∈ ball p (r / 2), ‖partialW f q‖ ≤ 4 * M / r := fun q hq ↦ by
    have hball : ball q (r / 2) ⊆ ball p r := fun y hy ↦ by
      have h1 : dist y q < r / 2 := mem_ball.mp hy
      have h2 : dist q p < r / 2 := mem_ball.mp hq
      exact mem_ball.mpr (by linarith [dist_triangle y q p])
    have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hf.mono hball) hr2 (fun y hy ↦ hM y (hball hy))
    have hnorm01 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    calc ‖partialW f q‖ = ‖fderiv ℂ f q (0, 1)‖ := by rw [partialW_def]
      _ ≤ ‖fderiv ℂ f q‖ * ‖((0, 1) : ℂ × ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * M / (r / 2)) * 1 := by rw [hnorm01]; gcongr
      _ = 4 * M / r := by field_simp; ring
  have hZ_est := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hW_diff hr2 hW_bd
  have hnorm10 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  calc ‖mixedPartialZW f p‖ = ‖fderiv ℂ (partialW f) p (1, 0)‖ := by rw [mixedPartialZW_def]
    _ ≤ ‖fderiv ℂ (partialW f) p‖ * ‖((1, 0) : ℂ × ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * (4 * M / r) / (r / 2)) * 1 := by rw [hnorm10]; gcongr
    _ = 16 * M / r ^ 2 := by field_simp; ring

/-! ### 2. Chart expressions for $\Delta_{zw}$ and global gluing on $\Omega$ -/

/-- `(0, 0)`-chart expression `4 (1 - zw)² ∂_z ∂_w (F ∘ chart00Fun)` of $\Delta_{zw} F$. -/
def laplaceChart00 (F : OmegaDomain → ℂ) (p : ℂ × ℂ) : ℂ :=
  4 * (1 - p.1 * p.2) ^ 2 * mixedPartialZW (F ∘ chart00Fun) p

/-- `(1, 1)`-chart expression `4 (1 - uv)² ∂_u ∂_v (F ∘ chart11Fun)` of $\Delta_{zw} F$. -/
def laplaceChart11 (F : OmegaDomain → ℂ) (p : ℂ × ℂ) : ℂ :=
  4 * (1 - p.1 * p.2) ^ 2 * mixedPartialZW (F ∘ chart11Fun) p

/-- `(0, 1)`-chart expression `-4 (v - z)² ∂_z ∂_v (F ∘ chart01Fun)` of $\Delta_{zw} F$. -/
def laplaceChart01 (F : OmegaDomain → ℂ) (p : ℂ × ℂ) : ℂ :=
  -4 * (p.2 - p.1) ^ 2 * mixedPartialZW (F ∘ chart01Fun) p

/-- `(1, 0)`-chart expression `-4 (u - w)² ∂_u ∂_w (F ∘ chart10Fun)` of $\Delta_{zw} F$. -/
def laplaceChart10 (F : OmegaDomain → ℂ) (p : ℂ × ℂ) : ℂ :=
  -4 * (p.1 - p.2) ^ 2 * mixedPartialZW (F ∘ chart10Fun) p

theorem laplaceChart00_def (F : OmegaDomain → ℂ) (p : ℂ × ℂ) :
    laplaceChart00 F p = 4 * (1 - p.1 * p.2) ^ 2 * mixedPartialZW (F ∘ chart00Fun) p := by
  rw [laplaceChart00]

theorem laplaceChart11_def (F : OmegaDomain → ℂ) (p : ℂ × ℂ) :
    laplaceChart11 F p = 4 * (1 - p.1 * p.2) ^ 2 * mixedPartialZW (F ∘ chart11Fun) p := by
  rw [laplaceChart11]

theorem laplaceChart01_def (F : OmegaDomain → ℂ) (p : ℂ × ℂ) :
    laplaceChart01 F p = -4 * (p.2 - p.1) ^ 2 * mixedPartialZW (F ∘ chart01Fun) p := by
  rw [laplaceChart01]

theorem laplaceChart10_def (F : OmegaDomain → ℂ) (p : ℂ × ℂ) :
    laplaceChart10 F p = -4 * (p.1 - p.2) ^ 2 * mixedPartialZW (F ∘ chart10Fun) p := by
  rw [laplaceChart10]

private lemma coeProdOmega_eq_coeInvProdOmega {z v : ℂ} (hv : v ≠ 0) (hzv : z ≠ v) :
    coeProdOmega z v⁻¹ (by
      intro hmul
      apply hzv
      calc z = z * (v⁻¹ * v) := by rw [inv_mul_cancel₀ hv, mul_one]
        _ = (z * v⁻¹) * v := by ring
        _ = v := by rw [hmul, one_mul]) = coeInvProdOmega z v hzv := by
  apply OmegaDomain.ext
  rw [val_coeProdOmega, val_coeInvProdOmega, OnePoint.invChart_symm_of_ne_zero hv]

private lemma invChartProdOmega_eq_invCoeProdOmega {u v : ℂ} (hv : v ≠ 0) (huv : u * v ≠ 1) :
    invChartProdOmega u v huv = invCoeProdOmega u v⁻¹ (by
      intro hEq
      apply huv
      calc u * v = v⁻¹ * v := by rw [hEq]
        _ = 1 := inv_mul_cancel₀ hv) := by
  apply OmegaDomain.ext
  rw [val_invChartProdOmega, val_invCoeProdOmega, OnePoint.invChart_symm_of_ne_zero hv]

private lemma laplaceChart01_eq_laplaceChart00 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    {z v : ℂ} (hv : v ≠ 0) (hzv : (z, v) ∈ coeInvOmegaSet) :
    laplaceChart01 F (z, v) = laplaceChart00 F (z, v⁻¹) := by
  have hzv_ne : z ≠ v := mem_coeInvOmegaSet_iff.mp hzv
  have haff : (z, v⁻¹) ∈ affineOmegaSet := by
    rw [mem_affineOmegaSet_iff]
    intro hmul
    apply hzv_ne
    calc z = z * (v⁻¹ * v) := by rw [inv_mul_cancel₀ hv, mul_one]
      _ = (z * v⁻¹) * v := by ring
      _ = v := by rw [hmul, one_mul]
  have hs : IsOpen ({q : ℂ × ℂ | q.2 ≠ 0} ∩ coeInvOmegaSet) :=
    (isOpen_ne.preimage continuous_snd).inter isOpen_coeInvOmegaSet
  have hφ : ContinuousOn (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹))
      ({q : ℂ × ℂ | q.2 ≠ 0} ∩ coeInvOmegaSet) :=
    continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun _ h ↦ h.1)
  have hVo : IsOpen (({q : ℂ × ℂ | q.2 ≠ 0} ∩ coeInvOmegaSet) ∩
      (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) ⁻¹' affineOmegaSet) :=
    hφ.isOpen_inter_preimage hs isOpen_affineOmegaSet
  have hcong : (F ∘ chart01Fun) =ᶠ[𝓝 (z, v)] fun q ↦ (F ∘ chart00Fun) (q.1, q.2⁻¹) := by
    filter_upwards [hVo.mem_nhds ⟨⟨hv, hzv⟩, haff⟩] with q ⟨⟨hq2, hq01⟩, hq00⟩
    simp only [Function.comp_apply, chart01Fun_apply hq01, chart00Fun_apply hq00,
      coeProdOmega_eq_coeInvProdOmega hq2 (mem_coeInvOmegaSet_iff.mp hq01)]
  rw [laplaceChart01, laplaceChart00, mixedPartialZW_congr_of_eventuallyEq hcong,
    mixedPartialZW_comp_inv_snd isOpen_affineOmegaSet hF.differentiableOn_chart00 hv haff]
  have hfac : -4 * (v - z) ^ 2 * -((v ^ 2)⁻¹) = 4 * (1 - z * v⁻¹) ^ 2 := by
    field_simp [hv]
  calc -4 * (v - z) ^ 2 * (-((v ^ 2)⁻¹) * mixedPartialZW (F ∘ chart00Fun) (z, v⁻¹))
      = (-4 * (v - z) ^ 2 * -((v ^ 2)⁻¹)) * mixedPartialZW (F ∘ chart00Fun) (z, v⁻¹) := by ring
    _ = 4 * (1 - z * v⁻¹) ^ 2 * mixedPartialZW (F ∘ chart00Fun) (z, v⁻¹) := by rw [hfac]

private lemma laplaceChart10_eq_laplaceChart01_swap {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) {u w : ℂ} (huw : (u, w) ∈ coeInvOmegaSet) :
    laplaceChart10 F (u, w) = laplaceChart01 (F ∘ omegaSwap) (w, u) := by
  have h01 : (w, u) ∈ coeInvOmegaSet :=
    mem_coeInvOmegaSet_iff.mpr (mem_coeInvOmegaSet_iff.mp huw).symm
  have hev : (F ∘ chart10Fun) =ᶠ[𝓝 (u, w)] fun q ↦ ((F ∘ omegaSwap) ∘ chart01Fun) (q.2, q.1) := by
    filter_upwards [isOpen_coeInvOmegaSet.mem_nhds huw] with q hq
    have hqs : (q.2, q.1) ∈ coeInvOmegaSet :=
      mem_coeInvOmegaSet_iff.mpr (mem_coeInvOmegaSet_iff.mp hq).symm
    simp only [Function.comp_apply, chart10Fun_apply hq, chart01Fun_apply hqs]
    exact congrArg F (OmegaDomain.ext (by
      rw [val_invCoeProdOmega, omegaSwap_apply, fst_coeInvProdOmega, snd_coeInvProdOmega]))
  rw [laplaceChart10, laplaceChart01, mixedPartialZW_congr_of_eventuallyEq hev,
    mixedPartialZW_swap isOpen_coeInvOmegaSet hF.comp_omegaSwap.differentiableOn_chart01 h01]

private lemma laplaceChart11_eq_laplaceChart10 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    {u v : ℂ} (hv : v ≠ 0) (huv : (u, v) ∈ affineOmegaSet) :
    laplaceChart11 F (u, v) = laplaceChart10 F (u, v⁻¹) := by
  have huv_ne : u * v ≠ 1 := mem_affineOmegaSet_iff.mp huv
  have h10 : (u, v⁻¹) ∈ coeInvOmegaSet := by
    rw [mem_coeInvOmegaSet_iff]
    intro hEq
    dsimp only at hEq
    apply huv_ne
    calc u * v = v⁻¹ * v := by rw [hEq]
      _ = 1 := inv_mul_cancel₀ hv
  have hs : IsOpen ({q : ℂ × ℂ | q.2 ≠ 0} ∩ affineOmegaSet) :=
    (isOpen_ne.preimage continuous_snd).inter isOpen_affineOmegaSet
  have hφ : ContinuousOn (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹))
      ({q : ℂ × ℂ | q.2 ≠ 0} ∩ affineOmegaSet) :=
    continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun _ h ↦ h.1)
  have hVo : IsOpen (({q : ℂ × ℂ | q.2 ≠ 0} ∩ affineOmegaSet) ∩
      (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) ⁻¹' coeInvOmegaSet) :=
    hφ.isOpen_inter_preimage hs isOpen_coeInvOmegaSet
  have hev : (F ∘ chart11Fun) =ᶠ[𝓝 (u, v)] fun q ↦ (F ∘ chart10Fun) (q.1, q.2⁻¹) := by
    filter_upwards [hVo.mem_nhds ⟨⟨hv, huv⟩, h10⟩] with q ⟨⟨hq2, hq11⟩, hq10⟩
    simp only [Function.comp_apply, chart11Fun_apply hq11, chart10Fun_apply hq10,
      invChartProdOmega_eq_invCoeProdOmega hq2 (mem_affineOmegaSet_iff.mp hq11)]
  rw [laplaceChart11, laplaceChart10, mixedPartialZW_congr_of_eventuallyEq hev,
    mixedPartialZW_comp_inv_snd isOpen_coeInvOmegaSet hF.differentiableOn_chart10 hv h10]
  have hfac : 4 * (1 - u * v) ^ 2 * -((v ^ 2)⁻¹) = -4 * (u - v⁻¹) ^ 2 := by
    field_simp [hv]
    ring
  calc 4 * (1 - u * v) ^ 2 * (-((v ^ 2)⁻¹) * mixedPartialZW (F ∘ chart10Fun) (u, v⁻¹))
      = (4 * (1 - u * v) ^ 2 * -((v ^ 2)⁻¹)) * mixedPartialZW (F ∘ chart10Fun) (u, v⁻¹) := by ring
    _ = -4 * (u - v⁻¹) ^ 2 * mixedPartialZW (F ∘ chart10Fun) (u, v⁻¹) := by rw [hfac]

private lemma continuousOn_laplaceChart11 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    ContinuousOn (laplaceChart11 F) affineOmegaSet :=
  ((continuousOn_const.mul
    ((continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd)).pow 2)).mul
    (differentiableOn_mixedPartialZW
      isOpen_affineOmegaSet hF.differentiableOn_chart11).continuousOn)

private lemma continuousOn_laplaceChart01 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    ContinuousOn (laplaceChart01 F) coeInvOmegaSet :=
  ((continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).pow 2)).mul
    (differentiableOn_mixedPartialZW
      isOpen_coeInvOmegaSet hF.differentiableOn_chart01).continuousOn)

private lemma fst_invChartProdOmega (u v : ℂ) (huv : u * v ≠ 1) :
    (invChartProdOmega u v huv).fst = OnePoint.invChart.symm u :=
  congrArg Prod.fst (val_invChartProdOmega u v huv)

private lemma snd_invChartProdOmega (u v : ℂ) (huv : u * v ≠ 1) :
    (invChartProdOmega u v huv).snd = OnePoint.invChart.symm v :=
  congrArg Prod.snd (val_invChartProdOmega u v huv)

/-- Explicit global evaluation of $\Delta_{zw} F$ on `OmegaDomain` (defined piecewise across the
four canonical charts, which glue seamlessly for every holomorphic `F`). -/
def laplaceOmegaFun (F : OmegaDomain → ℂ) (p : OmegaDomain) : ℂ :=
  by
    classical
    exact if p.fst = (∞ : OnePoint ℂ) then
      if p.snd = (∞ : OnePoint ℂ) then
        laplaceChart11 F (OnePoint.invChart p.fst, OnePoint.invChart p.snd)
      else
        laplaceChart10 F (OnePoint.invChart p.fst, OnePoint.affineChart p.snd)
    else
      if p.snd = (∞ : OnePoint ℂ) then
        laplaceChart01 F (OnePoint.affineChart p.fst, OnePoint.invChart p.snd)
      else
        laplaceChart00 F (OnePoint.affineChart p.fst, OnePoint.affineChart p.snd)

private lemma laplaceOmegaFun_eq_chart00_at {F : OmegaDomain → ℂ} {p : OmegaDomain}
    (hp1 : p.fst ≠ (∞ : OnePoint ℂ)) (hp2 : p.snd ≠ (∞ : OnePoint ℂ)) :
    laplaceOmegaFun F p =
      laplaceChart00 F (OnePoint.affineChart p.fst, OnePoint.affineChart p.snd) := by
  simp [laplaceOmegaFun, hp1, hp2]

private lemma laplaceOmegaFun_eq_chart01_at {F : OmegaDomain → ℂ} {p : OmegaDomain}
    (hp1 : p.fst ≠ (∞ : OnePoint ℂ)) (hp2 : p.snd = (∞ : OnePoint ℂ)) :
    laplaceOmegaFun F p =
      laplaceChart01 F (OnePoint.affineChart p.fst, OnePoint.invChart p.snd) := by
  simp [laplaceOmegaFun, hp1, hp2]

private lemma laplaceOmegaFun_eq_chart10_at {F : OmegaDomain → ℂ} {p : OmegaDomain}
    (hp1 : p.fst = (∞ : OnePoint ℂ)) (hp2 : p.snd ≠ (∞ : OnePoint ℂ)) :
    laplaceOmegaFun F p =
      laplaceChart10 F (OnePoint.invChart p.fst, OnePoint.affineChart p.snd) := by
  simp [laplaceOmegaFun, hp1, hp2]

private lemma laplaceOmegaFun_eq_chart11_at {F : OmegaDomain → ℂ} {p : OmegaDomain}
    (hp1 : p.fst = (∞ : OnePoint ℂ)) (hp2 : p.snd = (∞ : OnePoint ℂ)) :
    laplaceOmegaFun F p =
      laplaceChart11 F (OnePoint.invChart p.fst, OnePoint.invChart p.snd) := by
  simp [laplaceOmegaFun, hp1, hp2]

private lemma eq_of_tendsto_approx_seq {f g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (p : ℂ × ℂ) (hp : p ∈ U)
    (heq : ∀ q ∈ U, q.1 ≠ 0 → q.2 ≠ 0 → f q = g q) : f p = g p := by
  let δ : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have ht : Tendsto δ atTop (𝓝 (0 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      Tendsto.inv_tendsto_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [δ, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hr
  let s : ℕ → ℂ × ℂ := fun n ↦ (p.1 + δ n, p.2 + δ n)
  have h1 : Tendsto (fun n ↦ p.1 + δ n) atTop (𝓝 p.1) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  have h2 : Tendsto (fun n ↦ p.2 + δ n) atTop (𝓝 p.2) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  have hts : Tendsto s atTop (𝓝 p) := h1.prodMk_nhds h2
  have hne (z : ℂ) (hz_t : Tendsto (fun n ↦ z + δ n) atTop (𝓝 z)) :
      ∀ᶠ n : ℕ in atTop, z + δ n ≠ 0 := by
    by_cases hz : z = 0
    · subst hz
      refine Filter.Eventually.of_forall fun n ↦ ?_
      rw [zero_add]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    · exact hz_t.eventually (isOpen_ne.mem_nhds hz)
  have hmem : ∀ᶠ n in atTop, s n ∈ U := hts.eventually (hU.mem_nhds hp)
  have hev : (fun n ↦ f (s n)) =ᶠ[atTop] fun n ↦ g (s n) := by
    filter_upwards [hmem, hne p.1 h1, hne p.2 h2] with n hn1 hn2 hn3
    exact heq (s n) hn1 hn2 hn3
  have hf_t := (hf.continuousAt (hU.mem_nhds hp)).tendsto.comp hts
  have hg_t := (hg.continuousAt (hU.mem_nhds hp)).tendsto.comp hts
  exact tendsto_nhds_unique (hf_t.congr' hev) hg_t

/-- On `affineOmegaSet`, `laplaceOmegaFun F (chart00Fun p) = laplaceChart00 F p`. -/
theorem laplaceOmegaFun_chart00 {F : OmegaDomain → ℂ} (_hF : IsHolomorphicOmega F)
    {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    laplaceOmegaFun F (chart00Fun p) = laplaceChart00 F p := by
  have hp_coe : chart00Fun p = coeProdOmega p.1 p.2 (mem_affineOmegaSet_iff.mp hp) :=
    chart00Fun_apply hp
  have h1 : (chart00Fun p).fst ≠ (∞ : OnePoint ℂ) := by
    rw [hp_coe, fst_coeProdOmega]; exact OnePoint.coe_ne_infty _
  have h2 : (chart00Fun p).snd ≠ (∞ : OnePoint ℂ) := by
    rw [hp_coe, snd_coeProdOmega]; exact OnePoint.coe_ne_infty _
  rw [laplaceOmegaFun_eq_chart00_at h1 h2, hp_coe, fst_coeProdOmega, snd_coeProdOmega]
  simp [OnePoint.affineChart_coe]

/-- On `coeInvOmegaSet`, `laplaceOmegaFun F (chart01Fun p) = laplaceChart01 F p`. -/
theorem laplaceOmegaFun_chart01 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    laplaceOmegaFun F (chart01Fun p) = laplaceChart01 F p := by
  rcases p with ⟨z, v⟩
  have hzv_ne : z ≠ v := mem_coeInvOmegaSet_iff.mp hp
  by_cases hv : v = 0
  · subst hv
    have hp_coe : chart01Fun (z, 0) = coeInvProdOmega z 0 hzv_ne := chart01Fun_apply hp
    have h1 : (chart01Fun (z, 0)).fst ≠ (∞ : OnePoint ℂ) := by
      rw [hp_coe, fst_coeInvProdOmega]; exact OnePoint.coe_ne_infty _
    have h2 : (chart01Fun (z, 0)).snd = (∞ : OnePoint ℂ) := by
      rw [hp_coe, snd_coeInvProdOmega, OnePoint.invChart_symm_zero]
    rw [laplaceOmegaFun_eq_chart01_at h1 h2, hp_coe, fst_coeInvProdOmega, snd_coeInvProdOmega,
      OnePoint.affineChart_coe, OnePoint.invChart_symm_zero, OnePoint.invChart_infty]
  · have hp_coe : chart01Fun (z, v) = coeInvProdOmega z v hzv_ne := chart01Fun_apply hp
    have hsnd : (chart01Fun (z, v)).snd = ((v⁻¹ : ℂ) : OnePoint ℂ) := by
      rw [hp_coe, snd_coeInvProdOmega, OnePoint.invChart_symm_of_ne_zero hv]
    have h1 : (chart01Fun (z, v)).fst ≠ (∞ : OnePoint ℂ) := by
      rw [hp_coe, fst_coeInvProdOmega]; exact OnePoint.coe_ne_infty _
    have h2 : (chart01Fun (z, v)).snd ≠ (∞ : OnePoint ℂ) := by
      rw [hsnd]; exact OnePoint.coe_ne_infty _
    rw [laplaceOmegaFun_eq_chart00_at h1 h2, hsnd, hp_coe, fst_coeInvProdOmega,
      OnePoint.affineChart_coe, OnePoint.affineChart_coe]
    exact (laplaceChart01_eq_laplaceChart00 hF hv hp).symm

/-- On `coeInvOmegaSet`, `laplaceOmegaFun F (chart10Fun p) = laplaceChart10 F p`. -/
theorem laplaceOmegaFun_chart10 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    laplaceOmegaFun F (chart10Fun p) = laplaceChart10 F p := by
  rcases p with ⟨u, w⟩
  have huw_ne : u ≠ w := mem_coeInvOmegaSet_iff.mp hp
  by_cases hu : u = 0
  · subst hu
    have hp_coe : chart10Fun (0, w) = invCoeProdOmega 0 w huw_ne := chart10Fun_apply hp
    have h1 : (chart10Fun (0, w)).fst = (∞ : OnePoint ℂ) := by
      rw [hp_coe, fst_invCoeProdOmega, OnePoint.invChart_symm_zero]
    have h2 : (chart10Fun (0, w)).snd ≠ (∞ : OnePoint ℂ) := by
      rw [hp_coe, snd_invCoeProdOmega]; exact OnePoint.coe_ne_infty _
    rw [laplaceOmegaFun_eq_chart10_at h1 h2, hp_coe, fst_invCoeProdOmega, snd_invCoeProdOmega,
      OnePoint.invChart_symm_zero, OnePoint.invChart_infty, OnePoint.affineChart_coe]
  · have hp_coe : chart10Fun (u, w) = invCoeProdOmega u w huw_ne := chart10Fun_apply hp
    have hfst : (chart10Fun (u, w)).fst = ((u⁻¹ : ℂ) : OnePoint ℂ) := by
      rw [hp_coe, fst_invCoeProdOmega, OnePoint.invChart_symm_of_ne_zero hu]
    have h1 : (chart10Fun (u, w)).fst ≠ (∞ : OnePoint ℂ) := by
      rw [hfst]; exact OnePoint.coe_ne_infty _
    have h2 : (chart10Fun (u, w)).snd ≠ (∞ : OnePoint ℂ) := by
      rw [hp_coe, snd_invCoeProdOmega]; exact OnePoint.coe_ne_infty _
    rw [laplaceOmegaFun_eq_chart00_at h1 h2, hfst, hp_coe, snd_invCoeProdOmega,
      OnePoint.affineChart_coe, OnePoint.affineChart_coe]
    have h01s : (w, u) ∈ coeInvOmegaSet := mem_coeInvOmegaSet_iff.mpr huw_ne.symm
    have h01_00 := laplaceChart01_eq_laplaceChart00 hF.comp_omegaSwap hu h01s
    rw [← laplaceChart10_eq_laplaceChart01_swap hF hp] at h01_00
    have hw_aff : (w, u⁻¹) ∈ affineOmegaSet := by
      rw [mem_affineOmegaSet_iff]
      intro hmul; apply huw_ne
      calc u = u * (u⁻¹ * w) := by rw [mul_comm u⁻¹ w, hmul, mul_one]
        _ = w := by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    have hchart : ((F ∘ omegaSwap) ∘ chart00Fun) =ᶠ[𝓝 (w, u⁻¹)]
        fun q ↦ (F ∘ chart00Fun) (q.2, q.1) := by
      have hSo : IsOpen {q : ℂ × ℂ | (q.2, q.1) ∈ affineOmegaSet} :=
        isOpen_affineOmegaSet.preimage (continuous_snd.prodMk continuous_fst)
      filter_upwards [(isOpen_affineOmegaSet.inter hSo).mem_nhds ⟨hw_aff, by
        simpa [mul_comm] using hw_aff⟩] with q ⟨hq1, hq2⟩
      simp only [Function.comp_apply, chart00Fun_apply hq1, chart00Fun_apply hq2]
      exact congrArg F (OmegaDomain.ext (by
        rw [omegaSwap_apply, fst_coeProdOmega, snd_coeProdOmega, val_coeProdOmega]))
    rw [h01_00, laplaceChart00, laplaceChart00,
      mixedPartialZW_congr_of_eventuallyEq hchart,
      mixedPartialZW_swap isOpen_affineOmegaSet hF.differentiableOn_chart00 (by
        simpa [mem_affineOmegaSet_iff, mul_comm] using hw_aff)]
    ring

private lemma laplaceOmegaFun_chart11_of_snd_ne_zero {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) {u v : ℂ} (hv : v ≠ 0) (hp : (u, v) ∈ affineOmegaSet) :
    laplaceOmegaFun F (chart11Fun (u, v)) = laplaceChart11 F (u, v) := by
  have huv_ne : u * v ≠ 1 := mem_affineOmegaSet_iff.mp hp
  have hp_coe : chart11Fun (u, v) = invChartProdOmega u v huv_ne := chart11Fun_apply hp
  have hu_10 : (u, v⁻¹) ∈ coeInvOmegaSet := by
    rw [mem_coeInvOmegaSet_iff]; intro hEq; dsimp only at hEq; apply huv_ne
    calc u * v = v⁻¹ * v := by rw [hEq]
      _ = 1 := inv_mul_cancel₀ hv
  have hp10 : chart11Fun (u, v) = chart10Fun (u, v⁻¹) := by
    rw [hp_coe, chart10Fun_apply hu_10]
    exact invChartProdOmega_eq_invCoeProdOmega hv huv_ne
  rw [hp10, laplaceOmegaFun_chart10 hF hu_10]
  exact (laplaceChart11_eq_laplaceChart10 hF hv hp).symm

/-- On `affineOmegaSet`, `laplaceOmegaFun F (chart11Fun p) = laplaceChart11 F p`. -/
theorem laplaceOmegaFun_chart11 {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    laplaceOmegaFun F (chart11Fun p) = laplaceChart11 F p := by
  rcases p with ⟨u, v⟩
  have huv_ne : u * v ≠ 1 := mem_affineOmegaSet_iff.mp hp
  by_cases hv : v = 0
  · subst hv
    by_cases hu : u = 0
    · subst hu
      have hp_coe : chart11Fun (0, 0) = invChartProdOmega 0 0 (by simp) := chart11Fun_apply hp
      have h1 : (chart11Fun (0, 0)).fst = (∞ : OnePoint ℂ) := by
        rw [hp_coe, fst_invChartProdOmega, OnePoint.invChart_symm_zero]
      have h2 : (chart11Fun (0, 0)).snd = (∞ : OnePoint ℂ) := by
        rw [hp_coe, snd_invChartProdOmega, OnePoint.invChart_symm_zero]
      rw [laplaceOmegaFun_eq_chart11_at h1 h2, hp_coe, fst_invChartProdOmega,
        snd_invChartProdOmega, OnePoint.invChart_symm_zero, OnePoint.invChart_infty]
    · have hp_coe : chart11Fun (u, 0) = invChartProdOmega u 0 huv_ne := chart11Fun_apply hp
      have hfst : (chart11Fun (u, 0)).fst = ((u⁻¹ : ℂ) : OnePoint ℂ) := by
        rw [hp_coe, fst_invChartProdOmega, OnePoint.invChart_symm_of_ne_zero hu]
      have hsnd : (chart11Fun (u, 0)).snd = (∞ : OnePoint ℂ) := by
        rw [hp_coe, snd_invChartProdOmega, OnePoint.invChart_symm_zero]
      have h1 : (chart11Fun (u, 0)).fst ≠ (∞ : OnePoint ℂ) := by
        rw [hfst]; exact OnePoint.coe_ne_infty _
      rw [laplaceOmegaFun_eq_chart01_at h1 hsnd, hfst, hsnd, OnePoint.affineChart_coe,
        OnePoint.invChart_infty]
      let U : Set (ℂ × ℂ) := affineOmegaSet ∩ {q : ℂ × ℂ | q.1 ≠ 0}
      have hUo : IsOpen U := isOpen_affineOmegaSet.inter (isOpen_ne.preimage continuous_fst)
      have hcontL : ContinuousOn (fun q : ℂ × ℂ ↦ laplaceChart01 F (q.1⁻¹, q.2)) U := by
        have hmap : ContinuousOn (fun q : ℂ × ℂ ↦ (q.1⁻¹, q.2)) U :=
          (continuousOn_fst.inv₀ fun q (hq : q ∈ U) ↦ hq.2).prodMk continuousOn_snd
        refine (continuousOn_laplaceChart01 hF).comp hmap fun q hq ↦ ?_
        rw [mem_coeInvOmegaSet_iff]
        intro hEq
        dsimp only at hEq
        apply mem_affineOmegaSet_iff.mp hq.1
        calc q.1 * q.2 = q.1 * q.1⁻¹ := by rw [← hEq]
          _ = 1 := mul_inv_cancel₀ hq.2
      refine eq_of_tendsto_approx_seq hUo hcontL
        ((continuousOn_laplaceChart11 hF).mono inter_subset_left) (u, 0) ⟨hp, hu⟩
        fun q hq hq1 hq2 ↦ ?_
      have hq01 : (q.1⁻¹, q.2) ∈ coeInvOmegaSet := by
        rw [mem_coeInvOmegaSet_iff]
        intro hEq
        dsimp only at hEq
        apply mem_affineOmegaSet_iff.mp hq.1
        calc q.1 * q.2 = q.1 * q.1⁻¹ := by rw [← hEq]
          _ = 1 := mul_inv_cancel₀ hq1
      have hpt : chart11Fun q = chart01Fun (q.1⁻¹, q.2) := by
        rw [chart11Fun_apply hq.1, chart01Fun_apply hq01]
        apply OmegaDomain.ext
        rw [val_invChartProdOmega, val_coeInvProdOmega, OnePoint.invChart_symm_of_ne_zero hq1]
      rw [← laplaceOmegaFun_chart01 hF hq01, ← hpt]
      exact laplaceOmegaFun_chart11_of_snd_ne_zero hF hq2 hq.1
  · exact laplaceOmegaFun_chart11_of_snd_ne_zero hF hv hp

/-! ### 3. Holomorphicity and Fr\'echet continuity of `laplaceOmega` -/

/-- For every holomorphic function `F` on `OmegaDomain`, `laplaceOmegaFun F` is holomorphic on
`OmegaDomain`. -/
theorem IsHolomorphicOmega.laplaceOmegaFun {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    IsHolomorphicOmega (laplaceOmegaFun F) := by
  rw [isHolomorphicOmega_iff_charts]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : DifferentiableOn ℂ (laplaceChart00 F) affineOmegaSet :=
      ((differentiableOn_const 4).mul
        (((differentiableOn_const 1).sub
          (differentiable_fst.differentiableOn.mul
            differentiable_snd.differentiableOn)).pow 2)).mul
        (differentiableOn_mixedPartialZW isOpen_affineOmegaSet hF.differentiableOn_chart00)
    exact hdiff.congr fun p hp ↦ (laplaceOmegaFun_chart00 hF hp)
  · have hdiff : DifferentiableOn ℂ (laplaceChart11 F) affineOmegaSet :=
      ((differentiableOn_const 4).mul
        (((differentiableOn_const 1).sub
          (differentiable_fst.differentiableOn.mul
            differentiable_snd.differentiableOn)).pow 2)).mul
        (differentiableOn_mixedPartialZW isOpen_affineOmegaSet hF.differentiableOn_chart11)
    exact hdiff.congr fun p hp ↦ (laplaceOmegaFun_chart11 hF hp)
  · have hdiff : DifferentiableOn ℂ (laplaceChart01 F) coeInvOmegaSet :=
      ((differentiableOn_const (-4)).mul
        ((differentiable_snd.differentiableOn.sub
          differentiable_fst.differentiableOn).pow 2)).mul
        (differentiableOn_mixedPartialZW isOpen_coeInvOmegaSet hF.differentiableOn_chart01)
    exact hdiff.congr fun p hp ↦ (laplaceOmegaFun_chart01 hF hp)
  · have hdiff : DifferentiableOn ℂ (laplaceChart10 F) coeInvOmegaSet :=
      ((differentiableOn_const (-4)).mul
        ((differentiable_fst.differentiableOn.sub
          differentiable_snd.differentiableOn).pow 2)).mul
        (differentiableOn_mixedPartialZW isOpen_coeInvOmegaSet hF.differentiableOn_chart10)
    exact hdiff.congr fun p hp ↦ (laplaceOmegaFun_chart10 hF hp)

private def laplaceOmegaLinear : holomorphicFunctionsOmega →ₗ[ℂ] holomorphicFunctionsOmega where
  toFun F := mkHolomorphicOmega (mem_holomorphicFunctionsOmega_iff.mp F.2).laplaceOmegaFun
  map_add' F G := by
    refine sub_eq_zero.mp (eq_zero_of_eqOn_affine _ fun z w hzw ↦ ?_)
    have haff : (z, w) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hzw
    have hpt : coeProdOmega z w hzw = chart00Fun (z, w) := (chart00Fun_apply haff).symm
    have hFG : IsHolomorphicOmega ((F + G : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) :=
      mem_holomorphicFunctionsOmega_iff.mp (F + G).2
    have hF : IsHolomorphicOmega (F : C(OmegaDomain, ℂ)) := mem_holomorphicFunctionsOmega_iff.mp F.2
    have hG : IsHolomorphicOmega (G : C(OmegaDomain, ℂ)) := mem_holomorphicFunctionsOmega_iff.mp G.2
    have hlhs : (((mkHolomorphicOmega hFG.laplaceOmegaFun -
        (mkHolomorphicOmega hF.laplaceOmegaFun + mkHolomorphicOmega hG.laplaceOmegaFun) :
        holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      laplaceOmegaFun ((F + G : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
        (coeProdOmega z w hzw) -
      (laplaceOmegaFun (F : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw) +
        laplaceOmegaFun (G : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) := by
      rw [Subalgebra.coe_sub,
        Subalgebra.coe_add _ (mkHolomorphicOmega hF.laplaceOmegaFun)
          (mkHolomorphicOmega hG.laplaceOmegaFun),
        ContinuousMap.sub_apply, ContinuousMap.add_apply,
        coe_mkHolomorphicOmega, coe_mkHolomorphicOmega, coe_mkHolomorphicOmega]
    rw [hlhs, hpt, laplaceOmegaFun_chart00 hFG haff, laplaceOmegaFun_chart00 hF haff,
      laplaceOmegaFun_chart00 hG haff, laplaceChart00, laplaceChart00, laplaceChart00]
    have hsum : (⇑((F + G : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) ∘ chart00Fun) =
        fun q ↦ ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) q +
          ((G : C(OmegaDomain, ℂ)) ∘ chart00Fun) q := rfl
    rw [hsum, mixedPartialZW_add isOpen_affineOmegaSet hF.differentiableOn_chart00
      hG.differentiableOn_chart00 haff]
    ring
  map_smul' c F := by
    refine sub_eq_zero.mp (eq_zero_of_eqOn_affine _ fun z w hzw ↦ ?_)
    have haff : (z, w) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hzw
    have hpt : coeProdOmega z w hzw = chart00Fun (z, w) := (chart00Fun_apply haff).symm
    have hcF : IsHolomorphicOmega ((c • F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) :=
      mem_holomorphicFunctionsOmega_iff.mp (c • F).2
    have hF : IsHolomorphicOmega (F : C(OmegaDomain, ℂ)) := mem_holomorphicFunctionsOmega_iff.mp F.2
    have hlhs : (((mkHolomorphicOmega hcF.laplaceOmegaFun -
        (RingHom.id ℂ c) • mkHolomorphicOmega hF.laplaceOmegaFun :
        holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw)) =
      laplaceOmegaFun ((c • F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
        (coeProdOmega z w hzw) -
      c * laplaceOmegaFun (F : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw) := by
      rw [RingHom.id_apply, Subalgebra.coe_sub,
        SetLike.val_smul _ c (mkHolomorphicOmega hF.laplaceOmegaFun),
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        coe_mkHolomorphicOmega, coe_mkHolomorphicOmega]
    rw [hlhs, hpt, laplaceOmegaFun_chart00 hcF haff, laplaceOmegaFun_chart00 hF haff,
      laplaceChart00, laplaceChart00]
    have hsm : (⇑((c • F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) ∘ chart00Fun) =
        fun q ↦ c * ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) q := rfl
    rw [hsm, mixedPartialZW_smul isOpen_affineOmegaSet hF.differentiableOn_chart00 c haff]
    ring

private lemma exists_local_laplace_bound_of_chart {p : OmegaDomain}
    {U : Set (ℂ × ℂ)} {W' : Set OmegaDomain} {c : ℂ × ℂ → OmegaDomain}
    {chartInv : OmegaDomain → ℂ × ℂ} (hU : IsOpen U) (hc : ContinuousOn c U)
    (hcdiff : ∀ F : holomorphicFunctionsOmega, DifferentiableOn ℂ ((F : C(OmegaDomain, ℂ)) ∘ c) U)
    (hW' : IsOpen W') (hpW' : p ∈ W') (hcont_inv : ContinuousOn chartInv W')
    (hinv_mem : ∀ q ∈ W', chartInv q ∈ U) (hleft : ∀ q ∈ W', c (chartInv q) = q)
    (hcoeff : ∀ (F : holomorphicFunctionsOmega) (y : ℂ × ℂ), y ∈ U →
      ‖laplaceOmegaFun (F : C(OmegaDomain, ℂ)) (c y)‖ ≤
        (4 * (1 + ‖y.1‖ * ‖y.2‖) ^ 2 + 4 * (‖y.1‖ + ‖y.2‖) ^ 2) *
          ‖mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ c) y‖) :
    ∃ V : Set OmegaDomain, IsOpen V ∧ p ∈ V ∧
      ∃ (K' : Set OmegaDomain) (C : ℝ), IsCompact K' ∧ 0 ≤ C ∧
        ∀ (F : holomorphicFunctionsOmega) (M : ℝ),
          (∀ y ∈ K', ‖(F : C(OmegaDomain, ℂ)) y‖ ≤ M) →
          ∀ q ∈ V, ‖laplaceOmegaFun (F : C(OmegaDomain, ℂ)) q‖ ≤ C * M := by
  let x₀ := chartInv p
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ (hinv_mem p hpW')
  have hcbU : closedBall x₀ (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  let V : Set OmegaDomain := W' ∩ chartInv ⁻¹' ball x₀ (r / 4)
  have hVo : IsOpen V := hcont_inv.isOpen_inter_preimage hW' isOpen_ball
  have hpV : p ∈ V := ⟨hpW', mem_ball_self (by positivity)⟩
  let K' : Set OmegaDomain := c '' closedBall x₀ (r / 2)
  have hK' : IsCompact K' := (isCompact_closedBall x₀ (r / 2)).image_of_continuousOn (hc.mono hcbU)
  let R : ℝ := ‖x₀‖ + r / 2
  let C₀ : ℝ := 4 * (1 + R ^ 2) ^ 2 + 4 * (2 * R) ^ 2
  let C : ℝ := C₀ * (16 / (r / 4) ^ 2)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨V, hVo, hpV, K', C, hK', hC0, fun F M hM q hq ↦ ?_⟩
  let y := chartInv q
  have hy_ball : y ∈ ball x₀ (r / 4) := hq.2
  have hyU : y ∈ U := hinv_mem q hq.1
  have hball_sub : ball y (r / 4) ⊆ closedBall x₀ (r / 2) := fun z hz ↦ by
    have h1 : dist z y < r / 4 := mem_ball.mp hz
    have h2 : dist y x₀ < r / 4 := mem_ball.mp hy_ball
    exact mem_closedBall.mpr (by linarith [dist_triangle z y x₀])
  have hdiff_ball : DifferentiableOn ℂ ((F : C(OmegaDomain, ℂ)) ∘ c) (ball y (r / 4)) :=
    (hcdiff F).mono (hball_sub.trans hcbU)
  have hF_ball : ∀ z ∈ ball y (r / 4), ‖((F : C(OmegaDomain, ℂ)) ∘ c) z‖ ≤ M :=
    fun z hz ↦ hM (c z) ⟨z, hball_sub hz, rfl⟩
  have hmix := norm_mixedPartialZW_le_of_ball hdiff_ball (by positivity) hF_ball
  have hy_norm : ‖y‖ ≤ R := by
    have hd : dist y x₀ < r / 4 := mem_ball.mp hy_ball
    have htri : ‖y‖ ≤ ‖x₀‖ + dist y x₀ := by
      simpa only [dist_eq_norm] using norm_le_insert' y x₀
    dsimp only [R]
    linarith
  have hy1 : ‖y.1‖ ≤ R := (norm_fst_le y).trans hy_norm
  have hy2 : ‖y.2‖ ≤ R := (norm_snd_le y).trans hy_norm
  have hR0 : 0 ≤ R := by positivity
  have hfac_le : 4 * (1 + ‖y.1‖ * ‖y.2‖) ^ 2 + 4 * (‖y.1‖ + ‖y.2‖) ^ 2 ≤ C₀ := by
    have hm : ‖y.1‖ * ‖y.2‖ ≤ R ^ 2 := by nlinarith [norm_nonneg y.1, norm_nonneg y.2]
    have ha : ‖y.1‖ + ‖y.2‖ ≤ 2 * R := by linarith
    dsimp only [C₀]
    gcongr
  have hq_eq : c y = q := hleft q hq.1
  rw [← hq_eq]
  calc ‖laplaceOmegaFun (F : C(OmegaDomain, ℂ)) (c y)‖
      ≤ (4 * (1 + ‖y.1‖ * ‖y.2‖) ^ 2 + 4 * (‖y.1‖ + ‖y.2‖) ^ 2) *
          ‖mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ c) y‖ := hcoeff F y hyU
    _ ≤ C₀ * (16 * M / (r / 4) ^ 2) := by gcongr
    _ = C * M := by dsimp only [C]; ring

private lemma coe_affineChart_local {x : OnePoint ℂ} (hx : x ≠ (∞ : OnePoint ℂ)) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  rw [← OnePoint.affineChart_symm_apply]
  exact OnePoint.affineChart.left_inv (by rw [OnePoint.affineChart_source]; exact hx)

private lemma invChart_symm_local {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    OnePoint.invChart.symm (OnePoint.invChart x) = x :=
  OnePoint.invChart.left_inv (by rw [OnePoint.invChart_source]; exact hx)

private lemma norm_four_one_sub_mul_sq_le (y : ℂ × ℂ) :
    ‖(4 : ℂ) * (1 - y.1 * y.2) ^ 2‖ ≤
      4 * (1 + ‖y.1‖ * ‖y.2‖) ^ 2 + 4 * (‖y.1‖ + ‖y.2‖) ^ 2 := by
  rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hsub : ‖(1 : ℂ) - y.1 * y.2‖ ≤ 1 + ‖y.1‖ * ‖y.2‖ := by
    calc ‖(1 : ℂ) - y.1 * y.2‖ ≤ ‖(1 : ℂ)‖ + ‖y.1 * y.2‖ := norm_sub_le _ _
      _ = 1 + ‖y.1‖ * ‖y.2‖ := by rw [norm_one, norm_mul]
  have h1 : 4 * ‖(1 : ℂ) - y.1 * y.2‖ ^ 2 ≤ 4 * (1 + ‖y.1‖ * ‖y.2‖) ^ 2 := by gcongr
  linarith [sq_nonneg (‖y.1‖ + ‖y.2‖)]

private lemma norm_neg_four_sub_sq_le (a b : ℂ) :
    ‖(-4 : ℂ) * (a - b) ^ 2‖ ≤
      4 * (1 + ‖a‖ * ‖b‖) ^ 2 + 4 * (‖a‖ + ‖b‖) ^ 2 := by
  rw [norm_mul, norm_pow, show ‖(-4 : ℂ)‖ = 4 by norm_num]
  have hsub : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h1 : 4 * ‖a - b‖ ^ 2 ≤ 4 * (‖a‖ + ‖b‖) ^ 2 := by gcongr
  linarith [sq_nonneg (1 + ‖a‖ * ‖b‖)]

private lemma exists_local_laplace_bound (p : OmegaDomain) :
    ∃ V : Set OmegaDomain, IsOpen V ∧ p ∈ V ∧
      ∃ (K' : Set OmegaDomain) (C : ℝ), IsCompact K' ∧ 0 ≤ C ∧
        ∀ (F : holomorphicFunctionsOmega) (M : ℝ),
          (∀ y ∈ K', ‖(F : C(OmegaDomain, ℂ)) y‖ ≤ M) →
          ∀ q ∈ V, ‖laplaceOmegaFun (F : C(OmegaDomain, ℂ)) q‖ ≤ C * M := by
  have hcont_aff_fst : ContinuousOn (fun q : OmegaDomain ↦ OnePoint.affineChart q.fst)
      {q | q.fst ≠ (∞ : OnePoint ℂ)} :=
    OnePoint.affineChart.continuousOn.comp OmegaDomain.continuous_fst.continuousOn
      fun q hq ↦ by simpa [OnePoint.affineChart_source] using hq
  have hcont_aff_snd : ContinuousOn (fun q : OmegaDomain ↦ OnePoint.affineChart q.snd)
      {q | q.snd ≠ (∞ : OnePoint ℂ)} :=
    OnePoint.affineChart.continuousOn.comp OmegaDomain.continuous_snd.continuousOn
      fun q hq ↦ by simpa [OnePoint.affineChart_source] using hq
  have hcont_inv_fst : ContinuousOn (fun q : OmegaDomain ↦ OnePoint.invChart q.fst)
      {q | q.fst ≠ ((0 : ℂ) : OnePoint ℂ)} :=
    OnePoint.invChart.continuousOn.comp OmegaDomain.continuous_fst.continuousOn
      fun q hq ↦ by simpa [OnePoint.invChart_source] using hq
  have hcont_inv_snd : ContinuousOn (fun q : OmegaDomain ↦ OnePoint.invChart q.snd)
      {q | q.snd ≠ ((0 : ℂ) : OnePoint ℂ)} :=
    OnePoint.invChart.continuousOn.comp OmegaDomain.continuous_snd.continuousOn
      fun q hq ↦ by simpa [OnePoint.invChart_source] using hq
  by_cases hp1 : p.fst = (∞ : OnePoint ℂ) <;> by_cases hp2 : p.snd = (∞ : OnePoint ℂ)
  · have h1ne : p.fst ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp1]
    have h2ne : p.snd ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp2]
    refine exists_local_laplace_bound_of_chart isOpen_affineOmegaSet continuousOn_chart11Fun
      (fun F ↦ (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart11)
      ((isOpen_ne.preimage OmegaDomain.continuous_fst).inter
        (isOpen_ne.preimage OmegaDomain.continuous_snd))
      ⟨h1ne, h2ne⟩
      ((hcont_inv_fst.mono inter_subset_left).prodMk (hcont_inv_snd.mono inter_subset_right))
      (fun q hq ↦ invChart_fst_mul_snd_ne_one hq.1 hq.2)
      (fun q hq ↦ by
        rw [chart11Fun_apply (invChart_fst_mul_snd_ne_one hq.1 hq.2)]
        exact OmegaDomain.ext (invChart_symm_invChart_fst_snd hq.1 hq.2))
      (fun F y hy ↦ ?_)
    rw [laplaceOmegaFun_chart11 (mem_holomorphicFunctionsOmega_iff.mp F.2) hy,
      laplaceChart11_def, norm_mul]
    gcongr
    exact norm_four_one_sub_mul_sq_le y
  · have h1ne : p.fst ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp1]
    have hinv10 : ∀ q : OmegaDomain, q.fst ≠ ((0 : ℂ) : OnePoint ℂ) →
        q.snd ≠ (∞ : OnePoint ℂ) →
        (OnePoint.invChart q.fst, OnePoint.affineChart q.snd) ∈ coeInvOmegaSet :=
      fun q hq1 hq2 ↦ by
        rw [mem_coeInvOmegaSet_iff]
        intro heq
        dsimp only at heq
        apply q.fst_ne_invOnePoint_snd
        rw [← invChart_symm_local hq1, ← invOnePoint_coe_eq_invChart_symm, invOnePoint_inj,
          ← coe_affineChart_local hq2, heq]
    refine exists_local_laplace_bound_of_chart isOpen_coeInvOmegaSet continuousOn_chart10Fun
      (fun F ↦ (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart10)
      ((isOpen_ne.preimage OmegaDomain.continuous_fst).inter
        (isOpen_ne.preimage OmegaDomain.continuous_snd))
      ⟨h1ne, hp2⟩
      ((hcont_inv_fst.mono inter_subset_left).prodMk (hcont_aff_snd.mono inter_subset_right))
      (fun q hq ↦ hinv10 q hq.1 hq.2)
      (fun q hq ↦ by
        rw [chart10Fun_apply (hinv10 q hq.1 hq.2)]
        apply OmegaDomain.ext
        rw [val_invCoeProdOmega]
        exact Prod.ext (invChart_symm_local hq.1) (coe_affineChart_local hq.2))
      (fun F y hy ↦ ?_)
    rw [laplaceOmegaFun_chart10 (mem_holomorphicFunctionsOmega_iff.mp F.2) hy,
      laplaceChart10_def, norm_mul]
    gcongr
    exact norm_neg_four_sub_sq_le y.1 y.2
  · have h2ne : p.snd ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp2]
    have hinv01 : ∀ q : OmegaDomain, q.fst ≠ (∞ : OnePoint ℂ) →
        q.snd ≠ ((0 : ℂ) : OnePoint ℂ) →
        (OnePoint.affineChart q.fst, OnePoint.invChart q.snd) ∈ coeInvOmegaSet :=
      fun q hq1 hq2 ↦ by
        rw [mem_coeInvOmegaSet_iff]
        intro heq
        dsimp only at heq
        apply q.snd_ne_invOnePoint_fst
        rw [← invChart_symm_local hq2, ← invOnePoint_coe_eq_invChart_symm, invOnePoint_inj,
          ← coe_affineChart_local hq1, heq]
    refine exists_local_laplace_bound_of_chart isOpen_coeInvOmegaSet continuousOn_chart01Fun
      (fun F ↦ (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart01)
      ((isOpen_ne.preimage OmegaDomain.continuous_fst).inter
        (isOpen_ne.preimage OmegaDomain.continuous_snd))
      ⟨hp1, h2ne⟩
      ((hcont_aff_fst.mono inter_subset_left).prodMk (hcont_inv_snd.mono inter_subset_right))
      (fun q hq ↦ hinv01 q hq.1 hq.2)
      (fun q hq ↦ by
        rw [chart01Fun_apply (hinv01 q hq.1 hq.2)]
        apply OmegaDomain.ext
        rw [val_coeInvProdOmega]
        exact Prod.ext (coe_affineChart_local hq.1) (invChart_symm_local hq.2))
      (fun F y hy ↦ ?_)
    rw [laplaceOmegaFun_chart01 (mem_holomorphicFunctionsOmega_iff.mp F.2) hy,
      laplaceChart01_def, norm_mul]
    gcongr
    simpa only [mul_comm ‖y.2‖ ‖y.1‖, add_comm ‖y.2‖ ‖y.1‖] using norm_neg_four_sub_sq_le y.2 y.1
  · refine exists_local_laplace_bound_of_chart isOpen_affineOmegaSet continuousOn_chart00Fun
      (fun F ↦ (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00)
      ((isOpen_ne.preimage OmegaDomain.continuous_fst).inter
        (isOpen_ne.preimage OmegaDomain.continuous_snd))
      ⟨hp1, hp2⟩
      ((hcont_aff_fst.mono inter_subset_left).prodMk (hcont_aff_snd.mono inter_subset_right))
      (fun q hq ↦ by
        rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff,
          coe_affineChart_local hq.1, coe_affineChart_local hq.2]
        exact q.mem_omegaSet)
      (fun q hq ↦ by
        have ha := coe_affineChart_local hq.1
        have hb := coe_affineChart_local hq.2
        have hmem : (OnePoint.affineChart q.fst, OnePoint.affineChart q.snd) ∈ affineOmegaSet := by
          rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff, ha, hb]
          exact q.mem_omegaSet
        rw [chart00Fun_apply hmem]
        exact OmegaDomain.ext (Prod.ext ha hb))
      (fun F y hy ↦ ?_)
    rw [laplaceOmegaFun_chart00 (mem_holomorphicFunctionsOmega_iff.mp F.2) hy,
      laplaceChart00_def, norm_mul]
    gcongr
    exact norm_four_one_sub_mul_sq_le y

private lemma exists_compact_laplace_bound {K : Set OmegaDomain} (hK : IsCompact K) :
    ∃ (L : Set OmegaDomain) (B : ℝ), IsCompact L ∧ 0 ≤ B ∧
      ∀ (F : holomorphicFunctionsOmega) (M : ℝ), 0 ≤ M →
        (∀ y ∈ L, ‖(F : C(OmegaDomain, ℂ)) y‖ ≤ M) →
        ∀ q ∈ K, ‖laplaceOmegaFun (F : C(OmegaDomain, ℂ)) q‖ ≤ B * M := by
  classical
  choose V hVo hpV K' C hK' hC0 hbd using exists_local_laplace_bound
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo (fun p _ ↦ mem_iUnion.mpr ⟨p, hpV p⟩)
  refine ⟨⋃ p ∈ s, K' p, ∑ p ∈ s, C p, s.isCompact_biUnion (fun p _ ↦ hK' p),
    Finset.sum_nonneg (fun p _ ↦ hC0 p), fun F M hM0 hML q hq ↦ ?_⟩
  obtain ⟨p, hps, hqV⟩ := mem_iUnion₂.mp (hs hq)
  have hsub : ∀ y ∈ K' p, ‖(F : C(OmegaDomain, ℂ)) y‖ ≤ M :=
    fun y hy ↦ hML y (mem_iUnion₂.mpr ⟨p, hps, hy⟩)
  calc ‖laplaceOmegaFun (F : C(OmegaDomain, ℂ)) q‖
      ≤ C p * M := hbd p F M hsub q hqV
    _ ≤ (∑ x ∈ s, C x) * M :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun x _ ↦ hC0 x) hps) hM0

/-- The invariant Laplacian $\Delta_{zw} : \mathcal{H}(\Omega) \to \mathcal{H}(\Omega)$ as a
continuous $\mathbb{C}$-linear operator. -/
def laplaceOmega : holomorphicFunctionsOmega →L[ℂ] holomorphicFunctionsOmega where
  toLinearMap := laplaceOmegaLinear
  cont := by
    have : FirstCountableTopology C(OmegaDomain, ℂ) :=
      UniformSpace.firstCountableTopology C(OmegaDomain, ℂ)
    refine SeqContinuous.continuous fun u F hu ↦ ?_
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨L, B, hL, hB0, hbd⟩ := exists_compact_laplace_bound hK
    have huC : Tendsto (fun n ↦ (u n : C(OmegaDomain, ℂ))) atTop (𝓝 (F : C(OmegaDomain, ℂ))) :=
      (continuous_subtype_val.tendsto F).comp hu
    have huL := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp huC) L hL
    rw [Metric.tendstoUniformlyOn_iff] at huL ⊢
    intro ε hε
    have hB1 : 0 < B + 1 := by linarith
    let δ : ℝ := ε / (B + 1)
    have hδ : 0 < δ := div_pos hε hB1
    filter_upwards [huL δ hδ] with n hn q hq
    have hdiff_le : ∀ y ∈ L, ‖((u n - F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) y‖ ≤ δ :=
      fun y hy ↦ by
        rw [Subalgebra.coe_sub, ContinuousMap.sub_apply, ← dist_eq_norm, dist_comm]
        exact (hn y hy).le
    have hq_le := hbd (u n - F) δ hδ.le hdiff_le q hq
    have hval : dist ((laplaceOmegaLinear F : C(OmegaDomain, ℂ)) q)
        ((laplaceOmegaLinear (u n) : C(OmegaDomain, ℂ)) q) =
        ‖laplaceOmegaFun ((u n - F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) q‖ := by
      rw [dist_comm, dist_eq_norm]
      have hsub : (laplaceOmegaLinear (u n) : C(OmegaDomain, ℂ)) q -
          (laplaceOmegaLinear F : C(OmegaDomain, ℂ)) q =
          (laplaceOmegaLinear (u n - F) : C(OmegaDomain, ℂ)) q := by
        rw [map_sub]; rfl
      rw [hsub, laplaceOmegaLinear, LinearMap.coe_mk, AddHom.coe_mk, coe_mkHolomorphicOmega]
    have hstrict : B * δ < ε := by
      calc B * δ < (B + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one B) hδ
        _ = ε := mul_div_cancel₀ ε hB1.ne'
    exact hval.trans_lt (hq_le.trans_lt hstrict)

@[simp] theorem laplaceOmega_apply (F : holomorphicFunctionsOmega) (p : OmegaDomain) :
    ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      laplaceOmegaFun (F : C(OmegaDomain, ℂ)) p := by
  rw [laplaceOmega, ContinuousLinearMap.coe_mk', laplaceOmegaLinear, LinearMap.coe_mk,
    AddHom.coe_mk, coe_mkHolomorphicOmega]

/-- Evaluation of `laplaceOmega F` in the `(0, 0)`-chart on `affineOmegaSet`. -/
theorem laplaceOmega_chart00 (F : holomorphicFunctionsOmega) {p : ℂ × ℂ}
    (hp : p ∈ affineOmegaSet) :
    ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (chart00Fun p) =
      4 * (1 - p.1 * p.2) ^ 2 * mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) p := by
  rw [laplaceOmega_apply, laplaceOmegaFun_chart00 (mem_holomorphicFunctionsOmega_iff.mp F.2) hp,
    laplaceChart00_def]

/-- Evaluation of `laplaceOmega F` at `(z, w) ∈ ℂ × ℂ` with `z * w ≠ 1`. -/
theorem laplaceOmega_coeProdOmega (F : holomorphicFunctionsOmega) (z w : ℂ) (hzw : z * w ≠ 1) :
    ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (coeProdOmega z w hzw) =
      4 * (1 - z * w) ^ 2 * mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (z, w) := by
  have hp : (z, w) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hzw
  rw [← chart00Fun_apply hp]
  exact laplaceOmega_chart00 F hp

/-! ### 4. Pullback equivalences along $\mathcal{S}$ and $\mathcal{F}$, and eigenspaces -/

private lemma continuous_precomp_holomorphic {φ : OmegaDomain → OmegaDomain}
    (hφ : Continuous φ) (hhol : ∀ F : holomorphicFunctionsOmega,
      IsHolomorphicOmega ((F : C(OmegaDomain, ℂ)) ∘ φ)) :
    Continuous (fun F : holomorphicFunctionsOmega ↦ mkHolomorphicOmega (hhol F)) := by
  have : FirstCountableTopology C(OmegaDomain, ℂ) :=
    UniformSpace.firstCountableTopology C(OmegaDomain, ℂ)
  refine SeqContinuous.continuous fun u F hu ↦ ?_
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have huC : Tendsto (fun n ↦ (u n : C(OmegaDomain, ℂ))) atTop (𝓝 (F : C(OmegaDomain, ℂ))) :=
    (continuous_subtype_val.tendsto F).comp hu
  have huK := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp huC)
    (φ '' K) (hK.image hφ)
  rw [Metric.tendstoUniformlyOn_iff] at huK ⊢
  intro ε hε
  filter_upwards [huK ε hε] with n hn q hq
  simp only [Function.comp_apply, coe_mkHolomorphicOmega]
  exact hn (φ q) ⟨q, hq, rfl⟩

private def compOmegaSwapLinear : holomorphicFunctionsOmega →ₗ[ℂ] holomorphicFunctionsOmega where
  toFun F := mkHolomorphicOmega (mem_holomorphicFunctionsOmega_iff.mp F.2).comp_omegaSwap
  map_add' _ _ := by ext1; ext1 p; simp [coe_mkHolomorphicOmega]
  map_smul' _ _ := by ext1; ext1 p; simp [coe_mkHolomorphicOmega]

private def compOmegaFlipLinear : holomorphicFunctionsOmega →ₗ[ℂ] holomorphicFunctionsOmega where
  toFun F := mkHolomorphicOmega (mem_holomorphicFunctionsOmega_iff.mp F.2).comp_omegaFlip
  map_add' _ _ := by ext1; ext1 p; simp [coe_mkHolomorphicOmega]
  map_smul' _ _ := by ext1; ext1 p; simp [coe_mkHolomorphicOmega]

/-- Continuous linear equivalence on $\mathcal{H}(\Omega)$ given by precomposition with the swap
involution $\mathcal{S}(z, w) = (w, z)$. -/
def compOmegaSwapCLM : holomorphicFunctionsOmega ≃L[ℂ] holomorphicFunctionsOmega :=
  ContinuousLinearEquiv.equivOfInverse
    ⟨compOmegaSwapLinear, continuous_precomp_holomorphic omegaSwap.continuous fun F ↦
      (mem_holomorphicFunctionsOmega_iff.mp F.2).comp_omegaSwap⟩
    ⟨compOmegaSwapLinear, continuous_precomp_holomorphic omegaSwap.continuous fun F ↦
      (mem_holomorphicFunctionsOmega_iff.mp F.2).comp_omegaSwap⟩
    (fun F ↦ by ext1; ext1 p; simp [compOmegaSwapLinear, coe_mkHolomorphicOmega])
    (fun F ↦ by ext1; ext1 p; simp [compOmegaSwapLinear, coe_mkHolomorphicOmega])

@[simp] theorem compOmegaSwapCLM_apply (F : holomorphicFunctionsOmega) (p : OmegaDomain) :
    ((compOmegaSwapCLM F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      (F : C(OmegaDomain, ℂ)) (omegaSwap p) := by
  rw [compOmegaSwapCLM, ContinuousLinearEquiv.equivOfInverse_apply]
  change ((compOmegaSwapLinear F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p = _
  rw [compOmegaSwapLinear, LinearMap.coe_mk, AddHom.coe_mk, coe_mkHolomorphicOmega,
    Function.comp_apply]

@[simp] theorem compOmegaSwapCLM_symm : compOmegaSwapCLM.symm = compOmegaSwapCLM :=
  DFunLike.ext _ _ fun F ↦
    compOmegaSwapCLM.symm_apply_eq.mpr (Subtype.ext <| ContinuousMap.ext fun p ↦ by simp)

/-- Continuous linear equivalence on $\mathcal{H}(\Omega)$ given by precomposition with the flip
involution $\mathcal{F}(z, w) = (1/w, 1/z)$. -/
def compOmegaFlipCLM : holomorphicFunctionsOmega ≃L[ℂ] holomorphicFunctionsOmega :=
  ContinuousLinearEquiv.equivOfInverse
    ⟨compOmegaFlipLinear, continuous_precomp_holomorphic omegaFlip.continuous fun F ↦
      (mem_holomorphicFunctionsOmega_iff.mp F.2).comp_omegaFlip⟩
    ⟨compOmegaFlipLinear, continuous_precomp_holomorphic omegaFlip.continuous fun F ↦
      (mem_holomorphicFunctionsOmega_iff.mp F.2).comp_omegaFlip⟩
    (fun F ↦ by ext1; ext1 p; simp [compOmegaFlipLinear, coe_mkHolomorphicOmega])
    (fun F ↦ by ext1; ext1 p; simp [compOmegaFlipLinear, coe_mkHolomorphicOmega])

@[simp] theorem compOmegaFlipCLM_apply (F : holomorphicFunctionsOmega) (p : OmegaDomain) :
    ((compOmegaFlipCLM F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      (F : C(OmegaDomain, ℂ)) (omegaFlip p) := by
  rw [compOmegaFlipCLM, ContinuousLinearEquiv.equivOfInverse_apply]
  change ((compOmegaFlipLinear F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p = _
  rw [compOmegaFlipLinear, LinearMap.coe_mk, AddHom.coe_mk, coe_mkHolomorphicOmega,
    Function.comp_apply]

@[simp] theorem compOmegaFlipCLM_symm : compOmegaFlipCLM.symm = compOmegaFlipCLM :=
  DFunLike.ext _ _ fun F ↦
    compOmegaFlipCLM.symm_apply_eq.mpr (Subtype.ext <| ContinuousMap.ext fun p ↦ by simp)

/-- Invariance of $\Delta_{zw}$ under coordinate swap $\mathcal{S}(z, w) = (w, z)$. -/
theorem laplaceOmega_comp_omegaSwap (F : holomorphicFunctionsOmega) :
    laplaceOmega (compOmegaSwapCLM F) = compOmegaSwapCLM (laplaceOmega F) := by
  refine sub_eq_zero.mp (eq_zero_of_eqOn_affine _ fun z w hzw ↦ ?_)
  have hwz : w * z ≠ 1 := by rwa [mul_comm]
  have haff : (z, w) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hzw
  have haff_s : (w, z) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hwz
  have hswap_pt : omegaSwap (coeProdOmega z w hzw) = coeProdOmega w z hwz :=
    OmegaDomain.ext (by rw [omegaSwap_apply, fst_coeProdOmega, snd_coeProdOmega, val_coeProdOmega])
  have hev : (((compOmegaSwapCLM F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) ∘
      chart00Fun) =ᶠ[𝓝 (z, w)] fun q ↦ ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (q.2, q.1) := by
    have hSo : IsOpen {q : ℂ × ℂ | (q.2, q.1) ∈ affineOmegaSet} :=
      isOpen_affineOmegaSet.preimage (continuous_snd.prodMk continuous_fst)
    filter_upwards [(isOpen_affineOmegaSet.inter hSo).mem_nhds ⟨haff, haff_s⟩] with q ⟨hq1, hq2⟩
    simp only [Function.comp_apply, compOmegaSwapCLM_apply, chart00Fun_apply hq1,
      chart00Fun_apply hq2]
    exact congrArg (F : C(OmegaDomain, ℂ))
      (OmegaDomain.ext (by
        rw [omegaSwap_apply, fst_coeProdOmega, snd_coeProdOmega, val_coeProdOmega]))
  simp only [Subalgebra.coe_sub, ContinuousMap.sub_apply]
  rw [compOmegaSwapCLM_apply, hswap_pt, laplaceOmega_coeProdOmega, laplaceOmega_coeProdOmega,
    mixedPartialZW_congr_of_eventuallyEq hev,
    mixedPartialZW_swap isOpen_affineOmegaSet
      (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00 haff_s]
  ring

/-- Pointwise invariance of `laplaceOmegaFun` under `omegaSwap`. -/
theorem laplaceOmegaFun_comp_omegaSwap {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    (p : OmegaDomain) :
    laplaceOmegaFun (F ∘ omegaSwap) p = laplaceOmegaFun F (omegaSwap p) := by
  have h := congrArg (fun G : holomorphicFunctionsOmega ↦ (G : C(OmegaDomain, ℂ)) p)
    (laplaceOmega_comp_omegaSwap (mkHolomorphicOmega hF))
  have hf1 : ⇑((compOmegaSwapCLM (mkHolomorphicOmega hF) : holomorphicFunctionsOmega) :
      C(OmegaDomain, ℂ)) = F ∘ omegaSwap :=
    funext fun q ↦ by rw [compOmegaSwapCLM_apply, coe_mkHolomorphicOmega, Function.comp_apply]
  have hf2 : ⇑(mkHolomorphicOmega hF : C(OmegaDomain, ℂ)) = F :=
    funext fun q ↦ coe_mkHolomorphicOmega hF q
  simpa only [laplaceOmega_apply, compOmegaSwapCLM_apply, hf1, hf2] using h

private lemma mixedPartialZW_comp_flip_affine {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f affineOmegaSet) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hzw : z * w ≠ 1) :
    mixedPartialZW (fun q : ℂ × ℂ ↦ f (q.2⁻¹, q.1⁻¹)) (z, w) =
      (z ^ 2)⁻¹ * (w ^ 2)⁻¹ * mixedPartialZW f (w⁻¹, z⁻¹) := by
  have hwz_inv : (w⁻¹, z⁻¹) ∈ affineOmegaSet := by
    rw [mem_affineOmegaSet_iff]
    intro hmul; apply hzw
    calc z * w = (z * w) * (w⁻¹ * z⁻¹) := by rw [hmul, mul_one]
      _ = (z * z⁻¹) * (w * w⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hz, mul_inv_cancel₀ hw, mul_one]
  let U₁ : Set (ℂ × ℂ) := {q : ℂ × ℂ | (q.2, q.1) ∈ affineOmegaSet}
  have hU₁ : IsOpen U₁ := isOpen_affineOmegaSet.preimage (continuous_snd.prodMk continuous_fst)
  have hf₁ : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ f (q.2, q.1)) U₁ :=
    hf.comp (differentiable_snd.prodMk differentiable_fst).differentiableOn fun _ hq ↦ hq
  have hmem₁ : (z⁻¹, w⁻¹) ∈ U₁ := hwz_inv
  let U₂ : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.2 ≠ 0} ∩ (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) ⁻¹' U₁
  have hφ₂ : ContinuousOn (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) {q : ℂ × ℂ | q.2 ≠ 0} :=
    continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun _ h ↦ h)
  have hU₂ : IsOpen U₂ := hφ₂.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd) hU₁
  have hf₂ : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ f (q.2⁻¹, q.1)) U₂ := fun q hq ↦ by
    change DifferentiableWithinAt ℂ ((fun r : ℂ × ℂ ↦ f (r.2, r.1)) ∘
      fun r : ℂ × ℂ ↦ (r.1, r.2⁻¹)) U₂ q
    exact ((hf₁.differentiableAt (hU₁.mem_nhds hq.2)).comp q
      (differentiableAt_fst.prodMk (differentiableAt_snd.inv hq.1))).differentiableWithinAt
  have hmem₂ : (z⁻¹, w) ∈ U₂ := ⟨hw, hmem₁⟩
  let U₃ : Set (ℂ × ℂ) := {q : ℂ × ℂ | (q.2, q.1) ∈ U₂}
  have hU₃ : IsOpen U₃ := hU₂.preimage (continuous_snd.prodMk continuous_fst)
  have hf₃ : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ f (q.1⁻¹, q.2)) U₃ := by
    change DifferentiableOn ℂ ((fun r : ℂ × ℂ ↦ f (r.2⁻¹, r.1)) ∘
      fun r : ℂ × ℂ ↦ (r.2, r.1)) U₃
    exact hf₂.comp (differentiable_snd.prodMk differentiable_fst).differentiableOn fun _ hq ↦ hq
  have hmem₃ : (w, z⁻¹) ∈ U₃ := hmem₂
  let U₄ : Set (ℂ × ℂ) := {q : ℂ × ℂ | q.2 ≠ 0} ∩ (fun q : ℂ × ℂ ↦ (q.1, q.2⁻¹)) ⁻¹' U₃
  have hU₄ : IsOpen U₄ := hφ₂.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd) hU₃
  have hf₄ : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ f (q.1⁻¹, q.2⁻¹)) U₄ := fun q hq ↦ by
    change DifferentiableWithinAt ℂ ((fun r : ℂ × ℂ ↦ f (r.1⁻¹, r.2)) ∘
      fun r : ℂ × ℂ ↦ (r.1, r.2⁻¹)) U₄ q
    exact ((hf₃.differentiableAt (hU₃.mem_nhds hq.2)).comp q
      (differentiableAt_fst.prodMk (differentiableAt_snd.inv hq.1))).differentiableWithinAt
  have hmem₄ : (w, z) ∈ U₄ := ⟨hz, hmem₃⟩
  calc mixedPartialZW (fun q : ℂ × ℂ ↦ f (q.2⁻¹, q.1⁻¹)) (z, w)
      = mixedPartialZW (fun q : ℂ × ℂ ↦ f (q.1⁻¹, q.2⁻¹)) (w, z) :=
          mixedPartialZW_swap hU₄ hf₄ hmem₄
    _ = -((z ^ 2)⁻¹) * mixedPartialZW (fun q : ℂ × ℂ ↦ f (q.1⁻¹, q.2)) (w, z⁻¹) :=
          mixedPartialZW_comp_inv_snd hU₃ hf₃ hz hmem₃
    _ = -((z ^ 2)⁻¹) * mixedPartialZW (fun q : ℂ × ℂ ↦ f (q.2⁻¹, q.1)) (z⁻¹, w) := by
          rw [mixedPartialZW_swap hU₂ hf₂ hmem₂]
    _ = -((z ^ 2)⁻¹) * (-((w ^ 2)⁻¹) *
          mixedPartialZW (fun q : ℂ × ℂ ↦ f (q.2, q.1)) (z⁻¹, w⁻¹)) := by
          rw [mixedPartialZW_comp_inv_snd hU₁ hf₁ hw hmem₁]
    _ = (z ^ 2)⁻¹ * (w ^ 2)⁻¹ * mixedPartialZW f (w⁻¹, z⁻¹) := by
          rw [mixedPartialZW_swap isOpen_affineOmegaSet hf hwz_inv]; ring

/-- Invariance of $\Delta_{zw}$ under coordinate flip $\mathcal{F}(z, w) = (1/w, 1/z)$. -/
theorem laplaceOmega_comp_omegaFlip (F : holomorphicFunctionsOmega) :
    laplaceOmega (compOmegaFlipCLM F) = compOmegaFlipCLM (laplaceOmega F) := by
  have h22 : ((2 : ℂ), (2 : ℂ)) ∈ affineOmegaSet := by
    rw [mem_affineOmegaSet_iff]; norm_num
  refine sub_eq_zero.mp (eq_zero_of_eventuallyEq_zero_chart00 _ h22 ?_)
  let W : Set (ℂ × ℂ) := affineOmegaSet ∩ ({q : ℂ × ℂ | q.1 ≠ 0} ∩ {q : ℂ × ℂ | q.2 ≠ 0})
  have hWo : IsOpen W := isOpen_affineOmegaSet.inter
    ((isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd))
  have h22W : ((2 : ℂ), (2 : ℂ)) ∈ W := ⟨h22, by norm_num, by norm_num⟩
  filter_upwards [hWo.mem_nhds h22W] with ⟨z, w⟩ ⟨hzw_aff, hz, hw⟩
  have hzw : z * w ≠ 1 := mem_affineOmegaSet_iff.mp hzw_aff
  have hwz_inv : w⁻¹ * z⁻¹ ≠ 1 := by
    intro hmul; apply hzw
    calc z * w = (z * w) * (w⁻¹ * z⁻¹) := by rw [hmul, mul_one]
      _ = (z * z⁻¹) * (w * w⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hz, mul_inv_cancel₀ hw, mul_one]
  have hflip_pt : omegaFlip (coeProdOmega z w hzw) = coeProdOmega w⁻¹ z⁻¹ hwz_inv :=
    OmegaDomain.ext (by
      rw [omegaFlip_apply, fst_coeProdOmega, snd_coeProdOmega, invOnePoint_coe hw,
        invOnePoint_coe hz, val_coeProdOmega])
  have hev : (((compOmegaFlipCLM F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) ∘
      chart00Fun) =ᶠ[𝓝 (z, w)] fun q ↦ ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (q.2⁻¹, q.1⁻¹) := by
    filter_upwards [hWo.mem_nhds ⟨hzw_aff, hz, hw⟩] with ⟨u, v⟩ ⟨huv_aff, hu, hv⟩
    have huv : u * v ≠ 1 := mem_affineOmegaSet_iff.mp huv_aff
    have hvu_inv : v⁻¹ * u⁻¹ ≠ 1 := by
      intro hmul; apply huv
      calc u * v = (u * v) * (v⁻¹ * u⁻¹) := by rw [hmul, mul_one]
        _ = (u * u⁻¹) * (v * v⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hu, mul_inv_cancel₀ hv, mul_one]
    have hvu_aff : (v⁻¹, u⁻¹) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hvu_inv
    simp only [Function.comp_apply, compOmegaFlipCLM_apply, chart00Fun_apply huv_aff,
      chart00Fun_apply hvu_aff]
    exact congrArg (F : C(OmegaDomain, ℂ)) (OmegaDomain.ext (by
      rw [omegaFlip_apply, fst_coeProdOmega, snd_coeProdOmega, invOnePoint_coe hv,
        invOnePoint_coe hu, val_coeProdOmega]))
  simp only [Function.comp_apply, Pi.zero_apply, Subalgebra.coe_sub, ContinuousMap.sub_apply,
    chart00Fun_apply hzw_aff, compOmegaFlipCLM_apply, hflip_pt, laplaceOmega_coeProdOmega]
  rw [mixedPartialZW_congr_of_eventuallyEq hev,
    mixedPartialZW_comp_flip_affine
      (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00 hz hw hzw]
  have hfac : 4 * (1 - z * w) ^ 2 * ((z ^ 2)⁻¹ * (w ^ 2)⁻¹) = 4 * (1 - w⁻¹ * z⁻¹) ^ 2 := by
    have h1 : (1 - w⁻¹ * z⁻¹) * (z * w) = z * w - 1 := by
      calc (1 - w⁻¹ * z⁻¹) * (z * w) = z * w - (w⁻¹ * w) * (z⁻¹ * z) := by ring
        _ = z * w - 1 := by rw [inv_mul_cancel₀ hw, inv_mul_cancel₀ hz, mul_one]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 2 hw))
    calc 4 * (1 - z * w) ^ 2 * ((z ^ 2)⁻¹ * (w ^ 2)⁻¹) * (z ^ 2 * w ^ 2)
        = 4 * (1 - z * w) ^ 2 * (((z ^ 2)⁻¹ * z ^ 2) * ((w ^ 2)⁻¹ * w ^ 2)) := by ring
      _ = 4 * (z * w - 1) ^ 2 := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hz), inv_mul_cancel₀ (pow_ne_zero 2 hw)]
          ring
      _ = 4 * ((1 - w⁻¹ * z⁻¹) * (z * w)) ^ 2 := by rw [h1]
      _ = 4 * (1 - w⁻¹ * z⁻¹) ^ 2 * (z ^ 2 * w ^ 2) := by ring
  calc 4 * (1 - z * w) ^ 2 * ((z ^ 2)⁻¹ * (w ^ 2)⁻¹ *
        mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (w⁻¹, z⁻¹)) -
      4 * (1 - w⁻¹ * z⁻¹) ^ 2 *
        mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (w⁻¹, z⁻¹)
      = (4 * (1 - z * w) ^ 2 * ((z ^ 2)⁻¹ * (w ^ 2)⁻¹) - 4 * (1 - w⁻¹ * z⁻¹) ^ 2) *
          mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (w⁻¹, z⁻¹) := by ring
    _ = 0 := by rw [hfac, sub_self, zero_mul]

/-- Pointwise invariance of `laplaceOmegaFun` under `omegaFlip`. -/
theorem laplaceOmegaFun_comp_omegaFlip {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    (p : OmegaDomain) :
    laplaceOmegaFun (F ∘ omegaFlip) p = laplaceOmegaFun F (omegaFlip p) := by
  have h := congrArg (fun G : holomorphicFunctionsOmega ↦ (G : C(OmegaDomain, ℂ)) p)
    (laplaceOmega_comp_omegaFlip (mkHolomorphicOmega hF))
  have hf1 : ⇑((compOmegaFlipCLM (mkHolomorphicOmega hF) : holomorphicFunctionsOmega) :
      C(OmegaDomain, ℂ)) = F ∘ omegaFlip :=
    funext fun q ↦ by rw [compOmegaFlipCLM_apply, coe_mkHolomorphicOmega, Function.comp_apply]
  have hf2 : ⇑(mkHolomorphicOmega hF : C(OmegaDomain, ℂ)) = F :=
    funext fun q ↦ coe_mkHolomorphicOmega hF q
  simpa only [laplaceOmega_apply, compOmegaFlipCLM_apply, hf1, hf2] using h

/-- The $\mu$-eigenspace $X_\mu(\Omega) = \{F \in \mathcal{H}(\Omega) \mid \Delta_{zw} F = \mu F\}$
of the invariant Laplacian on $\Omega$. -/
def eigenspaceOmega (μ : ℂ) : Submodule ℂ holomorphicFunctionsOmega :=
  LinearMap.ker (laplaceOmega.toLinearMap - μ • LinearMap.id)

theorem eigenspaceOmega_def (μ : ℂ) :
    eigenspaceOmega μ = LinearMap.ker (laplaceOmega.toLinearMap - μ • LinearMap.id) := by
  rw [eigenspaceOmega]

@[simp] theorem mem_eigenspaceOmega_iff {μ : ℂ} {F : holomorphicFunctionsOmega} :
    F ∈ eigenspaceOmega μ ↔ laplaceOmega F = μ • F := by
  rw [eigenspaceOmega_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ContinuousLinearMap.coe_coe, sub_eq_zero]

/-- Each eigenspace $X_\mu(\Omega)$ is closed in $\mathcal{H}(\Omega)$. -/
theorem isClosed_eigenspaceOmega (μ : ℂ) :
    IsClosed (eigenspaceOmega μ : Set holomorphicFunctionsOmega) := by
  have heq : (eigenspaceOmega μ : Set holomorphicFunctionsOmega) =
      {F : holomorphicFunctionsOmega | laplaceOmega F = μ • F} := by
    ext F; exact mem_eigenspaceOmega_iff
  rw [heq]
  exact isClosed_eq laplaceOmega.continuous (continuous_const_smul μ)

/-- Each eigenspace $X_\mu(\Omega)$ inherits a Fr\'echet space structure over `ℂ`. -/
instance instIsFrechetSpaceEigenspaceOmega (μ : ℂ) :
    IsFrechetSpace ℂ (eigenspaceOmega μ) :=
  IsFrechetSpace.submodule_of_isClosed (isClosed_eigenspaceOmega μ)

/-- `compOmegaSwapCLM` preserves every eigenspace `eigenspaceOmega μ`. -/
theorem compOmegaSwapCLM_mem_eigenspaceOmega {μ : ℂ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega μ) : compOmegaSwapCLM F ∈ eigenspaceOmega μ := by
  rw [mem_eigenspaceOmega_iff] at hF ⊢
  rw [laplaceOmega_comp_omegaSwap, hF, compOmegaSwapCLM.map_smul]

/-- `compOmegaFlipCLM` preserves every eigenspace `eigenspaceOmega μ`. -/
theorem compOmegaFlipCLM_mem_eigenspaceOmega {μ : ℂ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega μ) : compOmegaFlipCLM F ∈ eigenspaceOmega μ := by
  rw [mem_eigenspaceOmega_iff] at hF ⊢
  rw [laplaceOmega_comp_omegaFlip, hF, compOmegaFlipCLM.map_smul]

end

end Papers.arxiv_2312_12931

end
