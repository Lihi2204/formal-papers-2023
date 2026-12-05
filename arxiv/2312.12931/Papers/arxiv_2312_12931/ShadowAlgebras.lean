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

public import Papers.arxiv_2312_12931.OmegaLaplacian

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Shadow Algebras and Spherical and Hyperbolic Laplacians

Formalization of the smooth function algebras $C^\infty(\widehat{\mathbb{C}})$ and
$C^\infty(\mathbb{D})$, the holomorphic shadow maps onto $\mathcal{A}(\widehat{\mathbb{C}})$ and
$\mathcal{A}(\mathbb{D})$ equipped with their induced Fr\'echet topologies, and the intertwining
between the invariant Laplacian $\Delta_{zw}$ on $\Omega$ and the spherical and hyperbolic
Laplacians $\Delta_{\widehat{\mathbb{C}}}$ and $\Delta_{\mathbb{D}}$ from Annika Moucha,
*Spectral synthesis of the invariant Laplacian and complexified spherical harmonics*
(`arXiv:2312.12931`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.IsSmoothSphere`, `isSmoothSphere_iff_charts`,
  `smoothFunctionsSphere`, `discExtend`, `IsSmoothDisc`, `isSmoothDisc_iff_exists_contDiffOn`,
  `smoothFunctionsDisc`.
* `Papers.arxiv_2312_12931.shadowSphereFun`, `shadowDiscFun`,
  `isSmoothSphere_shadowSphereFun`, `isSmoothDisc_shadowDiscFun`,
  `shadowSphereFun_injective`, `shadowDiscFun_injective`.
* `Papers.arxiv_2312_12931.shadowSphereAlgHom`, `shadowDiscAlgHom`,
  `shadowAlgebraSphere`, `shadowAlgebraDisc`, `holomorphicOmegaAlgEquivShadowSphere`,
  `holomorphicOmegaAlgEquivShadowDisc`.
* `Papers.arxiv_2312_12931.ShadowSpaceSphere`, `ShadowSpaceDisc`,
  `holomorphicOmegaEquivShadowSphere`, `holomorphicOmegaEquivShadowDisc`,
  `shadowSpaceSphereToContinuousMapCLM`, `shadowSpaceDiscToContinuousMapCLM`.
* `Papers.arxiv_2312_12931.wirtingerZ`, `wirtingerZBar`, `wirtingerZZBar`,
  `sphericalLaplaceUnscaled`, `hyperbolicLaplaceUnscaled`, `sphericalLaplaceChart`,
  `sphericalLaplaceSphere`, `sphericalLaplaceSphere_invChart_symm`, `hyperbolicLaplaceChart`,
  `hyperbolicLaplaceDisc`.
* `Papers.arxiv_2312_12931.wirtingerZZBar_shadowSphereFun`,
  `sphericalLaplaceSphere_shadowSphereFun`, `sphericalLaplaceUnscaled_shadowSphereFun`,
  `wirtingerZZBar_shadowDiscChart`, `hyperbolicLaplaceDisc_shadowDiscFun`,
  `hyperbolicLaplaceUnscaled_shadowDiscFun`, `eigenspaceSphere`, `eigenspaceDisc`.

## Source correspondence

* Section 1 (`l.401–413`), `\label{eq:starproductD}`:
  `shadowSphereFun`, `shadowDiscFun`, `shadowAlgebraSphere`, `shadowAlgebraDisc`,
  `ShadowSpaceSphere`, `ShadowSpaceDisc`, `holomorphicOmegaEquivShadowSphere`,
  `holomorphicOmegaEquivShadowDisc`.
* Section 1 (`l.430–436`), Section 6 (`l.1124(ii)`), Section 7 (`l.1464–1470`):
  `wirtingerZ`, `wirtingerZBar`, `wirtingerZZBar`, `sphericalLaplaceUnscaled`,
  `hyperbolicLaplaceUnscaled`, `sphericalLaplaceSphere`, `hyperbolicLaplaceDisc`,
  `sphericalLaplaceSphere_shadowSphereFun`, `hyperbolicLaplaceDisc_shadowDiscFun`,
  `eigenspaceSphere`, `eigenspaceDisc`.

## Formalization Notes

See `Papers/arxiv_2312_12931/README.md` (`## Formalization Notes`) regarding the factor-of-$4$
normalization between `\label{eq:sphericalLaplaceIntro}` / `\label{eq:hyperbolicLaplaceIntro}` and
`l.1464` / `l.1468`, and the sign in `l.1124(ii)`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold Topology Uniformity

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Smooth function algebras $C^\infty(\widehat{\mathbb{C}})$ and $C^\infty(\mathbb{D})$ -/

/-- Real smoothness $C^\infty(\widehat{\mathbb{C}})$ of `f : OnePoint ℂ → ℂ`. -/
def IsSmoothSphere (f : OnePoint ℂ → ℂ) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω) f

theorem isSmoothSphere_def (f : OnePoint ℂ → ℂ) :
    IsSmoothSphere f ↔ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω) f := by
  rw [IsSmoothSphere]

private lemma contMDiff_real_coe_onePoint :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω) ((↑) : ℂ → OnePoint ℂ) := by
  have h := (OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars (𝕜 := ℝ)
  rw [modelWithCornersSelf_restrictScalars] at h
  exact h.of_le le_top

private lemma contMDiff_real_invChart_symm :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω) (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
  have h := (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars (𝕜 := ℝ)
  rw [modelWithCornersSelf_restrictScalars] at h
  exact h.of_le le_top

/-- Two-chart characterization of $C^\infty(\widehat{\mathbb{C}})$: a function on `OnePoint ℂ`
is smooth iff its pullbacks along `(↑) : ℂ → OnePoint ℂ` and `invChart.symm : ℂ → OnePoint ℂ`
are both `ContDiff ℝ (⊤ : ℕ∞)`. -/
theorem isSmoothSphere_iff_charts {f : OnePoint ℂ → ℂ} :
    IsSmoothSphere f ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ f z) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ f (OnePoint.invChart.symm w)) := by
  rw [isSmoothSphere_def]
  refine ⟨fun hf ↦ ⟨contMDiff_iff_contDiff.mp (hf.comp contMDiff_real_coe_onePoint),
      contMDiff_iff_contDiff.mp (hf.comp contMDiff_real_invChart_symm)⟩,
    fun ⟨h1, h2⟩ x ↦ ?_⟩
  induction x using OnePoint.rec with
  | coe z =>
    have hmem : (z : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
    have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω)
        (OnePoint.affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) := by
      have hc := (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ((⊤ : ℕ∞) : ℕ∞ω))).contMDiffAt
        ((chartAt ℂ (z : OnePoint ℂ)).open_source.mem_nhds (mem_chart_source ℂ (z : OnePoint ℂ)))
      rwa [OnePoint.chartAt_coe] at hc
    have hev : ((fun u : ℂ ↦ f u) ∘ OnePoint.affineChart) =ᶠ[𝓝 (z : OnePoint ℂ)] f := by
      filter_upwards [OnePoint.affineChart.open_source.mem_nhds hmem] with y hy
      have hsymm := OnePoint.affineChart.left_inv hy
      rw [OnePoint.affineChart_symm_apply] at hsymm
      exact congrArg f hsymm
    exact ((contMDiff_iff_contDiff.mpr h1).contMDiffAt.comp _ hchart).congr_of_eventuallyEq
      hev.symm
  | infty =>
    have hmem : (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
      rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
    have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω)
        (OnePoint.invChart : OnePoint ℂ → ℂ) (OnePoint.infty : OnePoint ℂ) := by
      have hc := (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ((⊤ : ℕ∞) : ℕ∞ω))).contMDiffAt
        ((chartAt ℂ (OnePoint.infty : OnePoint ℂ)).open_source.mem_nhds
          (mem_chart_source ℂ (OnePoint.infty : OnePoint ℂ)))
      rwa [OnePoint.chartAt_infty] at hc
    have hev : ((fun w : ℂ ↦ f (OnePoint.invChart.symm w)) ∘ OnePoint.invChart) =ᶠ[𝓝
        (OnePoint.infty : OnePoint ℂ)] f := by
      filter_upwards [OnePoint.invChart.open_source.mem_nhds hmem] with y hy
      exact congrArg f (OnePoint.invChart.left_inv hy)
    exact ((contMDiff_iff_contDiff.mpr h2).contMDiffAt.comp _ hchart).congr_of_eventuallyEq
      hev.symm

/-- Every smooth function on `OnePoint ℂ` is continuous. -/
theorem IsSmoothSphere.continuous {f : OnePoint ℂ → ℂ} (hf : IsSmoothSphere f) : Continuous f :=
  (isSmoothSphere_def f).mp hf |>.continuous

/-- The subalgebra $C^\infty(\widehat{\mathbb{C}})$ of smooth complex-valued functions on
`OnePoint ℂ`. -/
def smoothFunctionsSphere : Subalgebra ℂ C(OnePoint ℂ, ℂ) where
  carrier := {f | IsSmoothSphere f}
  mul_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_charts] at hf hg ⊢
    exact ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  one_mem' := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_charts]
    exact ⟨contDiff_const, contDiff_const⟩
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_charts] at hf hg ⊢
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_charts]
    exact ⟨contDiff_const, contDiff_const⟩
  algebraMap_mem' _ := by
    rw [Set.mem_ofPred_eq, isSmoothSphere_iff_charts]
    exact ⟨contDiff_const, contDiff_const⟩

@[simp] theorem mem_smoothFunctionsSphere_iff {f : C(OnePoint ℂ, ℂ)} :
    f ∈ smoothFunctionsSphere ↔ IsSmoothSphere f := by
  rw [smoothFunctionsSphere]; rfl

/-- Totalized extension of `f : Complex.UnitDisc → ℂ` to `ℂ`, equal to `0` outside
`Metric.ball (0 : ℂ) 1`. -/
def discExtend (f : Complex.UnitDisc → ℂ) (z : ℂ) : ℂ :=
  by classical exact if hz : ‖z‖ < 1 then f (Complex.UnitDisc.mk z hz) else 0

theorem discExtend_def (f : Complex.UnitDisc → ℂ) (z : ℂ) :
    discExtend f z =
      by classical exact if hz : ‖z‖ < 1 then f (Complex.UnitDisc.mk z hz) else 0 := by
  rw [discExtend]

@[simp] theorem discExtend_coe (f : Complex.UnitDisc → ℂ) (z : Complex.UnitDisc) :
    discExtend f z = f z := by
  classical
  rw [discExtend_def]
  exact dite_eq_left_of_eq_true (eq_true z.norm_lt_one)

theorem discExtend_of_mem_ball (f : Complex.UnitDisc → ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discExtend f z = f (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) := by
  classical
  rw [discExtend_def]
  exact dite_eq_left_of_eq_true (eq_true (mem_ball_zero_iff.mp hz))

/-- Real smoothness $C^\infty(\mathbb{D})$ of `f : Complex.UnitDisc → ℂ`. -/
def IsSmoothDisc (f : Complex.UnitDisc → ℂ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (discExtend f) (Metric.ball (0 : ℂ) 1)

theorem isSmoothDisc_def (f : Complex.UnitDisc → ℂ) :
    IsSmoothDisc f ↔ ContDiffOn ℝ (⊤ : ℕ∞) (discExtend f) (Metric.ball (0 : ℂ) 1) := by
  rw [IsSmoothDisc]

@[simp] theorem isSmoothDisc_iff_contDiffOn_discExtend {f : Complex.UnitDisc → ℂ} :
    IsSmoothDisc f ↔ ContDiffOn ℝ (⊤ : ℕ∞) (discExtend f) (Metric.ball (0 : ℂ) 1) :=
  isSmoothDisc_def f

/-- A function on `Complex.UnitDisc` is smooth iff it agrees on `Complex.UnitDisc` with some
`ContDiffOn ℝ (⊤ : ℕ∞)` function on `Metric.ball (0 : ℂ) 1`. -/
theorem isSmoothDisc_iff_exists_contDiffOn {f : Complex.UnitDisc → ℂ} :
    IsSmoothDisc f ↔
      ∃ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball (0 : ℂ) 1) ∧
        ∀ z : Complex.UnitDisc, f z = g z := by
  rw [isSmoothDisc_def]
  refine ⟨fun hf ↦ ⟨discExtend f, hf, fun z ↦ (discExtend_coe f z).symm⟩, fun ⟨g, hg, hfg⟩ ↦ ?_⟩
  refine hg.congr fun z hz ↦ ?_
  rw [discExtend_of_mem_ball f hz, hfg]
  rfl

/-- Every smooth function on `Complex.UnitDisc` is continuous. -/
theorem IsSmoothDisc.continuous {f : Complex.UnitDisc → ℂ} (hf : IsSmoothDisc f) :
    Continuous f := by
  have heq : f = discExtend f ∘ ((↑) : Complex.UnitDisc → ℂ) :=
    funext fun z ↦ (discExtend_coe f z).symm
  rw [heq]
  exact ((isSmoothDisc_def f).mp hf).continuousOn.comp_continuous
    Complex.UnitDisc.continuous_coe fun z ↦ mem_ball_zero_iff.mpr z.norm_lt_one

/-- The subalgebra $C^\infty(\mathbb{D})$ of smooth complex-valued functions on
`Complex.UnitDisc`. -/
def smoothFunctionsDisc : Subalgebra ℂ C(Complex.UnitDisc, ℂ) where
  carrier := {f | IsSmoothDisc f}
  mul_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isSmoothDisc_def] at hf hg ⊢
    exact (hf.mul hg).congr fun z hz ↦ by simp [discExtend_of_mem_ball _ hz]
  one_mem' := by
    rw [Set.mem_ofPred_eq, isSmoothDisc_def]
    exact (contDiffOn_const (c := (1 : ℂ))).congr fun z hz ↦ by
      rw [discExtend_of_mem_ball _ hz]; rfl
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isSmoothDisc_def] at hf hg ⊢
    exact (hf.add hg).congr fun z hz ↦ by simp [discExtend_of_mem_ball _ hz]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isSmoothDisc_def]
    exact (contDiffOn_const (c := (0 : ℂ))).congr fun z hz ↦ by
      rw [discExtend_of_mem_ball _ hz]; rfl
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, isSmoothDisc_def]
    exact (contDiffOn_const (c := c)).congr fun z hz ↦ by
      rw [discExtend_of_mem_ball _ hz]; rfl

@[simp] theorem mem_smoothFunctionsDisc_iff {f : C(Complex.UnitDisc, ℂ)} :
    f ∈ smoothFunctionsDisc ↔ IsSmoothDisc f := by
  rw [smoothFunctionsDisc]; rfl

/-! ### 2. Shadow maps, shadow subalgebras, and induced Fr\'echet shadow spaces -/

/-- Spherical shadow $F|_{\mathrm{L}_{\widehat{\mathbb{C}}}} : \widehat{\mathbb{C}} \to \mathbb{C}$,
$z \mapsto F(z, -\bar{z})$, of a holomorphic function $F \in \mathcal{H}(\Omega)$. -/
def shadowSphereFun (F : holomorphicFunctionsOmega) (z : OnePoint ℂ) : ℂ :=
  (F : C(OmegaDomain, ℂ)) (ellHatC z)

theorem shadowSphereFun_def (F : holomorphicFunctionsOmega) (z : OnePoint ℂ) :
    shadowSphereFun F z = (F : C(OmegaDomain, ℂ)) (ellHatC z) := by
  rw [shadowSphereFun]

@[simp] theorem shadowSphereFun_apply (F : holomorphicFunctionsOmega) (z : OnePoint ℂ) :
    shadowSphereFun F z = (F : C(OmegaDomain, ℂ)) (ellHatC z) :=
  shadowSphereFun_def F z

/-- Disk shadow $F|_{\mathrm{L}_{\mathbb{D}}} : \mathbb{D} \to \mathbb{C}$,
$z \mapsto F(z, \bar{z})$, of a holomorphic function $F \in \mathcal{H}(\Omega)$. -/
def shadowDiscFun (F : holomorphicFunctionsOmega) (z : Complex.UnitDisc) : ℂ :=
  (F : C(OmegaDomain, ℂ)) (ellDisc z)

theorem shadowDiscFun_def (F : holomorphicFunctionsOmega) (z : Complex.UnitDisc) :
    shadowDiscFun F z = (F : C(OmegaDomain, ℂ)) (ellDisc z) := by
  rw [shadowDiscFun]

@[simp] theorem shadowDiscFun_apply (F : holomorphicFunctionsOmega) (z : Complex.UnitDisc) :
    shadowDiscFun F z = (F : C(OmegaDomain, ℂ)) (ellDisc z) :=
  shadowDiscFun_def F z

private lemma rot_pair_mem_affineOmegaSet (z : ℂ) : (z, -conj z) ∈ affineOmegaSet := by
  rw [mem_affineOmegaSet_iff]
  intro h
  have hre : (z * -conj z).re = (1 : ℂ).re := congrArg Complex.re h
  rw [mul_neg, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] at hre
  nlinarith [sq_nonneg ‖z‖]

private lemma disc_pair_mem_affineOmegaSet {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (z, conj z) ∈ affineOmegaSet := by
  rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff]
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact mem_omegaSet_of_norm_lt_one hnorm (by simpa using hnorm)

private lemma ellHatC_coe_eq_chart00Fun (z : ℂ) :
    ellHatC (z : OnePoint ℂ) = chart00Fun (z, -conj z) := by
  rw [chart00Fun_apply (rot_pair_mem_affineOmegaSet z)]
  exact OmegaDomain.ext (by simp [val_ellHatC])

private lemma ellHatC_invChart_symm_eq_chart11Fun (w : ℂ) :
    ellHatC (OnePoint.invChart.symm w) = chart11Fun (w, -conj w) := by
  rw [chart11Fun_apply (rot_pair_mem_affineOmegaSet w)]
  apply OmegaDomain.ext
  by_cases hw : w = 0
  · subst hw; simp [val_ellHatC, val_invChartProdOmega]
  · have hwc : -conj w ≠ 0 := neg_ne_zero.mpr (map_ne_zero_iff _ (RingHom.injective _) |>.mpr hw)
    simp [val_ellHatC, val_invChartProdOmega, OnePoint.invChart_symm_of_ne_zero hw,
      OnePoint.invChart_symm_of_ne_zero hwc, inv_neg]

private lemma ellDisc_eq_chart00Fun (z : Complex.UnitDisc) :
    ellDisc z = chart00Fun ((z : ℂ), conj (z : ℂ)) := by
  rw [chart00Fun_apply (disc_pair_mem_affineOmegaSet (mem_ball_zero_iff.mpr z.norm_lt_one))]
  exact OmegaDomain.ext (by simp [val_ellDisc])

private lemma contDiffOn_real_comp_chart (F : holomorphicFunctionsOmega) {c : ℂ × ℂ → OmegaDomain}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hc : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω c U) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((F : C(OmegaDomain, ℂ)) ∘ c) U := by
  have hF := isHolomorphicOmega_iff_contMDiff.mp (mem_holomorphicFunctionsOmega_iff.mp F.2)
  intro p hp
  have hcomp : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω ((F : C(OmegaDomain, ℂ)) ∘ c) p :=
    hF.contMDiffAt.comp p (hc.contMDiffAt (hU.mem_nhds hp))
  have hr := hcomp.restrictScalars (𝕜 := ℝ)
  rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hr
  exact (contMDiffAt_iff_contDiffAt.mp (hr.of_le le_top)).contDiffWithinAt

/-- Every holomorphic function on `OmegaDomain` has a smooth spherical shadow on `OnePoint ℂ`. -/
theorem isSmoothSphere_shadowSphereFun (F : holomorphicFunctionsOmega) :
    IsSmoothSphere (shadowSphereFun F) := by
  rw [isSmoothSphere_iff_charts]
  have hrot : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (z, -conj z)) :=
    contDiff_id.prodMk Complex.conjCLE.contDiff.neg
  have h00 := contDiffOn_real_comp_chart F isOpen_affineOmegaSet contMDiffOn_chart00Fun
  have h11 := contDiffOn_real_comp_chart F isOpen_affineOmegaSet contMDiffOn_chart11Fun
  refine ⟨?_, ?_⟩
  · have heq : (fun z : ℂ ↦ shadowSphereFun F z) =
        (((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) ∘ fun z : ℂ ↦ (z, -conj z)) :=
      funext fun z ↦ by simp [ellHatC_coe_eq_chart00Fun]
    rw [heq]
    exact h00.comp_contDiff hrot rot_pair_mem_affineOmegaSet
  · have heq : (fun w : ℂ ↦ shadowSphereFun F (OnePoint.invChart.symm w)) =
        (((F : C(OmegaDomain, ℂ)) ∘ chart11Fun) ∘ fun w : ℂ ↦ (w, -conj w)) :=
      funext fun w ↦ by simp [ellHatC_invChart_symm_eq_chart11Fun]
    rw [heq]
    exact h11.comp_contDiff hrot rot_pair_mem_affineOmegaSet

/-- Every holomorphic function on `OmegaDomain` has a smooth disk shadow on `Complex.UnitDisc`. -/
theorem isSmoothDisc_shadowDiscFun (F : holomorphicFunctionsOmega) :
    IsSmoothDisc (shadowDiscFun F) := by
  rw [isSmoothDisc_iff_exists_contDiffOn]
  have hdiag : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (z, conj z)) :=
    contDiff_id.prodMk Complex.conjCLE.contDiff
  have h00 := contDiffOn_real_comp_chart F isOpen_affineOmegaSet contMDiffOn_chart00Fun
  refine ⟨fun w : ℂ ↦ (F : C(OmegaDomain, ℂ)) (chart00Fun (w, conj w)),
    h00.comp hdiag.contDiffOn fun z hz ↦ disc_pair_mem_affineOmegaSet hz,
    fun z ↦ by simp [ellDisc_eq_chart00Fun]⟩

/-- Injectivity of the spherical shadow map $F \mapsto F|_{\mathrm{L}_{\widehat{\mathbb{C}}}}$. -/
theorem shadowSphereFun_injective : Function.Injective shadowSphereFun := by
  intro F G hFG
  refine sub_eq_zero.mp (eq_zero_of_eqOn_rotDiagonal (F - G) fun z ↦ ?_)
  have h := congrFun hFG z
  simp only [shadowSphereFun_apply] at h
  simp [h]

/-- Injectivity of the disk shadow map $F \mapsto F|_{\mathrm{L}_{\mathbb{D}}}$. -/
theorem shadowDiscFun_injective : Function.Injective shadowDiscFun := by
  intro F G hFG
  refine sub_eq_zero.mp (eq_zero_of_eqOn_diagonal (F - G) fun z ↦ ?_)
  have h := congrFun hFG z
  simp only [shadowDiscFun_apply] at h
  simp [h]

/-- Bundled algebra homomorphism $\mathcal{H}(\Omega) \to C^\infty(\widehat{\mathbb{C}})$ sending
$F$ to its spherical shadow $F|_{\mathrm{L}_{\widehat{\mathbb{C}}}}$. -/
def shadowSphereAlgHom : holomorphicFunctionsOmega →ₐ[ℂ] smoothFunctionsSphere where
  toFun F := ⟨⟨shadowSphereFun F, (isSmoothSphere_shadowSphereFun F).continuous⟩,
    mem_smoothFunctionsSphere_iff.mpr (isSmoothSphere_shadowSphereFun F)⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp] theorem shadowSphereAlgHom_apply (F : holomorphicFunctionsOmega) (z : OnePoint ℂ) :
    ((shadowSphereAlgHom F : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) z =
      shadowSphereFun F z := by
  rw [shadowSphereAlgHom]; rfl

/-- Bundled algebra homomorphism $\mathcal{H}(\Omega) \to C^\infty(\mathbb{D})$ sending $F$ to its
disk shadow $F|_{\mathrm{L}_{\mathbb{D}}}$. -/
def shadowDiscAlgHom : holomorphicFunctionsOmega →ₐ[ℂ] smoothFunctionsDisc where
  toFun F := ⟨⟨shadowDiscFun F, (isSmoothDisc_shadowDiscFun F).continuous⟩,
    mem_smoothFunctionsDisc_iff.mpr (isSmoothDisc_shadowDiscFun F)⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp] theorem shadowDiscAlgHom_apply (F : holomorphicFunctionsOmega) (z : Complex.UnitDisc) :
    ((shadowDiscAlgHom F : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z =
      shadowDiscFun F z := by
  rw [shadowDiscAlgHom]; rfl

theorem shadowSphereAlgHom_injective : Function.Injective shadowSphereAlgHom := fun F G h ↦
  shadowSphereFun_injective (funext fun z ↦ by
    simpa only [shadowSphereAlgHom_apply] using
      congrArg (fun g : smoothFunctionsSphere ↦ (g : C(OnePoint ℂ, ℂ)) z) h)

theorem shadowDiscAlgHom_injective : Function.Injective shadowDiscAlgHom := fun F G h ↦
  shadowDiscFun_injective (funext fun z ↦ by
    simpa only [shadowDiscAlgHom_apply] using
      congrArg (fun g : smoothFunctionsDisc ↦ (g : C(Complex.UnitDisc, ℂ)) z) h)

/-- The spherical shadow algebra
$\mathcal{A}(\widehat{\mathbb{C}}) = \{f \in C^\infty(\widehat{\mathbb{C}}) \mid
\exists F \in \mathcal{H}(\Omega),\; f = F|_{\mathrm{L}_{\widehat{\mathbb{C}}}}\}$. -/
def shadowAlgebraSphere : Subalgebra ℂ smoothFunctionsSphere :=
  shadowSphereAlgHom.range

theorem shadowAlgebraSphere_def : shadowAlgebraSphere = shadowSphereAlgHom.range := by
  rw [shadowAlgebraSphere]

@[simp] theorem mem_shadowAlgebraSphere_iff {f : smoothFunctionsSphere} :
    f ∈ shadowAlgebraSphere ↔ ∃ F : holomorphicFunctionsOmega, shadowSphereAlgHom F = f := by
  rw [shadowAlgebraSphere_def, AlgHom.mem_range]

/-- The disk shadow algebra
$\mathcal{A}(\mathbb{D}) = \{f \in C^\infty(\mathbb{D}) \mid
\exists F \in \mathcal{H}(\Omega),\; f = F|_{\mathrm{L}_{\mathbb{D}}}\}$. -/
def shadowAlgebraDisc : Subalgebra ℂ smoothFunctionsDisc :=
  shadowDiscAlgHom.range

theorem shadowAlgebraDisc_def : shadowAlgebraDisc = shadowDiscAlgHom.range := by
  rw [shadowAlgebraDisc]

@[simp] theorem mem_shadowAlgebraDisc_iff {f : smoothFunctionsDisc} :
    f ∈ shadowAlgebraDisc ↔ ∃ F : holomorphicFunctionsOmega, shadowDiscAlgHom F = f := by
  rw [shadowAlgebraDisc_def, AlgHom.mem_range]

/-- Algebra isomorphism $\mathcal{H}(\Omega) \simeq_{\mathbb{C}} \mathcal{A}(\widehat{\mathbb{C}})$
onto `shadowAlgebraSphere`. -/
def holomorphicOmegaAlgEquivShadowSphere :
    holomorphicFunctionsOmega ≃ₐ[ℂ] shadowAlgebraSphere :=
  AlgEquiv.ofInjective shadowSphereAlgHom shadowSphereAlgHom_injective

@[simp] theorem holomorphicOmegaAlgEquivShadowSphere_apply (F : holomorphicFunctionsOmega)
    (z : OnePoint ℂ) :
    (((holomorphicOmegaAlgEquivShadowSphere F : shadowAlgebraSphere) :
        smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) z = shadowSphereFun F z := by
  change ((shadowSphereAlgHom F : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) z =
    shadowSphereFun F z
  exact shadowSphereAlgHom_apply F z

/-- Algebra isomorphism $\mathcal{H}(\Omega) \simeq_{\mathbb{C}} \mathcal{A}(\mathbb{D})$
onto `shadowAlgebraDisc`. -/
def holomorphicOmegaAlgEquivShadowDisc :
    holomorphicFunctionsOmega ≃ₐ[ℂ] shadowAlgebraDisc :=
  AlgEquiv.ofInjective shadowDiscAlgHom shadowDiscAlgHom_injective

@[simp] theorem holomorphicOmegaAlgEquivShadowDisc_apply (F : holomorphicFunctionsOmega)
    (z : Complex.UnitDisc) :
    (((holomorphicOmegaAlgEquivShadowDisc F : shadowAlgebraDisc) :
        smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z = shadowDiscFun F z := by
  change ((shadowDiscAlgHom F : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z =
    shadowDiscFun F z
  exact shadowDiscAlgHom_apply F z

/-- The shadow space $\mathcal{A}(\widehat{\mathbb{C}})$ as a dedicated carrier equipped with the
Fr\'echet topology induced from $\mathcal{H}(\Omega)$ via the spherical shadow bijection
(avoiding any instance diamond with the uniform-convergence subspace topology on
`C(OnePoint ℂ, ℂ)`). -/
@[ext]
structure ShadowSpaceSphere where
  /-- Underlying element of `shadowAlgebraSphere`. -/
  toShadowAlgebra : shadowAlgebraSphere

/-- The shadow space $\mathcal{A}(\mathbb{D})$ as a dedicated carrier equipped with the Fr\'echet
topology induced from $\mathcal{H}(\Omega)$ via the disk shadow bijection (avoiding any instance
diamond with the compact-open subspace topology on `C(Complex.UnitDisc, ℂ)`). -/
@[ext]
structure ShadowSpaceDisc where
  /-- Underlying element of `shadowAlgebraDisc`. -/
  toShadowAlgebra : shadowAlgebraDisc

instance instFunLikeShadowSpaceSphere : FunLike ShadowSpaceSphere (OnePoint ℂ) ℂ where
  coe f z := ((f.toShadowAlgebra : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) z
  coe_injective _ _ h := ShadowSpaceSphere.ext <| Subtype.ext <| Subtype.ext <|
    ContinuousMap.ext (congrFun h)

instance instCommRingShadowSpaceSphere : CommRing ShadowSpaceSphere where
  add f g := ⟨f.1 + g.1⟩; zero := ⟨0⟩; neg f := ⟨-f.1⟩; sub f g := ⟨f.1 - g.1⟩
  mul f g := ⟨f.1 * g.1⟩; one := ⟨1⟩; nsmul n f := ⟨n • f.1⟩; zsmul n f := ⟨n • f.1⟩
  natCast n := ⟨n⟩; intCast n := ⟨n⟩; npow n f := ⟨f.1 ^ n⟩
  add_assoc f g h := ShadowSpaceSphere.ext (add_assoc f.1 g.1 h.1)
  zero_add f := ShadowSpaceSphere.ext (zero_add f.1)
  add_zero f := ShadowSpaceSphere.ext (add_zero f.1)
  nsmul_zero f := ShadowSpaceSphere.ext (zero_smul ℕ f.1)
  nsmul_succ n f := ShadowSpaceSphere.ext (succ_nsmul f.1 n)
  sub_eq_add_neg f g := ShadowSpaceSphere.ext (sub_eq_add_neg f.1 g.1)
  zsmul_zero' f := ShadowSpaceSphere.ext (zero_smul ℤ f.1)
  zsmul_succ' n f := ShadowSpaceSphere.ext (SubNegMonoid.zsmul_succ' n f.1)
  zsmul_neg' n f := ShadowSpaceSphere.ext (SubNegMonoid.zsmul_neg' n f.1)
  neg_add_cancel f := ShadowSpaceSphere.ext (neg_add_cancel f.1)
  add_comm f g := ShadowSpaceSphere.ext (add_comm f.1 g.1)
  left_distrib f g h := ShadowSpaceSphere.ext (mul_add f.1 g.1 h.1)
  right_distrib f g h := ShadowSpaceSphere.ext (add_mul f.1 g.1 h.1)
  zero_mul f := ShadowSpaceSphere.ext (zero_mul f.1)
  mul_zero f := ShadowSpaceSphere.ext (mul_zero f.1)
  mul_assoc f g h := ShadowSpaceSphere.ext (mul_assoc f.1 g.1 h.1)
  one_mul f := ShadowSpaceSphere.ext (one_mul f.1)
  mul_one f := ShadowSpaceSphere.ext (mul_one f.1)
  natCast_zero := ShadowSpaceSphere.ext Nat.cast_zero
  natCast_succ n := ShadowSpaceSphere.ext (Nat.cast_succ n)
  intCast_ofNat n := ShadowSpaceSphere.ext (Int.cast_natCast n)
  intCast_negSucc n := ShadowSpaceSphere.ext (Int.cast_negSucc n)
  npow_zero f := ShadowSpaceSphere.ext (pow_zero f.1)
  npow_succ n f := ShadowSpaceSphere.ext (pow_succ f.1 n)
  mul_comm f g := ShadowSpaceSphere.ext (mul_comm f.1 g.1)

instance instAlgebraShadowSpaceSphere : Algebra ℂ ShadowSpaceSphere where
  smul c f := ⟨c • f.1⟩
  algebraMap :=
    { toFun c := ⟨algebraMap ℂ shadowAlgebraSphere c⟩
      map_one' := ShadowSpaceSphere.ext (algebraMap ℂ shadowAlgebraSphere).map_one
      map_mul' c d := ShadowSpaceSphere.ext ((algebraMap ℂ shadowAlgebraSphere).map_mul c d)
      map_zero' := ShadowSpaceSphere.ext (algebraMap ℂ shadowAlgebraSphere).map_zero
      map_add' c d := ShadowSpaceSphere.ext ((algebraMap ℂ shadowAlgebraSphere).map_add c d) }
  commutes' c f := ShadowSpaceSphere.ext (Algebra.commutes c f.1)
  smul_def' c f := ShadowSpaceSphere.ext (Algebra.smul_def c f.1)

instance instFunLikeShadowSpaceDisc : FunLike ShadowSpaceDisc Complex.UnitDisc ℂ where
  coe f z := ((f.toShadowAlgebra : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z
  coe_injective _ _ h := ShadowSpaceDisc.ext <| Subtype.ext <| Subtype.ext <|
    ContinuousMap.ext (congrFun h)

instance instCommRingShadowSpaceDisc : CommRing ShadowSpaceDisc where
  add f g := ⟨f.1 + g.1⟩; zero := ⟨0⟩; neg f := ⟨-f.1⟩; sub f g := ⟨f.1 - g.1⟩
  mul f g := ⟨f.1 * g.1⟩; one := ⟨1⟩; nsmul n f := ⟨n • f.1⟩; zsmul n f := ⟨n • f.1⟩
  natCast n := ⟨n⟩; intCast n := ⟨n⟩; npow n f := ⟨f.1 ^ n⟩
  add_assoc f g h := ShadowSpaceDisc.ext (add_assoc f.1 g.1 h.1)
  zero_add f := ShadowSpaceDisc.ext (zero_add f.1)
  add_zero f := ShadowSpaceDisc.ext (add_zero f.1)
  nsmul_zero f := ShadowSpaceDisc.ext (zero_smul ℕ f.1)
  nsmul_succ n f := ShadowSpaceDisc.ext (succ_nsmul f.1 n)
  sub_eq_add_neg f g := ShadowSpaceDisc.ext (sub_eq_add_neg f.1 g.1)
  zsmul_zero' f := ShadowSpaceDisc.ext (zero_smul ℤ f.1)
  zsmul_succ' n f := ShadowSpaceDisc.ext (SubNegMonoid.zsmul_succ' n f.1)
  zsmul_neg' n f := ShadowSpaceDisc.ext (SubNegMonoid.zsmul_neg' n f.1)
  neg_add_cancel f := ShadowSpaceDisc.ext (neg_add_cancel f.1)
  add_comm f g := ShadowSpaceDisc.ext (add_comm f.1 g.1)
  left_distrib f g h := ShadowSpaceDisc.ext (mul_add f.1 g.1 h.1)
  right_distrib f g h := ShadowSpaceDisc.ext (add_mul f.1 g.1 h.1)
  zero_mul f := ShadowSpaceDisc.ext (zero_mul f.1)
  mul_zero f := ShadowSpaceDisc.ext (mul_zero f.1)
  mul_assoc f g h := ShadowSpaceDisc.ext (mul_assoc f.1 g.1 h.1)
  one_mul f := ShadowSpaceDisc.ext (one_mul f.1)
  mul_one f := ShadowSpaceDisc.ext (mul_one f.1)
  natCast_zero := ShadowSpaceDisc.ext Nat.cast_zero
  natCast_succ n := ShadowSpaceDisc.ext (Nat.cast_succ n)
  intCast_ofNat n := ShadowSpaceDisc.ext (Int.cast_natCast n)
  intCast_negSucc n := ShadowSpaceDisc.ext (Int.cast_negSucc n)
  npow_zero f := ShadowSpaceDisc.ext (pow_zero f.1)
  npow_succ n f := ShadowSpaceDisc.ext (pow_succ f.1 n)
  mul_comm f g := ShadowSpaceDisc.ext (mul_comm f.1 g.1)

instance instAlgebraShadowSpaceDisc : Algebra ℂ ShadowSpaceDisc where
  smul c f := ⟨c • f.1⟩
  algebraMap :=
    { toFun c := ⟨algebraMap ℂ shadowAlgebraDisc c⟩
      map_one' := ShadowSpaceDisc.ext (algebraMap ℂ shadowAlgebraDisc).map_one
      map_mul' c d := ShadowSpaceDisc.ext ((algebraMap ℂ shadowAlgebraDisc).map_mul c d)
      map_zero' := ShadowSpaceDisc.ext (algebraMap ℂ shadowAlgebraDisc).map_zero
      map_add' c d := ShadowSpaceDisc.ext ((algebraMap ℂ shadowAlgebraDisc).map_add c d) }
  commutes' c f := ShadowSpaceDisc.ext (Algebra.commutes c f.1)
  smul_def' c f := ShadowSpaceDisc.ext (Algebra.smul_def c f.1)

/-- Canonical `ℂ`-linear equivalence `ShadowSpaceSphere ≃ₗ[ℂ] holomorphicFunctionsOmega`. -/
def shadowSpaceSphereToHolomorphicLE : ShadowSpaceSphere ≃ₗ[ℂ] holomorphicFunctionsOmega where
  toFun f := holomorphicOmegaAlgEquivShadowSphere.symm f.toShadowAlgebra
  map_add' f g := holomorphicOmegaAlgEquivShadowSphere.symm.map_add f.1 g.1
  map_smul' c f := holomorphicOmegaAlgEquivShadowSphere.symm.toLinearEquiv.map_smul c f.1
  invFun F := ⟨holomorphicOmegaAlgEquivShadowSphere F⟩
  left_inv _ := ShadowSpaceSphere.ext (holomorphicOmegaAlgEquivShadowSphere.apply_symm_apply _)
  right_inv F := holomorphicOmegaAlgEquivShadowSphere.symm_apply_apply F

/-- Canonical `ℂ`-linear equivalence `ShadowSpaceDisc ≃ₗ[ℂ] holomorphicFunctionsOmega`. -/
def shadowSpaceDiscToHolomorphicLE : ShadowSpaceDisc ≃ₗ[ℂ] holomorphicFunctionsOmega where
  toFun f := holomorphicOmegaAlgEquivShadowDisc.symm f.toShadowAlgebra
  map_add' f g := holomorphicOmegaAlgEquivShadowDisc.symm.map_add f.1 g.1
  map_smul' c f := holomorphicOmegaAlgEquivShadowDisc.symm.toLinearEquiv.map_smul c f.1
  invFun F := ⟨holomorphicOmegaAlgEquivShadowDisc F⟩
  left_inv _ := ShadowSpaceDisc.ext (holomorphicOmegaAlgEquivShadowDisc.apply_symm_apply _)
  right_inv F := holomorphicOmegaAlgEquivShadowDisc.symm_apply_apply F

instance instUniformSpaceShadowSpaceSphere : UniformSpace ShadowSpaceSphere :=
  UniformSpace.comap shadowSpaceSphereToHolomorphicLE inferInstance

instance instUniformSpaceShadowSpaceDisc : UniformSpace ShadowSpaceDisc :=
  UniformSpace.comap shadowSpaceDiscToHolomorphicLE inferInstance

private lemma continuous_symm_of_comap {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℂ E] [Module ℂ F] [uE : UniformSpace E] [uF : UniformSpace F]
    (e : E ≃ₗ[ℂ] F) (hu : uE = UniformSpace.comap e uF) : Continuous e.symm := by
  refine UniformContinuous.continuous (uniformContinuous_iff_le_comap.mpr ?_)
  have hcomp : (e : E → F) ∘ e.symm = id := by ext x; simp
  rw [hu, ← UniformSpace.comap_comap, hcomp, UniformSpace.comap_id]
  exact le_rfl

/-- Continuous linear equivalence $\mathcal{H}(\Omega) \simeq_{L} \mathcal{A}(\widehat{\mathbb{C}})$
inducing the Fréchet topology on `ShadowSpaceSphere`. -/
def holomorphicOmegaEquivShadowSphere : holomorphicFunctionsOmega ≃L[ℂ] ShadowSpaceSphere where
  toLinearEquiv := shadowSpaceSphereToHolomorphicLE.symm
  continuous_toFun := continuous_symm_of_comap shadowSpaceSphereToHolomorphicLE rfl
  continuous_invFun := uniformContinuous_comap.continuous

/-- Continuous linear equivalence $\mathcal{H}(\Omega) \simeq_{L} \mathcal{A}(\mathbb{D})$
inducing the Fréchet topology on `ShadowSpaceDisc`. -/
def holomorphicOmegaEquivShadowDisc : holomorphicFunctionsOmega ≃L[ℂ] ShadowSpaceDisc where
  toLinearEquiv := shadowSpaceDiscToHolomorphicLE.symm
  continuous_toFun := continuous_symm_of_comap shadowSpaceDiscToHolomorphicLE rfl
  continuous_invFun := uniformContinuous_comap.continuous

@[simp] theorem holomorphicOmegaEquivShadowSphere_apply (F : holomorphicFunctionsOmega)
    (z : OnePoint ℂ) : holomorphicOmegaEquivShadowSphere F z = shadowSphereFun F z :=
  holomorphicOmegaAlgEquivShadowSphere_apply F z

theorem shadowSphereFun_holomorphicOmegaEquivShadowSphere_symm (f : ShadowSpaceSphere)
    (z : OnePoint ℂ) : shadowSphereFun (holomorphicOmegaEquivShadowSphere.symm f) z = f z := by
  have h := holomorphicOmegaEquivShadowSphere_apply (holomorphicOmegaEquivShadowSphere.symm f) z
  rw [holomorphicOmegaEquivShadowSphere.apply_symm_apply] at h; exact h.symm

@[simp] theorem holomorphicOmegaEquivShadowSphere_symm_ellHatC (f : ShadowSpaceSphere)
    (z : OnePoint ℂ) : ((holomorphicOmegaEquivShadowSphere.symm f : holomorphicFunctionsOmega) :
      C(OmegaDomain, ℂ)) (ellHatC z) = f z := by
  rw [← shadowSphereFun_apply, shadowSphereFun_holomorphicOmegaEquivShadowSphere_symm]

@[simp] theorem holomorphicOmegaEquivShadowDisc_apply (F : holomorphicFunctionsOmega)
    (z : Complex.UnitDisc) : holomorphicOmegaEquivShadowDisc F z = shadowDiscFun F z :=
  holomorphicOmegaAlgEquivShadowDisc_apply F z

theorem shadowDiscFun_holomorphicOmegaEquivShadowDisc_symm (f : ShadowSpaceDisc)
    (z : Complex.UnitDisc) : shadowDiscFun (holomorphicOmegaEquivShadowDisc.symm f) z = f z := by
  have h := holomorphicOmegaEquivShadowDisc_apply (holomorphicOmegaEquivShadowDisc.symm f) z
  rw [holomorphicOmegaEquivShadowDisc.apply_symm_apply] at h; exact h.symm

@[simp] theorem holomorphicOmegaEquivShadowDisc_symm_ellDisc (f : ShadowSpaceDisc)
    (z : Complex.UnitDisc) : ((holomorphicOmegaEquivShadowDisc.symm f :
      holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellDisc z) = f z := by
  rw [← shadowDiscFun_apply, shadowDiscFun_holomorphicOmegaEquivShadowDisc_symm]

instance instIsUniformAddGroupShadowSpaceSphere : IsUniformAddGroup ShadowSpaceSphere := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).isUniformAddGroup
  exact IsUniformAddGroup.comap shadowSpaceSphereToHolomorphicLE.toAddMonoidHom

instance instPolynormableSpaceShadowSpaceSphere : PolynormableSpace ℂ ShadowSpaceSphere :=
  holomorphicOmegaEquivShadowSphere.symm.PolynormableSpace

instance instFirstCountableTopologyShadowSpaceSphere :
    FirstCountableTopology ShadowSpaceSphere := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).firstCountableTopology
  exact holomorphicOmegaEquivShadowSphere.symm.toHomeomorph.isInducing.firstCountableTopology

instance instT2SpaceShadowSpaceSphere : T2Space ShadowSpaceSphere := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).t2Space
  exact T2Space.of_injective_continuous shadowSpaceSphereToHolomorphicLE.injective
    holomorphicOmegaEquivShadowSphere.symm.continuous

instance instCompleteSpaceShadowSpaceSphere : CompleteSpace ShadowSpaceSphere := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).completeSpace
  have hu : IsUniformInducing shadowSpaceSphereToHolomorphicLE :=
    isUniformInducing_iff_uniformSpace.mpr rfl
  rw [completeSpace_iff_isComplete_range hu, shadowSpaceSphereToHolomorphicLE.surjective.range_eq]
  exact isComplete_univ

/-- $\mathcal{A}(\widehat{\mathbb{C}})$ equipped with the topology induced from
$\mathcal{H}(\Omega)$ is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpaceShadowSpaceSphere : IsFrechetSpace ℂ ShadowSpaceSphere :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

instance instIsUniformAddGroupShadowSpaceDisc : IsUniformAddGroup ShadowSpaceDisc := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).isUniformAddGroup
  exact IsUniformAddGroup.comap shadowSpaceDiscToHolomorphicLE.toAddMonoidHom

instance instPolynormableSpaceShadowSpaceDisc : PolynormableSpace ℂ ShadowSpaceDisc :=
  holomorphicOmegaEquivShadowDisc.symm.PolynormableSpace

instance instFirstCountableTopologyShadowSpaceDisc :
    FirstCountableTopology ShadowSpaceDisc := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).firstCountableTopology
  exact holomorphicOmegaEquivShadowDisc.symm.toHomeomorph.isInducing.firstCountableTopology

instance instT2SpaceShadowSpaceDisc : T2Space ShadowSpaceDisc := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).t2Space
  exact T2Space.of_injective_continuous shadowSpaceDiscToHolomorphicLE.injective
    holomorphicOmegaEquivShadowDisc.symm.continuous

instance instCompleteSpaceShadowSpaceDisc : CompleteSpace ShadowSpaceDisc := by
  have := (inferInstance : IsFrechetSpace ℂ holomorphicFunctionsOmega).completeSpace
  have hu : IsUniformInducing shadowSpaceDiscToHolomorphicLE :=
    isUniformInducing_iff_uniformSpace.mpr rfl
  rw [completeSpace_iff_isComplete_range hu, shadowSpaceDiscToHolomorphicLE.surjective.range_eq]
  exact isComplete_univ

/-- $\mathcal{A}(\mathbb{D})$ equipped with the topology induced from $\mathcal{H}(\Omega)$ is a
Fréchet space over `ℂ`. -/
instance instIsFrechetSpaceShadowSpaceDisc : IsFrechetSpace ℂ ShadowSpaceDisc :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

private def shadowSphereContinuousMapCLM : holomorphicFunctionsOmega →L[ℂ] C(OnePoint ℂ, ℂ) where
  toFun F := (F : C(OmegaDomain, ℂ)).comp ⟨ellHatC, continuous_ellHatC⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (ContinuousMap.continuous_precomp ⟨ellHatC, continuous_ellHatC⟩).comp
    continuous_subtype_val

private def shadowDiscContinuousMapCLM :
    holomorphicFunctionsOmega →L[ℂ] C(Complex.UnitDisc, ℂ) where
  toFun F := (F : C(OmegaDomain, ℂ)).comp ⟨ellDisc, continuous_ellDisc⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (ContinuousMap.continuous_precomp ⟨ellDisc, continuous_ellDisc⟩).comp
    continuous_subtype_val

/-- Continuous linear inclusion $\mathcal{A}(\widehat{\mathbb{C}}) \to C(\widehat{\mathbb{C}},
\mathbb{C})$ (locally uniform convergence on $\Omega$ implies uniform convergence on
$\widehat{\mathbb{C}}$). -/
def shadowSpaceSphereToContinuousMapCLM : ShadowSpaceSphere →L[ℂ] C(OnePoint ℂ, ℂ) :=
  shadowSphereContinuousMapCLM.comp holomorphicOmegaEquivShadowSphere.symm.toContinuousLinearMap

@[simp] theorem shadowSpaceSphereToContinuousMapCLM_apply (f : ShadowSpaceSphere)
    (z : OnePoint ℂ) : shadowSpaceSphereToContinuousMapCLM f z = f z := by
  simp [shadowSpaceSphereToContinuousMapCLM, shadowSphereContinuousMapCLM]

/-- Continuous linear inclusion $\mathcal{A}(\mathbb{D}) \to C(\mathbb{D}, \mathbb{C})$
(locally uniform convergence on $\Omega$ implies locally uniform convergence on $\mathbb{D}$). -/
def shadowSpaceDiscToContinuousMapCLM : ShadowSpaceDisc →L[ℂ] C(Complex.UnitDisc, ℂ) :=
  shadowDiscContinuousMapCLM.comp holomorphicOmegaEquivShadowDisc.symm.toContinuousLinearMap

@[simp] theorem shadowSpaceDiscToContinuousMapCLM_apply (f : ShadowSpaceDisc)
    (z : Complex.UnitDisc) : shadowSpaceDiscToContinuousMapCLM f z = f z := by
  simp [shadowSpaceDiscToContinuousMapCLM, shadowDiscContinuousMapCLM]

/-! ### 3. Wirtinger derivatives and Spherical / Hyperbolic Laplacians -/

/-- One-variable holomorphic Wirtinger derivative
$\partial_z f(z) = \frac{1}{2}(df_z(1) - i\,df_z(i))$ of a real-differentiable map `f : ℂ → ℂ`. -/
def wirtingerZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

/-- One-variable anti-holomorphic Wirtinger derivative
$\partial_{\bar{z}} f(z) = \frac{1}{2}(df_z(1) + i\,df_z(i))$ of `f : ℂ → ℂ`. -/
def wirtingerZBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

/-- Mixed one-variable Wirtinger second derivative $\partial_z \partial_{\bar{z}} f(z)$. -/
def wirtingerZZBar (f : ℂ → ℂ) (z : ℂ) : ℂ := wirtingerZ (wirtingerZBar f) z

theorem wirtingerZ_def (f : ℂ → ℂ) (z : ℂ) :
    wirtingerZ f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) := by
  rw [wirtingerZ]

theorem wirtingerZBar_def (f : ℂ → ℂ) (z : ℂ) :
    wirtingerZBar f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) := by
  rw [wirtingerZBar]

theorem wirtingerZZBar_def (f : ℂ → ℂ) (z : ℂ) :
    wirtingerZZBar f z = wirtingerZ (wirtingerZBar f) z := by rw [wirtingerZZBar]

/-- Decomposition of the real Fr\'echet derivative `fderiv ℝ f z` into its Wirtinger components
`∂_z f(z) * v + ∂_{z̄} f(z) * conj v`. -/
theorem fderiv_real_eq_wirtinger (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = wirtingerZ f z * v + wirtingerZBar f z * conj v := by
  let a : ℂ := v.re
  let b : ℂ := v.im
  have hv : (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I = v := by
    simp [Complex.real_smul, Complex.re_add_im]
  have hL : fderiv ℝ f z v = a * fderiv ℝ f z 1 + b * fderiv ℝ f z Complex.I := by
    conv_lhs => rw [← hv]
    rw [(fderiv ℝ f z).map_add, (fderiv ℝ f z).map_smul, (fderiv ℝ f z).map_smul,
      Complex.real_smul, Complex.real_smul]
  have hv_eq : v = a + b * Complex.I := (Complex.re_add_im v).symm
  have hcv_eq : conj v = a - b * Complex.I := by
    rw [hv_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hr1 : wirtingerZ f z * v = wirtingerZ f z * (a + b * Complex.I) := congrArg _ hv_eq
  rw [hL, hr1, hcv_eq, wirtingerZ_def, wirtingerZBar_def]
  linear_combination b * fderiv ℝ f z Complex.I * Complex.I_sq

private lemma wirtinger_eq_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z A B : ℂ}
    (hf : HasFDerivAt f L z) (hL : ∀ v : ℂ, L v = A * v + B * conj v) :
    wirtingerZ f z = A ∧ wirtingerZBar f z = B := by
  have h1 : fderiv ℝ f z 1 = A + B := by simpa [hf.fderiv] using hL 1
  have hI : fderiv ℝ f z Complex.I = A * Complex.I - B * Complex.I := by
    simpa [hf.fderiv, sub_eq_add_neg] using hL Complex.I
  refine ⟨?_, ?_⟩
  · rw [wirtingerZ_def, h1, hI]; linear_combination -(2 : ℂ)⁻¹ * (A - B) * Complex.I_sq
  · rw [wirtingerZBar_def, h1, hI]; linear_combination (2 : ℂ)⁻¹ * (A - B) * Complex.I_sq

theorem wirtingerZ_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    wirtingerZ f z = wirtingerZ g z := by
  rw [wirtingerZ_def, wirtingerZ_def, h.fderiv_eq]

theorem wirtingerZBar_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    wirtingerZBar f z = wirtingerZBar g z := by
  rw [wirtingerZBar_def, wirtingerZBar_def, h.fderiv_eq]

theorem wirtingerZZBar_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    wirtingerZZBar f z = wirtingerZZBar g z := by
  rw [wirtingerZZBar_def, wirtingerZZBar_def]
  refine wirtingerZ_congr_of_eventuallyEq ?_
  filter_upwards [h.eventuallyEq_nhds] with w hw
  exact wirtingerZBar_congr_of_eventuallyEq hw

theorem contDiffOn_wirtingerZ {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerZ f) U := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)
  have h1 := hfd.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hI := hfd.clm_apply (contDiffOn_const (c := Complex.I))
  exact (contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))).congr fun z _ ↦
    wirtingerZ_def f z

theorem contDiffOn_wirtingerZBar {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerZBar f) U := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)
  have h1 := hfd.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hI := hfd.clm_apply (contDiffOn_const (c := Complex.I))
  exact (contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))).congr fun z _ ↦
    wirtingerZBar_def f z

theorem contDiffOn_wirtingerZZBar {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ContDiffOn ℝ (⊤ : ℕ∞) (wirtingerZZBar f) U :=
  (contDiffOn_wirtingerZ hU (contDiffOn_wirtingerZBar hU hf)).congr fun z _ ↦
    wirtingerZZBar_def f z

theorem contDiff_wirtingerZ {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (wirtingerZ f) :=
  contDiffOn_univ.mp (contDiffOn_wirtingerZ isOpen_univ hf.contDiffOn)

theorem contDiff_wirtingerZBar {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (wirtingerZBar f) :=
  contDiffOn_univ.mp (contDiffOn_wirtingerZBar isOpen_univ hf.contDiffOn)

theorem contDiff_wirtingerZZBar {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (wirtingerZZBar f) :=
  contDiffOn_univ.mp (contDiffOn_wirtingerZZBar isOpen_univ hf.contDiffOn)

private lemma wirtinger_comp_conj_slice {G : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) (c : ℂ) {z : ℂ} (hz : (z, c * conj z) ∈ U) :
    wirtingerZ (fun w : ℂ ↦ G (w, c * conj w)) z = partialZ G (z, c * conj z) ∧
      wirtingerZBar (fun w : ℂ ↦ G (w, c * conj w)) z = c * partialW G (z, c * conj z) := by
  let p : ℂ × ℂ := (z, c * conj z)
  have hGp : DifferentiableAt ℂ G p := hG.differentiableAt (hU.mem_nhds hz)
  have hG_real : HasFDerivAt G ((fderiv ℂ G p).restrictScalars ℝ) p :=
    hGp.hasFDerivAt.restrictScalars ℝ
  let cmulCLM : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  have hφ : HasFDerivAt (fun w : ℂ ↦ (w, c * conj w))
      ((ContinuousLinearMap.id ℝ ℂ).prod
        (cmulCLM.comp Complex.conjCLE.toContinuousLinearMap)) z :=
    (hasFDerivAt_id z).prodMk (cmulCLM.hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt)
  refine wirtinger_eq_of_hasFDerivAt (hG_real.comp z hφ) fun v ↦ ?_
  have hpv : ((v, c * conj v) : ℂ × ℂ) = v • ((1 : ℂ), (0 : ℂ)) +
      (c * conj v) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  simp only [cmulCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.mul_apply']
  rw [hpv, (fderiv ℂ G p).map_add, (fderiv ℂ G p).map_smul, (fderiv ℂ G p).map_smul,
    ← partialZ_def, ← partialW_def]
  simp only [smul_eq_mul]
  ring

private lemma wirtingerZZBar_comp_conj_slice {G : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) (c : ℂ) {z : ℂ} (hz : (z, c * conj z) ∈ U) :
    wirtingerZZBar (fun w : ℂ ↦ G (w, c * conj w)) z =
      c * mixedPartialZW G (z, c * conj z) := by
  let V : Set ℂ := {w : ℂ | (w, c * conj w) ∈ U}
  have hVo : IsOpen V :=
    hU.preimage (continuous_id.prodMk (continuous_const.mul Complex.continuous_conj))
  have hev : wirtingerZBar (fun w : ℂ ↦ G (w, c * conj w)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ c * partialW G (w, c * conj w) := by
    filter_upwards [hVo.mem_nhds hz] with w hw
    exact (wirtinger_comp_conj_slice hU hG c hw).2
  have hGW : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ c * partialW G p) U :=
    (differentiableOn_partialW hU hG).const_mul c
  rw [wirtingerZZBar_def, wirtingerZ_congr_of_eventuallyEq hev,
    (wirtinger_comp_conj_slice hU hGW c hz).1]
  have hpW : DifferentiableAt ℂ (partialW G) (z, c * conj z) :=
    (differentiableOn_partialW hU hG).differentiableAt (hU.mem_nhds hz)
  rw [partialZ_def, mixedPartialZW_def, fderiv_const_mul hpW, smul_apply, smul_eq_mul]

private lemma wirtinger_comp_inv {k : ℂ → ℂ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) {u : ℂ}
    (hu : u ≠ 0) :
    wirtingerZ (fun x : ℂ ↦ k x⁻¹) u = -(u ^ 2)⁻¹ * wirtingerZ k u⁻¹ ∧
      wirtingerZBar (fun x : ℂ ↦ k x⁻¹) u = -(conj u ^ 2)⁻¹ * wirtingerZBar k u⁻¹ ∧
      HasFDerivAt (fun x : ℂ ↦ k x⁻¹)
        ((fderiv ℝ k u⁻¹).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹)).restrictScalars ℝ)) u := by
  have hk_diff : HasFDerivAt k (fderiv ℝ k u⁻¹) u⁻¹ :=
    ((hk.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hinv_c : HasFDerivAt (fun x : ℂ ↦ x⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹)) u :=
    (hasDerivAt_inv hu).hasFDerivAt
  have hcomp := hk_diff.comp u (hinv_c.restrictScalars ℝ)
  have hform : ∀ v : ℂ,
      ((fderiv ℝ k u⁻¹).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 2)⁻¹)).restrictScalars ℝ)) v =
        (-(u ^ 2)⁻¹ * wirtingerZ k u⁻¹) * v +
          (-(conj u ^ 2)⁻¹ * wirtingerZBar k u⁻¹) * conj v := fun v ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, fderiv_real_eq_wirtinger,
      map_mul, map_neg, map_inv₀, map_pow]
    ring
  obtain ⟨h1, h2⟩ := wirtinger_eq_of_hasFDerivAt hcomp hform
  exact ⟨h1, h2, hcomp⟩

private lemma wirtingerZZBar_comp_inv {h : ℂ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) {w : ℂ}
    (hw : w ≠ 0) :
    wirtingerZZBar (fun x : ℂ ↦ h x⁻¹) w =
      (((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ * wirtingerZZBar h w⁻¹ := by
  have hev : wirtingerZBar (fun x : ℂ ↦ h x⁻¹) =ᶠ[𝓝 w]
      fun u : ℂ ↦ (-(conj u ^ 2)⁻¹) * wirtingerZBar h u⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    exact (wirtinger_comp_inv hh hu).2.1
  rw [wirtingerZZBar_def, wirtingerZ_congr_of_eventuallyEq hev]
  have ha_holo : DifferentiableAt ℂ (fun u : ℂ ↦ -(u ^ 2)⁻¹) w :=
    ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hw)).neg
  let D : ℂ := deriv (fun u : ℂ ↦ -(u ^ 2)⁻¹) w
  have ha_eq : (fun u : ℂ ↦ -(conj u ^ 2)⁻¹) = conj ∘ fun u : ℂ ↦ -(u ^ 2)⁻¹ :=
    funext fun u ↦ by simp
  have ha_real : HasFDerivAt (fun u : ℂ ↦ -(conj u ^ 2)⁻¹)
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ D).restrictScalars ℝ)) w := by
    rw [ha_eq]
    exact Complex.conjCLE.hasFDerivAt.comp w (ha_holo.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hb_step := wirtinger_comp_inv (contDiff_wirtingerZBar hh) hw
  have hmul := ha_real.mul hb_step.2.2
  let A₀ : ℂ := -(conj w ^ 2)⁻¹ * (-(w ^ 2)⁻¹ * wirtingerZZBar h w⁻¹)
  let B₀ : ℂ := -(conj w ^ 2)⁻¹ * (-(conj w ^ 2)⁻¹ * wirtingerZBar (wirtingerZBar h) w⁻¹) +
    wirtingerZBar h w⁻¹ * conj D
  have hprod_eq := (wirtinger_eq_of_hasFDerivAt (A := A₀) (B := B₀) hmul fun v ↦ by
    simp only [A₀, B₀, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      fderiv_real_eq_wirtinger, wirtingerZZBar_def, map_mul, map_neg, map_inv₀, map_pow]
    ring).1
  change wirtingerZ ((fun u : ℂ ↦ -(conj u ^ 2)⁻¹) * (fun x : ℂ ↦ wirtingerZBar h x⁻¹)) w = _
  rw [hprod_eq]
  dsimp only [A₀]
  have hnorm : w ^ 2 * conj w ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    calc w ^ 2 * conj w ^ 2 = (w * conj w) ^ 2 := by ring
      _ = ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc -(conj w ^ 2)⁻¹ * (-(w ^ 2)⁻¹ * wirtingerZZBar h w⁻¹)
      = (w ^ 2 * conj w ^ 2)⁻¹ * wirtingerZZBar h w⁻¹ := by rw [mul_inv]; ring
    _ = (((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ * wirtingerZZBar h w⁻¹ := by rw [hnorm]

/-- Literal unscaled spherical Laplacian
$\Delta_{\widehat{\mathbb{C}}}^{\mathrm{unscaled}} f(z) = (1 + |z|^2)^2 \partial_z
\partial_{\bar{z}} f(z)$ on `ℂ`. -/
def sphericalLaplaceUnscaled (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z

/-- Literal unscaled hyperbolic Laplacian
$\Delta_{\mathbb{D}}^{\mathrm{unscaled}} f(z) = (1 - |z|^2)^2 \partial_z
\partial_{\bar{z}} f(z)$ on `ℂ`. -/
def hyperbolicLaplaceUnscaled (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z

theorem sphericalLaplaceUnscaled_def (f : ℂ → ℂ) (z : ℂ) :
    sphericalLaplaceUnscaled f z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z := by
  rw [sphericalLaplaceUnscaled]

theorem hyperbolicLaplaceUnscaled_def (f : ℂ → ℂ) (z : ℂ) :
    hyperbolicLaplaceUnscaled f z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z := by
  rw [hyperbolicLaplaceUnscaled]

/-- Factor-$4$ spherical Laplacian in a stereographic chart,
$4(1 + |z|^2)^2 \partial_z \partial_{\bar{z}} f(z)$, matching $\Delta_{zw} = 4(1-zw)^2
\partial_z \partial_w$ (`l.1464`). -/
def sphericalLaplaceChart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z

theorem sphericalLaplaceChart_def (f : ℂ → ℂ) (z : ℂ) :
    sphericalLaplaceChart f z = 4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z := by
  rw [sphericalLaplaceChart]

theorem sphericalLaplaceChart_eq_four_mul_unscaled (f : ℂ → ℂ) (z : ℂ) :
    sphericalLaplaceChart f z = 4 * sphericalLaplaceUnscaled f z := by
  rw [sphericalLaplaceChart_def, sphericalLaplaceUnscaled_def, mul_assoc]

/-- Global spherical Laplacian on $\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$,
evaluated in the affine chart on `ℂ` and in `OnePoint.invChart` at `∞`. -/
def sphericalLaplaceSphere (f : OnePoint ℂ → ℂ) (x : OnePoint ℂ) : ℂ :=
  OnePoint.rec (sphericalLaplaceChart (fun w : ℂ ↦ f (OnePoint.invChart.symm w)) 0)
    (fun z : ℂ ↦ sphericalLaplaceChart (fun u : ℂ ↦ f u) z) x

theorem sphericalLaplaceSphere_def (f : OnePoint ℂ → ℂ) (x : OnePoint ℂ) :
    sphericalLaplaceSphere f x =
      OnePoint.rec (sphericalLaplaceChart (fun w : ℂ ↦ f (OnePoint.invChart.symm w)) 0)
        (fun z : ℂ ↦ sphericalLaplaceChart (fun u : ℂ ↦ f u) z) x := by
  rw [sphericalLaplaceSphere]

@[simp] theorem sphericalLaplaceSphere_coe (f : OnePoint ℂ → ℂ) (z : ℂ) :
    sphericalLaplaceSphere f (z : OnePoint ℂ) =
      sphericalLaplaceChart (fun u : ℂ ↦ f u) z := by
  rw [sphericalLaplaceSphere_def]; rfl

@[simp] theorem sphericalLaplaceSphere_infty (f : OnePoint ℂ → ℂ) :
    sphericalLaplaceSphere f (OnePoint.infty : OnePoint ℂ) =
      sphericalLaplaceChart (fun w : ℂ ↦ f (OnePoint.invChart.symm w)) 0 := by
  rw [sphericalLaplaceSphere_def]; rfl

/-- Global chart compatibility of `sphericalLaplaceSphere` on the inverted chart `invChart.symm`
for every $f \in C^\infty(\widehat{\mathbb{C}})$. -/
theorem sphericalLaplaceSphere_invChart_symm {f : OnePoint ℂ → ℂ} (hf : IsSmoothSphere f)
    (w : ℂ) :
    sphericalLaplaceSphere f (OnePoint.invChart.symm w) =
      sphericalLaplaceChart (fun u : ℂ ↦ f (OnePoint.invChart.symm u)) w := by
  by_cases hw : w = 0
  · subst hw; simp
  · obtain ⟨h1, _⟩ := isSmoothSphere_iff_charts.mp hf
    rw [OnePoint.invChart_symm_of_ne_zero hw, sphericalLaplaceSphere_coe,
      sphericalLaplaceChart_def, sphericalLaplaceChart_def]
    have hev : (fun u : ℂ ↦ f (OnePoint.invChart.symm u)) =ᶠ[𝓝 w] fun u : ℂ ↦ f (u⁻¹ : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with u hu
      rw [OnePoint.invChart_symm_of_ne_zero hu]
    rw [wirtingerZZBar_congr_of_eventuallyEq hev, wirtingerZZBar_comp_inv h1 hw]
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hreal : (1 + ‖w‖ ^ 2) * (‖w‖ ^ 2)⁻¹ = 1 + ‖w⁻¹‖ ^ 2 := by
      rw [norm_inv]; field_simp [hwn]; ring
    have hcast : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 * (((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ =
        ((1 + ‖w⁻¹‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
      calc ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 * (((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹
          = (((1 + ‖w‖ ^ 2 : ℝ) * (‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 := by
              push_cast; rw [mul_pow, inv_pow]
        _ = ((1 + ‖w⁻¹‖ ^ 2 : ℝ) : ℂ) ^ 2 := by rw [hreal]
    calc 4 * ((1 + ‖w⁻¹‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar (fun u : ℂ ↦ f u) w⁻¹
        = 4 * (((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 * (((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹) *
            wirtingerZZBar (fun u : ℂ ↦ f u) w⁻¹ := by rw [hcast]
      _ = 4 * ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 *
            ((((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ * wirtingerZZBar (fun u : ℂ ↦ f u) w⁻¹) := by ring

private lemma contDiff_norm_sq_complex : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)) := by
  have heq : (fun z : ℂ ↦ (‖z‖ ^ 2 : ℝ)) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 :=
    funext fun z ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [heq]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- `sphericalLaplaceSphere` preserves $C^\infty(\widehat{\mathbb{C}})$. -/
theorem IsSmoothSphere.sphericalLaplaceSphere {f : OnePoint ℂ → ℂ} (hf : IsSmoothSphere f) :
    IsSmoothSphere (Papers.arxiv_2312_12931.sphericalLaplaceSphere f) := by
  obtain ⟨h1, h2⟩ := isSmoothSphere_iff_charts.mp hf
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ 4 * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) :=
    contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_norm_sq_complex)).pow 2)
  rw [isSmoothSphere_iff_charts]
  refine ⟨?_, ?_⟩
  · simpa only [sphericalLaplaceSphere_coe, sphericalLaplaceChart_def] using
      hpoly.mul (contDiff_wirtingerZZBar h1)
  · have heq : (fun w : ℂ ↦ Papers.arxiv_2312_12931.sphericalLaplaceSphere f
        (OnePoint.invChart.symm w)) =
        fun w : ℂ ↦ sphericalLaplaceChart (fun u : ℂ ↦ f (OnePoint.invChart.symm u)) w :=
      funext (sphericalLaplaceSphere_invChart_symm hf)
    rw [heq]
    simpa only [sphericalLaplaceChart_def] using hpoly.mul (contDiff_wirtingerZZBar h2)

/-- Factor-$4$ hyperbolic Laplacian in complex disk coordinates,
$4(1 - |z|^2)^2 \partial_z \partial_{\bar{z}} f(z)$ (`l.1468`). -/
def hyperbolicLaplaceChart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  4 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z

theorem hyperbolicLaplaceChart_def (f : ℂ → ℂ) (z : ℂ) :
    hyperbolicLaplaceChart f z = 4 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar f z := by
  rw [hyperbolicLaplaceChart]

theorem hyperbolicLaplaceChart_eq_four_mul_unscaled (f : ℂ → ℂ) (z : ℂ) :
    hyperbolicLaplaceChart f z = 4 * hyperbolicLaplaceUnscaled f z := by
  rw [hyperbolicLaplaceChart_def, hyperbolicLaplaceUnscaled_def, mul_assoc]

/-- Hyperbolic Laplacian on $\mathbb{D} = \mathrm{Complex.UnitDisc}$, defined via the canonical
extension `discExtend f` on the open unit ball `Metric.ball (0 : ℂ) 1`. -/
def hyperbolicLaplaceDisc (f : Complex.UnitDisc → ℂ) (z : Complex.UnitDisc) : ℂ :=
  hyperbolicLaplaceChart (discExtend f) (z : ℂ)

theorem hyperbolicLaplaceDisc_def (f : Complex.UnitDisc → ℂ) (z : Complex.UnitDisc) :
    hyperbolicLaplaceDisc f z = hyperbolicLaplaceChart (discExtend f) (z : ℂ) := by
  rw [hyperbolicLaplaceDisc]

@[simp] theorem hyperbolicLaplaceDisc_apply (f : Complex.UnitDisc → ℂ) (z : Complex.UnitDisc) :
    hyperbolicLaplaceDisc f z =
      4 * ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ 2 * wirtingerZZBar (discExtend f) (z : ℂ) := by
  rw [hyperbolicLaplaceDisc_def, hyperbolicLaplaceChart_def]

/-- `hyperbolicLaplaceDisc f z` agrees with `hyperbolicLaplaceChart g z` for any `g : ℂ → ℂ`
agreeing with `f` on `Complex.UnitDisc`. -/
theorem hyperbolicLaplaceDisc_eq_of_eq (f : Complex.UnitDisc → ℂ) {g : ℂ → ℂ}
    (hfg : ∀ w : Complex.UnitDisc, f w = g w) (z : Complex.UnitDisc) :
    hyperbolicLaplaceDisc f z = hyperbolicLaplaceChart g (z : ℂ) := by
  rw [hyperbolicLaplaceDisc_def, hyperbolicLaplaceChart_def, hyperbolicLaplaceChart_def]
  have hev : discExtend f =ᶠ[𝓝 (z : ℂ)] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr z.norm_lt_one)] with w hw
    rw [discExtend_of_mem_ball f hw, hfg]
    rfl
  rw [wirtingerZZBar_congr_of_eventuallyEq hev]

/-- `hyperbolicLaplaceDisc` preserves $C^\infty(\mathbb{D})$. -/
theorem IsSmoothDisc.hyperbolicLaplaceDisc {f : Complex.UnitDisc → ℂ} (hf : IsSmoothDisc f) :
    IsSmoothDisc (Papers.arxiv_2312_12931.hyperbolicLaplaceDisc f) := by
  rw [isSmoothDisc_iff_exists_contDiffOn]
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ 4 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) :=
    contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_norm_sq_complex)).pow 2)
  refine ⟨hyperbolicLaplaceChart (discExtend f), ?_, fun _ ↦ rfl⟩
  exact (hpoly.contDiffOn.mul
    (contDiffOn_wirtingerZZBar Metric.isOpen_ball ((isSmoothDisc_def f).mp hf))).congr
      fun z _ ↦ hyperbolicLaplaceChart_def (discExtend f) z

/-! ### 4. Shadow–Laplacian intertwining and eigenspaces -/

/-- Along the rotated diagonal $w = -\bar{z}$, the mixed Wirtinger derivative of the spherical
shadow satisfies $\partial_z \partial_{\bar{z}}(F(z, -\bar{z})) = -\partial_z \partial_w
F(z, -\bar{z})$. -/
theorem wirtingerZZBar_shadowSphereFun (F : holomorphicFunctionsOmega) (z : ℂ) :
    wirtingerZZBar (fun u : ℂ ↦ shadowSphereFun F u) z =
      -mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (z, -conj z) := by
  have heq : (fun u : ℂ ↦ shadowSphereFun F u) =
      fun u : ℂ ↦ ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (u, (-1 : ℂ) * conj u) :=
    funext fun u ↦ by simp [ellHatC_coe_eq_chart00Fun]
  have hz : (z, (-1 : ℂ) * conj z) ∈ affineOmegaSet := by simpa using rot_pair_mem_affineOmegaSet z
  rw [heq, wirtingerZZBar_comp_conj_slice isOpen_affineOmegaSet
    (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00 (-1 : ℂ) hz]
  simp

/-- Global intertwining between `sphericalLaplaceSphere` and `laplaceOmega` on `OnePoint ℂ`:
$\Delta_{\widehat{\mathbb{C}}}(F|_{\mathrm{L}_{\widehat{\mathbb{C}}}})(x) =
-(\Delta_{zw} F)(\ell_{\widehat{\mathbb{C}}}(x))$ for every $x \in \widehat{\mathbb{C}}$. -/
theorem sphericalLaplaceSphere_shadowSphereFun (F : holomorphicFunctionsOmega)
    (x : OnePoint ℂ) :
    sphericalLaplaceSphere (shadowSphereFun F) x =
      -((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellHatC x) := by
  have hcoe : ∀ z : ℂ, sphericalLaplaceSphere (shadowSphereFun F) (z : OnePoint ℂ) =
      -((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
        (ellHatC (z : OnePoint ℂ)) := fun z ↦ by
    rw [sphericalLaplaceSphere_coe, sphericalLaplaceChart_def, wirtingerZZBar_shadowSphereFun,
      ellHatC_coe_eq_chart00Fun, laplaceOmega_chart00 F (rot_pair_mem_affineOmegaSet z)]
    have hfac : 1 - z * -conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hfac]; ring
  induction x using OnePoint.rec with
  | coe z => exact hcoe z
  | infty =>
    have hcont_lhs : Continuous (sphericalLaplaceSphere (shadowSphereFun F)) :=
      (isSmoothSphere_shadowSphereFun F).sphericalLaplaceSphere.continuous
    have hcont_rhs : Continuous (fun y : OnePoint ℂ ↦
        -((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellHatC y)) :=
      (((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)).continuous.comp
        continuous_ellHatC).neg
    have hseq : Tendsto (fun n : ℕ ↦ OnePoint.invChart.symm ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop
        (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
      rw [← OnePoint.invChart_symm_zero]
      refine OnePoint.invChart.continuousOn_symm.continuousAt
        (by simp) |>.tendsto.comp ?_
      have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
      rwa [Complex.ofReal_zero] at hc
    have hl := (hcont_lhs.tendsto _).comp hseq
    have hr := (hcont_rhs.tendsto _).comp hseq
    refine tendsto_nhds_unique hl (hr.congr fun n ↦ ?_)
    have hn : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    simp only [Function.comp_apply, OnePoint.invChart_symm_of_ne_zero hn]
    exact (hcoe _).symm

/-- Unscaled spherical Laplacian intertwining on `ℂ`:
$(1 + |z|^2)^2 \partial_z \partial_{\bar{z}}(F(z, -\bar{z})) =
-\frac{1}{4}(\Delta_{zw} F)(z, -\bar{z})$. -/
theorem sphericalLaplaceUnscaled_shadowSphereFun (F : holomorphicFunctionsOmega) (z : ℂ) :
    sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) z =
      -(4 : ℂ)⁻¹ *
        ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
          (ellHatC (z : OnePoint ℂ)) := by
  have h := sphericalLaplaceSphere_shadowSphereFun F (z : OnePoint ℂ)
  rw [sphericalLaplaceSphere_coe, sphericalLaplaceChart_eq_four_mul_unscaled] at h
  linear_combination (4 : ℂ)⁻¹ * h

/-- Along the disk diagonal $w = \bar{z}$ (`z ∈ 𝔻`), the mixed Wirtinger derivative satisfies
$\partial_z \partial_{\bar{z}}(F(z, \bar{z})) = \partial_z \partial_w F(z, \bar{z})$. -/
theorem wirtingerZZBar_shadowDiscChart (F : holomorphicFunctionsOmega) (z : Complex.UnitDisc) :
    wirtingerZZBar (fun w : ℂ ↦ (F : C(OmegaDomain, ℂ)) (chart00Fun (w, conj w))) (z : ℂ) =
      mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) ((z : ℂ), conj (z : ℂ)) := by
  have hz : ((z : ℂ), (1 : ℂ) * conj (z : ℂ)) ∈ affineOmegaSet := by
    simpa using disc_pair_mem_affineOmegaSet (mem_ball_zero_iff.mpr z.norm_lt_one)
  simpa [Function.comp_def] using
    wirtingerZZBar_comp_conj_slice isOpen_affineOmegaSet
      (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00 (1 : ℂ) hz

/-- Global intertwining between `hyperbolicLaplaceDisc` and `laplaceOmega` on `Complex.UnitDisc`:
$\Delta_{\mathbb{D}}(F|_{\mathrm{L}_{\mathbb{D}}})(z) = (\Delta_{zw} F)(\ell_{\mathbb{D}}(z))$
for every $z \in \mathbb{D}$. -/
theorem hyperbolicLaplaceDisc_shadowDiscFun (F : holomorphicFunctionsOmega)
    (z : Complex.UnitDisc) :
    hyperbolicLaplaceDisc (shadowDiscFun F) z =
      ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellDisc z) := by
  rw [hyperbolicLaplaceDisc_eq_of_eq (shadowDiscFun F)
      (g := fun w : ℂ ↦ (F : C(OmegaDomain, ℂ)) (chart00Fun (w, conj w)))
      (fun w ↦ by simp [ellDisc_eq_chart00Fun]) z,
    hyperbolicLaplaceChart_def, wirtingerZZBar_shadowDiscChart, ellDisc_eq_chart00Fun,
    laplaceOmega_chart00 F (disc_pair_mem_affineOmegaSet (mem_ball_zero_iff.mpr z.norm_lt_one))]
  have hfac : 1 - (z : ℂ) * conj (z : ℂ) = ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hfac]

/-- Unscaled hyperbolic Laplacian intertwining on `Complex.UnitDisc`:
$(1 - |z|^2)^2 \partial_z \partial_{\bar{z}}(F|_{\mathrm{L}_{\mathbb{D}}})(z) =
\frac{1}{4}(\Delta_{zw} F)(\ell_{\mathbb{D}}(z))$. -/
theorem hyperbolicLaplaceUnscaled_shadowDiscFun (F : holomorphicFunctionsOmega)
    (z : Complex.UnitDisc) :
    hyperbolicLaplaceUnscaled (discExtend (shadowDiscFun F)) (z : ℂ) =
      (4 : ℂ)⁻¹ *
        ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellDisc z) := by
  have h := hyperbolicLaplaceDisc_shadowDiscFun F z
  rw [hyperbolicLaplaceDisc_def, hyperbolicLaplaceChart_eq_four_mul_unscaled] at h
  linear_combination (4 : ℂ)⁻¹ * h

/-- If $F \in X_\mu(\Omega)$, its spherical shadow satisfies
$\Delta_{\widehat{\mathbb{C}}}(F|_{\mathrm{L}_{\widehat{\mathbb{C}}}}) =
-\mu\,F|_{\mathrm{L}_{\widehat{\mathbb{C}}}}$. -/
theorem sphericalLaplaceSphere_shadowSphereFun_of_mem_eigenspaceOmega {μ : ℂ}
    {F : holomorphicFunctionsOmega} (hF : F ∈ eigenspaceOmega μ) :
    sphericalLaplaceSphere (shadowSphereFun F) = (-μ) • shadowSphereFun F := by
  ext x
  rw [sphericalLaplaceSphere_shadowSphereFun, mem_eigenspaceOmega_iff.mp hF]
  simp [Pi.smul_apply, smul_eq_mul]

/-- If $F \in X_{4m(m+1)}(\Omega)$, its spherical shadow has `sphericalLaplaceSphere` eigenvalue
$-4m(m+1)$ and `sphericalLaplaceUnscaled` eigenvalue $-m(m+1)$. -/
theorem sphericalLaplaceSphere_shadowSphereFun_degree (m : ℕ)
    {F : holomorphicFunctionsOmega} (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    sphericalLaplaceSphere (shadowSphereFun F) =
      (-(4 * (m : ℂ) * ((m : ℂ) + 1))) • shadowSphereFun F ∧
      ∀ z : ℂ, sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) z =
        (-(m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F z := by
  refine ⟨sphericalLaplaceSphere_shadowSphereFun_of_mem_eigenspaceOmega hF, fun z ↦ ?_⟩
  rw [sphericalLaplaceUnscaled_shadowSphereFun, mem_eigenspaceOmega_iff.mp hF]
  simp only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, shadowSphereFun_apply]
  ring

/-- If $F \in X_\mu(\Omega)$, its disk shadow satisfies
$\Delta_{\mathbb{D}}(F|_{\mathrm{L}_{\mathbb{D}}}) = \mu\,F|_{\mathrm{L}_{\mathbb{D}}}$. -/
theorem hyperbolicLaplaceDisc_shadowDiscFun_of_mem_eigenspaceOmega {μ : ℂ}
    {F : holomorphicFunctionsOmega} (hF : F ∈ eigenspaceOmega μ) :
    hyperbolicLaplaceDisc (shadowDiscFun F) = μ • shadowDiscFun F := by
  ext z
  rw [hyperbolicLaplaceDisc_shadowDiscFun, mem_eigenspaceOmega_iff.mp hF]
  simp [Pi.smul_apply, smul_eq_mul]

/-- If $F \in X_{4m(m+1)}(\Omega)$, its disk shadow has `hyperbolicLaplaceDisc` eigenvalue
$4m(m+1)$ and `hyperbolicLaplaceUnscaled` eigenvalue $m(m+1)$. -/
theorem hyperbolicLaplaceDisc_shadowDiscFun_degree (m : ℕ)
    {F : holomorphicFunctionsOmega} (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    hyperbolicLaplaceDisc (shadowDiscFun F) =
      (4 * (m : ℂ) * ((m : ℂ) + 1)) • shadowDiscFun F ∧
      ∀ z : Complex.UnitDisc,
        hyperbolicLaplaceUnscaled (discExtend (shadowDiscFun F)) (z : ℂ) =
          ((m : ℂ) * ((m : ℂ) + 1)) * shadowDiscFun F z := by
  refine ⟨hyperbolicLaplaceDisc_shadowDiscFun_of_mem_eigenspaceOmega hF, fun z ↦ ?_⟩
  rw [hyperbolicLaplaceUnscaled_shadowDiscFun, mem_eigenspaceOmega_iff.mp hF]
  simp only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, shadowDiscFun_apply]
  ring

private lemma wirtinger_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun u ↦ f u + g u) z = wirtingerZ f z + wirtingerZ g z ∧
      wirtingerZBar (fun u ↦ f u + g u) z = wirtingerZBar f z + wirtingerZBar g z := by
  refine wirtinger_eq_of_hasFDerivAt (hf.hasFDerivAt.add hg.hasFDerivAt) fun v ↦ ?_
  simp only [add_apply, fderiv_real_eq_wirtinger]
  ring

private lemma wirtinger_const_mul {f : ℂ → ℂ} (c : ℂ) {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerZ (fun u ↦ c * f u) z = c * wirtingerZ f z ∧
      wirtingerZBar (fun u ↦ c * f u) z = c * wirtingerZBar f z := by
  let cmulCLM : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  refine wirtinger_eq_of_hasFDerivAt (cmulCLM.hasFDerivAt.comp z hf.hasFDerivAt) fun v ↦ ?_
  simp only [cmulCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    fderiv_real_eq_wirtinger]
  ring

private lemma wirtingerZZBar_add_on {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {z : ℂ} (hz : z ∈ U) :
    wirtingerZZBar (fun u ↦ f u + g u) z = wirtingerZZBar f z + wirtingerZZBar g z := by
  have hev : wirtingerZBar (fun u ↦ f u + g u) =ᶠ[𝓝 z]
      fun u ↦ wirtingerZBar f u + wirtingerZBar g u := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (wirtinger_add ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw))
      ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw))).2
  rw [wirtingerZZBar_def, wirtingerZZBar_def, wirtingerZZBar_def,
    wirtingerZ_congr_of_eventuallyEq hev]
  exact (wirtinger_add
    (((contDiffOn_wirtingerZBar hU hf).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hz))
    (((contDiffOn_wirtingerZBar hU hg).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hz))).1

private lemma wirtingerZZBar_smul_on {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ) {z : ℂ} (hz : z ∈ U) :
    wirtingerZZBar (fun u ↦ c * f u) z = c * wirtingerZZBar f z := by
  have hev : wirtingerZBar (fun u ↦ c * f u) =ᶠ[𝓝 z] fun u ↦ c * wirtingerZBar f u := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (wirtinger_const_mul c
      ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw))).2
  rw [wirtingerZZBar_def, wirtingerZZBar_def, wirtingerZ_congr_of_eventuallyEq hev]
  exact (wirtinger_const_mul c
    (((contDiffOn_wirtingerZBar hU hf).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hz))).1

/-- `sphericalLaplaceSphere` bundled as a `ℂ`-linear endomorphism of `smoothFunctionsSphere`. -/
def sphericalLaplaceLM : smoothFunctionsSphere →ₗ[ℂ] smoothFunctionsSphere where
  toFun f := ⟨⟨sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)),
      (mem_smoothFunctionsSphere_iff.mp f.2).sphericalLaplaceSphere.continuous⟩,
    mem_smoothFunctionsSphere_iff.mpr
      (mem_smoothFunctionsSphere_iff.mp f.2).sphericalLaplaceSphere⟩
  map_add' f g := by
    obtain ⟨hf1, hf2⟩ := isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp f.2)
    obtain ⟨hg1, hg2⟩ := isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp g.2)
    ext x
    change sphericalLaplaceSphere (fun y ↦ (f : C(OnePoint ℂ, ℂ)) y +
        (g : C(OnePoint ℂ, ℂ)) y) x =
      sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) x +
        sphericalLaplaceSphere (g : C(OnePoint ℂ, ℂ)) x
    induction x using OnePoint.rec with
    | coe z =>
      simp only [sphericalLaplaceSphere_coe, sphericalLaplaceChart_def,
        wirtingerZZBar_add_on isOpen_univ hf1.contDiffOn hg1.contDiffOn (mem_univ z)]
      ring
    | infty =>
      simp only [sphericalLaplaceSphere_infty, sphericalLaplaceChart_def,
        wirtingerZZBar_add_on isOpen_univ hf2.contDiffOn hg2.contDiffOn (mem_univ 0)]
      ring
  map_smul' c f := by
    obtain ⟨hf1, hf2⟩ := isSmoothSphere_iff_charts.mp (mem_smoothFunctionsSphere_iff.mp f.2)
    ext x
    change sphericalLaplaceSphere (fun y ↦ c * (f : C(OnePoint ℂ, ℂ)) y) x =
      c * sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) x
    induction x using OnePoint.rec with
    | coe z =>
      simp only [sphericalLaplaceSphere_coe, sphericalLaplaceChart_def,
        wirtingerZZBar_smul_on isOpen_univ hf1.contDiffOn c (mem_univ z)]
      ring
    | infty =>
      simp only [sphericalLaplaceSphere_infty, sphericalLaplaceChart_def,
        wirtingerZZBar_smul_on isOpen_univ hf2.contDiffOn c (mem_univ 0)]
      ring

@[simp] theorem sphericalLaplaceLM_apply (f : smoothFunctionsSphere) (x : OnePoint ℂ) :
    ((sphericalLaplaceLM f : smoothFunctionsSphere) : C(OnePoint ℂ, ℂ)) x =
      sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) x := by
  rw [sphericalLaplaceLM]; rfl

/-- `hyperbolicLaplaceDisc` bundled as a `ℂ`-linear endomorphism of `smoothFunctionsDisc`. -/
def hyperbolicLaplaceLM : smoothFunctionsDisc →ₗ[ℂ] smoothFunctionsDisc where
  toFun f := ⟨⟨hyperbolicLaplaceDisc (f : C(Complex.UnitDisc, ℂ)),
      (mem_smoothFunctionsDisc_iff.mp f.2).hyperbolicLaplaceDisc.continuous⟩,
    mem_smoothFunctionsDisc_iff.mpr
      (mem_smoothFunctionsDisc_iff.mp f.2).hyperbolicLaplaceDisc⟩
  map_add' f g := by
    have hf := (isSmoothDisc_def (f : C(Complex.UnitDisc, ℂ))).mp
      (mem_smoothFunctionsDisc_iff.mp f.2)
    have hg := (isSmoothDisc_def (g : C(Complex.UnitDisc, ℂ))).mp
      (mem_smoothFunctionsDisc_iff.mp g.2)
    ext z
    change hyperbolicLaplaceDisc (fun w ↦ (f : C(Complex.UnitDisc, ℂ)) w +
        (g : C(Complex.UnitDisc, ℂ)) w) z =
      hyperbolicLaplaceDisc (f : C(Complex.UnitDisc, ℂ)) z +
        hyperbolicLaplaceDisc (g : C(Complex.UnitDisc, ℂ)) z
    rw [hyperbolicLaplaceDisc_eq_of_eq _
        (g := fun u ↦ discExtend (f : C(Complex.UnitDisc, ℂ)) u +
          discExtend (g : C(Complex.UnitDisc, ℂ)) u) (fun w ↦ by simp) z,
      hyperbolicLaplaceDisc_def, hyperbolicLaplaceDisc_def, hyperbolicLaplaceChart_def,
      hyperbolicLaplaceChart_def, hyperbolicLaplaceChart_def,
      wirtingerZZBar_add_on Metric.isOpen_ball hf hg (mem_ball_zero_iff.mpr z.norm_lt_one)]
    ring
  map_smul' c f := by
    have hf := (isSmoothDisc_def (f : C(Complex.UnitDisc, ℂ))).mp
      (mem_smoothFunctionsDisc_iff.mp f.2)
    ext z
    change hyperbolicLaplaceDisc (fun w ↦ c * (f : C(Complex.UnitDisc, ℂ)) w) z =
      c * hyperbolicLaplaceDisc (f : C(Complex.UnitDisc, ℂ)) z
    rw [hyperbolicLaplaceDisc_eq_of_eq _
        (g := fun u ↦ c * discExtend (f : C(Complex.UnitDisc, ℂ)) u) (fun w ↦ by simp) z,
      hyperbolicLaplaceDisc_def, hyperbolicLaplaceChart_def, hyperbolicLaplaceChart_def,
      wirtingerZZBar_smul_on Metric.isOpen_ball hf c (mem_ball_zero_iff.mpr z.norm_lt_one)]
    ring

@[simp] theorem hyperbolicLaplaceLM_apply (f : smoothFunctionsDisc) (z : Complex.UnitDisc) :
    ((hyperbolicLaplaceLM f : smoothFunctionsDisc) : C(Complex.UnitDisc, ℂ)) z =
      hyperbolicLaplaceDisc (f : C(Complex.UnitDisc, ℂ)) z := by
  rw [hyperbolicLaplaceLM]; rfl

/-- Spherical eigenspace
$X_\mu(\widehat{\mathbb{C}}) = \{f \in C^\infty(\widehat{\mathbb{C}}) \mid
\Delta_{\widehat{\mathbb{C}}} f = -\mu f\}$ (`l.1464`). -/
def eigenspaceSphere (μ : ℂ) : Submodule ℂ smoothFunctionsSphere :=
  LinearMap.ker (sphericalLaplaceLM + μ • LinearMap.id)

theorem eigenspaceSphere_def (μ : ℂ) :
    eigenspaceSphere μ = LinearMap.ker (sphericalLaplaceLM + μ • LinearMap.id) := by
  rw [eigenspaceSphere]

@[simp] theorem mem_eigenspaceSphere_iff {μ : ℂ} {f : smoothFunctionsSphere} :
    f ∈ eigenspaceSphere μ ↔
      sphericalLaplaceSphere (f : C(OnePoint ℂ, ℂ)) = (-μ) • ⇑(f : C(OnePoint ℂ, ℂ)) := by
  rw [eigenspaceSphere_def, LinearMap.mem_ker]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrArg (fun g : smoothFunctionsSphere ↦ (g : C(OnePoint ℂ, ℂ)) x) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Subalgebra.coe_add, Subalgebra.coe_smul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, sphericalLaplaceLM_apply, Subalgebra.coe_zero,
      ContinuousMap.zero_apply, smul_eq_mul] at hx
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination hx
  · ext x
    have hx := congrFun h x
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Subalgebra.coe_add, Subalgebra.coe_smul, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, sphericalLaplaceLM_apply, Subalgebra.coe_zero,
      ContinuousMap.zero_apply, smul_eq_mul, hx]
    ring

/-- Disk eigenspace
$X_\mu(\mathbb{D}) = \{f \in C^\infty(\mathbb{D}) \mid \Delta_{\mathbb{D}} f = \mu f\}$
(`l.1468`). -/
def eigenspaceDisc (μ : ℂ) : Submodule ℂ smoothFunctionsDisc :=
  LinearMap.ker (hyperbolicLaplaceLM - μ • LinearMap.id)

theorem eigenspaceDisc_def (μ : ℂ) :
    eigenspaceDisc μ = LinearMap.ker (hyperbolicLaplaceLM - μ • LinearMap.id) := by
  rw [eigenspaceDisc]

@[simp] theorem mem_eigenspaceDisc_iff {μ : ℂ} {f : smoothFunctionsDisc} :
    f ∈ eigenspaceDisc μ ↔
      hyperbolicLaplaceDisc (f : C(Complex.UnitDisc, ℂ)) = μ • ⇑(f : C(Complex.UnitDisc, ℂ)) := by
  rw [eigenspaceDisc_def, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  refine ⟨fun h ↦ funext fun z ↦ ?_, fun h ↦ ?_⟩
  · simpa [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply] using
      congrArg (fun g : smoothFunctionsDisc ↦ (g : C(Complex.UnitDisc, ℂ)) z) h
  · ext z
    simpa [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply] using congrFun h z

/-- Every $F \in X_\mu(\Omega)$ maps under `shadowSphereAlgHom` into
$X_\mu(\widehat{\mathbb{C}}) \cap \mathcal{A}(\widehat{\mathbb{C}})$. -/
theorem shadowSphereAlgHom_mem_eigenspaceSphere {μ : ℂ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega μ) :
    shadowSphereAlgHom F ∈ eigenspaceSphere μ ∧
      shadowSphereAlgHom F ∈ shadowAlgebraSphere :=
  ⟨mem_eigenspaceSphere_iff.mpr
      (sphericalLaplaceSphere_shadowSphereFun_of_mem_eigenspaceOmega hF),
    mem_shadowAlgebraSphere_iff.mpr ⟨F, rfl⟩⟩

/-- Every $F \in X_\mu(\Omega)$ maps under `shadowDiscAlgHom` into
$X_\mu(\mathbb{D}) \cap \mathcal{A}(\mathbb{D})$. -/
theorem shadowDiscAlgHom_mem_eigenspaceDisc {μ : ℂ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega μ) :
    shadowDiscAlgHom F ∈ eigenspaceDisc μ ∧
      shadowDiscAlgHom F ∈ shadowAlgebraDisc :=
  ⟨mem_eigenspaceDisc_iff.mpr
      (hyperbolicLaplaceDisc_shadowDiscFun_of_mem_eigenspaceOmega hF),
    mem_shadowAlgebraDisc_iff.mpr ⟨F, rfl⟩⟩

end

end Papers.arxiv_2312_12931

end
