module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Lotoreichik, "Improved inequalities between Dirichlet and Neumann eigenvalues of the
biharmonic operator", arXiv:2305.18075v1, https://arxiv.org/abs/2305.18075, published in Proc. Amer.
Math. Soc. (2024), https://doi.org/10.1090/proc/16749. Original paper copyright (c) 2023 Vladimir
Lotoreichik (arXiv preprint, 2023; published in Proc. Amer. Math. Soc., 2024), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2305_18075/README.md. -/

public import PaperLib.Analysis.PDE.BiharmonicSpectrum
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Twice-Iterated Integration by Parts, $H^2_0(\Omega)$ Gradient Interpolation, and Splitting

This module builds upon `PaperLib.Analysis.PDE.BiharmonicSpectrum` (`partialDeriv2`,
`biharmonicBilin`, `biharmonicForm`, `biharmonicL2Bilin`, `H2Hilbert`, `H20Hilbert`, and
`ofContDiff`) to establish the integration-by-parts, gradient-interpolation, and coordinate
splitting tools on $\Omega \subset \mathbb{R}^d$ used in the spectral comparison between Dirichlet
and Neumann biharmonic operators.

## Main declarations

* Twice-iterated integration by parts on $H^2_0(\Omega)$ against $C^4(\mathbb{R}^d)$ functions:
  `Papers.arxiv_2305_18075.inner_partialDeriv2_of_mem_wkp0Submodule`,
  `Papers.arxiv_2305_18075.biharmonicBilin_of_mem_wkp0Submodule_ofContDiff`.
* $H^2_0(\Omega)$ gradient interpolation inequalities:
  `Papers.arxiv_2305_18075.norm_gradient_sq_le_mul_sqrt_of_mem_wkp0Submodule`,
  `Papers.arxiv_2305_18075.norm_gradient_sq_le_of_mem_wkp0Submodule`.
* First-coordinate Euclidean splitting isometry:
  `Papers.arxiv_2305_18075.euclideanSplitEquiv`.

## Source correspondence

* `arXiv:2305.18075v1` (`ineq_biLap_final.tex`):
  * Equation (1.1): re-exported from `PaperLib.Analysis.PDE.BiharmonicSpectrum`
    (`biharmonicBilin`, `biharmonicForm`, `biharmonicL2Bilin`, `H2Hilbert`, `H20Hilbert`).
  * Equations (3.3), (4.6): `biharmonicForm_add` (re-exported from
    `PaperLib.Analysis.PDE.BiharmonicSpectrum`).
  * Equations (3.5), (4.8):
    `Papers.arxiv_2305_18075.inner_partialDeriv2_of_mem_wkp0Submodule`,
    `Papers.arxiv_2305_18075.biharmonicBilin_of_mem_wkp0Submodule_ofContDiff`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_18075

open TauCeti TauCeti.PDE.Biharmonic
open Bornology Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### Twice-Iterated Integration by Parts on $H^2_0(\Omega)$ -/

section IntegrationByParts

variable {d : ℕ}

/-- If `f : ℝ^d → ℝ` is `C^n` and `m + 1 ≤ n`, then its coordinate partial derivative
`PaperLib.Analysis.PDE.partialDeriv i f` is `C^m`. -/
theorem contDiff_partialDeriv {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (PaperLib.Analysis.PDE.partialDeriv i f) := by
  have heq : PaperLib.Analysis.PDE.partialDeriv i f =
      fun x ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
    funext x
    simp only [PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [heq]
  exact (hf.fderiv_right hmn).clm_apply contDiff_const

private theorem integrable_mul_of_contDiff_hasCompactSupport
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hh : Continuous h) : Integrable (fun x ↦ g x * h x) volume :=
  (hg.mul hh).integrable_of_hasCompactSupport hgc.mul_right

private theorem integral_partialDeriv_mul_eq_neg {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hh : ContDiff ℝ 1 h) (i : Fin d) :
    ∫ x, PaperLib.Analysis.PDE.partialDeriv i g x * h x =
      -∫ x, g x * PaperLib.Analysis.PDE.partialDeriv i h x := by
  have h1 : Integrable (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1) * h x) volume :=
    integrable_mul_of_contDiff_hasCompactSupport
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hgc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)) hh.continuous
  have h2 : Integrable (fun x ↦ g x * fderiv ℝ h x (EuclideanSpace.single i 1)) volume :=
    integrable_mul_of_contDiff_hasCompactSupport hg.continuous hgc
      ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h3 : Integrable (fun x ↦ g x * h x) volume :=
    integrable_mul_of_contDiff_hasCompactSupport hg.continuous hgc hh.continuous
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := g) (g := h) (v := EuclideanSpace.single i 1) h1 h2 h3
    (fun x _ ↦ hg.differentiable one_ne_zero x)
    (fun x _ ↦ hh.differentiable one_ne_zero x)
  simp only [PaperLib.Analysis.PDE.partialDeriv_apply]
  linarith

private theorem setIntegral_eq_integral_of_tsupport_subset
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgs : tsupport g ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * h x = ∫ x, g x * h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have hx' : x ∉ tsupport g := fun hmem ↦ hx (hgs hmem)
    simp [image_eq_zero_of_notMem_tsupport hx']

/-- Twice-iterated integration by parts for `u ∈ H²₀(Ω)` against a global `C⁴(ℝ^d)` function `f`:
`⟪∂_{ij} u, ∂_{ij} f⟫_{L²(Ω)} = ∫_Ω u(x) ∂_j ∂_i ∂_i ∂_j f(x) dx`. -/
theorem inner_partialDeriv2_of_mem_wkp0Submodule {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (i j : Fin d) :
    ⟪partialDeriv2 Ω i j u, partialDeriv2 Ω i j (ofContDiff hb (hf.of_le (by norm_num)))⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Wkp.value 2 u x *
          PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
            (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x := by
  set F4 : EuclideanSpace ℝ (Fin d) → ℝ :=
    PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
      (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f)))
  have hF4_cont : Continuous F4 :=
    (contDiff_partialDeriv (m := 0)
      (contDiff_partialDeriv (m := 1)
        (contDiff_partialDeriv (m := 2)
          (contDiff_partialDeriv (m := 3) hf (by norm_num) j)
          (by norm_num) i)
        (by norm_num) i)
      (by norm_num) j).continuous
  have hF4_mem : MemLp F4 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume) hF4_cont.continuousOn
      hb.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  set F4Lp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hF4_mem.toLp F4
  have hrhs_eq : ∀ w : Wkp volume Ω 2 2,
      ⟪Wkp.value 2 w, F4Lp⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Wkp.value 2 w x * F4 x := fun w ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF4_mem.coeFn_toLp] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  rw [← hrhs_eq u]
  set f2 := ofContDiff hb (hf.of_le (by norm_num))
  let Φ : Wkp volume Ω 2 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (partialDeriv2 Ω i j f2)).comp (partialDeriv2L Ω i j)) -
      ((innerSL ℝ F4Lp).comp (Wkp.valueL 2))
  have hΦ_eval : ∀ w : Wkp volume Ω 2 2,
      Φ w = ⟪partialDeriv2 Ω i j w, partialDeriv2 Ω i j f2⟫_ℝ - ⟪Wkp.value 2 w, F4Lp⟫_ℝ := by
    intro w
    simp only [Φ, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [partialDeriv2L_apply, Wkp.valueL_apply, real_inner_comm (partialDeriv2 Ω i j f2),
      real_inner_comm F4Lp]
  have hmem_ker : u ∈ Φ.ker := by
    refine wkp0Submodule_subset_of_isClosed 2 Φ.isClosed_ker (fun φ ↦ ?_) hu
    change Φ (Wkp.ofTestFunctionₗ 2 φ) = 0
    rw [hΦ_eval, sub_eq_zero, hrhs_eq]
    have hφ_cd : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      φ.contDiff.of_le (by simp)
    have hφ_p2 : (partialDeriv2 Ω i j (Wkp.ofTestFunctionₗ 2 φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ PaperLib.Analysis.PDE.partialDeriv i
          (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ)) x := by
      filter_upwards [partialDeriv2_ae_eq Ω i j (Wkp.ofTestFunctionₗ 2 φ),
        iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 φ] with x hx1 hx2
      rw [hx1, Wkp.iteratedGradient_ofTestFunctionₗ, hx2, iteratedGradientTestFunction_def,
        inner_iteratedGradientChain_one_eq_partialDeriv hφ_cd i j x]
    have hval_φ : (Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ]
      exact testFunctionLp_apply_ae 2 φ
    have hLHS : ⟪partialDeriv2 Ω i j (Wkp.ofTestFunctionₗ 2 φ), partialDeriv2 Ω i j f2⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          PaperLib.Analysis.PDE.partialDeriv i
            (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ)) x *
            PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f) x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ_p2, partialDeriv2_ofContDiff_ae hb (hf.of_le (by norm_num)) i j]
        with x hx1 hx2
      rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    have hRHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Wkp.value 2 (Wkp.ofTestFunctionₗ 2 φ) x * F4 x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * F4 x :=
      integral_congr_ae (hval_φ.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hLHS, hRHS]
    have hdj_supp : HasCompactSupport (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ)) :=
      φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
    have hdj_tsupp : tsupport (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ)) ⊆ (Ω : Set _) :=
      (tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans φ.tsupport_subset
    have hdij_tsupp :
        tsupport (PaperLib.Analysis.PDE.partialDeriv i
          (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ))) ⊆ (Ω : Set _) :=
      (tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans hdj_tsupp
    rw [setIntegral_eq_integral_of_tsupport_subset hdij_tsupp,
      setIntegral_eq_integral_of_tsupport_subset φ.tsupport_subset]
    have h1 := integral_partialDeriv_mul_eq_neg
      (contDiff_partialDeriv (m := 1) hφ_cd (by norm_num) j)
      hdj_supp
      ((contDiff_partialDeriv (m := 2)
        (contDiff_partialDeriv (m := 3) hf (by norm_num) j)
        (by norm_num) i).of_le (by norm_num))
      i
    have h2 := integral_partialDeriv_mul_eq_neg
      (hφ_cd.of_le (by norm_num))
      φ.hasCompactSupport
      (contDiff_partialDeriv (m := 1)
        (contDiff_partialDeriv (m := 2)
          (contDiff_partialDeriv (m := 3) hf (by norm_num) j)
          (by norm_num) i)
        (by norm_num) i)
      j
    rw [h1, h2, neg_neg]
  exact sub_eq_zero.mp ((hΦ_eval u).symm.trans hmem_ker)

/-- Biharmonic integration by parts on `H²₀(Ω)` against a global `C⁴(ℝ^d)` function `f`:
`biharmonicBilin Ω u (ofContDiff hb hf) = ∫_Ω u(x) (Δ² f)(x) dx`. -/
theorem biharmonicBilin_of_mem_wkp0Submodule_ofContDiff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) :
    biharmonicBilin Ω u (ofContDiff hb (hf.of_le (by norm_num))) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Wkp.value 2 u x * PaperLib.Analysis.PDE.biharmonic f x := by
  have hint : ∀ i j : Fin d,
      Integrable (fun x ↦ Wkp.value 2 u x *
        PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
          (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦ by
    have hcont : Continuous (PaperLib.Analysis.PDE.partialDeriv j
        (PaperLib.Analysis.PDE.partialDeriv i
          (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f)))) :=
      (contDiff_partialDeriv (m := 0)
        (contDiff_partialDeriv (m := 1)
          (contDiff_partialDeriv (m := 2)
            (contDiff_partialDeriv (m := 3) hf (by norm_num) j)
            (by norm_num) i)
          (by norm_num) i)
        (by norm_num) j).continuous
    have hmem := ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume) hcont.continuousOn
      hb.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
    exact (Lp.memLp (Wkp.value 2 u)).integrable_mul hmem
  rw [biharmonicBilin_apply]
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
        ⟪partialDeriv2 Ω i j u, partialDeriv2 Ω i j (ofContDiff hb (hf.of_le (by norm_num)))⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Wkp.value 2 u x *
            PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
              (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      inner_partialDeriv2_of_mem_wkp0Submodule hb hu hf i j
  rw [hsum]
  have hinner : ∀ i : Fin d,
      ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Wkp.value 2 u x *
            PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
              (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ j : Fin d, Wkp.value 2 u x *
            PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
              (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x :=
    fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [PaperLib.Analysis.PDE.biharmonic_eq_sum_fourthGrad hf.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [PaperLib.Analysis.PDE.fourthGrad_apply]
  have hswap1 : PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
      (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x =
      PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j
        (PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f))) x :=
    PaperLib.Analysis.PDE.partialDeriv_comm
      (contDiff_partialDeriv (m := 2)
        (contDiff_partialDeriv (m := 3) hf (by norm_num) j)
        (by norm_num) i).contDiffAt
      j i
  have hswap2 : PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv i
      (PaperLib.Analysis.PDE.partialDeriv j f)) =
      PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j
        (PaperLib.Analysis.PDE.partialDeriv j f)) := by
    funext y
    exact PaperLib.Analysis.PDE.partialDeriv_comm
      ((contDiff_partialDeriv (m := 3) hf (by norm_num) j).of_le (by norm_num)).contDiffAt j i
  rw [hswap1, hswap2]

end IntegrationByParts

/-! ### Gradient Interpolation Inequality in $H^2_0(\Omega)$ and Coordinate Splitting -/

section InterpolationAndSplitting

variable {d : ℕ}

private theorem norm_gradient_sq_le_of_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.gradient (Wkp.lowerOrder 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))‖ ^ 2 ≤
      ‖Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ *
        √((d : ℝ) * biharmonicForm Ω (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) := by
  set u := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ
  have hφ_cd2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff.of_le (by simp)
  have hval_ae : (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae 2 φ
  have hgrad_eq :
      W1p.gradient (Wkp.lowerOrder 1 u) = gradientTestFunctionLp (mu := volume) 2 φ := by
    rw [← Wkp.firstOrder_one u, Wkp.firstOrder_succ, Wkp.lowerOrder_ofTestFunctionₗ 1 φ,
      Wkp.firstOrder_zero]
    have h1 : Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 1 φ =
        W1p.ofTestFunctionₗ volume Ω 2 φ :=
      congrArg (fun f : 𝓓(Ω, ℝ) →ₗ[ℝ] W1p volume Ω 2 ↦ f φ) Wkp.ofTestFunctionₗ_one
    exact (congrArg W1p.gradient h1).trans (W1p.gradient_ofTestFunctionₗ φ)
  have hgrad_ae : (W1p.gradient (Wkp.lowerOrder 1 u) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [hgrad_eq]
    exact gradientTestFunctionLp_apply_ae 2 φ
  have hp2_ae : ∀ i j : Fin d, (partialDeriv2 Ω i j u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)]
      fun x ↦ PaperLib.Analysis.PDE.partialDeriv i
        (PaperLib.Analysis.PDE.partialDeriv j (φ : _ → ℝ)) x := by
    intro i j
    filter_upwards [partialDeriv2_ae_eq Ω i j u,
      iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 φ] with x hx1 hx2
    rw [hx1, Wkp.iteratedGradient_ofTestFunctionₗ, hx2, iteratedGradientTestFunction_def,
      inner_iteratedGradientChain_one_eq_partialDeriv hφ_cd2 i j x]
  have hgrad_int : ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hnorm_eq : ∫ x in (Ω : Set _), ‖W1p.gradient (Wkp.lowerOrder 1 u) x‖ ^ 2 =
        ∫ x in (Ω : Set _), ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x,
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [real_inner_self_eq_norm_sq]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) hx
    rw [hnorm_eq]
    have hgrad_supp : ∫ x in (Ω : Set _),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
        ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hzero : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            have hmem' : x ∈ tsupport (iteratedGradientChain (φ : _ → ℝ) 0) := by
              rwa [iteratedGradientChain_zero]
            exact hx (φ.tsupport_subset (tsupport_iteratedGradientChain_subset _ 0 hmem'))
        simp [hzero]
    rw [hgrad_supp, setIntegral_eq_integral_of_tsupport_subset φ.tsupport_subset]
    exact integral_inner_gradient_eq_neg_integral_mul_laplacian hφ_cd2 hφ_cd1 φ.hasCompactSupport
  have hΔ_mem : MemLp (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hφ_cd2.continuous_laplacian.memLp_of_hasCompactSupport
      φ.hasCompactSupport.laplacian).restrict (s := (Ω : Set (EuclideanSpace ℝ (Fin d))))
  set ΔLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hΔ_mem.toLp _
  have hΔ_bound : ‖ΔLp‖ ^ 2 ≤ (d : ℝ) * biharmonicForm Ω u := by
    rw [MemLp.norm_toLp_sq, biharmonicForm_eq_sum_norm_sq]
    have hdiag_le : ∑ i : Fin d, ‖partialDeriv2 Ω i i u‖ ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, ‖partialDeriv2 Ω i j u‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun j ↦ ‖partialDeriv2 Ω i j u‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg d))
    have hint_ii : ∀ i : Fin d,
        Integrable (fun x ↦ ‖partialDeriv2 Ω i i u x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
      fun i ↦ (Lp.memLp (partialDeriv2 Ω i i u)).integrable_norm_rpow (by norm_num) (by norm_num)
        |>.congr (ae_of_all _ fun _ ↦ by simp)
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_ii i, ← integral_const_mul]
    refine integral_mono_ae
      (hΔ_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        |>.congr (ae_of_all _ fun _ ↦ by simp))
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint_ii i).const_mul (d : ℝ)) ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ hp2_ae i i] with x hx
    rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hφ_cd2.contDiffAt,
      Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ : Fin d ↦ (1 : ℝ))
      (fun i ↦ PaperLib.Analysis.PDE.partialDeriv i
        (PaperLib.Analysis.PDE.partialDeriv i (φ : _ → ℝ)) x)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx i, Real.norm_eq_abs, sq_abs]
  have hinner_eq : -∫ x in (Ω : Set _), (φ : _ → ℝ) x * Δ (φ : _ → ℝ) x =
      -⟪Wkp.value 2 u, ΔLp⟫_ℝ := by
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hval_ae, hΔ_mem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  calc
    ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2
      = -⟪Wkp.value 2 u, ΔLp⟫_ℝ := hgrad_int.trans hinner_eq
    _ ≤ |⟪Wkp.value 2 u, ΔLp⟫_ℝ| := neg_le_abs _
    _ ≤ ‖Wkp.value 2 u‖ * ‖ΔLp‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Wkp.value 2 u‖ * √((d : ℝ) * biharmonicForm Ω u) := by
        gcongr
        calc ‖ΔLp‖ = √(‖ΔLp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √((d : ℝ) * biharmonicForm Ω u) := Real.sqrt_le_sqrt hΔ_bound

/-- **$H^2_0$ gradient interpolation inequality (multiplicative form)**: for every
`u ∈ H²₀(Ω)`, `‖∇u‖²_{L²(Ω)} ≤ ‖u‖_{L²(Ω)} * √(d * biharmonicForm Ω u)`. -/
theorem norm_gradient_sq_le_mul_sqrt_of_mem_wkp0Submodule
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : Wkp volume Ω 2 2}
    (hu : u ∈ wkp0Submodule volume Ω 2 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 ≤
      ‖Wkp.value 2 u‖ * √((d : ℝ) * biharmonicForm Ω u) := by
  have hgrad_fun : (fun w : Wkp volume Ω 2 2 ↦ W1p.gradient (Wkp.lowerOrder 1 w)) =
      (W1p.gradientL.comp (Wkp.firstOrderL 1)) := by
    funext w
    rw [ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply, W1p.gradientL_apply,
      Wkp.firstOrder_one]
  have hcont_lhs : Continuous fun w : Wkp volume Ω 2 2 ↦
      ‖W1p.gradient (Wkp.lowerOrder 1 w)‖ ^ 2 := by
    rw [show (fun w : Wkp volume Ω 2 2 ↦ ‖W1p.gradient (Wkp.lowerOrder 1 w)‖ ^ 2) =
      fun w ↦ ‖(W1p.gradientL.comp (Wkp.firstOrderL 1)) w‖ ^ 2 by
        funext w; rw [congrFun hgrad_fun w]]
    exact ((W1p.gradientL.comp (Wkp.firstOrderL 1)).continuous.norm).pow 2
  have hcont_form : Continuous fun w : Wkp volume Ω 2 2 ↦ biharmonicForm Ω w := by
    have heq : (fun w : Wkp volume Ω 2 2 ↦ biharmonicForm Ω w) =
        fun w ↦ ∑ i : Fin d, ∑ j : Fin d, ‖partialDeriv2 Ω i j w‖ ^ 2 :=
      funext (biharmonicForm_eq_sum_norm_sq Ω)
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((partialDeriv2L Ω i j).continuous.norm).pow 2
  have hcont_val : Continuous fun w : Wkp volume Ω 2 2 ↦ ‖Wkp.value 2 w‖ := by
    have heq : (fun w : Wkp volume Ω 2 2 ↦ ‖Wkp.value 2 w‖) = fun w ↦ ‖Wkp.valueL 2 w‖ := by
      funext w; rw [Wkp.valueL_apply]
    rw [heq]
    exact (Wkp.valueL 2).continuous.norm
  have hcont_rhs : Continuous fun w : Wkp volume Ω 2 2 ↦
      ‖Wkp.value 2 w‖ * √((d : ℝ) * biharmonicForm Ω w) :=
    hcont_val.mul (Real.continuous_sqrt.comp (continuous_const.mul hcont_form))
  exact wkp0Submodule_subset_of_isClosed 2 (isClosed_le hcont_lhs hcont_rhs)
    (fun φ ↦ norm_gradient_sq_le_of_testFunction φ) hu

/-- **$H^2_0$ gradient interpolation inequality (additive AM–GM form)**: for every
`u ∈ H²₀(Ω)`, `‖∇u‖²_{L²(Ω)} ≤ (1 / 2) * ‖u‖²_{L²(Ω)} + (d / 2) * biharmonicForm Ω u`. -/
theorem norm_gradient_sq_le_of_mem_wkp0Submodule
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : Wkp volume Ω 2 2}
    (hu : u ∈ wkp0Submodule volume Ω 2 2) :
    ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Wkp.value 2 u‖ ^ 2 + ((d : ℝ) / 2) * biharmonicForm Ω u := by
  have hmul := norm_gradient_sq_le_mul_sqrt_of_mem_wkp0Submodule hu
  have hsq : (√((d : ℝ) * biharmonicForm Ω u)) ^ 2 = (d : ℝ) * biharmonicForm Ω u :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (biharmonicForm_nonneg Ω u))
  have ham : ‖Wkp.value 2 u‖ * √((d : ℝ) * biharmonicForm Ω u) ≤
      (1 / 2 : ℝ) * ‖Wkp.value 2 u‖ ^ 2 +
        (1 / 2 : ℝ) * (√((d : ℝ) * biharmonicForm Ω u)) ^ 2 := by
    nlinarith [sq_nonneg (‖Wkp.value 2 u‖ - √((d : ℝ) * biharmonicForm Ω u))]
  linarith

/-- Linear isometric equivalence splitting off the first coordinate of `EuclideanSpace ℝ (Fin d)`
for `1 ≤ d`: `x ↦ (x₀, (x₁, ..., x_{d-1})) ∈ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))`. -/
def euclideanSplitEquiv {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) where
  toFun x :=
    WithLp.toLp 2 (x ⟨0, hd⟩, WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.1 + 1, by omega⟩)
  invFun y :=
    WithLp.toLp 2 fun i : Fin d ↦
      if h : i.1 = 0 then (WithLp.ofLp y).1
      else (WithLp.ofLp y).2 ⟨i.1 - 1, by omega⟩
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  left_inv x := by
    ext i
    by_cases h : i.1 = 0
    · simp only [h, ↓reduceDIte]
      have hi : (⟨0, hd⟩ : Fin d) = i := Fin.ext h.symm
      rw [hi]
    · simp only [h, ↓reduceDIte]
      have hi : (⟨i.1 - 1 + 1, by omega⟩ : Fin d) = i := Fin.ext (Nat.sub_add_cancel (by omega))
      rw [hi]
  right_inv y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsplit : ∑ i : Fin d, (x i) ^ 2 =
        (x ⟨0, hd⟩) ^ 2 + ∑ i : Fin (d - 1), (x ⟨i.1 + 1, by omega⟩) ^ 2 := by
      cases d with
      | zero => omega
      | succ m =>
        rw [Fin.sum_univ_succ]
        rfl
    exact hsplit.symm

theorem euclideanSplitEquiv_def {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanSplitEquiv hd x =
      WithLp.toLp 2 (x ⟨0, hd⟩, WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.1 + 1, by omega⟩) := rfl

@[simp, grind =]
theorem euclideanSplitEquiv_apply_fst {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanSplitEquiv hd x).fst = x ⟨0, hd⟩ := rfl

@[simp, grind =]
theorem euclideanSplitEquiv_apply_snd {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d - 1)) :
    (euclideanSplitEquiv hd x).snd i = x ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem euclideanSplitEquiv_symm_apply_zero {d : ℕ} (hd : 1 ≤ d)
    (y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    (euclideanSplitEquiv hd).symm y ⟨0, hd⟩ = y.fst := by
  have h := euclideanSplitEquiv_apply_fst hd ((euclideanSplitEquiv hd).symm y)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

@[simp, grind =]
theorem euclideanSplitEquiv_symm_apply_succ {d : ℕ} (hd : 1 ≤ d)
    (y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (i : Fin (d - 1)) :
    (euclideanSplitEquiv hd).symm y ⟨i.1 + 1, by omega⟩ = y.snd i := by
  have h := euclideanSplitEquiv_apply_snd hd ((euclideanSplitEquiv hd).symm y) i
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

end InterpolationAndSplitting

end Papers.arxiv_2305_18075

end
