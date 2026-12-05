module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Green.ClosedExact
public import Papers.arxiv_2304_13251.PlanarTrace

import PaperLib.Analysis.PDE.Green.HarmonicIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Cesàro Compatibility Integrals and Multiply-Connected Planar Trace Principle

Formalization of Section 2.2 (`ManuscriptArXiv.tex:218-378`)
of `arXiv:2304.13251v1` (*Solution of planar elastic stress problems using stress basis
functions*, Tiwari & Chatterjee):

1. **Cesàro tensor & integrand**: `cesaroCurlStrain` ($I_{ilj}$), all 8 plane components
   `cesaroCurlStrain_plane_values`, and `cesaroIntegrand` ($U_{ij}$).
2. **Plane-strain equilibrium reduction**: `planarTrace_applyMatrix_planeStrainCompliance` and
   `cesaroIntegrand_planeStrain_eq` (`L262-277`).
3. **Closedness & loop-deformation invariance**: `isClosedOneFormOn_cesaroIntegrand`,
   `cesaroIntegral` ($F_i$), and `cesaroIntegral_eq_of_windingNumber_eq` (`L303`).
4. **Closed-loop force evaluation & `L370` sign repair**: `curveTraction`,
   `cesaroIntegral_zero_decomposition`, `cesaroIntegral_F1a`, `cesaroIntegral_F1b`,
   `cesaroIntegral_F1_eq` ($F_1 = -((1+\nu)/Y) \oint \tau_{r2}$), repaired `cesaroIntegral_F2_eq`
   ($F_2 = +((1+\nu)/Y) \oint \tau_{r1}$), explicit punctured-plane sign witness
   `cesaroIntegral_F2_sign_witness`, and `cesaroIntegral_eq_zero_of_net_force_zero`.
5. **Traction-free Airy potential constancy**: `hasDerivAt_partialDeriv_comp_airyStress` and
   `gradient_airyStress_const_of_curveTraction_eq_zero`.

## Main declarations

`cesaroCurlStrain`, `cesaroCurlStrain_plane_values`, `cesaroIntegrand`,
`cesaroIntegrand_planeStrain_eq`, `isClosedOneFormOn_cesaroIntegrand`, `cesaroIntegral`,
`cesaroIntegral_eq_of_windingNumber_eq`, `curveTraction`, `cesaroIntegral_F1_eq`,
`cesaroIntegral_F2_eq`, `cesaroIntegral_F2_sign_witness`,
`cesaroIntegral_eq_zero_of_net_force_zero`, `gradient_airyStress_const_of_curveTraction_eq_zero`.

## Source correspondence & errata

- `ManuscriptArXiv.tex:218-378`.
- **Erratum (`ManuscriptArXiv.tex:370`)**: Eq. `L370` writes
  `F_2 = c k \oint d(\mu_2) - ((1+\nu)/Y) \oint \tau_{r1}\,ds = -((1+\nu)/Y)\oint \tau_{r1}\,ds`,
  whereas under `n_1 = -t_2, n_2 = t_1` (`L312`) the substitution
  `\sigma_{12} t_1 = \sigma_{11} t_2 + \tau_{r1}` (`L314`) gives
  `+((1+\nu)/Y) \oint \tau_{r1}\,ds`. Formalized with repaired sign `+` in
  `cesaroIntegral_F2_eq` and witnessed on `circleMap 0 1` in `cesaroIntegral_F2_sign_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
open PaperLib.Green TauCeti.Green
open scoped ContDiff InnerProductSpace Real Topology

/-! ### 1. Cesàro Compatibility Tensor, Integrand, and Plane-Strain Simplification -/

section CesaroTensorAndSimplification

/-- Cesàro incompatibility curl tensor
`I_{ilj} = \epsilon_{ij,l} - \epsilon_{lj,i}` (`ManuscriptArXiv.tex`, Eq. `\ref{Iilj}`). -/
def cesaroCurlStrain (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (i l j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDeriv l (fun y ↦ ε y i j) x - partialDeriv i (fun y ↦ ε y l j) x

theorem cesaroCurlStrain_def (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (i l j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    cesaroCurlStrain ε i l j x =
      partialDeriv l (fun y ↦ ε y i j) x - partialDeriv i (fun y ↦ ε y l j) x := by rfl

@[simp, grind =]
theorem cesaroCurlStrain_apply (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (i l j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    cesaroCurlStrain ε i l j x =
      partialDeriv l (fun y ↦ ε y i j) x - partialDeriv i (fun y ↦ ε y l j) x := by rfl

/-- All 8 in-plane values of `cesaroCurlStrain` for a symmetric planar strain field on an open
set `W` (`ManuscriptArXiv.tex:246-251`). -/
theorem cesaroCurlStrain_plane_values
    {ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hε_symm : ∀ y ∈ W, (ε y).IsSymm) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    cesaroCurlStrain ε 0 0 0 x = 0 ∧ cesaroCurlStrain ε 0 0 1 x = 0 ∧
      cesaroCurlStrain ε 0 1 0 x =
        partialDeriv 1 (fun y ↦ ε y 0 0) x - partialDeriv 0 (fun y ↦ ε y 0 1) x ∧
      cesaroCurlStrain ε 0 1 1 x =
        partialDeriv 1 (fun y ↦ ε y 0 1) x - partialDeriv 0 (fun y ↦ ε y 1 1) x ∧
      cesaroCurlStrain ε 1 0 0 x =
        partialDeriv 0 (fun y ↦ ε y 0 1) x - partialDeriv 1 (fun y ↦ ε y 0 0) x ∧
      cesaroCurlStrain ε 1 0 1 x =
        partialDeriv 0 (fun y ↦ ε y 1 1) x - partialDeriv 1 (fun y ↦ ε y 0 1) x ∧
      cesaroCurlStrain ε 1 1 0 x = 0 ∧ cesaroCurlStrain ε 1 1 1 x = 0 := by
  have h10 : partialDeriv 0 (fun y ↦ ε y 1 0) x = partialDeriv 0 (fun y ↦ ε y 0 1) x :=
    partialDeriv_congr_nhds
      (by filter_upwards [hW.mem_nhds hx] with y hy; exact (hε_symm y hy).apply 0 1) 0
  have h10' : partialDeriv 1 (fun y ↦ ε y 1 0) x = partialDeriv 1 (fun y ↦ ε y 0 1) x :=
    partialDeriv_congr_nhds
      (by filter_upwards [hW.mem_nhds hx] with y hy; exact (hε_symm y hy).apply 0 1) 1
  simp only [cesaroCurlStrain_apply, sub_self, h10, h10', and_self]

/-- Cesàro compatibility integrand
`U_{ij}(X, x) = \epsilon_{ij}(x) + \sum_{l=0}^1 (X_l - x_l) I_{ilj}(x)`
(`ManuscriptArXiv.tex`, Eq. `\ref{Iilj}`). -/
def cesaroIntegrand (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (X x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℝ :=
  ε x i j + ∑ l : Fin 2, (X l - x l) * cesaroCurlStrain ε i l j x

theorem cesaroIntegrand_def (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (X x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    cesaroIntegrand ε X x i j =
      ε x i j + ∑ l : Fin 2, (X l - x l) * cesaroCurlStrain ε i l j x := by rfl

@[simp, grind =]
theorem cesaroIntegrand_apply (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (X x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    cesaroIntegrand ε X x i j =
      ε x i j + ∑ l : Fin 2, (X l - x l) * cesaroCurlStrain ε i l j x := by rfl

/-- Planar trace of plane-strain compliance on any symmetric matrix `A`:
`\bar{\epsilon} = ((1 + \nu)(1 - 2\nu) / Y) \bar{\sigma}` (`ManuscriptArXiv.tex:333`). -/
theorem planarTrace_applyMatrix_planeStrainCompliance (Y ν : ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    planarTrace (applyMatrix (planeStrainCompliance Y ν) A) =
      ((1 + ν) * (1 - 2 * ν) / Y) * planarTrace A := by
  have h := applyMatrix_planeStrainCompliance_apply Y ν hA
  rw [planarTrace_apply, planarTrace_apply, h.1, h.2.1]; ring

private lemma partialDeriv_congr_open' {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : ∀ y ∈ W, f y = g y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) (k : Fin 2) :
    partialDeriv k f x = partialDeriv k g x :=
  partialDeriv_congr_nhds (by filter_upwards [hW.mem_nhds hx] with y hy; exact hfg y hy) k

private lemma partialDeriv2_congr_open' {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : ∀ y ∈ W, f y = g y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) (a b : Fin 2) :
    partialDeriv a (partialDeriv b f) x = partialDeriv a (partialDeriv b g) x :=
  partialDeriv_congr_nhds
    (by filter_upwards [hW.mem_nhds hx] with y hy; exact partialDeriv_congr_open' hW hfg hy b) a

private lemma partialDeriv_planarTrace_planeStrain {Y ν : ℝ}
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ_symm : ∀ y ∈ W, (σ y).IsSymm) (hσ_cd : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ σ y i j) W)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) (k : Fin 2) :
    partialDeriv k (fun y ↦ planarTrace (ε y)) x =
      ((1 + ν) * (1 - 2 * ν) / Y) *
        (partialDeriv k (fun y ↦ σ y 0 0) x + partialDeriv k (fun y ↦ σ y 1 1) x) := by
  have hcongr : ∀ y ∈ W, planarTrace (ε y) =
      ((1 + ν) * (1 - 2 * ν) / Y) * (σ y 0 0 + σ y 1 1) := fun y hy ↦ by
    rw [hε y hy, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy),
      planarTrace_apply]
  have hd0 := ((hσ_cd 0 0).differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
  have hd1 := ((hσ_cd 1 1).differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
  rw [partialDeriv_congr_open' hW hcongr hx k,
    partialDeriv_const_mul _ k (hd0.fun_add hd1), partialDeriv_add k hd0 hd1]

/-- **Plane-strain equilibrium reduction of `U_{ij}`** (`ManuscriptArXiv.tex:262-277`):
under `div σ = 0` and `ε = C⁻¹ σ`, all four Cesàro components simplify with
`c = (1 - ν) / (1 - 2ν)` and `\bar{\epsilon} = \epsilon_{00} + \epsilon_{11}`. -/
theorem cesaroIntegrand_planeStrain_eq {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (X : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    let c := (1 - ν) / (1 - 2 * ν)
    cesaroIntegrand ε X x 0 0 =
        ε x 0 0 + (X 1 - x 1) * c * partialDeriv 1 (fun y ↦ planarTrace (ε y)) x ∧
      cesaroIntegrand ε X x 0 1 =
        ε x 0 1 - (X 1 - x 1) * c * partialDeriv 0 (fun y ↦ planarTrace (ε y)) x ∧
      cesaroIntegrand ε X x 1 0 =
        ε x 0 1 - (X 0 - x 0) * c * partialDeriv 1 (fun y ↦ planarTrace (ε y)) x ∧
      cesaroIntegrand ε X x 1 1 =
        ε x 1 1 + (X 0 - x 0) * c * partialDeriv 0 (fun y ↦ planarTrace (ε y)) x := by
  have hσ_symm := (isRegularStressOn_iff.mp hσ).1
  have hσ_cd := (isRegularStressOn_iff.mp hσ).2
  have hε_symm : ∀ y ∈ W, (ε y).IsSymm := fun y hy ↦ by
    rw [hε y hy]; exact applyMatrix_isSymm
      (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).1 (σ y)
  have hcv := cesaroCurlStrain_plane_values hW hε_symm hx
  have hd : ∀ i j, DifferentiableAt ℝ (fun y ↦ σ y i j) x :=
    fun i j ↦ hσ.differentiableAt_entry hW hx i j
  have h00_eq : ∀ y ∈ W, ε y 0 0 =
      ((1 - ν ^ 2) * σ y 0 0 - ν * (1 + ν) * σ y 1 1) / Y := fun y hy ↦ by
    rw [hε y hy]; exact (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).1
  have h11_eq : ∀ y ∈ W, ε y 1 1 =
      ((1 - ν ^ 2) * σ y 1 1 - ν * (1 + ν) * σ y 0 0) / Y := fun y hy ↦ by
    rw [hε y hy]; exact (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).2.1
  have h01_eq : ∀ y ∈ W, ε y 0 1 = ((1 + ν) / Y) * σ y 0 1 := fun y hy ↦ by
    rw [hε y hy]; exact (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).2.2
  have h00 : ∀ k, partialDeriv k (fun y ↦ ε y 0 0) x =
      ((1 - ν ^ 2) * partialDeriv k (fun y ↦ σ y 0 0) x -
        ν * (1 + ν) * partialDeriv k (fun y ↦ σ y 1 1) x) / Y := fun k ↦ by
    rw [partialDeriv_congr_open' hW h00_eq hx k,
      partialDeriv_div_const k Y (((hd 0 0).const_mul _).fun_sub ((hd 1 1).const_mul _)),
      partialDeriv_sub k ((hd 0 0).const_mul _) ((hd 1 1).const_mul _),
      partialDeriv_const_mul _ k (hd 0 0), partialDeriv_const_mul _ k (hd 1 1)]
  have h11 : ∀ k, partialDeriv k (fun y ↦ ε y 1 1) x =
      ((1 - ν ^ 2) * partialDeriv k (fun y ↦ σ y 1 1) x -
        ν * (1 + ν) * partialDeriv k (fun y ↦ σ y 0 0) x) / Y := fun k ↦ by
    rw [partialDeriv_congr_open' hW h11_eq hx k,
      partialDeriv_div_const k Y (((hd 1 1).const_mul _).fun_sub ((hd 0 0).const_mul _)),
      partialDeriv_sub k ((hd 1 1).const_mul _) ((hd 0 0).const_mul _),
      partialDeriv_const_mul _ k (hd 1 1), partialDeriv_const_mul _ k (hd 0 0)]
  have h01 : ∀ k, partialDeriv k (fun y ↦ ε y 0 1) x =
      ((1 + ν) / Y) * partialDeriv k (fun y ↦ σ y 0 1) x := fun k ↦ by
    rw [partialDeriv_congr_open' hW h01_eq hx k, partialDeriv_const_mul _ k (hd 0 1)]
  have hdiv0 := (tensorDiv_fin_two σ x).1
  have hdiv1 := (tensorDiv_fin_two σ x).2
  rw [hdiv x hx, PiLp.zero_apply] at hdiv0 hdiv1
  have h10_0 : partialDeriv 0 (fun y ↦ σ y 1 0) x = partialDeriv 0 (fun y ↦ σ y 0 1) x :=
    partialDeriv_congr_open' hW (fun y hy ↦ (hσ_symm y hy).apply 0 1) hx 0
  have htr0 := partialDeriv_planarTrace_planeStrain hW hσ_symm hσ_cd hε hx 0
  have htr1 := partialDeriv_planarTrace_planeStrain hW hσ_symm hσ_cd hε hx 1
  simp only [cesaroIntegrand_apply, Fin.sum_univ_two, hcv.1, hcv.2.1, hcv.2.2.1,
    hcv.2.2.2.1, hcv.2.2.2.2.1, hcv.2.2.2.2.2.1, hcv.2.2.2.2.2.2.1, hcv.2.2.2.2.2.2.2]
  have hε10 : ε x 1 0 = ε x 0 1 := (hε_symm x hx).apply 0 1
  rw [hε10, h00 1, h01 0, h01 1, h11 0, htr0, htr1]
  have hσ00 : partialDeriv 0 (fun y ↦ σ y 0 0) x = -partialDeriv 1 (fun y ↦ σ y 0 1) x := by
    linarith
  have hσ01 : partialDeriv 0 (fun y ↦ σ y 0 1) x = -partialDeriv 1 (fun y ↦ σ y 1 1) x := by
    linarith
  rw [hσ00, hσ01]
  have h2' : 1 - ν * 2 ≠ 0 := fun h ↦ h2 (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hY, h2, h2'] <;> ring

end CesaroTensorAndSimplification

/-! ### 2. Closedness of `U_{ij}` and Homology Loop-Deformation Invariance -/

section ClosednessAndHomology

private lemma contDiffOn_applyMatrix_planeStrainCompliance {Y ν : ℝ} {m : ℕ}
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hσ : ∀ i j, ContDiffOn ℝ m (fun y ↦ σ y i j) W)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y)) (i j : Fin 2) :
    ContDiffOn ℝ m (fun y ↦ ε y i j) W := by
  have hsum : ContDiffOn ℝ m (fun y ↦
      ∑ k : Fin 2, ∑ l : Fin 2, planeStrainCompliance Y ν i j k l * σ y k l) W :=
    ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
      (contDiffOn_const (c := planeStrainCompliance Y ν i j k l)).mul (hσ k l)
  exact hsum.congr fun y hy ↦ by rw [hε y hy, applyMatrix_apply]

/-- A `C²` planar strain field `ε` gives a `C¹` Cesàro integrand `cesaroIntegrand ε X · i j`. -/
theorem contDiffOn_cesaroIntegrand {ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hε_cd : ∀ a b, ContDiffOn ℝ 2 (fun y ↦ ε y a b) W)
    (X : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun y ↦ cesaroIntegrand ε X y i j) W := by
  have hcd_sum : ContDiffOn ℝ 1 (fun y ↦ ∑ l : Fin 2, (X l - y l) *
      (partialDeriv l (fun w ↦ ε w i j) y - partialDeriv i (fun w ↦ ε w l j) y)) W :=
    ContDiffOn.sum fun l _ ↦
      (contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn
        contDiffOn_id)).mul ((contDiffOn_partialDeriv 1 hW (hε_cd i j) (by norm_num) l).sub
          (contDiffOn_partialDeriv 1 hW (hε_cd l j) (by norm_num) i))
  exact (((hε_cd i j).of_le (by norm_num)).add hcd_sum).congr fun y _ ↦ cesaroIntegrand_apply ..

private lemma differentiableAt_coord_sub (X : EuclideanSpace ℝ (Fin 2)) (l : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (fun y ↦ X l - y l) x :=
  (differentiableAt_const (X l)).fun_sub (EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt

private lemma partialDeriv_coord_sub (X : EuclideanSpace ℝ (Fin 2)) (l k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv k (fun y ↦ X l - y l) x = if l = k then (-1 : ℝ) else 0 := by
  have hd := (hasFDerivAt_const (X l) x).fun_sub (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt
  change partialDeriv k (fun y ↦ X l - EuclideanSpace.proj (𝕜 := ℝ) l y) x = _
  rw [partialDeriv_def, hd.fderiv]
  fin_cases l <;> fin_cases k <;> simp

/-- **Closedness of the Cesàro `1`-forms on multiply-connected planar domains**:
whenever `σ` is `C²`, divergence-free, and `\Delta \bar{\sigma} = 0` on open `W ⊆ ℝ²`, both rows
`(U_{i0}, U_{i1})` pull back to closed planar `1`-forms on `e '' W`. -/
theorem isClosedOneFormOn_cesaroIntegrand {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ_symm : ∀ y ∈ W, (σ y).IsSymm)
    (hσ_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ σ y i j) W)
    (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hΔ : ∀ y ∈ W, Δ (fun z ↦ planarTrace (σ z)) y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (X : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    IsClosedOneFormOn
      (fun z ↦ cesaroIntegrand ε X (euclideanPlaneEquivComplex.symm z) i 0)
      (fun z ↦ cesaroIntegrand ε X (euclideanPlaneEquivComplex.symm z) i 1)
      (euclideanPlaneEquivComplex '' W) := by
  have hσ_reg : IsRegularStressOn σ W :=
    isRegularStressOn_iff.mpr ⟨hσ_symm, fun a b ↦ (hσ_cd a b).of_le (by norm_num)⟩
  have hε_cd : ∀ a b, ContDiffOn ℝ 2 (fun y ↦ ε y a b) W :=
    contDiffOn_applyMatrix_planeStrainCompliance hσ_cd hε
  have htr_ε_cd : ContDiffOn ℝ 2 (fun y ↦ planarTrace (ε y)) W :=
    ((hε_cd 0 0).add (hε_cd 1 1)).congr fun y _ ↦ planarTrace_apply _
  have htr_σ_cd : ContDiffOn ℝ 2 (fun y ↦ planarTrace (σ y)) W :=
    ((hσ_cd 0 0).add (hσ_cd 1 1)).congr fun y _ ↦ planarTrace_apply _
  have hpd_tr_cd : ∀ k, ContDiffOn ℝ 1 (fun y ↦ partialDeriv k (fun w ↦ planarTrace (ε w)) y) W :=
    fun k ↦ contDiffOn_partialDeriv 1 hW htr_ε_cd (by norm_num) k
  refine isClosedOneFormOn_comp_euclideanPlaneEquivComplex_symm hW
    (contDiffOn_cesaroIntegrand hW hε_cd X i 0) (contDiffOn_cesaroIntegrand hW hε_cd X i 1)
    fun x hx ↦ ?_
  have hΔε : Δ (fun y ↦ planarTrace (ε y)) x = 0 := by
    have hcongr : ∀ y ∈ W, planarTrace (ε y) =
        ((1 + ν) * (1 - 2 * ν) / Y) * planarTrace (σ y) := fun y hy ↦ by
      rw [hε y hy, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy)]
    have htr_ε_at := (htr_ε_cd x hx).contDiffAt (hW.mem_nhds hx)
    have htr_σ_at := (htr_σ_cd x hx).contDiffAt (hW.mem_nhds hx)
    rw [laplacian_fin_two htr_ε_at, partialDeriv2_congr_open' hW hcongr hx 0 0,
      partialDeriv2_congr_open' hW hcongr hx 1 1]
    have hm0 : partialDeriv 0 (partialDeriv 0 (fun y ↦ ((1 + ν) * (1 - 2 * ν) / Y) *
          planarTrace (σ y))) x =
        ((1 + ν) * (1 - 2 * ν) / Y) *
          partialDeriv 0 (partialDeriv 0 (fun y ↦ planarTrace (σ y))) x := by
      have hev : partialDeriv 0 (fun y ↦ ((1 + ν) * (1 - 2 * ν) / Y) * planarTrace (σ y)) =ᶠ[𝓝 x]
          fun y ↦ ((1 + ν) * (1 - 2 * ν) / Y) *
            partialDeriv 0 (fun w ↦ planarTrace (σ w)) y := by
        filter_upwards [hW.mem_nhds hx] with y hy
        exact partialDeriv_const_mul _ 0
          (differentiableAt_of_isOpen hW (htr_σ_cd.of_le (by norm_num)) hy)
      have h0d := differentiableAt_of_isOpen hW
        (contDiffOn_partialDeriv 1 hW htr_σ_cd (by norm_num) 0) hx
      rw [partialDeriv_congr_nhds hev 0, partialDeriv_const_mul _ 0 h0d]
    have hm1 : partialDeriv 1 (partialDeriv 1 (fun y ↦ ((1 + ν) * (1 - 2 * ν) / Y) *
          planarTrace (σ y))) x =
        ((1 + ν) * (1 - 2 * ν) / Y) *
          partialDeriv 1 (partialDeriv 1 (fun y ↦ planarTrace (σ y))) x := by
      have hev : partialDeriv 1 (fun y ↦ ((1 + ν) * (1 - 2 * ν) / Y) * planarTrace (σ y)) =ᶠ[𝓝 x]
          fun y ↦ ((1 + ν) * (1 - 2 * ν) / Y) *
            partialDeriv 1 (fun w ↦ planarTrace (σ w)) y := by
        filter_upwards [hW.mem_nhds hx] with y hy
        exact partialDeriv_const_mul _ 1
          (differentiableAt_of_isOpen hW (htr_σ_cd.of_le (by norm_num)) hy)
      have h1d := differentiableAt_of_isOpen hW
        (contDiffOn_partialDeriv 1 hW htr_σ_cd (by norm_num) 1) hx
      rw [partialDeriv_congr_nhds hev 1, partialDeriv_const_mul _ 1 h1d]
    rw [hm0, hm1, ← mul_add, ← laplacian_fin_two htr_σ_at, hΔ x hx, mul_zero]
  set c := (1 - ν) / (1 - 2 * ν)
  have hε_symm : ∀ y ∈ W, (ε y).IsSymm := fun y hy ↦ by
    rw [hε y hy]; exact applyMatrix_isSymm
      (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).1 (σ y)
  have hcv := cesaroCurlStrain_plane_values hW hε_symm hx
  have heq := fun (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ W) ↦
    cesaroIntegrand_planeStrain_eq hY h2 hW hσ_reg hdiv hε X hy
  have heq_x := heq x hx
  have hd_lin : ∀ l : Fin 2, DifferentiableAt ℝ (fun y ↦ X l - y l) x := fun l ↦
    (differentiableAt_const _).fun_sub ((EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt)
  have hd_tr : ∀ k : Fin 2,
      DifferentiableAt ℝ (fun y ↦ c * partialDeriv k (fun w ↦ planarTrace (ε w)) y) x := fun k ↦
    (differentiableAt_of_isOpen hW (hpd_tr_cd k) hx).const_mul c
  have hd_ε : ∀ a b : Fin 2, DifferentiableAt ℝ (fun y ↦ ε y a b) x := fun a b ↦
    differentiableAt_of_isOpen hW ((hε_cd a b).of_le (by norm_num)) hx
  have hΔ_exp : partialDeriv 0 (partialDeriv 0 (fun w ↦ planarTrace (ε w))) x +
      partialDeriv 1 (partialDeriv 1 (fun w ↦ planarTrace (ε w))) x = 0 := by
    rw [← laplacian_fin_two ((htr_ε_cd x hx).contDiffAt (hW.mem_nhds hx)), hΔε]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have h01_f : ∀ y ∈ W, cesaroIntegrand ε X y 0 1 =
        ε y 0 1 - (X 1 - y 1) * (c * partialDeriv 0 (fun w ↦ planarTrace (ε w)) y) :=
      fun y hy ↦ by rw [(heq y hy).2.1, mul_assoc]
    have h00_f : ∀ y ∈ W, cesaroIntegrand ε X y 0 0 =
        ε y 0 0 + (X 1 - y 1) * (c * partialDeriv 1 (fun w ↦ planarTrace (ε w)) y) :=
      fun y hy ↦ by rw [(heq y hy).1, mul_assoc]
    rw [partialDeriv_congr_open' hW h01_f hx 0, partialDeriv_congr_open' hW h00_f hx 1,
      partialDeriv_sub 0 (hd_ε 0 1) ((hd_lin 1).fun_mul (hd_tr 0)),
      partialDeriv_add 1 (hd_ε 0 0) ((hd_lin 1).fun_mul (hd_tr 1)),
      partialDeriv_mul 0 (hd_lin 1) (hd_tr 0), partialDeriv_mul 1 (hd_lin 1) (hd_tr 1),
      partialDeriv_coord_sub X 1 0 x, partialDeriv_coord_sub X 1 1 x,
      partialDeriv_const_mul c 0 (differentiableAt_of_isOpen hW (hpd_tr_cd 0) hx),
      partialDeriv_const_mul c 1 (differentiableAt_of_isOpen hW (hpd_tr_cd 1) hx)]
    have hcurl_ε : partialDeriv 1 (fun y ↦ ε y 0 0) x - partialDeriv 0 (fun y ↦ ε y 0 1) x =
        c * partialDeriv 1 (fun y ↦ planarTrace (ε y)) x := by
      have h0 := heq_x.1
      rw [cesaroIntegrand_apply, Fin.sum_univ_two, hcv.1, hcv.2.2.1] at h0
      simp only [mul_zero, zero_add] at h0
      by_cases hX1 : X 1 - x 1 = 0
      · let X' : EuclideanSpace ℝ (Fin 2) := x + EuclideanSpace.single 1 (1 : ℝ)
        have h1 := (cesaroIntegrand_planeStrain_eq hY h2 hW hσ_reg hdiv hε X' hx).1
        rw [cesaroIntegrand_apply, Fin.sum_univ_two, hcv.1, hcv.2.2.1] at h1
        have hs0 : X' 0 - x 0 = 0 := by simp [X']
        have hs1 : X' 1 - x 1 = 1 := by simp [X']
        rw [hs0, hs1] at h1; linarith
      · have h1 : (X 1 - x 1) * (partialDeriv 1 (fun y ↦ ε y 0 0) x -
            partialDeriv 0 (fun y ↦ ε y 0 1) x) =
            (X 1 - x 1) * (c * partialDeriv 1 (fun y ↦ planarTrace (ε y)) x) := by linarith
        exact mul_left_cancel₀ hX1 h1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    linear_combination -hcurl_ε - (X 1 - x 1) * c * hΔ_exp
  · have h11_f : ∀ y ∈ W, cesaroIntegrand ε X y 1 1 =
        ε y 1 1 + (X 0 - y 0) * (c * partialDeriv 0 (fun w ↦ planarTrace (ε w)) y) :=
      fun y hy ↦ by rw [(heq y hy).2.2.2, mul_assoc]
    have h10_f : ∀ y ∈ W, cesaroIntegrand ε X y 1 0 =
        ε y 0 1 - (X 0 - y 0) * (c * partialDeriv 1 (fun w ↦ planarTrace (ε w)) y) :=
      fun y hy ↦ by rw [(heq y hy).2.2.1, mul_assoc]
    rw [partialDeriv_congr_open' hW h11_f hx 0, partialDeriv_congr_open' hW h10_f hx 1,
      partialDeriv_add 0 (hd_ε 1 1) ((hd_lin 0).fun_mul (hd_tr 0)),
      partialDeriv_sub 1 (hd_ε 0 1) ((hd_lin 0).fun_mul (hd_tr 1)),
      partialDeriv_mul 0 (hd_lin 0) (hd_tr 0), partialDeriv_mul 1 (hd_lin 0) (hd_tr 1),
      partialDeriv_coord_sub X 0 0 x, partialDeriv_coord_sub X 0 1 x,
      partialDeriv_const_mul c 0 (differentiableAt_of_isOpen hW (hpd_tr_cd 0) hx),
      partialDeriv_const_mul c 1 (differentiableAt_of_isOpen hW (hpd_tr_cd 1) hx)]
    have hcurl_ε : partialDeriv 1 (fun y ↦ ε y 0 1) x - partialDeriv 0 (fun y ↦ ε y 1 1) x =
        -c * partialDeriv 0 (fun y ↦ planarTrace (ε y)) x := by
      let X' : EuclideanSpace ℝ (Fin 2) := x + EuclideanSpace.single 1 (1 : ℝ)
      have h1 := (cesaroIntegrand_planeStrain_eq hY h2 hW hσ_reg hdiv hε X' hx).2.1
      rw [cesaroIntegrand_apply, Fin.sum_univ_two, hcv.2.1, hcv.2.2.2.1] at h1
      have hs0 : X' 0 - x 0 = 0 := by simp [X']
      have hs1 : X' 1 - x 1 = 1 := by simp [X']
      rw [hs0, hs1] at h1; linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    linear_combination -hcurl_ε + (X 0 - x 0) * c * hΔ_exp

/-- The `i`-th Cesàro compatibility loop integral
`F_i = \int_a^b (U_{i0}(\gamma(t)) \dot{\gamma}_1(t) + U_{i1}(\gamma(t)) \dot{\gamma}_2(t))\,dt`
(`ManuscriptArXiv.tex`, Eq. `\ref{Ii}`). -/
def cesaroIntegral (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) (γ : ℝ → ℂ) (a b : ℝ) (i : Fin 2) : ℝ :=
  ∫ t in a..b, circulationFun
    (fun z ↦ cesaroIntegrand ε X (euclideanPlaneEquivComplex.symm z) i 0)
    (fun z ↦ cesaroIntegrand ε X (euclideanPlaneEquivComplex.symm z) i 1) γ t

theorem cesaroIntegral_def (ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) (γ : ℝ → ℂ) (a b : ℝ) (i : Fin 2) :
    cesaroIntegral ε X γ a b i = ∫ t in a..b, circulationFun
      (fun z ↦ cesaroIntegrand ε X (euclideanPlaneEquivComplex.symm z) i 0)
      (fun z ↦ cesaroIntegrand ε X (euclideanPlaneEquivComplex.symm z) i 1) γ t := by rfl

/-- **Homology loop-deformation invariance (`ManuscriptArXiv.tex:303`)**:
any two closed AC loops `γ₁, γ₂` in `e '' W` surrounding the same holes (equal winding numbers
outside `e '' W`) yield the exact same Cesàro integral `F_i`. -/
theorem cesaroIntegral_eq_of_windingNumber_eq {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ_symm : ∀ y ∈ W, (σ y).IsSymm)
    (hσ_cd : ∀ i j : Fin 2, ContDiffOn ℝ 2 (fun y ↦ σ y i j) W)
    (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hΔ : ∀ y ∈ W, Δ (fun z ↦ planarTrace (σ z)) y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (X : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hγ₁ : AbsolutelyContinuousOnInterval γ₁ a₁ b₁) (hcl₁ : γ₁ a₁ = γ₁ b₁)
    (htr₁ : γ₁ '' uIcc a₁ b₁ ⊆ euclideanPlaneEquivComplex '' W)
    (hγ₂ : AbsolutelyContinuousOnInterval γ₂ a₂ b₂) (hcl₂ : γ₂ a₂ = γ₂ b₂)
    (htr₂ : γ₂ '' uIcc a₂ b₂ ⊆ euclideanPlaneEquivComplex '' W)
    (hwind : ∀ z ∉ euclideanPlaneEquivComplex '' W,
      TauCeti.Contour.windingNumber γ₁ a₁ b₁ z = TauCeti.Contour.windingNumber γ₂ a₂ b₂ z) :
    cesaroIntegral ε X γ₁ a₁ b₁ i = cesaroIntegral ε X γ₂ a₂ b₂ i := by
  let e := euclideanPlaneEquivComplex
  have hε_cd := contDiffOn_applyMatrix_planeStrainCompliance hσ_cd hε
  have hU := isOpen_image_euclideanPlaneEquivComplex hW
  have hsub : MapsTo e.symm (e '' W) W := by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply]
  have hP := (contDiffOn_cesaroIntegrand hW hε_cd X i 0).comp
    e.symm.toContinuousLinearEquiv.contDiff.contDiffOn hsub
  have hQ := (contDiffOn_cesaroIntegrand hW hε_cd X i 1).comp
    e.symm.toContinuousLinearEquiv.contDiff.contDiffOn hsub
  exact integral_circulationFun_eq_of_windingNumber_eq hU hP hQ
    (isClosedOneFormOn_cesaroIntegrand hY h2 hW hσ_symm hσ_cd hdiv hΔ hε X i)
    hγ₁ hcl₁ htr₁ hγ₂ hcl₂ htr₂ hwind

end ClosednessAndHomology

/-! ### 3. Curve Traction, Closed-Loop Cesàro Integrals (`F₁`, Repaired `F₂`), and Sign Witness -/

section CurveTractionAndClosedLoop

/-- Boundary traction density along a parameterized plane curve `γ : ℝ → ℂ` using the rotated
normal `n ds = (-dx_2, dx_1) = (Complex.I * deriv γ t) dt` (`ManuscriptArXiv.tex:308-315`). -/
def curveTraction (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ℝ → ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (σ (euclideanPlaneEquivComplex.symm (γ t))).toEuclideanLin
    (euclideanPlaneEquivComplex.symm (Complex.I * deriv γ t))

theorem curveTraction_def (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ℝ → ℂ) (t : ℝ) :
    curveTraction σ γ t = (σ (euclideanPlaneEquivComplex.symm (γ t))).toEuclideanLin
      (euclideanPlaneEquivComplex.symm (Complex.I * deriv γ t)) := by rfl

@[simp, grind =]
theorem curveTraction_apply (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ℝ → ℂ) (t : ℝ) (i : Fin 2) :
    curveTraction σ γ t i =
      σ (euclideanPlaneEquivComplex.symm (γ t)) i 0 * (-(deriv γ t).im) +
        σ (euclideanPlaneEquivComplex.symm (γ t)) i 1 * (deriv γ t).re := by
  change ((σ (euclideanPlaneEquivComplex.symm (γ t))).mulVec
    (euclideanPlaneEquivComplex.symm (Complex.I * deriv γ t)).ofLp) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, euclideanPlaneEquivComplex_symm_apply]

theorem curveTraction_eq_circulationFun
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ → ℂ) (t : ℝ) (i : Fin 2) :
    curveTraction σ γ t i = circulationFun
      (fun z ↦ σ (euclideanPlaneEquivComplex.symm z) i 1)
      (fun z ↦ -σ (euclideanPlaneEquivComplex.symm z) i 0) γ t := by
  rw [curveTraction_apply, circulationFun_eq_oneForm, oneForm_apply]; ring

theorem intervalIntegrable_curveTraction
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hσ : ContinuousOn σ W)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W) (i : Fin 2) :
    IntervalIntegrable (fun t ↦ curveTraction σ γ t i) volume a b := by
  let e := euclideanPlaneEquivComplex
  have hsub : MapsTo e.symm (γ '' uIcc a b) W := by
    rintro z hz; obtain ⟨x, hx, hzx⟩ := htr hz; rwa [← hzx, e.symm_apply_apply]
  have hcomp : ContinuousOn (fun z ↦ σ (e.symm z)) (γ '' uIcc a b) :=
    hσ.comp e.symm.continuous.continuousOn hsub
  have hentry : ∀ j : Fin 2, ContinuousOn (fun z ↦ σ (e.symm z) i j) (γ '' uIcc a b) := fun j ↦
    ((continuous_apply j).comp (continuous_apply i) :
      Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j).comp_continuousOn hcomp
  simp_rw [curveTraction_eq_circulationFun]
  exact hγ.intervalIntegrable_circulationFun (hentry 1) (hentry 0).neg

private lemma continuousOn_entry_comp_symm
    {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hM : ∀ i j, ContinuousOn (fun y ↦ M y i j) W)
    (i j : Fin 2) :
    ContinuousOn (fun z ↦ M (euclideanPlaneEquivComplex.symm z) i j)
      (euclideanPlaneEquivComplex '' W) :=
  (hM i j).comp euclideanPlaneEquivComplex.symm.continuous.continuousOn
    (by rintro z ⟨x, hx, rfl⟩; rwa [euclideanPlaneEquivComplex.symm_apply_apply])

private lemma hasPlanarPotentialOn_comp_symm {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W) :
    HasPlanarPotentialOn (partialDeriv 0 f ∘ euclideanPlaneEquivComplex.symm)
      (partialDeriv 1 f ∘ euclideanPlaneEquivComplex.symm)
      (f ∘ euclideanPlaneEquivComplex.symm) (euclideanPlaneEquivComplex '' W) := by
  let e := euclideanPlaneEquivComplex
  refine hasPlanarPotentialOn_iff_fderiv_apply.mpr ?_
  rintro z ⟨x, hx, rfl⟩
  have hx' : e.symm (e x) ∈ W := by rw [e.symm_apply_apply]; exact hx
  refine ⟨(differentiableAt_of_isOpen hW hf hx').comp (e x)
      e.symm.toContinuousLinearEquiv.differentiableAt, ?_, ?_⟩
  · rw [fderiv_comp_euclideanPlaneEquivComplex_symm_one]; rfl
  · rw [fderiv_comp_euclideanPlaneEquivComplex_symm_I]; rfl

/-- **Decomposition `F₁ = F₁a + F₁b` (`ManuscriptArXiv.tex`, Eq. `\ref{kamini}`)**. -/
theorem cesaroIntegral_zero_decomposition {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (X : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W) :
    let e := euclideanPlaneEquivComplex
    let c := (1 - ν) / (1 - 2 * ν)
    cesaroIntegral ε X γ a b 0 =
      (∫ t in a..b, circulationFun (fun z ↦ ε (e.symm z) 0 0) (fun z ↦ ε (e.symm z) 0 1) γ t) +
        ∫ t in a..b, circulationFun
          (fun z ↦ c * (X 1 - (e.symm z) 1) *
            partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z))
          (fun z ↦ -(c * (X 1 - (e.symm z) 1) *
            partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z)))
          γ t := by
  dsimp only
  let e := euclideanPlaneEquivComplex; let c := (1 - ν) / (1 - 2 * ν)
  have hσ_cd := (isRegularStressOn_iff.mp hσ).2
  have hε_cd := contDiffOn_applyMatrix_planeStrainCompliance hσ_cd hε
  have hε_cont : ∀ i j, ContinuousOn (fun y ↦ ε y i j) W := fun i j ↦ (hε_cd i j).continuousOn
  have htr_cd : ContDiffOn ℝ 1 (fun y ↦ planarTrace (ε y)) W :=
    ((hε_cd 0 0).add (hε_cd 1 1)).congr fun _ _ ↦ planarTrace_apply _
  have hp_tr : ∀ k, ContinuousOn (fun y ↦ partialDeriv k (fun w ↦ planarTrace (ε w)) y) W :=
    fun k ↦ (contDiffOn_partialDeriv 0 hW htr_cd (by norm_num) k).continuousOn
  have i_a : IntervalIntegrable
      (circulationFun (fun z ↦ ε (e.symm z) 0 0) (fun z ↦ ε (e.symm z) 0 1) γ) volume a b :=
    hγ.intervalIntegrable_circulationFun ((continuousOn_entry_comp_symm hε_cont 0 0).mono htr)
      ((continuousOn_entry_comp_symm hε_cont 0 1).mono htr)
  have hsub : MapsTo e.symm (e '' W) W := by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply]
  have hlin : ContinuousOn (fun z ↦ c * (X 1 - (e.symm z) 1)) (e '' W) :=
    continuousOn_const.mul (continuousOn_const.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
        e.symm.continuous.continuousOn))
  have i_b : IntervalIntegrable (circulationFun
      (fun z ↦ c * (X 1 - (e.symm z) 1) * partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z))
      (fun z ↦ -(c * (X 1 - (e.symm z) 1) *
        partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z)))
      γ) volume a b :=
    hγ.intervalIntegrable_circulationFun
      ((hlin.mul ((hp_tr 1).comp e.symm.continuous.continuousOn hsub)).mono htr)
      (((hlin.mul ((hp_tr 0).comp e.symm.continuous.continuousOn hsub)).neg).mono htr)
  dsimp only [e, c] at i_a i_b
  rw [cesaroIntegral_def, ← intervalIntegral.integral_add i_a i_b]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
  have hps := cesaroIntegrand_planeStrain_eq hY h2 hW hσ hdiv hε X hx
  have hx' : euclideanPlaneEquivComplex.symm (γ t) = x := by
    rw [← hxt, euclideanPlaneEquivComplex.symm_apply_apply]
  simp only [circulationFun_eq_oneForm, oneForm_apply, hx', hps.1, hps.2.1]; ring

/-- **Simplification of `F₁a` (`ManuscriptArXiv.tex`, Eqs. `\ref{tanha}`–`\ref{f1a}`)**:
`F₁a = c \int \bar{\epsilon} dx_1 - ((1+\nu)/Y) \int \tau_{r2}`. -/
theorem cesaroIntegral_F1a {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hσ : IsRegularStressOn σ W)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W) :
    let e := euclideanPlaneEquivComplex
    let c := (1 - ν) / (1 - 2 * ν)
    (∫ t in a..b, circulationFun (fun z ↦ ε (e.symm z) 0 0) (fun z ↦ ε (e.symm z) 0 1) γ t) =
      c * (∫ t in a..b, planarTrace (ε (e.symm (γ t))) * (deriv γ t).re) -
        ((1 + ν) / Y) * ∫ t in a..b, curveTraction σ γ t 1 := by
  dsimp only
  let e := euclideanPlaneEquivComplex
  have hσ_symm := (isRegularStressOn_iff.mp hσ).1; have hσ_cd := (isRegularStressOn_iff.mp hσ).2
  have hε_cd := contDiffOn_applyMatrix_planeStrainCompliance hσ_cd hε
  have hε_cont : ∀ i j, ContinuousOn (fun y ↦ ε y i j) W := fun i j ↦ (hε_cd i j).continuousOn
  have htr_cont : ContinuousOn (fun y ↦ planarTrace (ε y)) W :=
    ((hε_cont 0 0).add (hε_cont 1 1)).congr fun _ _ ↦ planarTrace_apply _
  have hsub : MapsTo e.symm (e '' W) W := by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply]
  have i_tr : IntervalIntegrable (fun t ↦ planarTrace (ε (e.symm (γ t))) * (deriv γ t).re)
      volume a b := by
    have hcirc : IntervalIntegrable (fun t ↦ circulationFun
          (fun z ↦ planarTrace (ε (e.symm z))) (fun _ ↦ (0 : ℝ)) γ t) volume a b :=
      hγ.intervalIntegrable_circulationFun
        ((htr_cont.comp e.symm.continuous.continuousOn hsub).mono htr)
        (continuousOn_const (c := (0 : ℝ)))
    simpa [circulationFun_eq_oneForm] using hcirc
  have i_τ : IntervalIntegrable (fun t ↦ curveTraction σ γ t 1) volume a b :=
    intervalIntegrable_curveTraction hσ.continuousOn hγ htr 1
  dsimp only [e] at i_tr
  rw [← intervalIntegral.integral_const_mul (r := (1 - ν) / (1 - 2 * ν)),
    ← intervalIntegral.integral_const_mul (r := (1 + ν) / Y),
    ← intervalIntegral.integral_sub (i_tr.const_mul _) (i_τ.const_mul _)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
  have hx' : euclideanPlaneEquivComplex.symm (γ t) = x := by
    rw [← hxt, euclideanPlaneEquivComplex.symm_apply_apply]
  have hε_ap := applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm x hx)
  have htr_ε := planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm x hx)
  rw [circulationFun_eq_oneForm, oneForm_apply, curveTraction_apply, hx', hε x hx, hε_ap.1,
    hε_ap.2.2, htr_ε, planarTrace_apply, (hσ_symm x hx).apply 0 1]
  have h2' : 1 - ν * 2 ≠ 0 := fun h ↦ h2 (by linarith)
  field_simp [hY, h2, h2']; ring

/-- **Simplification of `F₁b` (`ManuscriptArXiv.tex`, Eqs. `\ref{rah}`–`\ref{F2fin}`)**:
`F₁b = c k \int \mu_{0,1} dx_2` for `k = -(1 - 2\nu)(1 + \nu)/(2Y)`. -/
theorem cesaroIntegral_F1b {Y ν : ℝ}
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (hμ : ContDiffOn ℝ 2 μ W)
    (hel : ∀ y ∈ W, planarTrace (σ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ y))
    (X : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hcl : γ a = γ b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W) :
    let e := euclideanPlaneEquivComplex
    let c := (1 - ν) / (1 - 2 * ν)
    let k := -((1 - 2 * ν) * (1 + ν)) / (2 * Y)
    (∫ t in a..b, circulationFun
        (fun z ↦ c * (X 1 - (e.symm z) 1) * partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z))
        (fun z ↦ -(c * (X 1 - (e.symm z) 1) *
          partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z)))
        γ t) =
      c * k * ∫ t in a..b, partialDeriv 1 (fun y ↦ μ y 0) (e.symm (γ t)) * (deriv γ t).im := by
  dsimp only
  let e := euclideanPlaneEquivComplex; let c := (1 - ν) / (1 - 2 * ν)
  let k := -((1 - 2 * ν) * (1 + ν)) / (2 * Y)
  have hσ_symm := (isRegularStressOn_iff.mp hσ).1
  have hμ0 : ContDiffOn ℝ 2 (fun y ↦ μ y 0) W :=
    show ContDiffOn ℝ 2 ((EuclideanSpace.proj (𝕜 := ℝ) 0) ∘ μ) W from
      (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn hμ
  have hμ1 : ContDiffOn ℝ 2 (fun y ↦ μ y 1) W :=
    show ContDiffOn ℝ 2 ((EuclideanSpace.proj (𝕜 := ℝ) 1) ∘ μ) W from
      (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp_contDiffOn hμ
  have hμ01_cd : ContDiffOn ℝ 1 (fun y ↦ partialDeriv 1 (fun w ↦ μ w 0) y) W :=
    contDiffOn_partialDeriv 1 hW hμ0 (by norm_num) 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (X 1 - y 1) * partialDeriv 1 (fun w ↦ μ w 0) y
  have hg_cd : ContDiffOn ℝ 1 g W :=
    (contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp_contDiffOn
      contDiffOn_id)).mul hμ01_cd
  have hg0_cont : ContinuousOn (partialDeriv 0 g ∘ e.symm) (e '' W) := by
    have h0 : ∀ y ∈ W, partialDeriv 0 g y =
        (X 1 - y 1) * partialDeriv 0 (partialDeriv 1 (fun w ↦ μ w 0)) y := fun y hy ↦ by
      dsimp only [g]
      rw [partialDeriv_mul 0 (differentiableAt_coord_sub X 1 y)
          (differentiableAt_of_isOpen hW hμ01_cd hy),
        partialDeriv_coord_sub X 1 0 y,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_mul, zero_add]
    have hc : ContinuousOn
        (fun y ↦ (X 1 - y 1) * partialDeriv 0 (partialDeriv 1 (fun w ↦ μ w 0)) y) W :=
      (continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousOn).mul
        (contDiffOn_partialDeriv 0 hW hμ01_cd (by norm_num) 0).continuousOn
    exact (hc.congr fun y hy ↦ h0 y hy).comp e.symm.continuous.continuousOn
      (by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply])
  have hg1_cont : ContinuousOn (partialDeriv 1 g ∘ e.symm) (e '' W) := by
    have h1 : ∀ y ∈ W, partialDeriv 1 g y =
        -partialDeriv 1 (fun w ↦ μ w 0) y +
          (X 1 - y 1) * partialDeriv 1 (partialDeriv 1 (fun w ↦ μ w 0)) y := fun y hy ↦ by
      dsimp only [g]
      rw [partialDeriv_mul 1 (differentiableAt_coord_sub X 1 y)
          (differentiableAt_of_isOpen hW hμ01_cd hy),
        partialDeriv_coord_sub X 1 1 y, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; ring
    have hc : ContinuousOn (fun y ↦ -partialDeriv 1 (fun w ↦ μ w 0) y +
        (X 1 - y 1) * partialDeriv 1 (partialDeriv 1 (fun w ↦ μ w 0)) y) W :=
      (hμ01_cd.continuousOn.neg).add
        ((continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousOn).mul
          (contDiffOn_partialDeriv 0 hW hμ01_cd (by norm_num) 1).continuousOn)
    exact (hc.congr fun y hy ↦ h1 y hy).comp e.symm.continuous.continuousOn
      (by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply])
  have hex_g := integral_circulationFun_eq_zero_of_isExactOneFormOn
    (isOpen_image_euclideanPlaneEquivComplex hW) hg0_cont hg1_cont
    (isExactOneFormOn_iff.mpr ⟨g ∘ e.symm, hasPlanarPotentialOn_comp_symm hW hg_cd⟩)
    hγ hcl htr
  have hsub : MapsTo e.symm (e '' W) W := by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply]
  have i_μ : IntervalIntegrable (fun t ↦ partialDeriv 1 (fun y ↦ μ y 0) (e.symm (γ t)) *
      (deriv γ t).im) volume a b := by
    have hcirc : IntervalIntegrable (fun t ↦ circulationFun (fun _ ↦ (0 : ℝ))
          (fun z ↦ partialDeriv 1 (fun y ↦ μ y 0) (e.symm z)) γ t) volume a b :=
      hγ.intervalIntegrable_circulationFun (continuousOn_const (c := (0 : ℝ)))
        ((hμ01_cd.continuousOn.comp e.symm.continuous.continuousOn hsub).mono htr)
    simpa [circulationFun_eq_oneForm] using hcirc
  have hcomp : ∀ y ∈ W, planarTrace (σ y) = -(1 / 2 : ℝ) * partialDeriv 0 (fun w ↦ μ w 0) y ∧
      planarTrace (σ y) = -(1 / 2 : ℝ) * partialDeriv 1 (fun w ↦ μ w 1) y ∧
      partialDeriv 1 (fun w ↦ μ w 0) y + partialDeriv 0 (fun w ↦ μ w 1) y = 0 := fun y hy ↦
    (planarTrace_eulerLagrange_components
      (differentiableAt_of_isOpen hW (hμ.of_le (by norm_num)) hy)).mp (hel y hy)
  have hcongr : (∫ t in a..b, circulationFun
      (fun z ↦ c * (X 1 - (e.symm z) 1) * partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z))
      (fun z ↦ -(c * (X 1 - (e.symm z) 1) *
        partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z)))
      γ t) = c * k * (∫ t in a..b, circulationFun (partialDeriv 0 g ∘ e.symm)
        (partialDeriv 1 g ∘ e.symm) γ t +
        partialDeriv 1 (fun y ↦ μ y 0) (e.symm (γ t)) * (deriv γ t).im) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
    have hx' : e.symm (γ t) = x := by rw [← hxt, e.symm_apply_apply]
    have hε0 : ∀ y ∈ W, planarTrace (ε y) = k * partialDeriv 0 (fun w ↦ μ w 0) y := fun y hy ↦ by
      rw [hε y hy, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy),
        (hcomp y hy).1]; dsimp [k]; ring
    have hε1 : ∀ y ∈ W, planarTrace (ε y) = k * partialDeriv 1 (fun w ↦ μ w 1) y := fun y hy ↦ by
      rw [hε y hy, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy),
        (hcomp y hy).2.1]; dsimp [k]; ring
    have hpd1_ε : partialDeriv 1 (fun y ↦ planarTrace (ε y)) x =
        k * partialDeriv 0 (partialDeriv 1 (fun w ↦ μ w 0)) x := by
      rw [partialDeriv_congr_open' hW hε0 hx 1,
        partialDeriv_const_mul k 1 (differentiableAt_of_isOpen hW
          (contDiffOn_partialDeriv 1 hW hμ0 (by norm_num) 0) hx),
        partialDeriv_comm_of_contDiffOn hW hμ0 hx 1 0]
    have hpd0_ε : partialDeriv 0 (fun y ↦ planarTrace (ε y)) x =
        -k * partialDeriv 1 (partialDeriv 1 (fun w ↦ μ w 0)) x := by
      rw [partialDeriv_congr_open' hW hε1 hx 0,
        partialDeriv_const_mul k 0 (differentiableAt_of_isOpen hW
          (contDiffOn_partialDeriv 1 hW hμ1 (by norm_num) 1) hx),
        partialDeriv_comm_of_contDiffOn hW hμ1 hx 0 1,
        partialDeriv_congr_open' hW (g := fun w ↦ -partialDeriv 1 (fun u ↦ μ u 0) w)
          (fun w hw ↦ by linarith [(hcomp w hw).2.2]) hx 1, partialDeriv_neg]; ring
    have hg0x : (partialDeriv 0 g ∘ e.symm) (γ t) =
        (X 1 - x 1) * partialDeriv 0 (partialDeriv 1 (fun w ↦ μ w 0)) x := by
      change partialDeriv 0 g (e.symm (γ t)) = _
      dsimp only [g]
      rw [hx', partialDeriv_mul 0 (differentiableAt_coord_sub X 1 x)
          (differentiableAt_of_isOpen hW hμ01_cd hx),
        partialDeriv_coord_sub X 1 0 x,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_mul, zero_add]
    have hg1x : (partialDeriv 1 g ∘ e.symm) (γ t) = -partialDeriv 1 (fun w ↦ μ w 0) x +
        (X 1 - x 1) * partialDeriv 1 (partialDeriv 1 (fun w ↦ μ w 0)) x := by
      change partialDeriv 1 g (e.symm (γ t)) = _
      dsimp only [g]
      rw [hx', partialDeriv_mul 1 (differentiableAt_coord_sub X 1 x)
          (differentiableAt_of_isOpen hW hμ01_cd hx),
        partialDeriv_coord_sub X 1 1 x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; ring
    rw [circulationFun_eq_oneForm, oneForm_apply, circulationFun_eq_oneForm, oneForm_apply,
      hg0x, hg1x, hx', hpd1_ε, hpd0_ε]; ring
  dsimp only [e, c, k] at hex_g i_μ hcongr
  rw [hcongr, intervalIntegral.integral_add hex_g.1 i_μ, hex_g.2, zero_add]

/-- **First closed-loop Cesàro formula (`ManuscriptArXiv.tex:366`)**:
`F_1 = -((1 + \nu) / Y) \int_a^b (\mathrm{curveTraction}\;\sigma\;\gamma\;t)_1\,dt`. -/
theorem cesaroIntegral_F1_eq {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (hμ : ContDiffOn ℝ 2 μ W)
    (hel : ∀ y ∈ W, planarTrace (σ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ y))
    (X : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hcl : γ a = γ b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W) :
    cesaroIntegral ε X γ a b 0 = -((1 + ν) / Y) * ∫ t in a..b, curveTraction σ γ t 1 := by
  let e := euclideanPlaneEquivComplex; let c := (1 - ν) / (1 - 2 * ν)
  let k := -((1 - 2 * ν) * (1 + ν)) / (2 * Y)
  have hσ_symm := (isRegularStressOn_iff.mp hσ).1
  have hμ0 : ContDiffOn ℝ 2 (fun y ↦ μ y 0) W :=
    show ContDiffOn ℝ 2 ((EuclideanSpace.proj (𝕜 := ℝ) 0) ∘ μ) W from
      (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn hμ
  have hμ00_cont : ContinuousOn (partialDeriv 0 (fun y ↦ μ y 0) ∘ e.symm) (e '' W) :=
    (contDiffOn_partialDeriv 1 hW hμ0 (by norm_num) 0).continuousOn.comp
      e.symm.continuous.continuousOn (by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply])
  have hμ01_cont : ContinuousOn (partialDeriv 1 (fun y ↦ μ y 0) ∘ e.symm) (e '' W) :=
    (contDiffOn_partialDeriv 1 hW hμ0 (by norm_num) 1).continuousOn.comp
      e.symm.continuous.continuousOn (by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply])
  have hex_μ0 := integral_circulationFun_eq_zero_of_isExactOneFormOn
    (isOpen_image_euclideanPlaneEquivComplex hW) hμ00_cont hμ01_cont
    (isExactOneFormOn_iff.mpr
      ⟨(fun y ↦ μ y 0) ∘ e.symm, hasPlanarPotentialOn_comp_symm hW (hμ0.of_le (by norm_num))⟩)
    hγ hcl htr
  have hdec := cesaroIntegral_zero_decomposition hY h2 hW hσ hdiv hε X hγ htr
  have hf1a := cesaroIntegral_F1a hY h2 hσ hε hγ htr
  have hf1b := cesaroIntegral_F1b hW hσ hε hμ hel X hγ hcl htr
  dsimp only at hdec hf1a hf1b
  have htr_eq : (∫ t in a..b, planarTrace (ε (e.symm (γ t))) * (deriv γ t).re) =
      k * ∫ t in a..b, partialDeriv 0 (fun y ↦ μ y 0) (e.symm (γ t)) * (deriv γ t).re := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
    have hx' : e.symm (γ t) = x := by rw [← hxt, e.symm_apply_apply]
    have hel_x := (planarTrace_eulerLagrange_components
      (differentiableAt_of_isOpen hW (hμ.of_le (by norm_num)) hx)).mp (hel x hx)
    rw [hx', hε x hx, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm x hx),
      hel_x.1]; dsimp [k]; ring
  have i_re : IntervalIntegrable (fun t ↦ partialDeriv 0 (fun y ↦ μ y 0) (e.symm (γ t)) *
      (deriv γ t).re) volume a b := by
    have hcirc : IntervalIntegrable (fun t ↦ circulationFun (fun z ↦
          partialDeriv 0 (fun y ↦ μ y 0) (e.symm z)) (fun _ ↦ (0 : ℝ)) γ t) volume a b :=
      hγ.intervalIntegrable_circulationFun (hμ00_cont.mono htr)
        (continuousOn_const (c := (0 : ℝ)))
    simpa [circulationFun_eq_oneForm] using hcirc
  have i_im : IntervalIntegrable (fun t ↦ partialDeriv 1 (fun y ↦ μ y 0) (e.symm (γ t)) *
      (deriv γ t).im) volume a b := by
    have hcirc : IntervalIntegrable (fun t ↦ circulationFun (fun _ ↦ (0 : ℝ))
          (fun z ↦ partialDeriv 1 (fun y ↦ μ y 0) (e.symm z)) γ t) volume a b :=
      hγ.intervalIntegrable_circulationFun (continuousOn_const (c := (0 : ℝ)))
        (hμ01_cont.mono htr)
    simpa [circulationFun_eq_oneForm] using hcirc
  have hsum : (∫ t in a..b, partialDeriv 0 (fun y ↦ μ y 0) (e.symm (γ t)) * (deriv γ t).re) +
      (∫ t in a..b, partialDeriv 1 (fun y ↦ μ y 0) (e.symm (γ t)) * (deriv γ t).im) = 0 := by
    rw [← intervalIntegral.integral_add i_re i_im]
    exact hex_μ0.2
  dsimp only [e, c, k] at htr_eq hsum
  rw [hdec, hf1a, hf1b, htr_eq]
  linear_combination ((1 - ν) / (1 - 2 * ν)) * (-((1 - 2 * ν) * (1 + ν)) / (2 * Y)) * hsum

/-- **Repaired second closed-loop Cesàro formula (`ManuscriptArXiv.tex:370` sign repair)**:
under `n_1 = -t_2, n_2 = t_1`,
`F_2 = +((1 + \nu) / Y) \int_a^b (\mathrm{curveTraction}\;\sigma\;\gamma\;t)_0\,dt`
(correcting the `-` sign typo in `ManuscriptArXiv.tex:370`). -/
theorem cesaroIntegral_F2_eq {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (hμ : ContDiffOn ℝ 2 μ W)
    (hel : ∀ y ∈ W, planarTrace (σ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ y))
    (X : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hcl : γ a = γ b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W) :
    cesaroIntegral ε X γ a b 1 = ((1 + ν) / Y) * ∫ t in a..b, curveTraction σ γ t 0 := by
  let e := euclideanPlaneEquivComplex; let c := (1 - ν) / (1 - 2 * ν)
  let k := -((1 - 2 * ν) * (1 + ν)) / (2 * Y)
  have hσ_symm := (isRegularStressOn_iff.mp hσ).1; have hσ_cd := (isRegularStressOn_iff.mp hσ).2
  have hε_cd := contDiffOn_applyMatrix_planeStrainCompliance hσ_cd hε
  have hε_cont : ∀ i j, ContinuousOn (fun y ↦ ε y i j) W := fun i j ↦ (hε_cd i j).continuousOn
  have htr_cd : ContDiffOn ℝ 1 (fun y ↦ planarTrace (ε y)) W :=
    ((hε_cd 0 0).add (hε_cd 1 1)).congr fun _ _ ↦ planarTrace_apply _
  have hp_tr : ∀ j, ContinuousOn (fun y ↦ partialDeriv j (fun w ↦ planarTrace (ε w)) y) W :=
    fun j ↦ (contDiffOn_partialDeriv 0 hW htr_cd (by norm_num) j).continuousOn
  have hsub : MapsTo e.symm (e '' W) W := by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply]
  have hlin : ContinuousOn (fun z ↦ c * (X 0 - (e.symm z) 0)) (e '' W) :=
    continuousOn_const.mul (continuousOn_const.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
        e.symm.continuous.continuousOn))
  have i_2a : IntervalIntegrable
      (circulationFun (fun z ↦ ε (e.symm z) 0 1) (fun z ↦ ε (e.symm z) 1 1) γ) volume a b :=
    hγ.intervalIntegrable_circulationFun ((continuousOn_entry_comp_symm hε_cont 0 1).mono htr)
      ((continuousOn_entry_comp_symm hε_cont 1 1).mono htr)
  have i_2b : IntervalIntegrable (circulationFun
      (fun z ↦ -(c * (X 0 - (e.symm z) 0) *
        partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z)))
      (fun z ↦ c * (X 0 - (e.symm z) 0) * partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z))
      γ) volume a b :=
    hγ.intervalIntegrable_circulationFun
      (((hlin.mul ((hp_tr 1).comp e.symm.continuous.continuousOn hsub)).neg).mono htr)
      ((hlin.mul ((hp_tr 0).comp e.symm.continuous.continuousOn hsub)).mono htr)
  have hdec2 : cesaroIntegral ε X γ a b 1 =
      (∫ t in a..b, circulationFun (fun z ↦ ε (e.symm z) 0 1) (fun z ↦ ε (e.symm z) 1 1) γ t) +
        ∫ t in a..b, circulationFun
          (fun z ↦ -(c * (X 0 - (e.symm z) 0) *
            partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z)))
          (fun z ↦ c * (X 0 - (e.symm z) 0) *
            partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z))
          γ t := by
    dsimp only [e, c] at i_2a i_2b ⊢
    rw [cesaroIntegral_def, ← intervalIntegral.integral_add i_2a i_2b]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
    have hps := cesaroIntegrand_planeStrain_eq hY h2 hW hσ hdiv hε X hx
    have hx' : euclideanPlaneEquivComplex.symm (γ t) = x := by
      rw [← hxt, euclideanPlaneEquivComplex.symm_apply_apply]
    simp only [circulationFun_eq_oneForm, oneForm_apply, hx', hps.2.2.1, hps.2.2.2]; ring
  have hμ0 : ContDiffOn ℝ 2 (fun y ↦ μ y 0) W :=
    show ContDiffOn ℝ 2 ((EuclideanSpace.proj (𝕜 := ℝ) 0) ∘ μ) W from
      (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn hμ
  have hμ1 : ContDiffOn ℝ 2 (fun y ↦ μ y 1) W :=
    show ContDiffOn ℝ 2 ((EuclideanSpace.proj (𝕜 := ℝ) 1) ∘ μ) W from
      (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp_contDiffOn hμ
  have hμ10_cd : ContDiffOn ℝ 1 (fun y ↦ partialDeriv 0 (fun w ↦ μ w 1) y) W :=
    contDiffOn_partialDeriv 1 hW hμ1 (by norm_num) 0
  have hμ10_cont : ContinuousOn (partialDeriv 0 (fun y ↦ μ y 1) ∘ e.symm) (e '' W) :=
    hμ10_cd.continuousOn.comp e.symm.continuous.continuousOn hsub
  have hμ11_cont : ContinuousOn (partialDeriv 1 (fun y ↦ μ y 1) ∘ e.symm) (e '' W) :=
    (contDiffOn_partialDeriv 1 hW hμ1 (by norm_num) 1).continuousOn.comp
      e.symm.continuous.continuousOn hsub
  let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (X 0 - y 0) * partialDeriv 0 (fun w ↦ μ w 1) y
  have hh_cd : ContDiffOn ℝ 1 h W :=
    (contDiffOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn
      contDiffOn_id)).mul hμ10_cd
  have hh0_cont : ContinuousOn (partialDeriv 0 h ∘ e.symm) (e '' W) := by
    have h0 : ∀ y ∈ W, partialDeriv 0 h y =
        -partialDeriv 0 (fun w ↦ μ w 1) y +
          (X 0 - y 0) * partialDeriv 0 (partialDeriv 0 (fun w ↦ μ w 1)) y := fun y hy ↦ by
      dsimp only [h]
      rw [partialDeriv_mul 0 (differentiableAt_coord_sub X 0 y)
          (differentiableAt_of_isOpen hW hμ10_cd hy),
        partialDeriv_coord_sub X 0 0 y, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; ring
    have hc : ContinuousOn (fun y ↦ -partialDeriv 0 (fun w ↦ μ w 1) y +
        (X 0 - y 0) * partialDeriv 0 (partialDeriv 0 (fun w ↦ μ w 1)) y) W :=
      (hμ10_cd.continuousOn.neg).add
        ((continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousOn).mul
          (contDiffOn_partialDeriv 0 hW hμ10_cd (by norm_num) 0).continuousOn)
    exact (hc.congr fun y hy ↦ h0 y hy).comp e.symm.continuous.continuousOn hsub
  have hh1_cont : ContinuousOn (partialDeriv 1 h ∘ e.symm) (e '' W) := by
    have h1 : ∀ y ∈ W, partialDeriv 1 h y =
        (X 0 - y 0) * partialDeriv 1 (partialDeriv 0 (fun w ↦ μ w 1)) y := fun y hy ↦ by
      dsimp only [h]
      rw [partialDeriv_mul 1 (differentiableAt_coord_sub X 0 y)
          (differentiableAt_of_isOpen hW hμ10_cd hy),
        partialDeriv_coord_sub X 0 1 y,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_mul, zero_add]
    have hc : ContinuousOn
        (fun y ↦ (X 0 - y 0) * partialDeriv 1 (partialDeriv 0 (fun w ↦ μ w 1)) y) W :=
      (continuousOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousOn).mul
        (contDiffOn_partialDeriv 0 hW hμ10_cd (by norm_num) 1).continuousOn
    exact (hc.congr fun y hy ↦ h1 y hy).comp e.symm.continuous.continuousOn hsub
  have hex_h := integral_circulationFun_eq_zero_of_isExactOneFormOn
    (isOpen_image_euclideanPlaneEquivComplex hW) hh0_cont hh1_cont
    (isExactOneFormOn_iff.mpr ⟨h ∘ e.symm, hasPlanarPotentialOn_comp_symm hW hh_cd⟩)
    hγ hcl htr
  have hex_μ1 := integral_circulationFun_eq_zero_of_isExactOneFormOn
    (isOpen_image_euclideanPlaneEquivComplex hW) hμ10_cont hμ11_cont
    (isExactOneFormOn_iff.mpr
      ⟨(fun y ↦ μ y 1) ∘ e.symm, hasPlanarPotentialOn_comp_symm hW (hμ1.of_le (by norm_num))⟩)
    hγ hcl htr
  have hcomp : ∀ y ∈ W, planarTrace (σ y) = -(1 / 2 : ℝ) * partialDeriv 0 (fun w ↦ μ w 0) y ∧
      planarTrace (σ y) = -(1 / 2 : ℝ) * partialDeriv 1 (fun w ↦ μ w 1) y ∧
      partialDeriv 1 (fun w ↦ μ w 0) y + partialDeriv 0 (fun w ↦ μ w 1) y = 0 := fun y hy ↦
    (planarTrace_eulerLagrange_components
      (differentiableAt_of_isOpen hW (hμ.of_le (by norm_num)) hy)).mp (hel y hy)
  have i_re : IntervalIntegrable (fun t ↦ partialDeriv 0 (fun y ↦ μ y 1) (e.symm (γ t)) *
      (deriv γ t).re) volume a b := by
    have hcirc : IntervalIntegrable (fun t ↦ circulationFun (fun z ↦
          partialDeriv 0 (fun y ↦ μ y 1) (e.symm z)) (fun _ ↦ (0 : ℝ)) γ t) volume a b :=
      hγ.intervalIntegrable_circulationFun (hμ10_cont.mono htr)
        (continuousOn_const (c := (0 : ℝ)))
    simpa [circulationFun_eq_oneForm] using hcirc
  have i_im : IntervalIntegrable (fun t ↦ partialDeriv 1 (fun y ↦ μ y 1) (e.symm (γ t)) *
      (deriv γ t).im) volume a b := by
    have hcirc : IntervalIntegrable (fun t ↦ circulationFun (fun _ ↦ (0 : ℝ))
          (fun z ↦ partialDeriv 1 (fun y ↦ μ y 1) (e.symm z)) γ t) volume a b :=
      hγ.intervalIntegrable_circulationFun (continuousOn_const (c := (0 : ℝ)))
        (hμ11_cont.mono htr)
    simpa [circulationFun_eq_oneForm] using hcirc
  have i_τ : IntervalIntegrable (fun t ↦ curveTraction σ γ t 0) volume a b :=
    intervalIntegrable_curveTraction hσ.continuousOn hγ htr 0
  have hf2a : (∫ t in a..b, circulationFun (fun z ↦ ε (e.symm z) 0 1)
        (fun z ↦ ε (e.symm z) 1 1) γ t) =
      c * k * (∫ t in a..b, partialDeriv 1 (fun y ↦ μ y 1) (e.symm (γ t)) * (deriv γ t).im) +
        ((1 + ν) / Y) * ∫ t in a..b, curveTraction σ γ t 0 := by
    rw [← intervalIntegral.integral_const_mul (r := c * k),
      ← intervalIntegral.integral_const_mul (r := (1 + ν) / Y),
      ← intervalIntegral.integral_add (i_im.const_mul (c * k)) (i_τ.const_mul ((1 + ν) / Y))]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
    have hx' : e.symm (γ t) = x := by rw [← hxt, e.symm_apply_apply]
    have hε_ap := applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm x hx)
    have hμ11 : partialDeriv 1 (fun y ↦ μ y 1) x = -2 * (σ x 0 0 + σ x 1 1) := by
      have h' := (hcomp x hx).2.1
      rw [planarTrace_apply] at h'
      linarith
    rw [circulationFun_eq_oneForm, oneForm_apply, curveTraction_apply, hx', hε x hx, hε_ap.2.1,
      hε_ap.2.2, hμ11]
    have h2' : 1 - ν * 2 ≠ 0 := fun h ↦ h2 (by linarith)
    dsimp [c, k]; field_simp [hY, h2, h2']; ring
  have hf2b : (∫ t in a..b, circulationFun
      (fun z ↦ -(c * (X 0 - (e.symm z) 0) *
        partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z)))
      (fun z ↦ c * (X 0 - (e.symm z) 0) * partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z))
      γ t) = c * k *
        ∫ t in a..b, partialDeriv 0 (fun y ↦ μ y 1) (e.symm (γ t)) * (deriv γ t).re := by
    have hcongr : (∫ t in a..b, circulationFun
        (fun z ↦ -(c * (X 0 - (e.symm z) 0) *
          partialDeriv 1 (fun y ↦ planarTrace (ε y)) (e.symm z)))
        (fun z ↦ c * (X 0 - (e.symm z) 0) *
          partialDeriv 0 (fun y ↦ planarTrace (ε y)) (e.symm z))
        γ t) = c * k * (∫ t in a..b, circulationFun (partialDeriv 0 h ∘ e.symm)
          (partialDeriv 1 h ∘ e.symm) γ t +
          partialDeriv 0 (fun y ↦ μ y 1) (e.symm (γ t)) * (deriv γ t).re) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      obtain ⟨x, hx, hxt⟩ := htr ⟨t, ht, rfl⟩
      have hx' : e.symm (γ t) = x := by rw [← hxt, e.symm_apply_apply]
      have hε0 : ∀ y ∈ W, planarTrace (ε y) = k * partialDeriv 0 (fun w ↦ μ w 0) y :=
        fun y hy ↦ by
          rw [hε y hy, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy),
            (hcomp y hy).1]; dsimp [k]; ring
      have hε1 : ∀ y ∈ W, planarTrace (ε y) = k * partialDeriv 1 (fun w ↦ μ w 1) y :=
        fun y hy ↦ by
          rw [hε y hy, planarTrace_applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy),
            (hcomp y hy).2.1]; dsimp [k]; ring
      have hpd1_ε : partialDeriv 1 (fun y ↦ planarTrace (ε y)) x =
          -k * partialDeriv 0 (partialDeriv 0 (fun w ↦ μ w 1)) x := by
        rw [partialDeriv_congr_open' hW hε0 hx 1,
          partialDeriv_const_mul k 1 (differentiableAt_of_isOpen hW
            (contDiffOn_partialDeriv 1 hW hμ0 (by norm_num) 0) hx),
          partialDeriv_comm_of_contDiffOn hW hμ0 hx 1 0,
          partialDeriv_congr_open' hW (g := fun w ↦ -partialDeriv 0 (fun u ↦ μ u 1) w)
            (fun w hw ↦ by linarith [(hcomp w hw).2.2]) hx 0, partialDeriv_neg]; ring
      have hpd0_ε : partialDeriv 0 (fun y ↦ planarTrace (ε y)) x =
          k * partialDeriv 1 (partialDeriv 0 (fun w ↦ μ w 1)) x := by
        rw [partialDeriv_congr_open' hW hε1 hx 0,
          partialDeriv_const_mul k 0 (differentiableAt_of_isOpen hW
            (contDiffOn_partialDeriv 1 hW hμ1 (by norm_num) 1) hx),
          partialDeriv_comm_of_contDiffOn hW hμ1 hx 0 1]
      have hh0x : (partialDeriv 0 h ∘ e.symm) (γ t) = -partialDeriv 0 (fun w ↦ μ w 1) x +
          (X 0 - x 0) * partialDeriv 0 (partialDeriv 0 (fun w ↦ μ w 1)) x := by
        change partialDeriv 0 h (e.symm (γ t)) = _
        dsimp only [h]
        rw [hx', partialDeriv_mul 0 (differentiableAt_coord_sub X 0 x)
            (differentiableAt_of_isOpen hW hμ10_cd hx),
          partialDeriv_coord_sub X 0 0 x, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; ring
      have hh1x : (partialDeriv 1 h ∘ e.symm) (γ t) =
          (X 0 - x 0) * partialDeriv 1 (partialDeriv 0 (fun w ↦ μ w 1)) x := by
        change partialDeriv 1 h (e.symm (γ t)) = _
        dsimp only [h]
        rw [hx', partialDeriv_mul 1 (differentiableAt_coord_sub X 0 x)
            (differentiableAt_of_isOpen hW hμ10_cd hx),
          partialDeriv_coord_sub X 0 1 x,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_mul, zero_add]
      rw [circulationFun_eq_oneForm, oneForm_apply, circulationFun_eq_oneForm, oneForm_apply,
        hh0x, hh1x, hx', hpd1_ε, hpd0_ε]; ring
    rw [hcongr, intervalIntegral.integral_add hex_h.1 i_re, hex_h.2, zero_add]
  have hsum : (∫ t in a..b, partialDeriv 0 (fun y ↦ μ y 1) (e.symm (γ t)) * (deriv γ t).re) +
      (∫ t in a..b, partialDeriv 1 (fun y ↦ μ y 1) (e.symm (γ t)) * (deriv γ t).im) = 0 := by
    rw [← intervalIntegral.integral_add i_re i_im]
    exact hex_μ1.2
  rw [hdec2, hf2a, hf2b]
  linear_combination c * k * hsum

/-- **Explicit sign witness for the `ManuscriptArXiv.tex:370` erratum**:
on `W = {0}ᶜ ⊆ ℝ²` with `Y = 1`, `ν = 0`, `μ = 0`, `X = 0`, `γ = circleMap 0 1` on `[0, 2π]`, and
`σ(x, y) = !![x/r², y/r²; y/r², -x/r²]`, we have
`F₂ = -2π = +((1 + ν)/Y) ∫ τ_{r1} ≠ -((1 + ν)/Y) ∫ τ_{r1} = 2π`. -/
theorem cesaroIntegral_F2_sign_witness :
    let e := euclideanPlaneEquivComplex
    let W : Set (EuclideanSpace ℝ (Fin 2)) := e.symm '' ({0}ᶜ : Set ℂ)
    let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      let z := e x
      Matrix.of ![![angularQ z, -angularP z], ![-angularP z, -angularQ z]]
    let ε := fun x ↦ applyMatrix (planeStrainCompliance 1 0) (σ x)
    IsRegularStressOn σ W ∧
      (∀ y ∈ W, tensorDiv σ y = 0) ∧
      (∀ y ∈ W, Δ (fun w ↦ planarTrace (σ w)) y = 0) ∧
      cesaroIntegral ε 0 (circleMap 0 1) 0 (2 * Real.pi) 1 = -(2 * Real.pi) ∧
      ((1 + (0 : ℝ)) / 1) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          curveTraction σ (circleMap 0 1) t 0 = -(2 * Real.pi) ∧
      -(((1 + (0 : ℝ)) / 1) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          curveTraction σ (circleMap 0 1) t 0) ≠
        cesaroIntegral ε 0 (circleMap 0 1) 0 (2 * Real.pi) 1 := by
  let e := euclideanPlaneEquivComplex
  let W : Set (EuclideanSpace ℝ (Fin 2)) := e.symm '' ({0}ᶜ : Set ℂ)
  let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    let z := e x
    Matrix.of ![![angularQ z, -angularP z], ![-angularP z, -angularQ z]]
  let ε := fun x ↦ applyMatrix (planeStrainCompliance 1 0) (σ x)
  have hW : IsOpen W := e.symm.toHomeomorph.isOpenMap _ isOpen_compl_singleton
  have heW : ∀ y ∈ W, e y ∈ ({0}ᶜ : Set ℂ) := by
    rintro y ⟨z, hz, rfl⟩; rwa [e.apply_symm_apply]
  have hsub : MapsTo e W ({0}ᶜ : Set ℂ) := heW
  have hcd_PQ : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ σ y i j) W := fun i j ↦ by
    have hP : ContDiffOn ℝ 2 (angularP ∘ e) W :=
      (contDiffOn_angularP (n := 2)).comp e.toContinuousLinearEquiv.contDiff.contDiffOn hsub
    have hQ : ContDiffOn ℝ 2 (angularQ ∘ e) W :=
      (contDiffOn_angularQ (n := 2)).comp e.toContinuousLinearEquiv.contDiff.contDiffOn hsub
    fin_cases i <;> fin_cases j <;> dsimp [σ] <;>
      [exact hQ; exact hP.neg; exact hP.neg; exact hQ.neg]
  have hsymm : ∀ y ∈ W, (σ y).IsSymm := fun y _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hreg : IsRegularStressOn σ W :=
    isRegularStressOn_iff.mpr ⟨hsymm, fun i j ↦ (hcd_PQ i j).of_le (by norm_num)⟩
  have hdiv : ∀ y ∈ W, tensorDiv σ y = 0 := fun y hy ↦ by
    have hz : e y ∈ ({0}ᶜ : Set ℂ) := heW y hy
    have hinv_diff : HasFDerivAt (Inv.inv : ℂ → ℂ)
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (-(e y ^ 2)⁻¹) |>.restrictScalars ℝ) (e y) :=
      (hasDerivAt_inv (mem_compl_singleton_iff.mp hz)).hasFDerivAt.restrictScalars ℝ
    have hQ_fd : HasFDerivAt angularQ (Complex.reCLM.comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (-(e y ^ 2)⁻¹) |>.restrictScalars ℝ)) (e y) :=
      (funext fun w ↦ by rw [angularQ_apply, ← Complex.inv_re]; rfl :
        angularQ = Complex.reCLM ∘ Inv.inv) ▸ Complex.reCLM.hasFDerivAt.comp (e y) hinv_diff
    have hP_fd : HasFDerivAt angularP (Complex.imCLM.comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (-(e y ^ 2)⁻¹) |>.restrictScalars ℝ)) (e y) :=
      (funext fun w ↦ by rw [angularP_apply, ← Complex.inv_im]; rfl :
        angularP = Complex.imCLM ∘ Inv.inv) ▸ Complex.imCLM.hasFDerivAt.comp (e y) hinv_diff
    have hpd0Q : partialDeriv 0 (angularQ ∘ e) y = (-(e y ^ 2)⁻¹).re := by
      rw [partialDeriv_zero_comp_euclideanPlaneEquivComplex, hQ_fd.fderiv]; simp
    have hpd1Q : partialDeriv 1 (angularQ ∘ e) y = -(-(e y ^ 2)⁻¹).im := by
      rw [partialDeriv_one_comp_euclideanPlaneEquivComplex, hQ_fd.fderiv]; simp
    have hpd0P : partialDeriv 0 (angularP ∘ e) y = (-(e y ^ 2)⁻¹).im := by
      rw [partialDeriv_zero_comp_euclideanPlaneEquivComplex, hP_fd.fderiv]; simp
    have hpd1P : partialDeriv 1 (angularP ∘ e) y = (-(e y ^ 2)⁻¹).re := by
      rw [partialDeriv_one_comp_euclideanPlaneEquivComplex, hP_fd.fderiv]; simp
    have hσ00 : ∀ w ∈ W, σ w 0 0 = (angularQ ∘ e) w := fun _ _ ↦ rfl
    have hσ01 : ∀ w ∈ W, σ w 0 1 = -(angularP ∘ e) w := fun _ _ ↦ rfl
    have hσ10 : ∀ w ∈ W, σ w 1 0 = -(angularP ∘ e) w := fun _ _ ↦ rfl
    have hσ11 : ∀ w ∈ W, σ w 1 1 = -(angularQ ∘ e) w := fun _ _ ↦ rfl
    ext i; fin_cases i
    · change tensorDiv σ y 0 = 0
      rw [(tensorDiv_fin_two σ y).1, partialDeriv_congr_open' hW hσ00 hy 0,
        partialDeriv_congr_open' hW hσ01 hy 1, partialDeriv_neg, hpd0Q, hpd1P]; ring
    · change tensorDiv σ y 1 = 0
      rw [(tensorDiv_fin_two σ y).2, partialDeriv_congr_open' hW hσ10 hy 0,
        partialDeriv_congr_open' hW hσ11 hy 1, partialDeriv_neg, partialDeriv_neg,
        hpd0P, hpd1Q]; ring
  have htr0 : ∀ y, planarTrace (σ y) = 0 := fun y ↦ by
    rw [planarTrace_apply]; dsimp [σ]; ring
  have hΔ : ∀ y ∈ W, Δ (fun w ↦ planarTrace (σ w)) y = 0 := fun y hy ↦ by
    have hev : (fun w ↦ planarTrace (σ w)) =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Filter.Eventually.of_forall htr0
    rw [laplacian_fin_two ((contDiffAt_const (c := 0)).congr_of_eventuallyEq hev),
      partialDeriv2_congr_open' hW (fun w _ ↦ htr0 w) hy 0 0,
      partialDeriv2_congr_open' hW (fun w _ ↦ htr0 w) hy 1 1]
    have hpd0 : ∀ k, partialDeriv k (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      fun k ↦ funext fun _ ↦ partialDeriv_const k 0 _
    simp only [hpd0, partialDeriv_const, add_zero]
  have htr_γ : circleMap 0 1 '' uIcc 0 (2 * Real.pi) ⊆ e '' W := by
    rintro z ⟨θ, _, rfl⟩
    refine ⟨e.symm (circleMap 0 1 θ), ⟨circleMap 0 1 θ, ?_, rfl⟩, e.apply_symm_apply _⟩
    exact mem_compl_singleton_iff.mpr (circleMap_ne_center one_ne_zero)
  have hγ_ac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi)
  have hγ_cl : circleMap 0 1 0 = circleMap 0 1 (2 * Real.pi) := by
    simpa using (periodic_circleMap 0 1 0).symm
  have hel : ∀ y ∈ W, planarTrace (σ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain
        (Matrix.deformationMatrix (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) y) := fun y _ ↦ by
    have hdef0 : Matrix.deformationMatrix (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2))) y = 0 := by
      ext i j; rw [deformationMatrix_apply_eq_partialDeriv (differentiableAt_const _) i j,
        partialDeriv_const, Matrix.zero_apply]
    rw [htr0 y, zero_smul, hdef0, Matrix.infinitesimalStrain_zero, smul_zero]
  have hF2 := cesaroIntegral_F2_eq (Y := 1) (ν := 0) one_ne_zero (by norm_num)
    hW hreg hdiv (fun _ _ ↦ rfl) contDiffOn_const hel 0 hγ_ac hγ_cl htr_γ
  have hτ0 : (∫ t in (0 : ℝ)..(2 * Real.pi), curveTraction σ (circleMap 0 1) t 0) =
      -(2 * Real.pi) := by
    have hpt : ∀ t, curveTraction σ (circleMap 0 1) t 0 =
        -circulationFun angularP angularQ (circleMap 0 1) t := fun t ↦ by
      rw [curveTraction_apply, circulationFun_eq_oneForm, oneForm_apply]
      dsimp only [σ]; rw [e.apply_symm_apply]; dsimp; ring
    simp_rw [hpt, intervalIntegral.integral_neg,
      integral_circulationFun_angular_circleMap zero_lt_one]
  refine ⟨hreg, hdiv, hΔ, ?_, ?_, ?_⟩
  · rw [hF2, hτ0]; norm_num
  · rw [hτ0]; norm_num
  · rw [hF2, hτ0]; norm_num; linarith [Real.pi_pos]

/-- **Global compatibility of the trace-energy minimizer (`ManuscriptArXiv.tex:371-375`)**:
if the net boundary force `\int_{S_r} \tau_r = 0` vanishes around a hole loop `γ`, then both
Cesàro compatibility integrals `F_1 = F_2 = 0` vanish. -/
theorem cesaroIntegral_eq_zero_of_net_force_zero {Y ν : ℝ} (hY : Y ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {σ ε : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hdiv : ∀ y ∈ W, tensorDiv σ y = 0)
    (hε : ∀ y ∈ W, ε y = applyMatrix (planeStrainCompliance Y ν) (σ y))
    (hμ : ContDiffOn ℝ 2 μ W)
    (hel : ∀ y ∈ W, planarTrace (σ y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ y))
    (X : EuclideanSpace ℝ (Fin 2)) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hcl : γ a = γ b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W)
    (hnet0 : ∫ t in a..b, curveTraction σ γ t 0 = 0)
    (hnet1 : ∫ t in a..b, curveTraction σ γ t 1 = 0) :
    cesaroIntegral ε X γ a b 0 = 0 ∧ cesaroIntegral ε X γ a b 1 = 0 := by
  rw [cesaroIntegral_F1_eq hY h2 hW hσ hdiv hε hμ hel X hγ hcl htr,
    cesaroIntegral_F2_eq hY h2 hW hσ hdiv hε hμ hel X hγ hcl htr, hnet0, hnet1]
  simp

end CurveTractionAndClosedLoop

/-! ### 4. Constancy of `∇ψ` Along Traction-Free Boundary Curves -/

section GradientConstancyAlongCurve

/-- Pointwise derivative of the Airy stress gradient along a differentiable curve `γ`:
`d/dt (∂₀ ψ ∘ e⁻¹ ∘ γ) = (airyStress ψ · n)₁` and
`d/dt (∂₁ ψ ∘ e⁻¹ ∘ γ) = -(airyStress ψ · n)₀`. -/
theorem hasDerivAt_partialDeriv_comp_airyStress
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hψ : ContDiffOn ℝ 2 ψ W) {γ : ℝ → ℂ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (ht : euclideanPlaneEquivComplex.symm (γ t) ∈ W) :
    HasDerivAt (fun s ↦ partialDeriv 0 ψ (euclideanPlaneEquivComplex.symm (γ s)))
        (curveTraction (airyStress ψ) γ t 1) t ∧
      HasDerivAt (fun s ↦ partialDeriv 1 ψ (euclideanPlaneEquivComplex.symm (γ s)))
        (-curveTraction (airyStress ψ) γ t 0) t := by
  let e := euclideanPlaneEquivComplex; let x := e.symm (γ t)
  have hψ0 : DifferentiableAt ℝ (partialDeriv 0 ψ) x :=
    differentiableAt_of_isOpen hW (contDiffOn_partialDeriv 1 hW hψ (by norm_num) 0) ht
  have hψ1 : DifferentiableAt ℝ (partialDeriv 1 ψ) x :=
    differentiableAt_of_isOpen hW (contDiffOn_partialDeriv 1 hW hψ (by norm_num) 1) ht
  have hcomp_deriv : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, DifferentiableAt ℝ φ x →
      HasDerivAt (fun s ↦ φ (e.symm (γ s)))
        ((deriv γ t).re * partialDeriv 0 φ x + (deriv γ t).im * partialDeriv 1 φ x) t := by
    intro φ hφ
    have hd := (hφ.hasFDerivAt.comp (γ t)
      e.symm.toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt t hγ.hasDerivAt
    have hval : (fderiv ℝ φ x).comp (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (deriv γ t) =
        (deriv γ t).re * partialDeriv 0 φ x + (deriv γ t).im * partialDeriv 1 φ x := by
      rw [ContinuousLinearMap.comp_apply]
      have hdecomp : deriv γ t = (deriv γ t).re • (1 : ℂ) + (deriv γ t).im • Complex.I := by
        simp [Complex.real_smul]
      conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      rw [show (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℂ) =
          EuclideanSpace.single 0 (1 : ℝ) by
            ext i; fin_cases i <;> simp [e, euclideanPlaneEquivComplex_symm_apply],
        show (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) Complex.I =
          EuclideanSpace.single 1 (1 : ℝ) by
            ext i; fin_cases i <;> simp [e, euclideanPlaneEquivComplex_symm_apply],
        ← partialDeriv_def, ← partialDeriv_def]
      simp [smul_eq_mul]
    rw [hval] at hd
    exact hd
  have h0 := hcomp_deriv (partialDeriv 0 ψ) hψ0
  have h1 := hcomp_deriv (partialDeriv 1 ψ) hψ1
  have hcl : partialDeriv 1 (partialDeriv 0 ψ) x = partialDeriv 0 (partialDeriv 1 ψ) x :=
    partialDeriv_comm_of_contDiffOn hW hψ ht 1 0
  refine ⟨?_, ?_⟩
  · convert h0 using 1
    rw [curveTraction_apply, airyStress_apply_10, airyStress_apply_11, hcl]; ring
  · convert h1 using 1
    rw [curveTraction_apply, airyStress_apply_00, airyStress_apply_01]; ring

/-- **Constancy of Airy gradient along traction-free curves**:
if `ψ ∈ C²(W)` and `curveTraction (airyStress ψ) γ t = 0` on an AC curve `γ` in `e '' W`, then
`gradient ψ (e.symm (γ t))` is constant along `γ` on `uIcc a b`. -/
theorem gradient_airyStress_const_of_curveTraction_eq_zero
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hψ : ContDiffOn ℝ 2 ψ W) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (htr : γ '' uIcc a b ⊆ euclideanPlaneEquivComplex '' W)
    (hzero : ∀ t ∈ uIcc a b, curveTraction (airyStress ψ) γ t = 0)
    {t : ℝ} (ht : t ∈ uIcc a b) :
    gradient ψ (euclideanPlaneEquivComplex.symm (γ t)) =
      gradient ψ (euclideanPlaneEquivComplex.symm (γ a)) := by
  let e := euclideanPlaneEquivComplex
  have hconst_pd : ∀ k : Fin 2, partialDeriv k ψ (e.symm (γ t)) =
      partialDeriv k ψ (e.symm (γ a)) := fun k ↦ by
    have hk_cd : ContDiffOn ℝ 1 (partialDeriv k ψ ∘ e.symm) (e '' W) :=
      (contDiffOn_partialDeriv 1 hW hψ (by norm_num) k).comp
        e.symm.toContinuousLinearEquiv.contDiff.contDiffOn
        (by rintro z ⟨x, hx, rfl⟩; rwa [e.symm_apply_apply])
    have hU := isOpen_image_euclideanPlaneEquivComplex hW
    have hf_cd : ∀ z ∈ γ '' uIcc a b, ContDiffAt ℝ 1 (partialDeriv k ψ ∘ e.symm) z := fun z hz ↦
      (hk_cd z (htr hz)).contDiffAt (hU.mem_nhds (htr hz))
    have hcomp_ac :
        AbsolutelyContinuousOnInterval (fun s ↦ partialDeriv k ψ (e.symm (γ s))) a b :=
      AbsolutelyContinuousOnInterval.comp_of_contDiffAt (φ := partialDeriv k ψ ∘ e.symm) hγ hf_cd
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
    have hint_eq := (hcomp_ac.mono hsub).integral_deriv_eq_sub
    have hint_ae : ∫ s in a..t, deriv (fun u ↦ partialDeriv k ψ (e.symm (γ u))) s =
        ∫ _ in a..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hs_mem
      have hs_ab : s ∈ uIcc a b := hsub (uIoc_subset_uIcc hs_mem)
      obtain ⟨x, hx, hxs⟩ := htr ⟨s, hs_ab, rfl⟩
      have hxs' : e.symm (γ s) ∈ W := by rwa [← hxs, e.symm_apply_apply]
      have hpair := hasDerivAt_partialDeriv_comp_airyStress hW hψ (hs hs_ab) hxs'
      have hz := hzero s hs_ab
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · rw [hpair.1.deriv, hz, PiLp.zero_apply]
      · rw [hpair.2.deriv, hz, PiLp.zero_apply, neg_zero]
    rw [hint_ae, intervalIntegral.integral_zero] at hint_eq
    linarith
  ext k
  rw [gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv, hconst_pd k]

end GradientConstancyAlongCurve

end Papers.arxiv_2304_13251

end
