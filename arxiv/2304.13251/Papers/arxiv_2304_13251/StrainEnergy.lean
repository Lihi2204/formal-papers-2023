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

public import Papers.arxiv_2304_13251.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strain Energy Principle, Euler–Lagrange Equations, and Uniqueness

Formalization of Section 2.1 (`\label{kala}`, Lemma 1 `\label{SEPr}`) of `arXiv:2304.13251v1`
(*Solution of planar elastic stress problems using stress basis functions*, Tiwari & Chatterjee):

1. **Augmented strain-energy functional**: `tildeStrainEnergy` (`\tilde{\mathcal{E}}`, Eq.
   `\ref{Etild}`), directional derivatives (`HasDerivAt`) in the stress field `\sigma` and the
   Lagrange multiplier `\mu`, and boundary-eliminated first variation via
   `gaussGreen_tensor_displacement`.
2. **Euler–Lagrange and Du Bois–Reymond lemmas**: localized symmetric-matrix bump arguments
   proving `applyMatrix (CInv x) (σ x) = (-1 / 2) • Matrix.infinitesimalStrain (∇μ x)` on `Ω`
   (Eq. `\ref{sivaSt}`), interior compatibility, and `\mathrm{div}\,\sigma = 0` from multiplier
   stationarity.
3. **Orthogonality and Lemma 1**: compatible–residual orthogonality
   `complianceBilin CInv Ω σ_star η = 0`, Pythagorean strain-energy identity, global minimization
   `strainEnergy CInv Ω σ_star ≤ strainEnergy CInv Ω σ` over `\mathcal{Q}`, strict uniqueness
   under positive definiteness, uniqueness of compatible equilibrium stresses, and specialization
   to `planeStrainCompliance Y ν`.

## Main declarations

- `Papers.arxiv_2304_13251.tildeStrainEnergy`
- `Papers.arxiv_2304_13251.hasDerivAt_tildeStrainEnergy`
- `Papers.arxiv_2304_13251.hasDerivAt_tildeStrainEnergy_of_traction_free`
- `Papers.arxiv_2304_13251.eulerLagrange_tildeStrainEnergy`
- `Papers.arxiv_2304_13251.tensorDiv_eq_zero_of_stationary_multiplier`
- `Papers.arxiv_2304_13251.complianceBilin_eq_zero_of_isCompatibleStrain`
- `Papers.arxiv_2304_13251.strainEnergy_eq_add_of_compatible`
- `Papers.arxiv_2304_13251.strainEnergy_principle`
- `Papers.arxiv_2304_13251.eqOn_of_strainEnergy_eq`
- `Papers.arxiv_2304_13251.eqOn_of_isCompatibleStrain_isEquilibriumStress`
- `Papers.arxiv_2304_13251.strainEnergy_principle_planeStrain`

## Source correspondence

- `ManuscriptArXiv.tex:93-150` (`\label{kala}`, Lemma 1 `\label{SEPr}`)

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Matrix MeasureTheory Set TauCeti.PDE
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Augmented Strain-Energy Functional and Continuity Helpers -/

section AugmentedFunctional

variable {d : ℕ}

/-- Augmented strain-energy functional `\tilde{\mathcal{E}}(\sigma, \mu)` given by
`\int_\Omega (C^{-1}\sigma \cdot \sigma - \mu \cdot \mathrm{div}\,\sigma)\,dA`
(`ManuscriptArXiv.tex:113`, Eq. `\ref{Etild}`). -/
def tildeStrainEnergy (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, (⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ)

/-- Definitional unfolding of `tildeStrainEnergy`. -/
theorem tildeStrainEnergy_def (CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    tildeStrainEnergy CInv Ω σ μ =
      ∫ x in Ω, (⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) := by
  rfl

private lemma continuousOn_sum_fin {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ a ∈ s, ContinuousOn (f a) W) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hstep : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `x ↦ applyMatrix (CInv x) (σ x)` from continuity of `CInv` and `σ`. -/
theorem continuousOn_applyMatrix
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (hCInv : ContinuousOn CInv W) (hσ : ContinuousOn σ W) :
    ContinuousOn (fun x ↦ applyMatrix (CInv x) (σ x)) W := by
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
  have hC : ∀ k l : Fin d, ContinuousOn (fun x ↦ CInv x i j k l) W := fun k l ↦ by
    have hproj : Continuous (fun T : FourthOrderTensor (Fin d) ↦ T i j k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp
        ((continuous_apply j).comp (continuous_apply i)))
    exact hproj.comp_continuousOn hCInv
  have hS : ∀ k l : Fin d, ContinuousOn (fun x ↦ σ x k l) W := fun k l ↦ by
    have hproj : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M k l) :=
      (continuous_apply l).comp (continuous_apply k)
    exact hproj.comp_continuousOn hσ
  have hentry : ContinuousOn (fun x ↦ applyMatrix (CInv x) (σ x) i j) W := by
    simp_rw [applyMatrix_apply]
    exact continuousOn_sum_fin Finset.univ fun k _ ↦
      continuousOn_sum_fin Finset.univ fun l _ ↦ (hC k l).mul (hS k l)
  exact continuousOn_iff_continuous_domRestrict.mp hentry

/-- Continuity of `Matrix.deformationMatrix q` on an open set `W` where `q` is `C¹`. -/
theorem continuousOn_deformationMatrix_of_contDiffOn
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hq : ContDiffOn ℝ 1 q W) :
    ContinuousOn (Matrix.deformationMatrix q) W := by
  have hf : ContinuousOn (fderiv ℝ q) W := hq.continuousOn_fderiv_of_isOpen hW le_rfl
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
  have hcol : ContinuousOn (fun x ↦ fderiv ℝ q x (EuclideanSpace.single j (1 : ℝ))) W :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hf
  have hcoord : ContinuousOn (fun x ↦ (fderiv ℝ q x (EuclideanSpace.single j (1 : ℝ))) i) W :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hcol
  have hcongr : ContinuousOn (fun x ↦ Matrix.deformationMatrix q x i j) W := by
    refine hcoord.congr fun x _ ↦ ?_
    have h1 := Matrix.deformationMatrix_mulVec q x (EuclideanSpace.single j (1 : ℝ))
    have h2 :
        ((Matrix.deformationMatrix q x).toEuclideanLin
          (EuclideanSpace.single j (1 : ℝ))) i =
          Matrix.deformationMatrix q x i j := by
      change ((Matrix.deformationMatrix q x).mulVec (EuclideanSpace.single j (1 : ℝ))) i = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro k _ hkj; simp [EuclideanSpace.single, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact h2.symm.trans (congrArg (fun v ↦ v i) h1)
  exact continuousOn_iff_continuous_domRestrict.mp hcongr

/-- Continuity of `x ↦ Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)` on an open
set `W` where `q` is `C¹`. -/
theorem continuousOn_infinitesimalStrain_deformationMatrix
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hq : ContDiffOn ℝ 1 q W) :
    ContinuousOn (fun x ↦ Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)) W := by
  have hdef := continuousOn_deformationMatrix_of_contDiffOn hW hq
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
  have hij : ContinuousOn (fun x ↦ Matrix.deformationMatrix q x i j) W :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuousOn_iff_continuous_domRestrict.mp hdef)))
  have hji : ContinuousOn (fun x ↦ Matrix.deformationMatrix q x j i) W :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_apply i).comp ((continuous_apply j).comp
        (continuousOn_iff_continuous_domRestrict.mp hdef)))
  have hsum : ContinuousOn
      (fun x ↦ (1 / 2 : ℝ) *
        (Matrix.deformationMatrix q x i j + Matrix.deformationMatrix q x j i)) W :=
    continuousOn_const.mul (hij.add hji)
  exact continuousOn_iff_continuous_domRestrict.mp
    (hsum.congr fun x _ ↦ Matrix.infinitesimalStrain_apply (Matrix.deformationMatrix q x) i j)

private lemma frobenius_inner_smul_right_real (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma tensorDiv_add_smul_eq {σ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ W) :
    tensorDiv (fun y ↦ σ y + t • η y) x = tensorDiv σ x + t • tensorDiv η x := by
  ext i
  simp only [tensorDiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (σ y + t • η y) i j) x =
        fderiv ℝ (fun y ↦ σ y i j) x + t • fderiv ℝ (fun y ↦ η y i j) x := fun j ↦ by
    have hfun : (fun y ↦ (σ y + t • η y) i j) = fun y ↦ σ y i j + t * η y i j := rfl
    have hmul : (fun y ↦ t * η y i j) = fun y ↦ t • η y i j := rfl
    rw [hfun, fderiv_fun_add (hσ.differentiableAt_entry hW hx i j)
        ((hη.differentiableAt_entry hW hx i j).const_mul t), hmul,
      fderiv_fun_const_smul (hη.differentiableAt_entry hW hx i j)]
  have hsum : (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y + t • η y) i j) x
      (EuclideanSpace.single j (1 : ℝ))) =
      (∑ j : Fin d, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j (1 : ℝ))) +
        t * ∑ j : Fin d, fderiv ℝ (fun y ↦ η y i j) x (EuclideanSpace.single j (1 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiff j, add_apply, smul_apply, smul_eq_mul]
  exact hsum

end AugmentedFunctional

/-! ### 2. First Variation of `tildeStrainEnergy` -/

section FirstVariation

variable {d : ℕ}

/-- First variation of `tildeStrainEnergy` with respect to the stress field `σ` along `η` at
`t = 0`, assuming major symmetry of `CInv` on `W`. -/
theorem hasDerivAt_tildeStrainEnergy
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    {σ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (hμ : ContDiffOn ℝ 1 μ W) :
    HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ x + t • η x) μ)
      (∫ x in Ω, (2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ)) 0 := by
  have hc0 : IntegrableOn
      (fun x ↦ ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) Ω := by
    have hcont : ContinuousOn
        (fun x ↦ ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) W :=
      ((continuousOn_applyMatrix hCInv_cont hσ.continuousOn).inner hσ.continuousOn).sub
        (hμ.continuousOn.inner (hσ.continuousOn_tensorDiv hW))
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have hc1 : IntegrableOn
      (fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ) Ω := by
    have hcont : ContinuousOn
        (fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ) W :=
      (continuousOn_const.mul
          ((continuousOn_applyMatrix hCInv_cont hσ.continuousOn).inner hη.continuousOn)).sub
        (hμ.continuousOn.inner (hη.continuousOn_tensorDiv hW))
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have hc2 : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ) W :=
      (continuousOn_applyMatrix hCInv_cont hη.continuousOn).inner hη.continuousOn
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  let c0 : ℝ := ∫ x in Ω, (⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ)
  let c1 : ℝ := ∫ x in Ω, (2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ)
  let c2 : ℝ := ∫ x in Ω, ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ
  have hpoly : (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ x + t • η x) μ) =
      fun t : ℝ ↦ c0 + t * c1 + t ^ 2 * c2 := by
    funext t
    rw [tildeStrainEnergy_def]
    have hcongr :
        (∫ x in Ω,
          (⟪applyMatrix (CInv x) (σ x + t • η x), σ x + t • η x⟫_ℝ -
            ⟪μ x, tensorDiv (fun y ↦ σ y + t • η y) x⟫_ℝ)) =
        ∫ x in Ω,
          ((⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) +
            t * (2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ) +
            t ^ 2 * ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ) := by
      refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
      have hxW : x ∈ W := hΩW hx
      rw [tensorDiv_add_smul_eq hW hσ hη t hxW, applyMatrix_add_right, applyMatrix_smul_right]
      simp only [inner_add_left, inner_add_right, frobenius_inner_smul_left,
        frobenius_inner_smul_right_real, real_inner_smul_right, RCLike.conj_to_real]
      rw [frobenius_inner_applyMatrix_comm (hCInv_maj x hxW) (η x) (σ x)]
      ring
    rw [hcongr,
      integral_add (f := fun x ↦ (⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ -
          ⟪μ x, tensorDiv σ x⟫_ℝ) +
          t * (2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ))
        (g := fun x ↦ t ^ 2 * ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ)
        (hc0.add (hc1.const_mul t)) (hc2.const_mul (t ^ 2)),
      integral_add (f := fun x ↦ ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ)
        (g := fun x ↦ t * (2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ))
        hc0 (hc1.const_mul t),
      integral_const_mul, integral_const_mul]
  rw [hpoly]
  have hd := ((hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).mul_const c1)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)
  have hval : 0 + 1 * c1 + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * c2 = c1 := by norm_num
  rwa [hval] at hd

/-- Boundary-eliminated first variation of `tildeStrainEnergy` for `d ≥ 2` when the perturbation
`η` is traction-free on `frontier Ω`, matching `ManuscriptArXiv.tex:126`. -/
theorem hasDerivAt_tildeStrainEnergy_of_traction_free (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    {σ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (hμ : ContDiffOn ℝ 1 μ W)
    (hηf : ∀ x ∈ frontier Ω, stressTraction η Ω x = 0) :
    HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ x + t • η x) μ)
      (∫ x in Ω,
        ⟪(2 : ℝ) • applyMatrix (CInv x) (σ x) + Matrix.deformationMatrix μ x, η x⟫_ℝ) 0 := by
  have hbase := hasDerivAt_tildeStrainEnergy hΩ hW hΩW hCInv_cont hCInv_maj hσ hη hμ
  have hibp := gaussGreen_tensor_displacement hd hΩ hW hΩW hη hμ
  have hbdry0 : ∫ x, ⟪μ x, stressTraction η Ω x⟫_ℝ ∂surfaceMeasure Ω = 0 := by
    rw [← hΩ.surfaceMeasure_interior]
    calc ∫ x, ⟪μ x, stressTraction η Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)
        = ∫ _, (0 : ℝ) ∂surfaceMeasure (interior Ω) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
          rw [hΩ.frontier_interior] at hx
          rw [hηf x hx, inner_zero_right]
      _ = 0 := by simp
  rw [hbdry0] at hibp
  have h1 : IntegrableOn (fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ) W :=
      continuousOn_const.mul
        ((continuousOn_applyMatrix hCInv_cont hσ.continuousOn).inner hη.continuousOn)
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have h2 : IntegrableOn (fun x ↦ ⟪μ x, tensorDiv η x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ ⟪μ x, tensorDiv η x⟫_ℝ) W :=
      hμ.continuousOn.inner (hη.continuousOn_tensorDiv hW)
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have h3 : IntegrableOn (fun x ↦ ⟪Matrix.deformationMatrix μ x, η x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ ⟪Matrix.deformationMatrix μ x, η x⟫_ℝ) W :=
      (continuousOn_deformationMatrix_of_contDiffOn hW hμ).inner hη.continuousOn
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have heq_neg :
      -(∫ x in Ω, ⟪μ x, tensorDiv η x⟫_ℝ) =
        ∫ x in Ω, ⟪Matrix.deformationMatrix μ x, η x⟫_ℝ := by
    have hcomm1 : (∫ x in Ω, ⟪μ x, tensorDiv η x⟫_ℝ) = ∫ x in Ω, ⟪tensorDiv η x, μ x⟫_ℝ :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ real_inner_comm _ _
    have hcomm2 :
        (∫ x in Ω, ⟪η x, Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)⟫_ℝ) =
          ∫ x in Ω, ⟪Matrix.deformationMatrix μ x, η x⟫_ℝ := by
      refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
      have hηs : (η x).IsSymm := (isRegularStressOn_iff.mp hη).1 x (hΩW hx)
      rw [← frobenius_inner_eq_infinitesimalStrain hηs, real_inner_comm]
    linarith [hibp, hcomm1, hcomm2]
  have hval :
      (∫ x in Ω, (2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ - ⟪μ x, tensorDiv η x⟫_ℝ)) =
        ∫ x in Ω,
          ⟪(2 : ℝ) • applyMatrix (CInv x) (σ x) + Matrix.deformationMatrix μ x, η x⟫_ℝ := by
    rw [integral_sub (f := fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ)
        (g := fun x ↦ ⟪μ x, tensorDiv η x⟫_ℝ) h1 h2,
      sub_eq_add_neg, heq_neg,
      ← integral_add (f := fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ x), η x⟫_ℝ)
        (g := fun x ↦ ⟪Matrix.deformationMatrix μ x, η x⟫_ℝ) h1 h3]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
    rw [inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real]
  rwa [hval] at hbase

/-- Symmetric-gradient version of `hasDerivAt_tildeStrainEnergy_of_traction_free`. -/
theorem hasDerivAt_tildeStrainEnergy_of_traction_free_symm (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    {σ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (hμ : ContDiffOn ℝ 1 μ W)
    (hηf : ∀ x ∈ frontier Ω, stressTraction η Ω x = 0) :
    HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ x + t • η x) μ)
      (∫ x in Ω,
        ⟪(2 : ℝ) • applyMatrix (CInv x) (σ x) +
          Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ) 0 := by
  have h := hasDerivAt_tildeStrainEnergy_of_traction_free hd hΩ hW hΩW hCInv_cont hCInv_maj
    hσ hη hμ hηf
  have heq :
      (∫ x in Ω, ⟪(2 : ℝ) • applyMatrix (CInv x) (σ x) + Matrix.deformationMatrix μ x, η x⟫_ℝ) =
        ∫ x in Ω,
          ⟪(2 : ℝ) • applyMatrix (CInv x) (σ x) +
            Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have hηs : (η x).IsSymm := (isRegularStressOn_iff.mp hη).1 x (hΩW hx)
    rw [inner_add_left, inner_add_left]
    congr 1
    rw [real_inner_comm, frobenius_inner_eq_infinitesimalStrain hηs, real_inner_comm]
  rwa [heq] at h

/-- First variation of `tildeStrainEnergy` with respect to the Lagrange multiplier `μ` along `ν`
at `t = 0`. -/
theorem hasDerivAt_tildeStrainEnergy_multiplier
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W) (hν : ContinuousOn ν W) :
    HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω σ (fun x ↦ μ x + t • ν x))
      (-(∫ x in Ω, ⟪ν x, tensorDiv σ x⟫_ℝ)) 0 := by
  have hc0 : IntegrableOn
      (fun x ↦ ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) Ω := by
    have hcont : ContinuousOn
        (fun x ↦ ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) W :=
      ((continuousOn_applyMatrix hCInv_cont hσ.continuousOn).inner hσ.continuousOn).sub
        (hμ.continuousOn.inner (hσ.continuousOn_tensorDiv hW))
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  have hc1 : IntegrableOn (fun x ↦ ⟪ν x, tensorDiv σ x⟫_ℝ) Ω := by
    have hcont : ContinuousOn (fun x ↦ ⟪ν x, tensorDiv σ x⟫_ℝ) W :=
      hν.inner (hσ.continuousOn_tensorDiv hW)
    exact (hcont.mono hΩW).integrableOn_compact hΩ.isCompact
  let c0 : ℝ := ∫ x in Ω, (⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ)
  let c1 : ℝ := -(∫ x in Ω, ⟪ν x, tensorDiv σ x⟫_ℝ)
  have hlin : (fun t : ℝ ↦ tildeStrainEnergy CInv Ω σ (fun x ↦ μ x + t • ν x)) =
      fun t : ℝ ↦ c0 + t * c1 := by
    funext t
    rw [tildeStrainEnergy_def]
    have hcongr :
        (∫ x in Ω, (⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x + t • ν x, tensorDiv σ x⟫_ℝ)) =
          ∫ x in Ω,
            ((⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ) +
              (-t) * ⟪ν x, tensorDiv σ x⟫_ℝ) := by
      refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
      rw [inner_add_left, real_inner_smul_left]; ring
    rw [hcongr,
      integral_add (f := fun x ↦ ⟪applyMatrix (CInv x) (σ x), σ x⟫_ℝ - ⟪μ x, tensorDiv σ x⟫_ℝ)
        (g := fun x ↦ (-t) * ⟪ν x, tensorDiv σ x⟫_ℝ) hc0 (hc1.const_mul (-t)),
      integral_const_mul]
    simp only [c0, c1]; ring
  rw [hlin]
  have hd := (hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).mul_const c1)
  have hval : 0 + 1 * c1 = c1 := by ring
  rwa [hval] at hd

end FirstVariation

/-! ### 3. Fundamental Variational Lemmas and Euler–Lagrange Equations -/

section EulerLagrange

variable {d : ℕ}

private lemma exists_bump_integral_pos
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompactSmoothDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : ContinuousOn g (interior Ω))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior Ω) (hg_pos : 0 < g x₀) :
    ∃ bump : ContDiffBump x₀,
      tsupport (bump : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior Ω ∧
      0 < ∫ x in Ω, bump x * g x := by
  let c : ℝ := g x₀ / 2
  have hc_pos : 0 < c := half_pos hg_pos
  have hc2 : g x₀ = 2 * c := by simp only [c]; ring
  have hopen_int : IsOpen (interior Ω) := isOpen_interior
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_int x₀ hx₀
  have hcont_at : ContinuousWithinAt g (interior Ω) x₀ := hg_cont x₀ hx₀
  rw [ContinuousWithinAt, hopen_int.nhdsWithin_eq hx₀] at hcont_at
  obtain ⟨r₂, hr₂, hr₂_lt⟩ := Metric.continuousAt_iff.mp hcont_at c hc_pos
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  have hball_sub : Metric.ball x₀ r ⊆ interior Ω :=
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  have hg_ge : ∀ x ∈ Metric.ball x₀ r, c < g x := fun x hx ↦ by
    have hdist : dist x x₀ < r₂ := (Metric.mem_ball.mp hx).trans_le (min_le_right r₁ r₂)
    have hdiff : dist (g x) (g x₀) < c := hr₂_lt hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith [hc2]
  let bump : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have htsupp : tsupport (bump : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior Ω := by
    rw [bump.tsupport_eq]
    have hrout : bump.rOut < r := by simp only [bump]; linarith
    exact (Metric.closedBall_subset_ball hrout).trans hball_sub
  refine ⟨bump, htsupp, ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ bump x * g x
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx_ball : x ∈ Metric.ball x₀ r
    · exact bump.continuous.continuousAt.mul
        ((hg_cont x (hball_sub hx_ball)).continuousAt (hopen_int.mem_nhds (hball_sub hx_ball)))
    · have hx_out : x ∈ (Metric.closedBall x₀ (r / 2))ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, not_le]
        have hle : r ≤ dist x x₀ := by simpa [Metric.mem_ball, not_lt] using hx_ball
        linarith
      have hopen_out : IsOpen (Metric.closedBall x₀ (r / 2))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen_out.mem_nhds hx_out] with y hy
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        have hdist : bump.rOut ≤ dist y x₀ := by simp only [bump]; exact hy.le
        simp [f, bump.zero_of_le_dist hdist]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hf_int : IntegrableOn f Ω := hf_cont.continuousOn.integrableOn_compact hΩ.isCompact
  have hf_nn : ∀ x ∈ Ω, 0 ≤ f x := fun x _ ↦ by
    by_cases hx_in : x ∈ Metric.ball x₀ r
    · exact mul_nonneg bump.nonneg (hc_pos.trans (hg_ge x hx_in)).le
    · have hle : bump.rOut ≤ dist x x₀ := by
        have : r ≤ dist x x₀ := by simpa [Metric.mem_ball, not_lt] using hx_in
        simp only [bump]; linarith
      simp [f, bump.zero_of_le_dist hle]
  have hsub_ball : Metric.ball x₀ (r / 4) ⊆ Ω :=
    ((Metric.ball_subset_ball (by linarith)).trans hball_sub).trans interior_subset
  have hlower : ∫ x in Metric.ball x₀ (r / 4), c ≤ ∫ x in Ω, f x := by
    calc ∫ x in Metric.ball x₀ (r / 4), c
        ≤ ∫ x in Metric.ball x₀ (r / 4), f x := by
          refine setIntegral_mono_on
            (integrableOn_const measure_ball_lt_top.ne)
            (hf_int.mono_set hsub_ball) Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
          have hb1 : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
          have hxg : c < g x := hg_ge x (Metric.ball_subset_ball (by linarith) hx)
          simp only [f, hb1, one_mul, hxg.le]
      _ ≤ ∫ x in Ω, f x := by
          refine setIntegral_mono_set hf_int ?_ (Filter.Eventually.of_forall hsub_ball)
          filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
          exact hf_nn x hx
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hlower
  have hpos_m : 0 < (volume (Metric.ball x₀ (r / 4))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by positivity)).ne'
      measure_ball_lt_top.ne
  exact lt_of_lt_of_le (mul_pos hpos_m hc_pos) hlower

/-- **Symmetric-Matrix Du Bois–Reymond Lemma**: if a continuous symmetric matrix field `A` on
`interior Ω` pairs to zero against every smooth, symmetric, compactly supported perturbation in
`interior Ω`, then `A = 0` pointwise on `interior Ω`. -/
theorem eq_zero_of_isCompactSmoothDomain_symm_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompactSmoothDomain Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_symm : ∀ x ∈ interior Ω, (A x).IsSymm)
    (hA_cont : ContinuousOn A (interior Ω))
    (hzero : ∀ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      (∀ x, (η x).IsSymm) →
      (∀ i j, ContDiff ℝ ∞ (fun x ↦ η x i j)) →
      HasCompactSupport η →
      tsupport η ⊆ interior Ω →
      ∫ x in Ω, ⟪A x, η x⟫_ℝ = 0) :
    ∀ x ∈ interior Ω, A x = 0 := by
  intro x₀ hx₀
  by_contra hne
  let S : Matrix (Fin d) (Fin d) ℝ := A x₀
  have hS_symm : S.IsSymm := hA_symm x₀ hx₀
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪A x, S⟫_ℝ
  have hg_cont : ContinuousOn g (interior Ω) := hA_cont.inner continuousOn_const
  have hg_pos : 0 < g x₀ := real_inner_self_pos.mpr hne
  obtain ⟨bump, htsupp, hint_pos⟩ := exists_bump_integral_pos hΩ hg_cont hx₀ hg_pos
  let η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ bump x • S
  have hη_symm : ∀ x, (η x).IsSymm := fun x ↦ hS_symm.smul (bump x)
  have hη_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ η x i j) := fun i j ↦
    (bump.contDiff (n := (⊤ : ℕ∞))).mul contDiff_const
  have hη_tsupp : tsupport η ⊆ tsupport (bump : EuclideanSpace ℝ (Fin d) → ℝ) :=
    closure_mono fun x hx h0 ↦ hx (by simp [η, h0])
  have hη_cs : HasCompactSupport η :=
    bump.hasCompactSupport.mono' ((subset_tsupport η).trans hη_tsupp)
  have hint0 := hzero η hη_symm hη_cd hη_cs (hη_tsupp.trans htsupp)
  have heq : (fun x ↦ ⟪A x, η x⟫_ℝ) = fun x ↦ bump x * g x := funext fun x ↦ by
    change ⟪A x, bump x • S⟫_ℝ = bump x * ⟪A x, S⟫_ℝ
    rw [frobenius_inner_smul_right_real]
  rw [heq] at hint0
  linarith

/-- Extension of `eq_zero_of_isCompactSmoothDomain_symm_integral_eq_zero` to all of `Ω` when `A`
is continuous on `Ω`, using `Ω = closure (interior Ω)`. -/
theorem eq_zero_of_isCompactSmoothDomain_symm_integral_eq_zero_on_closure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompactSmoothDomain Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_symm : ∀ x ∈ interior Ω, (A x).IsSymm)
    (hA_cont : ContinuousOn A Ω)
    (hzero : ∀ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      (∀ x, (η x).IsSymm) →
      (∀ i j, ContDiff ℝ ∞ (fun x ↦ η x i j)) →
      HasCompactSupport η →
      tsupport η ⊆ interior Ω →
      ∫ x in Ω, ⟪A x, η x⟫_ℝ = 0) :
    ∀ x ∈ Ω, A x = 0 := by
  have hint : ∀ x ∈ interior Ω, A x = 0 :=
    eq_zero_of_isCompactSmoothDomain_symm_integral_eq_zero hΩ hA_symm
      (hA_cont.mono interior_subset) hzero
  intro x hx
  have hxcl : x ∈ closure (interior Ω) := hΩ.closure_interior.symm ▸ hx
  have hlim : Filter.Tendsto A (𝓝[interior Ω] x) (𝓝 (A x)) :=
    (hA_cont x hx).tendsto.mono_left (nhdsWithin_mono x interior_subset)
  have hev0 : ∀ᶠ y in 𝓝[interior Ω] x, A y = 0 :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hint y hy
  have hneBot : (𝓝[interior Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ hy ↦ hy.symm))

/-- **Nonnegative Continuous Zero-Integral Lemma** on compact smooth domains: if `f` is continuous
and nonnegative on `Ω` with `∫ x in Ω, f x = 0`, then `f = 0` pointwise on `Ω`. -/
theorem eq_zero_of_isCompactSmoothDomain_nonneg_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompactSmoothDomain Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_nn : ∀ x ∈ Ω, 0 ≤ f x)
    (hzero : ∫ x in Ω, f x = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hf_pos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  let c : ℝ := f x₀ / 2
  have hc_pos : 0 < c := half_pos hf_pos
  have hc2 : f x₀ = 2 * c := by simp only [c]; ring
  have hcont : ContinuousWithinAt f Ω x₀ := hf_cont x₀ hx₀
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨r, hr, hr_lt⟩ := hcont c hc_pos
  have hx₀_cl : x₀ ∈ closure (interior Ω) := hΩ.closure_interior.symm ▸ hx₀
  obtain ⟨y, hy_int, hy_ball⟩ := Metric.mem_closure_iff.mp hx₀_cl r hr
  have hy_mem : y ∈ Metric.ball x₀ r ∩ interior Ω :=
    ⟨Metric.mem_ball.mpr (dist_comm x₀ y ▸ hy_ball), hy_int⟩
  have hopen : IsOpen (Metric.ball x₀ r ∩ interior Ω) := Metric.isOpen_ball.inter isOpen_interior
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen y hy_mem
  have hsub : Metric.ball y δ ⊆ Ω := hδ_sub.trans (inter_subset_right.trans interior_subset)
  have hf_int : IntegrableOn f Ω := hf_cont.integrableOn_compact hΩ.isCompact
  have hlower : ∫ x in Metric.ball y δ, c ≤ ∫ x in Ω, f x := by
    calc ∫ x in Metric.ball y δ, c
        ≤ ∫ x in Metric.ball y δ, f x := by
          refine setIntegral_mono_on
            (integrableOn_const measure_ball_lt_top.ne)
            (hf_int.mono_set hsub) Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
          have hz_mem := hδ_sub hz
          have hdist : dist (f z) (f x₀) < c := hr_lt (interior_subset hz_mem.2) hz_mem.1
          rw [Real.dist_eq, abs_lt] at hdist
          linarith [hc2]
      _ ≤ ∫ x in Ω, f x := by
          refine setIntegral_mono_set hf_int ?_ (Filter.Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with z hz
          exact hf_nn z hz
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hzero] at hlower
  have hpos_m : 0 < (volume (Metric.ball y δ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y hδ).ne' measure_ball_lt_top.ne
  nlinarith [mul_pos hpos_m hc_pos]

/-- **Vector Du Bois–Reymond Lemma**: if a continuous vector field `v` on `Ω` pairs to zero
against every smooth compactly supported perturbation in `interior Ω`, then `v = 0` on `Ω`. -/
theorem eq_zero_of_isCompactSmoothDomain_vec_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompactSmoothDomain Ω)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv_cont : ContinuousOn v Ω)
    (hzero : ∀ ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ ν → HasCompactSupport ν → tsupport ν ⊆ interior Ω →
      ∫ x in Ω, ⟪ν x, v x⟫_ℝ = 0) :
    ∀ x ∈ Ω, v x = 0 := by
  have hint : ∀ x ∈ interior Ω, v x = 0 := by
    intro x₀ hx₀
    by_contra hne
    let w : EuclideanSpace ℝ (Fin d) := v x₀
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪w, v x⟫_ℝ
    have hg_cont : ContinuousOn g (interior Ω) :=
      continuousOn_const.inner (hv_cont.mono interior_subset)
    have hg_pos : 0 < g x₀ := real_inner_self_pos.mpr hne
    obtain ⟨bump, htsupp, hint_pos⟩ := exists_bump_integral_pos hΩ hg_cont hx₀ hg_pos
    let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ bump x • w
    have hν_cd : ContDiff ℝ ∞ ν := (bump.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const
    have hν_tsupp : tsupport ν ⊆ tsupport (bump : EuclideanSpace ℝ (Fin d) → ℝ) :=
      closure_mono fun x hx h0 ↦ hx (by simp [ν, h0])
    have hν_cs : HasCompactSupport ν :=
      bump.hasCompactSupport.mono' ((subset_tsupport ν).trans hν_tsupp)
    have hint0 := hzero ν hν_cd hν_cs (hν_tsupp.trans htsupp)
    have heq : (fun x ↦ ⟪ν x, v x⟫_ℝ) = fun x ↦ bump x * g x := funext fun x ↦ by
      change ⟪bump x • w, v x⟫_ℝ = bump x * ⟪w, v x⟫_ℝ
      rw [real_inner_smul_left]
    rw [heq] at hint0
    linarith
  intro x hx
  have hxcl : x ∈ closure (interior Ω) := hΩ.closure_interior.symm ▸ hx
  have hlim : Filter.Tendsto v (𝓝[interior Ω] x) (𝓝 (v x)) :=
    (hv_cont x hx).tendsto.mono_left (nhdsWithin_mono x interior_subset)
  have hev0 : ∀ᶠ y in 𝓝[interior Ω] x, v y = 0 :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hint y hy
  have hneBot : (𝓝[interior Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun _ hy ↦ hy.symm))

/-- **Euler–Lagrange Equation for `tildeStrainEnergy` (`ManuscriptArXiv.tex:131`, Eq.
`\ref{sivaSt}`)**: if `(σ, μ)` is stationary with respect to smooth, symmetric stress
perturbations compactly supported in `interior Ω`, then `C⁻¹ σ = -(1 / 2) • ∇_s μ` pointwise on
`Ω`. -/
theorem eulerLagrange_tildeStrainEnergy (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv : ∀ x ∈ W, IsHookeTensor (CInv x))
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsRegularStressOn η W → HasCompactSupport η → tsupport η ⊆ interior Ω →
      HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ x + t • η x) μ) 0 0) :
    ∀ x ∈ Ω,
      applyMatrix (CInv x) (σ x) =
        (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x) := by
  let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ (2 : ℝ) • applyMatrix (CInv x) (σ x) +
      Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)
  have hA_symm : ∀ x ∈ interior Ω, (A x).IsSymm := fun x hx ↦ by
    have hCmin := (isHookeTensor_iff.mp (hCInv x (hΩW (interior_subset hx)))).1
    exact ((applyMatrix_isSymm hCmin (σ x)).smul 2).add
      (Matrix.isSymm_infinitesimalStrain (Matrix.deformationMatrix μ x))
  have hA_cont : ContinuousOn A Ω := by
    have hcontW : ContinuousOn A W :=
      ((continuousOn_const (c := (2 : ℝ))).smul
        (continuousOn_applyMatrix hCInv_cont hσ.continuousOn)).add
        (continuousOn_infinitesimalStrain_deformationMatrix hW hμ)
    exact hcontW.mono hΩW
  have hzero : ∀ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      (∀ x, (η x).IsSymm) →
      (∀ i j, ContDiff ℝ ∞ (fun x ↦ η x i j)) →
      HasCompactSupport η →
      tsupport η ⊆ interior Ω →
      ∫ x in Ω, ⟪A x, η x⟫_ℝ = 0 := by
    intro η hηs hηcd hηcs hηsub
    have hη_reg : IsRegularStressOn η W :=
      isRegularStressOn_iff.mpr
        ⟨fun x _ ↦ hηs x, fun i j ↦ ((hηcd i j).of_le (by simp)).contDiffOn⟩
    have hηf : ∀ x ∈ frontier Ω, stressTraction η Ω x = 0 := fun x hx ↦ by
      have hx_not_int : x ∉ interior Ω := by
        rw [hΩ.frontier_eq_diff] at hx
        exact hx.2
      have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx_not_int (hηsub h)
      simp [stressTraction_def, h0]
    have hd1 := hasDerivAt_tildeStrainEnergy_of_traction_free_symm hd hΩ hW hΩW hCInv_cont
      (fun x hx ↦ (isHookeTensor_iff.mp (hCInv x hx)).2) hσ hη_reg hμ hηf
    have hd2 := hstat η hη_reg hηcs hηsub
    exact hd1.unique hd2
  have hA0 := eq_zero_of_isCompactSmoothDomain_symm_integral_eq_zero_on_closure
    hΩ hA_symm hA_cont hzero
  intro x hx
  have hAx : A x = 0 := hA0 x hx
  have heq : (2 : ℝ) • applyMatrix (CInv x) (σ x) =
      -(Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)) :=
    eq_neg_of_add_eq_zero_left hAx
  calc applyMatrix (CInv x) (σ x)
      = ((1 / 2 : ℝ) * (2 : ℝ)) • applyMatrix (CInv x) (σ x) := by norm_num
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • applyMatrix (CInv x) (σ x)) := (smul_smul _ _ _).symm
    _ = (1 / 2 : ℝ) • (-(Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x))) := by
        rw [heq]
    _ = (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x) := by
        ext i j; simp; ring

/-- Interior strain compatibility corollary of `eulerLagrange_tildeStrainEnergy`: the strain
`C⁻¹ σ` equals `∇_s ((-1/2) • μ)` on `interior Ω`. -/
theorem isCompatibleStrain_interior_of_stationary (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv : ∀ x ∈ W, IsHookeTensor (CInv x))
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsRegularStressOn η W → HasCompactSupport η → tsupport η ⊆ interior Ω →
      HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ x + t • η x) μ) 0 0) :
    IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ x)) (interior Ω) := by
  have hEL := eulerLagrange_tildeStrainEnergy hd hΩ hW hΩW hCInv_cont hCInv hσ hμ hstat
  let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (-1 / 2 : ℝ) • μ x
  refine isCompatibleStrain_iff.mpr ⟨u,
    (contDiffOn_const (c := (-1 / 2 : ℝ))).smul (hμ.mono (interior_subset.trans hΩW)),
    fun x hx ↦ ?_⟩
  have hxW : x ∈ W := hΩW (interior_subset hx)
  have hμd : DifferentiableAt ℝ μ x :=
    (hμ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hxW)
  have hdef : Matrix.deformationMatrix u x = (-1 / 2 : ℝ) • Matrix.deformationMatrix μ x := by
    rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      show u = (-1 / 2 : ℝ) • μ by rfl, fderiv_const_smul hμd,
      ContinuousLinearMap.toLinearMap_smul, map_smul]
  rw [hEL x (interior_subset hx), hdef]
  ext i j
  simp only [Matrix.smul_apply, Matrix.infinitesimalStrain_apply, smul_eq_mul]
  ring

/-- Stationarity of `tildeStrainEnergy` with respect to compactly supported multiplier
perturbations `μ + t • ν` implies `tensorDiv σ = 0` pointwise on `Ω`
(`ManuscriptArXiv.tex:137`). -/
theorem tensorDiv_eq_zero_of_stationary_multiplier
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ ν → HasCompactSupport ν → tsupport ν ⊆ interior Ω →
      HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω σ (fun x ↦ μ x + t • ν x)) 0 0) :
    ∀ x ∈ Ω, tensorDiv σ x = 0 := by
  refine eq_zero_of_isCompactSmoothDomain_vec_integral_eq_zero hΩ
    ((hσ.continuousOn_tensorDiv hW).mono hΩW) fun ν hνcd hνcs hνsub ↦ ?_
  have hd1 := hasDerivAt_tildeStrainEnergy_multiplier hΩ hW hΩW hCInv_cont hσ hμ
    hνcd.continuous.continuousOn
  have hd2 := hstat ν hνcd hνcs hνsub
  have heq : -(∫ x in Ω, ⟪ν x, tensorDiv σ x⟫_ℝ) = 0 := hd1.unique hd2
  linarith

end EulerLagrange

/-! ### 4. Orthogonality and Lemma 1 (`\label{SEPr}` — Strain Energy Principle) -/

section StrainEnergyPrinciple

variable {d : ℕ}

/-- Symmetry of the compliance bilinear form `complianceBilin` under pointwise major symmetry. -/
theorem complianceBilin_symm
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hCInv_maj : ∀ x ∈ Ω, HasMajorSymm (CInv x))
    (σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    complianceBilin CInv Ω σ₁ σ₂ = complianceBilin CInv Ω σ₂ σ₁ := by
  rw [complianceBilin_def, complianceBilin_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  exact frobenius_inner_applyMatrix_comm (hCInv_maj x hx) (σ₁ x) (σ₂ x)

/-- Compatible–residual orthogonality: if `C⁻¹ σ_star = ∇_s u` on `Ω` for some `u ∈ C¹(W)` and
`η ∈ \mathcal{Q}_R`, then `complianceBilin CInv Ω σ_star η = 0`. -/
theorem complianceBilin_eq_zero_of_eq_infinitesimalStrain (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ_star η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 1 u W)
    (hε : ∀ x ∈ Ω, applyMatrix (CInv x) (σ_star x) =
      Matrix.infinitesimalStrain (Matrix.deformationMatrix u x))
    (hη : IsResidualStress η Ω W) :
    complianceBilin CInv Ω σ_star η = 0 := by
  rw [complianceBilin_def]
  have heq :
      (∫ x in Ω, ⟪applyMatrix (CInv x) (σ_star x), η x⟫_ℝ) =
        ∫ x in Ω, ⟪η x, Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    rw [hε x hx, real_inner_comm]
  rw [heq]
  exact integral_residual_inner_infinitesimalStrain_eq_zero hd hΩ hW hΩW hη hu

/-- Compatible–residual orthogonality when `applyMatrix (CInv ·) (σ_star ·)` satisfies
`IsCompatibleStrain · W`. -/
theorem complianceBilin_eq_zero_of_isCompatibleStrain (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {σ_star η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcompat : IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ_star x)) W)
    (hη : IsResidualStress η Ω W) :
    complianceBilin CInv Ω σ_star η = 0 := by
  rcases isCompatibleStrain_iff.mp hcompat with ⟨u, hu, hε⟩
  exact complianceBilin_eq_zero_of_eq_infinitesimalStrain hd hΩ hW hΩW hu
    (fun x hx ↦ hε x (hΩW hx)) hη

/-- Quadratic expansion of `strainEnergy` for sums of regular stress fields. -/
theorem strainEnergy_add
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hσ₁ : IsRegularStressOn σ₁ W) (hσ₂ : IsRegularStressOn σ₂ W) :
    strainEnergy CInv Ω (fun x ↦ σ₁ x + σ₂ x) =
      strainEnergy CInv Ω σ₁ + 2 * complianceBilin CInv Ω σ₁ σ₂ + strainEnergy CInv Ω σ₂ := by
  have h1 : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ₁ x), σ₁ x⟫_ℝ) Ω :=
    (((continuousOn_applyMatrix hCInv_cont hσ₁.continuousOn).inner hσ₁.continuousOn).mono
      hΩW).integrableOn_compact hΩ.isCompact
  have h12 : IntegrableOn (fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ₁ x), σ₂ x⟫_ℝ) Ω :=
    ((continuousOn_const.mul ((continuousOn_applyMatrix hCInv_cont hσ₁.continuousOn).inner
      hσ₂.continuousOn)).mono hΩW).integrableOn_compact hΩ.isCompact
  have h2 : IntegrableOn (fun x ↦ ⟪applyMatrix (CInv x) (σ₂ x), σ₂ x⟫_ℝ) Ω :=
    (((continuousOn_applyMatrix hCInv_cont hσ₂.continuousOn).inner hσ₂.continuousOn).mono
      hΩW).integrableOn_compact hΩ.isCompact
  rw [strainEnergy_def]
  have hcongr :
      (∫ x in Ω, ⟪applyMatrix (CInv x) (σ₁ x + σ₂ x), σ₁ x + σ₂ x⟫_ℝ) =
        ∫ x in Ω,
          (⟪applyMatrix (CInv x) (σ₁ x), σ₁ x⟫_ℝ +
            2 * ⟪applyMatrix (CInv x) (σ₁ x), σ₂ x⟫_ℝ +
            ⟪applyMatrix (CInv x) (σ₂ x), σ₂ x⟫_ℝ) := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    rw [applyMatrix_add_right, inner_add_left, inner_add_right, inner_add_right,
      frobenius_inner_applyMatrix_comm (hCInv_maj x (hΩW hx)) (σ₂ x) (σ₁ x)]
    ring
  rw [hcongr,
    integral_add (f := fun x ↦ ⟪applyMatrix (CInv x) (σ₁ x), σ₁ x⟫_ℝ +
        2 * ⟪applyMatrix (CInv x) (σ₁ x), σ₂ x⟫_ℝ)
      (g := fun x ↦ ⟪applyMatrix (CInv x) (σ₂ x), σ₂ x⟫_ℝ) (h1.add h12) h2,
    integral_add (f := fun x ↦ ⟪applyMatrix (CInv x) (σ₁ x), σ₁ x⟫_ℝ)
      (g := fun x ↦ 2 * ⟪applyMatrix (CInv x) (σ₁ x), σ₂ x⟫_ℝ) h1 h12,
    integral_const_mul, strainEnergy_def, complianceBilin_def, strainEnergy_def]

/-- **Pythagorean Identity for Strain Energy**: if `σ_star` and `σ` are both equilibrium stresses
in `\mathcal{Q}` and `σ_star` has compatible strain on `W`, then
`\mathcal{E}(σ) = \mathcal{E}(σ_star) + \mathcal{E}(σ - σ_star)`. -/
theorem strainEnergy_eq_add_of_compatible (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ_star σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hσ_star : IsEquilibriumStress σ_star Ω W τ) (hσ : IsEquilibriumStress σ Ω W τ)
    (hcompat : IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ_star x)) W) :
    strainEnergy CInv Ω σ =
      strainEnergy CInv Ω σ_star + strainEnergy CInv Ω (fun x ↦ σ x - σ_star x) := by
  let η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ σ x - σ_star x
  have hη_res : IsResidualStress η Ω W := isResidualStress_sub hW hΩW hσ hσ_star
  have hσ_star_reg : IsRegularStressOn σ_star W :=
    (isTractionAdmissible_iff.mp (isEquilibriumStress_iff.mp hσ_star).1).1
  have hη_reg : IsRegularStressOn η W := (isResidualStress_iff.mp hη_res).1
  have hsum : (fun x ↦ σ_star x + η x) = σ := funext fun x ↦ add_sub_cancel (σ_star x) (σ x)
  have hexp := strainEnergy_add hΩ hΩW hCInv_cont hCInv_maj hσ_star_reg hη_reg
  have horth := complianceBilin_eq_zero_of_isCompatibleStrain hd hΩ hW hΩW hcompat hη_res
  rw [hsum, horth, mul_zero, add_zero] at hexp
  exact hexp

/-- **Lemma 1 (`\label{SEPr}` — Strain Energy Principle)**: if `CInv` is positive semidefinite
on symmetric matrices and `σ_star ∈ \mathcal{Q}` has compatible strain `C⁻¹ σ_star = ∇_s u`,
then `σ_star` globally minimizes `strainEnergy CInv Ω` over `\mathcal{Q}`. -/
theorem strainEnergy_principle (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    (hpsd : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm →
      0 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ_star σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hσ_star : IsEquilibriumStress σ_star Ω W τ) (hσ : IsEquilibriumStress σ Ω W τ)
    (hcompat : IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ_star x)) W) :
    strainEnergy CInv Ω σ_star ≤ strainEnergy CInv Ω σ := by
  rw [strainEnergy_eq_add_of_compatible hd hΩ hW hΩW hCInv_cont hCInv_maj hσ_star hσ hcompat]
  have hη_res := isResidualStress_sub hW hΩW hσ hσ_star
  have hη_symm : ∀ x ∈ Ω, (σ x - σ_star x).IsSymm := fun x hx ↦
    (isRegularStressOn_iff.mp (isResidualStress_iff.mp hη_res).1).1 x (hΩW hx)
  have hnn : 0 ≤ strainEnergy CInv Ω (fun x ↦ σ x - σ_star x) := by
    rw [strainEnergy_def]
    exact setIntegral_nonneg hΩ.isClosed.measurableSet fun x hx ↦
      hpsd x hx (σ x - σ_star x) (hη_symm x hx)
  linarith

/-- Stationarity-based form of Lemma 1: if `(σ_star, μ)` is an equilibrium stationary point of
`tildeStrainEnergy` (so `u = (-1/2) • μ` is `C¹` on `W` and `C⁻¹ σ_star = ∇_s u` on `Ω`), then
`σ_star` minimizes `strainEnergy` over `\mathcal{Q}`. -/
theorem strainEnergy_principle_of_stationary (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv : ∀ x ∈ W, IsHookeTensor (CInv x))
    (hpsd : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm →
      0 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ_star σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ_star : IsEquilibriumStress σ_star Ω W τ) (hσ : IsEquilibriumStress σ Ω W τ)
    (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsRegularStressOn η W → HasCompactSupport η → tsupport η ⊆ interior Ω →
      HasDerivAt (fun t : ℝ ↦ tildeStrainEnergy CInv Ω (fun x ↦ σ_star x + t • η x) μ) 0 0) :
    strainEnergy CInv Ω σ_star ≤ strainEnergy CInv Ω σ := by
  have hσ_star_reg : IsRegularStressOn σ_star W :=
    (isTractionAdmissible_iff.mp (isEquilibriumStress_iff.mp hσ_star).1).1
  have hEL := eulerLagrange_tildeStrainEnergy hd hΩ hW hΩW hCInv_cont hCInv hσ_star_reg hμ hstat
  let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (-1 / 2 : ℝ) • μ x
  have hu : ContDiffOn ℝ 1 u W := (contDiffOn_const (c := (-1 / 2 : ℝ))).smul hμ
  have hε : ∀ x ∈ Ω,
      applyMatrix (CInv x) (σ_star x) =
        Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := fun x hx ↦ by
    have hμd : DifferentiableAt ℝ μ x :=
      (hμ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hΩW hx))
    have hdef : Matrix.deformationMatrix u x = (-1 / 2 : ℝ) • Matrix.deformationMatrix μ x := by
      rw [Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
        show u = (-1 / 2 : ℝ) • μ by rfl, fderiv_const_smul hμd,
        ContinuousLinearMap.toLinearMap_smul, map_smul]
    rw [hEL x hx, hdef]
    ext i j
    simp only [Matrix.smul_apply, Matrix.infinitesimalStrain_apply, smul_eq_mul]
    ring
  have hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x) := fun x hx ↦
    (isHookeTensor_iff.mp (hCInv x hx)).2
  let η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ σ x - σ_star x
  have hη_res : IsResidualStress η Ω W := isResidualStress_sub hW hΩW hσ hσ_star
  have hη_reg : IsRegularStressOn η W := (isResidualStress_iff.mp hη_res).1
  have hsum : (fun x ↦ σ_star x + η x) = σ := funext fun x ↦ add_sub_cancel (σ_star x) (σ x)
  have hexp := strainEnergy_add hΩ hΩW hCInv_cont hCInv_maj hσ_star_reg hη_reg
  have horth := complianceBilin_eq_zero_of_eq_infinitesimalStrain hd hΩ hW hΩW hu hε hη_res
  rw [hsum, horth, mul_zero, add_zero] at hexp
  have hnn : 0 ≤ strainEnergy CInv Ω η := by
    rw [strainEnergy_def]
    exact setIntegral_nonneg hΩ.isClosed.measurableSet fun x hx ↦
      hpsd x hx (η x) ((isRegularStressOn_iff.mp hη_reg).1 x (hΩW hx))
  linarith

/-- **Strict Uniqueness of the Strain-Energy Minimizer**: under strict positive definiteness of
`CInv` on nonzero symmetric stresses, any `σ ∈ \mathcal{Q}` achieving the same strain energy as a
compatible equilibrium stress `σ_star` coincides pointwise with `σ_star` on `Ω`. -/
theorem eqOn_of_strainEnergy_eq (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    (hpos : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm → S ≠ 0 →
      0 < ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ_star σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hσ_star : IsEquilibriumStress σ_star Ω W τ) (hσ : IsEquilibriumStress σ Ω W τ)
    (hcompat : IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ_star x)) W)
    (heq : strainEnergy CInv Ω σ = strainEnergy CInv Ω σ_star) :
    ∀ x ∈ Ω, σ x = σ_star x := by
  have hexp :=
    strainEnergy_eq_add_of_compatible hd hΩ hW hΩW hCInv_cont hCInv_maj hσ_star hσ hcompat
  have hdiff0 : strainEnergy CInv Ω (fun x ↦ σ x - σ_star x) = 0 := by linarith
  let η : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x ↦ σ x - σ_star x
  have hη_res : IsResidualStress η Ω W := isResidualStress_sub hW hΩW hσ hσ_star
  have hη_reg : IsRegularStressOn η W := (isResidualStress_iff.mp hη_res).1
  have hη_symm : ∀ x ∈ Ω, (η x).IsSymm := fun x hx ↦
    (isRegularStressOn_iff.mp hη_reg).1 x (hΩW hx)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ
  have hf_cont : ContinuousOn f Ω :=
    ((continuousOn_applyMatrix hCInv_cont hη_reg.continuousOn).inner hη_reg.continuousOn).mono hΩW
  have hf_nn : ∀ x ∈ Ω, 0 ≤ f x := fun x hx ↦ by
    by_cases h0 : η x = 0
    · simp [f, h0]
    · exact (hpos x hx (η x) (hη_symm x hx) h0).le
  have hint0 : ∫ x in Ω, f x = 0 := by
    change ∫ x in Ω, ⟪applyMatrix (CInv x) (σ x - σ_star x), σ x - σ_star x⟫_ℝ = 0
    rwa [← strainEnergy_def]
  have hf0 := eq_zero_of_isCompactSmoothDomain_nonneg_integral_eq_zero hΩ hf_cont hf_nn hint0
  intro x hx
  by_contra hne
  have hsub_ne : η x ≠ 0 := sub_ne_zero.mpr hne
  have hlt := hpos x hx (η x) (hη_symm x hx) hsub_ne
  have hx0 : f x = 0 := hf0 x hx
  change ⟪applyMatrix (CInv x) (η x), η x⟫_ℝ = 0 at hx0
  linarith

/-- **Uniqueness of Compatible Equilibrium Stresses (`\cite{payne}`)**: two equilibrium stresses
in `\mathcal{Q}` that both possess compatible strains must agree pointwise on `Ω`. -/
theorem eqOn_of_isCompatibleStrain_isEquilibriumStress (hd : 2 ≤ d)
    {CInv : EuclideanSpace ℝ (Fin d) → FourthOrderTensor (Fin d)}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hCInv_cont : ContinuousOn CInv W) (hCInv_maj : ∀ x ∈ W, HasMajorSymm (CInv x))
    (hpos : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm → S ≠ 0 →
      0 < ⟪applyMatrix (CInv x) S, S⟫_ℝ)
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hσ₁ : IsEquilibriumStress σ₁ Ω W τ) (hσ₂ : IsEquilibriumStress σ₂ Ω W τ)
    (hc₁ : IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ₁ x)) W)
    (hc₂ : IsCompatibleStrain (fun x ↦ applyMatrix (CInv x) (σ₂ x)) W) :
    ∀ x ∈ Ω, σ₁ x = σ₂ x := by
  have hpsd : ∀ x ∈ Ω, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm →
      0 ≤ ⟪applyMatrix (CInv x) S, S⟫_ℝ := fun x hx S hS ↦ by
    by_cases h0 : S = 0
    · simp [h0]
    · exact (hpos x hx S hS h0).le
  have hle1 : strainEnergy CInv Ω σ₁ ≤ strainEnergy CInv Ω σ₂ :=
    strainEnergy_principle hd hΩ hW hΩW hCInv_cont hCInv_maj hpsd hσ₁ hσ₂ hc₁
  have hle2 : strainEnergy CInv Ω σ₂ ≤ strainEnergy CInv Ω σ₁ :=
    strainEnergy_principle hd hΩ hW hΩW hCInv_cont hCInv_maj hpsd hσ₂ hσ₁ hc₂
  exact eqOn_of_strainEnergy_eq hd hΩ hW hΩW hCInv_cont hCInv_maj hpos hσ₂ hσ₁ hc₂
    (le_antisymm hle1 hle2)

/-- Specialization of Lemma 1 (`strainEnergy_principle`) to homogeneous isotropic plane-strain
compliance `planeStrainCompliance Y ν` (`0 < Y`, `-1 < ν < 1 / 2`). -/
theorem strainEnergy_principle_planeStrain {Y ν : ℝ} (hY : 0 < Y) (h1 : -1 < ν) (h2 : ν < 1 / 2)
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ_star σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsEquilibriumStress σ_star Ω W τ) (hσ : IsEquilibriumStress σ Ω W τ)
    (hcompat : IsCompatibleStrain
      (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ_star x)) W) :
    strainEnergy (fun _ ↦ planeStrainCompliance Y ν) Ω σ_star ≤
      strainEnergy (fun _ ↦ planeStrainCompliance Y ν) Ω σ := by
  have hmaj : ∀ x ∈ W, HasMajorSymm (planeStrainCompliance Y ν) := fun _ _ ↦
    (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).2
  have hpsd : ∀ x ∈ Ω, ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.IsSymm →
      0 ≤ ⟪applyMatrix (planeStrainCompliance Y ν) S, S⟫_ℝ := fun _ _ S hS ↦ by
    by_cases h0 : S = 0
    · simp [h0]
    · exact (frobenius_inner_planeStrainCompliance_pos hY h1 h2 hS h0).le
  exact strainEnergy_principle (by norm_num) hΩ hW hΩW continuousOn_const hmaj hpsd
    hσ_star hσ hcompat

/-- Strict uniqueness of the plane-strain `strainEnergy` minimizer for `0 < Y` and
`-1 < ν < 1 / 2`. -/
theorem eqOn_of_strainEnergy_eq_planeStrain {Y ν : ℝ} (hY : 0 < Y) (h1 : -1 < ν) (h2 : ν < 1 / 2)
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ_star σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsEquilibriumStress σ_star Ω W τ) (hσ : IsEquilibriumStress σ Ω W τ)
    (hcompat : IsCompatibleStrain
      (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ_star x)) W)
    (heq : strainEnergy (fun _ ↦ planeStrainCompliance Y ν) Ω σ =
      strainEnergy (fun _ ↦ planeStrainCompliance Y ν) Ω σ_star) :
    ∀ x ∈ Ω, σ x = σ_star x := by
  have hmaj : ∀ x ∈ W, HasMajorSymm (planeStrainCompliance Y ν) := fun _ _ ↦
    (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).2
  have hpos : ∀ x ∈ Ω, ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.IsSymm → S ≠ 0 →
      0 < ⟪applyMatrix (planeStrainCompliance Y ν) S, S⟫_ℝ := fun _ _ _ hS hne ↦
    frobenius_inner_planeStrainCompliance_pos hY h1 h2 hS hne
  exact eqOn_of_strainEnergy_eq (by norm_num) hΩ hW hΩW continuousOn_const hmaj hpos
    hσ_star hσ hcompat heq

/-- Uniqueness of compatible plane-strain equilibrium stresses for `0 < Y` and
`-1 < ν < 1 / 2`. -/
theorem eqOn_of_isCompatibleStrain_planeStrain {Y ν : ℝ} (hY : 0 < Y) (h1 : -1 < ν)
    (h2 : ν < 1 / 2)
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ₁ : IsEquilibriumStress σ₁ Ω W τ) (hσ₂ : IsEquilibriumStress σ₂ Ω W τ)
    (hc₁ : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ₁ x)) W)
    (hc₂ : IsCompatibleStrain (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ₂ x)) W) :
    ∀ x ∈ Ω, σ₁ x = σ₂ x := by
  have hmaj : ∀ x ∈ W, HasMajorSymm (planeStrainCompliance Y ν) := fun _ _ ↦
    (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).2
  have hpos : ∀ x ∈ Ω, ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.IsSymm → S ≠ 0 →
      0 < ⟪applyMatrix (planeStrainCompliance Y ν) S, S⟫_ℝ := fun _ _ _ hS hne ↦
    frobenius_inner_planeStrainCompliance_pos hY h1 h2 hS hne
  exact eqOn_of_isCompatibleStrain_isEquilibriumStress (by norm_num) hΩ hW hΩW
    continuousOn_const hmaj hpos hσ₁ hσ₂ hc₁ hc₂

end StrainEnergyPrinciple

end Papers.arxiv_2304_13251
