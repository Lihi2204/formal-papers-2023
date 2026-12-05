module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.TwoScaleCalculus

/-!
# Two-Scale Momentum Asymptotic Expansion

Formalizes the non-dimensional conservative momentum balance residual, its two-scale asymptotic
expansion along `(u₀ + ε u₁, v₀ + ε v₁, p₀ + ε p₁)`, leading-order pressure independence
`∇_y p₀ = 0`, and `HasDerivAt` coefficient extraction from Section 3.2 and Appendix C of Kelm,
Bringedal, and Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint) under standard Lean axioms.

## Main declarations

- **Residual & higher-order remainders**: `momentumResidual`, `momentumResidual_def`,
  `viscousTwoScaleRem`, `capillaryTwoScaleRem`, `convectionTwoScaleExpand`, `momentumHigherOrder`.
- **Asymptotic expansion & leading order**: `momentum_asymptotic_expansion`,
  `spatialGrad_p₀_eq_zero_of_momentum_leading`, `momentum_formal_hasDerivAt`.
- **Discrepancy witness**: `momentumLeading_missing_re_discrepancy`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  `\label{eq:hom_viscosity}`, `\label{app:homogenization}`.

## Formalization Notes

1. The omitted `1 / \mathrm{Re}` factor in the capillary force of `\label{eq:non-dim_momentum}`
   propagates into `\label{eq:expansions_mom_-3}` (Eq. 21b, line 670) and Appendix C
   (`\label{app:homogenization}`, lines 2307, 2334, 2343), which print `\mathrm{Ca}^{-1}`
   instead of `(\mathrm{Re}\,\mathrm{Ca})^{-1}`. `momentumResidual`, `momentumHigherOrder`,
   `momentum_asymptotic_expansion`, and `momentum_formal_hasDerivAt` use the consistent
   prefactor `(re * ca)⁻¹`, and `momentumLeading_missing_re_discrepancy` establishes the
   discrepancy with the literal printed capillary force.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function Laplacian TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Non-Dimensional Momentum Residual and Two-Scale Remainders -/

section MomentumExpansion
variable {d : ℕ}

/-- Non-dimensional conservative momentum balance residual with capillary prefactor
`ε * (re * ca)⁻¹ * (3 * xi / 2)`. -/
@[expose] def momentumResidual (R M eu re fr ca xi : ℝ) (gravDir : ℝ^d) (ε : ℝ)
    (u : ℝ → ℝ^d → ℝ) (v : ℝ → ℝ^d → ℝ^d) (p : ℝ → ℝ^d → ℝ) (t : ℝ) (x : ℝ^d) : ℝ^d :=
  -deriv (fun s ↦ dimlessLinearProp R (u s x) • v s x) t -
    divOuterProd (fun z ↦ dimlessLinearProp R (u t z) • v t z) (v t) x -
    eu • spatialGrad (p t) x +
    re⁻¹ • divMatrix (fun y ↦ newtonViscousStress (dimlessLinearProp M (u t y)) 0
      (gradMatrix (v t) y)) x -
    (fr ^ 2)⁻¹ • (dimlessLinearProp R (u t x) • gravDir) -
    (ε * (re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor (u t)) x

theorem momentumResidual_def (R M eu re fr ca xi : ℝ) (gravDir : ℝ^d) (ε : ℝ)
    (u : ℝ → ℝ^d → ℝ) (v : ℝ → ℝ^d → ℝ^d) (p : ℝ → ℝ^d → ℝ) (t : ℝ) (x : ℝ^d) :
    momentumResidual R M eu re fr ca xi gravDir ε u v p t x =
      -deriv (fun s ↦ dimlessLinearProp R (u s x) • v s x) t -
        divOuterProd (fun z ↦ dimlessLinearProp R (u t z) • v t z) (v t) x -
        eu • spatialGrad (p t) x +
        re⁻¹ • divMatrix (fun y ↦ newtonViscousStress (dimlessLinearProp M (u t y)) 0
          (gradMatrix (v t) y)) x -
        (fr ^ 2)⁻¹ • (dimlessLinearProp R (u t x) • gravDir) -
        (ε * (re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor (u t)) x := rfl

/-- `O(1)`-normalized higher-order remainder of the two-scale viscous stress divergence. -/
@[expose] def viscousTwoScaleRem (M : ℝ) (u₀ u₁ : ℝ^d → ℝ^d → ℝ) (v₀ v₁ : ℝ^d → ℝ^d → ℝ^d)
    (ε : ℝ) (x y : ℝ^d) : ℝ^d :=
  let μ₀ := fun z w ↦ dimlessLinearProp M (u₀ z w)
  let μ₁ := fun z w ↦ u₁ z w * (M - 1)
  let sX := fun (v : ℝ^d → ℝ^d → ℝ^d) z w ↦ (2 : ℝ) • symmGrad (fun a ↦ v a w) z -
    (2 / 3 : ℝ) • (spatialDiv (fun a ↦ v a w) z • (1 : Matrix (Fin d) (Fin d) ℝ))
  let sY := fun (v : ℝ^d → ℝ^d → ℝ^d) z w ↦ (2 : ℝ) • symmGrad (v z) w -
    (2 / 3 : ℝ) • (spatialDiv (v z) w • (1 : Matrix (Fin d) (Fin d) ℝ))
  let σ₀ := fun z w ↦ μ₀ z w • sY v₀ z w
  let σ₁ := fun z w ↦ μ₀ z w • (sX v₀ z w + sY v₁ z w) + μ₁ z w • sY v₀ z w
  let σ₂ := fun z w ↦ μ₀ z w • sX v₁ z w + μ₁ z w • (sX v₀ z w + sY v₁ z w)
  let σ₃ := fun z w ↦ μ₁ z w • sX v₁ z w
  (divMatrix (fun z ↦ σ₀ z y) x + divMatrix (σ₁ x) y) +
    ε • (divMatrix (fun z ↦ σ₁ z y) x + divMatrix (σ₂ x) y) +
    ε ^ 2 • (divMatrix (fun z ↦ σ₂ z y) x + divMatrix (σ₃ x) y) +
    ε ^ 3 • divMatrix (fun z ↦ σ₃ z y) x

/-- `O(1)`-normalized higher-order remainder of the two-scale capillary tensor divergence. -/
@[expose] def capillaryTwoScaleRem (u₀ u₁ : ℝ^d → ℝ^d → ℝ) (ε : ℝ) (x y : ℝ^d) : ℝ^d :=
  let gx := fun (u : ℝ^d → ℝ^d → ℝ) z w ↦ spatialGrad (fun a ↦ u a w) z
  let gy := fun (u : ℝ^d → ℝ^d → ℝ) z w ↦ spatialGrad (u z) w
  let κ₀ := fun z w ↦ Matrix.vecMulVec (gy u₀ z w) (gy u₀ z w)
  let κ₁ := fun z w ↦ Matrix.vecMulVec (gy u₀ z w) (gx u₀ z w + gy u₁ z w) +
    Matrix.vecMulVec (gx u₀ z w + gy u₁ z w) (gy u₀ z w)
  let κ₂ := fun z w ↦ Matrix.vecMulVec (gx u₀ z w + gy u₁ z w) (gx u₀ z w + gy u₁ z w) +
    Matrix.vecMulVec (gy u₀ z w) (gx u₁ z w) + Matrix.vecMulVec (gx u₁ z w) (gy u₀ z w)
  let κ₃ := fun z w ↦ Matrix.vecMulVec (gx u₀ z w + gy u₁ z w) (gx u₁ z w) +
    Matrix.vecMulVec (gx u₁ z w) (gx u₀ z w + gy u₁ z w)
  let κ₄ := fun z w ↦ Matrix.vecMulVec (gx u₁ z w) (gx u₁ z w)
  (divMatrix (fun z ↦ κ₀ z y) x + divMatrix (κ₁ x) y) +
    ε • (divMatrix (fun z ↦ κ₁ z y) x + divMatrix (κ₂ x) y) +
    ε ^ 2 • (divMatrix (fun z ↦ κ₂ z y) x + divMatrix (κ₃ x) y) +
    ε ^ 3 • (divMatrix (fun z ↦ κ₃ z y) x + divMatrix (κ₄ x) y) +
    ε ^ 4 • divMatrix (fun z ↦ κ₄ z y) x

/-- Full `ε⁻¹`-scaled two-scale convective divergence `div (ρ v ⊗ v)`. -/
@[expose] def convectionTwoScaleExpand (R : ℝ) (u₀ u₁ : ℝ^d → ℝ^d → ℝ)
    (v₀ v₁ : ℝ^d → ℝ^d → ℝ^d) (ε : ℝ) (x y : ℝ^d) : ℝ^d :=
  let ρ₀ := fun z w ↦ dimlessLinearProp R (u₀ z w)
  let ρ₁ := fun z w ↦ u₁ z w * (R - 1)
  divOuterProd (fun w ↦ ρ₀ x w • v₀ x w) (v₀ x) y +
    ε • (divOuterProd (fun z ↦ ρ₀ z y • v₀ z y) (fun z ↦ v₀ z y) x +
      divOuterProd (fun w ↦ ρ₀ x w • v₁ x w + ρ₁ x w • v₀ x w) (v₀ x) y +
      divOuterProd (fun w ↦ ρ₀ x w • v₀ x w) (v₁ x) y) +
    ε ^ 2 • (divOuterProd (fun z ↦ ρ₀ z y • v₁ z y + ρ₁ z y • v₀ z y) (fun z ↦ v₀ z y) x +
      divOuterProd (fun z ↦ ρ₀ z y • v₀ z y) (fun z ↦ v₁ z y) x +
      divOuterProd (fun w ↦ ρ₁ x w • v₁ x w) (v₀ x) y +
      divOuterProd (fun w ↦ ρ₀ x w • v₁ x w + ρ₁ x w • v₀ x w) (v₁ x) y) +
    ε ^ 3 • (divOuterProd (fun z ↦ ρ₁ z y • v₁ z y) (fun z ↦ v₀ z y) x +
      divOuterProd (fun z ↦ ρ₀ z y • v₁ z y + ρ₁ z y • v₀ z y) (fun z ↦ v₁ z y) x +
      divOuterProd (fun w ↦ ρ₁ x w • v₁ x w) (v₁ x) y) +
    ε ^ 4 • divOuterProd (fun z ↦ ρ₁ z y • v₁ z y) (fun z ↦ v₁ z y) x

/-- Explicit higher-order (`O(ε⁻¹)` after factoring `ε⁻¹`) remainder of the two-scale momentum
expansion along `(u₀ + ε u₁, v₀ + ε v₁, p₀ + ε p₁)`. -/
@[expose] def momentumHigherOrder (R M euBar re fr ca xi : ℝ) (gravDir : ℝ^d)
    (u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ) (v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d) (p₁ : ℝ → ℝ^d → ℝ^d → ℝ)
    (ε t : ℝ) (x y : ℝ^d) : ℝ^d :=
  -ε • (deriv (fun s ↦ dimlessLinearProp R (u₀ s x y) • v₀ s x y) t +
      ε • deriv (fun s ↦ dimlessLinearProp R (u₀ s x y) • v₁ s x y +
        (u₁ s x y * (R - 1)) • v₀ s x y) t +
      ε ^ 2 • deriv (fun s ↦ (u₁ s x y * (R - 1)) • v₁ s x y) t) -
    convectionTwoScaleExpand R (u₀ t) (u₁ t) (v₀ t) (v₁ t) ε x y -
    euBar • spatialGrad (fun z ↦ p₁ t z y) x +
    re⁻¹ • viscousTwoScaleRem M (u₀ t) (u₁ t) (v₀ t) (v₁ t) ε x y -
    (ε * (fr ^ 2)⁻¹) • ((dimlessLinearProp R (u₀ t x y) + ε * (u₁ t x y * (R - 1))) • gravDir) -
    ((re * ca)⁻¹ * ((3 * xi) / 2)) • capillaryTwoScaleRem (u₀ t) (u₁ t) ε x y

/-! ### 2. Private Two-Scale Operator Expansion Helpers -/

private lemma symmGrad_add_smul {u v : ℝ^d → ℝ^d} {z : ℝ^d} (c : ℝ)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    symmGrad (fun a ↦ u a + c • v a) z = symmGrad u z + c • symmGrad v z := by
  ext i j
  simp only [symmGrad_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h0i : DifferentiableAt ℝ (fun a ↦ u a i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hu
  have h1i : DifferentiableAt ℝ (fun a ↦ v a i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hv
  have h0j : DifferentiableAt ℝ (fun a ↦ u a j) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp z hu
  have h1j : DifferentiableAt ℝ (fun a ↦ v a j) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp z hv
  have h1is : DifferentiableAt ℝ (fun a ↦ c • v a i) z := h1i.const_smul c
  have h1js : DifferentiableAt ℝ (fun a ↦ c • v a j) z := h1j.const_smul c
  rw [show (fun a ↦ (u a + c • v a) i) = fun a ↦ u a i + c • v a i from rfl,
    show (fun a ↦ (u a + c • v a) j) = fun a ↦ u a j + c • v a j from rfl,
    partialDeriv_add j h0i h1is, partialDeriv_const_smul j c h1i,
    partialDeriv_add i h0j h1js, partialDeriv_const_smul i c h1j, smul_eq_mul, smul_eq_mul]
  ring

private lemma contDiffAt_strain_fst {v : ℝ^d → ℝ^d → ℝ^d} {x y : ℝ^d}
    (hv : ContDiffAt ℝ 2 (uncurry v) (x, y)) (i j : Fin d) :
    ContDiffAt ℝ 1 (fun p : ℝ^d × ℝ^d ↦ ((2 : ℝ) • symmGrad (fun a ↦ v a p.2) p.1 -
      (2 / 3 : ℝ) • (spatialDiv (fun a ↦ v a p.2) p.1 • (1 : Matrix (Fin d) (Fin d) ℝ))) i j)
      (x, y) := by
  have hc : ∀ k : Fin d, ContDiffAt ℝ 2 (uncurry fun a b ↦ v a b k) (x, y) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp (x, y) hv
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, symmGrad_apply, spatialDiv_apply]
    using (contDiffAt_const.mul (contDiffAt_const.mul
      ((contDiffAt_partialDeriv_fst j (hc i)).add (contDiffAt_partialDeriv_fst i (hc j))))).sub
      (contDiffAt_const.mul ((ContDiffAt.sum fun k _ ↦
        contDiffAt_partialDeriv_fst k (hc k)).mul contDiffAt_const))

private lemma contDiffAt_strain_snd {v : ℝ^d → ℝ^d → ℝ^d} {x y : ℝ^d}
    (hv : ContDiffAt ℝ 2 (uncurry v) (x, y)) (i j : Fin d) :
    ContDiffAt ℝ 1 (fun p : ℝ^d × ℝ^d ↦ ((2 : ℝ) • symmGrad (v p.1) p.2 -
      (2 / 3 : ℝ) • (spatialDiv (v p.1) p.2 • (1 : Matrix (Fin d) (Fin d) ℝ))) i j) (x, y) := by
  have hc : ∀ k : Fin d, ContDiffAt ℝ 2 (uncurry fun a b ↦ v a b k) (x, y) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp (x, y) hv
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, symmGrad_apply, spatialDiv_apply]
    using (contDiffAt_const.mul (contDiffAt_const.mul
      ((contDiffAt_partialDeriv_snd j (hc i)).add (contDiffAt_partialDeriv_snd i (hc j))))).sub
      (contDiffAt_const.mul ((ContDiffAt.sum fun k _ ↦
        contDiffAt_partialDeriv_snd k (hc k)).mul contDiffAt_const))

private lemma diffAt_grad_fst {u : ℝ^d → ℝ^d → ℝ} {x y : ℝ^d}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, y)) (i : Fin d) :
    DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ spatialGrad (fun a ↦ u a p.2) p.1 i) (x, y) := by
  rw [show (fun p : ℝ^d × ℝ^d ↦ spatialGrad (fun a ↦ u a p.2) p.1 i) =
    fun p ↦ partialDeriv i (fun a ↦ u a p.2) p.1 from funext fun p ↦ spatialGrad_apply _ _ i]
  exact (contDiffAt_partialDeriv_fst i hu).differentiableAt one_ne_zero

private lemma diffAt_grad_snd {u : ℝ^d → ℝ^d → ℝ} {x y : ℝ^d}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, y)) (i : Fin d) :
    DifferentiableAt ℝ (fun p : ℝ^d × ℝ^d ↦ spatialGrad (u p.1) p.2 i) (x, y) := by
  rw [show (fun p : ℝ^d × ℝ^d ↦ spatialGrad (u p.1) p.2 i) =
    fun p ↦ partialDeriv i (u p.1) p.2 from funext fun p ↦ spatialGrad_apply _ _ i]
  exact (contDiffAt_partialDeriv_snd i hu).differentiableAt one_ne_zero

private lemma divMatrix_newtonViscousStress_twoScale {M ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hu₀ : ContDiffAt ℝ 2 (uncurry u₀) (x, ε⁻¹ • x))
    (hu₁ : ContDiffAt ℝ 2 (uncurry u₁) (x, ε⁻¹ • x))
    (hv₀ : ContDiffAt ℝ 2 (uncurry v₀) (x, ε⁻¹ • x))
    (hv₁ : ContDiffAt ℝ 2 (uncurry v₁) (x, ε⁻¹ • x)) : let y := ε⁻¹ • x
    divMatrix (fun z ↦ newtonViscousStress (dimlessLinearProp M
          (twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ a b) (u₁ a b)) z)) 0
        (gradMatrix (twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ a b) (v₁ a b))) z)) x =
      (ε ^ 2)⁻¹ • divMatrix (fun z ↦ newtonViscousStress
        (dimlessLinearProp M (u₀ x z)) 0 (gradMatrix (v₀ x) z)) y +
      ε⁻¹ • viscousTwoScaleRem M u₀ u₁ v₀ v₁ ε x y := by
  intro y
  let μ₀ := fun z w ↦ dimlessLinearProp M (u₀ z w)
  let μ₁ := fun z w ↦ u₁ z w * (M - 1)
  let sX := fun (v : ℝ^d → ℝ^d → ℝ^d) z w ↦ (2 : ℝ) • symmGrad (fun a ↦ v a w) z -
    (2 / 3 : ℝ) • (spatialDiv (fun a ↦ v a w) z • (1 : Matrix (Fin d) (Fin d) ℝ))
  let sY := fun (v : ℝ^d → ℝ^d → ℝ^d) z w ↦ (2 : ℝ) • symmGrad (v z) w -
    (2 / 3 : ℝ) • (spatialDiv (v z) w • (1 : Matrix (Fin d) (Fin d) ℝ))
  let σ₀ := fun z w ↦ μ₀ z w • sY v₀ z w
  let σ₁ := fun z w ↦ μ₀ z w • (sX v₀ z w + sY v₁ z w) + μ₁ z w • sY v₀ z w
  let σ₂ := fun z w ↦ μ₀ z w • sX v₁ z w + μ₁ z w • (sX v₀ z w + sY v₁ z w)
  let σ₃ := fun z w ↦ μ₁ z w • sX v₁ z w
  have hdiag : ContinuousAt (fun z : ℝ^d ↦ (z, ε⁻¹ • z)) x :=
    continuousAt_id.prodMk (continuousAt_id.const_smul ε⁻¹)
  let Uε := twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ a b) (u₁ a b))
  let Vε := twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ a b) (v₁ a b))
  have hev_σ : (fun z ↦ newtonViscousStress (dimlessLinearProp M (Uε z)) 0 (gradMatrix Vε z))
      =ᶠ[𝓝 x]
      fun z ↦ ε⁻¹ • twoScaleEval ε σ₀ z + (1 : ℝ) • twoScaleEval ε σ₁ z +
        ε • twoScaleEval ε σ₂ z + ε ^ 2 • twoScaleEval ε σ₃ z +
        (0 : ℝ) • twoScaleEval ε σ₃ z := by
    filter_upwards [hdiag.eventually ((hv₀.eventually (by simp)).mono fun _ h ↦
        h.differentiableAt (by norm_num)),
      hdiag.eventually ((hv₁.eventually (by simp)).mono fun _ h ↦
        h.differentiableAt (by norm_num))] with z hz₀ hz₁
    have hdV₀ := differentiableAt_twoScaleEval hz₀
    have hdV₁ := differentiableAt_twoScaleEval hz₁
    have hdV1s : DifferentiableAt ℝ (fun a ↦ ε • twoScaleEval ε v₁ a) z := hdV₁.const_smul ε
    have hV_eq : Vε = fun a ↦ twoScaleEval ε v₀ a + ε • twoScaleEval ε v₁ a := rfl
    have hsymm : symmGrad Vε z = symmGrad (twoScaleEval ε v₀) z +
        ε • symmGrad (twoScaleEval ε v₁) z := by
      rw [hV_eq, symmGrad_add_smul ε hdV₀ hdV₁]
    have hdiv : spatialDiv Vε z = spatialDiv (twoScaleEval ε v₀) z +
        ε * spatialDiv (twoScaleEval ε v₁) z := by
      rw [hV_eq, twoScale_spatialDiv_add hdV₀ hdV1s, twoScale_spatialDiv_const_smul ε hdV₁]
    ext i j
    have hμ : dimlessLinearProp M (Uε z) = μ₀ z (ε⁻¹ • z) + ε * μ₁ z (ε⁻¹ • z) := by
      simpa only [Uε, twoScaleEval_apply, twoTermExpand_real] using
        dimlessLinearProp_twoTermExpand M (u₀ z (ε⁻¹ • z)) (u₁ z (ε⁻¹ • z)) ε
    rw [newtonViscousStress_gradMatrix_apply, hsymm, hdiv,
      symmGrad_twoScaleEval ε hz₀, symmGrad_twoScaleEval ε hz₁,
      spatialDiv_twoScaleEval ε hz₀, spatialDiv_twoScaleEval ε hz₁]
    simp only [hμ, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
      twoScaleEval_apply, σ₀, σ₁, σ₂, σ₃, sX, sY]
    field_simp; ring
  have hd_μ₀ : DifferentiableAt ℝ (uncurry μ₀) (x, y) :=
    ((contDiff_dimlessLinearProp M).differentiable (by simp) _).comp (x, y)
      (hu₀.differentiableAt (by norm_num))
  have hd_μ₁ : DifferentiableAt ℝ (uncurry μ₁) (x, y) :=
    (hu₁.differentiableAt (by norm_num)).mul_const (M - 1)
  have hd_sX0 := fun i j ↦ (contDiffAt_strain_fst hv₀ i j).differentiableAt one_ne_zero
  have hd_sY0 := fun i j ↦ (contDiffAt_strain_snd hv₀ i j).differentiableAt one_ne_zero
  have hd_sX1 := fun i j ↦ (contDiffAt_strain_fst hv₁ i j).differentiableAt one_ne_zero
  have hd_sY1 := fun i j ↦ (contDiffAt_strain_snd hv₁ i j).differentiableAt one_ne_zero
  rw [twoScale_divMatrix_congr_nhds hev_σ,
    divMatrix_twoScale_poly5 (fun i j ↦ hd_μ₀.fun_mul (hd_sY0 i j))
      (fun i j ↦ (hd_μ₀.fun_mul ((hd_sX0 i j).fun_add (hd_sY1 i j))).fun_add
        (hd_μ₁.fun_mul (hd_sY0 i j)))
      (fun i j ↦ (hd_μ₀.fun_mul (hd_sX1 i j)).fun_add
        (hd_μ₁.fun_mul ((hd_sX0 i j).fun_add (hd_sY1 i j))))
      (fun i j ↦ hd_μ₁.fun_mul (hd_sX1 i j)) (fun i j ↦ hd_μ₁.fun_mul (hd_sX1 i j))]
  have hσ₀ : σ₀ x = fun z ↦
      newtonViscousStress (dimlessLinearProp M (u₀ x z)) 0 (gradMatrix (v₀ x) z) := by
    funext z; ext i j
    rw [newtonViscousStress_gradMatrix_apply]
    simp [σ₀, μ₀, sY]
  have hrem : viscousTwoScaleRem M u₀ u₁ v₀ v₁ ε x y =
      (divMatrix (fun z ↦ σ₀ z y) x + divMatrix (σ₁ x) y) +
        ε • (divMatrix (fun z ↦ σ₁ z y) x + divMatrix (σ₂ x) y) +
        ε ^ 2 • (divMatrix (fun z ↦ σ₂ z y) x + divMatrix (σ₃ x) y) +
        ε ^ 3 • divMatrix (fun z ↦ σ₃ z y) x := rfl
  rw [hσ₀, show ε⁻¹ • x = y from rfl, hrem]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  generalize divMatrix (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ x z)) 0
    (gradMatrix (v₀ x) z)) y i = a0
  generalize divMatrix (fun z ↦ σ₀ z y) x i = ax0
  generalize divMatrix (σ₁ x) y i = ay1
  generalize divMatrix (fun z ↦ σ₁ z y) x i = ax1
  generalize divMatrix (σ₂ x) y i = ay2
  generalize divMatrix (fun z ↦ σ₂ z y) x i = ax2
  generalize divMatrix (σ₃ x) y i = ay3
  generalize divMatrix (fun z ↦ σ₃ z y) x i = ax3
  field_simp; ring

private lemma divMatrix_capillaryTensor_twoScale {ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ^d → ℝ^d → ℝ} {x : ℝ^d} (hu₀ : ContDiffAt ℝ 2 (uncurry u₀) (x, ε⁻¹ • x))
    (hu₁ : ContDiffAt ℝ 2 (uncurry u₁) (x, ε⁻¹ • x)) : let y := ε⁻¹ • x
    divMatrix (capillaryTensor (twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ a b) (u₁ a b)))) x =
      (ε ^ 3)⁻¹ • divMatrix (capillaryTensor (u₀ x)) y +
      (ε ^ 2)⁻¹ • capillaryTwoScaleRem u₀ u₁ ε x y := by
  intro y
  let gx := fun (u : ℝ^d → ℝ^d → ℝ) z w ↦ spatialGrad (fun a ↦ u a w) z
  let gy := fun (u : ℝ^d → ℝ^d → ℝ) z w ↦ spatialGrad (u z) w
  let κ₀ := fun z w ↦ Matrix.vecMulVec (gy u₀ z w) (gy u₀ z w)
  let κ₁ := fun z w ↦ Matrix.vecMulVec (gy u₀ z w) (gx u₀ z w + gy u₁ z w) +
    Matrix.vecMulVec (gx u₀ z w + gy u₁ z w) (gy u₀ z w)
  let κ₂ := fun z w ↦ Matrix.vecMulVec (gx u₀ z w + gy u₁ z w) (gx u₀ z w + gy u₁ z w) +
    Matrix.vecMulVec (gy u₀ z w) (gx u₁ z w) + Matrix.vecMulVec (gx u₁ z w) (gy u₀ z w)
  let κ₃ := fun z w ↦ Matrix.vecMulVec (gx u₀ z w + gy u₁ z w) (gx u₁ z w) +
    Matrix.vecMulVec (gx u₁ z w) (gx u₀ z w + gy u₁ z w)
  let κ₄ := fun z w ↦ Matrix.vecMulVec (gx u₁ z w) (gx u₁ z w)
  have hdiag : ContinuousAt (fun z : ℝ^d ↦ (z, ε⁻¹ • z)) x :=
    continuousAt_id.prodMk (continuousAt_id.const_smul ε⁻¹)
  let Uε := twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ a b) (u₁ a b))
  have hev_κ : capillaryTensor Uε =ᶠ[𝓝 x]
      fun z ↦ (ε ^ 2)⁻¹ • twoScaleEval ε κ₀ z + ε⁻¹ • twoScaleEval ε κ₁ z +
        (1 : ℝ) • twoScaleEval ε κ₂ z + ε • twoScaleEval ε κ₃ z +
        ε ^ 2 • twoScaleEval ε κ₄ z := by
    filter_upwards [hdiag.eventually ((hu₀.eventually (by simp)).mono fun _ h ↦
        h.differentiableAt (by norm_num)),
      hdiag.eventually ((hu₁.eventually (by simp)).mono fun _ h ↦
        h.differentiableAt (by norm_num))] with z hz₀ hz₁
    have hgrad : spatialGrad Uε z = spatialGrad (twoScaleEval ε u₀) z +
        ε • spatialGrad (twoScaleEval ε u₁) z := by
      have hU : Uε = fun a ↦ twoScaleEval ε u₀ a + ε * twoScaleEval ε u₁ a := rfl
      rw [hU, twoScale_spatialGrad_add (differentiableAt_twoScaleEval hz₀)
          ((differentiableAt_twoScaleEval hz₁).const_mul ε),
        twoScale_spatialGrad_const_smul ε (differentiableAt_twoScaleEval hz₁)]
    ext i j
    simp only [capillaryTensor_apply, hgrad, spatialGrad_twoScaleEval ε hz₀,
      spatialGrad_twoScaleEval ε hz₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, twoScaleEval_apply, κ₀, κ₁, κ₂, κ₃, κ₄,
      Matrix.vecMulVec_apply, gx, gy]
    field_simp; ring
  have hgx0 := diffAt_grad_fst hu₀
  have hgy0 := diffAt_grad_snd hu₀
  have hgx1 := diffAt_grad_fst hu₁
  have hgy1 := diffAt_grad_snd hu₁
  rw [twoScale_divMatrix_congr_nhds hev_κ,
    divMatrix_twoScale_poly5 (fun i j ↦ (hgy0 i).fun_mul (hgy0 j))
      (fun i j ↦ ((hgy0 i).fun_mul ((hgx0 j).fun_add (hgy1 j))).fun_add
        (((hgx0 i).fun_add (hgy1 i)).fun_mul (hgy0 j)))
      (fun i j ↦ ((((hgx0 i).fun_add (hgy1 i)).fun_mul ((hgx0 j).fun_add (hgy1 j))).fun_add
        ((hgy0 i).fun_mul (hgx1 j))).fun_add ((hgx1 i).fun_mul (hgy0 j)))
      (fun i j ↦ (((hgx0 i).fun_add (hgy1 i)).fun_mul (hgx1 j)).fun_add
        ((hgx1 i).fun_mul ((hgx0 j).fun_add (hgy1 j))))
      (fun i j ↦ (hgx1 i).fun_mul (hgx1 j))]
  have hκ₀ : κ₀ x = capillaryTensor (u₀ x) := rfl
  have hrem : capillaryTwoScaleRem u₀ u₁ ε x y =
      (divMatrix (fun z ↦ κ₀ z y) x + divMatrix (κ₁ x) y) +
        ε • (divMatrix (fun z ↦ κ₁ z y) x + divMatrix (κ₂ x) y) +
        ε ^ 2 • (divMatrix (fun z ↦ κ₂ z y) x + divMatrix (κ₃ x) y) +
        ε ^ 3 • (divMatrix (fun z ↦ κ₃ z y) x + divMatrix (κ₄ x) y) +
        ε ^ 4 • divMatrix (fun z ↦ κ₄ z y) x := rfl
  rw [hκ₀, show ε⁻¹ • x = y from rfl, hrem]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  generalize divMatrix (capillaryTensor (u₀ x)) y i = a0
  generalize divMatrix (fun z ↦ κ₀ z y) x i = ax0
  generalize divMatrix (κ₁ x) y i = ay1
  generalize divMatrix (fun z ↦ κ₁ z y) x i = ax1
  generalize divMatrix (κ₂ x) y i = ay2
  generalize divMatrix (fun z ↦ κ₂ z y) x i = ax2
  generalize divMatrix (κ₃ x) y i = ay3
  generalize divMatrix (fun z ↦ κ₃ z y) x i = ax3
  generalize divMatrix (κ₄ x) y i = ay4
  generalize divMatrix (fun z ↦ κ₄ z y) x i = ax4
  field_simp; ring

private lemma divOuterProd_poly3_2 {ε : ℝ} {L₀ L₁ L₂ V₀ V₁ : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hl₀ : DifferentiableAt ℝ (uncurry L₀) (x, ε⁻¹ • x))
    (hl₁ : DifferentiableAt ℝ (uncurry L₁) (x, ε⁻¹ • x))
    (hl₂ : DifferentiableAt ℝ (uncurry L₂) (x, ε⁻¹ • x))
    (hv₀ : DifferentiableAt ℝ (uncurry V₀) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry V₁) (x, ε⁻¹ • x)) : let y := ε⁻¹ • x
    divOuterProd
        (fun z ↦ twoScaleEval ε L₀ z + (ε • twoScaleEval ε L₁ z + ε ^ 2 • twoScaleEval ε L₂ z))
        (fun z ↦ twoScaleEval ε V₀ z + ε • twoScaleEval ε V₁ z) x =
      (divOuterProd (fun z ↦ L₀ z y) (fun z ↦ V₀ z y) x + ε⁻¹ • divOuterProd (L₀ x) (V₀ x) y) +
        ε • (divOuterProd (fun z ↦ L₀ z y) (fun z ↦ V₁ z y) x +
          ε⁻¹ • divOuterProd (L₀ x) (V₁ x) y) +
        ε • (divOuterProd (fun z ↦ L₁ z y) (fun z ↦ V₀ z y) x +
          ε⁻¹ • divOuterProd (L₁ x) (V₀ x) y) +
        ε • (ε • (divOuterProd (fun z ↦ L₁ z y) (fun z ↦ V₁ z y) x +
          ε⁻¹ • divOuterProd (L₁ x) (V₁ x) y)) +
        (ε ^ 2 • (divOuterProd (fun z ↦ L₂ z y) (fun z ↦ V₀ z y) x +
          ε⁻¹ • divOuterProd (L₂ x) (V₀ x) y) +
        ε ^ 2 • (ε • (divOuterProd (fun z ↦ L₂ z y) (fun z ↦ V₁ z y) x +
          ε⁻¹ • divOuterProd (L₂ x) (V₁ x) y))) := by
  have hL₀ := differentiableAt_twoScaleEval hl₀
  have hL₁ := differentiableAt_twoScaleEval hl₁
  have hL₂ := differentiableAt_twoScaleEval hl₂
  have hV₀ := differentiableAt_twoScaleEval hv₀
  have hV₁ := differentiableAt_twoScaleEval hv₁
  have hL1s : DifferentiableAt ℝ (fun z ↦ ε • twoScaleEval ε L₁ z) x := hL₁.const_smul ε
  have hL2s : DifferentiableAt ℝ (fun z ↦ ε ^ 2 • twoScaleEval ε L₂ z) x := hL₂.const_smul (ε ^ 2)
  have hV1s : DifferentiableAt ℝ (fun z ↦ ε • twoScaleEval ε V₁ z) x := hV₁.const_smul ε
  rw [divOuterProd_add_left hL₀ (hL1s.fun_add hL2s) (hV₀.fun_add hV1s),
    divOuterProd_add_left hL1s hL2s (hV₀.fun_add hV1s), divOuterProd_add_right hL₀ hV₀ hV1s,
    divOuterProd_add_right hL1s hV₀ hV1s, divOuterProd_add_right hL2s hV₀ hV1s,
    divOuterProd_const_smul_right ε hL₀ hV₁, divOuterProd_const_smul_left ε hL₁ hV₀,
    divOuterProd_const_smul_left ε hL₁ hV1s, divOuterProd_const_smul_right ε hL₁ hV₁,
    divOuterProd_const_smul_left (ε ^ 2) hL₂ hV₀, divOuterProd_const_smul_left (ε ^ 2) hL₂ hV1s,
    divOuterProd_const_smul_right ε hL₂ hV₁, divOuterProd_twoScaleEval ε hl₀ hv₀,
    divOuterProd_twoScaleEval ε hl₀ hv₁, divOuterProd_twoScaleEval ε hl₁ hv₀,
    divOuterProd_twoScaleEval ε hl₁ hv₁, divOuterProd_twoScaleEval ε hl₂ hv₀,
    divOuterProd_twoScaleEval ε hl₂ hv₁]
  abel

private lemma divOuterProd_twoScale_expand {R ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ^d → ℝ^d → ℝ^d} {x : ℝ^d}
    (hu₀ : DifferentiableAt ℝ (uncurry u₀) (x, ε⁻¹ • x))
    (hu₁ : DifferentiableAt ℝ (uncurry u₁) (x, ε⁻¹ • x))
    (hv₀ : DifferentiableAt ℝ (uncurry v₀) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry v₁) (x, ε⁻¹ • x)) :
    divOuterProd (fun z ↦ dimlessLinearProp R
          (twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ a b) (u₁ a b)) z) •
        twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ a b) (v₁ a b)) z)
      (twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ a b) (v₁ a b))) x =
      ε⁻¹ • convectionTwoScaleExpand R u₀ u₁ v₀ v₁ ε x (ε⁻¹ • x) := by
  let y := ε⁻¹ • x
  let ρ₀ := fun z w ↦ dimlessLinearProp R (u₀ z w)
  let ρ₁ := fun z w ↦ u₁ z w * (R - 1)
  let L₀ := fun z w ↦ ρ₀ z w • v₀ z w
  let L₁ := fun z w ↦ ρ₀ z w • v₁ z w + ρ₁ z w • v₀ z w
  let L₂ := fun z w ↦ ρ₁ z w • v₁ z w
  have hdρ₀ : DifferentiableAt ℝ (uncurry ρ₀) (x, y) :=
    ((contDiff_dimlessLinearProp R).differentiable (by simp) _).comp (x, y) hu₀
  have hdρ₁ : DifferentiableAt ℝ (uncurry ρ₁) (x, y) := hu₁.mul_const (R - 1)
  have hdl₀ : DifferentiableAt ℝ (uncurry L₀) (x, y) := hdρ₀.smul hv₀
  have hdl₁ : DifferentiableAt ℝ (uncurry L₁) (x, y) := (hdρ₀.smul hv₁).fun_add (hdρ₁.smul hv₀)
  have hdl₂ : DifferentiableAt ℝ (uncurry L₂) (x, y) := hdρ₁.smul hv₁
  have hleft : (fun z ↦ dimlessLinearProp R
        (twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ a b) (u₁ a b)) z) •
        twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ a b) (v₁ a b)) z) =
      fun z ↦ twoScaleEval ε L₀ z + (ε • twoScaleEval ε L₁ z + ε ^ 2 • twoScaleEval ε L₂ z) := by
    funext z; ext i
    dsimp only [twoScaleEval_apply, twoTermExpand_def, L₀, L₁, L₂, ρ₀, ρ₁]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show dimlessLinearProp R (u₀ z (ε⁻¹ • z) + ε * u₁ z (ε⁻¹ • z)) =
      dimlessLinearProp R (u₀ z (ε⁻¹ • z)) + ε * (u₁ z (ε⁻¹ • z) * (R - 1)) by
      simpa [twoTermExpand_real] using dimlessLinearProp_twoTermExpand R _ _ ε]
    ring
  have hright : twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ a b) (v₁ a b)) =
      fun z ↦ twoScaleEval ε v₀ z + ε • twoScaleEval ε v₁ z := rfl
  have hrem : convectionTwoScaleExpand R u₀ u₁ v₀ v₁ ε x y = divOuterProd (L₀ x) (v₀ x) y +
      ε • (divOuterProd (fun z ↦ L₀ z y) (fun z ↦ v₀ z y) x +
        divOuterProd (L₁ x) (v₀ x) y + divOuterProd (L₀ x) (v₁ x) y) +
      ε ^ 2 • (divOuterProd (fun z ↦ L₁ z y) (fun z ↦ v₀ z y) x +
        divOuterProd (fun z ↦ L₀ z y) (fun z ↦ v₁ z y) x +
        divOuterProd (L₂ x) (v₀ x) y + divOuterProd (L₁ x) (v₁ x) y) +
      ε ^ 3 • (divOuterProd (fun z ↦ L₂ z y) (fun z ↦ v₀ z y) x +
        divOuterProd (fun z ↦ L₁ z y) (fun z ↦ v₁ z y) x + divOuterProd (L₂ x) (v₁ x) y) +
      ε ^ 4 • divOuterProd (fun z ↦ L₂ z y) (fun z ↦ v₁ z y) x := rfl
  rw [hleft, hright, divOuterProd_poly3_2 hdl₀ hdl₁ hdl₂ hv₀ hv₁, show ε⁻¹ • x = y from rfl, hrem]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  generalize divOuterProd (L₀ x) (v₀ x) y i = c00
  generalize divOuterProd (L₀ x) (v₁ x) y i = c01
  generalize divOuterProd (fun z ↦ L₀ z y) (fun z ↦ v₀ z y) x i = cx00
  generalize divOuterProd (fun z ↦ L₀ z y) (fun z ↦ v₁ z y) x i = cx01
  generalize divOuterProd (L₁ x) (v₀ x) y i = c10
  generalize divOuterProd (L₁ x) (v₁ x) y i = c11
  generalize divOuterProd (fun z ↦ L₁ z y) (fun z ↦ v₀ z y) x i = cx10
  generalize divOuterProd (fun z ↦ L₁ z y) (fun z ↦ v₁ z y) x i = cx11
  generalize divOuterProd (L₂ x) (v₀ x) y i = c20
  generalize divOuterProd (L₂ x) (v₁ x) y i = c21
  generalize divOuterProd (fun z ↦ L₂ z y) (fun z ↦ v₀ z y) x i = cx20
  generalize divOuterProd (fun z ↦ L₂ z y) (fun z ↦ v₁ z y) x i = cx21
  field_simp; ring

private lemma deriv_rho_vel_twoScale {R ε : ℝ} {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ}
    {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x y : ℝ^d}
    (hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x y) t)
    (hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x y) t)
    (hv₀t : DifferentiableAt ℝ (fun s ↦ v₀ s x y) t)
    (hv₁t : DifferentiableAt ℝ (fun s ↦ v₁ s x y) t) :
    deriv (fun s ↦ dimlessLinearProp R (u₀ s x y + ε * u₁ s x y) • (v₀ s x y + ε • v₁ s x y)) t =
      deriv (fun s ↦ dimlessLinearProp R (u₀ s x y) • v₀ s x y) t +
      ε • deriv (fun s ↦ dimlessLinearProp R (u₀ s x y) • v₁ s x y +
        (u₁ s x y * (R - 1)) • v₀ s x y) t +
      ε ^ 2 • deriv (fun s ↦ (u₁ s x y * (R - 1)) • v₁ s x y) t := by
  have hdρ₀ := ((contDiff_dimlessLinearProp R).differentiable (by simp) _).comp t hu₀t
  have hdρ₁ := hu₁t.mul_const (R - 1)
  have heq : (fun s ↦ dimlessLinearProp R (u₀ s x y + ε * u₁ s x y) •
        (v₀ s x y + ε • v₁ s x y)) =
      fun s ↦ dimlessLinearProp R (u₀ s x y) • v₀ s x y +
        ε • (dimlessLinearProp R (u₀ s x y) • v₁ s x y + (u₁ s x y * (R - 1)) • v₀ s x y) +
        ε ^ 2 • ((u₁ s x y * (R - 1)) • v₁ s x y) := by
    funext s; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show dimlessLinearProp R (u₀ s x y + ε * u₁ s x y) =
      dimlessLinearProp R (u₀ s x y) + ε * (u₁ s x y * (R - 1)) by
      simpa [twoTermExpand_real] using dimlessLinearProp_twoTermExpand R (u₀ s x y) (u₁ s x y) ε]
    ring
  rw [heq]
  exact (((hdρ₀.smul hv₀t).hasDerivAt.fun_add
    (((hdρ₀.smul hv₁t).fun_add (hdρ₁.smul hv₀t)).hasDerivAt.const_smul ε)).fun_add
    ((hdρ₁.smul hv₁t).hasDerivAt.const_smul (ε ^ 2))).deriv

/-! ### 3. Two-Scale Momentum Asymptotic Expansion and Discrepancy Witness -/

/-- Exact asymptotic expansion of the non-dimensional momentum equation evaluated along
`twoScaleField ε u₀ u₁`, `twoScaleField ε v₀ v₁`, `twoScaleField ε p₀ p₁` with
`Eu = ε⁻² * euBar` (`ε ≠ 0`) and capillary prefactor `(re * ca)⁻¹ * (3 * xi / 2)`. -/
theorem momentum_asymptotic_expansion {R M euBar re fr ca xi ε : ℝ} (hε : ε ≠ 0) (gravDir : ℝ^d)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {p₀ p₁ : ℝ → ℝ^d → ℝ^d → ℝ}
    {t : ℝ} {x : ℝ^d} (hu₀ : ContDiffAt ℝ 2 (uncurry (u₀ t)) (x, ε⁻¹ • x))
    (hu₁ : ContDiffAt ℝ 2 (uncurry (u₁ t)) (x, ε⁻¹ • x))
    (hv₀ : ContDiffAt ℝ 2 (uncurry (v₀ t)) (x, ε⁻¹ • x))
    (hv₁ : ContDiffAt ℝ 2 (uncurry (v₁ t)) (x, ε⁻¹ • x))
    (hp₀ : DifferentiableAt ℝ (uncurry (p₀ t)) (x, ε⁻¹ • x))
    (hp₁ : DifferentiableAt ℝ (uncurry (p₁ t)) (x, ε⁻¹ • x))
    (hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)) t)
    (hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)) t)
    (hv₀t : DifferentiableAt ℝ (fun s ↦ v₀ s x (ε⁻¹ • x)) t)
    (hv₁t : DifferentiableAt ℝ (fun s ↦ v₁ s x (ε⁻¹ • x)) t) : let y := ε⁻¹ • x
    momentumResidual R M ((ε ^ 2)⁻¹ * euBar) re fr ca xi gravDir ε
        (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) (twoScaleField ε p₀ p₁) t x =
      (ε ^ 3)⁻¹ • (-(euBar • spatialGrad (p₀ t x) y)) +
      (ε ^ 2)⁻¹ • (-(euBar • (spatialGrad (fun z ↦ p₀ t z y) x + spatialGrad (p₁ t x) y)) +
        re⁻¹ • divMatrix (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ t x z)) 0
          (gradMatrix (v₀ t x) z)) y -
        ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor (u₀ t x)) y) +
      ε⁻¹ • momentumHigherOrder R M euBar re fr ca xi gravDir u₀ u₁ v₀ v₁ p₁ ε t x y := by
  intro y
  rw [momentumResidual_def]
  have htime : deriv (fun s ↦ dimlessLinearProp R (twoScaleField ε u₀ u₁ s x) •
        twoScaleField ε v₀ v₁ s x) t =
      deriv (fun s ↦ dimlessLinearProp R (u₀ s x y) • v₀ s x y) t +
      ε • deriv (fun s ↦ dimlessLinearProp R (u₀ s x y) • v₁ s x y +
        (u₁ s x y * (R - 1)) • v₀ s x y) t +
      ε ^ 2 • deriv (fun s ↦ (u₁ s x y * (R - 1)) • v₁ s x y) t := by
    simpa only [twoScaleField_apply, smul_eq_mul] using
      deriv_rho_vel_twoScale (R := R) (ε := ε) hu₀t hu₁t hv₀t hv₁t
  have hpress : spatialGrad (twoScaleField ε p₀ p₁ t) x =
      spatialGrad (fun z ↦ p₀ t z y) x + ε⁻¹ • spatialGrad (p₀ t x) y +
      ε • (spatialGrad (fun z ↦ p₁ t z y) x + ε⁻¹ • spatialGrad (p₁ t x) y) := by
    have hP : twoScaleField ε p₀ p₁ t =
        fun z ↦ twoScaleEval ε (p₀ t) z + ε * twoScaleEval ε (p₁ t) z := rfl
    rw [hP, twoScale_spatialGrad_add (differentiableAt_twoScaleEval hp₀)
        ((differentiableAt_twoScaleEval hp₁).const_mul ε),
      twoScale_spatialGrad_const_smul ε (differentiableAt_twoScaleEval hp₁),
      spatialGrad_twoScaleEval ε hp₀, spatialGrad_twoScaleEval ε hp₁]
  have hgrav : dimlessLinearProp R
        (twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ t a b) (u₁ t a b)) x) • gravDir =
      (dimlessLinearProp R (u₀ t x y) + ε * (u₁ t x y * (R - 1))) • gravDir := by
    simpa only [twoScaleEval_apply, twoTermExpand_real] using
      congrArg (· • gravDir) (dimlessLinearProp_twoTermExpand R (u₀ t x y) (u₁ t x y) ε)
  have hconv := divOuterProd_twoScale_expand (R := R) hε (hu₀.differentiableAt (by norm_num))
    (hu₁.differentiableAt (by norm_num)) (hv₀.differentiableAt (by norm_num))
    (hv₁.differentiableAt (by norm_num))
  have hvisc := divMatrix_newtonViscousStress_twoScale (M := M) hε hu₀ hu₁ hv₀ hv₁
  have hcap := divMatrix_capillaryTensor_twoScale hε hu₀ hu₁
  have hUeq : twoScaleField ε u₀ u₁ t =
      twoScaleEval ε (fun a b ↦ twoTermExpand ε (u₀ t a b) (u₁ t a b)) := rfl
  have hVeq : twoScaleField ε v₀ v₁ t =
      twoScaleEval ε (fun a b ↦ twoTermExpand ε (v₀ t a b) (v₁ t a b)) := rfl
  rw [htime, hUeq, hVeq, hconv, hpress, hvisc, hgrav, hcap]
  dsimp only [y]
  rw [momentumHigherOrder]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  generalize deriv (fun s ↦ dimlessLinearProp R (u₀ s x (ε⁻¹ • x)) • v₀ s x (ε⁻¹ • x)) t i = d0
  generalize deriv (fun s ↦ dimlessLinearProp R (u₀ s x (ε⁻¹ • x)) • v₁ s x (ε⁻¹ • x) +
    (u₁ s x (ε⁻¹ • x) * (R - 1)) • v₀ s x (ε⁻¹ • x)) t i = d1
  generalize deriv (fun s ↦ (u₁ s x (ε⁻¹ • x) * (R - 1)) • v₁ s x (ε⁻¹ • x)) t i = d2
  generalize dimlessLinearProp R (u₀ t x (ε⁻¹ • x)) = r0
  generalize u₁ t x (ε⁻¹ • x) * (R - 1) = r1
  field_simp; ring

/-- Leading-order (`ε⁻³`) momentum balance forces `p₀` to be independent of `y` (`euBar ≠ 0`). -/
theorem spatialGrad_p₀_eq_zero_of_momentum_leading {euBar : ℝ} (heu : euBar ≠ 0)
    {p₀ : ℝ → ℝ^d → ℝ^d → ℝ} {t : ℝ} {x y : ℝ^d} (h : -(euBar • spatialGrad (p₀ t x) y) = 0) :
    spatialGrad (p₀ t x) y = 0 :=
  (smul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left heu

/-- `HasDerivAt` coefficient extraction at `δ = 0` for the `δ^3`-rescaled formal two-scale
momentum expansion at fixed `(t, x, y)`. -/
theorem momentum_formal_hasDerivAt (R M euBar re fr ca xi : ℝ) (gravDir : ℝ^d)
    (u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ) (v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d) (p₀ p₁ : ℝ → ℝ^d → ℝ^d → ℝ)
    (t : ℝ) (x y : ℝ^d) : let cNeg3 := -(euBar • spatialGrad (p₀ t x) y)
    let cNeg2 := -(euBar • (spatialGrad (fun z ↦ p₀ t z y) x + spatialGrad (p₁ t x) y)) +
      re⁻¹ • divMatrix (fun z ↦ newtonViscousStress (dimlessLinearProp M (u₀ t x z)) 0
        (gradMatrix (v₀ t x) z)) y -
      ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor (u₀ t x)) y
    let P : ℝ → ℝ^d := fun δ ↦ cNeg3 + δ • cNeg2 +
      δ ^ 2 • momentumHigherOrder R M euBar re fr ca xi gravDir u₀ u₁ v₀ v₁ p₁ δ t x y
    P 0 = cNeg3 ∧ HasDerivAt P cNeg2 0 := by
  intro cNeg3 cNeg2 P
  refine ⟨by simp [P], ?_⟩
  exact hasDerivAt_twoTerm_add_sq_smul cNeg3 cNeg2 (by
    dsimp only [momentumHigherOrder, convectionTwoScaleExpand, viscousTwoScaleRem,
      capillaryTwoScaleRem]
    fun_prop)

/-- The literal printed Eq. (21b) / Appendix C capillary force `(ca⁻¹ * (3 * xi / 2)) •
div_y (∇_y u₀ ⊗ ∇_y u₀)` differs from the consistent `((re * ca)⁻¹ * (3 * xi / 2))` force
whenever `re ≠ 0`, `re ≠ 1`, `ca ≠ 0`, `xi ≠ 0`, and `div_y (∇_y u₀ ⊗ ∇_y u₀) ≠ 0`. -/
theorem momentumLeading_missing_re_discrepancy {re ca xi : ℝ} (hre0 : re ≠ 0) (hre1 : re ≠ 1)
    (hca : ca ≠ 0) (hxi : xi ≠ 0) {u₀ : ℝ → ℝ^d → ℝ^d → ℝ} {t : ℝ} {x y : ℝ^d}
    (hcap : divMatrix (capillaryTensor (u₀ t x)) y ≠ 0) :
    ((re * ca)⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor (u₀ t x)) y ≠
      (ca⁻¹ * ((3 * xi) / 2)) • divMatrix (capillaryTensor (u₀ t x)) y := by
  intro heq
  apply hcap
  have hdiff : (((re * ca)⁻¹ * ((3 * xi) / 2)) - (ca⁻¹ * ((3 * xi) / 2))) •
      divMatrix (capillaryTensor (u₀ t x)) y = 0 := by
    rw [sub_smul, heq, sub_self]
  refine (smul_eq_zero.mp hdiff).resolve_left ?_
  have hfac : (re * ca)⁻¹ * ((3 * xi) / 2) - ca⁻¹ * ((3 * xi) / 2) =
      ((1 - re) * (re * ca)⁻¹) * ((3 * xi) / 2) := by
    field_simp
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hre1.symm)
      (inv_ne_zero (mul_ne_zero hre0 hca)))
    (div_ne_zero (mul_ne_zero (by norm_num) hxi) (by norm_num))

end MomentumExpansion

end Papers.arxiv_2306_17644
