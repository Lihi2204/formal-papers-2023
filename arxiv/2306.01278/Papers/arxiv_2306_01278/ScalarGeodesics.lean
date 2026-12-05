module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2306_01278.OriginGeodesics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.CovariancePseudoInverse

/-!
# Affine Boundary-Value Reduction, Scalar Poincaré Constants, and Rank-One Geodesic Splits

This module develops the general affine boundary-value reduction, scalar hyperbolic constants,
and rank-one orthogonal-complement splitting infrastructure for Section 2.3 and Supplementary
Section S.1 of Lawson, Burrage, Mengersen, and dos Santos (`arXiv:2306.01278v1`). All theorems are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Affine reduction & invariance: `mvnAffineParam_mvnOriginMatrix_eq_iff`,
  `mvnGeodesicFrom_eq_target_iff`, `hasDerivAt_mvnGeodesicFrom_fst_zero`,
  `hasDerivAt_mvnGeodesicFrom_snd_zero`, `mvnFisherNorm_mvnAffineTangent_originMatrix`,
  `integral_mvnFisherNorm_mvnGeodesicFrom`.
- Scalar Poincaré / axis-aligned constants: `mvnAxisAlpha`, `mvnAxisGamma`, `mvnAxisG`,
  `sixteen_mul_cube_add_mvnAxisGamma_sq`, `cosh_mvnAxisG_sub_one`, `sinh_mvnAxisG`,
  `mvnAxisGamma_eq_zero_iff`, `mvnAxisG_eq_zero_iff`, `mvnAxis_speed_sq`,
  `mvnAxis_scalar_endpoint_fst`, `mvnAxis_scalar_endpoint_snd`,
  `mvnOriginCanonicalGeodesic_unit_one`, `mvnOriginGeodesic_unit_one`.
- Origin decoupling lemmas: `mvnOriginGeodesic_zero_fst`, `mvnOriginGeodesic_rankOne_split`,
  `exp_smul_idempotent`.

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  lines 273–278 (affine boundary-value reduction, initial velocity pushforward, and Fisher–Rao
  invariance), Table 1 constants (line 296), and Supplementary Section S.1 (lines 642–758).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace MeasureTheory Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private matrix calculus and Eriksen exponential helpers -/

section PrivateHelpers

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  classical
  constructor
  · intro hF i j
    have ht := (hasDerivAt_iff_tendsto_slope_zero (f := F) (f' := F') (x := t)).mp hF
    exact hasDerivAt_iff_tendsto_slope_zero.mpr
      (((continuous_id.matrix_elem i j).tendsto F').comp ht)
  · intro h
    have hF_eq : F = fun s ↦ ∑ i, ∑ j, F s i j • Matrix.single i j (1 : ℝ) := by
      ext s i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hF'_eq : F' = ∑ i, ∑ j, F' i j • Matrix.single i j (1 : ℝ) := by
      ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hF_eq, hF'_eq]
    exact HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t, HasDerivAt f 0 t) (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t₁ t₂

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hA i j).fun_mul (hB j k)

private lemma hasDerivAt_const_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ℝ → EuclideanSpace ℝ ι} {v' : EuclideanSpace ℝ ι} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ A.toEuclideanLin (v s)) (A.toEuclideanLin v') t :=
  A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma exp_neg_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

private lemma inv_exp_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (NormedSpace.exp A)⁻¹ = NormedSpace.exp (-A) :=
  Matrix.inv_eq_right_inv <| by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]

private lemma hasDerivAt_exp_smul_const_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℝ) (i j : n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((NormedSpace.exp (s • A) * A) i j) s := by
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)

private lemma hasDerivAt_exp_smul_const_entry' {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℝ) (i j : n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((A * NormedSpace.exp (s • A)) i j) s := by
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)

private lemma exp_smul_eq_of_ode {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (E : ℝ → Matrix n n ℝ) (hE0 : E 0 = 1)
    (hEd : ∀ s r c, HasDerivAt (fun u ↦ E u r c) ((A * E s) r c) s) (t : ℝ) :
    NormedSpace.exp (t • A) = E t := by
  have hprod_zero : ∀ (i k : n) (s : ℝ),
      HasDerivAt (fun u ↦ (NormedSpace.exp (u • (-A)) * E u) i k) 0 s := fun i k s ↦ by
    have hd : HasDerivAt (fun u ↦ ∑ j, NormedSpace.exp (u • (-A)) i j * E u j k)
        (∑ j, ((NormedSpace.exp (s • (-A)) * (-A)) i j * E s j k +
          NormedSpace.exp (s • (-A)) i j * (A * E s) j k)) s :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_exp_smul_const_entry (-A) s i j).fun_mul (hEd s j k)
    have hv : (∑ j, ((NormedSpace.exp (s • (-A)) * (-A)) i j * E s j k +
        NormedSpace.exp (s • (-A)) i j * (A * E s) j k)) = 0 := by
      have hm := congrArg (fun M : Matrix n n ℝ ↦ M i k) (show
        (NormedSpace.exp (s • (-A)) * (-A)) * E s +
          NormedSpace.exp (s • (-A)) * (A * E s) = 0 by simp [Matrix.mul_assoc])
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
        ← Finset.sum_add_distrib] using hm
    simp_rw [Matrix.mul_apply]; exact hd.congr_deriv hv
  have hc : NormedSpace.exp (t • (-A)) * E t = 1 := by
    ext i k
    simpa [hE0] using eq_of_hasDerivAt_zero (hprod_zero i k) t 0
  have hcomm : Commute (t • A) (t • (-A)) := by simp [Commute, SemiconjBy, smul_neg]
  have hmul1 : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • A)
    _ = NormedSpace.exp (t • A) * (NormedSpace.exp (t • (-A)) * E t) := by rw [hc, mul_one]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))) * E t := by rw [Matrix.mul_assoc]
    _ = E t := by rw [hmul1, one_mul]

private lemma mul_exp_eq_of_mul_zero {m n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix m n ℝ} {M : Matrix n n ℝ} (hPM : P * M = 0) (s : ℝ) :
    P * NormedSpace.exp (s • M) = P := by
  have hd : ∀ (i : m) (k : n) (r : ℝ),
      HasDerivAt (fun u ↦ (P * NormedSpace.exp (u • (s • M))) i k) 0 r := fun i k r ↦ by
    have hsum : HasDerivAt (fun u ↦ ∑ j, P i j * NormedSpace.exp (u • (s • M)) j k)
        (∑ j, P i j * ((s • M) * NormedSpace.exp (r • (s • M))) j k) r :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_exp_smul_const_entry' (s • M) r j k).const_mul (P i j)
    have hv : (∑ j, P i j * ((s • M) * NormedSpace.exp (r • (s • M))) j k) = 0 := by
      have hm := congrArg (fun A : Matrix m n ℝ ↦ A i k) (show
        P * ((s • M) * NormedSpace.exp (r • (s • M))) = 0 by
          rw [← Matrix.mul_assoc, Matrix.mul_smul, hPM, smul_zero, Matrix.zero_mul])
      simpa only [Matrix.mul_apply, Matrix.zero_apply] using hm
    simp_rw [Matrix.mul_apply]; exact hsum.congr_deriv hv
  ext i k
  simpa using eq_of_hasDerivAt_zero (hd i k) 1 0

private lemma exp_mul_eq_of_mul_zero {m n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {P : Matrix n m ℝ} (hMP : M * P = 0) (s : ℝ) :
    NormedSpace.exp (s • M) * P = P := by
  have hd : ∀ (i : n) (k : m) (r : ℝ),
      HasDerivAt (fun u ↦ (NormedSpace.exp (u • (s • M)) * P) i k) 0 r := fun i k r ↦ by
    have hsum : HasDerivAt (fun u ↦ ∑ j, NormedSpace.exp (u • (s • M)) i j * P j k)
        (∑ j, (NormedSpace.exp (r • (s • M)) * (s • M)) i j * P j k) r :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_exp_smul_const_entry (s • M) r i j).mul_const (P j k)
    have hv : (∑ j, (NormedSpace.exp (r • (s • M)) * (s • M)) i j * P j k) = 0 := by
      have hm := congrArg (fun A : Matrix n m ℝ ↦ A i k) (show
        (NormedSpace.exp (r • (s • M)) * (s • M)) * P = 0 by
          rw [Matrix.mul_assoc, Matrix.smul_mul, hMP, smul_zero, Matrix.mul_zero])
      simpa only [Matrix.mul_apply, Matrix.zero_apply] using hm
    simp_rw [Matrix.mul_apply]; exact hsum.congr_deriv hv
  ext i k
  simpa using eq_of_hasDerivAt_zero (hd i k) 1 0

private def diagEriksen {ι : Type*} (M₁₁ : Matrix ι ι ℝ) (m₂₂ : ℝ) (M₃₃ : Matrix ι ι ℝ) :
    Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => M₁₁ i j
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => m₂₂
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => M₃₃ i j
    | _, _ => 0

private lemma mvnEriksenExp_zero_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) :
    mvnEriksenExp t 0 B =
      diagEriksen (NormedSpace.exp ((-t) • B)) 1 (NormedSpace.exp (t • B)) := by
  rw [mvnEriksenExp_def]
  refine exp_smul_eq_of_ode (mvnEriksenGenerator 0 B)
    (fun s ↦ diagEriksen (NormedSpace.exp ((-s) • B)) 1 (NormedSpace.exp (s • B))) ?_ ?_ t
  · ext r c; rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [diagEriksen, Matrix.one_apply]
  · intro s r c
    have h1 : ∀ i j, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • B) i j)
        (((-B) * NormedSpace.exp ((-s) • B)) i j) s := fun i j ↦ by
      have heq : (fun u : ℝ ↦ NormedSpace.exp ((-u) • B) i j) =
          fun u : ℝ ↦ NormedSpace.exp (u • (-B)) i j := by
        ext u; rw [neg_smul, smul_neg]
      rw [heq, show (-B) * NormedSpace.exp ((-s) • B) =
        (-B) * NormedSpace.exp (s • (-B)) by rw [neg_smul, smul_neg]]
      exact hasDerivAt_exp_smul_const_entry' (-B) s i j
    have h3 : ∀ i j, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) i j)
        ((B * NormedSpace.exp (s • B)) i j) s := hasDerivAt_exp_smul_const_entry' B s
    have hmul : (mvnEriksenGenerator (0 : EuclideanSpace ℝ ι) B *
        diagEriksen (NormedSpace.exp ((-s) • B)) 1 (NormedSpace.exp (s • B))) r c =
        diagEriksen ((-B) * NormedSpace.exp ((-s) • B)) 0
          (B * NormedSpace.exp (s • B)) r c := by
      rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, diagEriksen]
    rw [hmul]
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j
    all_goals first | exact h1 i j | exact h3 i j |
      exact hasDerivAt_const s (1 : ℝ) | exact hasDerivAt_const s (0 : ℝ)

private def eriksenUnitIso {ι : Type*} (u : EuclideanSpace ℝ ι) :
    Matrix (ι ⊕ Unit ⊕ ι) (Unit ⊕ Unit ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl () => u i
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr ()) => u i
    | _, _ => 0

end PrivateHelpers

/-! ### 1. Affine Boundary-Value Reduction, Velocity Pushforward, and Metric Invariance -/

section AffineBoundaryValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pulling an MVN parameter pair `(μ₁, S₁)` back along `mvnOriginMatrix S₀ R` recovers
`mvnOriginTarget μ₀ S₀ R μ₁ S₁`. -/
theorem mvnAffineParam_mvnOriginMatrix_eq_iff (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (θ μ₁_S₁ : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnAffineParam (mvnOriginMatrix S₀ R) μ₀ θ = μ₁_S₁ ↔
      θ = mvnOriginTarget μ₀ S₀ R μ₁_S₁.1 μ₁_S₁.2 := by
  let P := mvnOriginMatrix S₀ R
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_mvnOriginMatrix hS₀ hR)
  have hPinv : P⁻¹ = Rᵀ * (CFC.sqrt S₀)⁻¹ := mvnOriginMatrix_inv hS₀ hR
  have hCt : ((CFC.sqrt S₀)⁻¹)ᵀ = (CFC.sqrt S₀)⁻¹ := by
    have hC : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian
    rw [Matrix.transpose_nonsing_inv, hC]
  have htarget_eq : mvnOriginTarget μ₀ S₀ R μ₁_S₁.1 μ₁_S₁.2 =
      mvnAffineParam P⁻¹ (-P⁻¹.toEuclideanLin μ₀) μ₁_S₁ := by
    refine Prod.ext ?_ ?_
    · rw [mvnOriginTarget_fst, mvnAffineParam_fst, hPinv, ← sub_eq_add_neg, ← map_sub]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    · rw [mvnOriginTarget_snd, mvnAffineParam_snd, hPinv, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCt]
      simp [Matrix.mul_assoc]
  constructor
  · intro h
    rw [htarget_eq, ← h, mvnAffineParam_comp, Matrix.nonsing_inv_mul _ hPdet,
      add_neg_cancel, mvnAffineParam_one_zero]
  · intro h; rw [h]; exact mvnAffineParam_mvnOriginMatrix_target μ₀ hS₀ hR μ₁_S₁.1 μ₁_S₁.2

/-- **Affine boundary-value reduction**: `mvnGeodesicFrom` connects `(μ₀, S₀)` to `(μ₁, S₁)` at
`t = 1` iff `mvnOriginGeodesic` connects `(0, 1)` to `mvnOriginTarget μ₀ S₀ R μ₁ S₁` at `t = 1`.
-/
theorem mvnGeodesicFrom_eq_target_iff (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) :
    mvnGeodesicFrom μ₀ S₀ R 1 x B = (μ₁, S₁) ↔
      mvnOriginGeodesic 1 x B = mvnOriginTarget μ₀ S₀ R μ₁ S₁ := by
  rw [mvnGeodesicFrom_def]
  exact mvnAffineParam_mvnOriginMatrix_eq_iff μ₀ hS₀ hR (mvnOriginGeodesic 1 x B) (μ₁, S₁)

/-- **Initial mean velocity pushforward at `t = 0`**:
`(d/dt)|_{t=0} (mvnGeodesicFrom μ₀ S₀ R t x B).1 = (S₀^{1/2} R) x`. -/
theorem hasDerivAt_mvnGeodesicFrom_fst_zero (μ₀ : EuclideanSpace ℝ ι)
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    HasDerivAt (fun t ↦ (mvnGeodesicFrom μ₀ S₀ R t x B).1)
      (mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B)).1 0 := by
  have h0 := (isOriginFirstOrderGeodesic_mvnOriginGeodesic hB x).hasDerivAt_mean 0
  rw [mvnOriginGeodesic_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at h0
  simpa only [mvnGeodesicFrom_def, mvnAffineParam_fst, mvnAffineTangent_fst, add_zero] using
    (hasDerivAt_const_toEuclideanLin (mvnOriginMatrix S₀ R) h0).fun_add (hasDerivAt_const 0 μ₀)

/-- **Initial covariance velocity pushforward at `t = 0`**:
`(d/dt)|_{t=0} (mvnGeodesicFrom μ₀ S₀ R t x B).2 = S₀^{1/2} R B Rᵀ S₀^{1/2}`. -/
theorem hasDerivAt_mvnGeodesicFrom_snd_zero (μ₀ : EuclideanSpace ℝ ι)
    (S₀ R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    HasDerivAt (fun t ↦ (mvnGeodesicFrom μ₀ S₀ R t x B).2)
      (mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B)).2 0 := by
  have h0 := (isOriginFirstOrderGeodesic_mvnOriginGeodesic hB x).hasDerivAt_cov 0
  rw [mvnOriginGeodesic_zero, mvnOuter_zero_right, sub_zero, one_mul] at h0
  have hm := hasDerivAt_matrix_mul
    (hasDerivAt_matrix_mul (hasDerivAt_const 0 (mvnOriginMatrix S₀ R)) h0)
    (hasDerivAt_const 0 (mvnOriginMatrix S₀ R)ᵀ)
  simpa only [mvnGeodesicFrom_def, mvnAffineParam_snd, mvnAffineTangent_snd, zero_mul, mul_zero,
    zero_add, add_zero] using hm

/-- **Affine invariance of Fisher–Rao geodesic speed and distance**: the Fisher norm of the
pushed-forward initial velocity at `(μ₀, S₀)` equals `mvnOriginGeodesicDist x B`. -/
theorem mvnFisherNorm_mvnAffineTangent_originMatrix {S₀ R : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (x : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    mvnFisherNorm S₀ (mvnAffineTangent (mvnOriginMatrix S₀ R) (x, B)) =
      mvnOriginGeodesicDist x B := by
  rw [mvnFisherNorm_mvnOriginMatrix hS₀ hR (x, B), ← mvnOriginGeodesicDist_eq_mvnFisherNorm]

/-- **Unit-interval Fisher–Rao arc-length invariance under affine basepoint shift**: integrating
the Fisher speed along `mvnGeodesicFrom μ₀ S₀ R · x B` over `t ∈ [0, 1]` equals
`mvnOriginGeodesicDist x B`. -/
theorem integral_mvnFisherNorm_mvnGeodesicFrom (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) :
    (∫ t in (0 : ℝ)..1,
        mvnFisherNorm (mvnGeodesicFrom μ₀ S₀ R t x B).2
          (deriv (fun s ↦ (mvnGeodesicFrom μ₀ S₀ R s x B).1) t,
            deriv (fun s ↦ (mvnGeodesicFrom μ₀ S₀ R s x B).2) t)) =
      mvnOriginGeodesicDist x B := by
  have hg := isMVNGeodesic_mvnGeodesicFrom μ₀ hS₀ hR hB x
  have hspeed : ∀ t : ℝ,
      mvnFisherNorm (mvnGeodesicFrom μ₀ S₀ R t x B).2
        (deriv (fun s ↦ (mvnGeodesicFrom μ₀ S₀ R s x B).1) t,
          deriv (fun s ↦ (mvnGeodesicFrom μ₀ S₀ R s x B).2) t) =
        mvnOriginGeodesicDist x B := fun t ↦ by
    have hd1 : deriv (fun s ↦ (mvnGeodesicFrom μ₀ S₀ R s x B).1) t =
        (mvnAffineTangent (mvnOriginMatrix S₀ R)
          ((mvnOriginGeodesic t x B).2.toEuclideanLin x,
            (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1))).1 :=
      (hg.hasDerivAt_mean t).deriv
    have hd2 : deriv (fun s ↦ (mvnGeodesicFrom μ₀ S₀ R s x B).2) t =
        (mvnAffineTangent (mvnOriginMatrix S₀ R)
          ((mvnOriginGeodesic t x B).2.toEuclideanLin x,
            (mvnOriginGeodesic t x B).2 * (B - mvnOuter x (mvnOriginGeodesic t x B).1))).2 :=
      (hg.hasDerivAt_cov t).deriv
    rw [hd1, hd2, hg.mvnFisherNorm_eq t, mvnGeodesicFrom_zero μ₀ hS₀ hR x B,
      mvnOriginGeodesic_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      mvnOuter_zero_right, sub_zero, one_mul,
      mvnFisherNorm_mvnAffineTangent_originMatrix hS₀ hR x B]
  simp_rw [hspeed]; simp

end AffineBoundaryValue

/-! ### 2. Scalar Poincaré / Axis-Aligned Constants and Hyperbolic Endpoint Identities -/

section ScalarHyperbolicConstants

/-- Auxiliary constant `α = δ² - 2 Δ² + 2 Δ`. -/
def mvnAxisAlpha (δ Δ : ℝ) : ℝ := δ ^ 2 - 2 * Δ ^ 2 + 2 * Δ

/-- Defining formula for `mvnAxisAlpha`. -/
theorem mvnAxisAlpha_def (δ Δ : ℝ) : mvnAxisAlpha δ Δ = δ ^ 2 - 2 * Δ ^ 2 + 2 * Δ := by rfl

/-- Auxiliary constant `γ = √(α² + 8 δ² Δ²)`. -/
def mvnAxisGamma (δ Δ : ℝ) : ℝ := Real.sqrt ((mvnAxisAlpha δ Δ) ^ 2 + 8 * δ ^ 2 * Δ ^ 2)

/-- Defining formula for `mvnAxisGamma`. -/
theorem mvnAxisGamma_def (δ Δ : ℝ) :
    mvnAxisGamma δ Δ = Real.sqrt ((mvnAxisAlpha δ Δ) ^ 2 + 8 * δ ^ 2 * Δ ^ 2) := by rfl

/-- Nonnegativity of `mvnAxisGamma`. -/
theorem mvnAxisGamma_nonneg (δ Δ : ℝ) : 0 ≤ mvnAxisGamma δ Δ := Real.sqrt_nonneg _

/-- Squared formula `(mvnAxisGamma δ Δ)² = (mvnAxisAlpha δ Δ)² + 8 δ² Δ²`. -/
theorem mvnAxisGamma_sq (δ Δ : ℝ) :
    (mvnAxisGamma δ Δ) ^ 2 = (mvnAxisAlpha δ Δ) ^ 2 + 8 * δ ^ 2 * Δ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Auxiliary hyperbolic arc-length constant `g = arcosh(1 + γ² / (8 Δ³))`. -/
def mvnAxisG (δ Δ : ℝ) : ℝ := Real.arcosh (1 + (mvnAxisGamma δ Δ) ^ 2 / (8 * Δ ^ 3))

/-- Defining formula for `mvnAxisG`. -/
theorem mvnAxisG_def (δ Δ : ℝ) :
    mvnAxisG δ Δ = Real.arcosh (1 + (mvnAxisGamma δ Δ) ^ 2 / (8 * Δ ^ 3)) := by rfl

/-- Nonnegativity of `mvnAxisG δ Δ` whenever `0 < Δ`. -/
theorem mvnAxisG_nonneg (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 ≤ mvnAxisG δ Δ :=
  Real.arcosh_nonneg (le_add_of_nonneg_right (by positivity))

/-- Fundamental polynomial identity `16 Δ³ + γ² = (δ² + 2 Δ² + 2 Δ)²`. -/
theorem sixteen_mul_cube_add_mvnAxisGamma_sq (δ Δ : ℝ) :
    16 * Δ ^ 3 + (mvnAxisGamma δ Δ) ^ 2 = (δ ^ 2 + 2 * Δ ^ 2 + 2 * Δ) ^ 2 := by
  rw [mvnAxisGamma_sq, mvnAxisAlpha_def]; ring

/-- Exact evaluation `cosh(g) - 1 = γ² / (8 Δ³)` for `0 < Δ`. -/
theorem cosh_mvnAxisG_sub_one (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Real.cosh (mvnAxisG δ Δ) - 1 = (mvnAxisGamma δ Δ) ^ 2 / (8 * Δ ^ 3) := by
  rw [mvnAxisG_def, Real.cosh_arcosh (le_add_of_nonneg_right (by positivity)),
    add_sub_cancel_left]

/-- Exact evaluation `sinh(g) = γ (δ² + 2 Δ² + 2 Δ) / (8 Δ³)` for `0 < Δ`. -/
theorem sinh_mvnAxisG (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Real.sinh (mvnAxisG δ Δ) =
      mvnAxisGamma δ Δ * (δ ^ 2 + 2 * Δ ^ 2 + 2 * Δ) / (8 * Δ ^ 3) := by
  have h1 : 1 ≤ 1 + (mvnAxisGamma δ Δ) ^ 2 / (8 * Δ ^ 3) :=
    le_add_of_nonneg_right (by positivity)
  have hden : 8 * Δ ^ 3 ≠ 0 := by positivity
  have hid : (1 + (mvnAxisGamma δ Δ) ^ 2 / (8 * Δ ^ 3)) ^ 2 - 1 =
      (mvnAxisGamma δ Δ * (δ ^ 2 + 2 * Δ ^ 2 + 2 * Δ) / (8 * Δ ^ 3)) ^ 2 := by
    have hpoly := sixteen_mul_cube_add_mvnAxisGamma_sq δ Δ
    field_simp; linear_combination (mvnAxisGamma δ Δ) ^ 2 * hpoly
  have hnn : 0 ≤ mvnAxisGamma δ Δ * (δ ^ 2 + 2 * Δ ^ 2 + 2 * Δ) / (8 * Δ ^ 3) :=
    mul_nonneg (mul_nonneg (mvnAxisGamma_nonneg δ Δ) (by positivity)) (by positivity)
  rw [mvnAxisG_def, Real.sinh_arcosh h1, hid, Real.sqrt_sq hnn]

/-- Characterization of the degenerate point `(δ, Δ) = (0, 1)` where `γ = 0`. -/
theorem mvnAxisGamma_eq_zero_iff (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    mvnAxisGamma δ Δ = 0 ↔ δ = 0 ∧ Δ = 1 := by
  constructor
  · intro hγ
    have hsq : (mvnAxisAlpha δ Δ) ^ 2 + 8 * δ ^ 2 * Δ ^ 2 = 0 := by
      rw [← mvnAxisGamma_sq, hγ, sq, zero_mul]
    have hα : mvnAxisAlpha δ Δ = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [show 0 ≤ 8 * δ ^ 2 * Δ ^ 2 by positivity]) (sq_nonneg _))
    have hδ : δ = 0 := by
      have hmul : δ ^ 2 * Δ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (mvnAxisAlpha δ Δ)]) (by positivity)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hΔ.ne'))
    rw [mvnAxisAlpha_def, hδ] at hα
    exact ⟨hδ, by
      linarith [(mul_eq_zero.mp (show Δ * (1 - Δ) = 0 by linarith)).resolve_left hΔ.ne']⟩
  · rintro ⟨rfl, rfl⟩; simp [mvnAxisGamma_def, mvnAxisAlpha_def]

/-- Characterization of the degenerate point `(δ, Δ) = (0, 1)` where `g = 0`. -/
theorem mvnAxisG_eq_zero_iff (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    mvnAxisG δ Δ = 0 ↔ δ = 0 ∧ Δ = 1 := by
  have h1 : 1 ≤ 1 + (mvnAxisGamma δ Δ) ^ 2 / (8 * Δ ^ 3) :=
    le_add_of_nonneg_right (by positivity)
  have hden : 8 * Δ ^ 3 ≠ 0 := by positivity
  rw [mvnAxisG_def, Real.arcosh_eq_zero_iff h1, add_eq_left, div_eq_zero_iff,
    sq_eq_zero_iff, mvnAxisGamma_eq_zero_iff δ hΔ]
  simp [hden]

/-- **1D speed identity** (`b² + 2 x² = g²`) for all `δ_t : ℝ` and `0 < Δ_t`. -/
theorem mvnAxis_speed_sq (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let α := mvnAxisAlpha δ_t Δ_t
    let γ := mvnAxisGamma δ_t Δ_t
    let g := mvnAxisG δ_t Δ_t
    ((α / γ) * g) ^ 2 + 2 * (2 * g * δ_t * Δ_t / γ) ^ 2 = g ^ 2 := by
  intro α γ g
  by_cases hγ : γ = 0
  · obtain ⟨rfl, rfl⟩ := (mvnAxisGamma_eq_zero_iff δ_t hΔ).mp hγ
    simp [g, mvnAxisG_def, mvnAxisGamma_def, mvnAxisAlpha_def]
  · have hγ_sq : γ ^ 2 = α ^ 2 + 8 * δ_t ^ 2 * Δ_t ^ 2 := mvnAxisGamma_sq δ_t Δ_t
    field_simp; linear_combination -g ^ 2 * hγ_sq

/-- **1D hyperbolic canonical-mean endpoint identity**: at `t = 1`,
`(-b (cosh g - 1) g⁻² + sinh g · g⁻¹) x = δ_t` for every `δ_t : ℝ` and `0 < Δ_t`. -/
theorem mvnAxis_scalar_endpoint_fst (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let α := mvnAxisAlpha δ_t Δ_t
    let γ := mvnAxisGamma δ_t Δ_t
    let g := mvnAxisG δ_t Δ_t
    let b := (α / γ) * g
    let x := 2 * g * δ_t * Δ_t / γ
    (-b * (Real.cosh g - 1) * g⁻¹ ^ 2 + Real.sinh g * g⁻¹) * x = δ_t := by
  intro α γ g b x
  by_cases hγ : γ = 0
  · obtain ⟨rfl, rfl⟩ := (mvnAxisGamma_eq_zero_iff δ_t hΔ).mp hγ
    simp [b, x, g, mvnAxisG_def, mvnAxisGamma_def, mvnAxisAlpha_def]
  · have hg_ne : g ≠ 0 := fun hg ↦ hγ ((mvnAxisGamma_eq_zero_iff δ_t hΔ).mpr
      ((mvnAxisG_eq_zero_iff δ_t hΔ).mp hg))
    have hΔ_ne : Δ_t ≠ 0 := hΔ.ne'
    dsimp only [b, x]; rw [cosh_mvnAxisG_sub_one δ_t hΔ, sinh_mvnAxisG δ_t hΔ]
    field_simp; dsimp only [α]; rw [mvnAxisAlpha_def]; ring

/-- **1D hyperbolic canonical-precision endpoint identity**: at `t = 1`,
`1 + (1/2)(cosh g - 1) + (1/2) b² (cosh g - 1) g⁻² - b sinh g · g⁻¹ = Δ_t`. -/
theorem mvnAxis_scalar_endpoint_snd (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let α := mvnAxisAlpha δ_t Δ_t
    let γ := mvnAxisGamma δ_t Δ_t
    let g := mvnAxisG δ_t Δ_t
    let b := (α / γ) * g
    1 + (1 / 2 : ℝ) * (Real.cosh g - 1) +
        (1 / 2 : ℝ) * b ^ 2 * (Real.cosh g - 1) * g⁻¹ ^ 2 -
        b * Real.sinh g * g⁻¹ = Δ_t := by
  intro α γ g b
  by_cases hγ : γ = 0
  · obtain ⟨rfl, rfl⟩ := (mvnAxisGamma_eq_zero_iff δ_t hΔ).mp hγ
    simp [b, g, mvnAxisG_def, mvnAxisGamma_def, mvnAxisAlpha_def]
  · have hγ_ne : mvnAxisGamma δ_t Δ_t ≠ 0 := hγ
    have hg_ne : g ≠ 0 := fun hg ↦ hγ ((mvnAxisGamma_eq_zero_iff δ_t hΔ).mpr
      ((mvnAxisG_eq_zero_iff δ_t hΔ).mp hg))
    have hΔ_ne : Δ_t ≠ 0 := hΔ.ne'
    have hγ_eq : (mvnAxisGamma δ_t Δ_t) ^ 2 = (δ_t ^ 2 + 2 * Δ_t ^ 2 + 2 * Δ_t) ^ 2 -
        16 * Δ_t ^ 3 := by linarith [sixteen_mul_cube_add_mvnAxisGamma_sq δ_t Δ_t]
    dsimp only [b, α, γ]; rw [cosh_mvnAxisG_sub_one δ_t hΔ, sinh_mvnAxisG δ_t hΔ]
    field_simp; rw [hγ_eq, mvnAxisAlpha_def]; ring

/-- **1D `Unit` canonical geodesic endpoint evaluation** at `t = 1` for `0 < Δ_t`. -/
theorem mvnOriginCanonicalGeodesic_unit_one (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let α := mvnAxisAlpha δ_t Δ_t
    let γ := mvnAxisGamma δ_t Δ_t
    let g := mvnAxisG δ_t Δ_t
    let x_u : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ : Unit ↦ 2 * g * δ_t * Δ_t / γ)
    let b_u : Matrix Unit Unit ℝ := Matrix.of (fun _ _ ↦ (α / γ) * g)
    mvnOriginCanonicalGeodesic 1 x_u b_u =
      (WithLp.toLp 2 (fun _ : Unit ↦ δ_t), Matrix.of (fun _ _ ↦ Δ_t)) := by
  intro α γ g x_u b_u
  have hB : b_u.IsSymm := by ext ⟨⟩ ⟨⟩; rfl
  set G := mvnGeodesicG x_u b_u
  have hG_nn : 0 ≤ G () () := by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_unique] using
      (posSemidef_mvnGeodesicG x_u b_u).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  have hG_sq : G () () ^ 2 = g ^ 2 := by
    have hmul := congrArg (fun M : Matrix Unit Unit ℝ ↦ M () ()) (mvnGeodesicG_mul_self hB x_u)
    change (G * G) () () = mvnGeodesicG2 x_u b_u () () at hmul
    rw [Matrix.mul_apply, Fintype.sum_unique, mvnGeodesicG2_def, Matrix.add_apply,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, mvnOuter_apply, smul_eq_mul,
      ← sq, ← sq, ← sq] at hmul
    exact hmul.trans (mvnAxis_speed_sq δ_t hΔ)
  have hG_val : G () () = g := (sq_eq_sq₀ hG_nn (mvnAxisG_nonneg δ_t hΔ)).mp hG_sq
  have hG_eq : G = Matrix.diagonal (fun _ : Unit ↦ g) := by
    ext ⟨⟩ ⟨⟩; simp [Matrix.diagonal, hG_val]
  have hW_eq : G.covariancePseudoInverse = Matrix.diagonal (fun _ : Unit ↦ g⁻¹) := by
    symm
    refine Matrix.eq_covariancePseudoInverse_of_penrose (posSemidef_mvnGeodesicG x_u b_u)
      ?_ ?_ ?_ ?_
    · rw [hG_eq]; ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_mul_cancel]
    · rw [hG_eq]; ext ⟨⟩ ⟨⟩; simp only [Matrix.mul_apply, Fintype.sum_unique,
        Matrix.diagonal_apply_eq]; by_cases hg : g = 0 <;> [simp [hg]; field_simp]
    · ext ⟨⟩ ⟨⟩; simp [Matrix.conjTranspose_apply]
    · ext ⟨⟩ ⟨⟩; simp [Matrix.conjTranspose_apply]
  have hneg_diag :
      -(Matrix.diagonal (fun _ : Unit ↦ g)) = Matrix.diagonal (fun _ : Unit ↦ -g) := by
    ext ⟨⟩ ⟨⟩; simp
  have hCosh : mvnMatrixCosh ((1 : ℝ) • G) = Matrix.diagonal (fun _ : Unit ↦ Real.cosh g) := by
    rw [one_smul, mvnMatrixCosh_def, hG_eq, hneg_diag, Matrix.exp_diagonal, Matrix.exp_diagonal]
    ext ⟨⟩ ⟨⟩; simp [← Real.exp_eq_exp_ℝ, Real.cosh_eq, div_eq_inv_mul]
  have hSinh : mvnMatrixSinh ((1 : ℝ) • G) = Matrix.diagonal (fun _ : Unit ↦ Real.sinh g) := by
    rw [one_smul, mvnMatrixSinh_def, hG_eq, hneg_diag, Matrix.exp_diagonal, Matrix.exp_diagonal]
    ext ⟨⟩ ⟨⟩; simp [← Real.exp_eq_exp_ℝ, Real.sinh_eq]; ring
  refine Prod.ext ?_ ?_
  · ext ⟨⟩; rw [mvnOriginCanonicalGeodesic_fst_eq_hyperbolic hB 1 x_u]
    change ((-b_u * (mvnMatrixCosh ((1 : ℝ) • G) - 1) * (G.covariancePseudoInverse ^ 2) +
      mvnMatrixSinh ((1 : ℝ) • G) * G.covariancePseudoInverse).toEuclideanLin x_u) () = δ_t
    rw [hCosh, hSinh, hW_eq]
    simp only [sq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique,
      Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    simpa [b_u, x_u, ← sq] using mvnAxis_scalar_endpoint_fst δ_t hΔ
  · ext ⟨⟩ ⟨⟩
    have hrow := congrArg (fun M : Matrix Unit Unit ℝ ↦ M () ())
      (mvnOriginCanonicalGeodesic_snd_eq_hyperbolic hB 1 x_u)
    rw [hCosh, hSinh, hW_eq] at hrow
    simp only [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Fintype.sum_unique, smul_eq_mul] at hrow
    have hrow' : (mvnOriginCanonicalGeodesic 1 x_u b_u).2 () () =
        1 + (1 / 2 : ℝ) * (Real.cosh g - 1) +
        (1 / 2 : ℝ) * (b_u () ()) ^ 2 * (Real.cosh g - 1) * g⁻¹ ^ 2 -
        b_u () () * Real.sinh g * g⁻¹ := by linarith [hrow]
    rw [hrow']; simpa [b_u] using mvnAxis_scalar_endpoint_snd δ_t hΔ

/-- **1D `Unit` mean-covariance geodesic endpoint evaluation** at `t = 1` for `0 < Δ_t`. -/
theorem mvnOriginGeodesic_unit_one (δ_t : ℝ) {Δ_t : ℝ} (hΔ : 0 < Δ_t) :
    let α := mvnAxisAlpha δ_t Δ_t
    let γ := mvnAxisGamma δ_t Δ_t
    let g := mvnAxisG δ_t Δ_t
    let x_u : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ : Unit ↦ 2 * g * δ_t * Δ_t / γ)
    let b_u : Matrix Unit Unit ℝ := Matrix.of (fun _ _ ↦ (α / γ) * g)
    mvnOriginGeodesic 1 x_u b_u =
      (WithLp.toLp 2 (fun _ : Unit ↦ δ_t / Δ_t), Matrix.of (fun _ _ ↦ 1 / Δ_t)) := by
  intro α γ g x_u b_u
  have hcan := mvnOriginCanonicalGeodesic_unit_one δ_t hΔ; dsimp only at hcan
  have hinv : (Matrix.of (fun _ _ : Unit ↦ Δ_t))⁻¹ = Matrix.of (fun _ _ : Unit ↦ Δ_t⁻¹) := by
    apply Matrix.inv_eq_right_inv; ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ hΔ.ne']
  rw [mvnOriginGeodesic_def, hcan, mvnFromCanonicalCoord_def, hinv]
  refine Prod.ext ?_ (by ext ⟨⟩ ⟨⟩; simp [one_div])
  ext ⟨⟩; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]

end ScalarHyperbolicConstants

/-! ### 3. Zero-Mean Evolution, Idempotent Exponentials, and Rank-One Splitting -/

section OriginReductionLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General zero-mean origin geodesic evolution `mvnOriginGeodesic t 0 B = (0, exp(t • B))`. -/
theorem mvnOriginGeodesic_zero_fst (t : ℝ) (B : Matrix ι ι ℝ) :
    mvnOriginGeodesic t 0 B = (0, NormedSpace.exp (t • B)) := by
  have hcan : mvnOriginCanonicalGeodesic t 0 B = (0, NormedSpace.exp ((-t) • B)) := by
    refine Prod.ext ?_ ?_
    · ext i; rw [mvnOriginCanonicalGeodesic_fst_apply, mvnEriksenExp_zero_vec]; simp [diagEriksen]
    · ext i j; rw [mvnOriginCanonicalGeodesic_snd_apply, mvnEriksenExp_zero_vec]; rfl
  have hinv : (NormedSpace.exp ((-t) • B))⁻¹ = NormedSpace.exp (t • B) := by
    rw [inv_exp_real, ← neg_smul, neg_neg]
  rw [mvnOriginGeodesic_def, hcan, mvnFromCanonicalCoord_def, hinv]; simp

/-- Matrix exponential of a scalar multiple of an idempotent matrix:
`exp(c • P) = 1 + (exp c - 1) • P` whenever `P * P = P`. -/
theorem exp_smul_idempotent {P : Matrix ι ι ℝ} (hPP : P * P = P) (c : ℝ) :
    NormedSpace.exp (c • P) = 1 + (Real.exp c - 1) • P := by
  have h1 := exp_smul_eq_of_ode (c • P) (fun s ↦ 1 + (Real.exp (s * c) - 1) • P) (by simp)
    (fun s i j ↦ by
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (r * c) - 1) (c * Real.exp (s * c)) s := by
        simpa [mul_comm] using (((hasDerivAt_id s).mul_const c).exp).sub_const 1
      have hd := (hasDerivAt_const s ((1 : Matrix ι ι ℝ) i j)).fun_add (hexp_d.mul_const (P i j))
      have hmul : ((c • P) * (1 + (Real.exp (s * c) - 1) • P)) i j =
          0 + (c * Real.exp (s * c)) * P i j := by
        have hm := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (show
          (c • P) * (1 + (Real.exp (s * c) - 1) • P) = 0 + (c * Real.exp (s * c)) • P by
            rw [zero_add, Matrix.mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              hPP, ← add_smul]
            congr 1; ring)
        simpa using hm
      exact hmul ▸ hd) 1
  simpa using h1

/-- **Rank-one plus orthogonal-complement geodesic splitting**: when `‖u‖ = 1`, `P = u uᵀ`,
`L_Q` is symmetric, and `L_Q * P = P * L_Q = 0`, the origin geodesic for `(x₁ • u, b₁ • P + L_Q)`
decouples into a 1D `Unit` geodesic along `(u, P)` and `exp(t • L_Q)` on the complement. -/
theorem mvnOriginGeodesic_rankOne_split {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (x₁ b₁ : ℝ)
    {L_Q : Matrix ι ι ℝ} (hLQ_symm : L_Q.IsSymm)
    (hLP : L_Q * mvnOuter u u = 0) (hPL : mvnOuter u u * L_Q = 0) (t : ℝ) :
    let P := mvnOuter u u
    let x₁_u : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ : Unit ↦ x₁)
    let b₁_u : Matrix Unit Unit ℝ := Matrix.of (fun _ _ ↦ b₁)
    mvnOriginCanonicalGeodesic t (x₁ • u) (b₁ • P + L_Q) =
      ((mvnOriginCanonicalGeodesic t x₁_u b₁_u).1 () • u,
        NormedSpace.exp ((-t) • L_Q) +
          ((mvnOriginCanonicalGeodesic t x₁_u b₁_u).2 () () - 1) • P) ∧
    mvnOriginGeodesic t (x₁ • u) (b₁ • P + L_Q) =
      ((mvnOriginGeodesic t x₁_u b₁_u).1 () • u,
        NormedSpace.exp (t • L_Q) +
          ((mvnOriginGeodesic t x₁_u b₁_u).2 () () - 1) • P) := by
  intro P x₁_u b₁_u
  have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hsum_uu : (∑ i : ι, u i * u i) = 1 := by
    rw [PiLp.inner_apply] at hu_inner; simpa [RCLike.inner_apply, conj_trivial, sq] using hu_inner
  have hPu : P.toEuclideanLin u = u := by
    dsimp [P]; rw [toEuclideanLin_mvnOuter, hu_inner, one_smul]
  have hPP : P * P = P := by
    dsimp [P]; rw [mul_mvnOuter, toEuclideanLin_mvnOuter, hu_inner, one_smul]
  have hLQu : L_Q.toEuclideanLin u = 0 := by
    rw [← hPu, ← toEuclideanLin_mul_apply, hLP]; simp
  have hsum_LQu : ∀ j : ι, (∑ i : ι, u i * L_Q i j) = 0 := fun j ↦ by
    have ht : L_Qᵀ.toEuclideanLin u = 0 := by rw [hLQ_symm.eq, hLQu]
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : EuclideanSpace ℝ ι ↦ v j) ht
  let J := eriksenUnitIso u
  let A₁ := mvnEriksenGenerator (x₁ • u) (b₁ • P)
  let A₂ := mvnEriksenGenerator (0 : EuclideanSpace ℝ ι) L_Q
  let A_u := mvnEriksenGenerator x₁_u b₁_u
  have hJtJ : Jᵀ * J = 1 := by
    ext r c; rcases r with ⟨⟩ | ⟨⟨⟩⟩ | ⟨⟩ <;> rcases c with ⟨⟩ | ⟨⟨⟩⟩ | ⟨⟩ <;>
      simp [J, eriksenUnitIso, Matrix.mul_apply, Fintype.sum_sum_type, hsum_uu]
  have hA₁_eq : A₁ = J * A_u * Jᵀ := by
    ext r c; rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [A₁, J, A_u, eriksenUnitIso, P, Matrix.mul_apply, Fintype.sum_sum_type,
        mvnOuter_apply, x₁_u, b₁_u] <;> ring
  have hJtA₂ : Jᵀ * A₂ = 0 := by
    ext r c; rcases r with ⟨⟩ | ⟨⟨⟩⟩ | ⟨⟩ <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [J, A₂, eriksenUnitIso, Matrix.mul_apply, Fintype.sum_sum_type, hsum_LQu]
  have hA₂J : A₂ * J = 0 := by
    have ht := congrArg Matrix.transpose hJtA₂
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_mvnEriksenGenerator hLQ_symm 0).eq, Matrix.transpose_zero] at ht
  have hA₁₂ : A₁ * A₂ = 0 := by rw [hA₁_eq, Matrix.mul_assoc (J * A_u), hJtA₂, Matrix.mul_zero]
  have hA₂₁ : A₂ * A₁ = 0 := by
    rw [hA₁_eq, ← Matrix.mul_assoc A₂, ← Matrix.mul_assoc A₂ J, hA₂J,
      Matrix.zero_mul, Matrix.zero_mul]
  have hExpA₁ : NormedSpace.exp (t • A₁) = (1 - J * Jᵀ) + J * mvnEriksenExp t x₁_u b₁_u * Jᵀ := by
    refine exp_smul_eq_of_ode A₁
      (fun s ↦ (1 - J * Jᵀ) + J * mvnEriksenExp s x₁_u b₁_u * Jᵀ) (by simp) (fun s r c ↦ ?_) t
    have hMu : HasDerivAt (fun r ↦ mvnEriksenExp r x₁_u b₁_u)
        (A_u * mvnEriksenExp s x₁_u b₁_u) s := by
      rw [hasDerivAt_matrix_iff]
      intro a b
      simp_rw [mvnEriksenExp_def]
      exact hasDerivAt_exp_smul_const_entry' A_u s a b
    have h1 : A₁ * (1 - J * Jᵀ) = 0 := by
      rw [hA₁_eq, Matrix.mul_sub, Matrix.mul_one,
        show J * A_u * Jᵀ * (J * Jᵀ) = J * A_u * (Jᵀ * J) * Jᵀ by simp [Matrix.mul_assoc],
        hJtJ, Matrix.mul_one, sub_self]
    have h2 : A₁ * (J * mvnEriksenExp s x₁_u b₁_u * Jᵀ) =
        J * (A_u * mvnEriksenExp s x₁_u b₁_u) * Jᵀ := by
      rw [hA₁_eq, show J * A_u * Jᵀ * (J * mvnEriksenExp s x₁_u b₁_u * Jᵀ) =
        J * A_u * (Jᵀ * J) * mvnEriksenExp s x₁_u b₁_u * Jᵀ by simp [Matrix.mul_assoc],
        hJtJ, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    refine ((hasDerivAt_matrix_iff.mp ((hasDerivAt_const s (1 - J * Jᵀ)).fun_add
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hasDerivAt_const s J) hMu)
        (hasDerivAt_const s Jᵀ)))) r c).congr_deriv ?_
    exact congrArg (fun M : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ ↦ M r c) <| by
      rw [Matrix.mul_add, h1, h2]; simp
  have hcomm : Commute (t • A₁) (t • A₂) := by
    simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, hA₁₂, hA₂₁]
  have hJtExp : Jᵀ * mvnEriksenExp t 0 L_Q = Jᵀ := by
    rw [mvnEriksenExp_def]; exact mul_exp_eq_of_mul_zero hJtA₂ t
  have hExpTotal : mvnEriksenExp t (x₁ • u) (b₁ • P + L_Q) =
      mvnEriksenExp t 0 L_Q - J * Jᵀ + J * mvnEriksenExp t x₁_u b₁_u * Jᵀ := by
    rw [mvnEriksenExp_def, show (x₁ • u : EuclideanSpace ℝ ι) = x₁ • u + 0 by simp,
      mvnEriksenGenerator_add, smul_add, Matrix.exp_add_of_commute _ _ hcomm, hExpA₁,
      ← mvnEriksenExp_def t 0 L_Q, Matrix.add_mul, Matrix.sub_mul, one_mul]
    simp [Matrix.mul_assoc, hJtExp]
  have hJJt_inl : ∀ i j : ι, (J * Jᵀ) (Sum.inl i) (Sum.inl j) = P i j := fun i j ↦ by
    simp [J, eriksenUnitIso, Matrix.mul_apply, Fintype.sum_sum_type, P, mvnOuter_apply]
  have hJMJt_inl : ∀ (M : Matrix (Unit ⊕ Unit ⊕ Unit) (Unit ⊕ Unit ⊕ Unit) ℝ) (i j : ι),
      (J * M * Jᵀ) (Sum.inl i) (Sum.inl j) = M (Sum.inl ()) (Sum.inl ()) * P i j :=
    fun M i j ↦ by
      simp [J, eriksenUnitIso, Matrix.mul_apply, Fintype.sum_sum_type, P, mvnOuter_apply]; ring
  have hJMJt_mid : ∀ (M : Matrix (Unit ⊕ Unit ⊕ Unit) (Unit ⊕ Unit ⊕ Unit) ℝ) (i : ι),
      (J * M * Jᵀ) (Sum.inl i) (Sum.inr (Sum.inl ())) =
        M (Sum.inl ()) (Sum.inr (Sum.inl ())) * u i := fun M i ↦ by
    simp [J, eriksenUnitIso, Matrix.mul_apply, Fintype.sum_sum_type, mul_comm]
  have hJJt_mid : ∀ i : ι, (J * Jᵀ) (Sum.inl i) (Sum.inr (Sum.inl ())) = 0 := fun i ↦ by
    simp [J, eriksenUnitIso, Matrix.mul_apply, Fintype.sum_sum_type]
  have hcan : mvnOriginCanonicalGeodesic t (x₁ • u) (b₁ • P + L_Q) =
      ((mvnOriginCanonicalGeodesic t x₁_u b₁_u).1 () • u,
        NormedSpace.exp ((-t) • L_Q) +
          ((mvnOriginCanonicalGeodesic t x₁_u b₁_u).2 () () - 1) • P) := by
    refine Prod.ext ?_ ?_
    · ext i; rw [mvnOriginCanonicalGeodesic_fst_apply, hExpTotal, Matrix.add_apply,
        Matrix.sub_apply, mvnEriksenExp_zero_vec, hJJt_mid, hJMJt_mid]
      simp [diagEriksen, mvnOriginCanonicalGeodesic_fst_apply]
    · ext i j; rw [mvnOriginCanonicalGeodesic_snd_apply, hExpTotal, Matrix.add_apply,
        Matrix.sub_apply, mvnEriksenExp_zero_vec, hJJt_inl, hJMJt_inl]
      simp only [diagEriksen, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mvnOriginCanonicalGeodesic_snd_apply]
      ring
  refine ⟨hcan, ?_⟩
  have hB_u : b₁_u.IsSymm := by ext ⟨⟩ ⟨⟩; rfl
  have hm₁₁_pos : 0 < (mvnOriginCanonicalGeodesic t x₁_u b₁_u).2 () () := by
    simpa [Matrix.det_unique] using (posDef_mvnOriginCanonicalGeodesic_snd hB_u t x₁_u).det_pos
  have hgeo_u_snd : (mvnOriginGeodesic t x₁_u b₁_u).2 () () =
      ((mvnOriginCanonicalGeodesic t x₁_u b₁_u).2 () ())⁻¹ := by
    rw [mvnOriginGeodesic_snd]
    have hdet : IsUnit (mvnOriginCanonicalGeodesic t x₁_u b₁_u).2.det :=
      isUnit_iff_ne_zero.mpr (posDef_mvnOriginCanonicalGeodesic_snd hB_u t x₁_u).det_pos.ne'
    have hm := congrArg (fun M : Matrix Unit Unit ℝ ↦ M () ()) (Matrix.mul_nonsing_inv _ hdet)
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hgeo_u_fst : (mvnOriginGeodesic t x₁_u b₁_u).1 () =
      ((mvnOriginCanonicalGeodesic t x₁_u b₁_u).2 () ())⁻¹ *
        (mvnOriginCanonicalGeodesic t x₁_u b₁_u).1 () := by
    rw [mvnOriginGeodesic_fst, ← hgeo_u_snd, mvnOriginGeodesic_snd]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  set m₁₁ := (mvnOriginCanonicalGeodesic t x₁_u b₁_u).2 () ()
  have hexp_id : NormedSpace.exp ((-t) • L_Q) * NormedSpace.exp (t • L_Q) = 1 := by
    rw [neg_smul, exp_neg_mul_exp]
  have hΔ_inv : (NormedSpace.exp ((-t) • L_Q) + (m₁₁ - 1) • P)⁻¹ =
      NormedSpace.exp (t • L_Q) + (m₁₁⁻¹ - 1) • P := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hexp_id, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      exp_mul_eq_of_mul_zero hLP (-t), mul_exp_eq_of_mul_zero hPL t, hPP,
      add_assoc, ← add_smul, ← add_smul]
    have hcoeff : (m₁₁⁻¹ - 1) + ((m₁₁ - 1) + (m₁₁ - 1) * (m₁₁⁻¹ - 1)) = 0 := by
      have hm_ne : m₁₁ ≠ 0 := hm₁₁_pos.ne'; field_simp; ring
    rw [hcoeff, zero_smul, add_zero]
  have hExp_u : (NormedSpace.exp (t • L_Q)).toEuclideanLin u = u := by
    rw [← hPu, ← toEuclideanLin_mul_apply, exp_mul_eq_of_mul_zero hLP t]
  rw [mvnOriginGeodesic_def, hcan, mvnFromCanonicalCoord_def, hΔ_inv]
  refine Prod.ext ?_ (by rw [hgeo_u_snd])
  dsimp only
  rw [map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hExp_u, hPu]
  nth_rw 1 [← one_smul ℝ u]
  rw [← add_smul, smul_smul, add_sub_cancel, hgeo_u_fst, mul_comm]

end OriginReductionLemmas

end Papers.arxiv_2306_01278

end
