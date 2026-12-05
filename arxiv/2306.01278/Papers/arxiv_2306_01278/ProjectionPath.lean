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

public import Papers.arxiv_2306_01278.OriginGeodesics
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Calvo–Oller SPD Embedding, Ambient Geodesic, Projection Path, and Initial Velocity

This module formalizes the equal-means matrix exponential specialization of origin MVN geodesics
and the Calvo–Oller positive-definite embedding, projection path, and initial-velocity
approximation from Section 3.2 and Supplementary Section S.3 of Lawson, Burrage, Mengersen, and
dos Santos (`arXiv:2306.01278v1`):

- `mvnOriginGeodesic_zero_mean_eq_exp`: exact reduction
  `mvnOriginGeodesic t 0 B = (0, exp(t • B))` at equal means (`x = 0`).
- `mvnCalvoOllerEmbed`, `posDef_mvnCalvoOllerEmbed`: the `(d + 1) × (d + 1)` SPD embedding
  `[[S + μ μᵀ, μ], [μᵀ, 1]]`.
- `mvnAmbientSPDGeodesic`, `hasDerivAt_mvnAmbientSPDGeodesic_zero`,
  `mvnAmbientSPDGeodesic_half_inr_inr_ne_one`, `exists_bivariate_ambientSPDGeodesic_departure`:
  ambient SPD geodesic `P ^ t`, its initial derivative `log P`, and departure from `p_β = 1`.
- `mvnCalvoOllerProject`, `posDef_mvnCalvoOllerProject_snd`, `mvnProjectionPath`: Schur-complement
  projection back onto MVN parameters and endpoints / positive definiteness along the path.
- `mvnProjectionApproxVelocity`, `hasDerivAt_mvnCalvoOllerEmbed_origin`,
  `mvnProjectionApproxVelocity_zero_mean`,
  `mvnOriginGeodesic_mvnProjectionApproxVelocity_zero_mean`: projection-based initial velocity
  approximation and exactness at equal means.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_01278.mvnOriginGeodesic_zero_mean_eq_exp`
- `Papers.arxiv_2306_01278.mvnCalvoOllerEmbed`, `posDef_mvnCalvoOllerEmbed`
- `Papers.arxiv_2306_01278.mvnAmbientSPDGeodesic`, `hasDerivAt_mvnAmbientSPDGeodesic_zero`,
  `mvnAmbientSPDGeodesic_half_inr_inr_ne_one`, `exists_bivariate_ambientSPDGeodesic_departure`
- `Papers.arxiv_2306_01278.mvnCalvoOllerProject`, `posDef_mvnCalvoOllerProject_snd`,
  `mvnProjectionPath`, `posDef_mvnProjectionPath_snd`
- `Papers.arxiv_2306_01278.mvnProjectionApproxVelocity`,
  `hasDerivAt_mvnCalvoOllerEmbed_origin`, `mvnProjectionApproxVelocity_zero_mean`

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  - Calvo–Oller SPD geodesic, projection path, and velocity: `\label{P_geodesic}`,
    `\label{projection_approximation}` (lines 420–430, 453–459,
    800–831).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private matrix and calculus helpers -/

section PrivateHelpers

private lemma isSymm_iff_isHermitian_real {n : Type*} (A : Matrix n n ℝ) :
    A.IsSymm ↔ A.IsHermitian := by
  rw [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma isHermitian_cfc_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f A)

private lemma isSymm_cfc_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (f : ℝ → ℝ) : (cfc f A).IsSymm :=
  (isSymm_iff_isHermitian_real _).mpr (isHermitian_cfc_real f)

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  constructor
  · intro hF i j
    have ht := (hasDerivAt_iff_tendsto_slope_zero (f := F) (f' := F') (x := t)).mp hF
    exact hasDerivAt_iff_tendsto_slope_zero.mpr
      (((continuous_id.matrix_elem i j).tendsto F').comp ht)
  · intro h
    have hF : F = fun s ↦ ∑ i, ∑ j, F s i j • Matrix.single i j (1 : ℝ) := by
      ext s i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hF' : F' = ∑ i, ∑ j, F' i j • Matrix.single i j (1 : ℝ) := by
      ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hF, hF']
    exact HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma hasDerivAt_euclidean_iff {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {μ : ℝ → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} {t : ℝ} :
    HasDerivAt μ v t ↔ ∀ i, HasDerivAt (fun s ↦ μ s i) (v i) t := by
  let _ := Fintype.ofFinite ι; classical
  constructor
  · intro hμ i
    have hp := (hasDerivAt_const t (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).clm_apply
      hμ
    simpa only [zero_apply, zero_add, EuclideanSpace.coe_proj] using hp
  · intro h
    have hμ : μ = fun s ↦ ∑ i, μ s i • EuclideanSpace.single i (1 : ℝ) := by
      ext s i; simp [Pi.single_apply]
    have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
    rw [hμ, hv]
    exact HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t, HasDerivAt f 0 t) (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t₁ t₂

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢; intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hA i j).fun_mul (hB j k)

private lemma hasDerivAt_matrix_exp_smul {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (s : ℝ) :
    ∀ i j, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) i j)
      ((B * NormedSpace.exp (s • B)) i j) s := fun i j ↦ by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedAlgebra
  have ht := (hasDerivAt_iff_tendsto_slope_zero
    (f := fun u : ℝ ↦ NormedSpace.exp (u • B)) (f' := B * NormedSpace.exp (s • B))
    (x := s)).mp (hasDerivAt_exp_smul_const' B s)
  exact hasDerivAt_iff_tendsto_slope_zero.mpr
    (((continuous_id.matrix_elem i j).tendsto _).comp ht)

private lemma exp_smul_eq_of_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {f : ℝ → Matrix m m ℝ}
    (hf0 : f 0 = 1) (hf : ∀ s, HasDerivAt f (M * f s) s) (t : ℝ) :
    NormedSpace.exp (t • M) = f t := by
  have hprod : ∀ s : ℝ, HasDerivAt (fun u ↦ NormedSpace.exp (u • (-M)) * f u) 0 s := fun s ↦ by
    have hv : (NormedSpace.exp (s • (-M)) * (-M)) * f s +
        NormedSpace.exp (s • (-M)) * (M * f s) = 0 := by simp [Matrix.mul_assoc]
    exact hv ▸ hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (-M) s) (hf s)
  have hc := eq_of_hasDerivAt_zero hprod t 0
  rw [zero_smul, NormedSpace.exp_zero, hf0, mul_one] at hc
  have hmul1 : NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy, smul_neg]),
      smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  rw [← one_mul (f t), ← hmul1, Matrix.mul_assoc, hc, mul_one]

end PrivateHelpers

/-! ### Calvo–Oller SPD embedding, ambient geodesic, projection path, and velocity -/

section CalvoOllerProjection

/-- At zero mean velocity (`x = 0`), Eriksen's origin geodesic reduces to
`(0, NormedSpace.exp (t • B))`. -/
theorem mvnOriginGeodesic_zero_mean_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    mvnOriginGeodesic t (0 : EuclideanSpace ℝ ι) B = (0, NormedSpace.exp (t • B)) := by
  let A := mvnEriksenGenerator (0 : EuclideanSpace ℝ ι) B
  let g : ℝ → Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ := fun s ↦
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => NormedSpace.exp (-(s • B)) i j
      | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => NormedSpace.exp (s • B) i j
      | _, _ => 0
  have hg0 : g 0 = 1 := by
    ext r c
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;> simp [g, Matrix.one_apply]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (A * g s) s := fun s ↦ by
    have hAg : ∀ r c, (A * g s) r c = match r, c with
        | Sum.inl i, Sum.inl j => (-B * NormedSpace.exp (-(s • B))) i j
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 0
        | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => (B * NormedSpace.exp (s • B)) i j
        | _, _ => 0 := fun r c ↦ by
      rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
        simp [A, g, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hasDerivAt_matrix_iff]; intro r c; rw [hAg r c]
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j
    · simpa [g, smul_neg] using hasDerivAt_matrix_exp_smul (-B) s i j
    case inr.inr.inr.inr => simpa [g] using hasDerivAt_matrix_exp_smul B s i j
    all_goals exact hasDerivAt_const s _
  have hExp : mvnEriksenExp t (0 : EuclideanSpace ℝ ι) B = g t := by
    rw [mvnEriksenExp_def]; exact exp_smul_eq_of_hasDerivAt hg0 hg_deriv t
  have hcan : mvnOriginCanonicalGeodesic t (0 : EuclideanSpace ℝ ι) B =
      (0, NormedSpace.exp (-(t • B))) := Prod.ext
    (by ext i; simp [mvnOriginCanonicalGeodesic_fst_apply, hExp, g])
    (by ext i j; simp [mvnOriginCanonicalGeodesic_snd_apply, hExp, g])
  refine Prod.ext (by rw [mvnOriginGeodesic_fst, hcan]; simp) ?_
  rw [mvnOriginGeodesic_snd, hcan, Matrix.exp_neg, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (t • B)))]

/-- The Calvo–Oller embedding of an MVN parameter pair `(μ, S)` into `(d + 1) × (d + 1)`
symmetric matrices `[[S + μ μᵀ, μ], [μᵀ, 1]]` indexed by `ι ⊕ Unit`. -/
def mvnCalvoOllerEmbed {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => S i j + mvnOuter μ μ i j
    | Sum.inl i, Sum.inr () => μ i
    | Sum.inr (), Sum.inl j => μ j
    | Sum.inr (), Sum.inr () => 1

/-- Defining formula for `mvnCalvoOllerEmbed`. -/
theorem mvnCalvoOllerEmbed_def {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mvnCalvoOllerEmbed μ S = Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => S i j + mvnOuter μ μ i j
      | Sum.inl i, Sum.inr () => μ i
      | Sum.inr (), Sum.inl j => μ j
      | Sum.inr (), Sum.inr () => 1 := by rfl

@[simp, grind =]
theorem mvnCalvoOllerEmbed_inl_inl {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (i j : ι) : mvnCalvoOllerEmbed μ S (Sum.inl i) (Sum.inl j) = S i j + mvnOuter μ μ i j := by
  rfl

@[simp, grind =]
theorem mvnCalvoOllerEmbed_inl_inr {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (i : ι) : mvnCalvoOllerEmbed μ S (Sum.inl i) (Sum.inr ()) = μ i := by rfl

@[simp, grind =]
theorem mvnCalvoOllerEmbed_inr_inl {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (j : ι) : mvnCalvoOllerEmbed μ S (Sum.inr ()) (Sum.inl j) = μ j := by rfl

@[simp, grind =]
theorem mvnCalvoOllerEmbed_inr_inr {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mvnCalvoOllerEmbed μ S (Sum.inr ()) (Sum.inr ()) = 1 := by rfl

@[simp, grind =]
theorem mvnCalvoOllerEmbed_submatrix_inl {ι : Type*} (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (mvnCalvoOllerEmbed μ S).submatrix Sum.inl Sum.inl = S + mvnOuter μ μ := by ext i j; rfl

@[simp, grind =]
theorem mvnCalvoOllerEmbed_zero_one {ι : Type*} [DecidableEq ι] :
    mvnCalvoOllerEmbed (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) = 1 := by
  ext r c; rcases r with i | ⟨⟨⟩⟩ <;> rcases c with j | ⟨⟨⟩⟩ <;> simp [Matrix.one_apply]

/-- When `S` is symmetric, `mvnCalvoOllerEmbed μ S` is symmetric. -/
theorem isSymm_mvnCalvoOllerEmbed {ι : Type*} (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) : (mvnCalvoOllerEmbed μ S).IsSymm := by
  ext r c; rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩
  · simp [hS.apply i j, mul_comm]
  all_goals rfl

/-- Over `ℝ`, when `S` is symmetric, `mvnCalvoOllerEmbed μ S` is Hermitian. -/
theorem isHermitian_mvnCalvoOllerEmbed {ι : Type*} (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) : (mvnCalvoOllerEmbed μ S).IsHermitian :=
  (isSymm_iff_isHermitian_real _).mp (isSymm_mvnCalvoOllerEmbed μ hS)

/-- When `S` is positive definite, `mvnCalvoOllerEmbed μ S` is positive definite. -/
theorem posDef_mvnCalvoOllerEmbed {ι : Type*} [Finite ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (mvnCalvoOllerEmbed μ S).PosDef := by
  let _ := Fintype.ofFinite ι; classical
  have hSsymm : S.IsSymm := (isSymm_iff_isHermitian_real S).mpr hS.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_mvnCalvoOllerEmbed μ hSsymm) ?_
  intro z hz; rw [star_trivial]
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ z (Sum.inl i)); let a : ℝ := z (Sum.inr ())
  have hquad : z ⬝ᵥ ((mvnCalvoOllerEmbed μ S) *ᵥ z) =
      u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) + (⟪u, μ⟫ + a) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      PUnit.default_eq_unit, mvnCalvoOllerEmbed_inl_inl, mvnCalvoOllerEmbed_inl_inr,
      mvnCalvoOllerEmbed_inr_inl, mvnCalvoOllerEmbed_inr_inr, mvnOuter_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsplit : ∀ i : ι,
        z (Sum.inl i) * ((∑ j : ι, (S i j + μ i * μ j) * z (Sum.inl j)) + μ i * a) =
        u.ofLp i * (∑ j : ι, S i j * u.ofLp j) +
          (μ i * u.ofLp i) * (∑ j : ι, μ j * u.ofLp j) + a * (μ i * u.ofLp i) := fun i ↦ by
      have hs : (∑ j : ι, (S i j + μ i * μ j) * z (Sum.inl j)) =
          (∑ j : ι, S i j * u.ofLp j) + μ i * (∑ j : ι, μ j * u.ofLp j) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rfl
      rw [hs]; change u.ofLp i * _ = _; ring
    have h1 : (∑ i : ι, z (Sum.inl i) *
          ((∑ j : ι, (S i j + μ i * μ j) * z (Sum.inl j)) + μ i * a)) =
        (∑ i : ι, u.ofLp i * ∑ j : ι, S i j * u.ofLp j) +
          (∑ i : ι, μ i * u.ofLp i) ^ 2 + a * (∑ i : ι, μ i * u.ofLp i) := by
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    change (∑ i : ι, z (Sum.inl i) *
          ((∑ j : ι, (S i j + μ i * μ j) * z (Sum.inl j)) + μ i * a)) +
        a * ((∑ j : ι, μ j * u.ofLp j) + 1 * a) = _
    rw [h1]; ring
  rw [hquad]
  by_cases hu : u.ofLp = 0
  · have ha : a ≠ 0 := fun ha0 ↦ hz <| by
      ext r; rcases r with i | ⟨⟩; exacts [congrFun hu i, ha0]
    have hu0 : u = 0 := by ext i; exact congrFun hu i
    rw [hu, Matrix.mulVec_zero, dotProduct_zero, hu0, inner_zero_left, zero_add, zero_add]
    exact sq_pos_of_ne_zero ha
  · exact add_pos_of_pos_of_nonneg (hS.dotProduct_mulVec_pos hu) (sq_nonneg _)

/-- The ambient SPD geodesic `p(t) = P ^ t` connecting `I` (`t = 0`) to
`P = mvnCalvoOllerEmbed μ_t S_t` (`t = 1`) in the Calvo–Oller SPD cone. -/
def mvnAmbientSPDGeodesic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) (t : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  (mvnCalvoOllerEmbed μ_t S_t) ^ t

/-- Defining formula for `mvnAmbientSPDGeodesic`. -/
theorem mvnAmbientSPDGeodesic_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) (t : ℝ) :
    mvnAmbientSPDGeodesic μ_t S_t t = (mvnCalvoOllerEmbed μ_t S_t) ^ t := by rfl

/-- Matrix-exponential representation `mvnAmbientSPDGeodesic μ_t S_t t = exp(t • log P)` when
`S_t` is positive definite. -/
theorem mvnAmbientSPDGeodesic_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) (t : ℝ) :
    mvnAmbientSPDGeodesic μ_t S_t t =
      NormedSpace.exp (t • cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)) :=
  Matrix.PosDef.rpow_eq_exp_smul_cfc_log (posDef_mvnCalvoOllerEmbed μ_t hS_t) t

/-- At `t = 0`, `mvnAmbientSPDGeodesic μ_t S_t 0 = 1` for positive-definite `S_t`. -/
theorem mvnAmbientSPDGeodesic_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    mvnAmbientSPDGeodesic μ_t S_t 0 = 1 := by
  rw [mvnAmbientSPDGeodesic_eq_exp hS_t, zero_smul, NormedSpace.exp_zero]

/-- At `t = 1`, `mvnAmbientSPDGeodesic μ_t S_t 1 = mvnCalvoOllerEmbed μ_t S_t` for
positive-definite `S_t`. -/
theorem mvnAmbientSPDGeodesic_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    mvnAmbientSPDGeodesic μ_t S_t 1 = mvnCalvoOllerEmbed μ_t S_t := by
  rw [mvnAmbientSPDGeodesic_eq_exp hS_t, one_smul,
    (posDef_mvnCalvoOllerEmbed μ_t hS_t).exp_cfc_log]

/-- Along `mvnAmbientSPDGeodesic μ_t S_t t`, the ambient matrix remains positive definite for all
`t : ℝ`. -/
theorem posDef_mvnAmbientSPDGeodesic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) (t : ℝ) :
    (mvnAmbientSPDGeodesic μ_t S_t t).PosDef := by
  rw [mvnAmbientSPDGeodesic_eq_exp hS_t]
  have hL : (cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)).IsHermitian :=
    isHermitian_cfc_real Real.log
  have htL : (t • cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hL.eq]
  exact htL.posDef_exp

/-- Along `mvnAmbientSPDGeodesic μ_t S_t t`, the ambient matrix is symmetric for all `t : ℝ`. -/
theorem isSymm_mvnAmbientSPDGeodesic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) (t : ℝ) :
    (mvnAmbientSPDGeodesic μ_t S_t t).IsSymm :=
  (isSymm_iff_isHermitian_real _).mpr (posDef_mvnAmbientSPDGeodesic hS_t μ_t t).isHermitian

/-- Initial velocity of the ambient SPD geodesic at `t = 0`:
`HasDerivAt (mvnAmbientSPDGeodesic μ_t S_t) (cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)) 0`. -/
theorem hasDerivAt_mvnAmbientSPDGeodesic_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    HasDerivAt (mvnAmbientSPDGeodesic μ_t S_t)
      (cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)) 0 := by
  let L := cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)
  rw [show mvnAmbientSPDGeodesic μ_t S_t = fun t ↦ NormedSpace.exp (t • L) from
    funext (mvnAmbientSPDGeodesic_eq_exp hS_t μ_t)]
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  simpa [L, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using
    hasDerivAt_matrix_exp_smul L 0 i j

/-- Departure from the embedded MVN submanifold: whenever `μ_t ≠ 0`, the ambient SPD geodesic
from `(0, I)` to `(μ_t, I)` leaves the `p_β = 1` submanifold at `t = 1 / 2`. -/
theorem mvnAmbientSPDGeodesic_half_inr_inr_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ_t : EuclideanSpace ℝ ι} (hμ : μ_t ≠ 0) :
    mvnAmbientSPDGeodesic μ_t (1 : Matrix ι ι ℝ) (1 / 2 : ℝ) (Sum.inr ()) (Sum.inr ()) ≠ 1 := by
  intro h1
  set P := mvnCalvoOllerEmbed μ_t (1 : Matrix ι ι ℝ)
  set Q := mvnAmbientSPDGeodesic μ_t (1 : Matrix ι ι ℝ) (1 / 2 : ℝ)
  have hQ_sq : Q * Q = P := by
    have hP : P.PosDef := posDef_mvnCalvoOllerEmbed μ_t Matrix.PosDef.one
    rw [show Q = NormedSpace.exp ((1 / 2 : ℝ) • cfc Real.log P) from
      mvnAmbientSPDGeodesic_eq_exp Matrix.PosDef.one μ_t (1 / 2 : ℝ),
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num [hP.exp_cfc_log]
  have hQ_symm : Q.IsSymm := isSymm_mvnAmbientSPDGeodesic Matrix.PosDef.one μ_t (1 / 2 : ℝ)
  have hdiag :
      (∑ i : ι, Q (Sum.inl i) (Sum.inr ()) ^ 2) + Q (Sum.inr ()) (Sum.inr ()) ^ 2 = 1 := by
    have h := congrFun (congrFun hQ_sq (Sum.inr ())) (Sum.inr ())
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      PUnit.default_eq_unit] at h
    have hrow : ∀ i : ι, Q (Sum.inr ()) (Sum.inl i) = Q (Sum.inl i) (Sum.inr ()) :=
      fun i ↦ hQ_symm.apply _ _
    simpa only [P, mvnCalvoOllerEmbed_inr_inr, hrow, ← sq] using h
  rw [h1, one_pow] at hdiag
  have hsum0 : (∑ i : ι, Q (Sum.inl i) (Sum.inr ()) ^ 2) = 0 := by linarith
  have hcol_zero : ∀ i : ι, Q (Sum.inl i) (Sum.inr ()) = 0 := fun i ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum0 i (Finset.mem_univ i))
  apply hμ; ext i
  have hi := congrFun (congrFun hQ_sq (Sum.inl i)) (Sum.inr ())
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, hcol_zero, mul_zero,
    Finset.sum_const_zero, zero_mul, add_zero] at hi
  exact hi.symm

/-- Concrete bivariate (`Fin 2`) witness that `mvnAmbientSPDGeodesic` departs from the `p_β = 1`
MVN submanifold at `t = 1 / 2`. -/
theorem exists_bivariate_ambientSPDGeodesic_departure :
    ∃ μ_t : EuclideanSpace ℝ (Fin 2), μ_t ≠ 0 ∧
      mvnAmbientSPDGeodesic μ_t (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2 : ℝ)
        (Sum.inr ()) (Sum.inr ()) ≠ 1 := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hne : μ₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [μ₀] at h0
  exact ⟨μ₀, hne, mvnAmbientSPDGeodesic_half_inr_inr_ne_one hne⟩

/-- The Calvo–Oller submersion projection from `(d + 1) × (d + 1)` matrices onto MVN parameters
`(p_β⁻¹ p_μ, p_Σ - p_β⁻¹ p_μ p_μᵀ)` via the Schur complement of the bottom-right entry `p_β`. -/
def mvnCalvoOllerProject {ι : Type*} (P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let pβ : ℝ := P (Sum.inr ()) (Sum.inr ())
  let pμ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ P (Sum.inl i) (Sum.inr ()))
  let pS : Matrix ι ι ℝ := P.submatrix Sum.inl Sum.inl
  (pβ⁻¹ • pμ, pS - pβ⁻¹ • mvnOuter pμ pμ)

/-- Defining formula for `mvnCalvoOllerProject`. -/
theorem mvnCalvoOllerProject_def {ι : Type*} (P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    mvnCalvoOllerProject P =
      (let pβ : ℝ := P (Sum.inr ()) (Sum.inr ())
       let pμ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ P (Sum.inl i) (Sum.inr ()))
       let pS : Matrix ι ι ℝ := P.submatrix Sum.inl Sum.inl
       (pβ⁻¹ • pμ, pS - pβ⁻¹ • mvnOuter pμ pμ)) := by rfl

@[simp, grind =]
theorem mvnCalvoOllerProject_fst {ι : Type*} (P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    (mvnCalvoOllerProject P).1 =
      (P (Sum.inr ()) (Sum.inr ()))⁻¹ •
        WithLp.toLp 2 (fun i ↦ P (Sum.inl i) (Sum.inr ())) := by rfl

@[simp, grind =]
theorem mvnCalvoOllerProject_snd {ι : Type*} (P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    (mvnCalvoOllerProject P).2 =
      P.submatrix Sum.inl Sum.inl -
        (P (Sum.inr ()) (Sum.inr ()))⁻¹ •
          mvnOuter (WithLp.toLp 2 (fun i ↦ P (Sum.inl i) (Sum.inr ())))
            (WithLp.toLp 2 (fun i ↦ P (Sum.inl i) (Sum.inr ()))) := by rfl

/-- Left-inverse property `mvnCalvoOllerProject (mvnCalvoOllerEmbed μ S) = (μ, S)`. -/
@[simp, grind =]
theorem mvnCalvoOllerProject_mvnCalvoOllerEmbed {ι : Type*}
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    mvnCalvoOllerProject (mvnCalvoOllerEmbed μ S) = (μ, S) := by
  have hpμ : WithLp.toLp 2 (fun i ↦ mvnCalvoOllerEmbed μ S (Sum.inl i) (Sum.inr ())) = μ := by
    ext i; rfl
  refine Prod.ext ?_ ?_
  · rw [mvnCalvoOllerProject_fst, mvnCalvoOllerEmbed_inr_inr, hpμ, inv_one, one_smul]
  · rw [mvnCalvoOllerProject_snd, mvnCalvoOllerEmbed_inr_inr, mvnCalvoOllerEmbed_submatrix_inl,
      hpμ, inv_one, one_smul, add_sub_cancel_right]

/-- Positivity of the bottom-right scalar entry `P (Sum.inr ()) (Sum.inr ())` for any
positive-definite block matrix `P`. -/
theorem pos_inr_inr_of_posDef {ι : Type*} {P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hP : P.PosDef) :
    0 < P (Sum.inr ()) (Sum.inr ()) :=
  hP.diag_pos

/-- Symmetry of the Schur-complement covariance `(mvnCalvoOllerProject P).2` when `P` is
symmetric. -/
theorem isSymm_mvnCalvoOllerProject_snd {ι : Type*} {P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ}
    (hP : P.IsSymm) : (mvnCalvoOllerProject P).2.IsSymm := by
  rw [mvnCalvoOllerProject_snd]
  exact (hP.submatrix Sum.inl).sub ((isSymm_mvnOuter_self _).smul _)

/-- Schur-complement positive definiteness: for any positive-definite `P`, the projected
covariance `(mvnCalvoOllerProject P).2` is positive definite. -/
theorem posDef_mvnCalvoOllerProject_snd {ι : Type*} [Finite ι]
    {P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hP : P.PosDef) :
    (mvnCalvoOllerProject P).2.PosDef := by
  let _ := Fintype.ofFinite ι; classical
  have hPsymm : P.IsSymm := (isSymm_iff_isHermitian_real P).mpr hP.isHermitian
  have hsymm : (mvnCalvoOllerProject P).2.IsHermitian :=
    (isSymm_iff_isHermitian_real _).mp (isSymm_mvnCalvoOllerProject_snd hPsymm)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm ?_
  intro u hu; rw [star_trivial]
  set pβ : ℝ := P (Sum.inr ()) (Sum.inr ())
  have hpβ : 0 < pβ := pos_inr_inr_of_posDef hP
  set pμ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ P (Sum.inl i) (Sum.inr ()))
  set pS : Matrix ι ι ℝ := P.submatrix Sum.inl Sum.inl
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let c : ℝ := -(⟪uE, pμ⟫ / pβ)
  let z : ι ⊕ Unit → ℝ := Sum.elim u (fun _ ↦ c)
  have hz : z ≠ 0 := fun hz0 ↦ hu <| by ext i; exact congrFun hz0 (Sum.inl i)
  have hpos := hP.dotProduct_mulVec_pos hz
  rw [star_trivial] at hpos
  have hquad_z : z ⬝ᵥ (P *ᵥ z) = u ⬝ᵥ (pS *ᵥ u) + 2 * c * ⟪uE, pμ⟫ + c ^ 2 * pβ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      PUnit.default_eq_unit, z, Sum.elim_inl, Sum.elim_inr, pS, Matrix.submatrix_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hterm (i : ι) :
        u i * ((∑ j : ι, P (Sum.inl i) (Sum.inl j) * u j) + P (Sum.inl i) (Sum.inr ()) * c) =
        u i * (∑ j : ι, P (Sum.inl i) (Sum.inl j) * u j) +
          c * (P (Sum.inl i) (Sum.inr ()) * u i) := by ring
    have h1 : (∑ i : ι, u i * ((∑ j : ι, P (Sum.inl i) (Sum.inl j) * u j) +
          P (Sum.inl i) (Sum.inr ()) * c)) =
        (∑ i : ι, u i * ∑ j : ι, P (Sum.inl i) (Sum.inl j) * u j) +
          c * ∑ i : ι, P (Sum.inl i) (Sum.inr ()) * u i := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : c * ((∑ j, P (Sum.inr ()) (Sum.inl j) * u j) + P (Sum.inr ()) (Sum.inr ()) * c) =
        c * (∑ j : ι, P (Sum.inl j) (Sum.inr ()) * u j) + c ^ 2 * pβ := by
      simp_rw [← hPsymm.apply (Sum.inl _) (Sum.inr ())]; dsimp only [pβ]; ring
    rw [h1, h2]
    change (∑ i, u i * ∑ j, P (Sum.inl i) (Sum.inl j) * u j) + c * ∑ i, pμ.ofLp i * uE.ofLp i +
        (c * ∑ j, pμ.ofLp j * uE.ofLp j + c ^ 2 * pβ) = _
    ring
  have hquad_u : u ⬝ᵥ ((mvnCalvoOllerProject P).2 *ᵥ u) =
      u ⬝ᵥ (pS *ᵥ u) - pβ⁻¹ * ⟪uE, pμ⟫ ^ 2 := by
    rw [mvnCalvoOllerProject_snd]
    change u ⬝ᵥ ((pS - pβ⁻¹ • mvnOuter pμ pμ) *ᵥ u) = _
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct, Matrix.mulVec, mvnOuter_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, sq]
    have hrow (i : ι) : u i * (∑ j : ι, pμ.ofLp i * pμ.ofLp j * u j) =
        (pμ.ofLp i * u i) * (∑ j : ι, pμ.ofLp j * u j) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    simp_rw [hrow, ← Finset.sum_mul]; rfl
  have hid : u ⬝ᵥ (pS *ᵥ u) + 2 * c * ⟪uE, pμ⟫ + c ^ 2 * pβ =
      u ⬝ᵥ (pS *ᵥ u) - pβ⁻¹ * ⟪uE, pμ⟫ ^ 2 := by dsimp only [c]; field_simp [hpβ.ne']; ring
  linarith

/-- The Calvo–Oller projected path `mvnProjectionPath μ_t S_t t` in MVN space obtained by
projecting `mvnAmbientSPDGeodesic μ_t S_t t` back onto the MVN submanifold. -/
def mvnProjectionPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) (t : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnCalvoOllerProject (mvnAmbientSPDGeodesic μ_t S_t t)

/-- Defining formula for `mvnProjectionPath`. -/
theorem mvnProjectionPath_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) (t : ℝ) :
    mvnProjectionPath μ_t S_t t = mvnCalvoOllerProject (mvnAmbientSPDGeodesic μ_t S_t t) := by rfl

/-- At `t = 0`, `mvnProjectionPath μ_t S_t 0 = (0, 1)` for positive-definite `S_t`. -/
theorem mvnProjectionPath_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    mvnProjectionPath μ_t S_t 0 = (0, 1) := by
  rw [mvnProjectionPath_def, mvnAmbientSPDGeodesic_zero hS_t, ← mvnCalvoOllerEmbed_zero_one,
    mvnCalvoOllerProject_mvnCalvoOllerEmbed]

/-- At `t = 1`, `mvnProjectionPath μ_t S_t 1 = (μ_t, S_t)` for positive-definite `S_t`. -/
theorem mvnProjectionPath_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    mvnProjectionPath μ_t S_t 1 = (μ_t, S_t) := by
  rw [mvnProjectionPath_def, mvnAmbientSPDGeodesic_one hS_t,
    mvnCalvoOllerProject_mvnCalvoOllerEmbed]

/-- Along `mvnProjectionPath μ_t S_t t`, the covariance matrix remains positive definite for all
`t : ℝ`. -/
theorem posDef_mvnProjectionPath_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) (t : ℝ) :
    (mvnProjectionPath μ_t S_t t).2.PosDef :=
  posDef_mvnCalvoOllerProject_snd (posDef_mvnAmbientSPDGeodesic hS_t μ_t t)

/-- The projection-based initial velocity approximation `(x, B)` read from the `(inl, inr ())`
and `(inl, inl)` blocks of `cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)`. -/
def mvnProjectionApproxVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let L := cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)
  (WithLp.toLp 2 (fun i ↦ L (Sum.inl i) (Sum.inr ())), L.submatrix Sum.inl Sum.inl)

/-- Defining formula for `mvnProjectionApproxVelocity`. -/
theorem mvnProjectionApproxVelocity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    mvnProjectionApproxVelocity μ_t S_t =
      (let L := cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)
       (WithLp.toLp 2 (fun i ↦ L (Sum.inl i) (Sum.inr ())),
         L.submatrix Sum.inl Sum.inl)) := by rfl

@[simp, grind =]
theorem mvnProjectionApproxVelocity_fst_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) (i : ι) :
    (mvnProjectionApproxVelocity μ_t S_t).1 i =
      cfc Real.log (mvnCalvoOllerEmbed μ_t S_t) (Sum.inl i) (Sum.inr ()) := by rfl

@[simp, grind =]
theorem mvnProjectionApproxVelocity_snd_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) (i j : ι) :
    (mvnProjectionApproxVelocity μ_t S_t).2 i j =
      cfc Real.log (mvnCalvoOllerEmbed μ_t S_t) (Sum.inl i) (Sum.inl j) := by rfl

/-- Submatrix expression for `(mvnProjectionApproxVelocity μ_t S_t).2`. -/
theorem mvnProjectionApproxVelocity_snd_eq_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnProjectionApproxVelocity μ_t S_t).2 =
      (cfc Real.log (mvnCalvoOllerEmbed μ_t S_t)).submatrix Sum.inl Sum.inl := by rfl

/-- Time derivative of the Calvo–Oller embedding along any differentiable curve `(μ, S)`. -/
theorem hasDerivAt_mvnCalvoOllerEmbed {ι : Type*} [Finite ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    {μ' : EuclideanSpace ℝ ι} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hμ : HasDerivAt μ μ' t) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun s ↦ mvnCalvoOllerEmbed (μ s) (S s))
      (Matrix.of fun r c ↦
        match r, c with
        | Sum.inl i, Sum.inl j => (S' + mvnOuter μ' (μ t) + mvnOuter (μ t) μ') i j
        | Sum.inl i, Sum.inr () => μ' i
        | Sum.inr (), Sum.inl j => μ' j
        | Sum.inr (), Sum.inr () => 0) t := by
  let _ := Fintype.ofFinite ι
  rw [hasDerivAt_euclidean_iff] at hμ
  rw [hasDerivAt_matrix_iff] at hS ⊢
  intro r c; rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩
  · have hmul := (hS i j).fun_add ((hμ i).fun_mul (hμ j))
    have hf : (fun s ↦ S s i j + μ s i * μ s j) =
        (fun s ↦ mvnCalvoOllerEmbed (μ s) (S s) (Sum.inl i) (Sum.inl j)) := by
      ext s; simp [mvnOuter_apply]
    have hd : S' i j + (μ' i * μ t j + μ t i * μ' j) =
        Matrix.of (fun r c ↦ match r, c with
          | Sum.inl i, Sum.inl j => (S' + mvnOuter μ' (μ t) + mvnOuter (μ t) μ') i j
          | Sum.inl i, Sum.inr () => μ' i | Sum.inr (), Sum.inl j => μ' j
          | Sum.inr (), Sum.inr () => 0) (Sum.inl i) (Sum.inl j) := by
      change _ = (S' + mvnOuter μ' (μ t) + mvnOuter (μ t) μ') i j
      simp only [Matrix.add_apply, mvnOuter_apply]; ring
    exact hf ▸ hd ▸ hmul
  · exact hμ i
  · exact hμ j
  · exact hasDerivAt_const t (1 : ℝ)

/-- Time derivative at `t = 0` of the Calvo–Oller embedding of an origin curve `(μ, S)` with
`(μ 0, S 0) = (0, 1)` and initial velocity `(μ' 0, S' 0) = (x, B)`: the embedded curve starts at
`1`, and its derivative has `(inl, inl)` block `B`, `(inl, inr ())` block `x`, and `(inr (),
inr ())` entry `0`. -/
theorem hasDerivAt_mvnCalvoOllerEmbed_origin {ι : Type*} [Finite ι] [DecidableEq ι]
    [ContinuousSMul ℝ (EuclideanSpace ℝ ι)]
    {μ : ℝ → EuclideanSpace ℝ ι} {S : ℝ → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    (hμ0 : μ 0 = 0) (hS0 : S 0 = 1) (hμ : HasDerivAt μ x 0) (hS : HasDerivAt S B 0) :
    mvnCalvoOllerEmbed (μ 0) (S 0) = 1 ∧
      HasDerivAt (fun s ↦ mvnCalvoOllerEmbed (μ s) (S s))
        (Matrix.of fun r c ↦
          match r, c with
          | Sum.inl i, Sum.inl j => B i j
          | Sum.inl i, Sum.inr () => x i
          | Sum.inr (), Sum.inl j => x j
          | Sum.inr (), Sum.inr () => 0) 0 := by
  refine ⟨by rw [hμ0, hS0, mvnCalvoOllerEmbed_zero_one], ?_⟩
  have h := hasDerivAt_mvnCalvoOllerEmbed hμ hS
  have heq : (Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => (B + mvnOuter x (μ 0) + mvnOuter (μ 0) x) i j
      | Sum.inl i, Sum.inr () => x i | Sum.inr (), Sum.inl j => x j
      | Sum.inr (), Sum.inr () => (0 : ℝ)) = Matrix.of (fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => B i j | Sum.inl i, Sum.inr () => x i
      | Sum.inr (), Sum.inl j => x j | Sum.inr (), Sum.inr () => 0) := by
    ext r c; rcases r with i | ⟨⟨⟩⟩ <;> rcases c with j | ⟨⟨⟩⟩ <;> simp [hμ0]
  exact heq ▸ h

/-- The matrix velocity component `(mvnProjectionApproxVelocity μ_t S_t).2` is symmetric. -/
theorem isSymm_mvnProjectionApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnProjectionApproxVelocity μ_t S_t).2.IsSymm := by
  rw [mvnProjectionApproxVelocity_snd_eq_submatrix]
  exact (isSymm_cfc_real Real.log).submatrix Sum.inl

/-- At `(0, 1)`, `mvnProjectionApproxVelocity 0 1 = (0, 0)`. -/
@[simp, grind =]
theorem mvnProjectionApproxVelocity_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    mvnProjectionApproxVelocity (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) = (0, 0) := by
  have hlog1 : cfc Real.log (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) = 0 := by
    rw [cfc_apply_one, Real.log_one, map_zero]
  refine Prod.ext (by ext i; simp [mvnProjectionApproxVelocity_fst_apply, hlog1])
    (by ext i j; simp [mvnProjectionApproxVelocity_snd_apply, hlog1])

/-- Equal-means exactness of `mvnProjectionApproxVelocity`: for positive-definite `S_t`,
`mvnProjectionApproxVelocity 0 S_t = (0, cfc Real.log S_t)`. -/
theorem mvnProjectionApproxVelocity_zero_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnProjectionApproxVelocity (0 : EuclideanSpace ℝ ι) S_t = (0, cfc Real.log S_t) := by
  let L : Matrix ι ι ℝ := cfc Real.log S_t
  have hL : L.IsHermitian := isHermitian_cfc_real Real.log
  let M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    Matrix.of fun r c ↦ match r, c with | Sum.inl i, Sum.inl j => L i j | _, _ => 0
  have hM : M.IsHermitian := by
    rw [← isSymm_iff_isHermitian_real]
    ext r c; rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩
    · exact ((isSymm_iff_isHermitian_real L).mpr hL).apply i j
    all_goals rfl
  let f : ℝ → Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := fun s ↦
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => NormedSpace.exp (s • L) i j
      | Sum.inr (), Sum.inr () => 1 | _, _ => 0
  have hf0 : f 0 = 1 := by
    ext r c; rcases r with i | ⟨⟨⟩⟩ <;> rcases c with j | ⟨⟨⟩⟩ <;> simp [f, Matrix.one_apply]
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (M * f s) s := fun s ↦ by
    have hMf : ∀ r c, (M * f s) r c = match r, c with
        | Sum.inl i, Sum.inl j => (L * NormedSpace.exp (s • L)) i j | _, _ => 0 :=
      fun r c ↦ by
        rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩ <;>
          simp [M, f, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hasDerivAt_matrix_iff]; intro r c; rw [hMf r c]
    rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩
    · simpa [f] using hasDerivAt_matrix_exp_smul L s i j
    all_goals exact hasDerivAt_const s _
  have hExpM : NormedSpace.exp M = mvnCalvoOllerEmbed (0 : EuclideanSpace ℝ ι) S_t := by
    rw [← one_smul ℝ M, exp_smul_eq_of_hasDerivAt hf0 hf_deriv 1]
    ext r c; rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩
    · simp [f, L, hS_t.exp_cfc_log]
    all_goals rfl
  have hlog : cfc Real.log (mvnCalvoOllerEmbed (0 : EuclideanSpace ℝ ι) S_t) = M := by
    rw [← hExpM, hM.cfc_log_exp]
  refine Prod.ext ?_ ?_
  · ext i; simp [mvnProjectionApproxVelocity_fst_apply, hlog, M]
  · ext i j; simp [mvnProjectionApproxVelocity_snd_apply, hlog, M, L]

/-- Equal-means geodesic endpoint exactness: firing `mvnOriginGeodesic` at `t = 1` with
`mvnProjectionApproxVelocity 0 S_t` reaches `(0, S_t)`. -/
theorem mvnOriginGeodesic_mvnProjectionApproxVelocity_zero_mean {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnOriginGeodesic 1 (mvnProjectionApproxVelocity (0 : EuclideanSpace ℝ ι) S_t).1
      (mvnProjectionApproxVelocity (0 : EuclideanSpace ℝ ι) S_t).2 = (0, S_t) := by
  rw [mvnProjectionApproxVelocity_zero_mean hS_t, mvnOriginGeodesic_zero_mean_eq_exp,
    one_smul, hS_t.exp_cfc_log]

end CalvoOllerProjection

end Papers.arxiv_2306_01278

end
