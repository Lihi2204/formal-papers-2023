module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2304_09978.BetterResponse
public import Papers.arxiv_2304_09978.TwoByTwoEmbedding

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Barycentric $2\times 2$ Visualization, Tetrahedron Regularity, and Subgame Projections

Formalizes Sections 7.1–7.3 and the Rock-Paper-Scissors subgame observation of Section 8 of
`arXiv:2304.09978v1` (`main.tex`, lines 1421–1659):

- `\label{sec:2x2vis}`, Equation (48) (`\label{eq:tetrahedron}`, lines 1421–1460): row-major
  flattening `flatJoint2x2`, the printed matrix `printedTetrahedronMatrix` (disproving regularity),
  the repaired regular tetrahedron `tetrahedronMatrix` (edge length `1`, `T T^T = (1/2) I_3`), the
  injective barycentric simplex embedding `tetrahedronBarycentric` onto the convex hull of the
  four vertices, and `payoffCircleVec` (radius `1 / √2`, planar orthogonality, Dominant /
  Coordination / Cycle alignment, and linear payoff increase along `payoffCircleVec`).
- `\label{sec:twoplayervis}`, `\label{sec:polymatrixvis}` (lines 1509–1595, 1659):
  `globalSubgame2x2`, `localSubgame2x2`, and `localPairwiseSubgame2x2` with invariant-zero-sum and
  invariant-common-payoff quadrant theorems, pairwise mirror symmetry `θ_r ↔ θ_c`, two-team
  zero-sum local subgames, and the strict-dominance property of symmetric $2\times 2$ subgames of
  `rpsPayoff`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

open Convexity GameTheory
open Real (pi sin cos sqrt arctan2)

section BarycentricTetrahedron

/-- Flatten a $2\times 2$ joint function `(Fin 2 → Fin 2) → ℝ` in row-major order
`(AA, AB, BA, BB)`. -/
def flatJoint2x2 (f : (Fin 2 → Fin 2) → ℝ) : Fin 4 → ℝ :=
  ![f ![0, 0], f ![0, 1], f ![1, 0], f ![1, 1]]
/-- Inverse of `flatJoint2x2`, recovering `(Fin 2 → Fin 2) → ℝ` from `Fin 4 → ℝ`. -/
def unflatJoint2x2 (v : Fin 4 → ℝ) (a : Fin 2 → Fin 2) : ℝ :=
  if a 0 = 0 then (if a 1 = 0 then v 0 else v 1) else (if a 1 = 0 then v 2 else v 3)
@[simp] theorem unflatJoint2x2_flatJoint2x2 (f : (Fin 2 → Fin 2) → ℝ) :
    unflatJoint2x2 (flatJoint2x2 f) = f := by
  ext a; have ha : ![a 0, a 1] = a := by ext i; fin_cases i <;> rfl
  rw [← ha]; generalize a 0 = i, a 1 = j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem flatJoint2x2_unflatJoint2x2 (v : Fin 4 → ℝ) :
    flatJoint2x2 (unflatJoint2x2 v) = v := by ext k; fin_cases k <;> rfl
/-- Linear isomorphism identifying `(Fin 2 → Fin 2) → ℝ` with `Fin 4 → ℝ` via `flatJoint2x2`. -/
def flatJoint2x2LinearEquiv : ((Fin 2 → Fin 2) → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := flatJoint2x2
  invFun := unflatJoint2x2
  left_inv := unflatJoint2x2_flatJoint2x2
  right_inv := flatJoint2x2_unflatJoint2x2
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
@[simp] theorem flatJoint2x2LinearEquiv_apply (f : (Fin 2 → Fin 2) → ℝ) :
    flatJoint2x2LinearEquiv f = flatJoint2x2 f := rfl
@[simp] theorem flatJoint2x2LinearEquiv_symm_apply (v : Fin 4 → ℝ) :
    flatJoint2x2LinearEquiv.symm v = unflatJoint2x2 v := rfl
private theorem sum_fin4_eq (v : Fin 4 → ℝ) : ∑ k : Fin 4, v k = v 0 + v 1 + v 2 + v 3 := by
  simp [Fin.sum_univ_four]
private theorem sum_joint2x2 (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a : Fin 2 → Fin 2, f a = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]; ring
theorem sum_flatJoint2x2 (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ k : Fin 4, flatJoint2x2 f k = ∑ a : Fin 2 → Fin 2, f a := by
  rw [sum_fin4_eq, sum_joint2x2]; rfl
theorem sum_mul_flatJoint2x2 (f g : (Fin 2 → Fin 2) → ℝ) :
    ∑ k : Fin 4, flatJoint2x2 f k * flatJoint2x2 g k = ∑ a : Fin 2 → Fin 2, f a * g a := by
  rw [sum_fin4_eq, sum_joint2x2]; rfl

/-- Column `k` of a $3\times 4$ matrix viewed in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def tetCol (M : Matrix (Fin 3) (Fin 4) ℝ) (k : Fin 4) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ M i k)
private theorem dist_sq_tetCol (M : Matrix (Fin 3) (Fin 4) ℝ) (j k : Fin 4) :
    dist (tetCol M j) (tetCol M k) ^ 2 = ∑ i : Fin 3, (M i j - M i k) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [tetCol, sq_abs]

/-- Literal printed matrix from Equation (48) (`\label{eq:tetrahedron}`, line 1428), with entry
`(1, 2)` printed as `√3 / 6`. -/
noncomputable def printedTetrahedronMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of
    ![![-(1 / 2), 1 / 2, 0, 0],
      ![-(sqrt 3 / 6), -(sqrt 3 / 6), sqrt 3 / 6, 0],
      ![-(sqrt 6 / 12), -(sqrt 6 / 12), -(sqrt 6 / 12), sqrt 6 / 4]]
/-- Columns `0` and `1` of `printedTetrahedronMatrix` lie at distance `1`. -/
theorem dist_printedTetrahedronMatrix_zero_one :
    dist (tetCol printedTetrahedronMatrix 0) (tetCol printedTetrahedronMatrix 1) = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, dist_sq_tetCol, Fin.sum_univ_three]
  simp [printedTetrahedronMatrix]; norm_num
/-- Squared distance between columns `0` and `2` of `printedTetrahedronMatrix` is `7 / 12`. -/
theorem dist_sq_printedTetrahedronMatrix_zero_two :
    dist (tetCol printedTetrahedronMatrix 0) (tetCol printedTetrahedronMatrix 2) ^ 2 = 7 / 12 := by
  have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_tetCol, Fin.sum_univ_three]; simp [printedTetrahedronMatrix]
  nlinarith [sq_nonneg (sqrt 3), sq_nonneg (sqrt 6)]
/-- The literal printed matrix in Equation (48) is not a regular tetrahedron. -/
theorem not_regular_printedTetrahedronMatrix :
    dist (tetCol printedTetrahedronMatrix 0) (tetCol printedTetrahedronMatrix 1) ≠
      dist (tetCol printedTetrahedronMatrix 0) (tetCol printedTetrahedronMatrix 2) := by
  intro heq; have hsq := congr_arg (· ^ 2) heq
  rw [dist_printedTetrahedronMatrix_zero_one, dist_sq_printedTetrahedronMatrix_zero_two] at hsq
  norm_num at hsq

/-- Repaired $3\times 4$ barycentric-to-Cartesian matrix of a centered unit-edge regular
tetrahedron (`(1, 2)` entry corrected to `√3 / 3`). -/
noncomputable def tetrahedronMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of
    ![![-(1 / 2), 1 / 2, 0, 0],
      ![-(sqrt 3 / 6), -(sqrt 3 / 6), sqrt 3 / 3, 0],
      ![-(sqrt 6 / 12), -(sqrt 6 / 12), -(sqrt 6 / 12), sqrt 6 / 4]]
/-- The four vertices of `tetrahedronMatrix` are centered at the origin. -/
theorem sum_tetCol_tetrahedronMatrix : ∑ k : Fin 4, tetCol tetrahedronMatrix k = 0 := by
  ext i; fin_cases i <;> simp [tetCol, tetrahedronMatrix, Fin.sum_univ_four] <;> ring
/-- Every pair of distinct vertices of `tetrahedronMatrix` has Euclidean distance `1`. -/
theorem dist_tetCol_tetrahedronMatrix (j k : Fin 4) (hjk : j ≠ k) :
    dist (tetCol tetrahedronMatrix j) (tetCol tetrahedronMatrix k) = 1 := by
  have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, dist_sq_tetCol, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | (simp [tetrahedronMatrix]; norm_num; done)
    | (simp [tetrahedronMatrix]; ring_nf; linarith [h3, h6])
/-- Rows of `tetrahedronMatrix` are mutually orthogonal with squared norm `1 / 2`. -/
theorem tetrahedronMatrix_mul_transpose :
    tetrahedronMatrix * tetrahedronMatrix.transpose =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [tetrahedronMatrix] <;> nlinarith [sq_nonneg (sqrt 3), sq_nonneg (sqrt 6)]
private theorem tetrahedronMatrix_transpose_mul_apply (j k : Fin 4) :
    (tetrahedronMatrix.transpose * tetrahedronMatrix) j k =
      (if j = k then (1 / 2 : ℝ) else 0) - 1 / 8 := by
  have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;>
    simp [tetrahedronMatrix] <;> nlinarith [sq_nonneg (sqrt 3), sq_nonneg (sqrt 6)]
private theorem inner_tetrahedronMatrix_mulVec (u v : Fin 4 → ℝ) :
    inner ℝ (WithLp.toLp 2 (tetrahedronMatrix.mulVec u))
        (WithLp.toLp 2 (tetrahedronMatrix.mulVec v)) =
      (1 / 2 : ℝ) * (∑ k : Fin 4, u k * v k) -
        (1 / 8 : ℝ) * (∑ k : Fin 4, u k) * (∑ k : Fin 4, v k) := by
  rw [PiLp.inner_apply]
  have h1 (w : Fin 4 → ℝ) (i : Fin 3) :
      (WithLp.toLp 2 (tetrahedronMatrix.mulVec w)).ofLp i =
        ∑ j : Fin 4, tetrahedronMatrix i j * w j := rfl
  have hlhs : (∑ i : Fin 3, inner ℝ
        ((WithLp.toLp 2 (tetrahedronMatrix.mulVec u)).ofLp i)
        ((WithLp.toLp 2 (tetrahedronMatrix.mulVec v)).ofLp i)) =
      ∑ j : Fin 4, ∑ k : Fin 4,
        u j * v k * (tetrahedronMatrix.transpose * tetrahedronMatrix) j k := by
    calc (∑ i : Fin 3, inner ℝ
          ((WithLp.toLp 2 (tetrahedronMatrix.mulVec u)).ofLp i)
          ((WithLp.toLp 2 (tetrahedronMatrix.mulVec v)).ofLp i))
        = ∑ i : Fin 3, ∑ j : Fin 4, ∑ k : Fin 4,
            (tetrahedronMatrix i k * v k) * (tetrahedronMatrix i j * u j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h1 u i, h1 v i]
          change (∑ k, tetrahedronMatrix i k * v k) * (∑ j, tetrahedronMatrix i j * u j) = _
          rw [Finset.mul_sum]; simp_rw [Finset.sum_mul]
      _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 3,
            u j * v k * (tetrahedronMatrix i j * tetrahedronMatrix i k) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin 4, ∑ k : Fin 4,
            u j * v k * (tetrahedronMatrix.transpose * tetrahedronMatrix) j k := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hlhs]; simp_rw [tetrahedronMatrix_transpose_mul_apply, mul_sub, mul_ite, mul_zero]
  simp_rw [Finset.sum_sub_distrib]
  have hdiag : (∑ j : Fin 4, ∑ k : Fin 4, if j = k then u j * v k * (1 / 2 : ℝ) else 0) =
      (1 / 2 : ℝ) * (∑ k : Fin 4, u k * v k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hne ↦ ite_eq_right hne.symm)
      fun h ↦ absurd (Finset.mem_univ j) h, ite_eq_left rfl]; ring
  have hoff : (∑ j : Fin 4, ∑ k : Fin 4, u j * v k * (1 / 8 : ℝ)) =
      (1 / 8 : ℝ) * (∑ k : Fin 4, u k) * (∑ k : Fin 4, v k) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [hdiag, hoff]

/-- Barycentric embedding of a $2\times 2$ joint distribution `σ` into `ℝ³`. -/
noncomputable def tetrahedronBarycentric (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (tetrahedronMatrix.mulVec (flatJoint2x2 σ.weights))
theorem tetrahedronBarycentric_eq_sum (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    tetrahedronBarycentric σ =
      ∑ k : Fin 4, flatJoint2x2 σ.weights k • tetCol tetrahedronMatrix k := by
  ext i
  simp only [tetrahedronBarycentric, tetCol, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
@[simp] theorem tetrahedronBarycentric_single_00 :
    tetrahedronBarycentric (StdSimplex.single ![0, 0]) = tetCol tetrahedronMatrix 0 := by
  ext i; simp [tetrahedronBarycentric, Matrix.mulVec, dotProduct, flatJoint2x2, tetCol,
    Fin.sum_univ_four]
@[simp] theorem tetrahedronBarycentric_single_01 :
    tetrahedronBarycentric (StdSimplex.single ![0, 1]) = tetCol tetrahedronMatrix 1 := by
  ext i; simp [tetrahedronBarycentric, Matrix.mulVec, dotProduct, flatJoint2x2, tetCol,
    Fin.sum_univ_four]
@[simp] theorem tetrahedronBarycentric_single_10 :
    tetrahedronBarycentric (StdSimplex.single ![1, 0]) = tetCol tetrahedronMatrix 2 := by
  ext i; simp [tetrahedronBarycentric, Matrix.mulVec, dotProduct, flatJoint2x2, tetCol,
    Fin.sum_univ_four]
@[simp] theorem tetrahedronBarycentric_single_11 :
    tetrahedronBarycentric (StdSimplex.single ![1, 1]) = tetCol tetrahedronMatrix 3 := by
  ext i; simp [tetrahedronBarycentric, Matrix.mulVec, dotProduct, flatJoint2x2, tetCol,
    Fin.sum_univ_four]
/-- The barycentric mapping `tetrahedronBarycentric` is injective on `StdSimplex`. -/
theorem tetrahedronBarycentric_injective : Function.Injective tetrahedronBarycentric := by
  intro σ₁ σ₂ heq
  let d : Fin 4 → ℝ := flatJoint2x2 σ₁.weights - flatJoint2x2 σ₂.weights
  have hsum : ∑ k : Fin 4, d k = 0 := by
    simp [d, Pi.sub_def, Finset.sum_sub_distrib, sum_flatJoint2x2, σ₁.total_of_fintype,
      σ₂.total_of_fintype]
  have hmul : tetrahedronMatrix.mulVec d = 0 := by
    ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp i) heq
    simp only [tetrahedronBarycentric, WithLp.ofLp_toLp] at hi
    have hlin : tetrahedronMatrix.mulVec d =
        tetrahedronMatrix.mulVec (flatJoint2x2 σ₁.weights) -
          tetrahedronMatrix.mulVec (flatJoint2x2 σ₂.weights) := by simp [d, Matrix.mulVec_sub]
    rw [hlin]; exact sub_eq_zero.mpr hi
  have hsq : ∑ k : Fin 4, d k ^ 2 = 0 := by
    have h0 := inner_tetrahedronMatrix_mulVec d d
    rw [hmul, hsum, mul_zero, sub_zero] at h0
    have hzero : WithLp.toLp 2 (0 : Fin 3 → ℝ) = 0 := rfl
    rw [hzero, inner_zero_left] at h0
    have hsq_eq : ∑ k : Fin 4, d k * d k = ∑ k : Fin 4, d k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (sq (d k)).symm
    linarith
  have hd0 : d = 0 := funext fun k ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp this
  have hflat : flatJoint2x2 σ₁.weights = flatJoint2x2 σ₂.weights := sub_eq_zero.mp hd0
  ext a; simpa using congr_fun (congr_arg unflatJoint2x2 hflat) a
/-- Every `tetrahedronBarycentric σ` lies in the convex hull of the four tetrahedron vertices. -/
theorem tetrahedronBarycentric_mem_convexHull (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    tetrahedronBarycentric σ ∈ convexHull ℝ (Set.range (tetCol tetrahedronMatrix)) := by
  rw [tetrahedronBarycentric_eq_sum]
  exact (convex_convexHull ℝ _).sum_mem
    (fun k _ ↦ by fin_cases k <;> exact σ.weights_nonneg _)
    (by rw [sum_flatJoint2x2, σ.total_of_fintype])
    (fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩)
private theorem flatJoint2x2_add (f g : (Fin 2 → Fin 2) → ℝ) :
    flatJoint2x2 (f + g) = flatJoint2x2 f + flatJoint2x2 g := by ext k; fin_cases k <;> rfl
private theorem flatJoint2x2_smul (c : ℝ) (f : (Fin 2 → Fin 2) → ℝ) :
    flatJoint2x2 (c • f) = c • flatJoint2x2 f := by ext k; fin_cases k <;> rfl
/-- The image of `StdSimplex ℝ (Fin 2 → Fin 2)` under `tetrahedronBarycentric` equals the convex
hull of the four vertices of `tetrahedronMatrix`. -/
theorem range_tetrahedronBarycentric_eq_convexHull :
    Set.range tetrahedronBarycentric = convexHull ℝ (Set.range (tetCol tetrahedronMatrix)) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr tetrahedronBarycentric_mem_convexHull) ?_
  let L : ((Fin 2 → Fin 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun f ↦ WithLp.toLp 2 (tetrahedronMatrix.mulVec (flatJoint2x2 f))
      map_add' := fun f g ↦ by ext i; simp [flatJoint2x2_add, Matrix.mulVec_add]
      map_smul' := fun c f ↦ by ext i; simp [flatJoint2x2_smul, Matrix.mulVec_smul] }
  have himg : Set.range tetrahedronBarycentric =
      L '' (Set.range fun σ : StdSimplex ℝ (Fin 2 → Fin 2) ↦ ⇑σ.weights) := by
    ext y; simp [L, tetrahedronBarycentric]
  rw [himg]
  refine convexHull_min ?_
    ((StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 2 → Fin 2)).linear_image L)
  rintro _ ⟨k, rfl⟩; rw [← himg]
  fin_cases k
  · exact ⟨.single ![0, 0], tetrahedronBarycentric_single_00⟩
  · exact ⟨.single ![0, 1], tetrahedronBarycentric_single_01⟩
  · exact ⟨.single ![1, 0], tetrahedronBarycentric_single_10⟩
  · exact ⟨.single ![1, 1], tetrahedronBarycentric_single_11⟩

/-- Embedded $2\times 2$ payoff vector
$x(\theta_p) = T\,\boldsymbol{g}^{\mathrm{equil}}_p(\theta_p)$ in `ℝ³`. -/
noncomputable def payoffCircleVec (p : Fin 2) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (tetrahedronMatrix.mulVec (flatJoint2x2 (equil2x2 θ θ p)))
private theorem sum_equil2x2_diag (p : Fin 2) (θ : ℝ) :
    ∑ a : Fin 2 → Fin 2, equil2x2 θ θ p a = 0 := by
  simpa [equilEmbed_equil2x2] using sum_equilEmbed_eq_zero (equil2x2 θ θ) p
private theorem sum_sq_equil2x2_diag (p : Fin 2) (θ : ℝ) :
    ∑ a : Fin 2 → Fin 2, equil2x2 θ θ p a ^ 2 = 1 := by
  have h1 := frobNorm_equilEmbed_eq_one_of_nontrivial (isNontrivialPayoff_equil2x2 θ θ p)
  rw [equilEmbed_equil2x2, frobNorm_apply] at h1
  have h2 := congr_arg (· ^ 2) h1
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h2
private theorem equil2x2_zero_apply (θ : ℝ) (i j : Fin 2) :
    equil2x2 θ θ 0 ![i, j] =
      if i = 0 then (if j = 0 then sin (θ + pi / 4) / sqrt 2 else cos (θ + pi / 4) / sqrt 2)
      else (if j = 0 then -sin (θ + pi / 4) / sqrt 2 else -cos (θ + pi / 4) / sqrt 2) := by
  fin_cases i <;> fin_cases j <;> rfl
private theorem equil2x2_one_apply (θ : ℝ) (i j : Fin 2) :
    equil2x2 θ θ 1 ![i, j] =
      if i = 0 then (if j = 0 then sin (θ + pi / 4) / sqrt 2 else -sin (θ + pi / 4) / sqrt 2)
      else (if j = 0 then cos (θ + pi / 4) / sqrt 2 else -cos (θ + pi / 4) / sqrt 2) := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Every point `payoffCircleVec p θ` lies on the sphere of radius `1 / √2` centered at `0`. -/
theorem norm_payoffCircleVec (p : Fin 2) (θ : ℝ) : ‖payoffCircleVec p θ‖ = 1 / sqrt 2 := by
  have hsq : ‖payoffCircleVec p θ‖ ^ 2 = (1 / sqrt 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, payoffCircleVec, inner_tetrahedronMatrix_mulVec,
      sum_flatJoint2x2, sum_equil2x2_diag, mul_zero, sub_zero, sum_mul_flatJoint2x2]
    have h1 : ∑ a : Fin 2 → Fin 2, equil2x2 θ θ p a * equil2x2 θ θ p a = 1 := by
      simpa [sq] using sum_sq_equil2x2_diag p θ
    rw [h1, mul_one, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
/-- For player `0`, `payoffCircleVec 0 θ` is orthogonal to `T *ᵥ ![1, -1, 1, -1]`. -/
theorem inner_payoffCircleVec_plane_zero (θ : ℝ) :
    inner ℝ (payoffCircleVec 0 θ)
      (WithLp.toLp 2 (tetrahedronMatrix.mulVec ![1, -1, 1, -1])) = 0 := by
  rw [payoffCircleVec, inner_tetrahedronMatrix_mulVec, sum_flatJoint2x2, sum_equil2x2_diag,
    mul_zero, zero_mul, sub_zero, sum_fin4_eq]
  simp [flatJoint2x2, equil2x2_zero_apply]; ring
/-- For player `1`, `payoffCircleVec 1 θ` is orthogonal to `T *ᵥ ![1, 1, -1, -1]`. -/
theorem inner_payoffCircleVec_plane_one (θ : ℝ) :
    inner ℝ (payoffCircleVec 1 θ)
      (WithLp.toLp 2 (tetrahedronMatrix.mulVec ![1, 1, -1, -1])) = 0 := by
  rw [payoffCircleVec, inner_tetrahedronMatrix_mulVec, sum_flatJoint2x2, sum_equil2x2_diag,
    mul_zero, zero_mul, sub_zero, sum_fin4_eq]
  simp [flatJoint2x2, equil2x2_one_apply]; ring
/-- Dominant (`θ₁ = 0, θ₂ = 0`): the two players' payoff arrows are orthogonal in `ℝ³`. -/
theorem inner_payoffCircleVec_dominant :
    inner ℝ (payoffCircleVec 0 0) (payoffCircleVec 1 0) = 0 := by
  rw [payoffCircleVec, payoffCircleVec, inner_tetrahedronMatrix_mulVec, sum_flatJoint2x2,
    sum_equil2x2_diag, mul_zero, zero_mul, sub_zero, sum_mul_flatJoint2x2, sum_joint2x2]
  simp [equil2x2_zero_apply, equil2x2_one_apply]; ring
/-- Coordination (`θ₁ = π / 2, θ₂ = π / 2`): the two players' payoff arrows coincide in `ℝ³`. -/
theorem payoffCircleVec_coordination :
    payoffCircleVec 0 (pi / 2) = payoffCircleVec 1 (pi / 2) := by
  have heq : equil2x2 (pi / 2) (pi / 2) 0 = equil2x2 (pi / 2) (pi / 2) 1 := by
    ext a; have ha : ![a 0, a 1] = a := by ext i; fin_cases i <;> rfl
    rw [← ha]; generalize a 0 = i, a 1 = j
    fin_cases i <;> fin_cases j <;>
      simp [equil2x2_zero_apply, equil2x2_one_apply, Real.sin_add, Real.cos_add]
  simp only [payoffCircleVec, heq]
/-- Cycle (`θ₁ = π / 2, θ₂ = -(π / 2)`): the two players' payoff arrows are opposite in `ℝ³`. -/
theorem payoffCircleVec_cycle :
    payoffCircleVec 0 (pi / 2) = -payoffCircleVec 1 (-(pi / 2)) := by
  have heq : flatJoint2x2 (equil2x2 (pi / 2) (pi / 2) 0) =
      -flatJoint2x2 (equil2x2 (-(pi / 2)) (-(pi / 2)) 1) := by
    ext k; fin_cases k <;>
      simp [flatJoint2x2, equil2x2_zero_apply, equil2x2_one_apply, Real.sin_add, Real.cos_add] <;>
      ring
  ext i; simp [payoffCircleVec, heq, Matrix.mulVec_neg]
/-- Linear payoff identity: `⟪payoffCircleVec p θ, tetrahedronBarycentric σ⟫` equals half the
expected `equil2x2` payoff under `σ`. -/
theorem inner_payoffCircleVec_tetrahedronBarycentric (p : Fin 2) (θ : ℝ)
    (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    inner ℝ (payoffCircleVec p θ) (tetrahedronBarycentric σ) =
      (1 / 2 : ℝ) * ∑ a : Fin 2 → Fin 2, σ.weights a * equil2x2 θ θ p a := by
  rw [payoffCircleVec, tetrahedronBarycentric, inner_tetrahedronMatrix_mulVec, sum_flatJoint2x2,
    sum_equil2x2_diag, mul_zero, zero_mul, sub_zero, sum_mul_flatJoint2x2]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
/-- Moving between `σ₁` and `σ₂` changes `⟪payoffCircleVec p θ, tetrahedronBarycentric σ⟫` in
direct proportion (`1 / 2`) to expected embedded payoff difference. -/
theorem inner_payoffCircleVec_sub_tetrahedronBarycentric (p : Fin 2) (θ : ℝ)
    (σ₁ σ₂ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    inner ℝ (payoffCircleVec p θ) (tetrahedronBarycentric σ₂ - tetrahedronBarycentric σ₁) =
      (1 / 2 : ℝ) * ((∑ a : Fin 2 → Fin 2, σ₂.weights a * equil2x2 θ θ p a) -
        (∑ a : Fin 2 → Fin 2, σ₁.weights a * equil2x2 θ θ p a)) := by
  rw [inner_sub_right, inner_payoffCircleVec_tetrahedronBarycentric,
    inner_payoffCircleVec_tetrahedronBarycentric, mul_sub]

end BarycentricTetrahedron

section SubgameVisualization

section QuadrantInvariance

section
variable {ι : Type*} {A : ι → Type*}

/-- Positive playerwise affine transforms preserve `IsInvariantCommonPayoff`. -/
theorem isInvariantCommonPayoff_affineTransform_iff {G : ι → (∀ j, A j) → ℝ} {s : ι → ℝ}
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (hs : ∀ p, 0 < s p) :
    IsInvariantCommonPayoff (affineTransform G s b) ↔ IsInvariantCommonPayoff G := by
  constructor
  · rintro ⟨s', b', hs', hcomm⟩
    refine ⟨fun p ↦ s' p * s p, fun p r ↦ s' p * b p r + b' p r,
      fun p ↦ mul_pos (hs' p) (hs p), fun p q a ↦ ?_⟩
    simpa [affineTransform_apply, mul_add, mul_assoc, add_assoc] using hcomm p q a
  · rintro ⟨s', b', hs', hcomm⟩
    refine ⟨fun p ↦ s' p / s p, fun p r ↦ b' p r - (s' p / s p) * b p r,
      fun p ↦ div_pos (hs' p) (hs p), fun p q a ↦ ?_⟩
    have heq (r : ι) : affineTransform (affineTransform G s b) (fun p ↦ s' p / s p)
        (fun p t ↦ b' p t - (s' p / s p) * b p t) r a = affineTransform G s' b' r a := by
      simp only [affineTransform_apply]; field_simp [(hs r).ne']; ring
    rw [heq p, heq q]; exact hcomm p q a

end

section
variable {ι : Type*} [Fintype ι] {A : ι → Type*}

/-- Positive playerwise affine transforms preserve `IsInvariantZeroSum`. -/
theorem isInvariantZeroSum_affineTransform_iff {G : ι → (∀ j, A j) → ℝ} {s : ι → ℝ}
    (b : ∀ p, (∀ j : {j // j ≠ p}, A j.1) → ℝ) (hs : ∀ p, 0 < s p) :
    IsInvariantZeroSum (affineTransform G s b) ↔ IsInvariantZeroSum G := by
  constructor
  · rintro ⟨s', b', hs', h0⟩
    refine ⟨fun p ↦ s' p * s p, fun p r ↦ s' p * b p r + b' p r,
      fun p ↦ mul_pos (hs' p) (hs p), fun a ↦ ?_⟩
    simpa [affineTransform_apply, mul_add, mul_assoc, add_assoc] using h0 a
  · rintro ⟨s', b', hs', h0⟩
    refine ⟨fun p ↦ s' p / s p, fun p r ↦ b' p r - (s' p / s p) * b p r,
      fun p ↦ div_pos (hs' p) (hs p), fun a ↦ ?_⟩
    have heq (p : ι) : affineTransform (affineTransform G s b) (fun p ↦ s' p / s p)
        (fun p r ↦ b' p r - (s' p / s p) * b p r) p a = affineTransform G s' b' p a := by
      simp only [affineTransform_apply]; field_simp [(hs p).ne']; ring
    simp_rw [heq]; exact h0 a

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

theorem isInvariantZeroSum_equilEmbed_iff (G : ι → (∀ j, A j) → ℝ) :
    IsInvariantZeroSum (equilEmbed G) ↔ IsInvariantZeroSum G := by
  rw [equilEmbed_eq_affineTransform G]
  exact isInvariantZeroSum_affineTransform_iff _ fun p ↦ inv_pos.mpr (equilNorm_pos G p)

theorem isInvariantCommonPayoff_equilEmbed_iff (G : ι → (∀ j, A j) → ℝ) :
    IsInvariantCommonPayoff (equilEmbed G) ↔ IsInvariantCommonPayoff G := by
  rw [equilEmbed_eq_affineTransform G]
  exact isInvariantCommonPayoff_affineTransform_iff _ fun p ↦ inv_pos.mpr (equilNorm_pos G p)

end

/-- Nontrivial $2\times 2$ zero-sum quadrant characterization in `(theta1 G, theta2 G)`. -/
theorem isInvariantZeroSum_iff_sin_mul_of_nontrivial {G : Game2x2} (h₀ : IsNontrivialPayoff G 0)
    (h₁ : IsNontrivialPayoff G 1) :
    IsInvariantZeroSum G ↔
      sin (theta1 G) * sin (theta2 G) < 0 ∨ (sin (theta1 G) = 0 ∧ sin (theta2 G) = 0) := by
  rw [← isInvariantZeroSum_equilEmbed_iff, equilEmbed_eq_equil2x2 h₀ h₁,
    isInvariantZeroSum_equil2x2_iff]

/-- Nontrivial $2\times 2$ common-payoff quadrant characterization in `(theta1 G, theta2 G)`. -/
theorem isInvariantCommonPayoff_iff_sin_mul_of_nontrivial {G : Game2x2}
    (h₀ : IsNontrivialPayoff G 0) (h₁ : IsNontrivialPayoff G 1) :
    IsInvariantCommonPayoff G ↔
      0 < sin (theta1 G) * sin (theta2 G) ∨ (sin (theta1 G) = 0 ∧ sin (theta2 G) = 0) := by
  rw [← isInvariantCommonPayoff_equilEmbed_iff, equilEmbed_eq_equil2x2 h₀ h₁,
    isInvariantCommonPayoff_equil2x2_iff]

end QuadrantInvariance

section GlobalAndLocalSubgames

private theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

/-- Global $2\times 2$ subgame induced by picking actions `(a₁A, a₁B)` for player 1 and
`(a₂A, a₂B)` for player 2 (`\label{sec:twoplayervis}`, Equation (49)). -/
def globalSubgame2x2 {A₁ A₂ : Type*} (G₁ G₂ : A₁ → A₂ → ℝ) (a₁A a₁B : A₁) (a₂A a₂B : A₂) :
    Game2x2 :=
  ofMatrices2x2
    (Matrix.of ![![G₁ a₁A a₂A, G₁ a₁A a₂B], ![G₁ a₁B a₂A, G₁ a₁B a₂B]])
    (Matrix.of ![![G₂ a₁A a₂A, G₂ a₁A a₂B], ![G₂ a₁B a₂A, G₂ a₁B a₂B]])

/-- Local $2\times 2$ subgame around a fixed anchor strategy pair `(a₁A, a₂A)` with deviations
`(a₁B, a₂B)` (Equations (50)–(51)). -/
def localSubgame2x2 {A₁ A₂ : Type*} (G₁ G₂ : A₁ → A₂ → ℝ) (a₁A : A₁) (a₂A : A₂)
    (a₁B : A₁) (a₂B : A₂) : Game2x2 :=
  globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B

@[simp] theorem globalSubgame2x2_zero_apply {A₁ A₂ : Type*} (G₁ G₂ : A₁ → A₂ → ℝ)
    (a₁A a₁B : A₁) (a₂A a₂B : A₂) (a : Fin 2 → Fin 2) :
    globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B 0 a =
      G₁ (if a 0 = 0 then a₁A else a₁B) (if a 1 = 0 then a₂A else a₂B) := by
  rcases fin2_cases (a 0) with h0 | h0 <;> rcases fin2_cases (a 1) with h1 | h1 <;>
    simp [globalSubgame2x2, h0, h1]

@[simp] theorem globalSubgame2x2_one_apply {A₁ A₂ : Type*} (G₁ G₂ : A₁ → A₂ → ℝ)
    (a₁A a₁B : A₁) (a₂A a₂B : A₂) (a : Fin 2 → Fin 2) :
    globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B 1 a =
      G₂ (if a 0 = 0 then a₁A else a₁B) (if a 1 = 0 then a₂A else a₂B) := by
  rcases fin2_cases (a 0) with h0 | h0 <;> rcases fin2_cases (a 1) with h1 | h1 <;>
    simp [globalSubgame2x2, h0, h1]

/-- Any $2\times 2$ subgame of a zero-sum two-player game is invariant-zero-sum. -/
theorem isInvariantZeroSum_globalSubgame2x2 {A₁ A₂ : Type*} {G₁ G₂ : A₁ → A₂ → ℝ}
    (hz : ∀ x y, G₁ x y + G₂ x y = 0) (a₁A a₁B : A₁) (a₂A a₂B : A₂) :
    IsInvariantZeroSum (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B) :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ zero_lt_one, fun a ↦ by
    simp [Fin.sum_univ_two, affineTransform_apply, hz]⟩

/-- Zero-sum subgame quadrant theorem: every nontrivial $2\times 2$ subgame of a zero-sum game
lies in the invariant-zero-sum quadrants `sin θ₁ * sin θ₂ ≤ 0`. -/
theorem zeroSum_globalSubgame2x2_quadrant {A₁ A₂ : Type*} {G₁ G₂ : A₁ → A₂ → ℝ}
    (hz : ∀ x y, G₁ x y + G₂ x y = 0) {a₁A a₁B : A₁} {a₂A a₂B : A₂}
    (h₀ : IsNontrivialPayoff (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B) 0)
    (h₁ : IsNontrivialPayoff (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B) 1) :
    (sin (theta1 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) *
        sin (theta2 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) < 0 ∨
      (sin (theta1 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) = 0 ∧
        sin (theta2 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) = 0)) ∧
      sin (theta1 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) *
        sin (theta2 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) ≤ 0 := by
  have hq := (isInvariantZeroSum_iff_sin_mul_of_nontrivial h₀ h₁).mp
    (isInvariantZeroSum_globalSubgame2x2 hz a₁A a₁B a₂A a₂B)
  refine ⟨hq, hq.elim le_of_lt fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

/-- Any $2\times 2$ subgame of a common-payoff two-player game is invariant-common-payoff. -/
theorem isInvariantCommonPayoff_globalSubgame2x2 {A₁ A₂ : Type*} {G₁ G₂ : A₁ → A₂ → ℝ}
    (hc : ∀ x y, G₁ x y = G₂ x y) (a₁A a₁B : A₁) (a₂A a₂B : A₂) :
    IsInvariantCommonPayoff (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B) :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ zero_lt_one, fun p q a ↦ by
    fin_cases p <;> fin_cases q <;> simp [affineTransform_apply, hc]⟩

/-- Common-payoff subgame quadrant theorem: every nontrivial $2\times 2$ subgame of a common-payoff
game lies in the invariant-common-payoff quadrants `0 ≤ sin θ₁ * sin θ₂`. -/
theorem commonPayoff_globalSubgame2x2_quadrant {A₁ A₂ : Type*} {G₁ G₂ : A₁ → A₂ → ℝ}
    (hc : ∀ x y, G₁ x y = G₂ x y) {a₁A a₁B : A₁} {a₂A a₂B : A₂}
    (h₀ : IsNontrivialPayoff (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B) 0)
    (h₁ : IsNontrivialPayoff (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B) 1) :
    (0 < sin (theta1 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) *
        sin (theta2 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) ∨
      (sin (theta1 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) = 0 ∧
        sin (theta2 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) = 0)) ∧
      0 ≤ sin (theta1 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) *
        sin (theta2 (globalSubgame2x2 G₁ G₂ a₁A a₁B a₂A a₂B)) := by
  have hq := (isInvariantCommonPayoff_iff_sin_mul_of_nontrivial h₀ h₁).mp
    (isInvariantCommonPayoff_globalSubgame2x2 hc a₁A a₁B a₂A a₂B)
  refine ⟨hq, hq.elim le_of_lt fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

/-- Local $N$-player pairwise polymatrix $2\times 2$ subgame around background profile `aBase` for
distinct row player `p` (choosing `aBase p` vs `aBp`) and column player `q` (`aBase q` vs `aBq`)
(`\label{sec:polymatrixvis}`, Equations (52)–(53)). -/
def localPairwiseSubgame2x2 {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : ι → (∀ j, A j) → ℝ) (aBase : ∀ j, A j) (p q : ι) (aBp : A p) (aBq : A q) :
    Game2x2 :=
  globalSubgame2x2
    (fun x y ↦ G p (Function.update (Function.update aBase p x) q y))
    (fun x y ↦ G q (Function.update (Function.update aBase p x) q y))
    (aBase p) aBp (aBase q) aBq

/-- Swapping `(p, aBp)` and `(q, aBq)` in `localPairwiseSubgame2x2` swaps the two players. -/
theorem localPairwiseSubgame2x2_swap {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : ι → (∀ j, A j) → ℝ) (aBase : ∀ j, A j) {p q : ι} (hpq : p ≠ q)
    (aBp : A p) (aBq : A q) :
    localPairwiseSubgame2x2 G aBase q p aBq aBp =
      fun i a ↦ localPairwiseSubgame2x2 G aBase p q aBp aBq
        (Equiv.swap 0 1 i) (permuteProfile (Equiv.swap 0 1) a) := by
  ext i a
  have hupd (x : A p) (y : A q) :
      Function.update (Function.update aBase q y) p x =
        Function.update (Function.update aBase p x) q y :=
    Function.update_comm hpq.symm y x aBase
  fin_cases i <;>
    rcases fin2_cases (a 0) with h0 | h0 <;> rcases fin2_cases (a 1) with h1 | h1 <;>
    simp [localPairwiseSubgame2x2, permuteProfile_apply, h0, h1, hupd]

private theorem theta1_congr_diffs {G H : Game2x2}
    (hA : diff1A G = diff2A H) (hB : diff1B G = diff2B H) : theta1 G = theta2 H := by
  change arctan2 (diff1A G) (diff1B G) - pi / 4 = arctan2 (diff2A H) (diff2B H) - pi / 4
  rw [hA, hB]

private theorem theta2_congr_diffs {G H : Game2x2}
    (hA : diff2A G = diff1A H) (hB : diff2B G = diff1B H) : theta2 G = theta1 H := by
  change arctan2 (diff2A G) (diff2B G) - pi / 4 = arctan2 (diff1A H) (diff1B H) - pi / 4
  rw [hA, hB]

/-- Mirror symmetry over `θ_r = θ_c`: swapping `(p, aBp)` and `(q, aBq)` swaps `(θ₁, θ₂)`. -/
theorem theta_localPairwiseSubgame2x2_swap {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : ι → (∀ j, A j) → ℝ) (aBase : ∀ j, A j) {p q : ι} (hpq : p ≠ q)
    (aBp : A p) (aBq : A q) :
    theta1 (localPairwiseSubgame2x2 G aBase q p aBq aBp) =
        theta2 (localPairwiseSubgame2x2 G aBase p q aBp aBq) ∧
      theta2 (localPairwiseSubgame2x2 G aBase q p aBq aBp) =
        theta1 (localPairwiseSubgame2x2 G aBase p q aBp aBq) := by
  have hsw := localPairwiseSubgame2x2_swap G aBase hpq aBp aBq
  have hd1A : diff1A (localPairwiseSubgame2x2 G aBase q p aBq aBp) =
      diff2A (localPairwiseSubgame2x2 G aBase p q aBp aBq) := by
    change localPairwiseSubgame2x2 G aBase q p aBq aBp 0 ![0, 0] -
        localPairwiseSubgame2x2 G aBase q p aBq aBp 0 ![1, 0] =
      localPairwiseSubgame2x2 G aBase p q aBp aBq 1 ![0, 0] -
        localPairwiseSubgame2x2 G aBase p q aBp aBq 1 ![0, 1]
    rw [hsw]; rfl
  have hd1B : diff1B (localPairwiseSubgame2x2 G aBase q p aBq aBp) =
      diff2B (localPairwiseSubgame2x2 G aBase p q aBp aBq) := by
    change localPairwiseSubgame2x2 G aBase q p aBq aBp 0 ![0, 1] -
        localPairwiseSubgame2x2 G aBase q p aBq aBp 0 ![1, 1] =
      localPairwiseSubgame2x2 G aBase p q aBp aBq 1 ![1, 0] -
        localPairwiseSubgame2x2 G aBase p q aBp aBq 1 ![1, 1]
    rw [hsw]; rfl
  have hd2A : diff2A (localPairwiseSubgame2x2 G aBase q p aBq aBp) =
      diff1A (localPairwiseSubgame2x2 G aBase p q aBp aBq) := by
    change localPairwiseSubgame2x2 G aBase q p aBq aBp 1 ![0, 0] -
        localPairwiseSubgame2x2 G aBase q p aBq aBp 1 ![0, 1] =
      localPairwiseSubgame2x2 G aBase p q aBp aBq 0 ![0, 0] -
        localPairwiseSubgame2x2 G aBase p q aBp aBq 0 ![1, 0]
    rw [hsw]; rfl
  have hd2B : diff2B (localPairwiseSubgame2x2 G aBase q p aBq aBp) =
      diff1B (localPairwiseSubgame2x2 G aBase p q aBp aBq) := by
    change localPairwiseSubgame2x2 G aBase q p aBq aBp 1 ![1, 0] -
        localPairwiseSubgame2x2 G aBase q p aBq aBp 1 ![1, 1] =
      localPairwiseSubgame2x2 G aBase p q aBp aBq 0 ![0, 1] -
        localPairwiseSubgame2x2 G aBase p q aBp aBq 0 ![1, 1]
    rw [hsw]; rfl
  exact ⟨theta1_congr_diffs hd1A hd1B, theta2_congr_diffs hd2A hd2B⟩

/-- Teammates with identical payoff functions produce invariant-common-payoff pairwise subgames. -/
theorem isInvariantCommonPayoff_localPairwiseSubgame2x2 {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {G : ι → (∀ j, A j) → ℝ} (aBase : ∀ j, A j) {p q : ι} (hpq : ∀ a, G p a = G q a)
    (aBp : A p) (aBq : A q) :
    IsInvariantCommonPayoff (localPairwiseSubgame2x2 G aBase p q aBp aBq) :=
  isInvariantCommonPayoff_globalSubgame2x2 (fun _ _ ↦ hpq _) (aBase p) aBp (aBase q) aBq

/-- Opposing players with zero-sum payoff functions produce invariant-zero-sum pairwise subgames. -/
theorem isInvariantZeroSum_localPairwiseSubgame2x2 {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {G : ι → (∀ j, A j) → ℝ} (aBase : ∀ j, A j) {p q : ι} (hpq : ∀ a, G p a + G q a = 0)
    (aBp : A p) (aBq : A q) :
    IsInvariantZeroSum (localPairwiseSubgame2x2 G aBase p q aBp aBq) :=
  isInvariantZeroSum_globalSubgame2x2 (fun _ _ ↦ hpq _) (aBase p) aBp (aBase q) aBq

/-- Two-team zero-sum local polymatrix theorem (Tiny Bridge 2vs2, line 1595): intra-team pairwise
subgames are invariant-common-payoff, and inter-team pairwise subgames are invariant-zero-sum. -/
theorem twoTeamZeroSum_localPairwiseSubgame2x2 {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {G : ι → (∀ j, A j) → ℝ} (team : ι → Fin 2) (teamPayoff : Fin 2 → (∀ j, A j) → ℝ)
    (hz : ∀ a, teamPayoff 0 a + teamPayoff 1 a = 0)
    (hG : ∀ r a, G r a = teamPayoff (team r) a) (aBase : ∀ j, A j) (p q : ι)
    (aBp : A p) (aBq : A q) :
    (team p = team q → IsInvariantCommonPayoff (localPairwiseSubgame2x2 G aBase p q aBp aBq)) ∧
      (team p ≠ team q → IsInvariantZeroSum (localPairwiseSubgame2x2 G aBase p q aBp aBq)) := by
  refine ⟨fun heq ↦ isInvariantCommonPayoff_localPairwiseSubgame2x2 aBase
      (fun a ↦ by simp [hG, heq]) aBp aBq,
    fun hne ↦ isInvariantZeroSum_localPairwiseSubgame2x2 aBase (fun a ↦ ?_) aBp aBq⟩
  rcases fin2_cases (team p) with hp | hp <;> rcases fin2_cases (team q) with hq | hq
  · exact absurd (hp.trans hq.symm) hne
  · simp [hG, hp, hq, hz]
  · rw [hG, hG, hp, hq, add_comm]; exact hz a
  · exact absurd (hp.trans hq.symm) hne

/-- Symmetric $2\times 2$ subgame of `rpsPayoff` restricted to action pair `(x, y)`. -/
def rpsSubgame2x2 (x y : Fin 3) : Game2x2 :=
  globalSubgame2x2 (fun i j ↦ rpsPayoff 0 ![i, j]) (fun i j ↦ rpsPayoff 1 ![i, j]) x y x y

/-- Every distinct action pair `x ≠ y` in Rock-Paper-Scissors yields a $2\times 2$ subgame with
nontrivial payoffs and strictly dominant actions for both players (`diff1A * diff1B > 0`,
`diff2A * diff2B > 0`), lying strictly on the Dominant axis `sin θ₁ = sin θ₂ = 0`. -/
theorem rpsSubgame2x2_dominant {x y : Fin 3} (hxy : x ≠ y) :
    IsNontrivialPayoff (rpsSubgame2x2 x y) 0 ∧ IsNontrivialPayoff (rpsSubgame2x2 x y) 1 ∧
      0 < diff1A (rpsSubgame2x2 x y) * diff1B (rpsSubgame2x2 x y) ∧
      0 < diff2A (rpsSubgame2x2 x y) * diff2B (rpsSubgame2x2 x y) ∧
      ((theta1 (rpsSubgame2x2 x y) = 0 ∧ theta2 (rpsSubgame2x2 x y) = 0) ∨
        (theta1 (rpsSubgame2x2 x y) = -pi ∧ theta2 (rpsSubgame2x2 x y) = -pi)) ∧
      sin (theta1 (rpsSubgame2x2 x y)) = 0 ∧ sin (theta2 (rpsSubgame2x2 x y)) = 0 := by
  have hrt : sqrt 2 * (sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1 : arctan2 1 1 = pi / 4 := by
    have hr := Real.arctan2_mul_sin_cos (r := sqrt 2) (θ := pi / 4) (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa [Real.sin_pi_div_four, Real.cos_pi_div_four, hrt] using hr
  have hm1 : arctan2 (-1) (-1) = -(3 * pi / 4) := by
    have hr := Real.arctan2_mul_sin_cos (r := sqrt 2) (θ := -(3 * pi / 4)) (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin : sin (-(3 * pi / 4)) = -(sqrt 2 / 2) := by
      rw [Real.sin_neg, show 3 * pi / 4 = pi - pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hcos : cos (-(3 * pi / 4)) = -(sqrt 2 / 2) := by
      rw [Real.cos_neg, show 3 * pi / 4 = pi - pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    rw [hsin, hcos, mul_neg, hrt] at hr; exact hr
  have pos_case {G : Game2x2}
      (h1A : diff1A G = 1) (h1B : diff1B G = 1) (h2A : diff2A G = 1) (h2B : diff2B G = 1) :
      IsNontrivialPayoff G 0 ∧ IsNontrivialPayoff G 1 ∧
        0 < diff1A G * diff1B G ∧ 0 < diff2A G * diff2B G ∧
        ((theta1 G = 0 ∧ theta2 G = 0) ∨ (theta1 G = -pi ∧ theta2 G = -pi)) ∧
        sin (theta1 G) = 0 ∧ sin (theta2 G) = 0 := by
    have ht1 : theta1 G = 0 := by
      change arctan2 (diff1A G) (diff1B G) - pi / 4 = 0; rw [h1A, h1B, h1]; ring
    have ht2 : theta2 G = 0 := by
      change arctan2 (diff2A G) (diff2B G) - pi / 4 = 0; rw [h2A, h2B, h1]; ring
    exact ⟨(isNontrivialPayoff_zero_iff G).mpr (Or.inl (by linarith)),
      (isNontrivialPayoff_one_iff G).mpr (Or.inl (by linarith)),
      by nlinarith, by nlinarith, Or.inl ⟨ht1, ht2⟩, by simp [ht1], by simp [ht2]⟩
  have neg_case {G : Game2x2}
      (h1A : diff1A G = -1) (h1B : diff1B G = -1) (h2A : diff2A G = -1) (h2B : diff2B G = -1) :
      IsNontrivialPayoff G 0 ∧ IsNontrivialPayoff G 1 ∧
        0 < diff1A G * diff1B G ∧ 0 < diff2A G * diff2B G ∧
        ((theta1 G = 0 ∧ theta2 G = 0) ∨ (theta1 G = -pi ∧ theta2 G = -pi)) ∧
        sin (theta1 G) = 0 ∧ sin (theta2 G) = 0 := by
    have ht1 : theta1 G = -pi := by
      change arctan2 (diff1A G) (diff1B G) - pi / 4 = -pi; rw [h1A, h1B, hm1]; ring
    have ht2 : theta2 G = -pi := by
      change arctan2 (diff2A G) (diff2B G) - pi / 4 = -pi; rw [h2A, h2B, hm1]; ring
    exact ⟨(isNontrivialPayoff_zero_iff G).mpr (Or.inl (by linarith)),
      (isNontrivialPayoff_one_iff G).mpr (Or.inl (by linarith)),
      by nlinarith, by nlinarith, Or.inr ⟨ht1, ht2⟩, by simp [ht1], by simp [ht2]⟩
  fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl hxy
    | (apply pos_case
       · change (0 : ℝ) - (-1) = 1; norm_num
       · change (1 : ℝ) - 0 = 1; norm_num
       · change (0 : ℝ) - (-1) = 1; norm_num
       · change (1 : ℝ) - 0 = 1; norm_num)
    | (apply neg_case
       · change (0 : ℝ) - 1 = -1; norm_num
       · change (-1 : ℝ) - 0 = -1; norm_num
       · change (0 : ℝ) - 1 = -1; norm_num
       · change (-1 : ℝ) - 0 = -1; norm_num)

end GlobalAndLocalSubgames

end SubgameVisualization

end Papers.arxiv_2304_09978

end
