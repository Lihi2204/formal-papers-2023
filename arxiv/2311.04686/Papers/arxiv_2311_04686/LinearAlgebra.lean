module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04686.Defs
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Algebra, Spectral Perturbation, and TCA Identities (`arXiv:2311.04686`)

This module formalizes the deterministic linear-algebraic and spectral perturbation results of
`arXiv:2311.04686`:

* **Lemma 3 (`lem:sherman-morrison`)**: Sherman–Morrison rank-one invertibility and inverse
  formula (recalled directly from `PaperLib.LinearAlgebra.Matrix.Woodbury`).
* **Theorem 3 (`theo:weyl`)**: Weyl's eigenvalue inequalities in non-decreasing order and the
  spectral perturbation bound `max_j |λ_j(A) - λ_j(B)| ≤ ‖A - B‖₂` (from
  `TauCeti.Analysis.Matrix.Eigenvalues.Basic`).
* **Theorem 4 (`theo:davis-kahan`)**: Davis–Kahan eigenvector `sin Θ` perturbation bound (from
  `PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin`), the aligned Euclidean vector bound
  `‖u₁ - u₂‖₂ ≤ √2 sin Θ(u₁, u₂)`, and a counterexample showing sign alignment is necessary.
* **Lemma 1 (`lem:equivalent_form`)**: Equivalent Sherman–Morrison formulation of vanilla TCA
  (`γ ≠ 0`), its transformed eigenspace equation (`eq:def_A`), and a `2 × 2` counterexample at
  `γ = 0`.
* **Lemma 2 (`lem:TCA-VS-R-TCA`)**: Loss-function sandwich
  `L_{γ λ_min}(W) ≤ L̃_γ(W) ≤ L_{γ λ_max}(W)` and optimal-objective bracketing between vanilla TCA
  and R-TCA.
* **R-TCA / RF-TCA operator identities**: exact Sherman–Morrison equivalence for `A_R`
  (`eq:R_TCA_solution_eigen_sym`) and `A_RF` (`eq:def_A_RF`, `eq:RF_TCA_1`).
* **Remark 3 (`rem:regu_vanilla_TCA`)**: Exact rank-one eigenvalue `ℓᵀ K⁴ ℓ / (γ + ℓᵀ K² ℓ)`,
  double bound `eq:regu_vanilla_TCA`, balanced/unbalanced scaling, and counterexample to the
  literal "only if `γ = Θ(n⁻¹)`" claim.
* **Schur-complement perturbation bound**: Variational formula and linear Lipschitz estimate
  `‖f_γ(K̂) - f_γ(K)‖₂ ≤ (2 + ‖ℓ‖₂² ‖K‖₂ / γ) ‖K̂ - K‖₂`, together with a `2 × 2` PSD
  counterexample to the paper's unguarded proof inequality in Corollary 1 (`eq:part1_norm`).
-/

public section

noncomputable section

open Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2311_04686

/-! ### 1. Lemma 3 (`lem:sherman-morrison`): Sherman–Morrison Formula -/

section ShermanMorrison

/-- **Lemma 3 (`lem:sherman-morrison`) — invertibility equivalence**:
for invertible `A ∈ ℝ^{p × p}` and `u, v ∈ ℝ^p`, `A + u vᵀ` is invertible if and only if
`1 + vᵀ A⁻¹ u ≠ 0`. -/
theorem sherman_morrison_isUnit_iff {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (u v : Fin p → ℝ) :
    IsUnit (A + Matrix.vecMulVec u v) ↔ 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 :=
  Matrix.sherman_morrison_isUnit_iff hA u v

/-- **Lemma 3 (`lem:sherman-morrison`) — explicit inverse formula**:
for invertible `A ∈ ℝ^{p × p}` and `u, v ∈ ℝ^p` with `1 + vᵀ A⁻¹ u ≠ 0`,
`(A + u vᵀ)⁻¹ = A⁻¹ - (1 + vᵀ A⁻¹ u)⁻¹ • (A⁻¹ u)(vᵀ A⁻¹)`. -/
theorem sherman_morrison_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    {u v : Fin p → ℝ} (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u v)⁻¹ =
      A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) :=
  Matrix.sherman_morrison_inv hA hd

end ShermanMorrison

/-! ### 2. Theorem 3 (`theo:weyl`): Weyl's Eigenvalue Inequalities -/

section Weyl

/-- Non-decreasing enumeration `λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{p-1}` of the eigenvalues of a real symmetric
`p × p` matrix `A`, matching Theorem 3 (`theo:weyl`). -/
def eigValAsc {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (i : Fin p) : ℝ :=
  hA.eigenvalues₀ ((Fin.rev i).cast (Fintype.card_fin p).symm)

/-- `eigValAsc hA` is monotone (non-decreasing). -/
theorem eigValAsc_monotone {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    Monotone (eigValAsc hA) := by
  intro i j hij
  unfold eigValAsc
  apply hA.eigenvalues₀_antitone
  change (Fin.rev j : ℕ) ≤ (Fin.rev i : ℕ)
  simp only [Fin.val_rev]
  omega

/-- **Theorem 3 (`theo:weyl`, first inequality)**:
for symmetric `A, B ∈ ℝ^{p × p}`, `i < p`, and `0 ≤ j ≤ p - 1 - i`,
`λ_i(A + B) ≤ λ_{i + j}(A) + λ_{p - 1 - j}(B)` (0-indexed non-decreasing order). -/
theorem weyl_eigValAsc_add_le {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {i j : ℕ} (hi : i < p) (hij : i + j < p) :
    eigValAsc (hA.add hB) ⟨i, hi⟩ ≤
      eigValAsc hA ⟨i + j, hij⟩ + eigValAsc hB ⟨p - 1 - j, by omega⟩ := by
  unfold eigValAsc
  apply Matrix.IsHermitian.eigenvalues₀_add_le hA hB
  simp only [Fin.val_cast, Fin.val_rev]
  omega

/-- **Theorem 3 (`theo:weyl`, second inequality)**:
for symmetric `A, B ∈ ℝ^{p × p}`, `i < p`, and `0 ≤ j ≤ i`,
`λ_{i - j}(A) + λ_j(B) ≤ λ_i(A + B)` (0-indexed non-decreasing order, corresponding to
`λ_{i - k + 1}(A) + λ_k(B) ≤ λ_i(A + B)` with `k = j + 1`). -/
theorem weyl_le_eigValAsc_add {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {i j : ℕ} (hi : i < p) (hji : j ≤ i) :
    eigValAsc hA ⟨i - j, by omega⟩ + eigValAsc hB ⟨j, by omega⟩ ≤
      eigValAsc (hA.add hB) ⟨i, hi⟩ := by
  unfold eigValAsc
  apply Matrix.IsHermitian.le_eigenvalues₀_add hA hB
  simp only [Fin.val_cast, Fin.val_rev, Fintype.card_fin]
  omega

/-- **Theorem 3 (`theo:weyl`, spectral perturbation corollary)**:
`max_j |λ_j(A) - λ_j(B)| ≤ ‖A - B‖₂` for symmetric `A, B ∈ ℝ^{p × p}`. -/
theorem weyl_abs_eigValAsc_sub_le {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin p) :
    |eigValAsc hA j - eigValAsc hB j| ≤ ‖A - B‖ := by
  unfold eigValAsc
  exact Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hA hB _

end Weyl

/-! ### 3. Theorem 4 (`theo:davis-kahan`): Davis–Kahan Eigenvector Perturbation Bound -/

section DavisKahan

/-- Angle `Θ(u₁, u₂) = arccos(⟨u₁, u₂⟩ / (‖u₁‖ ‖u₂‖))` between two Euclidean vectors
(`theo:davis-kahan`). -/
def vecAngle {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arccos (⟪u₁, u₂⟫_ℝ / (‖u₁‖ * ‖u₂‖))

/-- Sine alignment `sin Θ(u₁, u₂)` between two Euclidean vectors (`theo:davis-kahan`). -/
def sinThetaVec {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sin (vecAngle u₁ u₂)

/-- Explicit radical formula `sin Θ(u₁, u₂) = √(1 - (⟨u₁, u₂⟩ / (‖u₁‖ ‖u₂‖))²)`. -/
theorem sinThetaVec_eq_sqrt {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    sinThetaVec u₁ u₂ = Real.sqrt (1 - (⟪u₁, u₂⟫_ℝ / (‖u₁‖ * ‖u₂‖)) ^ 2) := by
  unfold sinThetaVec vecAngle
  exact Real.sin_arccos _

/-- For unit vectors `u₁, u₂`, `sin Θ(u₁, u₂) = √(1 - ⟨u₁, u₂⟩²)`. -/
theorem sinThetaVec_eq_sqrt_of_norm_one {n : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) :
    sinThetaVec u₁ u₂ = Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
  rw [sinThetaVec_eq_sqrt, h₁, h₂, mul_one, div_one]

/-- **Theorem 4 (`theo:davis-kahan`, vector-distance bound — sign-aligned form)**:
for unit vectors `u₁, u₂` with `0 ≤ ⟨u₁, u₂⟩`, `‖u₁ - u₂‖ ≤ √2 * sin Θ(u₁, u₂)`. -/
theorem norm_sub_le_sqrt_two_mul_sinThetaVec {n : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (halign : 0 ≤ ⟪u₁, u₂⟫_ℝ) :
    ‖u₁ - u₂‖ ≤ Real.sqrt 2 * sinThetaVec u₁ u₂ := by
  rw [sinThetaVec_eq_sqrt_of_norm_one h₁ h₂]
  have hcs : ⟪u₁, u₂⟫_ℝ ≤ 1 := by
    have h := abs_real_inner_le_norm u₁ u₂
    rw [h₁, h₂, mul_one] at h
    exact le_trans (le_abs_self _) h
  have hsq1 : ‖u₁ - u₂‖ ^ 2 = 2 - 2 * ⟪u₁, u₂⟫_ℝ := by
    rw [norm_sub_sq_real, h₁, h₂]
    ring
  have hsq2 : (Real.sqrt 2 * Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2)) ^ 2 = 2 * (1 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]
  have hcmp : ‖u₁ - u₂‖ ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2)) ^ 2 := by
    rw [hsq1, hsq2]
    nlinarith
  nlinarith [norm_nonneg (u₁ - u₂),
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (1 - ⟪u₁, u₂⟫_ℝ ^ 2))]

/-- Counterexample showing the sign-alignment condition `0 ≤ ⟨u₁, u₂⟩` is necessary for the
inequality `‖u₁ - u₂‖ ≤ √2 sin Θ(u₁, u₂)` stated at the end of Theorem 4 (`theo:davis-kahan`):
for `u₁ = e₀` and `u₂ = -e₀`, both are unit vectors with `sin Θ(u₁, u₂) = 0` and
`‖u₁ - u₂‖ = 2 > √2 * 0`. -/
theorem davis_kahan_norm_sub_counterexample :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ sinThetaVec u₁ u₂ = 0 ∧
        Real.sqrt 2 * sinThetaVec u₁ u₂ < ‖u₁ - u₂‖ := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let u₂ : EuclideanSpace ℝ (Fin 2) := -u₁
  have h1 : ‖u₁‖ = 1 := by simp [u₁]
  have h2 : ‖u₂‖ = 1 := by simp [u₂, h1]
  have hinner : ⟪u₁, u₂⟫_ℝ = -1 := by
    simp [u₂, h1]
  have hsin : sinThetaVec u₁ u₂ = 0 := by
    rw [sinThetaVec_eq_sqrt_of_norm_one h1 h2, hinner]
    norm_num
  have hdist : ‖u₁ - u₂‖ = 2 := by
    have hsub : u₁ - u₂ = (2 : ℝ) • u₁ := by simp [u₂, two_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), h1, mul_one]
  refine ⟨u₁, u₂, h1, h2, hsin, ?_⟩
  rw [hsin, mul_zero, hdist]
  norm_num

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_rankOne_proj_diff_eq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let Umat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
    let Vmat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v.ofLp i
    Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2) = ‖Umat * Umatᴴ * (1 - Vmat * Vmatᴴ)‖ := by
  dsimp only
  let Umat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
  let Vmat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v.ofLp i
  let M : Matrix (Fin n) (Fin n) ℝ := Umat * Umatᴴ * (1 - Vmat * Vmatᴴ)
  change Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2) = ‖M‖
  have hfrob : ‖M‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpow : ((∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    rw [show (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2) ^ (1 / 2 : ℝ) by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Real.rpow_two _]
    rw [hpow]
    have hent : ∀ i j : Fin n,
        M i j = u.ofLp i * (u.ofLp j - ⟪u, v⟫_ℝ * v.ofLp j) := fun i j ↦ by
      simp only [M, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, star_trivial, Umat, Vmat, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hinn : ⟪u, v⟫_ℝ = ∑ k : Fin n, u.ofLp k * v.ofLp k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hinn]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hent, Real.norm_eq_abs, sq_abs]
    have hu2 : ∑ i : Fin n, u.ofLp i ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hv2 : ∑ j : Fin n, v.ofLp j ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v; rw [hv, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have huv : ∑ j : Fin n, u.ofLp j * v.ofLp j = ⟪u, v⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    calc
      ∑ i : Fin n, ∑ j : Fin n, (u.ofLp i * (u.ofLp j - ⟪u, v⟫_ℝ * v.ofLp j)) ^ 2
        = (∑ i : Fin n, u.ofLp i ^ 2) *
            ∑ j : Fin n, (u.ofLp j - ⟪u, v⟫_ℝ * v.ofLp j) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, (u.ofLp j ^ 2 - 2 * ⟪u, v⟫_ℝ * (u.ofLp j * v.ofLp j) +
            ⟪u, v⟫_ℝ ^ 2 * v.ofLp j ^ 2) := by
          rw [hu2, one_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, u.ofLp j ^ 2) - 2 * ⟪u, v⟫_ℝ * (∑ j : Fin n, u.ofLp j * v.ofLp j) +
            ⟪u, v⟫_ℝ ^ 2 * (∑ j : Fin n, v.ofLp j ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 1 - ⟪u, v⟫_ℝ ^ 2 := by rw [hu2, hv2, huv]; ring
  rw [← hfrob, Real.sqrt_sq (norm_nonneg _)]

/-- For unit vectors `u, v ∈ ℝ^n`, `sinThetaVec u v` equals the Frobenius `sin Θ` subspace
distance between `span {u}` and `span {v}`. -/
theorem sinThetaVec_eq_sinThetaFrobDist_span {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    sinThetaVec u v =
      Matrix.OrderedSVD.sinThetaFrobDist (Submodule.span ℝ {u}) (Submodule.span ℝ {v}) := by
  rw [sinThetaVec_eq_sqrt_of_norm_one hu hv]
  let Umat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ u.ofLp i
  let Vmat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v.ofLp i
  have hUorth : Umatᴴ * Umat = 1 := by
    ext a b
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Umat, Matrix.of_apply,
      Matrix.one_apply_eq]
    have hnsq := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at hnsq
    simpa [Real.norm_eq_abs, sq_abs, sq] using hnsq.symm
  have hVorth : Vmatᴴ * Vmat = 1 := by
    ext a b
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Vmat, Matrix.of_apply,
      Matrix.one_apply_eq]
    have hnsq := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at hnsq
    simpa [Real.norm_eq_abs, sq_abs, sq] using hnsq.symm
  have hrangeU : LinearMap.range (Matrix.toEuclideanLin Umat) = Submodule.span ℝ {u} := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y 0, ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Umat, mul_comm]
    · rintro ⟨c, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ c), ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Umat, mul_comm]
  have hrangeV : LinearMap.range (Matrix.toEuclideanLin Vmat) = Submodule.span ℝ {v} := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y 0, ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Vmat, mul_comm]
    · rintro ⟨c, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ c), ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Vmat, mul_comm]
  rw [← hrangeU, ← hrangeV,
    Matrix.OrderedSVD.sinThetaFrobDist_range_of_orthonormalCols hUorth hVorth]
  exact frobenius_rankOne_proj_diff_eq hu hv

/-- **Theorem 4 (`theo:davis-kahan`, Yu–Wang–Samworth 2015)**:
for symmetric `A, B ∈ ℝ^{n × n}` and an eigenvalue index `i : Fin n` separated from its neighbors
in `A` by `δ > 0`, the canonical `i`-th eigenvectors of `A` and `A + B` satisfy
`sin Θ(u_i(A + B), u_i(A)) ≤ 2 ‖B‖₂ / δ`. -/
theorem davis_kahan_eigenvector_sinTheta {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hleft : ∀ _ : 0 < (i : ℕ),
      δ ≤ Matrix.OrderedSVD.hermitianEigVal hA ⟨(i : ℕ) - 1, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal hA i)
    (hright : ∀ _ : (i : ℕ) + 1 < n,
      δ ≤ Matrix.OrderedSVD.hermitianEigVal hA i -
        Matrix.OrderedSVD.hermitianEigVal hA ⟨(i : ℕ) + 1, by omega⟩)
    {uA uAB : EuclideanSpace ℝ (Fin n)} (huA : ‖uA‖ = 1) (huAB : ‖uAB‖ = 1)
    (hmemA : uA ∈ Matrix.OrderedSVD.hermitianEigenSpan hA {i})
    (hmemAB : uAB ∈ Matrix.OrderedSVD.hermitianEigenSpan (hA.add hB) {i}) :
    sinThetaVec uAB uA ≤ 2 * ‖B‖ / δ := by
  have hset : ({j : Fin n | (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ)} : Set (Fin n)) = {i} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]; omega
  have hspanA : Submodule.span ℝ {uA} = Matrix.OrderedSVD.hermitianEigenSpan hA {i} := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hmemA) ?_
    rw [Matrix.OrderedSVD.finrank_hermitianEigenSpan, Set.ncard_singleton,
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [huA]; norm_num))]
  have hspanAB : Submodule.span ℝ {uAB} = Matrix.OrderedSVD.hermitianEigenSpan (hA.add hB) {i} := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmemAB) ?_
    rw [Matrix.OrderedSVD.finrank_hermitianEigenSpan, Set.ncard_singleton,
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [huAB]; norm_num))]
  have hdk := Matrix.OrderedSVD.davis_kahan_yu_wang_samworth hA hB (s := (i : ℕ)) (r := (i : ℕ))
    le_rfl i.isLt hδ hleft hright
  rw [hset] at hdk
  rw [sinThetaVec_eq_sinThetaFrobDist_span huAB huA, hspanAB, hspanA,
    Matrix.OrderedSVD.sinThetaFrobDist_comm_of_finrank_eq
      (by simp [Matrix.OrderedSVD.finrank_hermitianEigenSpan])]
  have hcast : ((i : ℕ) : ℝ) - ((i : ℕ) : ℝ) + 1 = 1 := by ring
  rw [hcast, Real.sqrt_one, one_mul, Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm] at hdk
  exact le_trans hdk (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hδ.le)

end DavisKahan

/-! ### 4. Lemma 1 (`lem:equivalent_form`): Equivalent Form of Vanilla TCA -/

section Lemma1

/-- Helper rewriting `K * vecMulVec ℓ ℓ * K` as `vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ)` for symmetric `K`. -/
private lemma mul_vecMulVec_mul_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) :
    K * Matrix.vecMulVec ℓ ℓ * K = Matrix.vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  have hKj : ∀ k, K k j = K j k := fun k ↦ congrFun (congrFun hK j) k
  simp_rw [hKj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Lemma 1 (`lem:equivalent_form`) — invertibility equivalence (with `γ ≠ 0`)**:
for symmetric `K ∈ ℝ^{n × n}`, `ℓ ∈ ℝ^n`, and `γ ≠ 0`,
`γ I_n + K ℓ ℓᵀ K` is invertible if and only if `γ + ℓᵀ K² ℓ ≠ 0`. -/
theorem vanilla_tca_inv_iff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    IsUnit (γ • (1 : Matrix (Fin n) (Fin n) ℝ) + K * Matrix.vecMulVec ℓ ℓ * K) ↔
      γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) ≠ 0 := by
  have hA : IsUnit (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero, Fintype.card_fin]
    exact pow_ne_zero n hγ
  have hAinv : (γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  rw [mul_vecMulVec_mul_eq hK, sherman_morrison_isUnit_iff hA, hAinv, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : (K *ᵥ ℓ) ⬝ᵥ (K *ᵥ ℓ) = ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, Matrix.mulVec_mulVec,
      dotProduct_comm]
  rw [hdot]
  constructor
  · intro h hsum
    apply h
    have : ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) = -γ := by linarith
    rw [this]
    field_simp [hγ]
    ring
  · intro h hsum
    apply h
    have hmul := congrArg (γ * ·) hsum
    simp only [mul_add, mul_one, mul_zero] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul] at hmul
    exact hmul

/-- **Lemma 1 (`lem:equivalent_form`) — explicit inverse formula (with `γ ≠ 0`)**:
for symmetric `K ∈ ℝ^{n × n}`, `γ ≠ 0`, and `γ + ℓᵀ K² ℓ ≠ 0`,
`(γ I_n + K ℓ ℓᵀ K)⁻¹ = γ⁻¹ (I_n - (γ + ℓᵀ K² ℓ)⁻¹ K ℓ ℓᵀ K)`. -/
theorem vanilla_tca_inv_eq {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (hd : γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) ≠ 0) :
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ) + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ =
      γ⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) := by
  have hA : IsUnit (γ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero, Fintype.card_fin]
    exact pow_ne_zero n hγ
  have hAinv : (γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = γ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  have hdot : (K *ᵥ ℓ) ⬝ᵥ (K *ᵥ ℓ) = ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, Matrix.mulVec_mulVec,
      dotProduct_comm]
  have hd' : 1 + (K *ᵥ ℓ) ⬝ᵥ ((γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (K *ᵥ ℓ)) ≠ 0 := by
    rw [hAinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot]
    intro h0
    apply hd
    have hmul := congrArg (γ * ·) h0
    simp only [mul_add, mul_one, mul_zero] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul] at hmul
    exact hmul
  rw [mul_vecMulVec_mul_eq hK, sherman_morrison_inv hA hd', hAinv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply,
    smul_eq_mul, dotProduct_smul, hdot]
  have hden : 1 + γ⁻¹ * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) = γ⁻¹ * (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) := by
    field_simp [hγ]
  rw [hden]
  field_simp [hγ, hd]

/-- **Lemma 1 (`lem:equivalent_form`) — transformed feature eigenproblem (`eq:def_A`)**:
if `W` satisfies the vanilla TCA eigenproblem
`(γ I_n + K ℓ ℓᵀ K)⁻¹ K H K W = W Λ` with `γ ≠ 0` and `γ + ℓᵀ K² ℓ ≠ 0`, then the transformed
features `H K W` satisfy `A (H K W) = (H K W) (γ Λ)` where `A = vanillaTcaMatrix K ℓ γ`.
For `γ > 0`, rescaling by `γ` preserves eigenvalue ordering and top eigenspaces. -/
theorem vanilla_tca_transformed_eigen {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (hd : γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) ≠ 0)
    (W : Matrix (Fin n) (Fin m) ℝ) (Λ : Matrix (Fin m) (Fin m) ℝ)
    (heig : (γ • (1 : Matrix (Fin n) (Fin n) ℝ) + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ *
        (K * centeringMatrix n * K) * W = W * Λ) :
    vanillaTcaMatrix K ℓ γ * (centeringMatrix n * K * W) =
      (centeringMatrix n * K * W) * (γ • Λ) := by
  have hinv := vanilla_tca_inv_eq hK ℓ hγ hd
  have hmul : centeringMatrix n * K *
      ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ *
        (K * centeringMatrix n * K) * W) =
      centeringMatrix n * K * (W * Λ) := congrArg (centeringMatrix n * K * ·) heig
  rw [hinv] at hmul
  have hAeq : centeringMatrix n * K *
      ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) * K * centeringMatrix n =
      vanillaTcaMatrix K ℓ γ := by
    rw [vanillaTcaMatrix_eq_mul]
    have hK2 : K * (K * Matrix.vecMulVec ℓ ℓ * K) * K =
        Matrix.vecMulVec ((K * K) *ᵥ ℓ) ((K * K) *ᵥ ℓ) := by
      have hK2sym : (K * K).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hK]
      rw [← mul_vecMulVec_mul_eq hK2sym]
      simp [Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [show centeringMatrix n * K * (K * Matrix.vecMulVec ℓ ℓ * K) * K * centeringMatrix n =
        centeringMatrix n * (K * (K * Matrix.vecMulVec ℓ ℓ * K) * K) * centeringMatrix n by
      simp [Matrix.mul_assoc]]
    rw [hK2]
    simp [Matrix.mul_assoc]
  have hscale := congrArg (γ • ·) hmul
  have hlhs : γ • (centeringMatrix n * K *
      (γ⁻¹ • ((1 : Matrix (Fin n) (Fin n) ℝ) -
        (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) *
        (K * centeringMatrix n * K) * W)) =
      vanillaTcaMatrix K ℓ γ * (centeringMatrix n * K * W) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ, one_smul]
    rw [← hAeq]
    have hHH : centeringMatrix n * (centeringMatrix n * K * W) = centeringMatrix n * K * W := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, centeringMatrix_mul_self]
    calc
      centeringMatrix n * K *
          (((1 : Matrix (Fin n) (Fin n) ℝ) -
            (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) *
            (K * centeringMatrix n * K) * W)
        = centeringMatrix n * K *
            ((1 : Matrix (Fin n) (Fin n) ℝ) -
              (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) *
            K * (centeringMatrix n * K * W) := by simp [Matrix.mul_assoc]
      _ = centeringMatrix n * K *
            ((1 : Matrix (Fin n) (Fin n) ℝ) -
              (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) *
            K * (centeringMatrix n * (centeringMatrix n * K * W)) := by rw [hHH]
      _ = centeringMatrix n * K *
            ((1 : Matrix (Fin n) (Fin n) ℝ) -
              (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))⁻¹ • (K * Matrix.vecMulVec ℓ ℓ * K)) *
            K * centeringMatrix n * (centeringMatrix n * K * W) := by simp [Matrix.mul_assoc]
  rw [hlhs] at hscale
  simpa [Matrix.mul_smul, Matrix.mul_assoc] using hscale

/-- Counterexample showing `γ ≠ 0` is required in Lemma 1 (`lem:equivalent_form`):
for `n = 2`, `K = I₂`, `ℓ = (1, -1)` (the exact `tcaLabelVec` for `n_S = n_T = 1`), and `γ = 0`
(which is allowed by the standing `γ ≥ 0` in §2.2), we have `γ + ℓᵀ K² ℓ = 2 ≠ 0`, yet
`γ I₂ + K ℓ ℓᵀ K` is rank-one and singular. -/
theorem lemma1_counterexample_gamma_zero :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let isSource : Fin 2 → Bool := fun i ↦ i == 0
    let ℓ := tcaLabelVec isSource
    let γ : ℝ := 0
    K.PosDef ∧
      0 < sourceCount isSource ∧ 0 < targetCount isSource ∧
      γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) ≠ 0 ∧
      ¬ IsUnit (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + K * Matrix.vecMulVec ℓ ℓ * K) := by
  dsimp only
  have hS : sourceCount (fun i : Fin 2 ↦ i == 0) = 1 := by
    rw [sourceCount_eq_card]; decide
  have hT : targetCount (fun i : Fin 2 ↦ i == 0) = 1 := by
    rw [targetCount_eq_card]; decide
  refine ⟨Matrix.PosDef.one, by omega, by omega, ?_, ?_⟩
  · have hdot := tcaLabelVec_dotProduct_self (isSource := fun i : Fin 2 ↦ i == 0)
      (by omega) (by omega)
    rw [Matrix.mul_one, Matrix.one_mulVec, hdot, hS, hT]
    norm_num
  · rw [zero_smul, zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_fin_two]
    simp [Matrix.vecMulVec_apply]
    ring_nf

end Lemma1

/-! ### 5. Lemma 2 (`lem:TCA-VS-R-TCA`): Vanilla TCA versus R-TCA -/

section Lemma2

/-- For a real symmetric matrix `K` whose eigenvalues lie in `[λ_min, λ_max]`, any matrix
`W ∈ ℝ^{n × m}` satisfies `λ_min tr(Wᵀ W) ≤ tr(Wᵀ K W) ≤ λ_max tr(Wᵀ W)`. -/
theorem trace_transpose_mul_le_of_eigBounds {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) {lamMin lamMax : ℝ}
    (hmin : ∀ i : Fin n, lamMin ≤ hK.eigenvalues i)
    (hmax : ∀ i : Fin n, hK.eigenvalues i ≤ lamMax)
    (W : Matrix (Fin n) (Fin m) ℝ) :
    lamMin * (Wᵀ * W).trace ≤ (Wᵀ * K * W).trace ∧
      (Wᵀ * K * W).trace ≤ lamMax * (Wᵀ * W).trace := by
  have hcol : ∀ j : Fin m,
      lamMin * ((fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j)) ≤
        (fun i ↦ W i j) ⬝ᵥ (K *ᵥ (fun i ↦ W i j)) ∧
      (fun i ↦ W i j) ⬝ᵥ (K *ᵥ (fun i ↦ W i j)) ≤
        lamMax * ((fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j)) := by
    intro j
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ W i j)
    let b := hK.eigenvectorBasis
    have hnorm_eq : (fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j) = ∑ i : Fin n, (b.repr x i) ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ∑ i : Fin n, (b.repr x i) ^ 2 := by
        rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have h2 : ‖x‖ ^ 2 = (fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, x, Real.norm_eq_abs, sq]
      rw [← h2, h1]
    have hquad_eq : (fun i ↦ W i j) ⬝ᵥ (K *ᵥ (fun i ↦ W i j)) =
        ∑ i : Fin n, hK.eigenvalues i * (b.repr x i) ^ 2 := by
      have hx : x = ∑ i : Fin n, (b.repr x i) • b i := (b.sum_repr x).symm
      have hKx : K.toEuclideanLin x = ∑ i : Fin n, (b.repr x i * hK.eigenvalues i) • b i := by
        conv_lhs => rw [hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, show K.toEuclideanLin (b i) = hK.eigenvalues i • b i by
          apply WithLp.ofLp_injective 2
          simpa [Matrix.toLpLin_apply, b] using hK.mulVec_eigenvectorBasis i, smul_smul]
      have hinn : (fun i ↦ W i j) ⬝ᵥ (K *ᵥ (fun i ↦ W i j)) = ⟪x, K.toEuclideanLin x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Matrix.toLpLin_apply, x, mul_comm]
      rw [hinn, hKx, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm, ← OrthonormalBasis.repr_apply_apply]
      ring
    rw [hnorm_eq, hquad_eq, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)⟩
  have htr1 : (Wᵀ * W).trace = ∑ j : Fin m, (fun i ↦ W i j) ⬝ᵥ (fun i ↦ W i j) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct]
  have htr2 : (Wᵀ * K * W).trace = ∑ j : Fin m, (fun i ↦ W i j) ⬝ᵥ (K *ᵥ (fun i ↦ W i j)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ k : Fin n, (∑ i : Fin n, W i j * K i k) * W k j
        = ∑ k : Fin n, ∑ i : Fin n, W i j * K i k * W k j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
      _ = ∑ i : Fin n, ∑ k : Fin n, W i j * K i k * W k j := Finset.sum_comm
      _ = ∑ i : Fin n, W i j * ∑ k : Fin n, K i k * W k j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htr1, htr2, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (hcol j).1, Finset.sum_le_sum fun j _ ↦ (hcol j).2⟩

/-- **Lemma 2 (`lem:TCA-VS-R-TCA`)**:
for symmetric `K ∈ ℝ^{n × n}` with eigenvalues in `[λ_min, λ_max]`, regularization `γ ≥ 0`,
and any `W ∈ ℝ^{n × m}`,
`L_{γ λ_min}(W) ≤ L̃_γ(W) ≤ L_{γ λ_max}(W)`. -/
theorem tca_vs_rtca_loss_bounds {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    {lamMin lamMax : ℝ} (hmin : ∀ i : Fin n, lamMin ≤ hK.eigenvalues i)
    (hmax : ∀ i : Fin n, hK.eigenvalues i ≤ lamMax)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (W : Matrix (Fin n) (Fin m) ℝ) :
    vanillaTcaLoss K ℓ (γ * lamMin) W ≤ regularizedTcaLoss K ℓ γ W ∧
      regularizedTcaLoss K ℓ γ W ≤ vanillaTcaLoss K ℓ (γ * lamMax) W := by
  have ⟨hlo, hhi⟩ := trace_transpose_mul_le_of_eigBounds hK hmin hmax W
  rw [vanillaTcaLoss_eq_add, vanillaTcaLoss_eq_add, regularizedTcaLoss_eq_add]
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hγ
    linarith
  · have h := mul_le_mul_of_nonneg_left hhi hγ
    linarith

/-- Optimality bracketing consequence of Lemma 2 (`theo:perf_RF_TCA` line 519):
if `W_min`, `W_R`, `W_max` minimize `L_{γ λ_min}`, `L̃_γ`, and `L_{γ λ_max}` respectively over
all TCA-feasible matrices `Wᵀ K H K W = I_m`, then
`L_{γ λ_min}(W_min) ≤ L̃_γ(W_R) ≤ L_{γ λ_max}(W_max)`. -/
theorem rtca_optimal_loss_bracket {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    {lamMin lamMax : ℝ} (hmin : ∀ i : Fin n, lamMin ≤ hK.eigenvalues i)
    (hmax : ∀ i : Fin n, hK.eigenvalues i ≤ lamMax)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {Wmin WR Wmax : Matrix (Fin n) (Fin m) ℝ}
    (hWR_feas : IsTcaFeasible K WR) (hWmax_feas : IsTcaFeasible K Wmax)
    (hWmin_opt : ∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
      vanillaTcaLoss K ℓ (γ * lamMin) Wmin ≤ vanillaTcaLoss K ℓ (γ * lamMin) W)
    (hWR_opt : ∀ W : Matrix (Fin n) (Fin m) ℝ, IsTcaFeasible K W →
      regularizedTcaLoss K ℓ γ WR ≤ regularizedTcaLoss K ℓ γ W) :
    vanillaTcaLoss K ℓ (γ * lamMin) Wmin ≤ regularizedTcaLoss K ℓ γ WR ∧
      regularizedTcaLoss K ℓ γ WR ≤ vanillaTcaLoss K ℓ (γ * lamMax) Wmax := by
  constructor
  · exact le_trans (hWmin_opt WR hWR_feas)
      (tca_vs_rtca_loss_bounds hK hmin hmax ℓ hγ WR).1
  · exact le_trans (hWR_opt Wmax hWmax_feas)
      (tca_vs_rtca_loss_bounds hK hmin hmax ℓ hγ Wmax).2

end Lemma2

/-! ### 6. R-TCA and RF-TCA Operator Identities (`eq:R_TCA_solution_eigen_sym`, `eq:RF_TCA_1`) -/

section OperatorIdentities

/-- Sherman–Morrison identity for the R-TCA operator (`eq:R_TCA_solution_eigen_sym`):
for positive definite `K` and `γ > 0`,
`H K (γ K + K ℓ ℓᵀ K)⁻¹ K H = A_R = γ⁻¹ H (K - K ℓ ℓᵀ K / (γ + ℓᵀ K ℓ)) H`. -/
theorem rTcaOperator_eq_inv_form {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    centeringMatrix n * K * (γ • K + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ * K * centeringMatrix n =
      rTcaOperator K ℓ γ := by
  have hKunit : IsUnit K := hK.isUnit
  have hKsym : K.IsSymm := hK.isHermitian.isSymm
  have hKinv_mul : K⁻¹ * K = 1 :=
    Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hKunit)
  have hKmul_inv : K * K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hKunit)
  have hquad_nn : 0 ≤ ℓ ⬝ᵥ (K *ᵥ ℓ) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK.posSemidef).2 ℓ
  have hden_pos : 0 < γ + ℓ ⬝ᵥ (K *ᵥ ℓ) := by linarith
  have hmid : K * (γ • K + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ * K =
      γ⁻¹ • schurTcaKernel K ℓ γ := by
    have hM_mul : (γ • K + K * Matrix.vecMulVec ℓ ℓ * K) *
        (K⁻¹ * (γ⁻¹ • schurTcaKernel K ℓ γ) * K⁻¹) = 1 := by
      rw [schurTcaKernel_eq_sub]
      have hsmul : (γ • K + K * Matrix.vecMulVec ℓ ℓ * K) *
          (K⁻¹ * (γ⁻¹ • (K - (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ))) * K⁻¹) =
          γ⁻¹ • ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) + K * Matrix.vecMulVec ℓ ℓ) *
            (1 - (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (K *ᵥ ℓ) ℓ)) := by
        have hv1 : Matrix.vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ) * K⁻¹ = Matrix.vecMulVec (K *ᵥ ℓ) ℓ := by
          rw [← mul_vecMulVec_mul_eq hKsym, Matrix.mul_assoc, hKmul_inv, Matrix.mul_one]
          ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc
          (γ • K + K * Matrix.vecMulVec ℓ ℓ * K) *
              (K⁻¹ * (γ⁻¹ • (K - (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))⁻¹ •
                Matrix.vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ))) * K⁻¹)
            = γ⁻¹ • (((γ • K + K * Matrix.vecMulVec ℓ ℓ * K) * K⁻¹) *
                ((K - (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (K *ᵥ ℓ) (K *ᵥ ℓ)) * K⁻¹)) := by
              simp [Matrix.mul_assoc]
          _ = γ⁻¹ • ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) + K * Matrix.vecMulVec ℓ ℓ) *
                (1 - (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (K *ᵥ ℓ) ℓ)) := by
              rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hKmul_inv, Matrix.mul_one,
                Matrix.sub_mul, Matrix.smul_mul, hKmul_inv, hv1]
      rw [hsmul]
      have hKv : K * Matrix.vecMulVec ℓ ℓ = Matrix.vecMulVec (K *ᵥ ℓ) ℓ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hvv : Matrix.vecMulVec (K *ᵥ ℓ) ℓ * Matrix.vecMulVec (K *ᵥ ℓ) ℓ =
          (ℓ ⬝ᵥ (K *ᵥ ℓ)) • Matrix.vecMulVec (K *ᵥ ℓ) ℓ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hKv]
      ext i j
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hvv, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul]
      field_simp [hγ.ne', hden_pos.ne']
      ring
    have hinv_eq : (γ • K + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ =
        K⁻¹ * (γ⁻¹ • schurTcaKernel K ℓ γ) * K⁻¹ :=
      Matrix.inv_eq_right_inv hM_mul
    rw [hinv_eq]
    calc
      K * (K⁻¹ * (γ⁻¹ • schurTcaKernel K ℓ γ) * K⁻¹) * K
        = (K * K⁻¹) * (γ⁻¹ • schurTcaKernel K ℓ γ) * (K⁻¹ * K) := by simp [Matrix.mul_assoc]
      _ = γ⁻¹ • schurTcaKernel K ℓ γ := by rw [hKmul_inv, hKinv_mul, Matrix.one_mul, Matrix.mul_one]
  rw [rTcaOperator_eq_smul]
  calc
    centeringMatrix n * K * (γ • K + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ * K * centeringMatrix n
      = centeringMatrix n * (K * (γ • K + K * Matrix.vecMulVec ℓ ℓ * K)⁻¹ * K) *
          centeringMatrix n := by simp [Matrix.mul_assoc]
    _ = centeringMatrix n * (γ⁻¹ • schurTcaKernel K ℓ γ) * centeringMatrix n := by rw [hmid]
    _ = γ⁻¹ • (centeringMatrix n * schurTcaKernel K ℓ γ * centeringMatrix n) := by
        simp

/-- Sherman–Morrison identity for the RF-TCA operator (`eq:def_A_RF`, `eq:RF_TCA_1`):
for any `Φ ∈ ℝ^{2N × n}`, `ℓ ∈ ℝ^n`, and `γ > 0`,
`H Φᵀ (Φ ℓ ℓᵀ Φᵀ + γ I_{2N})⁻¹ Φ H = A_RF = γ⁻¹ H (Φᵀ Φ - Φᵀ Φ ℓ ℓᵀ Φᵀ Φ / (γ + ℓᵀ Φᵀ Φ ℓ)) H`. -/
theorem rfTcaOperator_eq_inv_form {N n : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    centeringMatrix n * Φᵀ *
        (Φ * Matrix.vecMulVec ℓ ℓ * Φᵀ + γ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ *
        Φ * centeringMatrix n =
      rfTcaOperator Φ ℓ γ := by
  let u : Fin N ⊕ Fin N → ℝ := Φ *ᵥ ℓ
  have hquad : ℓ ⬝ᵥ ((Φᵀ * Φ) *ᵥ ℓ) = u ⬝ᵥ u := by
    dsimp only [u]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  have hden_pos : 0 < γ + u ⬝ᵥ u := by
    have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    linarith
  have hrank1 : Φ * Matrix.vecMulVec ℓ ℓ * Φᵀ = Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, u, Matrix.mulVec,
      dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hA : IsUnit (γ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero]
    exact pow_ne_zero _ hγ.ne'
  have hAinv : (γ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hγ.ne',
      one_smul]
  have hd : 1 + u ⬝ᵥ ((γ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ *ᵥ u) ≠ 0 := by
    rw [hAinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn : 0 ≤ γ⁻¹ * (u ⬝ᵥ u) := mul_nonneg (inv_nonneg.mpr hγ.le)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i))
    linarith
  have hinv : (Φ * Matrix.vecMulVec ℓ ℓ * Φᵀ +
      γ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ =
      γ⁻¹ • ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) -
        (γ + u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u) := by
    rw [add_comm, hrank1, Matrix.sherman_morrison_inv hA hd, hAinv]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply,
      smul_eq_mul, dotProduct_smul]
    have hden : 1 + γ⁻¹ * (u ⬝ᵥ u) = γ⁻¹ * (γ + u ⬝ᵥ u) := by field_simp [hγ.ne']
    rw [hden]
    field_simp [hγ.ne', hden_pos.ne']
  have hmid : Φᵀ * ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) -
      (γ + u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u) * Φ = schurTcaKernel (Φᵀ * Φ) ℓ γ := by
    rw [schurTcaKernel_eq_sub]
    rw [hquad, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, u]
    have hl : (Φᵀ * Φ) *ᵥ ℓ = Φᵀ *ᵥ (Φ *ᵥ ℓ) := (Matrix.mulVec_mulVec ℓ Φᵀ Φ).symm
    change ∑ k : Fin N ⊕ Fin N, (∑ r : Fin N ⊕ Fin N, Φ r i * ((Φ *ᵥ ℓ) r * (Φ *ᵥ ℓ) k)) * Φ k j =
      ((Φᵀ * Φ) *ᵥ ℓ) i * ((Φᵀ * Φ) *ᵥ ℓ) j
    rw [hl]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [rfTcaOperator_eq_rTcaOperator, rTcaOperator_eq_smul]
  rw [hinv]
  calc
    centeringMatrix n * Φᵀ *
        (γ⁻¹ • ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) -
          (γ + u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u)) * Φ * centeringMatrix n
      = γ⁻¹ • (centeringMatrix n *
          (Φᵀ * ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) -
            (γ + u ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u u) * Φ) * centeringMatrix n) := by
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = γ⁻¹ • (centeringMatrix n * schurTcaKernel (Φᵀ * Φ) ℓ γ * centeringMatrix n) := by
        rw [hmid]

end OperatorIdentities

/-! ### 7. Remark 3 (`rem:regu_vanilla_TCA`): Regularization Scaling of Vanilla TCA -/

section Remark3

/-- For symmetric `K`, `K² ℓ` is an eigenvector of the rank-one matrix
`M = (γ + ℓᵀ K² ℓ)⁻¹ • (K² ℓ)(K² ℓ)ᵀ` with eigenvalue `(ℓᵀ K⁴ ℓ) / (γ + ℓᵀ K² ℓ)`, and `M`
vanishes on `(K² ℓ)ᗮ` (`rem:regu_vanilla_TCA`). -/
theorem rankOne_tca_eigen {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    (ℓ : Fin n → ℝ) (γ : ℝ) :
    let K2 := K * K
    let M := (γ + ℓ ⬝ᵥ (K2 *ᵥ ℓ))⁻¹ • Matrix.vecMulVec (K2 *ᵥ ℓ) (K2 *ᵥ ℓ)
    M *ᵥ (K2 *ᵥ ℓ) = ((ℓ ⬝ᵥ ((K2 * K2) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ (K2 *ᵥ ℓ))) • (K2 *ᵥ ℓ) ∧
      ∀ v : Fin n → ℝ, (K2 *ᵥ ℓ) ⬝ᵥ v = 0 → M *ᵥ v = 0 := by
  dsimp only
  have hK2sym : (K * K).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hK]
  have hdot : ((K * K) *ᵥ ℓ) ⬝ᵥ ((K * K) *ᵥ ℓ) = ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK2sym, Matrix.mulVec_mulVec,
      dotProduct_comm]
  constructor
  · ext i
    simp only [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Pi.smul_apply, smul_eq_mul,
      op_smul_eq_mul, hdot, div_eq_inv_mul]
    ring
  · intro v hv
    ext i
    simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hv]

/-- **Remark 3 (`rem:regu_vanilla_TCA`, `eq:regu_vanilla_TCA`)**:
for symmetric PSD `K` with eigenvalues in `[λ_min, λ_max]` (`0 ≤ λ_min`), label vector
`ℓ = tcaLabelVec isSource` with `n_S, n_T > 0`, and `γ > 0`:
`λ_min⁴ n / (γ n_S n_T + λ_min² n) ≤ (ℓᵀ K⁴ ℓ) / (γ + ℓᵀ K² ℓ)` and
`(ℓᵀ K⁴ ℓ) / (γ + ℓᵀ K² ℓ) ≤ λ_max⁴ n / (γ n_S n_T + λ_max² n)`. -/
theorem rem_regu_vanilla_tca_bounds {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    {lamMin lamMax : ℝ} (hmin_nn : 0 ≤ lamMin)
    (hmin : ∀ i : Fin n, lamMin ≤ hK.eigenvalues i)
    (hmax : ∀ i : Fin n, hK.eigenvalues i ≤ lamMax)
    {isSource : Fin n → Bool} (hS : 0 < sourceCount isSource) (hT : 0 < targetCount isSource)
    {γ : ℝ} (hγ : 0 < γ) :
    let ℓ := tcaLabelVec isSource
    let nS : ℝ := sourceCount isSource
    let nT : ℝ := targetCount isSource
    lamMin ^ 4 * (n : ℝ) / (γ * nS * nT + lamMin ^ 2 * (n : ℝ)) ≤
        (ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) ∧
      (ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) ≤
        lamMax ^ 4 * (n : ℝ) / (γ * nS * nT + lamMax ^ 2 * (n : ℝ)) := by
  dsimp only
  let ℓ := tcaLabelVec isSource
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ℓ
  let b := hK.eigenvectorBasis
  have hKsym : K.IsSymm := hK.isSymm
  have hnorm2 : ℓ ⬝ᵥ ℓ = ∑ i : Fin n, (b.repr x i) ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ∑ i : Fin n, (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖x‖ ^ 2 = ℓ ⬝ᵥ ℓ := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, x, Real.norm_eq_abs, sq]
    rw [← h2, h1]
  have hKmul : ∀ (k : ℕ) (i : Fin n),
      (K ^ k).toEuclideanLin (b i) = (hK.eigenvalues i ^ k) • b i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', show (K * K ^ k).toEuclideanLin (b i) =
          K.toEuclideanLin ((K ^ k).toEuclideanLin (b i)) by
        apply WithLp.ofLp_injective 2
        simp]
      rw [ih, map_smul, show K.toEuclideanLin (b i) = hK.eigenvalues i • b i by
        apply WithLp.ofLp_injective 2
        simpa [Matrix.toLpLin_apply, b] using hK.mulVec_eigenvectorBasis i, smul_smul,
        pow_succ', mul_comm]
  have hpow_quad : ∀ k : ℕ, ℓ ⬝ᵥ ((K ^ k) *ᵥ ℓ) =
      ∑ i : Fin n, hK.eigenvalues i ^ k * (b.repr x i) ^ 2 := by
    intro k
    have hx : x = ∑ i : Fin n, (b.repr x i) • b i := (b.sum_repr x).symm
    have hKx : (K ^ k).toEuclideanLin x =
        ∑ i : Fin n, (b.repr x i * hK.eigenvalues i ^ k) • b i := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hKmul k i, smul_smul]
    have hinn : ℓ ⬝ᵥ ((K ^ k) *ᵥ ℓ) = ⟪x, (K ^ k).toEuclideanLin x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
      simp [dotProduct, x, mul_comm]
    rw [hinn, hKx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← OrthonormalBasis.repr_apply_apply]
    ring
  have hK2 : ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) = ∑ i : Fin n, hK.eigenvalues i ^ 2 * (b.repr x i) ^ 2 := by
    simpa [pow_two] using hpow_quad 2
  have hK4 : ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ) =
      ∑ i : Fin n, hK.eigenvalues i ^ 4 * (b.repr x i) ^ 2 := by
    have h4 : K * K * (K * K) = K ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
    rw [h4]
    exact hpow_quad 4
  have hq2_nn : 0 ≤ ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) := by
    rw [hK2]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq2_lo : lamMin ^ 2 * (ℓ ⬝ᵥ ℓ) ≤ ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) := by
    rw [hK2, hnorm2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hmin i]
  have hq2_hi : ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) ≤ lamMax ^ 2 * (ℓ ⬝ᵥ ℓ) := by
    rw [hK2, hnorm2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi_nn : 0 ≤ hK.eigenvalues i := le_trans hmin_nn (hmin i)
    nlinarith [hmax i]
  have hq4_lo : lamMin ^ 2 * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) ≤ ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ) := by
    rw [hK4, hK2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_nn : 0 ≤ hK.eigenvalues i := le_trans hmin_nn (hmin i)
    have hsq : lamMin ^ 2 ≤ hK.eigenvalues i ^ 2 := by nlinarith [hmin i]
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (hK.eigenvalues i))
      (sq_nonneg (b.repr x i)))
    nlinarith
  have hq4_hi : ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ) ≤ lamMax ^ 2 * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) := by
    rw [hK4, hK2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_nn : 0 ≤ hK.eigenvalues i := le_trans hmin_nn (hmin i)
    have hsq : hK.eigenvalues i ^ 2 ≤ lamMax ^ 2 := by nlinarith [hmax i]
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (hK.eigenvalues i))
      (sq_nonneg (b.repr x i)))
    nlinarith
  have hℓ2 : ℓ ⬝ᵥ ℓ = (n : ℝ) / ((sourceCount isSource : ℝ) * (targetCount isSource : ℝ)) :=
    tcaLabelVec_dotProduct_self hS hT
  have hSpos : (0 : ℝ) < (sourceCount isSource : ℝ) := Nat.cast_pos.mpr hS
  have hTpos : (0 : ℝ) < (targetCount isSource : ℝ) := Nat.cast_pos.mpr hT
  have hden1 : 0 < γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) := by linarith
  have hden_min : 0 < γ * (sourceCount isSource : ℝ) * (targetCount isSource : ℝ) +
      lamMin ^ 2 * (n : ℝ) := by positivity
  have hden_max : 0 < γ * (sourceCount isSource : ℝ) * (targetCount isSource : ℝ) +
      lamMax ^ 2 * (n : ℝ) := by positivity
  have hfrac_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / (γ + a) ≤ b / (γ + b) := by
    intro a b ha hab
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  constructor
  · have hstep1 := hfrac_mono (mul_nonneg (sq_nonneg lamMin) (by rw [hℓ2]; positivity)) hq2_lo
    have hrew : lamMin ^ 2 * (lamMin ^ 2 * (ℓ ⬝ᵥ ℓ) / (γ + lamMin ^ 2 * (ℓ ⬝ᵥ ℓ))) =
        lamMin ^ 4 * (n : ℝ) /
          (γ * (sourceCount isSource : ℝ) * (targetCount isSource : ℝ) + lamMin ^ 2 * (n : ℝ)) := by
      rw [hℓ2]
      field_simp [hSpos.ne', hTpos.ne', hden_min.ne']
    calc
      lamMin ^ 4 * (n : ℝ) /
          (γ * (sourceCount isSource : ℝ) * (targetCount isSource : ℝ) + lamMin ^ 2 * (n : ℝ))
        = lamMin ^ 2 * (lamMin ^ 2 * (ℓ ⬝ᵥ ℓ) / (γ + lamMin ^ 2 * (ℓ ⬝ᵥ ℓ))) := hrew.symm
      _ ≤ lamMin ^ 2 * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))) :=
          mul_le_mul_of_nonneg_left hstep1 (sq_nonneg lamMin)
      _ = (lamMin ^ 2 * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) := by ring
      _ ≤ (ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) :=
          div_le_div_of_nonneg_right hq4_lo hden1.le
  · have hstep1 := hfrac_mono hq2_nn hq2_hi
    have hrew : lamMax ^ 2 * (lamMax ^ 2 * (ℓ ⬝ᵥ ℓ) / (γ + lamMax ^ 2 * (ℓ ⬝ᵥ ℓ))) =
        lamMax ^ 4 * (n : ℝ) /
          (γ * (sourceCount isSource : ℝ) * (targetCount isSource : ℝ) + lamMax ^ 2 * (n : ℝ)) := by
      rw [hℓ2]
      field_simp [hSpos.ne', hTpos.ne', hden_max.ne']
    calc
      (ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))
        ≤ (lamMax ^ 2 * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) :=
          div_le_div_of_nonneg_right hq4_hi hden1.le
      _ = lamMax ^ 2 * (ℓ ⬝ᵥ ((K * K) *ᵥ ℓ) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ))) := by ring
      _ ≤ lamMax ^ 2 * (lamMax ^ 2 * (ℓ ⬝ᵥ ℓ) / (γ + lamMax ^ 2 * (ℓ ⬝ᵥ ℓ))) :=
          mul_le_mul_of_nonneg_left hstep1 (sq_nonneg lamMax)
      _ = lamMax ^ 4 * (n : ℝ) /
            (γ * (sourceCount isSource : ℝ) * (targetCount isSource : ℝ) +
              lamMax ^ 2 * (n : ℝ)) := hrew

/-- Counterexample showing the "only if `γ = Θ(n⁻¹)`" clause of Remark 3 item 1
(`rem:regu_vanilla_TCA`) is false for `γ = o(n⁻¹)`: for balanced `n_S = n_T = m`, `n = 2 m`,
`K = I_{2m}` (with `λ_min = λ_max = 1`), and `γ_m = 1 / m²` (`m * γ_m → 0`), the rank-one
eigenvalue stays uniformly in `[1/2, 1]` (hence `Θ(1)`). The true necessary and sufficient
condition for `γ ≥ 0` is `γ = O(n⁻¹)` (balanced) and `γ = O(1)` (unbalanced). -/
theorem rem_regu_vanilla_tca_only_if_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let n := 2 * m
    let K : Matrix (Fin n) (Fin n) ℝ := 1
    let isSource : Fin n → Bool := fun i ↦ decide ((i : ℕ) < m)
    let ℓ := tcaLabelVec isSource
    let γ : ℝ := ((m : ℝ) ^ 2)⁻¹
    0 < γ ∧ γ * (n : ℝ) = 2 / (m : ℝ) ∧
      (1 / 2 : ℝ) ≤ (ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) ∧
      (ℓ ⬝ᵥ ((K * K * (K * K)) *ᵥ ℓ)) / (γ + ℓ ⬝ᵥ ((K * K) *ᵥ ℓ)) ≤ 1 := by
  dsimp only
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS : sourceCount (fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m)) = m := by
    rw [sourceCount_eq_card]
    have hbij : (Finset.univ.filter fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m) = true).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨(i : ℕ), by
          simpa using (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
      intro j _
      exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
    simpa using hbij
  have hT : targetCount (fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m)) = m := by
    have hsum := sourceCount_add_targetCount (fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m))
    omega
  have hdot := tcaLabelVec_dotProduct_self
    (isSource := fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m)) (by omega) (by omega)
  rw [hS, hT] at hdot
  have hdot' : tcaLabelVec (fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m)) ⬝ᵥ
      tcaLabelVec (fun i : Fin (2 * m) ↦ decide ((i : ℕ) < m)) = 2 / (m : ℝ) := by
    rw [hdot, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hmpos.ne']
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · push_cast; field_simp [hmpos.ne']
  · simp only [Matrix.mul_one, Matrix.one_mulVec, hdot']
    have hden : 0 < ((m : ℝ) ^ 2)⁻¹ + 2 / (m : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hinv : ((m : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) := by
      rw [one_div, inv_le_inv₀ (by positivity) hmpos]
      nlinarith
    have h2 : (1 : ℝ) * (((m : ℝ) ^ 2)⁻¹ + 2 / (m : ℝ)) ≤ 2 * (2 / (m : ℝ)) := by
      have : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by gcongr; norm_num
      linarith
    linarith
  · simp only [Matrix.mul_one, Matrix.one_mulVec, hdot']
    exact (div_le_one (by positivity)).mpr (by linarith [inv_nonneg.mpr (sq_nonneg (m : ℝ))])

end Remark3

/-! ### 8. Variational Schur-Complement Perturbation Bound and Proof-Step Counterexample -/

section SchurPerturbation

/-- Variational identity for `schurTcaKernel`: for `M.PosSemidef`, `γ > 0`, and any `u, ℓ ∈ ℝ^n`,
`uᵀ f_γ(M) u ≤ (u - t ℓ)ᵀ M (u - t ℓ) + γ t²` for all `t ∈ ℝ`, with equality at
`t* = (ℓᵀ M u) / (γ + ℓᵀ M ℓ)`. -/
theorem schurTcaKernel_quad_le_variational {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ℓ u : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    u ⬝ᵥ (schurTcaKernel M ℓ γ *ᵥ u) ≤
      (u - t • ℓ) ⬝ᵥ (M *ᵥ (u - t • ℓ)) + γ * t ^ 2 := by
  have hMsym : M.IsSymm := hM.isHermitian.isSymm
  have hll_nn : 0 ≤ ℓ ⬝ᵥ (M *ᵥ ℓ) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 ℓ
  have hden : 0 < γ + ℓ ⬝ᵥ (M *ᵥ ℓ) := by linarith
  have hsym_dot : u ⬝ᵥ (M *ᵥ ℓ) = ℓ ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
  have hexpand : (u - t • ℓ) ⬝ᵥ (M *ᵥ (u - t • ℓ)) + γ * t ^ 2 =
      u ⬝ᵥ (M *ᵥ u) - 2 * t * (ℓ ⬝ᵥ (M *ᵥ u)) + (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) * t ^ 2 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsym_dot, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hschur : u ⬝ᵥ (schurTcaKernel M ℓ γ *ᵥ u) =
      u ⬝ᵥ (M *ᵥ u) - (ℓ ⬝ᵥ (M *ᵥ u)) ^ 2 / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) := by
    rw [schurTcaKernel_eq_sub]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_mul]
    have h1 : (M *ᵥ ℓ) ⬝ᵥ u = ℓ ⬝ᵥ (M *ᵥ u) := by rw [dotProduct_comm, hsym_dot]
    have h2 : u ⬝ᵥ (M *ᵥ ℓ) = ℓ ⬝ᵥ (M *ᵥ u) := hsym_dot
    rw [h1, h2]
    ring
  rw [hexpand, hschur]
  have hcomp : u ⬝ᵥ (M *ᵥ u) - 2 * t * (ℓ ⬝ᵥ (M *ᵥ u)) + (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) * t ^ 2 -
      (u ⬝ᵥ (M *ᵥ u) - (ℓ ⬝ᵥ (M *ᵥ u)) ^ 2 / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))) =
      (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) * (t - (ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))) ^ 2 := by
    field_simp [hden.ne']
    ring
  have hnn : 0 ≤ (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) *
      (t - (ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))) ^ 2 := mul_nonneg hden.le (sq_nonneg _)
  linarith

/-- Attainment of the variational minimum in `schurTcaKernel_quad_le_variational`. -/
theorem schurTcaKernel_quad_eq_variational_opt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ℓ u : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    let t := (ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))
    u ⬝ᵥ (schurTcaKernel M ℓ γ *ᵥ u) = (u - t • ℓ) ⬝ᵥ (M *ᵥ (u - t • ℓ)) + γ * t ^ 2 := by
  dsimp only
  have hMsym : M.IsSymm := hM.isHermitian.isSymm
  have hll_nn : 0 ≤ ℓ ⬝ᵥ (M *ᵥ ℓ) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 ℓ
  have hden : 0 < γ + ℓ ⬝ᵥ (M *ᵥ ℓ) := by linarith
  have hsym_dot : u ⬝ᵥ (M *ᵥ ℓ) = ℓ ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
  rw [schurTcaKernel_eq_sub]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_mul,
    Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    show (M *ᵥ ℓ) ⬝ᵥ u = ℓ ⬝ᵥ (M *ᵥ u) by rw [dotProduct_comm, hsym_dot], hsym_dot,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [hden.ne']
  ring

/-- `schurTcaKernel M ℓ γ` is positive semidefinite for `M.PosSemidef` and `γ > 0`. -/
theorem schurTcaKernel_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (schurTcaKernel M ℓ γ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨schurTcaKernel_isHermitian hM.isHermitian ℓ γ, fun u ↦ ?_⟩
  simp only [star_trivial]
  rw [schurTcaKernel_quad_eq_variational_opt hM ℓ u hγ]
  have h1 : 0 ≤ (u - ((ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))) • ℓ) ⬝ᵥ
      (M *ᵥ (u - ((ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))) • ℓ)) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _
  exact add_nonneg h1 (mul_nonneg hγ.le (sq_nonneg _))

/-- Quadratic form upper bound `uᵀ f_γ(M) u ≤ uᵀ M u` for `M.PosSemidef`, `γ > 0`. -/
theorem schurTcaKernel_quad_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ℓ u : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    u ⬝ᵥ (schurTcaKernel M ℓ γ *ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) := by
  simpa using schurTcaKernel_quad_le_variational hM ℓ u hγ 0

/-- Cauchy–Schwarz bound on the PSD bilinear form `|ℓᵀ M u|² ≤ (ℓᵀ M ℓ) * (uᵀ M u)`. -/
private lemma psd_cauchy_schwarz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (ℓ u : Fin n → ℝ) :
    (ℓ ⬝ᵥ (M *ᵥ u)) ^ 2 ≤ (ℓ ⬝ᵥ (M *ᵥ ℓ)) * (u ⬝ᵥ (M *ᵥ u)) := by
  have hMsym : M.IsSymm := hM.isHermitian.isSymm
  have hsym : u ⬝ᵥ (M *ᵥ ℓ) = ℓ ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ (u + t • ℓ) ⬝ᵥ (M *ᵥ (u + t • ℓ)) := fun t ↦ by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (u + t • ℓ)
  have hpoly : ∀ t : ℝ, 0 ≤ (ℓ ⬝ᵥ (M *ᵥ ℓ)) * t ^ 2 + 2 * (ℓ ⬝ᵥ (M *ᵥ u)) * t + u ⬝ᵥ (M *ᵥ u) := by
    intro t
    have ht := hquad t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsym, smul_eq_mul,
      smul_eq_mul, smul_eq_mul] at ht
    linarith
  set a := ℓ ⬝ᵥ (M *ᵥ ℓ)
  set b := ℓ ⬝ᵥ (M *ᵥ u)
  set c := u ⬝ᵥ (M *ᵥ u)
  have ha : 0 ≤ a := by
    simpa [a, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 ℓ
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hb
      have h := hpoly (-(c + 1) / (2 * b))
      rw [← ha0, zero_mul, zero_add] at h
      have hsimp : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp [hb]
      rw [hsimp] at h
      linarith
    rw [hb0, zero_pow (by norm_num), ← ha0, zero_mul]
  · have h := hpoly (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']
      ring
    rw [hsimp] at h
    have hmul := mul_nonneg ha_pos.le h
    have : a * (c - b ^ 2 / a) = a * c - b ^ 2 := by field_simp [ha_pos.ne']
    linarith

/-- Quadratic form bound `|vᵀ A v| ≤ ‖A‖₂ (vᵀ v)` for any matrix `A ∈ ℝ^{n × n}`. -/
theorem abs_dotProduct_mulVec_le_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖ * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hnorm_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, x, Real.norm_eq_abs, sq]
  have hinn : v ⬝ᵥ (A *ᵥ v) = ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, x, mul_comm]
  rw [hinn]
  have h1 := abs_real_inner_le_norm x ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) x)
  have h2 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) x‖ ≤ ‖A‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x
  calc
    |⟪x, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x⟫_ℝ|
      ≤ ‖x‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) x‖ := h1
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring
    _ = ‖A‖ * (v ⬝ᵥ v) := by rw [hnorm_sq]

/-- For a real symmetric matrix `A`, if `|uᵀ A u| ≤ C (uᵀ u)` for every vector `u`, then
`‖A‖₂ ≤ C` (for `0 ≤ C`). -/
theorem norm_le_of_abs_dotProduct_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : Fin n → ℝ, |u ⬝ᵥ (A *ᵥ u)| ≤ C * (u ⬝ᵥ u)) :
    ‖A‖ ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim A 0, norm_zero]; exact hC
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin n ↦ ‖hA.eigenvalues j‖₊)
    have hnorm : ‖A‖ = |hA.eigenvalues i| := by
      rw [hA.l2_opNorm_eq_norm_eigenvalues, Pi.norm_def,
        ← Finset.sup'_eq_sup Finset.univ_nonempty, hi]
      simp [Real.norm_eq_abs]
    let v : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
    have hvdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv1, one_pow] at h
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
    have hveig : A *ᵥ v.ofLp = hA.eigenvalues i • v.ofLp := hA.mulVec_eigenvectorBasis i
    have hquad : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = hA.eigenvalues i := by
      rw [hveig, dotProduct_smul, hvdot, smul_eq_mul, mul_one]
    have h := hbound v.ofLp
    rw [hquad, hvdot, mul_one] at h
    rwa [hnorm]

/-- **Exact Linear Schur-Complement Perturbation Bound**:
for all PSD `K, Khat ∈ ℝ^{n × n}`, `ℓ ∈ ℝ^n`, and `γ > 0`:
`‖f_γ(Khat) - f_γ(K)‖₂ ≤ (2 + ‖ℓ‖₂² ‖K‖₂ / γ) * ‖Khat - K‖₂`.
This gives the sharp dependence on `κ = ‖ℓ‖₂² ‖K‖₂ / γ` missing from Corollary 1
(`coro:RF_TCA_concentration`). -/
theorem norm_schurTcaKernel_sub_le {n : ℕ} {K Khat : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hKhat : Khat.PosSemidef) (ℓ : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ‖schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ‖ ≤
      (2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ‖Khat - K‖ := by
  have hdiff_sym : (schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ).IsHermitian :=
    (schurTcaKernel_isHermitian hKhat.isHermitian ℓ γ).sub
      (schurTcaKernel_isHermitian hK.isHermitian ℓ γ)
  have hℓ2_nn : 0 ≤ ℓ ⬝ᵥ ℓ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ℓ i)
  have hC_nn : 0 ≤ (2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ‖Khat - K‖ :=
    mul_nonneg (by positivity) (norm_nonneg _)
  apply norm_le_of_abs_dotProduct_mulVec_le hdiff_sym hC_nn
  intro u
  have hu2_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  -- Helper: bound `‖u - t*(M) ℓ‖₂² ≤ (2 + ‖ℓ‖₂² ‖M‖₂ / (2 γ)) ‖u‖₂²`
  have ht_bound : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef),
      let t := (ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))
      (u - t • ℓ) ⬝ᵥ (u - t • ℓ) ≤ (2 + (ℓ ⬝ᵥ ℓ) * ‖M‖ / (2 * γ)) * (u ⬝ᵥ u) := by
    intro M hM t
    have hll_nn : 0 ≤ ℓ ⬝ᵥ (M *ᵥ ℓ) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 ℓ
    have huu_nn : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 u
    have huu_le : u ⬝ᵥ (M *ᵥ u) ≤ ‖M‖ * (u ⬝ᵥ u) :=
      le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm M u)
    have hcs := psd_cauchy_schwarz hM ℓ u
    have hden_pos : 0 < γ + ℓ ⬝ᵥ (M *ᵥ ℓ) := by linarith
    have hamgm : 4 * γ * (ℓ ⬝ᵥ (M *ᵥ ℓ)) ≤ (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) ^ 2 := by
      nlinarith [sq_nonneg (γ - ℓ ⬝ᵥ (M *ᵥ ℓ))]
    have ht2 : t ^ 2 ≤ ‖M‖ * (u ⬝ᵥ u) / (4 * γ) := by
      change ((ℓ ⬝ᵥ (M *ᵥ u)) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ))) ^ 2 ≤ ‖M‖ * (u ⬝ᵥ u) / (4 * γ)
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by positivity)]
      have h1 : (ℓ ⬝ᵥ (M *ᵥ u)) ^ 2 * (4 * γ) ≤
          (ℓ ⬝ᵥ (M *ᵥ ℓ)) * (u ⬝ᵥ (M *ᵥ u)) * (4 * γ) :=
        mul_le_mul_of_nonneg_right hcs (by positivity)
      have h2 : (ℓ ⬝ᵥ (M *ᵥ ℓ)) * (u ⬝ᵥ (M *ᵥ u)) * (4 * γ) ≤
          (ℓ ⬝ᵥ (M *ᵥ ℓ)) * (‖M‖ * (u ⬝ᵥ u)) * (4 * γ) := by
        have := mul_le_mul_of_nonneg_left huu_le hll_nn
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h3 : (ℓ ⬝ᵥ (M *ᵥ ℓ)) * (‖M‖ * (u ⬝ᵥ u)) * (4 * γ) =
          (4 * γ * (ℓ ⬝ᵥ (M *ᵥ ℓ))) * (‖M‖ * (u ⬝ᵥ u)) := by ring
      have h4 : (4 * γ * (ℓ ⬝ᵥ (M *ᵥ ℓ))) * (‖M‖ * (u ⬝ᵥ u)) ≤
          (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) ^ 2 * (‖M‖ * (u ⬝ᵥ u)) :=
        mul_le_mul_of_nonneg_right hamgm (mul_nonneg (norm_nonneg M) hu2_nn)
      linarith
    have hpara : (u - t • ℓ) ⬝ᵥ (u - t • ℓ) ≤ 2 * (u ⬝ᵥ u) + 2 * t ^ 2 * (ℓ ⬝ᵥ ℓ) := by
      have hnonneg : 0 ≤ (u + t • ℓ) ⬝ᵥ (u + t • ℓ) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        at hnonneg
      rw [dotProduct_comm ℓ u] at hnonneg ⊢
      linarith
    have hterm : 2 * t ^ 2 * (ℓ ⬝ᵥ ℓ) ≤ (ℓ ⬝ᵥ ℓ) * ‖M‖ / (2 * γ) * (u ⬝ᵥ u) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht2 (by norm_num : (0 : ℝ) ≤ 2)) hℓ2_nn
      calc
        2 * t ^ 2 * (ℓ ⬝ᵥ ℓ)
          ≤ 2 * (‖M‖ * (u ⬝ᵥ u) / (4 * γ)) * (ℓ ⬝ᵥ ℓ) := h
        _ = (ℓ ⬝ᵥ ℓ) * ‖M‖ / (2 * γ) * (u ⬝ᵥ u) := by field_simp [hγ.ne']; ring
    linarith
  rw [Matrix.sub_mulVec, dotProduct_sub, abs_le]
  constructor
  · -- Lower bound: `-(C ‖Khat - K‖ ‖u‖²) ≤ uᵀ f_γ(Khat) u - uᵀ f_γ(K) u`
    suffices h : u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u) - u ⬝ᵥ (schurTcaKernel Khat ℓ γ *ᵥ u) ≤
        (2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ‖Khat - K‖ * (u ⬝ᵥ u) by linarith
    rcases le_or_gt ‖Khat - K‖ ‖K‖ with hsmall | hlarge
    · let t₂ := (ℓ ⬝ᵥ (Khat *ᵥ u)) / (γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ))
      have hup := schurTcaKernel_quad_le_variational hK ℓ u hγ t₂
      have heq := schurTcaKernel_quad_eq_variational_opt hKhat ℓ u hγ
      have hdiff : u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u) - u ⬝ᵥ (schurTcaKernel Khat ℓ γ *ᵥ u) ≤
          (u - t₂ • ℓ) ⬝ᵥ ((K - Khat) *ᵥ (u - t₂ • ℓ)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
        linarith
      have hnorm_sub : ‖K - Khat‖ = ‖Khat - K‖ := norm_sub_rev K Khat
      have hq := le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm (K - Khat) (u - t₂ • ℓ))
      rw [hnorm_sub] at hq
      have hKhat_le : ‖Khat‖ ≤ 2 * ‖K‖ := by
        have htri := norm_add_le (Khat - K) K
        rw [sub_add_cancel] at htri
        linarith
      have ht2 := ht_bound hKhat
      have hcoef : 2 + (ℓ ⬝ᵥ ℓ) * ‖Khat‖ / (2 * γ) ≤ 2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ := by
        have h1 : (ℓ ⬝ᵥ ℓ) * ‖Khat‖ / (2 * γ) ≤ (ℓ ⬝ᵥ ℓ) * (2 * ‖K‖) / (2 * γ) := by
          gcongr
        have h2 : (ℓ ⬝ᵥ ℓ) * (2 * ‖K‖) / (2 * γ) = (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ := by
          field_simp [hγ.ne']
        linarith
      calc
        u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u) - u ⬝ᵥ (schurTcaKernel Khat ℓ γ *ᵥ u)
          ≤ ‖Khat - K‖ * ((u - t₂ • ℓ) ⬝ᵥ (u - t₂ • ℓ)) := le_trans hdiff hq
        _ ≤ ‖Khat - K‖ * ((2 + (ℓ ⬝ᵥ ℓ) * ‖Khat‖ / (2 * γ)) * (u ⬝ᵥ u)) :=
            mul_le_mul_of_nonneg_left ht2 (norm_nonneg _)
        _ ≤ ‖Khat - K‖ * ((2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * (u ⬝ᵥ u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hu2_nn) (norm_nonneg _)
        _ = (2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ‖Khat - K‖ * (u ⬝ᵥ u) := by ring
    · -- Case `‖Khat - K‖ > ‖K‖`: use `0 ≤ f_γ(Khat)` and `f_γ(K) ≤ K`
      have hfhat_nn : 0 ≤ u ⬝ᵥ (schurTcaKernel Khat ℓ γ *ᵥ u) := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (schurTcaKernel_posSemidef hKhat ℓ hγ)).2 u
      have hfK_le : u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u) ≤ ‖K‖ * (u ⬝ᵥ u) :=
        le_trans (schurTcaKernel_quad_le hK ℓ u hγ)
          (le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm K u))
      have hcoef1 : 1 ≤ 2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ := by
        have : 0 ≤ (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ := by positivity
        linarith
      have h1 : ‖K‖ * (u ⬝ᵥ u) ≤ ‖Khat - K‖ * (u ⬝ᵥ u) :=
        mul_le_mul_of_nonneg_right hlarge.le hu2_nn
      have h2 : ‖Khat - K‖ * (u ⬝ᵥ u) ≤ (2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ‖Khat - K‖ * (u ⬝ᵥ u) := by
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (Khat - K)]) hu2_nn
      linarith
  · -- Upper bound: `uᵀ f_γ(Khat) u - uᵀ f_γ(K) u ≤ C ‖Khat - K‖ ‖u‖²`
    let t₁ := (ℓ ⬝ᵥ (K *ᵥ u)) / (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))
    have hup := schurTcaKernel_quad_le_variational hKhat ℓ u hγ t₁
    have heq := schurTcaKernel_quad_eq_variational_opt hK ℓ u hγ
    have hdiff : u ⬝ᵥ (schurTcaKernel Khat ℓ γ *ᵥ u) - u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u) ≤
        (u - t₁ • ℓ) ⬝ᵥ ((Khat - K) *ᵥ (u - t₁ • ℓ)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    have hq := le_trans (le_abs_self _) (abs_dotProduct_mulVec_le_norm (Khat - K) (u - t₁ • ℓ))
    have ht1 := ht_bound hK
    have hcoef : 2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / (2 * γ) ≤ 2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ := by
      have hnn : 0 ≤ (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ := by positivity
      have hdiv : (ℓ ⬝ᵥ ℓ) * ‖K‖ / (2 * γ) = ((ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) / 2 := by ring
      linarith
    calc
      u ⬝ᵥ (schurTcaKernel Khat ℓ γ *ᵥ u) - u ⬝ᵥ (schurTcaKernel K ℓ γ *ᵥ u)
        ≤ ‖Khat - K‖ * ((u - t₁ • ℓ) ⬝ᵥ (u - t₁ • ℓ)) := le_trans hdiff hq
      _ ≤ ‖Khat - K‖ * ((2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / (2 * γ)) * (u ⬝ᵥ u)) :=
          mul_le_mul_of_nonneg_left ht1 (norm_nonneg _)
      _ ≤ ‖Khat - K‖ * ((2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * (u ⬝ᵥ u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hu2_nn) (norm_nonneg _)
      _ = (2 + (ℓ ⬝ᵥ ℓ) * ‖K‖ / γ) * ‖Khat - K‖ * (u ⬝ᵥ u) := by ring

/-- Concrete `2 × 2` PSD counterexample refuting the proof step in Corollary 1 (`eq:part1_norm`,
line 1721): `‖(K̂ - K) ℓ ℓᵀ K̂‖₂ ≤ ‖K̂ - K‖₂ * (ℓᵀ K̂ ℓ)` fails, and the ratio
`‖f_γ(K̂) - f_γ(K)‖₂ / ‖K̂ - K‖₂` diverges as `γ → 0⁺`. -/
theorem corollary1_proof_step_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 0] ![1, 0]
    let Khat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, ε] ![1, ε]
    let ℓ : Fin 2 → ℝ := ![0, 1]
    let γ : ℝ := ε ^ 2
    K.PosSemidef ∧ Khat.PosSemidef ∧ 0 < γ ∧
      ‖Khat - K‖ ≤ 2 * ε ∧
      (1 / 2 : ℝ) ≤ ‖schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ‖ ∧
      ‖Khat - K‖ * (ℓ ⬝ᵥ (Khat *ᵥ ℓ)) <
        ‖(Khat - K) * Matrix.vecMulVec ℓ ℓ * Khat‖ := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 0] ![1, 0]
  let Khat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, ε] ![1, ε]
  let ℓ : Fin 2 → ℝ := ![0, 1]
  let γ : ℝ := ε ^ 2
  have hKpsd : K.PosSemidef := by
    simpa [K, Matrix.vecMulVec_eq] using Matrix.posSemidef_vecMulVec_self_star (![1, 0] : Fin 2 → ℝ)
  have hKhatpsd : Khat.PosSemidef := by
    simpa [Khat, Matrix.vecMulVec_eq] using
      Matrix.posSemidef_vecMulVec_self_star (![1, ε] : Fin 2 → ℝ)
  have hnorm_diff : ‖Khat - K‖ ≤ 2 * ε := by
    have hdiff_sym : (Khat - K).IsHermitian := hKhatpsd.isHermitian.sub hKpsd.isHermitian
    apply norm_le_of_abs_dotProduct_mulVec_le hdiff_sym (by positivity)
    intro u
    have hval : u ⬝ᵥ ((Khat - K) *ᵥ u) = 2 * ε * (u 0 * u 1) + ε ^ 2 * (u 1) ^ 2 := by
      simp [Khat, K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hu2 : u ⬝ᵥ u = u 0 ^ 2 + u 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hval, hu2, abs_le]
    have hεsub : 0 ≤ ε - ε ^ 2 := by nlinarith
    constructor <;> nlinarith [mul_nonneg hε0.le (sq_nonneg (u 0 - u 1)),
      mul_nonneg hε0.le (sq_nonneg (u 0 + u 1)), mul_nonneg hεsub (sq_nonneg (u 1))]
  have hschur_lb : (1 / 2 : ℝ) ≤ ‖schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ‖ := by
    have h00 := Matrix.norm_apply_le_l2_opNorm (schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ) 0 0
    have hval : (schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ) 0 0 = -(1 / 2 : ℝ) := by
      have hKℓ : K *ᵥ ℓ = 0 := by
        ext i; fin_cases i <;> simp [K, ℓ, Matrix.mulVec, dotProduct]
      have hKhℓ : Khat *ᵥ ℓ = ![ε, ε ^ 2] := by
        ext i; fin_cases i <;> simp [Khat, ℓ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]
      have hℓKhℓ : ℓ ⬝ᵥ (Khat *ᵥ ℓ) = ε ^ 2 := by
        rw [hKhℓ]; simp [ℓ, dotProduct, Fin.sum_univ_two]
      rw [schurTcaKernel_eq_sub, schurTcaKernel_eq_sub, hℓKhℓ]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        hKℓ, hKhℓ, Pi.zero_apply, dotProduct_zero, mul_zero, sub_zero,
        Matrix.cons_val_zero, K, Khat, γ]
      field_simp [hε0.ne']
      ring
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)] at h00
    exact h00
  have hstep_fail : ‖Khat - K‖ * (ℓ ⬝ᵥ (Khat *ᵥ ℓ)) <
      ‖(Khat - K) * Matrix.vecMulVec ℓ ℓ * Khat‖ := by
    have hKhℓ : Khat *ᵥ ℓ = ![ε, ε ^ 2] := by
      ext i; fin_cases i <;> simp [Khat, ℓ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]
    have hℓKhℓ : ℓ ⬝ᵥ (Khat *ᵥ ℓ) = ε ^ 2 := by
      rw [hKhℓ]; simp [ℓ, dotProduct, Fin.sum_univ_two]
    have h00 := Matrix.norm_apply_le_l2_opNorm ((Khat - K) * Matrix.vecMulVec ℓ ℓ * Khat) 0 0
    have hent : ((Khat - K) * Matrix.vecMulVec ℓ ℓ * Khat) 0 0 = ε ^ 2 := by
      simp [Khat, K, ℓ, Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [hent, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at h00
    rw [hℓKhℓ]
    have hmul : ‖Khat - K‖ * ε ^ 2 ≤ (2 * ε) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hnorm_diff (sq_nonneg ε)
    nlinarith [sq_pos_of_pos hε0]
  exact ⟨hKpsd, hKhatpsd, by positivity, hnorm_diff, hschur_lb, hstep_fail⟩

end SchurPerturbation

end Papers.arxiv_2311_04686
