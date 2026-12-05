module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.Reformulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Orthogonal Reduction, Rank-Two Perturbation Spectrum, and Three-Block Tangent Witnesses

This module formalizes the orthogonal complement reduction, rank-two perturbation characteristic
polynomial, negative trace bound, `(1, q, 1)` stationary symmetry uniqueness, and tangent-space
quadratic-form sign witnesses of Section 5.3 (`Even3.tex`) of Lei Wang, *"Locally Optimal
Eigenvectors of Regular Simplex Tensors"* (`arXiv:2303.00274v1`).

## Source correspondence

- Orthogonal complement projector `orthProjComplA` properties and orthonormal basis completion
  `(Q, Z)` with `Zᵀ Z = I_{n-2}`, `Z Zᵀ = P_A^⊥`, rank-two column action, block diagonalization
  `Qᵀ M Q = 0_2 ⊕ Zᵀ H Z`, and
  projected product identity `H Z Zᵀ = H - H (I_n - P_A^⊥)`.
- Action of the Lagrangian Hessian `reformulatedHessian` on `u` and `1_n` and associated
  bilinear identities.
- Orthogonal transform `evenThreePerturbG`, block-triangular characteristic
  polynomial, positive off-diagonal power remainder,
  and strict negativity of `trace(G)` for even `m ≥ 4`.
- Diagonal Hessian sign structure, exact binomial symmetry uniqueness for
  `(1, q, 1)` three-valued KKT points when `(n, m) ≠ (3, 4)`, and positive/negative tangent-space
  quadratic witnesses for Section 5.3.

## Main declarations

- `Papers.arxiv_2303_00274.isSymm_orthProjComplA`,
  `Papers.arxiv_2303_00274.orthProjComplA_mulVec`,
  `Papers.arxiv_2303_00274.orthProjComplA_mul_self`,
  `Papers.arxiv_2303_00274.orthProjComplA_mulVec_eq_self_iff`: algebraic projector API for
  `orthProjComplA`.
- `Papers.arxiv_2303_00274.exists_orthBasis_reformulatedFeasibleSet`: orthonormal completion
  `(Q, Z)` diagonalizing the constraint complement and reducing `reformulatedProjHessian`.
- `Papers.arxiv_2303_00274.reformulatedHessian_mulVec_self`,
  `Papers.arxiv_2303_00274.reformulatedHessian_mulVec_onesVec`,
  `Papers.arxiv_2303_00274.dotProduct_self_reformulatedHessian`,
  `Papers.arxiv_2303_00274.dotProduct_onesVec_reformulatedHessian`,
  `Papers.arxiv_2303_00274.dotProduct_self_reformulatedHessian_onesVec`: Hessian vector and
  quadratic identities at KKT points.
- `Papers.arxiv_2303_00274.evenThreePerturbG`,
  `Papers.arxiv_2303_00274.evenThreePerturbG_col_zero_of_two_le`,
  `Papers.arxiv_2303_00274.evenThreePerturbG_top_entries`,
  `Papers.arxiv_2303_00274.charpoly_evenThreePerturbG`,
  `Papers.arxiv_2303_00274.sum_pow_sub_two_eq_alpha_add`,
  `Papers.arxiv_2303_00274.trace_evenThreePerturbG_neg`: perturbation matrix `G`, its
  characteristic polynomial, and strict negative trace.
- `Papers.arxiv_2303_00274.threeBlockVec_one_q_one_eq_zero_symm`,
  `Papers.arxiv_2303_00274.exists_pos_tangent_quad_threeBlockVec`,
  `Papers.arxiv_2303_00274.exists_neg_tangent_quad_threeBlockVec_of_two_le_q`: `(1, q, 1)`
  uniqueness and tangent-space quadratic sign witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00274

open scoped Matrix InnerProductSpace

/-! ### Orthogonal complement projector and Hessian action at KKT points -/

/-- Every vector in `reformulatedFeasibleSet n` forces `2 ≤ n`. -/
theorem two_le_of_mem_reformulatedFeasibleSet {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) : 2 ≤ n := by
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  by_contra! hlt
  interval_cases n
  · simp [dotProduct] at hu1
  · simp only [dotProduct, Fin.sum_univ_one, onesVec_apply, mul_one] at hu1 hu0
    nlinarith

/-- The orthogonal complement projector `orthProjComplA u` is symmetric. -/
theorem isSymm_orthProjComplA {n : ℕ} (u : Fin n → ℝ) : (orthProjComplA u).IsSymm := by
  rw [orthProjComplA_def]
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, hij, eq_comm, mul_comm]

/-- Action of `orthProjComplA u` on any vector `w ∈ ℝ^n` by subtracting its `u`-component and its
scaled `onesVec n`-component. -/
theorem orthProjComplA_mulVec {n : ℕ} (u w : Fin n → ℝ) :
    orthProjComplA u *ᵥ w =
      w - (u ⬝ᵥ w) • u - ((1 / (n : ℝ)) * (onesVec n ⬝ᵥ w)) • onesVec n := by
  rw [orthProjComplA_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Matrix.mulVec,
    dotProduct, Matrix.vecMulVec_apply, Matrix.allOnesMatrix_apply, one_mul]
  have hsum : ∑ j : Fin n, u i * u j * w j = u i * ∑ j : Fin n, u j * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- Idempotency `P_A^⊥ * P_A^⊥ = P_A^⊥` for any feasible vector
`u ∈ reformulatedFeasibleSet n`. -/
theorem orthProjComplA_mul_self {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) :
    orthProjComplA u * orthProjComplA u = orthProjComplA u := by
  have hn2 : 2 ≤ n := two_le_of_mem_reformulatedFeasibleSet hu
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have h1u : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have hp_u : orthProjComplA u *ᵥ u = 0 := by
    rw [orthProjComplA_mulVec, hu1, h1u, mul_zero, zero_smul, sub_zero, one_smul, sub_self]
  have hp_one : orthProjComplA u *ᵥ onesVec n = 0 := by
    rw [orthProjComplA_mulVec, hu0, zero_smul, sub_zero, dotProduct_onesVec_self,
      one_div_mul_cancel hn_ne, one_smul, sub_self]
  have hmulVec_eq : ∀ w : Fin n → ℝ,
      (orthProjComplA u * orthProjComplA u) *ᵥ w = orthProjComplA u *ᵥ w := fun w ↦ by
    rw [← Matrix.mulVec_mulVec]
    nth_rw 2 [orthProjComplA_mulVec]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hp_u, hp_one, smul_zero, smul_zero, sub_zero, sub_zero]
  ext i j
  let ej : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
  have heval : ∀ M : Matrix (Fin n) (Fin n) ℝ, (M *ᵥ ej) i = M i j := fun M ↦ by
    simp [Matrix.mulVec, dotProduct, ej]
  calc (orthProjComplA u * orthProjComplA u) i j
    _ = ((orthProjComplA u * orthProjComplA u) *ᵥ ej) i := (heval _).symm
    _ = (orthProjComplA u *ᵥ ej) i := by rw [hmulVec_eq]
    _ = orthProjComplA u i j := heval _

/-- Fixed-point characterization of `orthProjComplA u`: for `u ∈ reformulatedFeasibleSet n`, a
vector `w` satisfies `orthProjComplA u *ᵥ w = w` if and only if it is orthogonal to both `u` and
`onesVec n`. -/
theorem orthProjComplA_mulVec_eq_self_iff {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) (w : Fin n → ℝ) :
    orthProjComplA u *ᵥ w = w ↔ u ⬝ᵥ w = 0 ∧ onesVec n ⬝ᵥ w = 0 := by
  have hn2 : 2 ≤ n := two_le_of_mem_reformulatedFeasibleSet hu
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  constructor
  · intro hw
    rw [orthProjComplA_mulVec] at hw
    have hlin : (u ⬝ᵥ w) • u + ((1 / (n : ℝ)) * (onesVec n ⬝ᵥ w)) • onesVec n = 0 := by
      ext i
      have hi := congrFun hw i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    have hdu : u ⬝ᵥ ((u ⬝ᵥ w) • u + ((1 / (n : ℝ)) * (onesVec n ⬝ᵥ w)) • onesVec n) = 0 := by
      rw [hlin, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hu1, hu0, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero] at hdu
    have hd1 : onesVec n ⬝ᵥ
        ((u ⬝ᵥ w) • u + ((1 / (n : ℝ)) * (onesVec n ⬝ᵥ w)) • onesVec n) = 0 := by
      rw [hlin, dotProduct_zero]
    have h1u : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h1u, dotProduct_onesVec_self,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_right_comm,
      one_div_mul_cancel hn_ne, one_mul] at hd1
    exact ⟨hdu, hd1⟩
  · rintro ⟨huw, h1w⟩
    rw [orthProjComplA_mulVec, huw, h1w, mul_zero, zero_smul, zero_smul, sub_zero, sub_zero]

/-- The Lagrangian Hessian `reformulatedHessian m α u` is symmetric. -/
theorem isSymm_reformulatedHessian (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) :
    (reformulatedHessian m α u).IsSymm := by
  rw [reformulatedHessian_def]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.transpose_apply, hij, eq_comm]

private lemma dotProduct_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hM.apply i j]
  ring

/-- Action of `reformulatedHessian m α u` on `u` at a KKT triple `(u, α, β)` for `m ≥ 2`. -/
theorem reformulatedHessian_mulVec_self {m n : ℕ} (hm : 2 ≤ m)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β) :
    reformulatedHessian m α u *ᵥ u =
      (((m : ℝ) - 2) * α) • u + (((m : ℝ) - 1) * β) • onesVec n := by
  have hkkt_eq := ((isReformulatedKKT_iff m u α β).mp hkkt).2
  rw [reformulatedHessian_def]
  ext i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  have hpow : u i ^ (m - 2) * u i = u i ^ (m - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  linear_combination ((m : ℝ) - 1) * hkkt_eq i

/-- Action of `reformulatedHessian m α u` on `onesVec n`. -/
theorem reformulatedHessian_mulVec_onesVec (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) :
    reformulatedHessian m α u *ᵥ onesVec n =
      ((m : ℝ) - 1) • (fun i ↦ u i ^ (m - 2)) - α • onesVec n := by
  rw [reformulatedHessian_def]
  ext i
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

/-- Quadratic evaluation `uᵀ H(u) u = (m - 2) α` at any KKT triple `(u, α, β)` with `m ≥ 2`. -/
theorem dotProduct_self_reformulatedHessian {m n : ℕ} (hm : 2 ≤ m)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β) :
    u ⬝ᵥ (reformulatedHessian m α u *ᵥ u) = ((m : ℝ) - 2) * α := by
  have huF := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp huF
  rw [reformulatedHessian_mulVec_self hm hkkt, dotProduct_add, dotProduct_smul, dotProduct_smul,
    hu1, hu0, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- Quadratic evaluation `1_nᵀ H(u) 1_n = (m - 1) ∑ u_i^{m-2} - n α`. -/
theorem dotProduct_onesVec_reformulatedHessian (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) :
    onesVec n ⬝ᵥ (reformulatedHessian m α u *ᵥ onesVec n) =
      ((m : ℝ) - 1) * (∑ i : Fin n, u i ^ (m - 2)) - (n : ℝ) * α := by
  rw [reformulatedHessian_mulVec_onesVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_onesVec_self, smul_eq_mul, smul_eq_mul]
  have hsum : onesVec n ⬝ᵥ (fun i ↦ u i ^ (m - 2)) = ∑ i : Fin n, u i ^ (m - 2) := by
    simp [dotProduct]
  rw [hsum, mul_comm α]

/-- Bilinear evaluation `uᵀ H(u) 1_n = n (m - 1) β` at any KKT triple `(u, α, β)` with `m ≥ 2`. -/
theorem dotProduct_self_reformulatedHessian_onesVec {m n : ℕ} (hm : 2 ≤ m)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β) :
    u ⬝ᵥ (reformulatedHessian m α u *ᵥ onesVec n) = (n : ℝ) * ((m : ℝ) - 1) * β := by
  have huF := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  obtain ⟨_, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp huF
  have h1u : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  rw [dotProduct_mulVec_symm (isSymm_reformulatedHessian m α u),
    reformulatedHessian_mulVec_self hm hkkt, dotProduct_add, dotProduct_smul, dotProduct_smul,
    h1u, dotProduct_onesVec_self, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  ring

/-! ### Orthonormal basis completion `(Q, Z)` and block diagonalization -/

/-- Column action of the rank-two projector `1 - orthProjComplA u` on an orthogonal matrix `Q`
whose first two columns are `(1 / √n) • onesVec n` and `u`. -/
theorem sub_orthProjComplA_mul_orthBasis {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ0 : (fun i ↦ Q i ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun i ↦ Q i ⟨1, by omega⟩) = u) (i j : Fin n) :
    ((1 - orthProjComplA u) * Q) i j =
      if j.1 = 0 then (1 / Real.sqrt n) * onesVec n i
      else if j.1 = 1 then u i else 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have h1u : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have hcol : ((1 - orthProjComplA u) * Q) i j =
      ((1 - orthProjComplA u) *ᵥ (fun k ↦ Q k j)) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, Matrix.sub_mulVec, Matrix.one_mulVec, orthProjComplA_mulVec]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    simp only [hj0, ↓reduceIte]
    rw [hj_eq, hQ0]
    simp only [dotProduct_smul, hu0, dotProduct_onesVec_self, smul_eq_mul, mul_zero, zero_smul,
      sub_zero, Pi.sub_apply, Pi.smul_apply, onesVec_apply, mul_one]
    field_simp [hn_pos.ne']
    ring
  · by_cases hj1 : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
      simp only [hj1, ↓reduceIte]
      rw [hj_eq, hQ1]
      simp [hu1, h1u]
    · simp only [hj0, hj1, ↓reduceIte]
      have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
      have hne1 : (⟨1, by omega⟩ : Fin n) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
      have horth0 : (fun k ↦ Q k ⟨0, by omega⟩) ⬝ᵥ (fun k ↦ Q k j) = 0 := by
        have h := congrFun (congrFun hQ ⟨0, by omega⟩) j
        simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply_ne hne0] using h
      have horth1 : u ⬝ᵥ (fun k ↦ Q k j) = 0 := by
        rw [← hQ1]
        have h := congrFun (congrFun hQ ⟨1, by omega⟩) j
        simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply_ne hne1] using h
      rw [hQ0, smul_dotProduct, smul_eq_mul] at horth0
      have h1_orth : onesVec n ⬝ᵥ (fun k ↦ Q k j) = 0 :=
        (mul_eq_zero.mp horth0).resolve_left (one_div_ne_zero hsqrt_ne)
      simp [horth1, h1_orth]

/-- Column action of `reformulatedHessian m α u * (1 - orthProjComplA u)` on an orthogonal matrix
`Q` whose first two columns are `(1 / √n) • onesVec n` and `u`. -/
theorem reformulatedHessian_mul_sub_orthProjComplA_mul_orthBasis (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (α : ℝ) {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ0 : (fun i ↦ Q i ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun i ↦ Q i ⟨1, by omega⟩) = u) (i j : Fin n) :
    (reformulatedHessian m α u * (1 - orthProjComplA u) * Q) i j =
      if j.1 = 0 then (1 / Real.sqrt n) * (reformulatedHessian m α u *ᵥ onesVec n) i
      else if j.1 = 1 then (reformulatedHessian m α u *ᵥ u) i else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [sub_orthProjComplA_mul_orthBasis hn hu hQ hQ0 hQ1 _ j]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · by_cases hj1 : j.1 = 1
    · simp [hj1, Matrix.mulVec, dotProduct]
    · simp [hj0, hj1]

/-- Product decomposition `H(u) Z Zᵀ = H(u) - H(u) (I_n - P_A^⊥)` when
`Z Zᵀ = orthProjComplA u`. -/
theorem reformulatedHessian_mul_orthBasisZ_mul_transpose (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ)
    {Z : Matrix (Fin n) (Fin (n - 2)) ℝ} (hZZt : Z * Zᵀ = orthProjComplA u) :
    reformulatedHessian m α u * Z * Zᵀ =
      reformulatedHessian m α u - reformulatedHessian m α u * (1 - orthProjComplA u) := by
  rw [Matrix.mul_assoc, hZZt, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]

private lemma orthBasisZ_mul_transpose_eq {n : ℕ} (hn : 2 ≤ n) {u : Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - 2)) ℝ}
    (hQQt : Q * Qᵀ = 1)
    (hQ0 : (fun i ↦ Q i ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun i ↦ Q i ⟨1, by omega⟩) = u)
    (hZ_eq : ∀ i (j : Fin (n - 2)), Z i j = Q i ⟨j.1 + 2, by omega⟩) :
    Z * Zᵀ = orthProjComplA u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [orthProjComplA_def]
  ext i k
  have hrow := congrFun (congrFun hQQt i) k
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have he0 : e (Sum.inl 0) = ⟨0, by omega⟩ := by ext; simp [e]
  have he1 : e (Sum.inl 1) = ⟨1, by omega⟩ := by ext; simp [e]
  have her : ∀ r : Fin (n - 2), e (Sum.inr r) = ⟨r.1 + 2, by omega⟩ := fun r ↦ by
    ext; simp [e, add_comm]
  have hsum : (Q * Qᵀ) i k =
      Q i ⟨0, by omega⟩ * Q k ⟨0, by omega⟩ + Q i ⟨1, by omega⟩ * Q k ⟨1, by omega⟩ +
        (Z * Zᵀ) i k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Equiv.sum_comp e (fun j ↦ Q i j * Q k j), Fintype.sum_sum_type, Fin.sum_univ_two]
    simp_rw [he0, he1, her, ← hZ_eq]
  rw [hrow] at hsum
  have h0_ik : Q i ⟨0, by omega⟩ * Q k ⟨0, by omega⟩ = 1 / (n : ℝ) := by
    have hi0 := congrFun hQ0 i
    have hk0 := congrFun hQ0 k
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hi0 hk0
    rw [hi0, hk0, one_div_mul_one_div, ← sq, Real.sq_sqrt hn_pos.le]
  have h1_ik : Q i ⟨1, by omega⟩ * Q k ⟨1, by omega⟩ = u i * u k := by
    rw [congrFun hQ1 i, congrFun hQ1 k]
  rw [h0_ik, h1_ik] at hsum
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one]
  linarith

private lemma conj_reformulatedProjHessian_eq_fromBlocks {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (α : ℝ)
    {u : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - 2)) ℝ}
    (hQtQ : Qᵀ * Q = 1)
    (hZ_eq : ∀ i (j : Fin (n - 2)), Z i j = Q i ⟨j.1 + 2, by omega⟩)
    (hZZt : Z * Zᵀ = orthProjComplA u) :
    Qᵀ * reformulatedProjHessian m α u * Q =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (by omega)))
        (finSumFinEquiv.trans (finCongr (by omega)))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
          (Zᵀ * reformulatedHessian m α u * Z)) := by
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  change Qᵀ * reformulatedProjHessian m α u * Q =
    Matrix.reindex e e
      (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        (Zᵀ * reformulatedHessian m α u * Z))
  have her : ∀ r : Fin (n - 2), e (Sum.inr r) = ⟨r.1 + 2, by omega⟩ := fun r ↦ by
    ext; simp [e, add_comm]
  have hQtZ : ∀ (a : Fin n) (r : Fin (n - 2)),
      (Qᵀ * Z) a r = if a = e (Sum.inr r) then 1 else 0 := by
    intro a r
    have h := congrFun (congrFun hQtQ a) ⟨r.1 + 2, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← hZ_eq] at h ⊢
    rw [h, her r]
    by_cases ha : a = ⟨r.1 + 2, by omega⟩ <;> simp [ha, Matrix.one_apply]
  have hZtQ : ∀ (r : Fin (n - 2)) (b' : Fin n),
      (Zᵀ * Q) r b' = if e (Sum.inr r) = b' then 1 else 0 := by
    intro r b'
    have htr : (Zᵀ * Q) r b' = (Qᵀ * Z) b' r := by simp [Matrix.mul_apply, mul_comm]
    rw [htr, hQtZ b' r]
    by_cases hb : b' = e (Sum.inr r) <;> simp [hb, eq_comm]
  have hblock : Qᵀ * reformulatedProjHessian m α u * Q =
      (Qᵀ * Z) * (Zᵀ * reformulatedHessian m α u * Z) * (Zᵀ * Q) := by
    rw [reformulatedProjHessian_def, ← hZZt]
    simp only [Matrix.mul_assoc]
  rw [hblock]
  ext i j
  obtain ⟨i', rfl⟩ := e.surjective i
  obtain ⟨j', rfl⟩ := e.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i' with i₂ | r₁ <;> rcases j' with j₂ | r₂
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.mul_apply, hQtZ, hZtQ]
    refine Finset.sum_eq_zero fun r _ ↦ by simp [e.injective.eq_iff]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply, hQtZ, hZtQ]
    refine Finset.sum_eq_zero fun r _ ↦ by simp [e.injective.eq_iff]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply, hQtZ, hZtQ]
    refine Finset.sum_eq_zero fun r _ ↦ by simp [e.injective.eq_iff]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, hQtZ, hZtQ]
    have h1 : ∀ r : Fin (n - 2),
        (if e (Sum.inr r₁) = e (Sum.inr r) then (1 : ℝ) else 0) = if r₁ = r then 1 else 0 :=
      fun r ↦ by by_cases h : r₁ = r <;> simp [h, e.injective.eq_iff]
    have h2 : ∀ r : Fin (n - 2),
        (if e (Sum.inr r) = e (Sum.inr r₂) then (1 : ℝ) else 0) = if r = r₂ then 1 else 0 :=
      fun r ↦ by by_cases h : r = r₂ <;> simp [h, e.injective.eq_iff]
    simp_rw [h1, h2]
    simp

/-- For every feasible `u ∈ reformulatedFeasibleSet n` (`2 ≤ n`), there exist an orthogonal matrix
`Q ∈ ℝ^{n × n}` with columns `(1 / √n) • onesVec n` and `u` in positions `0` and `1` and its
trailing `n × (n - 2)` block `Z` satisfying `Zᵀ Z = I_{n-2}`, `Z Zᵀ = orthProjComplA u`, and
`Qᵀ M Q = 0_2 ⊕ Zᵀ H Z`. -/
theorem exists_orthBasis_reformulatedFeasibleSet {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin (n - 2)) ℝ),
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 ∧
      (fun i ↦ Q i ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n ∧
      (fun i ↦ Q i ⟨1, by omega⟩) = u ∧
      (∀ i (j : Fin (n - 2)), Z i j = Q i ⟨j.1 + 2, by omega⟩) ∧
      Zᵀ * Z = 1 ∧
      Z * Zᵀ = orthProjComplA u ∧
      ∀ (m : ℕ) (α : ℝ),
        Qᵀ * reformulatedProjHessian m α u * Q =
          Matrix.reindex (finSumFinEquiv.trans (finCongr (by omega)))
            (finSumFinEquiv.trans (finCongr (by omega)))
            (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
              (Zᵀ * reformulatedHessian m α u * Z)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have h1u : onesVec n ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  let q₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((1 / Real.sqrt n) • onesVec n)
  let q₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let v : Fin 2 → EuclideanSpace ℝ (Fin n) := fun k ↦ if k.1 = 0 then q₀ else q₁
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b
    · change ⟪q₀, q₀⟫_ℝ = 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ((1 / Real.sqrt n) • onesVec n) ⬝ᵥ ((1 / Real.sqrt n) • onesVec n) = 1
      rw [smul_dotProduct, dotProduct_smul, dotProduct_onesVec_self, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, one_div_mul_one_div, ← sq, Real.sq_sqrt hn_pos.le,
        one_div_mul_cancel hn_pos.ne']
    · change ⟪q₀, q₁⟫_ℝ = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change u ⬝ᵥ ((1 / Real.sqrt n) • onesVec n) = 0
      rw [dotProduct_smul, hu0, smul_eq_mul, mul_zero]
    · change ⟪q₁, q₀⟫_ℝ = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ((1 / Real.sqrt n) • onesVec n) ⬝ᵥ u = 0
      rw [smul_dotProduct, h1u, smul_eq_mul, mul_zero]
    · change ⟪q₁, q₁⟫_ℝ = 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hu1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Kᗮ
  have hfinK : Module.finrank ℝ K = 2 := by
    simpa using finrank_span_eq_card hv_orth.linearIndependent
  have hfinH : Module.finrank ℝ H = n - 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hfinK, hfinE] at hsum
    change 2 + Module.finrank ℝ H = n at hsum
    omega
  let b : OrthonormalBasis (Fin (n - 2)) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hfinH)
  let colVec : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj2 : j.1 < 2 then v ⟨j.1, hj2⟩
    else (b ⟨j.1 - 2, by omega⟩ : EuclideanSpace ℝ (Fin n))
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ colVec j i
  let Z : Matrix (Fin n) (Fin (n - 2)) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)) i
  have hcol_orth : Orthonormal ℝ colVec := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    by_cases h1 : j₁.1 < 2 <;> by_cases h2 : j₂.1 < 2
    · simp only [colVec, h1, h2, ↓reduceDIte, orthonormal_iff_ite.mp hv_orth]
      by_cases heq : j₁ = j₂
      · subst heq; simp
      · have hne : (⟨j₁.1, h1⟩ : Fin 2) ≠ ⟨j₂.1, h2⟩ := fun h ↦ by
          have hv_eq : j₁.1 = j₂.1 := congrArg (Fin.val (n := 2)) h
          exact heq (Fin.ext hv_eq)
        simp [heq, hne]
    · have hne : j₁ ≠ j₂ := fun h ↦ h2 (h ▸ h1)
      simp only [colVec, h1, h2, ↓reduceDIte, hne, ↓reduceIte]
      have hmemK : v ⟨j₁.1, h1⟩ ∈ K := Submodule.subset_span ⟨⟨j₁.1, h1⟩, rfl⟩
      exact (b ⟨j₂.1 - 2, by omega⟩).2 (v ⟨j₁.1, h1⟩) hmemK
    · have hne : j₁ ≠ j₂ := fun h ↦ h1 (h ▸ h2)
      simp only [colVec, h1, h2, ↓reduceDIte, hne, ↓reduceIte]
      have hmemK : v ⟨j₂.1, h2⟩ ∈ K := Submodule.subset_span ⟨⟨j₂.1, h2⟩, rfl⟩
      rw [real_inner_comm]
      exact (b ⟨j₁.1 - 2, by omega⟩).2 (v ⟨j₂.1, h2⟩) hmemK
    · simp only [colVec, h1, h2, ↓reduceDIte]
      change ⟪b ⟨j₁.1 - 2, by omega⟩, b ⟨j₂.1 - 2, by omega⟩⟫_ℝ = _
      rw [orthonormal_iff_ite.mp b.orthonormal]
      by_cases heq : j₁ = j₂
      · subst heq; simp
      · have hne : (⟨j₁.1 - 2, by omega⟩ : Fin (n - 2)) ≠ ⟨j₂.1 - 2, by omega⟩ := fun h ↦ by
          have hv_eq : j₁.1 - 2 = j₂.1 - 2 := congrArg Fin.val h
          exact heq (Fin.ext (by omega))
        simp [heq, hne]
  have hQtQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    have hinner : (Qᵀ * Q) j₁ j₂ = ⟪colVec j₁, colVec j₂⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ∑ i : Fin n, colVec j₁ i * colVec j₂ i = ∑ i : Fin n, colVec j₂ i * colVec j₁ i
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hcol_orth]
    by_cases h12 : j₁ = j₂ <;> simp [h12, Matrix.one_apply]
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hQ0 : (fun i ↦ Q i ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n := by
    ext i
    change colVec ⟨0, by omega⟩ i = _
    simp only [colVec]
    split_ifs with h0
    · rfl
    · omega
  have hQ1 : (fun i ↦ Q i ⟨1, by omega⟩) = u := by
    ext i
    change colVec ⟨1, by omega⟩ i = _
    simp only [colVec]
    split_ifs with h1
    · rfl
    · omega
  have hZ_eq : ∀ i (j : Fin (n - 2)), Z i j = Q i ⟨j.1 + 2, by omega⟩ := by
    intro i j
    change (b j : EuclideanSpace ℝ (Fin n)) i = colVec ⟨j.1 + 2, by omega⟩ i
    simp only [colVec]
    split_ifs with hj
    · omega
    · have hidx : (⟨j.1 + 2 - 2, by omega⟩ : Fin (n - 2)) = j := Fin.ext (by dsimp; omega)
      rw [hidx]
  have hZtZ : Zᵀ * Z = 1 := by
    ext r₁ r₂
    have h := congrFun (congrFun hQtQ ⟨r₁.1 + 2, by omega⟩) ⟨r₂.1 + 2, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← hZ_eq] at h ⊢
    rw [h]
    by_cases hr : r₁ = r₂
    · subst hr; simp
    · have hne : (⟨r₁.1 + 2, by omega⟩ : Fin n) ≠ ⟨r₂.1 + 2, by omega⟩ := fun heq ↦ by
        have hv_eq : r₁.1 + 2 = r₂.1 + 2 := congrArg Fin.val heq
        exact hr (Fin.ext (by omega))
      simp [hr, Matrix.one_apply_ne hne]
  have hZZt : Z * Zᵀ = orthProjComplA u := orthBasisZ_mul_transpose_eq hn hQQt hQ0 hQ1 hZ_eq
  exact ⟨Q, Z, hQtQ, hQQt, hQ0, hQ1, hZ_eq, hZtZ, hZZt, fun m α ↦
    conj_reformulatedProjHessian_eq_fromBlocks hn m α hQtQ hZ_eq hZZt⟩

/-! ### Perturbation matrix `G`, characteristic polynomial, and negative trace -/

/-- Orthogonal similarity transform `G = -Qᵀ (H(u) (I_n - P_A^⊥)) Q` of the rank-two
perturbation in the projected Hessian decomposition. -/
noncomputable def evenThreePerturbG (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(Qᵀ * (reformulatedHessian m α u * (1 - orthProjComplA u)) * Q)

theorem evenThreePerturbG_def (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    evenThreePerturbG m α u Q =
      -(Qᵀ * (reformulatedHessian m α u * (1 - orthProjComplA u)) * Q) := by rfl

/-- All columns of `evenThreePerturbG m α u Q` from index `2` onward vanish identically. -/
theorem evenThreePerturbG_col_zero_of_two_le (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ0 : (fun k ↦ Q k ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun k ↦ Q k ⟨1, by omega⟩) = u)
    (i : Fin n) {j : Fin n} (hj : 2 ≤ j.1) :
    evenThreePerturbG m α u Q i j = 0 := by
  rw [evenThreePerturbG_def, Matrix.mul_assoc, Matrix.neg_apply, Matrix.mul_apply]
  have hj0 : j.1 ≠ 0 := by omega
  have hj1 : j.1 ≠ 1 := by omega
  simp_rw [reformulatedHessian_mul_sub_orthProjComplA_mul_orthBasis m hn α hu hQ hQ0 hQ1 _ j]
  simp [hj0, hj1]

/-- Explicit formulas for the leading `2 × 2` entries `(g₀₀, g₁₁, g₀₁, g₁₀)` of
`evenThreePerturbG m α u Q` at a KKT triple `(u, α, β)` with `m ≥ 2` and `n ≥ 2`. -/
theorem evenThreePerturbG_top_entries {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ0 : (fun k ↦ Q k ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun k ↦ Q k ⟨1, by omega⟩) = u) :
    evenThreePerturbG m α u Q ⟨0, by omega⟩ ⟨0, by omega⟩ =
        α - ((m : ℝ) - 1) * (∑ i : Fin n, u i ^ (m - 2)) / n ∧
      evenThreePerturbG m α u Q ⟨1, by omega⟩ ⟨1, by omega⟩ = -((m : ℝ) - 2) * α ∧
      evenThreePerturbG m α u Q ⟨0, by omega⟩ ⟨1, by omega⟩ =
        -Real.sqrt n * ((m : ℝ) - 1) * β ∧
      evenThreePerturbG m α u Q ⟨1, by omega⟩ ⟨0, by omega⟩ =
        -Real.sqrt n * ((m : ℝ) - 1) * β := by
  have hu : u ∈ reformulatedFeasibleSet n := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hdiv_sqrt : 1 / Real.sqrt n * (n : ℝ) = Real.sqrt n := by
    have hsq := Real.sq_sqrt hn_pos.le
    field_simp [hsqrt_ne]
    linarith
  have hentry : ∀ a b : Fin n,
      evenThreePerturbG m α u Q a b =
        -((fun k ↦ Q k a) ⬝ᵥ
          (fun k ↦ (reformulatedHessian m α u * (1 - orthProjComplA u) * Q) k b)) := fun a b ↦ by
    rw [evenThreePerturbG_def, Matrix.mul_assoc, Matrix.neg_apply, Matrix.mul_apply]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hentry, hQ0]
    simp_rw [reformulatedHessian_mul_sub_orthProjComplA_mul_orthBasis m hn α hu hQ hQ0 hQ1 _
      ⟨0, by omega⟩]
    simp only [↓reduceIte]
    change -(((1 / Real.sqrt n) • onesVec n) ⬝ᵥ
      ((1 / Real.sqrt n) • (reformulatedHessian m α u *ᵥ onesVec n))) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      one_div_mul_one_div, ← sq, Real.sq_sqrt hn_pos.le,
      dotProduct_onesVec_reformulatedHessian]
    field_simp [hn_pos.ne']
    ring
  · rw [hentry, hQ1]
    simp_rw [reformulatedHessian_mul_sub_orthProjComplA_mul_orthBasis m hn α hu hQ hQ0 hQ1 _
      ⟨1, by omega⟩]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    change -(u ⬝ᵥ (reformulatedHessian m α u *ᵥ u)) = _
    rw [dotProduct_self_reformulatedHessian hm hkkt]
    ring
  · rw [hentry, hQ0]
    simp_rw [reformulatedHessian_mul_sub_orthProjComplA_mul_orthBasis m hn α hu hQ hQ0 hQ1 _
      ⟨1, by omega⟩]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    change -(((1 / Real.sqrt n) • onesVec n) ⬝ᵥ (reformulatedHessian m α u *ᵥ u)) = _
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec_symm (isSymm_reformulatedHessian m α u),
      dotProduct_self_reformulatedHessian_onesVec hm hkkt, ← mul_assoc, ← mul_assoc, hdiv_sqrt]
    ring
  · rw [hentry, hQ1]
    simp_rw [reformulatedHessian_mul_sub_orthProjComplA_mul_orthBasis m hn α hu hQ hQ0 hQ1 _
      ⟨0, by omega⟩]
    simp only [↓reduceIte]
    change -(u ⬝ᵥ ((1 / Real.sqrt n) • (reformulatedHessian m α u *ᵥ onesVec n))) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_self_reformulatedHessian_onesVec hm hkkt,
      ← mul_assoc, ← mul_assoc, hdiv_sqrt]
    ring

/-- Characteristic polynomial of `evenThreePerturbG m α u Q`: `(n - 2)` zero roots together with
the quadratic factor `X^2 - (g₀₀ + g₁₁) X + (g₀₀ g₁₁ - g₀₁^2)`. -/
theorem charpoly_evenThreePerturbG {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ0 : (fun k ↦ Q k ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun k ↦ Q k ⟨1, by omega⟩) = u) :
    let g₀₀ := evenThreePerturbG m α u Q ⟨0, by omega⟩ ⟨0, by omega⟩
    let g₁₁ := evenThreePerturbG m α u Q ⟨1, by omega⟩ ⟨1, by omega⟩
    let g₀₁ := evenThreePerturbG m α u Q ⟨0, by omega⟩ ⟨1, by omega⟩
    (evenThreePerturbG m α u Q).charpoly =
      Polynomial.X ^ (n - 2) *
        (Polynomial.X ^ 2 - Polynomial.C (g₀₀ + g₁₁) * Polynomial.X +
          Polynomial.C (g₀₀ * g₁₁ - g₀₁ ^ 2)) := by
  intro g₀₀ g₁₁ g₀₁
  have hu : u ∈ reformulatedFeasibleSet n := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  obtain ⟨_, _, hg01, hg10⟩ := evenThreePerturbG_top_entries hm hn hkkt hQ hQ0 hQ1
  have hsymm01 : evenThreePerturbG m α u Q ⟨1, by omega⟩ ⟨0, by omega⟩ = g₀₁ :=
    hg10.trans hg01.symm
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let G₁₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b ↦ evenThreePerturbG m α u Q (e (Sum.inl a)) (e (Sum.inl b))
  let G₂₁ : Matrix (Fin (n - 2)) (Fin 2) ℝ :=
    Matrix.of fun r b ↦ evenThreePerturbG m α u Q (e (Sum.inr r)) (e (Sum.inl b))
  have hsub : Matrix.reindex e.symm e.symm (evenThreePerturbG m α u Q) =
      Matrix.fromBlocks G₁₁ 0 G₂₁ 0 := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rcases i with a | r₁ <;> rcases j with b | r₂
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      apply evenThreePerturbG_col_zero_of_two_le m hn α hu hQ hQ0 hQ1
      simp [e]
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      apply evenThreePerturbG_col_zero_of_two_le m hn α hu hQ hQ0 hQ1
      simp [e]
  have hcp_re : (Matrix.reindex e.symm e.symm (evenThreePerturbG m α u Q)).charpoly =
      (evenThreePerturbG m α u Q).charpoly := Matrix.charpoly_reindex _ _
  rw [← hcp_re, hsub, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_fin,
    mul_comm]
  congr 1
  have he0 : e (Sum.inl 0) = ⟨0, by omega⟩ := by ext; simp [e]
  have he1 : e (Sum.inl 1) = ⟨1, by omega⟩ := by ext; simp [e]
  have hG00 : G₁₁ 0 0 = g₀₀ := by simp [G₁₁, he0, g₀₀]
  have hG11 : G₁₁ 1 1 = g₁₁ := by simp [G₁₁, he1, g₁₁]
  have hG01 : G₁₁ 0 1 = g₀₁ := by simp [G₁₁, he0, he1, g₀₁]
  have hG10 : G₁₁ 1 0 = g₀₁ := by simp [G₁₁, he0, he1, hsymm01]
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Fin.isValue, Matrix.charmatrix_apply_ne _ _ _
    (by decide : (0 : Fin 2) ≠ 1), Matrix.charmatrix_apply_ne _ _ _
    (by decide : (1 : Fin 2) ≠ 0), hG00, hG11, hG01, hG10]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- At any KKT triple `(u, α, β)` with `m ≥ 1`, the objective sum `∑ u_i^m` equals `α`. -/
private lemma sum_pow_eq_alpha_of_kkt {m n : ℕ} (hm : 1 ≤ m)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β) :
    ∑ i : Fin n, u i ^ m = α := by
  obtain ⟨huF, hkkt_eq⟩ := (isReformulatedKKT_iff m u α β).mp hkkt
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp huF
  have hterm : ∀ i : Fin n, u i ^ m = α * (u i * u i) + β * (u i * onesVec n i) := fun i ↦ by
    have hp : u i ^ m = u i ^ (m - 1) * u i := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hp, onesVec_apply, mul_one]
    linear_combination hkkt_eq i * u i
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change α * (u ⬝ᵥ u) + β * (u ⬝ᵥ onesVec n) = α
  rw [hu1, hu0, mul_one, mul_zero, add_zero]

/-- Decomposition `∑ u_i^{m-2} = α + ∑_{i} ∑_{j ≠ i} u_i^{m-2} u_j^2` at any KKT triple with
`m ≥ 2`. -/
theorem sum_pow_sub_two_eq_alpha_add {m n : ℕ} (hm : 2 ≤ m)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β) :
    ∑ i : Fin n, u i ^ (m - 2) =
      α + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, u i ^ (m - 2) * u j ^ 2 := by
  have hu1 : ∑ j : Fin n, u j ^ 2 = 1 := by
    have h := (mem_reformulatedFeasibleSet_iff.mp ((isReformulatedKKT_iff m u α β).mp hkkt).1).1
    simpa [dotProduct, sq] using h
  calc ∑ i : Fin n, u i ^ (m - 2)
    _ = (∑ i : Fin n, u i ^ (m - 2)) * (∑ j : Fin n, u j ^ 2) := by rw [hu1, mul_one]
    _ = ∑ i : Fin n, ∑ j : Fin n, u i ^ (m - 2) * u j ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i : Fin n, (u i ^ m + ∑ j ∈ Finset.univ.erase i, u i ^ (m - 2) * u j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← pow_add]
      congr 2
      omega
    _ = α + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, u i ^ (m - 2) * u j ^ 2 := by
      rw [Finset.sum_add_distrib, sum_pow_eq_alpha_of_kkt (by omega) hkkt]

/-- Every feasible vector `u ∈ reformulatedFeasibleSet n` has at least two distinct nonzero
entries. -/
private lemma exists_two_ne_zero_of_mem_reformulatedFeasibleSet {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ reformulatedFeasibleSet n) :
    ∃ i j : Fin n, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0 := by
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp hu
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra! hall
    have : u ⬝ᵥ u = 0 := by simp [dotProduct, hall]
    linarith
  obtain ⟨i, hi⟩ := hex
  have hex2 : ∃ j : Fin n, j ≠ i ∧ u j ≠ 0 := by
    by_contra! hall
    have hsum : ∑ k : Fin n, u k = u i :=
      Finset.sum_eq_single i (fun k _ hki ↦ hall k hki) (fun h ↦ absurd (Finset.mem_univ i) h)
    have h0 : ∑ k : Fin n, u k = 0 := by simpa [dotProduct] using hu0
    exact hi (hsum.symm.trans h0)
  obtain ⟨j, hji, hj⟩ := hex2
  exact ⟨i, j, hji.symm, hi, hj⟩

/-- For even `m ≥ 4` and `n ≥ 2`, the trace of `evenThreePerturbG m α u Q` at any KKT triple
`(u, α, β)` is strictly negative. -/
theorem trace_evenThreePerturbG_neg {m n : ℕ} (hm_even : Even m) (hm : 4 ≤ m) (hn : 2 ≤ n)
    {u : Fin n → ℝ} {α β : ℝ} (hkkt : IsReformulatedKKT m u α β)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ0 : (fun k ↦ Q k ⟨0, by omega⟩) = (1 / Real.sqrt n) • onesVec n)
    (hQ1 : (fun k ↦ Q k ⟨1, by omega⟩) = u) :
    (evenThreePerturbG m α u Q).trace < 0 := by
  have hu : u ∈ reformulatedFeasibleSet n := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hg00, hg11, _, _⟩ := evenThreePerturbG_top_entries (by omega) hn hkkt hQ hQ0 hQ1
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have htr : (evenThreePerturbG m α u Q).trace =
      evenThreePerturbG m α u Q ⟨0, by omega⟩ ⟨0, by omega⟩ +
        evenThreePerturbG m α u Q ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    rw [Matrix.trace, ← Equiv.sum_comp e (fun i ↦ Matrix.diag (evenThreePerturbG m α u Q) i),
      Fintype.sum_sum_type, Fin.sum_univ_two]
    have he0 : e (Sum.inl 0) = ⟨0, by omega⟩ := by ext; simp [e]
    have he1 : e (Sum.inl 1) = ⟨1, by omega⟩ := by ext; simp [e]
    have hrest :
        ∑ r : Fin (n - 2), evenThreePerturbG m α u Q (e (Sum.inr r)) (e (Sum.inr r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        apply evenThreePerturbG_col_zero_of_two_le m hn α hu hQ hQ0 hQ1
        simp [e]
    simp only [Matrix.diag_apply, he0, he1, hrest, add_zero]
  obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := exists_two_ne_zero_of_mem_reformulatedFeasibleSet hu
  have hm2_even : Even (m - 2) := by
    obtain ⟨r, rfl⟩ := hm_even
    exact ⟨r - 1, by omega⟩
  have hα_pos : 0 < α := by
    rw [← sum_pow_eq_alpha_of_kkt (by omega) hkkt]
    exact Finset.sum_pos' (fun i _ ↦ hm_even.pow_nonneg (u i))
      ⟨i₀, Finset.mem_univ i₀, hm_even.pow_pos hi₀⟩
  let θ : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, u i ^ (m - 2) * u j ^ 2
  have hθ_pos : 0 < θ := by
    refine Finset.sum_pos'
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hm2_even.pow_nonneg (u i)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hm2_even.pow_nonneg (u i₀)) (sq_nonneg _))
      ⟨j₀, Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ j₀⟩,
        mul_pos (hm2_even.pow_pos hi₀) (sq_pos_of_ne_zero hj₀)⟩
  rw [htr, hg00, hg11, sum_pow_sub_two_eq_alpha_add (by omega) hkkt]
  change α - ((m : ℝ) - 1) * (α + θ) / n + (-((m : ℝ) - 2) * α) < 0
  have hrew : α - ((m : ℝ) - 1) * (α + θ) / n + (-((m : ℝ) - 2) * α) =
      -((((m : ℝ) - 1) / n + ((m : ℝ) - 3)) * α + (((m : ℝ) - 1) / n) * θ) := by
    field_simp [hn_pos.ne']
    ring
  rw [hrew, neg_lt_zero]
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by linarith
  have hdiv_pos : 0 < ((m : ℝ) - 1) / n := div_pos hm1_pos hn_pos
  positivity

/-! ### `(1, q, 1)` stationary symmetry uniqueness and tangent quadratic sign witnesses -/

private lemma le_choose_of_pos_of_lt : ∀ {k i : ℕ}, 1 ≤ i → i < k → k ≤ k.choose i
  | 0, _, _, hik => by omega
  | 1, _, hi1, hik => by omega
  | k + 2, 0, hi1, _ => by omega
  | k + 2, 1, _, _ => by simp
  | k + 2, j + 2, _, hik => by
    rw [Nat.choose_succ_succ]
    have h1 : k + 1 ≤ (k + 1).choose (j + 1) := le_choose_of_pos_of_lt (by omega) (by omega)
    have h2 : 1 ≤ (k + 1).choose (j + 1).succ := Nat.choose_pos (by omega)
    omega

private lemma isReformulatedKKT_permMatrix_iff {m n : ℕ} (π : Equiv.Perm (Fin n))
    (u : Fin n → ℝ) (α β : ℝ) :
    IsReformulatedKKT m (π.permMatrix ℝ *ᵥ u) α β ↔ IsReformulatedKKT m u α β := by
  simp only [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff, Matrix.permMatrix_mulVec,
    dotProduct, Function.comp_apply, onesVec_apply]
  rw [Equiv.sum_comp π (fun i ↦ u i * u i), Equiv.sum_comp π (fun i ↦ u i * 1)]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ by simpa using h (π⁻¹ j), fun h i ↦ h (π i)⟩

private lemma quadForm_reformulatedHessian (m : ℕ) {n : ℕ} (α : ℝ) (u w : Fin n → ℝ) :
    w ⬝ᵥ (reformulatedHessian m α u *ᵥ w) =
      ∑ i : Fin n, (((m : ℝ) - 1) * u i ^ (m - 2) - α) * w i ^ 2 := by
  rw [reformulatedHessian_def]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec,
    dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_pair_threeBlockVec {n p q s : ℕ} (hpqs : p + q + s = n)
    (c d e c' d' e' : ℝ) (G : ℝ → ℝ → ℝ) :
    ∑ i : Fin n, G (threeBlockVec n p q c d e i) (threeBlockVec n p q c' d' e' i) =
      (p : ℝ) * G c c' + (q : ℝ) * G d d' + (s : ℝ) * G e e' := by
  subst hpqs
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · have h : ∀ i : Fin p,
        G (threeBlockVec (p + q + s) p q c d e (Fin.castAdd s (Fin.castAdd q i)))
          (threeBlockVec (p + q + s) p q c' d' e' (Fin.castAdd s (Fin.castAdd q i))) = G c c' :=
      fun i ↦ by simp [threeBlockVec_apply, i.2]
    simp_rw [h]; simp
  · have h : ∀ i : Fin q,
        G (threeBlockVec (p + q + s) p q c d e (Fin.castAdd s (Fin.natAdd p i)))
          (threeBlockVec (p + q + s) p q c' d' e' (Fin.castAdd s (Fin.natAdd p i))) = G d d' :=
      fun i ↦ by
        have h1 : ¬ (p + i.1 < p) := by omega
        have h2 : p + i.1 < p + q := by omega
        simp [threeBlockVec_apply, h1, h2]
    simp_rw [h]; simp
  · have h : ∀ i : Fin s,
        G (threeBlockVec (p + q + s) p q c d e (Fin.natAdd (p + q) i))
          (threeBlockVec (p + q + s) p q c' d' e' (Fin.natAdd (p + q) i)) = G e e' :=
      fun i ↦ by
        have h1 : ¬ (p + q + i.1 < p) := by omega
        have h2 : ¬ (p + q + i.1 < p + q) := by omega
        simp [threeBlockVec_apply, h1, h2]
    simp_rw [h]; simp

/-- For even `m ≥ 4`, if `e < d < c` are three distinct real roots of `x^{m-1} - α x - β = 0`,
then the diagonal Hessian values `(m - 1) x^{m-2} - α` are strictly positive at `c` and `e` and
strictly negative at `d`. -/
theorem threeVal_diag_hessian_signs {m : ℕ} (hm_even : Even m) (hm : 4 ≤ m)
    {c d e α β : ℝ} (hed : e < d) (hdc : d < c)
    (hc : c ^ (m - 1) - α * c - β = 0)
    (hd : d ^ (m - 1) - α * d - β = 0)
    (he : e ^ (m - 1) - α * e - β = 0) :
    0 < ((m : ℝ) - 1) * c ^ (m - 2) - α ∧
      ((m : ℝ) - 1) * d ^ (m - 2) - α < 0 ∧
      0 < ((m : ℝ) - 1) * e ^ (m - 2) - α := by
  let g : ℝ → ℝ := fun x ↦ x ^ (m - 1) - α * x - β
  let g' : ℝ → ℝ := fun x ↦ ((m : ℝ) - 1) * x ^ (m - 2) - α
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hd1 :=
      ((hasDerivAt_pow (m - 1) x).sub (HasDerivAt.const_mul α (hasDerivAt_id x))).sub_const β
    have hsub : m - 1 - 1 = m - 2 := by omega
    simpa [g, g', hm1_cast, hsub, mul_one, sub_zero] using hd1
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_zero hed hg_cont.continuousOn
    (by dsimp [g]; linarith) (fun x _ ↦ hg_deriv x)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_zero hdc hg_cont.continuousOn
    (by dsimp [g]; linarith) (fun x _ ↦ hg_deriv x)
  dsimp [g'] at hξ₁_eq hξ₂_eq
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm2_even : Even (m - 2) := by
    obtain ⟨r, rfl⟩ := hm_even
    exact ⟨r - 1, by omega⟩
  have hm2_ne : m - 2 ≠ 0 := by omega
  have hpow_eq : |ξ₁| ^ (m - 2) = |ξ₂| ^ (m - 2) := by
    rw [hm2_even.pow_abs, hm2_even.pow_abs]
    have hmul : ((m : ℝ) - 1) * ξ₁ ^ (m - 2) = ((m : ℝ) - 1) * ξ₂ ^ (m - 2) := by linarith
    exact mul_left_cancel₀ hm1_pos.ne' hmul
  have habs_eq : |ξ₁| = |ξ₂| := by
    rcases lt_trichotomy |ξ₁| |ξ₂| with hlt | heq | hgt
    · exact absurd hpow_eq (pow_lt_pow_left₀ hlt (abs_nonneg _) hm2_ne).ne
    · exact heq
    · exact absurd hpow_eq.symm (pow_lt_pow_left₀ hgt (abs_nonneg _) hm2_ne).ne
  have hξ_lt : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  have hξ_sum : ξ₁ = -ξ₂ := by
    rcases abs_eq_abs.mp habs_eq with h1 | h2
    · linarith
    · exact h2
  have hξ₂_pos : 0 < ξ₂ := by linarith
  have hα_eq : α = ((m : ℝ) - 1) * ξ₂ ^ (m - 2) := by linarith
  have hc_pos : ξ₂ < |c| := by
    have : 0 < c := hξ₂_pos.trans hξ₂_mem.2
    rw [abs_of_pos this]
    exact hξ₂_mem.2
  have hd_abs : |d| < ξ₂ := abs_lt.mpr ⟨by linarith [hξ₁_mem.2], hξ₂_mem.1⟩
  have he_pos : ξ₂ < |e| := by
    have he_neg : e < 0 := by linarith [hξ₁_mem.1]
    rw [abs_of_neg he_neg]
    linarith [hξ₁_mem.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hα_eq, ← hm2_even.pow_abs c]
    have hlt := pow_lt_pow_left₀ hc_pos hξ₂_pos.le hm2_ne
    nlinarith
  · rw [hα_eq, ← hm2_even.pow_abs d]
    have hlt := pow_lt_pow_left₀ hd_abs (abs_nonneg d) hm2_ne
    nlinarith
  · rw [hα_eq, ← hm2_even.pow_abs e]
    have hlt := pow_lt_pow_left₀ he_pos hξ₂_pos.le hm2_ne
    nlinarith

private lemma false_of_neg_mid_one_q_one {r q : ℕ} (hr : 1 ≤ r) (hq : 1 ≤ q)
    (h_excl : ¬ (q = 1 ∧ r = 1)) (hk_odd : Odd (r + 2))
    {c d e α : ℝ} (hed : e < d) (hd_neg : d < 0)
    (hsum : c + (q : ℝ) * d + e = 0)
    (hcd : c ^ (r + 2) - α * c = d ^ (r + 2) - α * d)
    (hde : d ^ (r + 2) - α * d = e ^ (r + 2) - α * e) : False := by
  let a : ℝ := -d
  let b : ℝ := -e
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_pos : 0 < b := ha_pos.trans hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_eq : c = b + (q : ℝ) * a := by dsimp [a, b]; linarith
  have hda : d ^ (r + 2) = -a ^ (r + 2) := by
    have : d = -a := by dsimp [a]; ring
    rw [this, hk_odd.neg_pow]
  have heb : e ^ (r + 2) = -b ^ (r + 2) := by
    have : e = -b := by dsimp [b]; ring
    rw [this, hk_odd.neg_pow]
  have hba_pow : b ^ (r + 2) - a ^ (r + 2) = α * (b - a) := by
    dsimp [a, b]
    linarith [hda, heb, hde]
  have hα : α = ∑ j ∈ Finset.range (r + 2), a ^ j * b ^ (r + 1 - j) := by
    have hgeom : (∑ j ∈ Finset.range (r + 2), a ^ j * b ^ (r + 1 - j)) * (b - a) =
        b ^ (r + 2) - a ^ (r + 2) := by
      have hg := geom_sum₂_mul a b (r + 2)
      have hsub : r + 2 - 1 = r + 1 := rfl
      rw [hsub] at hg
      linear_combination -1 * hg
    exact mul_right_cancel₀ hba_pos.ne' (hba_pow.symm.trans hgeom.symm)
  have hα_lt : α < ((r + 2 : ℕ) : ℝ) * b ^ (r + 1) := by
    have hconst : ((r + 2 : ℕ) : ℝ) * b ^ (r + 1) =
        ∑ _j ∈ Finset.range (r + 2), b ^ (r + 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hα, hconst]
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    · have hj_lt : j < r + 2 := Finset.mem_range.mp hj
      calc a ^ j * b ^ (r + 1 - j)
        _ ≤ b ^ j * b ^ (r + 1 - j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_pos.le hab.le j)
            (pow_nonneg hb_pos.le _)
        _ = b ^ (r + 1) := by rw [← pow_add]; congr 1; omega
    · calc a ^ 1 * b ^ (r + 1 - 1)
        _ = a * b ^ r := by rw [pow_one, Nat.add_sub_cancel]
        _ < b * b ^ r := mul_lt_mul_of_pos_right hab (pow_pos hb_pos r)
        _ = b ^ (r + 1) := by rw [← pow_succ']
  let φ : ℝ → ℝ := fun x ↦ x ^ (r + 2) + a ^ (r + 2) - α * (x + a)
  have hφ_c : φ c = 0 := by
    dsimp [φ]
    have : d = -a := by dsimp [a]; ring
    linarith [hcd, hda, this]
  have hφ_mono : ∀ {x y : ℝ}, b ≤ x → x < y → φ x < φ y := by
    intro x y hbx hxy
    have hy_pos : 0 < y := (hb_pos.trans_le hbx).trans hxy
    have hdiff : φ y - φ x =
        ((∑ j ∈ Finset.range (r + 2), y ^ j * x ^ (r + 1 - j)) - α) * (y - x) := by
      have hg := geom_sum₂_mul y x (r + 2)
      have hsub : r + 2 - 1 = r + 1 := rfl
      rw [hsub] at hg; dsimp [φ]; linear_combination -1 * hg
    have hsum_ge : ((r + 2 : ℕ) : ℝ) * b ^ (r + 1) ≤
        ∑ j ∈ Finset.range (r + 2), y ^ j * x ^ (r + 1 - j) := by
      have hconst : ((r + 2 : ℕ) : ℝ) * b ^ (r + 1) =
          ∑ _j ∈ Finset.range (r + 2), b ^ (r + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < r + 2 := Finset.mem_range.mp hj
      calc b ^ (r + 1)
        _ = b ^ j * b ^ (r + 1 - j) := by rw [← pow_add]; congr 1; omega
        _ ≤ y ^ j * x ^ (r + 1 - j) :=
          mul_le_mul (pow_le_pow_left₀ hb_pos.le (hbx.trans hxy.le) j)
            (pow_le_pow_left₀ hb_pos.le hbx (r + 1 - j))
            (pow_nonneg hb_pos.le _) (pow_nonneg hy_pos.le _)
    have hpos : 0 < φ y - φ x := by rw [hdiff]; exact mul_pos (by linarith) (sub_pos.mpr hxy)
    linarith
  have hφ_ab : φ (a + b) =
      ∑ j ∈ Finset.range (r + 1),
        (((r + 2).choose (j + 1) : ℝ) - 3) * (a ^ (j + 1) * b ^ (r + 1 - j)) := by
    have hbinom : (a + b) ^ (r + 2) =
        (∑ j ∈ Finset.range (r + 1),
          ((r + 2).choose (j + 1) : ℝ) * (a ^ (j + 1) * b ^ (r + 1 - j))) +
          b ^ (r + 2) + a ^ (r + 2) := by
      rw [add_pow a b (r + 2), Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
        one_mul, Nat.choose_zero_right]
      have hmid : ∑ k ∈ Finset.range (r + 1),
          a ^ (k + 1) * b ^ (r + 2 - (k + 1)) * ((r + 2).choose (k + 1) : ℝ) =
          ∑ k ∈ Finset.range (r + 1),
            ((r + 2).choose (k + 1) : ℝ) * (a ^ (k + 1) * b ^ (r + 1 - k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hexp : r + 2 - (k + 1) = r + 1 - k := by omega
          rw [hexp]; ring
      rw [hmid]
    have haα : a * α =
        (∑ j ∈ Finset.range (r + 1), a ^ (j + 1) * b ^ (r + 1 - j)) + a ^ (r + 2) := by
      rw [hα, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have h1 : a * a ^ (r + 1) = a ^ (r + 2) := by rw [← pow_succ']
      have h2 : ∑ x ∈ Finset.range (r + 1), a * (a ^ x * b ^ (r + 1 - x)) =
          ∑ x ∈ Finset.range (r + 1), a ^ (x + 1) * b ^ (r + 1 - x) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, ← pow_succ']
      rw [h1, h2]
    have hsplit : α * (a + b + a) = (b ^ (r + 2) - a ^ (r + 2)) + 3 * (a * α) := by
      rw [hba_pow]; ring
    dsimp [φ]
    rw [hbinom, hsplit, haα]
    have h3 : 3 * ∑ j ∈ Finset.range (r + 1), a ^ (j + 1) * b ^ (r + 1 - j) =
        ∑ j ∈ Finset.range (r + 1), 3 * (a ^ (j + 1) * b ^ (r + 1 - j)) := Finset.mul_sum _ _ _
    have hsub_sum :
        (∑ j ∈ Finset.range (r + 1),
          ((r + 2).choose (j + 1) : ℝ) * (a ^ (j + 1) * b ^ (r + 1 - j))) -
        (∑ j ∈ Finset.range (r + 1), 3 * (a ^ (j + 1) * b ^ (r + 1 - j))) =
        ∑ j ∈ Finset.range (r + 1),
          (((r + 2).choose (j + 1) : ℝ) - 3) * (a ^ (j + 1) * b ^ (r + 1 - j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [h3, hsub_sum]
  by_cases hr1 : r = 1
  · subst hr1
    have hφ0 : φ (a + b) = 0 := by rw [hφ_ab]; simp [Finset.sum_range_succ]
    have hq_cast : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    have hab_lt_c : a + b < c := by rw [hc_eq]; nlinarith
    linarith [hφ_mono (by linarith : b ≤ a + b) hab_lt_c]
  · have hr3 : 3 ≤ r := by obtain ⟨t, ht⟩ := hk_odd; omega
    have hφ_pos : 0 < φ (a + b) := by
      rw [hφ_ab]
      refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hj_lt : j < r + 1 := Finset.mem_range.mp hj
      have hch : r + 2 ≤ (r + 2).choose (j + 1) :=
        le_choose_of_pos_of_lt (by omega) (by omega)
      have hch5 : (5 : ℝ) ≤ ((r + 2).choose (j + 1) : ℝ) := by exact_mod_cast (by omega : 5 ≤ _)
      exact mul_pos (by linarith) (mul_pos (pow_pos ha_pos _) (pow_pos hb_pos _))
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hab_le_c : a + b ≤ c := by rw [hc_eq]; nlinarith
    rcases eq_or_lt_of_le hab_le_c with heq_c | hlt_c
    · linarith [heq_c ▸ hφ_pos]
    · linarith [hφ_mono (by linarith : b ≤ a + b) hlt_c]

private lemma kkt_entries_threeBlockVec {m n p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hpqs : p + q + s = n) {c d e α β : ℝ} {π : Equiv.Perm (Fin n)}
    (hkkt : IsReformulatedKKT m (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) α β) :
    (c ^ (m - 1) - α * c - β = 0) ∧
      (d ^ (m - 1) - α * d - β = 0) ∧
      (e ^ (m - 1) - α * e - β = 0) := by
  have hkkt0 := ((isReformulatedKKT_iff _ _ α β).mp
    ((isReformulatedKKT_permMatrix_iff π _ α β).mp hkkt)).2
  have hp0 : 0 < p := by omega
  have h2 : p < p + q := by omega
  have h3 : ¬ (p + q < p) := by omega
  exact ⟨by simpa [threeBlockVec_apply, hp0] using hkkt0 ⟨0, by omega⟩,
    by simpa [threeBlockVec_apply, h2] using hkkt0 ⟨p, by omega⟩,
    by simpa [threeBlockVec_apply, h3] using hkkt0 ⟨p + q, by omega⟩⟩

/-- For even `m ≥ 4`, `q ≥ 1`, `n = q + 2`, and `(n, m) ≠ (3, 4)`, every three-valued KKT point of
shape `(1, q, 1)` with `e < d < c` is forced to be antisymmetric with `d = 0`, `c = 1 / √2`,
`e = -1 / √2`, `β = 0`, and `α = (1 / 2)^{(m - 2) / 2}`. -/
theorem threeBlockVec_one_q_one_eq_zero_symm {m : ℕ} (hm_even : Even m) (hm : 4 ≤ m)
    {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn_eq : n = q + 2) (hnm : (n, m) ≠ (3, 4))
    {c d e α β : ℝ} (hed : e < d) (hdc : d < c) {π : Equiv.Perm (Fin n)}
    (hkkt : IsReformulatedKKT m (π.permMatrix ℝ *ᵥ threeBlockVec n 1 q c d e) α β) :
    d = 0 ∧ c = 1 / Real.sqrt 2 ∧ e = -1 / Real.sqrt 2 ∧ β = 0 ∧
      α = (1 / 2 : ℝ) ^ ((m - 2) / 2) := by
  have hkkt0 : IsReformulatedKKT m (threeBlockVec n 1 q c d e) α β :=
    (isReformulatedKKT_permMatrix_iff π _ α β).mp hkkt
  obtain ⟨hu1, hu0⟩ := mem_reformulatedFeasibleSet_iff.mp
    ((isReformulatedKKT_iff _ _ α β).mp hkkt0).1
  have hpqs : 1 + q + 1 = n := by omega
  obtain ⟨hc_kkt, hd_kkt, he_kkt⟩ :=
    kkt_entries_threeBlockVec (le_refl 1) hq (le_refl 1) hpqs hkkt
  have hsum : c + (q : ℝ) * d + e = 0 := by
    have h := sum_pair_threeBlockVec hpqs c d e 0 0 0 (fun x _ ↦ x * 1)
    have hd : ∑ i : Fin n, threeBlockVec n 1 q c d e i * 1 = 0 := by
      simpa [dotProduct] using hu0
    rw [hd] at h; push_cast at h; linarith
  have hsq : c ^ 2 + (q : ℝ) * d ^ 2 + e ^ 2 = 1 := by
    have h := sum_pair_threeBlockVec hpqs c d e 0 0 0 (fun x _ ↦ x * x)
    have hd : ∑ i : Fin n, threeBlockVec n 1 q c d e i * threeBlockVec n 1 q c d e i = 1 := hu1
    rw [hd] at h; push_cast at h; nlinarith
  let r : ℕ := m - 3
  have hr1 : 1 ≤ r := by omega
  have hmr : m - 1 = r + 2 := by omega
  have hk_odd : Odd (r + 2) := by obtain ⟨t, ht⟩ := hm_even; exact ⟨t - 1, by omega⟩
  have h_excl : ¬ (q = 1 ∧ r = 1) := by
    rintro ⟨hq1, hr_eq⟩
    have hm4 : m = 4 := by obtain ⟨t, ht⟩ := hm_even; omega
    exact hnm (Prod.ext (by omega) hm4)
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
    · exfalso
      exact false_of_neg_mid_one_q_one (α := α) hr1 hq h_excl hk_odd hed hd_neg hsum
        (by rw [← hmr]; linarith) (by rw [← hmr]; linarith)
    · exact hd_zero
    · exfalso
      have hneg_c : (-c) ^ (r + 2) = -(c ^ (r + 2)) := hk_odd.neg_pow c
      have hneg_d : (-d) ^ (r + 2) = -(d ^ (r + 2)) := hk_odd.neg_pow d
      have hneg_e : (-e) ^ (r + 2) = -(e ^ (r + 2)) := hk_odd.neg_pow e
      exact false_of_neg_mid_one_q_one (c := -e) (d := -d) (e := -c) (α := α)
        hr1 hq h_excl hk_odd (by linarith) (by linarith) (by linarith)
        (by rw [hneg_e, hneg_d]; rw [hmr] at hd_kkt he_kkt; linarith)
        (by rw [hneg_d, hneg_c]; rw [hmr] at hc_kkt hd_kkt; linarith)
  have he_eq : e = -c := by rw [hd0, mul_zero, add_zero] at hsum; linarith
  have hc_pos : 0 < c := by linarith
  have hc_sq : c ^ 2 = 1 / 2 := by subst hd0 he_eq; nlinarith
  have hc_val : c = 1 / Real.sqrt 2 := by
    have hsqrt : Real.sqrt (c ^ 2) = Real.sqrt (1 / 2) := congrArg Real.sqrt hc_sq
    rw [Real.sqrt_sq hc_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
    exact hsqrt
  have he_val : e = -1 / Real.sqrt 2 := by rw [he_eq, hc_val]; ring
  have hβ_val : β = 0 := by
    have hm1_ne : m - 1 ≠ 0 := by omega
    rw [hd0, zero_pow hm1_ne, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hd_kkt
    exact hd_kkt
  have hα_val : α = (1 / 2 : ℝ) ^ ((m - 2) / 2) := by
    have hc_pow : c ^ (m - 2) * c = α * c := by
      have hp : c ^ (m - 1) = c ^ (m - 2) * c := by rw [← pow_succ]; congr 1; omega
      linarith [hc_kkt, hp, hβ_val]
    have hα_c : α = c ^ (m - 2) := (mul_left_cancel₀ hc_pos.ne' (by linarith)).symm
    let k₂ : ℕ := (m - 2) / 2
    have hm2_eq : m - 2 = 2 * k₂ := by dsimp [k₂]; obtain ⟨t, rfl⟩ := hm_even; omega
    change α = (1 / 2 : ℝ) ^ k₂
    rw [hα_c, hm2_eq, pow_mul, hc_sq]
  exact ⟨hd0, hc_val, he_val, hβ_val, hα_val⟩

private lemma exists_two_index_tangent_witness {m n : ℕ} {α : ℝ} (u₀ : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {v₀ : ℝ}
    (hu₁ : u₀ i₁ = v₀) (hu₂ : u₀ i₂ = v₀) :
    ∃ w : Fin n → ℝ,
      (π.permMatrix ℝ *ᵥ u₀) ⬝ᵥ w = 0 ∧
      onesVec n ⬝ᵥ w = 0 ∧
      w ≠ 0 ∧
      w ⬝ᵥ (reformulatedHessian m α (π.permMatrix ℝ *ᵥ u₀) *ᵥ w) =
        2 * (((m : ℝ) - 1) * v₀ ^ (m - 2) - α) := by
  let w₀ : Fin n → ℝ := fun k ↦ if k = i₁ then 1 else if k = i₂ then -1 else 0
  let w : Fin n → ℝ := w₀ ∘ π
  have hsum_diff : ∀ f : Fin n → ℝ, ∑ k : Fin n, f k * w₀ k = f i₁ - f i₂ := fun f ↦ by
    have hterm : ∀ k : Fin n,
        f k * w₀ k = (if k = i₁ then f i₁ else 0) - (if k = i₂ then f i₂ else 0) := fun k ↦ by
      by_cases h1 : k = i₁
      · subst h1; simp [w₀, hne]
      · by_cases h2 : k = i₂
        · subst h2; simp [w₀, h1]
        · simp [w₀, h1, h2]
    simp [hterm, Finset.sum_sub_distrib]
  have hw₀_sq : ∀ k : Fin n,
      w₀ k ^ 2 = (if k = i₁ then (1 : ℝ) else 0) + (if k = i₂ then 1 else 0) := fun k ↦ by
    by_cases h1 : k = i₁
    · subst h1; simp [w₀, hne]
    · by_cases h2 : k = i₂
      · subst h2; simp [w₀, h1]
      · simp [w₀, h1, h2]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.permMatrix_mulVec, dotProduct, w, Function.comp_apply]
    rw [Equiv.sum_comp π (fun k ↦ u₀ k * w₀ k), hsum_diff, hu₁, hu₂, sub_self]
  · simp only [dotProduct, onesVec_apply, w, Function.comp_apply]
    rw [Equiv.sum_comp π (fun k ↦ 1 * w₀ k), hsum_diff, sub_self]
  · intro hw0
    have h := congrFun hw0 (π⁻¹ i₁)
    simp [w, w₀] at h
  · rw [quadForm_reformulatedHessian]
    simp only [Matrix.permMatrix_mulVec, w, Function.comp_apply]
    rw [Equiv.sum_comp π (fun k ↦ (((m : ℝ) - 1) * u₀ k ^ (m - 2) - α) * w₀ k ^ 2)]
    simp_rw [hw₀_sq, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    simp [hu₁, hu₂]
    ring

/-- For even `m ≥ 4` with `(n, m) ≠ (3, 4)`, every three-valued KKT point of block sizes
`(p, q, s)` (`p, q, s ≥ 1`, `p + q + s = n`) and `e < d < c` admits a nonzero tangent vector `w`
with strictly positive Hessian quadratic form `wᵀ H(u) w > 0`. -/
theorem exists_pos_tangent_quad_threeBlockVec {m n : ℕ} (hm_even : Even m) (hm : 4 ≤ m)
    (hnm : (n, m) ≠ (3, 4)) {p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hpqs : p + q + s = n) {c d e α β : ℝ} (hed : e < d) (hdc : d < c)
    {π : Equiv.Perm (Fin n)}
    (hkkt : IsReformulatedKKT m (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) α β) :
    ∃ w : Fin n → ℝ,
      (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) ⬝ᵥ w = 0 ∧
      onesVec n ⬝ᵥ w = 0 ∧
      w ≠ 0 ∧
      0 < w ⬝ᵥ (reformulatedHessian m α (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) *ᵥ w) := by
  obtain ⟨hc_kkt, hd_kkt, he_kkt⟩ := kkt_entries_threeBlockVec hp hq hs hpqs hkkt
  obtain ⟨hσc, _, hσe⟩ := threeVal_diag_hessian_signs hm_even hm hed hdc hc_kkt hd_kkt he_kkt
  by_cases hp2 : 2 ≤ p
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    obtain ⟨w, hw1, hw2, hw3, hw4⟩ :=
      exists_two_index_tangent_witness (m := m) (α := α) (v₀ := c)
        (threeBlockVec n p q c d e) π hne
        (by simp [threeBlockVec_apply, hp0]) (by simp [threeBlockVec_apply, hp1])
    exact ⟨w, hw1, hw2, hw3, by linarith⟩
  · by_cases hs2 : 2 ≤ s
    · have hne : (⟨p + q, by omega⟩ : Fin n) ≠ ⟨p + q + 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have h1 : ¬ (p + q < p) := by omega
      have h2 : ¬ (p + q + 1 < p) := by omega
      have h3 : ¬ (p + q + 1 < p + q) := by omega
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ :=
        exists_two_index_tangent_witness (m := m) (α := α) (v₀ := e)
          (threeBlockVec n p q c d e) π hne
          (by simp [threeBlockVec_apply, h1]) (by simp [threeBlockVec_apply, h2, h3])
      exact ⟨w, hw1, hw2, hw3, by linarith⟩
    · have hp1 : p = 1 := by omega
      have hs1 : s = 1 := by omega
      subst hp1 hs1
      obtain ⟨hd0, hc_val, he_val, _, hα_val⟩ :=
        threeBlockVec_one_q_one_eq_zero_symm hm_even hm hq (by omega) hnm hed hdc hkkt
      let w₀ : Fin n → ℝ := threeBlockVec n 1 q 1 (-2 / (q : ℝ)) 1
      let w : Fin n → ℝ := w₀ ∘ π
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hm2_even : Even (m - 2) := by obtain ⟨t, rfl⟩ := hm_even; exact ⟨t - 1, by omega⟩
      let k₂ : ℕ := (m - 2) / 2
      have hm2_eq : m - 2 = 2 * k₂ := by dsimp [k₂]; obtain ⟨t, rfl⟩ := hm_even; omega
      have hc_pow : c ^ (m - 2) = α := by
        have hcsq : c ^ 2 = 1 / 2 := by
          rw [hc_val, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        change c ^ (m - 2) = α
        rw [hm2_eq, pow_mul, hcsq, hα_val]
      have he_pow : e ^ (m - 2) = α := by
        have hec : e = -c := by rw [he_val, hc_val]; ring
        rw [hec, hm2_even.neg_pow, hc_pow]
      have hd_pow : d ^ (m - 2) = 0 := by rw [hd0, zero_pow (by omega)]
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.permMatrix_mulVec, dotProduct, w, Function.comp_apply]
        rw [Equiv.sum_comp π (fun k ↦ threeBlockVec n 1 q c d e k * w₀ k),
          sum_pair_threeBlockVec hpqs c d e 1 (-2 / (q : ℝ)) 1 (fun x y ↦ x * y), hd0]
        have hec : e = -c := by rw [he_val, hc_val]; ring
        rw [hec]; push_cast; ring
      · simp only [dotProduct, onesVec_apply, w, Function.comp_apply]
        rw [Equiv.sum_comp π (fun k ↦ 1 * w₀ k)]
        have h := sum_pair_threeBlockVec hpqs 0 0 0 1 (-2 / (q : ℝ)) 1 (fun _ y ↦ 1 * y)
        dsimp [w₀]; rw [h]; push_cast; field_simp [hq_pos.ne']; ring
      · intro hw0
        have h := congrFun hw0 (π⁻¹ ⟨0, by omega⟩)
        simp [w, w₀, threeBlockVec_apply] at h
      · rw [quadForm_reformulatedHessian]
        simp only [Matrix.permMatrix_mulVec, w, Function.comp_apply]
        rw [Equiv.sum_comp π
          (fun k ↦ (((m : ℝ) - 1) * threeBlockVec n 1 q c d e k ^ (m - 2) - α) * w₀ k ^ 2)]
        have h := sum_pair_threeBlockVec hpqs c d e 1 (-2 / (q : ℝ)) 1
          (fun x y ↦ (((m : ℝ) - 1) * x ^ (m - 2) - α) * y ^ 2)
        dsimp [w₀]; rw [h, hc_pow, hd_pow, he_pow]; push_cast
        have hsimp :
            1 * ((((m : ℝ) - 1) * α - α) * 1 ^ 2) +
              (q : ℝ) * ((((m : ℝ) - 1) * 0 - α) * (-2 / (q : ℝ)) ^ 2) +
              1 * ((((m : ℝ) - 1) * α - α) * 1 ^ 2) =
            2 * α * ((m : ℝ) - 2 - 2 / (q : ℝ)) := by field_simp [hq_pos.ne']; ring
        rw [hsimp]
        have hα_pos : 0 < α := by rw [hα_val]; positivity
        have hfac_pos : 0 < (m : ℝ) - 2 - 2 / (q : ℝ) := by
          by_cases hm4 : m = 4
          · subst hm4
            have hq2 : 2 ≤ q := by
              by_contra! hlt
              exact hnm (Prod.ext (by omega) rfl)
            have hdiv_le : 2 / (q : ℝ) ≤ 1 :=
              (div_le_one hq_pos).mpr (by exact_mod_cast hq2)
            norm_num; linarith
          · have hm6 : (6 : ℝ) ≤ m := by
              exact_mod_cast (by obtain ⟨t, rfl⟩ := hm_even; omega : 6 ≤ m)
            have hq1_cast : (1 : ℝ) ≤ q := by exact_mod_cast hq
            have hdiv_le : 2 / (q : ℝ) ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
            linarith
        positivity

/-- For even `m ≥ 4`, every three-valued KKT point of block sizes `(p, q, s)` with `p ≥ 1`,
`q ≥ 2`, `s ≥ 1`, `p + q + s = n`, and `e < d < c` admits a nonzero tangent vector `w` with
strictly negative Hessian quadratic form `wᵀ H(u) w < 0`. -/
theorem exists_neg_tangent_quad_threeBlockVec_of_two_le_q {m n : ℕ} (hm_even : Even m)
    (hm : 4 ≤ m) {p q s : ℕ} (hp : 1 ≤ p) (hq2 : 2 ≤ q) (hs : 1 ≤ s) (hpqs : p + q + s = n)
    {c d e α β : ℝ} (hed : e < d) (hdc : d < c) {π : Equiv.Perm (Fin n)}
    (hkkt : IsReformulatedKKT m (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) α β) :
    ∃ w : Fin n → ℝ,
      (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) ⬝ᵥ w = 0 ∧
      onesVec n ⬝ᵥ w = 0 ∧
      w ≠ 0 ∧
      w ⬝ᵥ (reformulatedHessian m α (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) *ᵥ w) < 0 := by
  obtain ⟨hc_kkt, hd_kkt, he_kkt⟩ :=
    kkt_entries_threeBlockVec hp (by omega) hs hpqs hkkt
  obtain ⟨_, hσd, _⟩ := threeVal_diag_hessian_signs hm_even hm hed hdc hc_kkt hd_kkt he_kkt
  have hne : (⟨p, by omega⟩ : Fin n) ≠ ⟨p + 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have h2 : p < p + q := by omega
  have h3 : ¬ (p + 1 < p) := by omega
  have h4 : p + 1 < p + q := by omega
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ :=
    exists_two_index_tangent_witness (m := m) (α := α) (v₀ := d)
      (threeBlockVec n p q c d e) π hne
      (by simp [threeBlockVec_apply, h2]) (by simp [threeBlockVec_apply, h3, h4])
  exact ⟨w, hw1, hw2, hw3, by linarith⟩

end Papers.arxiv_2303_00274
