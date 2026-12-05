module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Coded Matrix Computations for D2D-enabled Linearized
   Federated Learning", arXiv:2302.12305 (v1), https://arxiv.org/abs/2302.12305v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2302_12305.CyclicWindow

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order

/-!
# Homogeneous Distributed Coded Matrix-Vector Multiplication (`arXiv:2302.12305`)

This module formalizes Algorithm 1 (`Alg:New_matvec`), the server linear decoding procedure,
Theorem 1 (`thm:matvec`) establishing resilience to any $s = n - k_A$ stragglers via Hall's
marriage theorem and the Schwartz–Zippel lemma, and Example 1 (`homogen_12_edited.tex`) for
$n = 12$ clients ($k_A = 10$ active, $s = 2$ passive).

## Main declarations

* `assembleBlockColumns`: concatenates $k_A$ block-columns
  $\mathbf{A}_0, \dots, \mathbf{A}_{k_A - 1}$ into
  $\mathbf{A} = [\mathbf{A}_0 \mid \cdots \mid \mathbf{A}_{k_A - 1}]$.
* `codedSubmatrix`, `encodingMatrix`, `subEncodingMatrix`: coded submatrices
  $\tilde{\mathbf{A}}_i$ assigned by Algorithm 1 and the induced $k_A \times k_A$ linear system
  matrix for any $k_A$ responding clients.
* `subEncodingMatrix_mul_uncoded_eq_coded`, `decodeBlockProducts`,
  `recover_assembleBlockColumns_transpose_mulVec`: exact server recovery of
  $\mathbf{A}^T \mathbf{x}$ whenever the $k_A \times k_A$ sub-encoding matrix is nonsingular.
* `subEncodingMatrixPoly`, `det_subEncodingMatrixPoly_ne_zero`,
  `totalDegree_det_subEncodingMatrixPoly_le`: polynomial encoding determinant is nonzero (via
  Hall-matching permutation specialization) and has total degree at most $k_A$.
* `schwartz_zippel_det_zero_bound`, `exists_straggler_resilient_coding`,
  `exists_straggler_resilient_coding_infinite`: Theorem 1 (`thm:matvec`) establishing both the
  Schwartz–Zippel zero-determinant probability bound $k_A / \lvert S \rvert$ and the existence of a
  coding assignment resilient to any $s = n - k_A$ stragglers (in particular over $\mathbb{R}$).
* `example_homogeneous_12`: verification of Example 1 ($k_A = 10$, $s = 2$, $n = 12$,
  $\omega_A = 3$, explicit windows matching Figure 1, active fan-out $3$, and $2$-straggler
  resilience).

## Source correspondence

* Section 2, Equation (1) (`eq:disjointA`, `icassp_sub_edited.tex` lines 234–238):
  `assembleBlockColumns`.
* Section 3, Algorithm 1 (`Alg:New_matvec`, `icassp_sub_edited.tex` lines 251–269):
  `codedSubmatrix`, `encodingMatrix`, `subEncodingMatrix`, `decodeBlockProducts`.
* Section 3, Theorem 1 (`thm:matvec`, `icassp_sub_edited.tex` lines 281–313):
  `det_subEncodingMatrixPoly_ne_zero`, `schwartz_zippel_det_zero_bound`,
  `exists_straggler_resilient_coding`, `exists_straggler_resilient_coding_infinite`.
* Section 3, Example 1 (`homogen_12_edited.tex` lines 1–80, `icassp_sub_edited.tex` lines 317–321):
  `example_homogeneous_12`.
-/

public section

namespace Papers.arxiv_2302_12305

open scoped Matrix

/-- Concatenates `k_A` block-columns `A_blk q : Matrix (Fin t) (Fin α) F` horizontally into
$\mathbf{A} = [\mathbf{A}_0 \mid \mathbf{A}_1 \mid \cdots \mid \mathbf{A}_{k_A - 1}]$. -/
@[expose] def assembleBlockColumns {F : Type*} {k_A t α : ℕ}
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) : Matrix (Fin t) (Fin k_A × Fin α) F :=
  Matrix.of fun row col ↦ A_blk col.1 row col.2

/-- Entry evaluation of `assembleBlockColumns`. -/
@[simp]
theorem assembleBlockColumns_apply {F : Type*} {k_A t α : ℕ}
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (row : Fin t) (col : Fin k_A × Fin α) :
    assembleBlockColumns A_blk row col = A_blk col.1 row col.2 :=
  rfl

/-- Coded submatrix
$\tilde{\mathbf{A}}_i = \sum_{d=0}^{s} r_{i, d} \mathbf{A}_{(i + d) \bmod k_A}$
assigned to client $W_i$ ($0 \le i < k_A + s$) by Algorithm 1. -/
@[expose] def codedSubmatrix {F : Type*} [Semiring F] {k_A s t α : ℕ} (hk : 0 < k_A)
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) (i : Fin (k_A + s)) :
    Matrix (Fin t) (Fin α) F :=
  ∑ d : Fin (windowWeight s), r (i, d) • A_blk ⟨(i.val + d.val) % k_A, Nat.mod_lt _ hk⟩

/-- Entry evaluation of `codedSubmatrix`. -/
@[simp]
theorem codedSubmatrix_apply {F : Type*} [Semiring F] {k_A s t α : ℕ} (hk : 0 < k_A)
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) (i : Fin (k_A + s))
    (row : Fin t) (col : Fin α) :
    codedSubmatrix hk A_blk r i row col =
      ∑ d : Fin (windowWeight s),
        r (i, d) * A_blk ⟨(i.val + d.val) % k_A, Nat.mod_lt _ hk⟩ row col := by
  simp [codedSubmatrix, Matrix.sum_apply, Matrix.smul_apply]

/-- Global $(k_A + s) \times k_A$ encoding matrix $G(r)$ whose $(i, q)$-entry sums the coding
weights assigned by client $W_i$ to block-column $\mathbf{A}_q$. -/
@[expose] def encodingMatrix {F : Type*} [Semiring F] (k_A s : ℕ)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) : Matrix (Fin (k_A + s)) (Fin k_A) F :=
  Matrix.of fun i q ↦
    ∑ d : Fin (windowWeight s), if (i.val + d.val) % k_A = q.val then r (i, d) else 0

/-- Entry evaluation of `encodingMatrix`. -/
@[simp]
theorem encodingMatrix_apply {F : Type*} [Semiring F] (k_A s : ℕ)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) (i : Fin (k_A + s)) (q : Fin k_A) :
    encodingMatrix k_A s r i q =
      ∑ d : Fin (windowWeight s), if (i.val + d.val) % k_A = q.val then r (i, d) else 0 :=
  rfl

/-- The $k_A \times k_A$ system matrix induced by an ordered subset `e : Fin k_A ≃ 𝒞` of $k_A$
responding clients. -/
@[expose] def subEncodingMatrix {F : Type*} [Semiring F] {k_A s : ℕ}
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) : Matrix (Fin k_A) (Fin k_A) F :=
  (encodingMatrix k_A s r).submatrix (fun u ↦ (e u).1) id

/-- Entry evaluation of `subEncodingMatrix`. -/
@[simp]
theorem subEncodingMatrix_apply {F : Type*} [Semiring F] {k_A s : ℕ}
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) (u q : Fin k_A) :
    subEncodingMatrix e r u q =
      ∑ d : Fin (windowWeight s),
        if ((e u).1.val + d.val) % k_A = q.val then r ((e u).1, d) else 0 :=
  rfl

/-- Stacked matrix of true block-products $q \mapsto \mathbf{A}_q^T \mathbf{x}$. -/
@[expose] def uncodedBlockProducts {F : Type*} [Semiring F] {k_A t α : ℕ}
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F) :
    Matrix (Fin k_A) (Fin α) F :=
  Matrix.of fun q j ↦ ((A_blk q)ᵀ *ᵥ x) j

/-- Entry evaluation of `uncodedBlockProducts`. -/
@[simp]
theorem uncodedBlockProducts_apply {F : Type*} [Semiring F] {k_A t α : ℕ}
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F) (q : Fin k_A) (j : Fin α) :
    uncodedBlockProducts A_blk x q j = ((A_blk q)ᵀ *ᵥ x) j :=
  rfl

/-- Stacked matrix of coded products $u \mapsto \tilde{\mathbf{A}}_{e(u)}^T \mathbf{x}$ returned
by the $k_A$ fastest responding clients `e : Fin k_A ≃ 𝒞`. -/
@[expose] def codedClientProducts {F : Type*} [Semiring F] {k_A s t α : ℕ} (hk : 0 < k_A)
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F)
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞) : Matrix (Fin k_A) (Fin α) F :=
  Matrix.of fun u j ↦ ((codedSubmatrix hk A_blk r (e u).1)ᵀ *ᵥ x) j

/-- Entry evaluation of `codedClientProducts`. -/
@[simp]
theorem codedClientProducts_apply {F : Type*} [Semiring F] {k_A s t α : ℕ} (hk : 0 < k_A)
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F)
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞) (u : Fin k_A) (j : Fin α) :
    codedClientProducts hk A_blk x r e u j = ((codedSubmatrix hk A_blk r (e u).1)ᵀ *ᵥ x) j :=
  rfl

/-- Fundamental linear relation: the coded products returned by `e : Fin k_A ≃ 𝒞` equal
`subEncodingMatrix e r * uncodedBlockProducts A_blk x`. -/
theorem subEncodingMatrix_mul_uncoded_eq_coded {F : Type*} [CommSemiring F] {k_A s t α : ℕ}
    (hk : 0 < k_A) (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F)
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞) :
    subEncodingMatrix e r * uncodedBlockProducts A_blk x =
      codedClientProducts hk A_blk x r e := by
  ext u j
  rw [Matrix.mul_apply, codedClientProducts_apply, Matrix.mulVec, dotProduct]
  simp_rw [subEncodingMatrix_apply, uncodedBlockProducts_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, codedSubmatrix_apply]
  have h_sum_q : ∀ d : Fin (windowWeight s),
      (∑ q : Fin k_A, (if ((e u).1.val + d.val) % k_A = q.val then r ((e u).1, d) else 0) *
        ∑ ℓ : Fin t, A_blk q ℓ j * x ℓ) =
      r ((e u).1, d) *
        ∑ ℓ : Fin t, A_blk ⟨((e u).1.val + d.val) % k_A, Nat.mod_lt _ hk⟩ ℓ j * x ℓ := by
    intro d
    let q₀ : Fin k_A := ⟨((e u).1.val + d.val) % k_A, Nat.mod_lt _ hk⟩
    rw [Finset.sum_eq_single q₀]
    · simp [q₀]
    · intro q _ hne
      have hne_val : ((e u).1.val + d.val) % k_A ≠ q.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hne_val]
    · intro hnot
      exact absurd (Finset.mem_univ q₀) hnot
  calc
    ∑ q : Fin k_A, (∑ d : Fin (windowWeight s),
        if ((e u).1.val + d.val) % k_A = q.val then r ((e u).1, d) else 0) *
        ∑ ℓ : Fin t, A_blk q ℓ j * x ℓ
      = ∑ q : Fin k_A, ∑ d : Fin (windowWeight s),
          (if ((e u).1.val + d.val) % k_A = q.val then r ((e u).1, d) else 0) *
            ∑ ℓ : Fin t, A_blk q ℓ j * x ℓ := by
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_mul _ _ _
    _ = ∑ d : Fin (windowWeight s), ∑ q : Fin k_A,
          (if ((e u).1.val + d.val) % k_A = q.val then r ((e u).1, d) else 0) *
            ∑ ℓ : Fin t, A_blk q ℓ j * x ℓ := Finset.sum_comm
    _ = ∑ d : Fin (windowWeight s), r ((e u).1, d) *
          ∑ ℓ : Fin t, A_blk ⟨((e u).1.val + d.val) % k_A, Nat.mod_lt _ hk⟩ ℓ j * x ℓ :=
          Finset.sum_congr rfl fun d _ ↦ h_sum_q d
    _ = ∑ ℓ : Fin t, (∑ d : Fin (windowWeight s), r ((e u).1, d) *
          A_blk ⟨((e u).1.val + d.val) % k_A, Nat.mod_lt _ hk⟩ ℓ j) * x ℓ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm

/-- Server linear decoder inverting `subEncodingMatrix e r` on the received coded results. -/
noncomputable def decodeBlockProducts {F : Type*} [Field F] {k_A s α : ℕ}
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F) (Z : Matrix (Fin k_A) (Fin α) F) :
    Matrix (Fin k_A) (Fin α) F :=
  (subEncodingMatrix e r)⁻¹ * Z

/-- Whenever `subEncodingMatrix e r` has nonzero determinant, the server recovers every
block-column product $\mathbf{A}_q^T \mathbf{x}$ exactly. -/
theorem decodeBlockProducts_eq_uncoded {F : Type*} [Field F] {k_A s t α : ℕ} (hk : 0 < k_A)
    (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F)
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞)
    (hdet : (subEncodingMatrix e r).det ≠ 0) :
    decodeBlockProducts e r (codedClientProducts hk A_blk x r e) =
      uncodedBlockProducts A_blk x := by
  rw [decodeBlockProducts, ← subEncodingMatrix_mul_uncoded_eq_coded, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

/-- Exact recovery of every entry of the full product $\mathbf{A}^T \mathbf{x}$ from the $k_A$
responding clients whenever `subEncodingMatrix e r` is nonsingular. -/
theorem recover_assembleBlockColumns_transpose_mulVec {F : Type*} [Field F] {k_A s t α : ℕ}
    (hk : 0 < k_A) (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F)
    (r : Fin (k_A + s) × Fin (windowWeight s) → F)
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞)
    (hdet : (subEncodingMatrix e r).det ≠ 0) (q : Fin k_A) (j : Fin α) :
    ((assembleBlockColumns A_blk)ᵀ *ᵥ x) (q, j) =
      decodeBlockProducts e r (codedClientProducts hk A_blk x r e) q j := by
  rw [decodeBlockProducts_eq_uncoded hk A_blk x r e hdet]
  simp [Matrix.mulVec, dotProduct, assembleBlockColumns]

/-- Multivariate polynomial version of the $k_A \times k_A$ encoding submatrix over the
$(k_A + s)(s + 1)$ scalar coding indeterminates. -/
@[expose] noncomputable def subEncodingMatrixPoly (F : Type*) [CommSemiring F] {k_A s : ℕ}
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞) :
    Matrix (Fin k_A) (Fin k_A) (MvPolynomial (Fin ((k_A + s) * windowWeight s)) F) :=
  Matrix.of fun u q ↦
    ∑ d : Fin (windowWeight s),
      if ((e u).1.val + d.val) % k_A = q.val then
        MvPolynomial.X (finProdFinEquiv ((e u).1, d))
      else 0

/-- Evaluating `subEncodingMatrixPoly` at an assignment `v` recovers `subEncodingMatrix`. -/
theorem subEncodingMatrixPoly_map_eval {F : Type*} [CommSemiring F] {k_A s : ℕ}
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞)
    (v : Fin ((k_A + s) * windowWeight s) → F) :
    (subEncodingMatrixPoly F e).map (MvPolynomial.eval v) =
      subEncodingMatrix e (fun p ↦ v (finProdFinEquiv p)) := by
  ext u q
  simp only [Matrix.map_apply, subEncodingMatrixPoly, Matrix.of_apply, subEncodingMatrix_apply,
    map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

/-- **Non-vanishing of the polynomial encoding determinant** (Theorem 1 proof, Step 2):
using the Hall perfect matching $\sigma : \mathcal{C} \simeq \mathrm{Fin}\,k_A$ to specialize the
coding matrix to a permutation matrix of determinant $\pm 1$, the determinant polynomial
$\det(M_{\mathcal{C}}^{\mathrm{poly}})$ is nonzero over any field. -/
theorem det_subEncodingMatrixPoly_ne_zero (F : Type*) [Field F] {k_A s : ℕ} (hs : s < k_A)
    {𝒞 : Finset (Fin (k_A + s))} (h𝒞 : 𝒞.card = k_A) (e : Fin k_A ≃ 𝒞) :
    (subEncodingMatrixPoly F e).det ≠ 0 := by
  classical
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  obtain ⟨σ, hσ⟩ := exists_bijective_matching_kA_clients hs 𝒞 h𝒞
  let τ : Equiv.Perm (Fin k_A) := e.trans σ
  have hτ_mem : ∀ u : Fin k_A, τ u ∈ supportWindow k_A s hk (e u).1 := fun u ↦ hσ (e u)
  choose d_match hd_match using fun u ↦ (mem_supportWindow_iff).mp (hτ_mem u)
  let r₀ : Fin (k_A + s) × Fin (windowWeight s) → F := fun p ↦
    if ∃ u : Fin k_A, (e u).1 = p.1 ∧ d_match u = p.2 then 1 else 0
  let v₀ : Fin ((k_A + s) * windowWeight s) → F := fun idx ↦ r₀ (finProdFinEquiv.symm idx)
  have hr₀_eq : (fun p ↦ v₀ (finProdFinEquiv p)) = r₀ := by
    ext p
    dsimp [v₀]
    rw [Equiv.symm_apply_apply]
  have hM_perm :
      subEncodingMatrix e r₀ = Matrix.of fun u q ↦ if τ u = q then (1 : F) else 0 := by
    ext u q
    simp only [subEncodingMatrix_apply, Matrix.of_apply]
    by_cases hτuq : τ u = q
    · split_ifs
      rw [Finset.sum_eq_single (d_match u)]
      · have hmod_u : ((e u).1.val + (d_match u).val) % k_A = q.val :=
          (hd_match u).trans (congrArg Fin.val hτuq)
        split_ifs
        dsimp [r₀]
        split_ifs with hex
        · rfl
        · exact absurd ⟨u, rfl, rfl⟩ hex
      · intro d _ hd_ne
        split_ifs with hmod
        · exfalso
          have h_eq : ((e u).1.val + (d_match u).val) % k_A = ((e u).1.val + d.val) % k_A :=
            (hd_match u).trans ((congrArg Fin.val hτuq).trans hmod.symm)
          have hd₁ : (d_match u).val < k_A := Nat.lt_of_lt_of_le (d_match u).isLt hs
          have hd₂ : d.val < k_A := Nat.lt_of_lt_of_le d.isLt hs
          exact hd_ne (Fin.ext (eq_of_add_mod_eq hk hd₁ hd₂ h_eq)).symm
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ (d_match u)) hnot
    · split_ifs
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      split_ifs with hmod
      · dsimp [r₀]
        split_ifs with hex
        · exfalso
          rcases hex with ⟨u', hu'_eq, hd'_eq⟩
          have hu'_u : u' = u := e.injective (Subtype.ext hu'_eq)
          subst hu'_u
          subst hd'_eq
          exact absurd (Fin.ext ((hd_match u').symm.trans hmod)) hτuq
        · rfl
      · rfl
  have hperm_det : (Matrix.of fun u q : Fin k_A ↦ if τ u = q then (1 : F) else 0).det ≠ 0 := by
    have h_eq_one_sub : (Matrix.of fun u q : Fin k_A ↦ if τ u = q then (1 : F) else 0) =
        (1 : Matrix (Fin k_A) (Fin k_A) F).submatrix τ id := by
      ext u q
      simp [Matrix.one_apply, eq_comm]
    rw [h_eq_one_sub, Matrix.det_permute, Matrix.det_one, mul_one]
    exact Units.ne_zero (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign τ))
  intro hdet_zero
  have heval_zero : MvPolynomial.eval v₀ (subEncodingMatrixPoly F e).det = 0 := by
    rw [hdet_zero, map_zero]
  have h_map_eq : ((MvPolynomial.eval v₀).mapMatrix (subEncodingMatrixPoly F e)) =
      (subEncodingMatrixPoly F e).map (MvPolynomial.eval v₀) := rfl
  rw [RingHom.map_det, h_map_eq, subEncodingMatrixPoly_map_eval, hr₀_eq, hM_perm] at heval_zero
  exact hperm_det heval_zero

/-- Helper: total degree of a finite sum of multivariate polynomials is bounded by the supremum
of the summands' total degrees. -/
private lemma totalDegree_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_max_left _ _)
      (le_trans ih (le_max_right _ _)))

/-- Helper: total degree of a finite product of multivariate polynomials is bounded by the sum
of the factors' total degrees. -/
private lemma totalDegree_prod_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- Total degree of the polynomial encoding determinant is at most $k_A$. -/
theorem totalDegree_det_subEncodingMatrixPoly_le (F : Type*) [CommRing F] {k_A s : ℕ}
    {𝒞 : Finset (Fin (k_A + s))} (e : Fin k_A ≃ 𝒞) :
    (subEncodingMatrixPoly F e).det.totalDegree ≤ k_A := by
  classical
  have hentry_deg : ∀ u q : Fin k_A, (subEncodingMatrixPoly F e u q).totalDegree ≤ 1 := by
    intro u q
    simp only [subEncodingMatrixPoly, Matrix.of_apply]
    refine le_trans (totalDegree_sum_le _ _) (Finset.sup_le fun d _ ↦ ?_)
    split_ifs
    · cases subsingleton_or_nontrivial F with
      | inl _ =>
        have hX0 : (MvPolynomial.X (finProdFinEquiv ((e u).1, d)) :
            MvPolynomial (Fin ((k_A + s) * windowWeight s)) F) = 0 := Subsingleton.elim _ _
        simp [hX0]
      | inr _ => rw [MvPolynomial.totalDegree_X]
    · simp
  rw [Matrix.det_apply]
  refine le_trans (totalDegree_sum_le _ _) (Finset.sup_le fun σ _ ↦ ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hsign_eq :
      (((Equiv.Perm.sign σ : ℤ) :
        MvPolynomial (Fin ((k_A + s) * windowWeight s)) F)) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by
    simp
  rw [hsign_eq, MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (totalDegree_prod_le _ _) ?_
  calc
    ∑ u : Fin k_A, (subEncodingMatrixPoly F e (σ u) u).totalDegree
      ≤ ∑ _u : Fin k_A, 1 := Finset.sum_le_sum fun u _ ↦ hentry_deg (σ u) u
    _ = k_A := by simp

/-- **Schwartz–Zippel failure probability bound** (Theorem 1 proof, Step 3):
when the coding coefficients are drawn independently from a finite subset $S \subseteq F$,
the fraction of assignments rendering the $k_A \times k_A$ encoding matrix singular is at most
$k_A / \lvert S \rvert$. -/
theorem schwartz_zippel_det_zero_bound {F : Type*} [Field F] [DecidableEq F] {k_A s : ℕ}
    (hs : s < k_A) {𝒞 : Finset (Fin (k_A + s))} (h𝒞 : 𝒞.card = k_A) (e : Fin k_A ≃ 𝒞)
    (S : Finset F) :
    ((Fintype.piFinset (fun _ : Fin ((k_A + s) * windowWeight s) ↦ S)).filter fun v ↦
        (subEncodingMatrix e (fun p ↦ v (finProdFinEquiv p))).det = 0).card /
      (S.card ^ ((k_A + s) * windowWeight s) : ℚ≥0) ≤
      (k_A : ℚ≥0) / S.card := by
  have hp_ne : (subEncodingMatrixPoly F e).det ≠ 0 :=
    det_subEncodingMatrixPoly_ne_zero F hs h𝒞 e
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp_ne S
  have hfilter :
      ((Fintype.piFinset (fun _ : Fin ((k_A + s) * windowWeight s) ↦ S)).filter fun v ↦
          (subEncodingMatrix e (fun p ↦ v (finProdFinEquiv p))).det = 0).card =
        ((Fintype.piFinset (fun _ : Fin ((k_A + s) * windowWeight s) ↦ S)).filter fun v ↦
          MvPolynomial.eval v (subEncodingMatrixPoly F e).det = 0).card := by
    congr 1
    ext v
    simp [RingHom.map_det, subEncodingMatrixPoly_map_eval]
  rw [hfilter]
  refine le_trans hsz ?_
  gcongr
  exact totalDegree_det_subEncodingMatrixPoly_le F e

/-- **Theorem 1 (`thm:matvec`)**: in a homogeneous system of $n = k_A + s$ clients ($s < k_A$),
for any alphabet $S \subseteq F$ with $\binom{k_A + s}{k_A} k_A < \lvert S \rvert$, there exists a
coding assignment $r$ such that **every** subset $\mathcal{C}$ of $k_A$ responding clients yields an
invertible encoding matrix and exact recovery of $\mathbf{A}^T \mathbf{x}$ (resilience to any
$s = n - k_A$ stragglers). -/
theorem exists_straggler_resilient_coding {F : Type*} [Field F] {k_A s : ℕ}
    (hs : s < k_A) (S : Finset F) (hS : (k_A + s).choose k_A * k_A < S.card) :
    ∃ r : Fin (k_A + s) × Fin (windowWeight s) → F,
      ∀ (𝒞 : Finset (Fin (k_A + s))), 𝒞.card = k_A → ∀ (e : Fin k_A ≃ 𝒞),
        (subEncodingMatrix e r).det ≠ 0 ∧
        ∀ {t α : ℕ} (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F),
          decodeBlockProducts e r
            (codedClientProducts (Nat.zero_lt_of_lt hs) A_blk x r e) =
            uncodedBlockProducts A_blk x := by
  classical
  have hk : 0 < k_A := Nat.zero_lt_of_lt hs
  let fam := (Finset.univ : Finset (Fin (k_A + s))).powersetCard k_A
  let canonEquiv : ∀ 𝒞 ∈ fam, Fin k_A ≃ 𝒞 := fun 𝒞 h𝒞 ↦
    (finCongr (Finset.mem_powersetCard.mp h𝒞).2.symm).trans 𝒞.equivFin.symm
  let P_all : MvPolynomial (Fin ((k_A + s) * windowWeight s)) F :=
    ∏ 𝒞 ∈ fam.attach, (subEncodingMatrixPoly F (canonEquiv 𝒞.1 𝒞.2)).det
  have hP_ne : P_all ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro 𝒞 _
    exact det_subEncodingMatrixPoly_ne_zero F hs
      (Finset.mem_powersetCard.mp 𝒞.2).2 (canonEquiv 𝒞.1 𝒞.2)
  have hP_deg : P_all.totalDegree ≤ (k_A + s).choose k_A * k_A := by
    refine le_trans (totalDegree_prod_le _ _) ?_
    calc
      ∑ 𝒞 ∈ fam.attach, (subEncodingMatrixPoly F (canonEquiv 𝒞.1 𝒞.2)).det.totalDegree
        ≤ ∑ _𝒞 ∈ fam.attach, k_A :=
            Finset.sum_le_sum fun 𝒞 _ ↦ totalDegree_det_subEncodingMatrixPoly_le F _
      _ = fam.card * k_A := by simp
      _ = (k_A + s).choose k_A * k_A := by simp [fam]
  have hS_pos : 0 < S.card := Nat.zero_lt_of_lt hS
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP_ne S
  let domain := Fintype.piFinset (fun _ : Fin ((k_A + s) * windowWeight s) ↦ S)
  let zeros := domain.filter fun v ↦ MvPolynomial.eval v P_all = 0
  have h_lt_one : (zeros.card : ℚ≥0) / (S.card ^ ((k_A + s) * windowWeight s) : ℚ≥0) < 1 := by
    refine lt_of_le_of_lt hsz ?_
    rw [div_lt_one (by positivity)]
    exact_mod_cast lt_of_le_of_lt hP_deg hS
  have h_card_lt : zeros.card < domain.card := by
    have hdom_card : (domain.card : ℚ≥0) = (S.card ^ ((k_A + s) * windowWeight s) : ℚ≥0) := by
      simp [domain, Fintype.card_piFinset]
    rw [div_lt_one (by positivity), ← hdom_card] at h_lt_one
    exact_mod_cast h_lt_one
  have hex_good : ∃ v ∈ domain, MvPolynomial.eval v P_all ≠ 0 := by
    by_contra hall
    push Not at hall
    have heq : zeros = domain := by
      ext v
      simp only [zeros, Finset.mem_filter, and_iff_left_iff_imp]
      exact hall v
    rw [heq] at h_card_lt
    exact lt_irrefl _ h_card_lt
  rcases hex_good with ⟨v, _, hv_ne⟩
  refine ⟨fun p ↦ v (finProdFinEquiv p), fun 𝒞 h𝒞 e ↦ ?_⟩
  have h𝒞_mem : 𝒞 ∈ fam := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ 𝒞, h𝒞⟩
  have h_canon_ne :
      (subEncodingMatrix (canonEquiv 𝒞 h𝒞_mem) (fun p ↦ v (finProdFinEquiv p))).det ≠ 0 := by
    intro hzero
    apply hv_ne
    dsimp [P_all]
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_attach fam ⟨𝒞, h𝒞_mem⟩)]
    simp [RingHom.map_det, subEncodingMatrixPoly_map_eval, hzero]
  let π_ord : Equiv.Perm (Fin k_A) := e.trans (canonEquiv 𝒞 h𝒞_mem).symm
  have h_sub_perm : subEncodingMatrix e (fun p ↦ v (finProdFinEquiv p)) =
      (subEncodingMatrix (canonEquiv 𝒞 h𝒞_mem) (fun p ↦ v (finProdFinEquiv p))).submatrix
        π_ord id := by
    ext u q
    simp [subEncodingMatrix, π_ord]
  have hdet_ne : (subEncodingMatrix e (fun p ↦ v (finProdFinEquiv p))).det ≠ 0 := by
    rw [h_sub_perm, Matrix.det_permute]
    exact mul_ne_zero
      (Units.ne_zero (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign π_ord)))
      h_canon_ne
  exact ⟨hdet_ne, fun A_blk x ↦ decodeBlockProducts_eq_uncoded hk A_blk x _ e hdet_ne⟩

/-- **Theorem 1 over infinite fields (including $\mathbb{R}$)**: for any infinite field $F$
and any $s < k_A$, there exists a coding assignment resilient to any $s = n - k_A$ stragglers. -/
theorem exists_straggler_resilient_coding_infinite (F : Type*) [Field F] [Infinite F]
    {k_A s : ℕ} (hs : s < k_A) :
    ∃ r : Fin (k_A + s) × Fin (windowWeight s) → F,
      ∀ (𝒞 : Finset (Fin (k_A + s))), 𝒞.card = k_A → ∀ (e : Fin k_A ≃ 𝒞),
        (subEncodingMatrix e r).det ≠ 0 ∧
        ∀ {t α : ℕ} (A_blk : Fin k_A → Matrix (Fin t) (Fin α) F) (x : Fin t → F),
          decodeBlockProducts e r
            (codedClientProducts (Nat.zero_lt_of_lt hs) A_blk x r e) =
            uncodedBlockProducts A_blk x := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F ((k_A + s).choose k_A * k_A + 1)
  exact exists_straggler_resilient_coding hs S (by omega)

/-- **Example 1 (`homogen_12_edited.tex`)**: for $k_A = 10$ active clients and $s = 2$ passive
clients ($n = 12$, $\omega_A = 3$), client windows match Figure 1 ($T_0 = \{0, 1, 2\}$,
$T_9 = \{9, 0, 1\}$, $T_{10} = \{0, 1, 2\}$, $T_{11} = \{1, 2, 3\}$), each active client shares its
block-column with $3$ active clients ($2$ others), and a real coding assignment exists that is
resilient to any $2$ stragglers. -/
theorem example_homogeneous_12 :
    windowWeight 2 = 3 ∧
    supportWindow 10 2 (by omega) 0 = {0, 1, 2} ∧
    supportWindow 10 2 (by omega) 9 = {9, 0, 1} ∧
    supportWindow 10 2 (by omega) 10 = {0, 1, 2} ∧
    supportWindow 10 2 (by omega) 11 = {1, 2, 3} ∧
    (∀ q : Fin 10, (activeReceiversOfBlock 10 2 (by omega) q).card = 3) ∧
    ∃ r : Fin (10 + 2) × Fin (windowWeight 2) → ℝ,
      ∀ (𝒞 : Finset (Fin (10 + 2))), 𝒞.card = 10 →
        ∀ (e : Fin 10 ≃ 𝒞), (subEncodingMatrix e r).det ≠ 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · intro q
    exact card_activeReceiversOfBlock_eq (by omega) q
  · obtain ⟨r, hr⟩ := exists_straggler_resilient_coding_infinite ℝ (k_A := 10) (s := 2) (by omega)
    exact ⟨r, fun 𝒞 h𝒞 e ↦ (hr 𝒞 h𝒞 e).1⟩

end Papers.arxiv_2302_12305
