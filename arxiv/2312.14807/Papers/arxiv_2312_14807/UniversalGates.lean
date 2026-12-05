module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14807.QuantumGates

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Multi-Qubit Universality of Single-Qubit Gates and CNOT

This module proves the universal quantum gate set theorem (`QU-comp.tex` §2.2, Theorem 2.1,
ll. 534–538; Barenco et al., *Phys. Rev. A* 52 (1995), 3457–3467) under standard Lean axioms:
for every $n \ge 1$, the set `elementaryGateMatrices n` consisting of all single-qubit $U(2)$
gates `singleQubitMatOn k U` and all two-qubit controlled-NOT gates `cnotMatOn c t` ($c \neq t$)
generates the full $n$-qubit unitary group `Matrix.unitaryGroup (Fin n → Fin 2) ℂ`.

## Proof architecture

1. **Wire-block and permutation matrix algebra**: single-qubit embeddings, `CNOT` gates, and
   multi-controlled $U(2)$ gates on target wire $k$ are instances of wire-$k$ block matrices,
   turning multi-gate circuit identities into $2 \times 2$ matrix identities.
2. **Spectral factorization and square roots in $U(2)$**: reducing to $SU(2)$, Cayley–Hamilton
   implies $M + M^\dagger = \mathrm{tr}(M) I$, so $i(M^\dagger - M)$ is Hermitian and its unitary
   eigenbasis diagonalizes every $W \in U(2)$ as $P\,\mathrm{diag}(e^{i\theta_0}, e^{i\theta_1})
   P^\dagger$, immediately yielding unitary square roots $V^2 = W$.
3. **Ancilla-free $m$-controlled $U(2)$ synthesis**: proved by induction on $|S|$ via controlled
   diagonal phase synthesis for $|S| = 1$ and the five-gate Sleator–Weinfurther commutator
   identity for $|S| \ge 2$.
4. **Two-level routing and Givens column elimination**: `CNOT` and Pauli `X` conjugations route
   every two-level unitary on `Fin n → Fin 2` to an $(n-1)$-controlled $U(2)$ gate, and planar
   Givens rotations annihilate off-diagonal column entries to decompose every $U \in U(2^n)$ into
   two-level unitaries.

## Main declarations

* `Papers.«arxiv-2312.14807».singleQubitMatOn_mem_unitaryGroup`
* `Papers.«arxiv-2312.14807».cnotMatOn_mem_unitaryGroup`
* `Papers.«arxiv-2312.14807».elementaryGateMatrices_subset_unitaryGroup`
* `Papers.«arxiv-2312.14807».elementaryGateSubgroup_eq_top`
* `Papers.«arxiv-2312.14807».exists_prod_elementaryGateMatrices`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §2.2 (`\label{qlog-sec}`),
  Theorem 2.1 (ll. 534–538).
-/

public section

namespace Papers.arxiv_2312_14807

open scoped BigOperators Matrix

/-! ### Permutation Matrices and Wire-Block Matrices -/

private lemma fin2_add_self' (a : Fin 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma fin2_eq_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : a = 1 + b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma fin2_add_eq_add_of_ne {a b c d : Fin 2} (hab : a ≠ b) (hcd : c ≠ d) :
    a + c = b + d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private def uPermMat {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y ↦ if x = π y then 1 else 0

@[simp]
private lemma uPermMat_apply {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) (x y : ι) :
    uPermMat π x y = if x = π y then 1 else 0 := by rfl

private lemma uPermMat_one {ι : Type*} [DecidableEq ι] :
    uPermMat (1 : Equiv.Perm ι) = (1 : Matrix ι ι ℂ) := by
  ext x y; by_cases h : x = y <;> simp [h, Matrix.one_apply]

private lemma uPermMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (π₁ π₂ : Equiv.Perm ι) :
    uPermMat π₁ * uPermMat π₂ = uPermMat (π₁ * π₂) := by
  ext x y; rw [Matrix.mul_apply, uPermMat_apply, Finset.sum_eq_single (π₂ y)]
  · by_cases h : x = π₁ (π₂ y) <;> simp [h]
  · intro z _ hz; simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma star_uPermMat {ι : Type*} [DecidableEq ι] (π : Equiv.Perm ι) :
    star (uPermMat π) = uPermMat π.symm := by
  ext x y; simp [Matrix.star_apply, uPermMat_apply, π.eq_symm_apply, eq_comm]

private lemma uPermMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) : uPermMat π ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_uPermMat, uPermMat_mul]
  change uPermMat (π * π⁻¹) = 1; rw [mul_inv_cancel, uPermMat_one]

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma uPermMat_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (M : Matrix ι ι ℂ) (x y : ι) :
    (uPermMat π * M) x y = M (π.symm x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm x)]
  · rw [uPermMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd (π.apply_symm_apply x).symm h, one_mul]
  · intro z _ hz
    have hne : x ≠ π z := fun h ↦ hz (by rw [h, π.symm_apply_apply])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma mul_uPermMat_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (π : Equiv.Perm ι) (x y : ι) :
    (M * uPermMat π.symm) x y = M x (π.symm y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm y)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma conj_uPermMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (M : Matrix ι ι ℂ) (x y : ι) :
    (uPermMat π * M * star (uPermMat π)) x y = M (π.symm x) (π.symm y) := by
  rw [star_uPermMat, mul_uPermMat_symm_apply, uPermMat_mul_apply]

private def wireBlockMat {n : ℕ} (k : Fin n)
    (F : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦
    if ∀ j : Fin n, j ≠ k → x j = y j then F (Function.update y k 0) (x k) (y k) else 0

@[simp]
private lemma wireBlockMat_apply {n : ℕ} (k : Fin n)
    (F : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin n → Fin 2) :
    wireBlockMat k F x y =
      if ∀ j : Fin n, j ≠ k → x j = y j then F (Function.update y k 0) (x k) (y k) else 0 := by
  rfl

private lemma update_zero_eq_of_agree_off {n : ℕ} {k : Fin n} {x y : Fin n → Fin 2}
    (h : ∀ j : Fin n, j ≠ k → x j = y j) :
    Function.update x k 0 = Function.update y k 0 := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, h j hjk]

private lemma wireBlockMat_one {n : ℕ} (k : Fin n) :
    wireBlockMat k (fun _ ↦ 1) = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  ext x y; rw [wireBlockMat_apply]
  by_cases h : ∀ j : Fin n, j ≠ k → x j = y j
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    by_cases hk : x k = y k
    · have hxy : x = y := funext fun j ↦ if hjk : j = k then hjk ▸ hk else h j hjk
      subst hxy; simp
    · have hxy : x ≠ y := fun heq ↦ hk (congr_fun heq k)
      simp [hk, hxy]
  · have hxy : x ≠ y := fun heq ↦ h fun j _ ↦ congr_fun heq j
    simp [h, hxy]

private lemma wireBlockMat_mul {n : ℕ} (k : Fin n)
    (F G : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    wireBlockMat k F * wireBlockMat k G = wireBlockMat k (fun z ↦ F z * G z) := by
  ext x y; rw [Matrix.mul_apply, wireBlockMat_apply]
  by_cases hxy : ∀ j : Fin n, j ≠ k → x j = y j
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hxy hc]
    let z₀ : Fin n → Fin 2 := Function.update y k 0
    let z₁ : Fin n → Fin 2 := Function.update y k 1
    have hz01 : z₀ ≠ z₁ := fun h ↦ by
      have := congr_fun h k; simp [z₀, z₁] at this
    have hsub : Finset.univ.sum (fun z ↦ wireBlockMat k F x z * wireBlockMat k G z y) =
        ({z₀, z₁} : Finset (Fin n → Fin 2)).sum
          (fun z ↦ wireBlockMat k F x z * wireBlockMat k G z y) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hnot : ¬ ∀ j : Fin n, j ≠ k → z j = y j := fun hzy ↦ by
        rcases fin2_eq_zero_or_one (z k) with hk0 | hk1
        · exact hz.1 (funext fun j ↦ by
            by_cases hjk : j = k
            · subst hjk; simpa [z₀] using hk0
            · simp [z₀, hjk, hzy j hjk])
        · exact hz.2 (funext fun j ↦ by
            by_cases hjk : j = k
            · subst hjk; simpa [z₁] using hk1
            · simp [z₁, hjk, hzy j hjk])
      simp [wireBlockMat_apply, hnot]
    have hxz₀ : ∀ j : Fin n, j ≠ k → x j = z₀ j := fun j hj ↦ by simp [z₀, hj, hxy j hj]
    have hxz₁ : ∀ j : Fin n, j ≠ k → x j = z₁ j := fun j hj ↦ by simp [z₁, hj, hxy j hj]
    have hz₀y : ∀ j : Fin n, j ≠ k → z₀ j = y j := fun j hj ↦ by simp [z₀, hj]
    have hz₁y : ∀ j : Fin n, j ≠ k → z₁ j = y j := fun j hj ↦ by simp [z₁, hj]
    rw [hsub, Finset.sum_pair hz01, wireBlockMat_apply, wireBlockMat_apply, wireBlockMat_apply,
      wireBlockMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxz₀ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hz₀y h, ite_eq_left_iff.mpr fun h ↦ absurd hxz₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hz₁y h]
    have hupd₀ : Function.update z₀ k 0 = Function.update y k 0 := by simp [z₀]
    have hupd₁ : Function.update z₁ k 0 = Function.update y k 0 := by simp [z₁]
    have hzk0 : z₀ k = 0 := Function.update_self k 0 y
    have hzk1 : z₁ k = 1 := Function.update_self k 1 y
    rw [hupd₀, hupd₁, hzk0, hzk1, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzy : ∀ j : Fin n, j ≠ k → z j = y j
    · have hxz : ¬ ∀ j : Fin n, j ≠ k → x j = z j := fun hxz' ↦
        hxy fun j hj ↦ (hxz' j hj).trans (hzy j hj)
      simp [wireBlockMat_apply, hxz]
    · simp [wireBlockMat_apply, hzy]

private lemma star_wireBlockMat {n : ℕ} (k : Fin n)
    (F : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    star (wireBlockMat k F) = wireBlockMat k (fun z ↦ star (F z)) := by
  ext x y; simp only [Matrix.star_apply, wireBlockMat_apply]
  by_cases hxy : ∀ j : Fin n, j ≠ k → x j = y j
  · have hyx : ∀ j : Fin n, j ≠ k → y j = x j := fun j hj ↦ (hxy j hj).symm
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hyx hc, ite_eq_left_iff.mpr fun hc ↦ absurd hxy hc,
      update_zero_eq_of_agree_off hyx]
  · have hyx : ¬ ∀ j : Fin n, j ≠ k → y j = x j := fun hyx' ↦
      hxy fun j hj ↦ (hyx' j hj).symm
    simp [hxy, hyx]

private lemma wireBlockMat_mem_unitaryGroup {n : ℕ} (k : Fin n)
    {F : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : ∀ z, F z ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    wireBlockMat k F ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_wireBlockMat, wireBlockMat_mul]
  have h1 : (fun z ↦ F z * star (F z)) = fun _ ↦ 1 :=
    funext fun z ↦ Matrix.mem_unitaryGroup_iff.mp (hF z)
  rw [h1, wireBlockMat_one]

private lemma singleQubitMatOn_eq_wireBlockMat {n : ℕ} (k : Fin n)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitMatOn k M = wireBlockMat k (fun _ ↦ M) := by
  ext x y; simp

/-- Embedding any 1-qubit unitary matrix `M ∈ U(2)` on wire `k` yields an $n$-qubit unitary matrix
in `Matrix.unitaryGroup (Fin n → Fin 2) ℂ`. -/
theorem singleQubitMatOn_mem_unitaryGroup {n : ℕ} (k : Fin n)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    singleQubitMatOn k M ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [singleQubitMatOn_eq_wireBlockMat]
  exact wireBlockMat_mem_unitaryGroup k fun _ ↦ hM

private lemma cnotMatOn_eq_wireBlockMat {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotMatOn c t = wireBlockMat t (fun z ↦ if z c = 1 then pauliX else 1) := by
  ext x y; rw [cnotMatOn_apply, wireBlockMat_apply]
  have hzc : Function.update y t 0 c = y c := Function.update_of_ne hct 0 y
  by_cases hxy : ∀ j : Fin n, j ≠ t → x j = y j
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hxy hc, hzc]
    have heq_iff : (x = Function.update y t (y c + y t)) ↔ x t = y c + y t :=
      ⟨fun h ↦ by simpa using congr_fun h t, fun hxt ↦ funext fun j ↦ by
        by_cases hjt : j = t
        · subst hjt; simpa using hxt
        · simp [hjt, hxy j hjt]⟩
    by_cases hxt : x t = y c + y t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (heq_iff.mpr hxt) h, hxt]
      rcases fin2_eq_zero_or_one (y c) with hyc | hyc
      · rcases fin2_eq_zero_or_one (y t) with hyt | hyt <;> (rw [hyc, hyt]; rfl)
      · rcases fin2_eq_zero_or_one (y t) with hyt | hyt <;> (rw [hyc, hyt]; simp)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxt (heq_iff.mp h))]
      rcases fin2_eq_zero_or_one (y c) with hyc | hyc <;>
        rcases fin2_eq_zero_or_one (x t) with hxt' | hxt' <;>
        rcases fin2_eq_zero_or_one (y t) with hyt | hyt <;> simp_all
  · have hneq : x ≠ Function.update y t (y c + y t) := fun heq ↦
      hxy fun j hj ↦ by rw [heq, Function.update_of_ne hj]
    simp [hxy, hneq]

/-- Any two-qubit `CNOT` matrix `cnotMatOn c t` on distinct wires `c ≠ t` belongs to
`Matrix.unitaryGroup (Fin n → Fin 2) ℂ`. -/
theorem cnotMatOn_mem_unitaryGroup {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotMatOn c t ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [cnotMatOn_eq_wireBlockMat hct]
  refine wireBlockMat_mem_unitaryGroup t fun z ↦ ?_
  by_cases h : z c = 1
  · simp [h, pauliX_mem_unitaryGroup]
  · simp [h]

/-- Every generator in `elementaryGateMatrices n` is an $n$-qubit unitary matrix. -/
theorem elementaryGateMatrices_subset_unitaryGroup {n : ℕ}
    {G : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hG : G ∈ elementaryGateMatrices n) :
    G ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [mem_elementaryGateMatrices_iff] at hG
  rcases hG with ⟨k, U, rfl⟩ | ⟨c, t, hct, rfl⟩
  · exact singleQubitMatOn_mem_unitaryGroup k U.2
  · exact cnotMatOn_mem_unitaryGroup hct

/-! ### Spectral Diagonalization and Unitary Square Roots in `U(2)` -/

private def diag2 (u₀ u₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i ↦ if i = 0 then u₀ else u₁

@[simp]
private lemma diag2_apply (u₀ u₁ : ℂ) (i j : Fin 2) :
    diag2 u₀ u₁ i j = if i = j then (if i = 0 then u₀ else u₁) else 0 := by
  simp [diag2, Matrix.diagonal_apply]

private lemma diag2_mul (u₀ u₁ v₀ v₁ : ℂ) :
    diag2 u₀ u₁ * diag2 v₀ v₁ = diag2 (u₀ * v₀) (u₁ * v₁) := by
  ext i j; simp only [diag2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]; split_ifs <;> rfl

private lemma star_diag2 (u₀ u₁ : ℂ) :
    star (diag2 u₀ u₁) = diag2 (starRingEnd ℂ u₀) (starRingEnd ℂ u₁) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private lemma diag2_mem_unitaryGroup {u₀ u₁ : ℂ} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    diag2 u₀ u₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h0 : u₀ * starRingEnd ℂ u₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀]; norm_num
  have h1 : u₁ * starRingEnd ℂ u₁ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₁]; norm_num
  rw [Matrix.mem_unitaryGroup_iff, star_diag2, diag2_mul, h0, h1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma norm_eq_one_of_conj_mul_eq_one {z : ℂ} (hz : starRingEnd ℂ z * z = 1) :
    ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hz
    exact_mod_cast hz
  nlinarith [norm_nonneg z]

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_real (x : ℝ) : ‖Complex.exp (-(Complex.I * x))‖ = 1 := by
  simpa using norm_exp_I_mul_real (-x)

private lemma conj_exp_I_mul_real (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * x)) = Complex.exp (-(Complex.I * x)) := by
  rw [← Complex.exp_conj]; simp

private lemma conj_exp_neg_I_mul_real (x : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * x))) = Complex.exp (Complex.I * x) := by
  rw [← Complex.exp_conj]; simp

private lemma exp_I_mul_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * z.arg) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul, mul_comm] at h

private lemma exists_spectral_diag_fin2 {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (θ₀ θ₁ : ℝ),
      P ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        W = P * diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁)) * star P := by
  have hdet_unit : W.det ∈ unitary ℂ := Matrix.det_of_mem_unitary hW
  have hdet_norm : ‖W.det‖ = 1 := norm_eq_one_of_conj_mul_eq_one hdet_unit.1
  let δ : ℝ := W.det.arg
  have hdet_eq : Complex.exp (Complex.I * δ) = W.det := exp_I_mul_arg_of_norm_eq_one hdet_norm
  let ω : ℂ := Complex.exp (-(Complex.I * ((δ / 2 : ℝ) : ℂ)))
  let M : Matrix (Fin 2) (Fin 2) ℂ := ω • W
  have hω_conj : starRingEnd ℂ ω = Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) :=
    conj_exp_neg_I_mul_real (δ / 2)
  have hω_unit : starRingEnd ℂ ω * ω = 1 := by
    rw [hω_conj, ← Complex.exp_add]; simp
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (ω • W) * star (ω • W) = 1
    rw [star_smul, smul_mul_smul_comm, RCLike.star_def, mul_comm ω, hω_unit,
      Matrix.mem_unitaryGroup_iff.mp hW, one_smul]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ← hdet_eq]
    simp only [ω, sq, ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hexp : -(Complex.I * (↑δ / 2)) + -(Complex.I * (↑δ / 2)) + Complex.I * ↑δ = 0 := by ring
    rw [hexp, Complex.exp_zero]
  have hCH_mul : M * M + 1 = (M 0 0 + M 1 1) • M := by
    have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [← Matrix.det_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
    · linear_combination -hdet2
    · ring
    · ring
    · linear_combination -hdet2
  have hM_add_star : M + star M = (M 0 0 + M 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul := congr_arg (· * star M) hCH_mul
    have hMs : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hM_unit
    simpa [add_mul, mul_assoc, hMs, smul_mul_assoc] using hmul
  let H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (star M - M)
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    ext i j; simp [H, Matrix.star_apply]; ring
  have hM_lin : M = ((2 : ℂ)⁻¹ * (M 0 0 + M 1 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((2 : ℂ)⁻¹ * Complex.I) • H := by
    have h1 : ((2 : ℂ)⁻¹ * (M 0 0 + M 1 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((2 : ℂ)⁻¹) • (M + star M) := by rw [← smul_smul, hM_add_star]
    rw [h1]; ext i j; simp only [H, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring_nf; simp [Complex.I_sq]; ring
  let Pu : Matrix.unitaryGroup (Fin 2) ℂ := hH.eigenvectorUnitary
  let P : Matrix (Fin 2) (Fin 2) ℂ := Pu.1
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin 2) ℂ := Pu.2
  have hH_diag : star P * H * P = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simpa [P, Pu, Unitary.conjStarAlgAut_apply] using hH.conjStarAlgAut_star_eigenvectorUnitary
  let D : Matrix (Fin 2) (Fin 2) ℂ := star P * W * P
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hP_mem) hW) hP_mem
  have hW_eq_M : W = starRingEnd ℂ ω • M := by
    simp only [M, smul_smul, hω_unit, one_smul]
  have hD_off : ∀ i j : Fin 2, i ≠ j → D i j = 0 := by
    intro i j hij
    have hPM : star P * M * P =
        ((2 : ℂ)⁻¹ * (M 0 0 + M 1 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((2 : ℂ)⁻¹ * Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      calc star P * M * P
        _ = star P * (((2 : ℂ)⁻¹ * (M 0 0 + M 1 1)) • 1 + ((2 : ℂ)⁻¹ * Complex.I) • H) * P := by
            rw [← hM_lin]
        _ = ((2 : ℂ)⁻¹ * (M 0 0 + M 1 1)) • (star P * P) +
              ((2 : ℂ)⁻¹ * Complex.I) • (star P * H * P) := by
            simp [mul_add, add_mul, mul_assoc]
        _ = ((2 : ℂ)⁻¹ * (M 0 0 + M 1 1)) • 1 +
              ((2 : ℂ)⁻¹ * Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
            rw [hP_mem.1, hH_diag]
    have hDW : D = starRingEnd ℂ ω • (star P * M * P) := by
      simp only [D, hW_eq_M, Matrix.mul_smul, Matrix.smul_mul]
    rw [hDW, hPM]; simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hD0_norm : ‖D 0 0‖ = 1 := by
    have h00 := congr_fun (congr_fun hD_mem.1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hD_off 1 0 one_ne_zero, mul_zero,
      add_zero, Matrix.one_apply_eq] at h00
    exact norm_eq_one_of_conj_mul_eq_one h00
  have hD1_norm : ‖D 1 1‖ = 1 := by
    have h11 := congr_fun (congr_fun hD_mem.1 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hD_off 0 1 zero_ne_one, mul_zero, zero_add,
      Matrix.star_apply, Matrix.one_apply_eq] at h11
    exact norm_eq_one_of_conj_mul_eq_one h11
  refine ⟨P, (D 0 0).arg, (D 1 1).arg, hP_mem, ?_⟩
  have hD_eq : D = diag2 (Complex.exp (Complex.I * (D 0 0).arg))
      (Complex.exp (Complex.I * (D 1 1).arg)) := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · simp [exp_I_mul_arg_of_norm_eq_one hD0_norm]
    · simp [hD_off 0 1 zero_ne_one]
    · simp [hD_off 1 0 one_ne_zero]
    · simp [exp_I_mul_arg_of_norm_eq_one hD1_norm]
  rw [← hD_eq]
  calc W = 1 * W * 1 := by simp
    _ = (P * star P) * W * (P * star P) := by rw [hP_mem.2]
    _ = P * (star P * W * P) * star P := by simp [mul_assoc]

private lemma exists_sq_unitary_fin2 {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ, V * V = W := by
  obtain ⟨P, θ₀, θ₁, hP, rfl⟩ := exists_spectral_diag_fin2 hW
  let dHalf := diag2 (Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ)))
    (Complex.exp (Complex.I * ((θ₁ / 2 : ℝ) : ℂ)))
  have hdHalf : dHalf ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    diag2_mem_unitaryGroup (norm_exp_I_mul_real (θ₀ / 2)) (norm_exp_I_mul_real (θ₁ / 2))
  let V := P * dHalf * star P
  refine ⟨V, Submonoid.mul_mem _ (Submonoid.mul_mem _ hP hdHalf) (Unitary.star_mem hP), ?_⟩
  have hd2 : dHalf * dHalf =
      diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁)) := by
    simp only [dHalf, diag2_mul, ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    congr 1 <;> congr 1 <;> ring
  calc V * V = P * dHalf * (star P * P) * dHalf * star P := by simp [V, mul_assoc]
    _ = P * (dHalf * dHalf) * star P := by rw [hP.1]; simp [mul_assoc]
    _ = P * diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁)) * star P := by
        rw [hd2]

/-! ### Ancilla-Free Synthesis of Multi-Controlled `U(2)` Gates -/

private def inElem {n : ℕ} (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  ∃ hM : M ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ,
    (⟨M, hM⟩ : Matrix.unitaryGroup (Fin n → Fin 2) ℂ) ∈ elementaryGateSubgroup n

private lemma inElem_one {n : ℕ} :
    inElem (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  ⟨Submonoid.one_mem _, Subgroup.one_mem _⟩

private lemma inElem_mul {n : ℕ} {A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hA : inElem A) (hB : inElem B) : inElem (A * B) := by
  rcases hA with ⟨hAu, hAm⟩; rcases hB with ⟨hBu, hBm⟩
  exact ⟨Submonoid.mul_mem _ hAu hBu, Subgroup.mul_mem _ hAm hBm⟩

private lemma inElem_star {n : ℕ} {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hA : inElem A) : inElem (star A) := by
  rcases hA with ⟨hAu, hAm⟩
  exact ⟨Unitary.star_mem hAu, Subgroup.inv_mem _ hAm⟩

private lemma inElem_of_mem_elementaryGateMatrices {n : ℕ}
    {G : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hG : G ∈ elementaryGateMatrices n) :
    inElem G :=
  ⟨elementaryGateMatrices_subset_unitaryGroup hG,
    by rw [elementaryGateSubgroup_def]; exact Subgroup.subset_closure hG⟩

private lemma inElem_singleQubitMatOn {n : ℕ} (k : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : inElem (singleQubitMatOn k U) :=
  inElem_of_mem_elementaryGateMatrices
    (mem_elementaryGateMatrices_iff.mpr (Or.inl ⟨k, ⟨U, hU⟩, rfl⟩))

private lemma inElem_cnotMatOn {n : ℕ} {c t : Fin n} (hct : c ≠ t) : inElem (cnotMatOn c t) :=
  inElem_of_mem_elementaryGateMatrices
    (mem_elementaryGateMatrices_iff.mpr (Or.inr ⟨c, t, hct, rfl⟩))

private def multiCtrlU {n : ℕ} (S : Finset (Fin n)) (k : Fin n)
    (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  wireBlockMat k fun z ↦ if ∀ i ∈ S, z i = 1 then W else 1

private lemma singleQubitDiag_eq_wireBlockMat {n : ℕ} {c k : Fin n} (hck : c ≠ k) (u : ℂ) :
    singleQubitMatOn c (diag2 1 u) =
      wireBlockMat k (fun z ↦ if z c = 1 then u • 1 else 1) := by
  ext x y; rw [singleQubitMatOn_apply, wireBlockMat_apply]
  have hzc : Function.update y k 0 c = y c := Function.update_of_ne hck 0 y
  by_cases hxy : x = y
  · subst hxy
    simp only [ne_eq, implies_true, ↓reduceIte, hzc, diag2_apply]
    rcases fin2_eq_zero_or_one (x c) with hxc | hxc <;> simp [hxc]
  · by_cases h_off_c : ∀ j : Fin n, j ≠ c → x j = y j
    · have hxc : x c ≠ y c := fun hc ↦ hxy (funext fun j ↦
        if hjc : j = c then hjc ▸ hc else h_off_c j hjc)
      have h_not_k : ¬ ∀ j : Fin n, j ≠ k → x j = y j := fun hk ↦ hxc (hk c hck)
      simp [h_not_k, hxc]
    · simp only [h_off_c, ↓reduceIte]
      by_cases h_off_k : ∀ j : Fin n, j ≠ k → x j = y j
      · have hxk : x k ≠ y k := fun hk ↦ hxy (funext fun j ↦
          if hjk : j = k then hjk ▸ hk else h_off_k j hjk)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h_off_k h, hzc]
        by_cases hyc : y c = 1 <;> simp [hyc, Matrix.one_apply_ne hxk]
      · simp [h_off_k]

private lemma inElem_multiCtrlU_singleton {n : ℕ} {c k : Fin n} (hck : c ≠ k)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    inElem (multiCtrlU {c} k W) := by
  obtain ⟨P, θ₀, θ₁, hP, rfl⟩ := exists_spectral_diag_fin2 hW
  let α : ℝ := (θ₀ + θ₁) / 2
  let β : ℝ := (θ₀ - θ₁) / 2
  let Rz := diag2 (Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)))
    (Complex.exp (-(Complex.I * ((β / 2 : ℝ) : ℂ))))
  have hRz : Rz ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    diag2_mem_unitaryGroup (norm_exp_I_mul_real (β / 2)) (norm_exp_neg_I_mul_real (β / 2))
  have hPh : diag2 1 (Complex.exp (Complex.I * α)) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    diag2_mem_unitaryGroup norm_one (norm_exp_I_mul_real α)
  let G₁ := singleQubitMatOn c (diag2 1 (Complex.exp (Complex.I * α)))
  let G₂ := singleQubitMatOn k Rz
  let G₃ := cnotMatOn c k
  let G₄ := singleQubitMatOn k (star Rz)
  let G₅ := cnotMatOn c k
  have hDiagElem : inElem (G₁ * G₂ * G₃ * G₄ * G₅) :=
    inElem_mul (inElem_mul (inElem_mul (inElem_mul (inElem_singleQubitMatOn c hPh)
      (inElem_singleQubitMatOn k hRz)) (inElem_cnotMatOn hck))
      (inElem_singleQubitMatOn k (Unitary.star_mem hRz))) (inElem_cnotMatOn hck)
  have hDiagEq : G₁ * G₂ * G₃ * G₄ * G₅ =
      multiCtrlU {c} k
        (diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁))) := by
    simp only [G₁, G₂, G₃, G₄, G₅, singleQubitDiag_eq_wireBlockMat hck,
      singleQubitMatOn_eq_wireBlockMat, cnotMatOn_eq_wireBlockMat hck, wireBlockMat_mul,
      multiCtrlU]
    congr 1; ext z i j
    simp only [Finset.mem_singleton, forall_eq]
    by_cases hzc : z c = 1
    · simp only [hzc, ↓reduceIte]
      have hprod2 : (Complex.exp (Complex.I * α) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Rz * pauliX *
          star Rz * pauliX =
          diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁)) := by
        ext a b
        simp only [Rz, star_diag2, conj_exp_I_mul_real (β / 2), conj_exp_neg_I_mul_real (β / 2),
          Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> dsimp
        · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
            not_false_eq_true, mul_one, mul_zero, add_zero, diag2_apply, ↓reduceIte, pauliX_apply,
            one_ne_zero, zero_mul, zero_add]
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [α, β]; push_cast; ring
        · simp [diag2_apply, pauliX_apply]
        · simp [diag2_apply, pauliX_apply]
        · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero,
            not_false_eq_true, mul_one, mul_zero, zero_add, diag2_apply, zero_ne_one, ↓reduceIte,
            pauliX_apply, zero_mul, add_zero]
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [α, β]; push_cast; ring
      exact congr_fun (congr_fun hprod2 i) j
    · simp only [hzc, ↓reduceIte, one_mul, mul_one, hRz.2]
  rw [hDiagEq] at hDiagElem
  have hConj : singleQubitMatOn k P *
      multiCtrlU {c} k (diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁))) *
      singleQubitMatOn k (star P) =
      multiCtrlU {c} k
        (P * diag2 (Complex.exp (Complex.I * θ₀)) (Complex.exp (Complex.I * θ₁)) * star P) := by
    simp only [singleQubitMatOn_eq_wireBlockMat, multiCtrlU, wireBlockMat_mul]
    congr 1; refine funext fun z ↦ ?_
    by_cases hz : ∀ i ∈ ({c} : Finset (Fin n)), z i = 1 <;> simp [hz, hP.2]
  rw [← hConj]
  exact inElem_mul (inElem_mul (inElem_singleQubitMatOn k hP) hDiagElem)
    (inElem_singleQubitMatOn k (Unitary.star_mem hP))

private def ctrlFlipFun {n : ℕ} (S : Finset (Fin n)) (c : Fin n) (y : Fin n → Fin 2) :
    Fin n → Fin 2 :=
  if ∀ i ∈ S, y i = 1 then Function.update y c (1 + y c) else y

private lemma ctrlFlipFun_invol {n : ℕ} (S : Finset (Fin n)) {c : Fin n} (hc : c ∉ S)
    (y : Fin n → Fin 2) : ctrlFlipFun S c (ctrlFlipFun S c y) = y := by
  dsimp only [ctrlFlipFun]
  by_cases hS : ∀ i ∈ S, y i = 1
  · have hS' : ∀ i ∈ S, Function.update y c (1 + y c) i = 1 := by
      intro i hi; rw [Function.update_of_ne (by rintro rfl; exact hc hi)]; exact hS i hi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h, ite_eq_left_iff.mpr fun h ↦ absurd hS' h]
    simp [← add_assoc, fin2_add_self']
  · simp [hS]

private def ctrlFlipPerm {n : ℕ} (S : Finset (Fin n)) (c : Fin n) (hc : c ∉ S) :
    Equiv.Perm (Fin n → Fin 2) where
  toFun := ctrlFlipFun S c
  invFun := ctrlFlipFun S c
  left_inv := ctrlFlipFun_invol S hc
  right_inv := ctrlFlipFun_invol S hc

@[simp]
private lemma ctrlFlipPerm_apply {n : ℕ} (S : Finset (Fin n)) (c : Fin n) (hc : c ∉ S)
    (y : Fin n → Fin 2) :
    ctrlFlipPerm S c hc y = if ∀ i ∈ S, y i = 1 then Function.update y c (1 + y c) else y := by
  rfl

private lemma multiCtrlU_pauliX_eq_uPermMat {n : ℕ} (S : Finset (Fin n)) {c : Fin n}
    (hc : c ∉ S) :
    multiCtrlU S c pauliX = uPermMat (ctrlFlipPerm S c hc) := by
  ext x y
  have hne_perm : ¬ (∀ j : Fin n, j ≠ c → x j = y j) → x ≠ ctrlFlipPerm S c hc y :=
    fun hxy heq ↦ hxy fun j hj ↦ by rw [heq, ctrlFlipPerm_apply]; split_ifs <;> simp [hj]
  rw [multiCtrlU, wireBlockMat_apply, uPermMat_apply]
  have hS_iff : (∀ i ∈ S, Function.update y c 0 i = 1) ↔ ∀ i ∈ S, y i = 1 :=
    forall₂_congr fun i hi ↦ by rw [Function.update_of_ne (by rintro rfl; exact hc hi)]
  by_cases hxy : ∀ j : Fin n, j ≠ c → x j = y j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h, ctrlFlipPerm_apply]
    by_cases hS : ∀ i ∈ S, y i = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hS_iff.mpr hS) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hS h, pauliX_apply]
      by_cases hxc : x c = y c
      · have hne : x ≠ Function.update y c (1 + y c) := fun heq ↦ by
          have := congr_fun heq c; rw [Function.update_self, hxc] at this
          rcases fin2_eq_zero_or_one (y c) with hyc | hyc <;> simp [hyc] at this
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hxc h,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
      · have heq : x = Function.update y c (1 + y c) := funext fun j ↦ by
          by_cases hjc : j = c
          · subst hjc; simp [fin2_eq_add_one_of_ne hxc]
          · simp [hjc, hxy j hjc]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxc h),
          ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hS (hS_iff.mp h)),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hS h)]
      by_cases hxc : x c = y c
      · have heq : x = y := funext fun j ↦ if hjc : j = c then hjc ▸ hxc else hxy j hjc
        rw [heq]; simp
      · have hne : x ≠ y := fun heq ↦ hxc (congr_fun heq c)
        simp [hxc, hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne_perm hxy h)]

private lemma conj_ctrlFlipPerm_multiCtrlU_singleton {n : ℕ} (S' : Finset (Fin n))
    {c k : Fin n} (hc : c ∉ S') (hck : c ≠ k) (hkS' : k ∉ S')
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uPermMat (ctrlFlipPerm S' c hc) * multiCtrlU {c} k M *
      star (uPermMat (ctrlFlipPerm S' c hc)) =
      wireBlockMat k (fun z ↦ if ctrlFlipPerm S' c hc z c = 1 then M else 1) := by
  let π := ctrlFlipPerm S' c hc
  have hπ_symm : π.symm = π := rfl
  have hππ : ∀ z, π (π z) = z := ctrlFlipFun_invol S' hc
  ext x y
  change (uPermMat π * multiCtrlU {c} k M * star (uPermMat π)) x y =
    wireBlockMat k (fun z ↦ if π z c = 1 then M else 1) x y
  rw [conj_uPermMat_apply, hπ_symm, multiCtrlU, wireBlockMat_apply, wireBlockMat_apply]
  have hπ_k : ∀ z : Fin n → Fin 2, π z k = z k := fun z ↦ by
    simp only [π, ctrlFlipPerm_apply]; split_ifs <;> simp [hck.symm]
  have hag_imp : ∀ u v : Fin n → Fin 2,
      (∀ j : Fin n, j ≠ k → u j = v j) → ∀ j : Fin n, j ≠ k → π u j = π v j := by
    intro u v h j hj
    have hS' : (∀ i ∈ S', u i = 1) ↔ ∀ i ∈ S', v i = 1 :=
      forall₂_congr fun i hi ↦ by rw [h i (by rintro rfl; exact hkS' hi)]
    simp only [π, ctrlFlipPerm_apply]
    by_cases huS : ∀ i ∈ S', u i = 1
    · rw [ite_eq_left_iff.mpr fun hc' ↦ absurd huS hc',
        ite_eq_left_iff.mpr fun hc' ↦ absurd (hS'.mp huS) hc']
      by_cases hjc : j = c
      · rw [hjc, Function.update_self, Function.update_self, h c hck]
      · simp [hjc, h j hj]
    · have hvS : ¬ ∀ i ∈ S', v i = 1 := fun hv ↦ huS (hS'.mpr hv)
      simp [huS, hvS, h j hj]
  have hag : (∀ j : Fin n, j ≠ k → π x j = π y j) ↔ ∀ j : Fin n, j ≠ k → x j = y j :=
    ⟨fun h j hj ↦ by
      have h2 := hag_imp (π x) (π y) h j hj
      rwa [hππ x, hππ y] at h2, hag_imp x y⟩
  by_cases hxy : ∀ j : Fin n, j ≠ k → x j = y j
  · rw [ite_eq_left_iff.mpr fun hc' ↦ absurd (hag.mpr hxy) hc',
      ite_eq_left_iff.mpr fun hc' ↦ absurd hxy hc']
    have hupd : Function.update (π y) k 0 c = π (Function.update y k 0) c := by
      rw [Function.update_of_ne hck]
      have hS' : (∀ i ∈ S', Function.update y k 0 i = 1) ↔ ∀ i ∈ S', y i = 1 :=
        forall₂_congr fun i hi ↦ by rw [Function.update_of_ne (by rintro rfl; exact hkS' hi)]
      simp only [π, ctrlFlipPerm_apply]
      by_cases hyS : ∀ i ∈ S', y i = 1
      · rw [ite_eq_left_iff.mpr fun hc' ↦ absurd hyS hc',
          ite_eq_left_iff.mpr fun hc' ↦ absurd (hS'.mpr hyS) hc']
        simp [hck]
      · rw [ite_eq_right_iff.mpr fun hc' ↦ False.elim (hyS hc'),
          ite_eq_right_iff.mpr fun hc' ↦ False.elim (hyS (hS'.mp hc'))]
        simp [hck]
    simp [Finset.mem_singleton, hupd, hπ_k]
  · rw [ite_eq_right_iff.mpr fun hc' ↦ False.elim (hxy (hag.mp hc')),
      ite_eq_right_iff.mpr fun hc' ↦ False.elim (hxy hc')]

private lemma inElem_multiCtrlU {n : ℕ} (S : Finset (Fin n)) :
    ∀ {k : Fin n}, k ∉ S → ∀ {W : Matrix (Fin 2) (Fin 2) ℂ},
      W ∈ Matrix.unitaryGroup (Fin 2) ℂ → inElem (multiCtrlU S k W) := by
  induction S using Finset.induction_on with
  | empty =>
    intro k _ W hW
    have heq : multiCtrlU ∅ k W = singleQubitMatOn k W := by
      rw [singleQubitMatOn_eq_wireBlockMat, multiCtrlU]; simp
    rw [heq]; exact inElem_singleQubitMatOn k hW
  | @insert c S' hc ih =>
    intro k hk W hW
    rw [Finset.mem_insert, not_or] at hk
    rcases hk with ⟨hkc, hkS'⟩
    have hck : c ≠ k := Ne.symm hkc
    obtain ⟨V, hV, rfl⟩ := exists_sq_unitary_fin2 hW
    have hX : inElem (multiCtrlU S' c pauliX) := ih hc pauliX_mem_unitaryGroup
    have h5 : inElem (multiCtrlU {c} k V *
        (multiCtrlU S' c pauliX * multiCtrlU {c} k (star V) * star (multiCtrlU S' c pauliX)) *
        multiCtrlU S' k V) :=
      inElem_mul (inElem_mul (inElem_multiCtrlU_singleton hck hV)
        (inElem_mul (inElem_mul hX (inElem_multiCtrlU_singleton hck (Unitary.star_mem hV)))
          (inElem_star hX))) (ih hkS' hV)
    suffices heq : multiCtrlU {c} k V *
        (multiCtrlU S' c pauliX * multiCtrlU {c} k (star V) * star (multiCtrlU S' c pauliX)) *
        multiCtrlU S' k V = multiCtrlU (insert c S') k (V * V) by rwa [← heq]
    rw [multiCtrlU_pauliX_eq_uPermMat S' hc,
      conj_ctrlFlipPerm_multiCtrlU_singleton S' hc hck hkS' (star V)]
    simp only [multiCtrlU, wireBlockMat_mul]
    congr 1; refine funext fun z ↦ ?_
    simp only [Finset.mem_singleton, forall_eq, Finset.mem_insert, forall_eq_or_imp,
      ctrlFlipPerm_apply]
    rcases fin2_eq_zero_or_one (z c) with hzc | hzc
    · simp only [hzc, zero_ne_one, add_zero, false_and, ↓reduceIte, one_mul]
      by_cases hS' : ∀ i ∈ S', z i = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS' h, Function.update_self,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hS' h, hV.1]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hS' h), hzc,
          ite_eq_right_iff.mpr fun h ↦ False.elim (zero_ne_one h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hS' h), one_mul]
    · have h11 : (1 : Fin 2) + 1 = 0 := rfl
      simp only [hzc, h11, true_and, ↓reduceIte]
      by_cases hS' : ∀ i ∈ S', z i = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS' h, Function.update_self,
          ite_eq_right_iff.mpr fun h ↦ False.elim (zero_ne_one h), mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd hS' h, ite_eq_left_iff.mpr fun h ↦ absurd hS' h]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hS' h), hzc,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hV.2,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hS' h), mul_one,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hS' h)]

/-! ### Two-Level Unitary Routing and Givens Column Elimination -/

private def twoLevelMat {ι : Type*} [DecidableEq ι] (p q : ι)
    (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y ↦
    if x = p then if y = p then W 0 0 else if y = q then W 0 1 else 0
    else if x = q then if y = p then W 1 0 else if y = q then W 1 1 else 0
    else if x = y then 1 else 0

@[simp]
private lemma twoLevelMat_apply {ι : Type*} [DecidableEq ι] (p q : ι)
    (W : Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) :
    twoLevelMat p q W x y =
      if x = p then if y = p then W 0 0 else if y = q then W 0 1 else 0
      else if x = q then if y = p then W 1 0 else if y = q then W 1 1 else 0
      else if x = y then 1 else 0 := by
  rfl

private lemma twoLevelMat_swap {ι : Type*} [DecidableEq ι] {p q : ι} (hpq : p ≠ q)
    (W : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat q p W = twoLevelMat p q (pauliX * W * pauliX) := by
  have h00 : (pauliX * W * pauliX) 0 0 = W 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (pauliX * W * pauliX) 0 1 = W 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (pauliX * W * pauliX) 1 0 = W 0 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (pauliX * W * pauliX) 1 1 = W 0 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  ext x y; simp only [twoLevelMat_apply, h00, h01, h10, h11]
  by_cases hxp : x = p
  · subst hxp; by_cases hyp : y = x <;> by_cases hyq : y = q <;> simp_all
  · by_cases hxq : x = q
    · subst hxq; by_cases hyp : y = p <;> by_cases hyq : y = x <;> simp_all
    · simp [hxp, hxq]

private lemma conj_uPermMat_twoLevelMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (p q : ι) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    uPermMat π * twoLevelMat p q W * star (uPermMat π) = twoLevelMat (π p) (π q) W := by
  ext x y; rw [conj_uPermMat_apply]; simp [twoLevelMat_apply, π.symm_apply_eq]

private lemma inElem_twoLevelMat_of_perm {n : ℕ} (π : Equiv.Perm (Fin n → Fin 2))
    (hπ : inElem (uPermMat π)) {p q : Fin n → Fin 2} {W : Matrix (Fin 2) (Fin 2) ℂ}
    (h : inElem (twoLevelMat (π p) (π q) W)) : inElem (twoLevelMat p q W) := by
  have hU := uPermMat_mem_unitaryGroup π
  have heq : twoLevelMat p q W = star (uPermMat π) * twoLevelMat (π p) (π q) W * uPermMat π := by
    rw [← conj_uPermMat_twoLevelMat]
    calc twoLevelMat p q W = 1 * twoLevelMat p q W * 1 := by simp
      _ = (star (uPermMat π) * uPermMat π) * twoLevelMat p q W *
            (star (uPermMat π) * uPermMat π) := by rw [hU.1]
      _ = star (uPermMat π) * (uPermMat π * twoLevelMat p q W * star (uPermMat π)) *
            uPermMat π := by simp [mul_assoc]
  rw [heq]; exact inElem_mul (inElem_mul (inElem_star hπ) h) hπ

private lemma twoLevelMat_eq_multiCtrlU {n : ℕ} (k : Fin n) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMat (Function.update (fun _ : Fin n ↦ (1 : Fin 2)) k 0) (fun _ ↦ 1) W =
      multiCtrlU (Finset.univ.erase k) k W := by
  let p₀ : Fin n → Fin 2 := Function.update (fun _ ↦ 1) k 0
  let p₁ : Fin n → Fin 2 := fun _ ↦ 1
  have hp01 : p₀ ≠ p₁ := fun h ↦ by have := congr_fun h k; simp [p₀, p₁] at this
  have hp0_iff : ∀ z : Fin n → Fin 2, z = p₀ ↔ z k = 0 ∧ ∀ j, j ≠ k → z j = 1 := fun z ↦
    ⟨fun h ↦ ⟨by simp [h, p₀], fun j hj ↦ by simp [h, p₀, hj]⟩,
     fun ⟨h0, h1⟩ ↦ funext fun j ↦ by by_cases hjk : j = k <;> simp [p₀, hjk, h0, h1]⟩
  have hp1_iff : ∀ z : Fin n → Fin 2, z = p₁ ↔ z k = 1 ∧ ∀ j, j ≠ k → z j = 1 := fun z ↦
    ⟨fun h ↦ ⟨by simp [h, p₁], fun j _ ↦ by simp [h, p₁]⟩,
     fun ⟨h0, h1⟩ ↦ funext fun j ↦ by by_cases hjk : j = k <;> simp [p₁, hjk, h0, h1]⟩
  change twoLevelMat p₀ p₁ W = multiCtrlU (Finset.univ.erase k) k W
  ext x y; rw [twoLevelMat_apply, multiCtrlU, wireBlockMat_apply]
  have herase : (∀ i ∈ Finset.univ.erase k, Function.update y k 0 i = 1) ↔
      ∀ j, j ≠ k → y j = 1 :=
    ⟨fun h j hj ↦ by simpa [hj] using h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
     fun h j hj ↦ by
       rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
       exact h j (Finset.ne_of_mem_erase hj)⟩
  by_cases hx1 : ∀ j, j ≠ k → x j = 1 <;> by_cases hy1 : ∀ j, j ≠ k → y j = 1
  · have hxy : ∀ j, j ≠ k → x j = y j := fun j hj ↦ (hx1 j hj).trans (hy1 j hj).symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
      ite_eq_left_iff.mpr fun h ↦ absurd (herase.mpr hy1) h]
    rcases fin2_eq_zero_or_one (x k) with hxk | hxk <;>
      rcases fin2_eq_zero_or_one (y k) with hyk | hyk
    · rw [(hp0_iff x).mpr ⟨hxk, hx1⟩, (hp0_iff y).mpr ⟨hyk, hy1⟩]; simp [p₀]
    · rw [(hp0_iff x).mpr ⟨hxk, hx1⟩, (hp1_iff y).mpr ⟨hyk, hy1⟩]; simp [hp01.symm, p₀, p₁]
    · rw [(hp1_iff x).mpr ⟨hxk, hx1⟩, (hp0_iff y).mpr ⟨hyk, hy1⟩]; simp [hp01.symm, p₀, p₁]
    · rw [(hp1_iff x).mpr ⟨hxk, hx1⟩, (hp1_iff y).mpr ⟨hyk, hy1⟩]; simp [hp01.symm, p₁]
  · have hnot_xy : ¬ ∀ j, j ≠ k → x j = y j :=
      fun hxy ↦ hy1 fun j hj ↦ (hxy j hj).symm.trans (hx1 j hj)
    have hxy_ne : x ≠ y := fun h ↦ hnot_xy fun j _ ↦ congr_fun h j
    have hyp0 : y ≠ p₀ := fun h ↦ hy1 ((hp0_iff y).mp h).2
    have hyp1 : y ≠ p₁ := fun h ↦ hy1 ((hp1_iff y).mp h).2
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_xy h)]
    by_cases hxp0 : x = p₀ <;> by_cases hxp1 : x = p₁ <;> simp [hxp0, hxp1, hyp0, hyp1, hxy_ne]
  · have hnot_xy : ¬ ∀ j, j ≠ k → x j = y j :=
      fun hxy ↦ hx1 fun j hj ↦ (hxy j hj).trans (hy1 j hj)
    have hxy_ne : x ≠ y := fun h ↦ hnot_xy fun j _ ↦ congr_fun h j
    have hxp0 : x ≠ p₀ := fun h ↦ hx1 ((hp0_iff x).mp h).2
    have hxp1 : x ≠ p₁ := fun h ↦ hx1 ((hp1_iff x).mp h).2
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_xy h)]
    simp [hxp0, hxp1, hxy_ne]
  · have hxp0 : x ≠ p₀ := fun h ↦ hx1 ((hp0_iff x).mp h).2
    have hxp1 : x ≠ p₁ := fun h ↦ hx1 ((hp1_iff x).mp h).2
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxp0 h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hxp1 h)]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hy1 (herase.mp h))]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h)]
      by_cases hoff : ∀ j, j ≠ k → x j = y j
      · have hxk : x k ≠ y k := fun hk ↦ hxy (funext fun j ↦
          if hjk : j = k then hjk ▸ hk else hoff j hjk)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hoff h,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hy1 (herase.mp h))]
        simp [hxk]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hoff h)]

private lemma inElem_twoLevelMat_adj {n : ℕ} (k : Fin n) :
    ∀ (m : ℕ) {p q : Fin n → Fin 2},
      ((Finset.univ.erase k).filter fun j ↦ p j ≠ 1).card = m →
      p k ≠ q k → (∀ j, j ≠ k → p j = q j) →
      ∀ {W : Matrix (Fin 2) (Fin 2) ℂ}, W ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        inElem (twoLevelMat p q W) := by
  intro m; induction m with
  | zero =>
    intro p q hm hpkq hoff W hW
    have hp1 : ∀ j, j ≠ k → p j = 1 := fun j hj ↦ by
      by_contra hne
      have hmem : j ∈ (Finset.univ.erase k).filter (fun r ↦ p r ≠ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hne⟩
      rw [Finset.card_eq_zero.mp hm] at hmem; exact Finset.notMem_empty j hmem
    have hq1 : ∀ j, j ≠ k → q j = 1 := fun j hj ↦ (hoff j hj).symm.trans (hp1 j hj)
    rcases fin2_eq_zero_or_one (p k) with hpk | hpk <;>
      rcases fin2_eq_zero_or_one (q k) with hqk | hqk
    · exact absurd (hpk.trans hqk.symm) hpkq
    · have hp : p = Function.update (fun _ ↦ 1) k 0 := funext fun j ↦ by
        by_cases hjk : j = k <;> simp [hjk, hpk, hp1]
      have hq : q = fun _ ↦ 1 := funext fun j ↦ by
        by_cases hjk : j = k <;> simp [hjk, hqk, hq1]
      rw [hp, hq, twoLevelMat_eq_multiCtrlU]
      exact inElem_multiCtrlU _ (Finset.notMem_erase k _) hW
    · have hp : p = fun _ ↦ 1 := funext fun j ↦ by
        by_cases hjk : j = k <;> simp [hjk, hpk, hp1]
      have hq : q = Function.update (fun _ ↦ 1) k 0 := funext fun j ↦ by
        by_cases hjk : j = k <;> simp [hjk, hqk, hq1]
      have hpq : q ≠ p := fun h ↦ hpkq (congr_fun h.symm k)
      rw [twoLevelMat_swap hpq, hq, hp, twoLevelMat_eq_multiCtrlU]
      exact inElem_multiCtrlU _ (Finset.notMem_erase k _)
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ pauliX_mem_unitaryGroup hW)
          pauliX_mem_unitaryGroup)
    · exact absurd (hpk.trans hqk.symm) hpkq
  | succ m ih =>
    intro p q hm hpkq hoff W hW
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hm]; exact Nat.succ_pos m)
    have hjk : j ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_filter j hj)
    have hpj_ne1 : p j ≠ 1 := (Finset.mem_filter.mp hj).2
    have hpj0 : p j = 0 := by rcases fin2_eq_zero_or_one (p j) with h | h <;> simp_all
    let π := ctrlFlipPerm ∅ j (Finset.notMem_empty j)
    have hπ : inElem (uPermMat π) := by
      rw [← multiCtrlU_pauliX_eq_uPermMat]
      exact inElem_multiCtrlU ∅ (Finset.notMem_empty j) pauliX_mem_unitaryGroup
    refine inElem_twoLevelMat_of_perm π hπ (ih ?_ ?_ ?_ hW)
    · have hf : ((Finset.univ.erase k).filter fun r ↦ π p r ≠ 1) =
          ((Finset.univ.erase k).filter fun r ↦ p r ≠ 1).erase j := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase, π, ctrlFlipPerm_apply,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
        by_cases hrj : r = j
        · subst hrj; simp [hpj0]
        · simp [hrj]
      rw [hf, Finset.card_erase_of_mem hj, hm]; rfl
    · simp [π, ctrlFlipPerm_apply, hjk.symm, hpkq]
    · intro r hr; simp only [π, ctrlFlipPerm_apply, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, ↓reduceIte]
      by_cases hrj : r = j
      · subst hrj; simp [hoff r hr]
      · simp [hrj, hoff r hr]

private lemma inElem_twoLevelMat {n : ℕ} {p q : Fin n → Fin 2} (hpq : p ≠ q)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    inElem (twoLevelMat p q W) := by
  obtain ⟨k, hpkq⟩ := Function.ne_iff.mp hpq
  suffices hstep : ∀ (m : ℕ) {p q : Fin n → Fin 2},
      ((Finset.univ.erase k).filter fun j ↦ p j ≠ q j).card = m → p k ≠ q k →
      ∀ {W : Matrix (Fin 2) (Fin 2) ℂ}, W ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        inElem (twoLevelMat p q W) from hstep _ rfl hpkq hW
  intro m; induction m with
  | zero =>
    intro p q hm hpkq W hW
    refine inElem_twoLevelMat_adj k _ rfl hpkq (fun j hj ↦ ?_) hW
    by_contra hne
    have hmem : j ∈ (Finset.univ.erase k).filter (fun r ↦ p r ≠ q r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hne⟩
    rw [Finset.card_eq_zero.mp hm] at hmem; exact Finset.notMem_empty j hmem
  | succ m ih =>
    intro p q hm hpkq W hW
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hm]; exact Nat.succ_pos m)
    have hjk : j ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_filter j hj)
    have hpqj : p j ≠ q j := (Finset.mem_filter.mp hj).2
    have hjS : j ∉ ({k} : Finset (Fin n)) := Finset.notMem_singleton.mpr hjk
    let π := ctrlFlipPerm {k} j hjS
    have hπ : inElem (uPermMat π) := by
      rw [← multiCtrlU_pauliX_eq_uPermMat]
      exact inElem_multiCtrlU_singleton hjk.symm pauliX_mem_unitaryGroup
    refine inElem_twoLevelMat_of_perm π hπ (ih ?_ ?_ hW)
    · have hπj_eq : π p j = π q j := by
        simp only [π, ctrlFlipPerm_apply, Finset.mem_singleton, forall_eq]
        rcases fin2_eq_zero_or_one (p k) with hpk | hpk <;>
          rcases fin2_eq_zero_or_one (q k) with hqk | hqk
        · exact absurd (hpk.trans hqk.symm) hpkq
        · simp [hpk, hqk, fin2_eq_add_one_of_ne hpqj]
        · simp [hpk, hqk, (fin2_eq_add_one_of_ne hpqj.symm).symm]
        · exact absurd (hpk.trans hqk.symm) hpkq
      have hf : ((Finset.univ.erase k).filter fun r ↦ π p r ≠ π q r) =
          ((Finset.univ.erase k).filter fun r ↦ p r ≠ q r).erase j := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hrj : r = j
        · subst hrj; simp [hπj_eq]
        · have hpr : π p r = p r := by simp only [π, ctrlFlipPerm_apply]; split_ifs <;> simp [hrj]
          have hqr : π q r = q r := by simp only [π, ctrlFlipPerm_apply]; split_ifs <;> simp [hrj]
          simp [hrj, hpr, hqr]
      rw [hf, Finset.card_erase_of_mem hj, hm]; rfl
    · have hpk' : π p k = p k := by
        simp only [π, ctrlFlipPerm_apply]; split_ifs <;> simp [hjk.symm]
      have hqk' : π q k = q k := by
        simp only [π, ctrlFlipPerm_apply]; split_ifs <;> simp [hjk.symm]
      rwa [hpk', hqk']

private def IsSupportedOn {ι : Type*} [DecidableEq ι] (S : Finset ι) (U : Matrix ι ι ℂ) : Prop :=
  ∀ x y : ι, (x ∉ S ∨ y ∉ S) → U x y = if x = y then 1 else 0

private lemma IsSupportedOn.mul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset ι}
    {A B : Matrix ι ι ℂ} (hA : IsSupportedOn S A) (hB : IsSupportedOn S B) :
    IsSupportedOn S (A * B) := by
  intro x y hxy; rw [Matrix.mul_apply]
  rcases hxy with hx | hy
  · rw [Finset.sum_eq_single x]
    · rw [hA x x (Or.inl hx), hB x y (Or.inl hx)]; simp
    · intro z _ hzx; rw [hA x z (Or.inl hx)]; simp [hzx.symm]
    · intro h; exact False.elim (h (Finset.mem_univ x))
  · rw [Finset.sum_eq_single y]
    · rw [hB y y (Or.inr hy), hA x y (Or.inr hy)]; simp
    · intro z _ hzy; rw [hB z y (Or.inr hy)]; simp [hzy]
    · intro h; exact False.elim (h (Finset.mem_univ y))

private lemma givensMatrix_eq_twoLevelMat {ι : Type*} [DecidableEq ι] (p q : ι) (c s : ℂ) :
    Matrix.givensMatrix p q c s = twoLevelMat p q (Matrix.givensMatrix 0 1 c s) := by
  ext x y; simp [Matrix.givensMatrix_def, twoLevelMat_apply]

private lemma exists_col_elim {n : ℕ} {p : Fin n → Fin 2} {S' : Finset (Fin n → Fin 2)}
    (hpS' : p ∉ S') (T : Finset (Fin n → Fin 2)) :
    T ⊆ S' → ∀ (V : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
      V ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ →
      IsSupportedOn (insert p S') V →
      (∀ r ∈ S', r ∉ T → V r p = 0) →
      ∃ G, inElem G ∧ IsSupportedOn (insert p S') (G * V) ∧ ∀ r ∈ S', (G * V) r p = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ V _ hVsup hV0
    exact ⟨1, inElem_one, by simpa using hVsup, fun r hr ↦ by simpa using hV0 r hr (by simp)⟩
  | @insert q T' hqT' ih =>
    intro hTS' V hVu hVsup hV0
    have hqS' : q ∈ S' := hTS' (Finset.mem_insert_self q T')
    have hpq : p ≠ q := fun h ↦ hpS' (h ▸ hqS')
    let c := Matrix.givensCos (V p p) (V q p)
    let s := Matrix.givensSin (V p p) (V q p)
    let G₀ := Matrix.givensMatrix p q c s
    have hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := Matrix.norm_sq_givensCos_add_norm_sq_givensSin _ _
    have hG₀_elem : inElem G₀ := by
      dsimp only [G₀]; rw [givensMatrix_eq_twoLevelMat]
      exact inElem_twoLevelMat hpq (Matrix.givensMatrix_mem_unitaryGroup zero_ne_one hcs)
    have hG₀_sup : IsSupportedOn (insert p S') G₀ := by
      intro x y hxy
      have hp_in : p ∈ insert p S' := Finset.mem_insert_self p S'
      have hq_in : q ∈ insert p S' := Finset.mem_insert_of_mem hqS'
      rcases hxy with hx | hy
      · exact Matrix.givensMatrix_apply_of_ne_row (by rintro rfl; exact hx hp_in)
          (by rintro rfl; exact hx hq_in) c s y
      · exact Matrix.givensMatrix_apply_of_ne_col (by rintro rfl; exact hy hp_in)
          (by rintro rfl; exact hy hq_in) c s x
    let V' := G₀ * V
    have hV'u : V' ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
      Submonoid.mul_mem _ hG₀_elem.1 hVu
    have hV'sup : IsSupportedOn (insert p S') V' := hG₀_sup.mul hVsup
    have hV'0 : ∀ r ∈ S', r ∉ T' → V' r p = 0 := by
      intro r hrS' hrT'
      by_cases hrq : r = q
      · subst hrq
        change (G₀ * V) r p = 0; rw [Matrix.mul_apply]
        have hsub : Finset.univ.sum (fun z ↦ G₀ r z * V z p) =
            ({p, r} : Finset (Fin n → Fin 2)).sum (fun z ↦ G₀ r z * V z p) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          dsimp only [G₀]
          rw [Matrix.givensMatrix_apply_of_ne_col hz.1 hz.2,
            ite_eq_right_iff.mpr fun h ↦ False.elim (hz.2 h.symm), zero_mul]
        rw [hsub, Finset.sum_pair hpq]
        dsimp only [G₀]
        rw [Matrix.givensMatrix_apply_qp hpq, Matrix.givensMatrix_apply_qq hpq]
        exact Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (V p p) (V r p)
      · have hrp : r ≠ p := fun h ↦ hpS' (h ▸ hrS')
        change (G₀ * V) r p = 0; dsimp only [G₀]
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            one_mul]
          exact hV0 r hrS' (by simp [Finset.mem_insert, hrq, hrT'])
        · intro z _ hzr; rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq]; simp [hzr.symm]
        · intro h; exact False.elim (h (Finset.mem_univ r))
    obtain ⟨G', hG'e, hG'sup, hG'0⟩ :=
      ih (Finset.Subset.trans (Finset.subset_insert q T') hTS') V' hV'u hV'sup hV'0
    exact ⟨G' * G₀, inElem_mul hG'e hG₀_elem, by simpa [V', mul_assoc] using hG'sup,
      fun r hr ↦ by simpa [V', mul_assoc] using hG'0 r hr⟩

private lemma inElem_of_isSupportedOn {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Fin 2)) :
    ∀ {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ},
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ → IsSupportedOn S U → inElem U := by
  induction S using Finset.induction_on with
  | empty =>
    intro U _ hUsup
    have hU1 : U = 1 := by
      ext x y; rw [hUsup x y (Or.inl (Finset.notMem_empty x)), Matrix.one_apply]
    rw [hU1]; exact inElem_one
  | @insert p S' hpS' ih =>
    intro U hUu hUsup
    obtain ⟨G₁, hG₁e, hV₁sup, hV₁S'⟩ :=
      exists_col_elim hpS' S' Finset.Subset.rfl U hUu hUsup (fun _ _ h ↦ absurd ‹_› h)
    let V₁ := G₁ * U
    have hV₁u : V₁ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := Submonoid.mul_mem _ hG₁e.1 hUu
    have hV₁col : ∀ z, z ≠ p → V₁ z p = 0 := fun z hzp ↦ by
      by_cases hzS' : z ∈ S'
      · exact hV₁S' z hzS'
      · have hnot : z ∉ insert p S' := by simp [Finset.mem_insert, hzp, hzS']
        simpa [hzp] using hV₁sup z p (Or.inl hnot)
    have hV₁_unit_diag : starRingEnd ℂ (V₁ p p) * V₁ p p = 1 := by
      have hpp := congr_fun (congr_fun hV₁u.1 p) p
      rw [Matrix.mul_apply, Finset.sum_eq_single p, Matrix.star_apply, Matrix.one_apply_eq] at hpp
      · exact hpp
      · intro z _ hzp; simp [Matrix.star_apply, hV₁col z hzp]
      · intro h; exact False.elim (h (Finset.mem_univ p))
    have hV₁_norm : ‖V₁ p p‖ = 1 := norm_eq_one_of_conj_mul_eq_one hV₁_unit_diag
    let z₀ : Fin n → Fin 2 := fun _ ↦ 0
    let z₁ : Fin n → Fin 2 := fun _ ↦ 1
    have hz01 : z₀ ≠ z₁ := fun h ↦ zero_ne_one (congr_fun h ⟨0, hn⟩)
    let q₀ : Fin n → Fin 2 := if p = z₀ then z₁ else z₀
    have hpq₀ : p ≠ q₀ := by
      by_cases hp0 : p = z₀
      · simp [q₀, hp0, hz01]
      · simp [q₀, hp0]
    let G₂ := twoLevelMat p q₀ (diag2 (starRingEnd ℂ (V₁ p p)) 1)
    have hG₂e : inElem G₂ := inElem_twoLevelMat hpq₀
      (diag2_mem_unitaryGroup (by simpa using hV₁_norm) norm_one)
    have hG₂_apply : ∀ x y, G₂ x y =
        if x = p then (if y = p then starRingEnd ℂ (V₁ p p) else 0)
        else if x = y then 1 else 0 := by
      intro x y; simp only [G₂, twoLevelMat_apply, diag2_apply]
      by_cases hxp : x = p
      · rw [hxp]; by_cases hyp : y = p <;> by_cases hyq : y = q₀ <;> simp_all
      · by_cases hxq : x = q₀
        · rw [hxq]; by_cases hyp : y = p <;> by_cases hyq : y = q₀ <;> simp [hpq₀.symm, hyp, hyq,
            show (q₀ = y) ↔ (y = q₀) from eq_comm]
        · simp [hxp, hxq]
    let V₂ := G₂ * V₁
    have hV₂u : V₂ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := Submonoid.mul_mem _ hG₂e.1 hV₁u
    have hV₂_eq : ∀ x y, V₂ x y = if x = p then starRingEnd ℂ (V₁ p p) * V₁ p y else V₁ x y := by
      intro x y; change (G₂ * V₁) x y = _; rw [Matrix.mul_apply]
      by_cases hxp : x = p
      · rw [hxp, Finset.sum_eq_single p]
        · simp [hG₂_apply]
        · intro z _ hzp; simp [hG₂_apply, hzp]
        · intro h; exact False.elim (h (Finset.mem_univ p))
      · rw [Finset.sum_eq_single x]
        · simp [hG₂_apply, hxp]
        · intro z _ hzx; simp [hG₂_apply, hxp, Ne.symm hzx]
        · intro h; exact False.elim (h (Finset.mem_univ x))
    have hV₂pp : V₂ p p = 1 := by rw [hV₂_eq]; simp [hV₁_unit_diag]
    have hV₂col : ∀ z, z ≠ p → V₂ z p = 0 := fun z hzp ↦ by rw [hV₂_eq]; simp [hzp, hV₁col z hzp]
    have hV₂row : ∀ y, y ≠ p → V₂ p y = 0 := fun y hyp ↦ by
      have hpy := congr_fun (congr_fun hV₂u.1 p) y
      rw [Matrix.mul_apply, Finset.sum_eq_single p, Matrix.star_apply, hV₂pp, star_one, one_mul,
        Matrix.one_apply_ne hyp.symm] at hpy
      · exact hpy
      · intro z _ hzp; simp [Matrix.star_apply, hV₂col z hzp]
      · intro h; exact False.elim (h (Finset.mem_univ p))
    have hV₂sup : IsSupportedOn S' V₂ := by
      intro x y hxy
      by_cases hxp : x = p
      · rw [hxp]; by_cases hyp : y = p
        · rw [hyp]; simp [hV₂pp]
        · simp [Ne.symm hyp, hV₂row y hyp]
      · by_cases hyp : y = p
        · rw [hyp]; simp [hxp, hV₂col x hxp]
        · have hxy' : x ∉ insert p S' ∨ y ∉ insert p S' :=
            hxy.imp (fun hx ↦ by simp [Finset.mem_insert, hxp, hx])
              (fun hy ↦ by simp [Finset.mem_insert, hyp, hy])
          rw [hV₂_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hxp h)]
          exact hV₁sup x y hxy'
    have hV₂e : inElem V₂ := ih hV₂u hV₂sup
    let G := G₂ * G₁
    have hGe : inElem G := inElem_mul hG₂e hG₁e
    have hU_eq : U = star G * V₂ := by
      have hV₂G : V₂ = G * U := by simp [V₂, V₁, G, mul_assoc]
      rw [hV₂G, ← mul_assoc, hGe.1.1, one_mul]
    rw [hU_eq]; exact inElem_mul (inElem_star hGe) hV₂e

/-! ### Universal Gate Set Theorem -/

/-- Single-qubit $U(2)$ gates and two-qubit `CNOT` gates generate the full $n$-qubit unitary group
`Matrix.unitaryGroup (Fin n → Fin 2) ℂ` for every $n \ge 1$. -/
theorem elementaryGateSubgroup_eq_top {n : ℕ} (hn : 1 ≤ n) :
    elementaryGateSubgroup n = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro U
  have hsup : IsSupportedOn Finset.univ U.1 := fun x y h ↦
    False.elim (h.elim (fun hx ↦ hx (Finset.mem_univ x)) (fun hy ↦ hy (Finset.mem_univ y)))
  rcases inElem_of_isSupportedOn hn Finset.univ U.2 hsup with ⟨_, hmem⟩
  exact hmem

private lemma star_mem_elementaryGateMatrices {n : ℕ}
    {G : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hG : G ∈ elementaryGateMatrices n) :
    star G ∈ elementaryGateMatrices n := by
  rw [mem_elementaryGateMatrices_iff] at hG ⊢
  rcases hG with ⟨k, U, rfl⟩ | ⟨c, t, hct, rfl⟩
  · left
    refine ⟨k, ⟨star U.1, Unitary.star_mem U.2⟩, ?_⟩
    simp [singleQubitMatOn_eq_wireBlockMat, star_wireBlockMat]
  · right
    refine ⟨c, t, hct, ?_⟩
    rw [cnotMatOn_eq_wireBlockMat hct, star_wireBlockMat]
    have hX : star pauliX = pauliX := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
    congr 1; refine funext fun z ↦ ?_
    by_cases h : z c = 1
    · simp [h, hX]
    · simp [h]

private lemma star_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ L : List (Matrix ι ι ℂ), star L.prod = (L.reverse.map star).prod
  | [] => by simp
  | A :: L => by simp [List.prod_cons, List.prod_append, star_list_prod L]

/-- Every $n$-qubit unitary matrix $U \in U(2^n)$ ($n \ge 1$) is a finite product of elementary
single-qubit $U(2)$ gate matrices and two-qubit `CNOT` gate matrices. -/
theorem exists_prod_elementaryGateMatrices {n : ℕ} (hn : 1 ≤ n)
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    ∃ L : List (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
      (∀ G ∈ L, G ∈ elementaryGateMatrices n) ∧ L.prod = U := by
  have hmem : (⟨U, hU⟩ : Matrix.unitaryGroup (Fin n → Fin 2) ℂ) ∈
      Subgroup.closure {V | V.1 ∈ elementaryGateMatrices n} := by
    rw [← elementaryGateSubgroup_def, elementaryGateSubgroup_eq_top hn]; trivial
  refine Subgroup.closure_induction (p := fun (V : Matrix.unitaryGroup (Fin n → Fin 2) ℂ) _ ↦
      ∃ L : List (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
        (∀ G ∈ L, G ∈ elementaryGateMatrices n) ∧ L.prod = V.1)
    ?_ ?_ ?_ ?_ hmem
  · intro V hV
    exact ⟨[V.1], fun G hG ↦ by rcases List.mem_singleton.mp hG with rfl; exact hV,
      List.prod_singleton⟩
  · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  · rintro V₁ V₂ _ _ ⟨L₁, hL₁, hprod₁⟩ ⟨L₂, hL₂, hprod₂⟩
    refine ⟨L₁ ++ L₂, fun G hG ↦ ?_, by simp [List.prod_append, hprod₁, hprod₂]⟩
    rcases List.mem_append.mp hG with h1 | h2
    · exact hL₁ G h1
    · exact hL₂ G h2
  · rintro V _ ⟨L, hL, hprod⟩
    refine ⟨L.reverse.map star, fun G hG ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hG with ⟨H, hH, rfl⟩
      exact star_mem_elementaryGateMatrices (hL H (List.mem_reverse.mp hH))
    · change (L.reverse.map star).prod = star V.1
      rw [← hprod, star_list_prod]

end Papers.arxiv_2312_14807

end
