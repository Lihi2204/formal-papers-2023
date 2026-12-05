module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v1), https://arxiv.org/abs/2307.11511v1, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_11511.RMatrixDefs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Algebraic and Asymptotic Properties of the $D^{(2)}_3$ R-Matrix

This module proves the involutions, Kronecker commutation identities, R-matrix symmetries
(Cartan $U(1)$, twist commutation, PT symmetry, braiding unitarity, regularity, crossing symmetry,
$V$-property, quasi-periodicity, $Z_2$ symmetry, and $W(u)$ symmetry), and
large-spectral-parameter asymptotics for `rMat` defined in `RMatrixDefs.lean`.

## Main declarations

* `permMat_sq`, `swap21_eq_conj_permMat`, `partialTranspose1_partialTranspose2`: tensor
  permutation and partial transposition identities.
* `vMat_sq`, `uMat_sq`, `wMat_sq`, `kMat_eq_exp`, `vMat_mul_kMat`, `wMat_conj_kMat`: single-site
  involution, twist, and Cartan identities.
* `rMat_commute_h1`, `rMat_commute_h2`, `rMat_commute_kMat_kronecker`, `rMat_pt`,
  `rMat_unitarity`, `rMat_regularity`, `rMat_crossing_t2`, `rMat_crossing_t1`, `rMat_vProp`,
  `rMat_quasiperiodic_left`, `rMat_quasiperiodic_right`, `rMat_z2`, `rMat_w_symm`: R-matrix
  symmetry and unitarity identities.
* `rMat_scaled_diag_tendsto`, `rMat_scaled_upper_tendsto`, `rMat_scaled_lower_bounded`: asymptotic
  behavior of `exp (-2u + 4iγ) * rMat γ u` as `u.re → +∞`.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v1`, Section 2.1, Section 2.4,
  Appendix A, and Appendix B).
-/

public section

namespace Papers.arxiv_2307_11511

open Complex Matrix
open scoped Kronecker Topology

/-! ### Basic involutions and Kronecker identities -/

theorem permMat_sq {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocSemiring R] :
    permMat n R * permMat n R = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, permMat_apply, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single b (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
      (by simp),
    Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp [and_comm]
@[simp] theorem permMat_transpose {n R : Type*} [Zero R] [One R] [DecidableEq n] :
    (permMat n R)ᵀ = permMat n R := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [Matrix.transpose_apply, permMat_apply]; aesop
theorem swap21_eq_conj_permMat {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (M : Matrix (n × n) (n × n) R) : swap21 M = permMat n R * M * permMat n R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swap21_apply, Matrix.mul_apply, Fintype.sum_prod_type, permMat_apply]
  rw [Finset.sum_eq_single d (fun _ _ hy ↦ by
      simp only [mul_ite, mul_one, mul_zero]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy])
      (by simp), Finset.sum_eq_single c (fun _ _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun _ _ hy ↦ by
      simp only [ite_mul, one_mul, zero_mul]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy.symm]) (by simp),
    Finset.sum_eq_single a (fun _ _ hx ↦ by simp [hx.symm]) (by simp)]; simp
@[simp] theorem swap21_swap21 {n R : Type*} (M : Matrix (n × n) (n × n) R) :
    swap21 (swap21 M) = M := by ext ⟨a, b⟩ ⟨c, d⟩; simp
@[simp] theorem swap21_transpose {n R : Type*} (M : Matrix (n × n) (n × n) R) :
    (swap21 M)ᵀ = swap21 Mᵀ := by ext ⟨a, b⟩ ⟨c, d⟩; simp
theorem swap21_mul {n R : Type*} [Fintype n] [Semiring R] (M N : Matrix (n × n) (n × n) R) :
    swap21 (M * N) = swap21 M * swap21 N := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [swap21_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm
@[simp] theorem swap21_smul {n R S : Type*} [SMul R S] (c : R) (M : Matrix (n × n) (n × n) S) :
    swap21 (c • M) = c • swap21 M := by ext ⟨a, b⟩ ⟨c', d⟩; simp
@[simp] theorem swap21_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    swap21 (1 : Matrix (n × n) (n × n) R) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [swap21_apply, Matrix.one_apply, Prod.mk.injEq, and_comm]
theorem swap21_kronecker {n R : Type*} [CommSemiring R] (A B : Matrix n n R) :
    swap21 (A ⊗ₖ B) = B ⊗ₖ A := by ext ⟨a, b⟩ ⟨c, d⟩; simp [mul_comm]
theorem partialTranspose1_partialTranspose2 {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    partialTranspose1 (partialTranspose2 M) = Mᵀ := by ext ⟨a, b⟩ ⟨c, d⟩; simp
theorem partialTranspose2_partialTranspose1 {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    partialTranspose2 (partialTranspose1 M) = Mᵀ := by ext ⟨a, b⟩ ⟨c, d⟩; simp
@[simp] theorem partialTranspose1_partialTranspose1 {m n R : Type*}
    (M : Matrix (m × n) (m × n) R) : partialTranspose1 (partialTranspose1 M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp
@[simp] theorem partialTranspose2_partialTranspose2 {m n R : Type*}
    (M : Matrix (m × n) (m × n) R) : partialTranspose2 (partialTranspose2 M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp
@[simp] theorem partialTranspose1_transpose {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    (partialTranspose1 M)ᵀ = partialTranspose2 M := by ext ⟨a, b⟩ ⟨c, d⟩; simp
@[simp] theorem partialTranspose2_transpose {m n R : Type*} (M : Matrix (m × n) (m × n) R) :
    (partialTranspose2 M)ᵀ = partialTranspose1 M := by ext ⟨a, b⟩ ⟨c, d⟩; simp
@[simp] theorem partialTranspose1_smul {m n R S : Type*} [SMul R S] (c : R)
    (M : Matrix (m × n) (m × n) S) : partialTranspose1 (c • M) = c • partialTranspose1 M := by
  ext ⟨a, b⟩ ⟨c', d⟩; simp
@[simp] theorem partialTranspose2_smul {m n R S : Type*} [SMul R S] (c : R)
    (M : Matrix (m × n) (m × n) S) : partialTranspose2 (c • M) = c • partialTranspose2 M := by
  ext ⟨a, b⟩ ⟨c', d⟩; simp

/-! ### Single-site involution, twist, and Cartan identities -/

theorem vMat_sq (γ : ℂ) : vMat γ * vMat γ = 1 := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, vMat_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]
theorem vMat_transpose_sq (γ : ℂ) : (vMat γ)ᵀ * (vMat γ)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, vMat_sq, Matrix.transpose_one]
theorem uMat_sq : uMat * uMat = 1 := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, uMat_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp
theorem uMat_transpose : uMatᵀ = uMat := by
  ext a b; simp only [Matrix.transpose_apply, uMat_apply]; fin_cases a <;> fin_cases b <;> simp
theorem wMat_sq (u : ℂ) : wMat u * wMat u = 1 := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, wMat_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]
theorem kMat_zero : kMat 0 0 = 1 := by
  ext a b; simp only [kMat_apply, Matrix.one_apply]; split_ifs <;> simp
theorem kMat_mul (φ₁ φ₂ ψ₁ ψ₂ : ℂ) : kMat φ₁ φ₂ * kMat ψ₁ ψ₂ = kMat (φ₁ + ψ₁) (φ₂ + ψ₂) := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, kMat_apply]
  fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add] <;> ring_nf
theorem kMat_inv (φ₁ φ₂ : ℂ) : kMat φ₁ φ₂ * kMat (-φ₁) (-φ₂) = 1 := by
  rw [kMat_mul]; simp [kMat_zero]
theorem kMat_transpose (φ₁ φ₂ : ℂ) : (kMat φ₁ φ₂)ᵀ = kMat φ₁ φ₂ := by
  ext a b; simp only [Matrix.transpose_apply, kMat_apply]; split_ifs with h1 h2 h3 <;> simp_all
theorem kMat_eq_exp (φ₁ φ₂ : ℂ) :
    kMat φ₁ φ₂ = NormedSpace.exp ((Complex.I * φ₁) • h1Mat + (Complex.I * φ₂) • h2Mat) := by
  have hdiag : (Complex.I * φ₁) • h1Mat + (Complex.I * φ₂) • h2Mat =
      Matrix.diagonal fun a ↦ Complex.I * φ₁ * h1Weight a + Complex.I * φ₂ * h2Weight a := by
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1Mat_apply,
      h2Mat_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hdiag, Matrix.exp_diagonal]; ext a b; simp only [kMat_apply, Matrix.diagonal_apply]
  split_ifs <;> [simp [← Complex.exp_eq_exp_ℂ]; rfl]
theorem vMat_mul_kMat (γ φ₁ φ₂ : ℂ) : vMat γ * kMat φ₁ φ₂ = kMat (-φ₁) (-φ₂) * vMat γ := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, vMat_apply, kMat_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring_nf
theorem wMat_conj_kMat (u φ₁ φ₂ : ℂ) : wMat u * kMat φ₁ φ₂ * wMat u = kMat (-φ₂) (-φ₁) := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, wMat_apply, kMat_apply]
  fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]
theorem uMat_commute_h1 : Commute uMat h1Mat := by
  rw [Commute, SemiconjBy]; ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_six, uMat_apply, h1Mat_apply]
  fin_cases a <;> fin_cases b <;> simp
theorem uMat_commute_h2 : Commute uMat h2Mat := by
  rw [Commute, SemiconjBy]; ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_six, uMat_apply, h2Mat_apply]
  fin_cases a <;> fin_cases b <;> simp
theorem wMat_conj_h1 (u : ℂ) : wMat u * h1Mat * wMat u = -h2Mat := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, wMat_apply, h1Mat_apply,
    Matrix.neg_apply, h2Mat_apply]; fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]
theorem wMat_conj_h2 (u : ℂ) : wMat u * h2Mat * wMat u = -h1Mat := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, wMat_apply, h2Mat_apply,
    Matrix.neg_apply, h1Mat_apply]; fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]
theorem wMat0_conj_h1 : wMat 0 * h1Mat * wMat 0 = -h2Mat := wMat_conj_h1 0
theorem wMat0_conj_h2 : wMat 0 * h2Mat * wMat 0 = -h1Mat := wMat_conj_h2 0
theorem vMat_conj_h1 (γ : ℂ) : vMat γ * h1Mat * vMat γ = -h1Mat := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, vMat_apply, h1Mat_apply,
    Matrix.neg_apply]; fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]
theorem vMat_conj_h2 (γ : ℂ) : vMat γ * h2Mat * vMat γ = -h2Mat := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, vMat_apply, h2Mat_apply,
    Matrix.neg_apply]; fin_cases a <;> fin_cases b <;> simp [← Complex.exp_add]

private theorem kronecker_conj_unique
    {L L' M M' : Matrix (Fin 6) (Fin 6) ℂ} (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    {a b c d a' b' c' d' : Fin 6}
    (hL : ∀ x, x ≠ a' → L a x = 0) (hL' : ∀ y, y ≠ b' → L' b y = 0)
    (hM : ∀ x, x ≠ c' → M x c = 0) (hM' : ∀ y, y ≠ d' → M' y d = 0) :
    ((L ⊗ₖ L') * R * (M ⊗ₖ M')) (a, b) (c, d) =
      (L a a' * L' b b') * R (a', b') (c', d') * (M c' c * M' d' d) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single c' (fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hM _ hx])
      (by simp), Finset.sum_eq_single d' (fun _ _ hy ↦ by simp [hM' _ hy]) (by simp)]
  refine congrArg (· * (M c' c * M' d' d)) ?_
  rw [Finset.sum_eq_single a' (fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hL _ hx])
      (by simp), Finset.sum_eq_single b' (fun _ _ hy ↦ by simp [hL' _ hy]) (by simp)]

/-! ### Weight conservation and Cartan/twist commutation -/

private def midB (a : Fin 6) : Bool := a == 2 || a == 3
private def barB (a : Fin 6) : Fin 6 := ⟨5 - a.val, by omega⟩
private theorem midB_eq (a : Fin 6) : isMidSpin a = midB a := by fin_cases a <;> simp [midB]
private theorem barB_eq (a : Fin 6) : barSpin a = barB a := by fin_cases a <;> simp [barB]

private def h1Z (a : Fin 6) : ℤ := if a = 0 then 1 else if a = 5 then -1 else 0
private def h2Z (a : Fin 6) : ℤ := if a = 1 then 1 else if a = 4 then -1 else 0
private def sameWeightB (a b c d : Fin 6) : Bool :=
  h1Z a + h1Z b == h1Z c + h1Z d && h2Z a + h2Z b == h2Z c + h2Z d
private abbrev SameWeight (a b c d : Fin 6) : Prop :=
  h1Weight a + h1Weight b = h1Weight c + h1Weight d ∧
    h2Weight a + h2Weight b = h2Weight c + h2Weight d

private theorem sameWeight_iff_bool (a b c d : Fin 6) :
    SameWeight a b c d ↔ sameWeightB a b c d = true := by
  have h1 (s : Fin 6) : h1Weight s = (h1Z s : ℂ) := by fin_cases s <;> simp [h1Z]
  have h2 (s : Fin 6) : h2Weight s = (h2Z s : ℂ) := by fin_cases s <;> simp [h2Z]
  simp only [SameWeight, h1, h2, sameWeightB, Bool.and_eq_true, beq_iff_eq]; norm_cast

private theorem isMidSpin_barSpin (a : Fin 6) : isMidSpin (barSpin a) = isMidSpin a := by
  fin_cases a <;> simp
private theorem barSpin_ne_self (a : Fin 6) : barSpin a ≠ a := by fin_cases a <;> simp
private theorem eq_two_or_three_of_isMidSpin {a : Fin 6} (ha : isMidSpin a = true) :
    a = 2 ∨ a = 3 := by fin_cases a <;> simp_all
private theorem eq_nonMid_of_isMidSpin_false {a : Fin 6} (ha : isMidSpin a = false) :
    a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5 := by fin_cases a <;> simp_all
private theorem isMidSpin_eq_or_barSpin {a b : Fin 6}
    (ha : isMidSpin a = true) (hb : isMidSpin b = true) : b = a ∨ b = barSpin a := by
  fin_cases a <;> fin_cases b <;> simp_all
private theorem hWeight_add_barSpin (a : Fin 6) :
    h1Weight a + h1Weight (barSpin a) = 0 ∧ h2Weight a + h2Weight (barSpin a) = 0 := by
  fin_cases a <;> simp
private theorem hWeight_add_midSpin {a b : Fin 6}
    (ha : isMidSpin a = true) (hb : isMidSpin b = true) :
    h1Weight a + h1Weight b = 0 ∧ h2Weight a + h2Weight b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem sameWeight_oneMid {a b c d : Fin 6}
    (ha : isMidSpin a = false) (hb : isMidSpin b = true) (hsw : SameWeight a b c d) :
    (isMidSpin c = false ∧ isMidSpin d = true ∧ c = a) ∨
      (isMidSpin c = true ∧ isMidSpin d = false ∧ d = a) := by
  have h : ∀ a b c d : Fin 6, midB a = false → midB b = true → sameWeightB a b c d = true →
      (midB c = false ∧ midB d = true ∧ c = a) ∨
        (midB c = true ∧ midB d = false ∧ d = a) := by decide
  simpa only [← midB_eq] using
    h a b c d (midB_eq a ▸ ha) (midB_eq b ▸ hb) ((sameWeight_iff_bool a b c d).mp hsw)

private theorem sameWeight_twoNonMid {a b c d : Fin 6}
    (ha : isMidSpin a = false) (hb : isMidSpin b = false) (hne : b ≠ barSpin a)
    (hsw : SameWeight a b c d) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have h : ∀ a b c d : Fin 6, midB a = false → midB b = false → b ≠ barB a →
      sameWeightB a b c d = true → (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by decide
  exact h a b c d (midB_eq a ▸ ha) (midB_eq b ▸ hb) (barB_eq a ▸ hne)
    ((sameWeight_iff_bool a b c d).mp hsw)

private theorem sameWeight_zeroPair {a b c d : Fin 6}
    (hz : h1Weight a + h1Weight b = 0 ∧ h2Weight a + h2Weight b = 0)
    (hsw : SameWeight a b c d) :
    (isMidSpin c = true ∧ isMidSpin d = true) ∨ (isMidSpin c = false ∧ d = barSpin c) := by
  have h : ∀ c d : Fin 6, sameWeightB 2 2 c d = true →
      (midB c = true ∧ midB d = true) ∨ (midB c = false ∧ d = barB c) := by decide
  have hw1 : h1Weight 2 + h1Weight 2 = h1Weight c + h1Weight d := by
    rw [hsw.1.symm.trans hz.1]; simp
  have hw2 : h2Weight 2 + h2Weight 2 = h2Weight c + h2Weight d := by
    rw [hsw.2.symm.trans hz.2]; simp
  simpa only [← midB_eq, ← barB_eq] using h c d ((sameWeight_iff_bool 2 2 c d).mp ⟨hw1, hw2⟩)

private theorem rEntryJ_weight_conserved (q x : ℂ) (a b c d : Fin 6)
    (hne : ¬SameWeight a b c d) : rEntryJ q x a b c d = 0 := by
  have hneB : sameWeightB a b c d = false :=
    Bool.eq_false_iff.mpr fun h ↦ hne ((sameWeight_iff_bool a b c d).mpr h)
  have hc : ∀ a b c d : Fin 6, sameWeightB a b c d = false →
      ¬(a = c ∧ b = d) ∧
      ((!midB a && !midB b && decide (b ≠ barB a)) = true → ¬(c = b ∧ d = a)) ∧
      ((!midB a && midB b) = true → ¬(c = b ∧ d = a) ∧ ¬(c = barB b ∧ d = a)) ∧
      ((midB a && !midB b) = true → ¬(c = b ∧ d = a) ∧ ¬(c = b ∧ d = barB a)) ∧
      ((!midB a && !midB b && decide (b ≠ barB a)) = false → (!midB a && midB b) = false →
        (midB a && !midB b) = false →
        (midB c && midB d) = false ∧ (decide (d = barB c) && !midB c) = false) := by decide
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hc a b c d hneB
  rw [rEntryJ_def]; dsimp only; simp only [eq_false hc1, ↓reduceIte]
  by_cases h2 : (!isMidSpin a && !isMidSpin b && decide (b ≠ barSpin a)) = true
  · have h2' := hc2 (by simpa only [← midB_eq, ← barB_eq] using h2)
    simp only [h2, eq_false h2', ↓reduceIte]
  simp only [eq_false h2, ↓reduceIte]
  by_cases h3 : (!isMidSpin a && isMidSpin b) = true
  · have h3' := hc3 (by simpa only [← midB_eq] using h3)
    simp only [← barB_eq] at h3'; simp only [h3, eq_false h3'.1, eq_false h3'.2, ↓reduceIte]
  simp only [eq_false h3, ↓reduceIte]
  by_cases h4 : (isMidSpin a && !isMidSpin b) = true
  · have h4' := hc4 (by simpa only [← midB_eq] using h4)
    simp only [← barB_eq] at h4'; simp only [h4, eq_false h4'.1, eq_false h4'.2, ↓reduceIte]
  simp only [eq_false h4, ↓reduceIte]
  have hz := hc5
    (Bool.eq_false_iff.mpr fun h ↦ h2 (by simpa only [midB_eq, barB_eq] using h))
    (Bool.eq_false_iff.mpr fun h ↦ h3 (by simpa only [midB_eq] using h))
    (Bool.eq_false_iff.mpr fun h ↦ h4 (by simpa only [midB_eq] using h))
  simp only [← midB_eq, ← barB_eq] at hz
  simp only [hz.1, hz.2, Bool.false_eq_true, ↓reduceIte, ite_self]

private noncomputable def omEntry (q x : ℂ) (aa cc dd : Fin 6) : ℂ :=
  let f := (1 / 2 : ℂ) * (q ^ 4 - 1) * (x ^ 2 - 1) *
    (if cc = dd then x - q ^ 4 else x + q ^ 4)
  if aa = 0 then (if cc = dd then -q else q) * f else if aa = 5 then q ^ 3 * x * f
  else if aa = 1 then (if cc = dd then -(q ^ 3) else q ^ 3) * f
  else if aa = 4 then q * x * f else 0

private noncomputable def tailEntry (q x : ℂ) (a c : Fin 6) : ℂ :=
  let eps := q ^ 4 - 1
  if (a = 0 ∧ c = 5) ∨ (a = 4 ∧ c = 1) then
    (q ^ 2 - 1) * eps * (q ^ 6 + q ^ 4 + q ^ 2 + x ^ 2) * (if a = 0 then (1 : ℂ) else x ^ 2)
  else if (a = 5 ∧ c = 0) ∨ (a = 1 ∧ c = 4) then
    (q ^ 2 - 1) * eps * (q ^ 6 + (q ^ 4 + q ^ 2 + 1) * x ^ 2) * (if a = 5 then x ^ 2 else 1)
  else if (a = 0 ∧ c = 1) ∨ (a = 4 ∧ c = 5) then q ^ 6 * eps * (x ^ 2 - 1)
  else if (a = 0 ∧ c = 4) ∨ (a = 1 ∧ c = 5) then q ^ 4 * eps * (x ^ 2 - 1)
  else if (a = 5 ∧ c = 1) ∨ (a = 4 ∧ c = 0) then q ^ 4 * x ^ 2 * eps * (x ^ 2 - 1)
  else if (a = 5 ∧ c = 4) ∨ (a = 1 ∧ c = 0) then q ^ 2 * x ^ 2 * eps * (x ^ 2 - 1) else 0

private theorem rEntryJ_diag (q x : ℂ) (a b : Fin 6) :
    rEntryJ q x a b a b =
      if a = b ∧ !isMidSpin a then (x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8)
      else if a ≠ b ∧ b ≠ barSpin a then q ^ 2 * (x ^ 2 - 1) * (x ^ 2 - q ^ 8)
      else if isMidSpin a && isMidSpin b then
        if a = b then
          q ^ 2 * (x ^ 2 - 1) * (x ^ 2 - q ^ 8) -
            (1 / 2 : ℂ) * (q ^ 8 - 1) * x * (x + 1) * (x - q ^ 4)
        else
          q ^ 2 * ((-x) ^ 2 - 1) * ((-x) ^ 2 - q ^ 8) -
            (1 / 2 : ℂ) * (q ^ 8 - 1) * (-x) * (-x + 1) * (-x - q ^ 4)
      else q ^ 4 * (x ^ 2 - q ^ 4) * (x ^ 2 - 1) := by
  rw [rEntryJ_def]; dsimp only; simp only [and_self, ↓reduceIte]

private theorem rEntryJ_swap_active (q x : ℂ) {a b : Fin 6}
    (ha : isMidSpin a = false) (hb : isMidSpin b = false)
    (hbar : b ≠ barSpin a) (hab : a ≠ b) :
    rEntryJ q x a b b a =
      -(q ^ 4 - 1) * (if a < b then (1 : ℂ) else x ^ 2) * (x ^ 2 - q ^ 8) := by
  rw [rEntryJ_def]; dsimp only; simp [hab, ha, hb, hbar]

private theorem rEntryJ_bothMid_bothMid (q x : ℂ) {a b c d : Fin 6}
    (ha : isMidSpin a = true) (hb : isMidSpin b = true)
    (hc : isMidSpin c = true) (hd : isMidSpin d = true) (hdiag : ¬(a = c ∧ b = d)) :
    rEntryJ q x a b c d =
      if c = barSpin a ∧ d = barSpin b then
        if a = b then -(1 / 2 : ℂ) * (q ^ 4 - 1) ^ 2 * x * (x - 1) * (x - q ^ 4)
        else -(1 / 2 : ℂ) * (q ^ 4 - 1) ^ 2 * (-x) * (-x - 1) * (-x - q ^ 4)
      else 0 := by
  rw [rEntryJ_def]; dsimp only; simp [hdiag, ha, hb, hc, hd]

private theorem rEntryJ_bothMid_bar (q x : ℂ) {a b c d : Fin 6}
    (ha : isMidSpin a = true) (hb : isMidSpin b = true)
    (hc : isMidSpin c = false) (hd : d = barSpin c) :
    rEntryJ q x a b c d = omEntry q x (barSpin c) b a := by
  have hac : a ≠ c := fun h ↦ by rw [h, hc] at ha; cases ha
  rw [rEntryJ_def]; dsimp only; simp [hac, ha, hb, hc, hd, omEntry]

private theorem rEntryJ_bar_bothMid (q x : ℂ) {a b c d : Fin 6}
    (ha : isMidSpin a = false) (hb : b = barSpin a)
    (hc : isMidSpin c = true) (hd : isMidSpin d = true) :
    rEntryJ q x a b c d = omEntry q x a c d := by
  have hac : a ≠ c := fun h ↦ by rw [h, hc] at ha; cases ha
  rw [rEntryJ_def]; dsimp only; simp [hac, ha, hb, isMidSpin_barSpin, hc, hd, omEntry]

private theorem rEntryJ_tail (q x : ℂ) {a b c d : Fin 6}
    (ha : isMidSpin a = false) (hb : b = barSpin a)
    (hc : isMidSpin c = false) (hd : d = barSpin c) (hac : a ≠ c) :
    rEntryJ q x a b c d = tailEntry q x a c := by
  rw [rEntryJ_def]; dsimp only; simp [hac, ha, hb, isMidSpin_barSpin, hc, hd, tailEntry]

private theorem rEntryJ_leftMid_zero (q x : ℂ) {a b c d : Fin 6}
    (ha : isMidSpin a = false) (hb : isMidSpin b = true)
    (hc : isMidSpin c = false) (hdiag : ¬(a = c ∧ b = d)) :
    rEntryJ q x a b c d = 0 := by
  have h1 : c ≠ b := fun h ↦ by rw [h, hb] at hc; cases hc
  have h2 : c ≠ barSpin b := fun h ↦ by rw [h, isMidSpin_barSpin, hb] at hc; cases hc
  rw [rEntryJ_def]; dsimp only; simp [hdiag, ha, hb, h1, h2]

private theorem rEntryJ_rightMid_zero (q x : ℂ) {a b c d : Fin 6}
    (ha : isMidSpin a = true) (hb : isMidSpin b = false)
    (hd : isMidSpin d = false) (hdiag : ¬(a = c ∧ b = d)) :
    rEntryJ q x a b c d = 0 := by
  have h1 : d ≠ a := fun h ↦ by rw [h, ha] at hd; cases hd
  have h2 : d ≠ barSpin a := fun h ↦ by rw [h, isMidSpin_barSpin, ha] at hd; cases hd
  rw [rEntryJ_def]; dsimp only; simp [hdiag, ha, hb, h1, h2]

private theorem rEntryJ_leftMid_active (q x : ℂ) {a b c : Fin 6}
    (ha : isMidSpin a = false) (hb : isMidSpin b = true) (hc : isMidSpin c = true) :
    rEntryJ q x a b c a =
      let xp : ℂ := if a < b then 1 else x ^ 2
      let cp := -(q ^ 4 - 1) * xp * (x ^ 2 - q ^ 8)
      let cm := -(q ^ 4 - 1) * x * (x ^ 2 - q ^ 8)
      if c = b then (1 / 2 : ℂ) * (cp + cm) else (1 / 2 : ℂ) * (cp - cm) := by
  have hdiag : ¬(a = c ∧ b = a) := fun ⟨h, _⟩ ↦ by rw [h, hc] at ha; cases ha
  rw [rEntryJ_def]; dsimp only
  simp only [hdiag, ha, hb, Bool.not_false, Bool.and_self, ↓reduceIte]
  rcases isMidSpin_eq_or_barSpin hb hc with rfl | rfl <;> simp [barSpin_ne_self]

private theorem rEntryJ_rightMid_active (q x : ℂ) {a b d : Fin 6}
    (ha : isMidSpin a = true) (hb : isMidSpin b = false) (hd : isMidSpin d = true) :
    rEntryJ q x a b b d =
      let xp : ℂ := if a < b then 1 else x ^ 2
      let cp := -(q ^ 4 - 1) * xp * (x ^ 2 - q ^ 8)
      let cm := -(q ^ 4 - 1) * x * (x ^ 2 - q ^ 8)
      if d = a then (1 / 2 : ℂ) * (cp + cm) else (1 / 2 : ℂ) * (cp - cm) := by
  have hdiag : ¬(a = b ∧ b = d) := fun ⟨h, _⟩ ↦ by rw [h, hb] at ha; cases ha
  rw [rEntryJ_def]; dsimp only
  simp only [hdiag, ha, hb, Bool.not_false, Bool.and_self, ↓reduceIte]
  rcases isMidSpin_eq_or_barSpin ha hd with rfl | rfl <;> simp [barSpin_ne_self]

private theorem entryCase_elim {P : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Prop}
    (hOff : ∀ a b c d, ¬SameWeight a b c d → P a b c d) (hDiag : ∀ a b, P a b a b)
    (hSwap : ∀ a b, isMidSpin a = false → isMidSpin b = false → b ≠ barSpin a → a ≠ b →
      P a b b a)
    (hLeftZ : ∀ a b d, isMidSpin a = false → isMidSpin b = true → isMidSpin d = true → d ≠ b →
      P a b a d)
    (hLeftA : ∀ a b c, isMidSpin a = false → isMidSpin b = true → isMidSpin c = true →
      P a b c a)
    (hRightA : ∀ a b d, isMidSpin a = true → isMidSpin b = false → isMidSpin d = true →
      P a b b d)
    (hRightZ : ∀ a b c, isMidSpin a = true → isMidSpin b = false → isMidSpin c = true → c ≠ a →
      P a b c b)
    (hMM : ∀ a b c d, isMidSpin a = true → isMidSpin b = true → isMidSpin c = true →
      isMidSpin d = true → ¬(a = c ∧ b = d) → P a b c d)
    (hMB : ∀ a b c, isMidSpin a = true → isMidSpin b = true → isMidSpin c = false →
      P a b c (barSpin c))
    (hBM : ∀ a c d, isMidSpin a = false → isMidSpin c = true → isMidSpin d = true →
      P a (barSpin a) c d)
    (hTail : ∀ a c, isMidSpin a = false → isMidSpin c = false → a ≠ c →
      P a (barSpin a) c (barSpin c))
    (a b c d : Fin 6) : P a b c d := by
  by_cases hsw : SameWeight a b c d; swap; · exact hOff a b c d hsw
  by_cases hdiag : a = c ∧ b = d; · rcases hdiag with ⟨rfl, rfl⟩; exact hDiag a b
  cases ha : isMidSpin a <;> cases hb : isMidSpin b
  · by_cases hbar : b = barSpin a
    · subst hbar; rcases sameWeight_zeroPair (hWeight_add_barSpin a) hsw with ⟨hc, hd⟩ | ⟨hc, rfl⟩
      · exact hBM a c d ha hc hd
      · exact hTail a c ha hc fun h ↦ hdiag ⟨h, by rw [h]⟩
    · rcases sameWeight_twoNonMid ha hb hbar hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ⟨h1.symm, h2.symm⟩ hdiag
      · rw [h1, h2]
        exact hSwap a b ha hb hbar fun h ↦ hdiag ⟨h.trans h1.symm, h.symm.trans h2.symm⟩
  · rcases sameWeight_oneMid ha hb hsw with ⟨hc, hd, hca⟩ | ⟨hc, hd, hda⟩
    · rw [hca]; exact hLeftZ a b d ha hb hd fun h ↦ hdiag ⟨hca.symm, h.symm⟩
    · rw [hda]; exact hLeftA a b c ha hb hc
  · rcases sameWeight_oneMid (c := c) (d := d) hb ha
      ⟨(add_comm _ _).trans hsw.1, (add_comm _ _).trans hsw.2⟩ with
      ⟨hc, hd, hcb⟩ | ⟨hc, hd, hdb⟩
    · rw [hcb]; exact hRightA a b d ha hb hd
    · rw [hdb]; exact hRightZ a b c ha hb hc fun h ↦ hdiag ⟨h.symm, hdb.symm⟩
  · rcases sameWeight_zeroPair (hWeight_add_midSpin ha hb) hsw with ⟨hc, hd⟩ | ⟨hc, rfl⟩
    · exact hMM a b c d ha hb hc hd hdiag
    · exact hMB a b c ha hb hc

private theorem rMat_commute_diag (γ u : ℂ) (g : Fin 6 × Fin 6 → ℂ)
    (hg : ∀ a b c d, SameWeight a b c d → g (a, b) = g (c, d)) :
    Commute (rMat γ u) (Matrix.diagonal g) := by
  rw [Commute, SemiconjBy]; ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, rMat_apply]
  by_cases hw : SameWeight a b c d
  · rw [hg a b c d hw]; ring
  · rw [rEntryJ_weight_conserved _ _ _ _ _ _ hw]; simp

theorem rMat_commute_h1 (γ u : ℂ) :
    Commute (rMat γ u) (h1Mat ⊗ₖ 1 + 1 ⊗ₖ h1Mat) := by
  have hd : h1Mat ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ) + 1 ⊗ₖ h1Mat =
      Matrix.diagonal fun p : Fin 6 × Fin 6 ↦ h1Weight p.1 + h1Weight p.2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, h1Mat_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  rw [hd]; exact rMat_commute_diag γ u _ fun _ _ _ _ h ↦ h.1

theorem rMat_commute_h2 (γ u : ℂ) :
    Commute (rMat γ u) (h2Mat ⊗ₖ 1 + 1 ⊗ₖ h2Mat) := by
  have hd : h2Mat ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ) + 1 ⊗ₖ h2Mat =
      Matrix.diagonal fun p : Fin 6 × Fin 6 ↦ h2Weight p.1 + h2Weight p.2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, h2Mat_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  rw [hd]; exact rMat_commute_diag γ u _ fun _ _ _ _ h ↦ h.2

theorem rMat_commute_kMat_kronecker (γ u φ₁ φ₂ : ℂ) :
    Commute (rMat γ u) (kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂) := by
  have hd : kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂ = Matrix.diagonal fun p : Fin 6 × Fin 6 ↦
      Complex.exp (Complex.I * φ₁ * h1Weight p.1 + Complex.I * φ₂ * h2Weight p.1) *
      Complex.exp (Complex.I * φ₁ * h1Weight p.2 + Complex.I * φ₂ * h2Weight p.2) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.kroneckerMap_apply, kMat_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hd]; refine rMat_commute_diag γ u _ fun a b c d hw ↦ ?_
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  linear_combination (Complex.I * φ₁) * hw.1 + (Complex.I * φ₂) * hw.2

/-! ### Polynomial representation and R-matrix symmetries -/

private theorem barSpin_inj {a b : Fin 6} : barSpin a = barSpin b ↔ a = b :=
  ⟨fun h ↦ by simpa using congrArg barSpin h, congrArg barSpin⟩
private theorem isMidSpin_lt_barSpin_iff {a b : Fin 6} (ha : isMidSpin a = false)
    (hb : isMidSpin b = true) : (a < b ↔ a < barSpin b) ∧ (b < a ↔ barSpin b < a) := by
  fin_cases a <;> fin_cases b <;> simp_all

private abbrev ZPoly2 := List (Nat × Nat × Int)
private noncomputable def zEval (q x : ℂ) : ZPoly2 → ℂ
  | [] => 0
  | (dq, dx, c) :: rest => (c : ℂ) * q ^ dq * x ^ dx + zEval q x rest
private def zMergeStep (go1 : ZPoly2 → ZPoly2) (t1 : Nat × Nat × Int) (r1 : ZPoly2) :
    ZPoly2 → ZPoly2
  | [] => t1 :: r1
  | t2 :: r2 =>
    if t1.1 == t2.1 && t1.2.1 == t2.2.1 then
      let s := t1.2.2 + t2.2.2; if s == 0 then go1 r2 else (t1.1, t1.2.1, s) :: go1 r2
    else if t1.1 < t2.1 || (t1.1 == t2.1 && t1.2.1 < t2.2.1) then t1 :: go1 (t2 :: r2)
    else t2 :: zMergeStep go1 t1 r1 r2
private def zMerge : ZPoly2 → ZPoly2 → ZPoly2
  | [], p2 => p2
  | t1 :: r1, p2 => zMergeStep (zMerge r1) t1 r1 p2
private def zNeg (p : ZPoly2) : ZPoly2 := p.map fun (dq, dx, c) ↦ (dq, dx, -c)
private def zSub (p1 p2 : ZPoly2) : ZPoly2 := zMerge p1 (zNeg p2)
private def zMulTerm (dq dx : Nat) (c : Int) (p : ZPoly2) : ZPoly2 :=
  if c == 0 then [] else p.map fun (dq', dx', c') ↦ (dq + dq', dx + dx', c * c')
private def zMul : ZPoly2 → ZPoly2 → ZPoly2
  | [], _ => []
  | (dq, dx, c) :: r, p2 => zMerge (zMulTerm dq dx c p2) (zMul r p2)
private def zNegX (p : ZPoly2) : ZPoly2 :=
  p.map fun (dq, dx, c) ↦ (dq, dx, if dx % 2 == 0 then c else -c)
private def zEvalX1 : ZPoly2 → ZPoly2
  | [] => []
  | (dq, _, c) :: r => if c == 0 then zEvalX1 r else zMerge [(dq, 0, c)] (zEvalX1 r)
private def zSlice (k : Nat) : ZPoly2 → ZPoly2
  | [] => []
  | (dq, dx, c) :: r => if dx == k then zMerge [(dq, 0, c)] (zSlice k r) else zSlice k r
private def zRevX4 (k : Nat) : ZPoly2 → ZPoly2
  | [] => []
  | (dq, dx, c) :: r =>
    if c == 0 then zRevX4 k r else zMerge [(dq + k * dx, 4 - dx, c)] (zRevX4 k r)
private def zSum8 (f : Fin 8 → ZPoly2) : ZPoly2 :=
  zMerge (zMerge (zMerge (f 0) (f 1)) (zMerge (f 2) (f 3)))
    (zMerge (zMerge (f 4) (f 5)) (zMerge (f 6) (f 7)))
private noncomputable def zCoeffX (k : Nat) (q : ℂ) (p : ZPoly2) : ℂ := zEval q 1 (zSlice k p)

private theorem zEval_zMergeStep (q x : ℂ) (go1 : ZPoly2 → ZPoly2) (t1 : Nat × Nat × Int)
    (r1 p2 : ZPoly2) (hgo : ∀ p, zEval q x (go1 p) = zEval q x r1 + zEval q x p) :
    zEval q x (zMergeStep go1 t1 r1 p2) = zEval q x (t1 :: r1) + zEval q x p2 := by
  rcases t1 with ⟨dq1, dx1, c1⟩; induction p2 with
  | nil => simp [zMergeStep, zEval]
  | cons t2 r2 ih =>
    rcases t2 with ⟨dq2, dx2, c2⟩; simp only [zMergeStep]
    by_cases heq : (dq1 == dq2 && dx1 == dx2) = true
    · obtain ⟨rfl, rfl⟩ := (by simpa [Bool.and_eq_true] using heq)
      simp only [heq, ↓reduceIte]; by_cases hs : c1 + c2 = 0
      · simp only [beq_iff_eq.mpr hs, ↓reduceIte, hgo, zEval]
        linear_combination -(q ^ dq1 * x ^ dx1) * (by exact_mod_cast hs : (c1 : ℂ) + c2 = 0)
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte, zEval, hgo, Int.cast_add]
        ring
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (dq1 < dq2 || (dq1 == dq2 && dx1 < dx2)) = true
      · simp only [hlt, ↓reduceIte, zEval, hgo]; ring
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, zEval, ih]; ring
private theorem zEval_zMerge (q x : ℂ) (p1 p2 : ZPoly2) :
    zEval q x (zMerge p1 p2) = zEval q x p1 + zEval q x p2 := by
  induction p1 generalizing p2 with
  | nil => simp [zMerge, zEval]
  | cons t1 r1 ih => exact zEval_zMergeStep q x (zMerge r1) t1 r1 p2 fun p ↦ ih p
private theorem zEval_zNeg (q x : ℂ) (p : ZPoly2) : zEval q x (zNeg p) = -zEval q x p := by
  induction p with
  | nil => simp [zNeg, zEval]
  | cons hd _ ih =>
    rcases hd with ⟨_, _, _⟩; simp only [zNeg, List.map_cons, zEval] at ih ⊢; rw [ih]
    push_cast; ring
private theorem zEval_zSub (q x : ℂ) (p1 p2 : ZPoly2) :
    zEval q x (zSub p1 p2) = zEval q x p1 - zEval q x p2 := by
  simp [zSub, zEval_zMerge, zEval_zNeg, sub_eq_add_neg]
private theorem zEval_zMulTerm (q x : ℂ) (dq dx : Nat) (c : Int) (p : ZPoly2) :
    zEval q x (zMulTerm dq dx c p) = (c : ℂ) * q ^ dq * x ^ dx * zEval q x p := by
  by_cases hc : c = 0
  · subst hc; simp [zMulTerm, zEval]
  · simp only [zMulTerm, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]; induction p with
    | nil => simp [zEval]
    | cons hd _ ih =>
      rcases hd with ⟨_, _, _⟩; simp only [List.map_cons, zEval, ih, Int.cast_mul, pow_add]; ring
private theorem zEval_zMul (q x : ℂ) (p1 p2 : ZPoly2) :
    zEval q x (zMul p1 p2) = zEval q x p1 * zEval q x p2 := by
  induction p1 with
  | nil => simp [zMul, zEval]
  | cons hd _ ih =>
    rcases hd with ⟨_, _, _⟩; simp only [zMul, zEval_zMerge, zEval_zMulTerm, ih, zEval]; ring
private theorem zEval_zNegX (q x : ℂ) (p : ZPoly2) : zEval q x (zNegX p) = zEval q (-x) p := by
  induction p with
  | nil => simp [zNegX, zEval]
  | cons hd _ ih =>
    rcases hd with ⟨_, dx, _⟩; simp only [zNegX, List.map_cons, zEval] at ih ⊢; rw [ih]
    rcases Nat.even_or_odd' dx with ⟨k, rfl | rfl⟩
    · simp [Nat.mul_mod_right, pow_mul]
    · simp [Nat.add_mod, pow_add, pow_mul]
private theorem zEval_zEvalX1 (q x : ℂ) (p : ZPoly2) : zEval q x (zEvalX1 p) = zEval q 1 p := by
  induction p with
  | nil => simp [zEvalX1, zEval]
  | cons hd _ ih =>
    rcases hd with ⟨_, _, c⟩; simp only [zEvalX1, zEval]
    by_cases hc : c = 0
    · subst hc; simp [ih]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, zEval_zMerge, zEval, ih]
      ring
private theorem zEval_zRevX4 (q x : ℂ) (hx : x ≠ 0) (k : Nat) (p : ZPoly2)
    (hp : p.all (fun t ↦ decide (t.2.1 ≤ 4)) = true) :
    zEval q x (zRevX4 k p) = x ^ 4 * zEval q (q ^ k * x⁻¹) p := by
  induction p with
  | nil => simp [zRevX4, zEval]
  | cons hd _ ih =>
    rcases hd with ⟨_, dx, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [zRevX4, zEval]
    have hinv : x ^ (4 - dx) = x ^ 4 * x⁻¹ ^ dx := mul_right_cancel₀ (pow_ne_zero dx hx) <| by
      rw [← pow_add, Nat.sub_add_cancel hp.1, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow,
        mul_one]
    by_cases hc : c = 0
    · subst hc; simp [ih hp.2]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, zEval_zMerge, zEval,
        ih hp.2, pow_add, pow_mul, mul_pow, hinv]; ring
private theorem zEval_zSum8 (q x : ℂ) (f : Fin 8 → ZPoly2) :
    zEval q x (zSum8 f) = ∑ k : Fin 8, zEval q x (f k) := by
  simp only [zSum8, zEval_zMerge, Fin.sum_univ_eight]; ring
private theorem zEval_eq_of_sub_empty (q x : ℂ) {p1 p2 : ZPoly2}
    (h : (zSub p1 p2).isEmpty = true) : zEval q x p1 = zEval q x p2 := by
  have he := congrArg (zEval q x) (List.isEmpty_iff.mp h); rw [zEval_zSub, zEval] at he
  exact sub_eq_zero.mp he
private theorem zEval_poly4 (q x : ℂ) (p : ZPoly2)
    (hp : p.all (fun t ↦ decide (t.2.1 ≤ 4)) = true) :
    zEval q x p = zCoeffX 4 q p * x ^ 4 + zCoeffX 3 q p * x ^ 3 +
      zCoeffX 2 q p * x ^ 2 + zCoeffX 1 q p * x + zCoeffX 0 q p := by
  induction p with
  | nil => simp [zCoeffX, zSlice, zEval]
  | cons hd _ ih =>
    rcases hd with ⟨_, dx, _⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [zCoeffX, zSlice, zEval, ih hp.2]
    rcases (by omega : dx = 4 ∨ dx = 3 ∨ dx = 2 ∨ dx = 1 ∨ dx = 0) with
      rfl | rfl | rfl | rfl | rfl <;> simp [zEval_zMerge, zEval] <;> ring

private def zEps : ZPoly2 := zSub [(4, 0, 1)] [(0, 0, 1)]
private def zpDiagMid (s : Int) : ZPoly2 :=
  let sx : ZPoly2 := [(0, 1, s)]
  zSub (zMul [(2, 0, 2)] (zMul (zSub [(0, 2, 1)] [(0, 0, 1)]) (zSub [(0, 2, 1)] [(8, 0, 1)])))
    (zMul (zSub [(8, 0, 1)] [(0, 0, 1)])
      (zMul sx (zMul (zMerge sx [(0, 0, 1)]) (zSub sx [(4, 0, 1)]))))
private def zpOffMid (s : Int) : ZPoly2 :=
  let sx : ZPoly2 := [(0, 1, s)]
  zNeg (zMul (zMul zEps zEps) (zMul sx (zMul (zSub sx [(0, 0, 1)]) (zSub sx [(4, 0, 1)]))))
private def zpOm (aa cc dd : Fin 6) : ZPoly2 :=
  let f := zMul zEps (zMul (zSub [(0, 2, 1)] [(0, 0, 1)])
    (if cc == dd then zSub [(0, 1, 1)] [(4, 0, 1)] else zMerge [(0, 1, 1)] [(4, 0, 1)]))
  zMul (if aa == 0 then [(1, 0, if cc == dd then -1 else 1)] else if aa == 5 then [(3, 1, 1)]
    else if aa == 1 then [(3, 0, if cc == dd then -1 else 1)] else if aa == 4 then [(1, 1, 1)]
    else []) f
private def zpTail (a c : Fin 6) : ZPoly2 :=
  let t := zMul [(0, 0, 2)] zEps; let x2m1 := zSub [(0, 2, 1)] [(0, 0, 1)]
  if (a == 0 && c == 5) || (a == 4 && c == 1) then
    zMul (zSub [(2, 0, 1)] [(0, 0, 1)]) (zMul t (zMul [(0, 2, 1), (2, 0, 1), (4, 0, 1), (6, 0, 1)]
      (if a == 0 then [(0, 0, 1)] else [(0, 2, 1)])))
  else if (a == 5 && c == 0) || (a == 1 && c == 4) then
    zMul (zSub [(2, 0, 1)] [(0, 0, 1)]) (zMul t (zMul [(0, 2, 1), (2, 2, 1), (4, 2, 1), (6, 0, 1)]
      (if a == 5 then [(0, 2, 1)] else [(0, 0, 1)])))
  else if (a == 0 && c == 1) || (a == 4 && c == 5) then zMul [(6, 0, 1)] (zMul t x2m1)
  else if (a == 0 && c == 4) || (a == 1 && c == 5) then zMul [(4, 0, 1)] (zMul t x2m1)
  else if (a == 5 && c == 1) || (a == 4 && c == 0) then zMul [(4, 2, 1)] (zMul t x2m1)
  else if (a == 5 && c == 4) || (a == 1 && c == 0) then zMul [(2, 2, 1)] (zMul t x2m1) else []

private def rPoly (a b c d : Fin 6) : ZPoly2 :=
  if !sameWeightB a b c d then []
  else if a == c && b == d then
    if a == b && !midB a then
      zMul [(0, 0, 2)] (zMul (zSub [(0, 2, 1)] [(4, 0, 1)]) (zSub [(0, 2, 1)] [(8, 0, 1)]))
    else if a != b && b != barB a then
      zMul [(2, 0, 2)] (zMul (zSub [(0, 2, 1)] [(0, 0, 1)]) (zSub [(0, 2, 1)] [(8, 0, 1)]))
    else if midB a && midB b then zpDiagMid (if a == b then 1 else -1)
    else zMul [(4, 0, 2)] (zMul (zSub [(0, 2, 1)] [(4, 0, 1)]) (zSub [(0, 2, 1)] [(0, 0, 1)]))
  else if !midB a && !midB b && (b != barB a) then
    if c == b && d == a then
      zMul [(0, 0, -2)] (zMul zEps
        (zMul (if a < b then [(0, 0, 1)] else [(0, 2, 1)]) (zSub [(0, 2, 1)] [(8, 0, 1)])))
    else []
  else if !midB a && midB b then
    let xp := if a < b then [(0, 0, 1)] else [(0, 2, 1)]
    let cm := if c == b && d == a then [(0, 1, 1)]
      else if c == barB b && d == a then [(0, 1, -1)] else []
    if cm.isEmpty then []
    else zMul (zNeg zEps) (zMul (zMerge xp cm) (zSub [(0, 2, 1)] [(8, 0, 1)]))
  else if midB a && !midB b then
    let xp := if a < b then [(0, 0, 1)] else [(0, 2, 1)]
    let cm := if c == b && d == a then [(0, 1, 1)]
      else if c == b && d == barB a then [(0, 1, -1)] else []
    if cm.isEmpty then []
    else zMul (zNeg zEps) (zMul (zMerge xp cm) (zSub [(0, 2, 1)] [(8, 0, 1)]))
  else if midB a && midB b then
    if midB c && midB d then
      if c == barB a && d == barB b then zpOffMid (if a == b then 1 else -1) else []
    else if d == barB c && !midB c then zpOm (barB c) b a else []
  else if midB c && midB d then zpOm a c d
  else if d == barB c && !midB c then zpTail a c else []

private theorem zpOm_correct (q x : ℂ) {aa cc dd : Fin 6}
    (ha : isMidSpin aa = false) (hc : isMidSpin cc = true) (hd : isMidSpin dd = true) :
    2 * omEntry q x aa cc dd = zEval q x (zpOm aa cc dd) := by
  rcases eq_nonMid_of_isMidSpin_false ha with rfl | rfl | rfl | rfl <;>
    rcases eq_two_or_three_of_isMidSpin hc with rfl | rfl <;>
    rcases eq_two_or_three_of_isMidSpin hd with rfl | rfl <;>
    simp [zpOm, omEntry, zEval_zMul, zEval_zSub, zEval_zMerge, zEval, zEps] <;> ring
private theorem zpTail_correct (q x : ℂ) {a c : Fin 6}
    (ha : isMidSpin a = false) (hc : isMidSpin c = false) :
    2 * tailEntry q x a c = zEval q x (zpTail a c) := by
  rcases eq_nonMid_of_isMidSpin_false ha with rfl | rfl | rfl | rfl <;>
    rcases eq_nonMid_of_isMidSpin_false hc with rfl | rfl | rfl | rfl <;>
    simp [zpTail, tailEntry, zEval_zMul, zEval_zSub, zEval, zEps] <;> ring

private theorem rPoly_correct (q x : ℂ) :
    ∀ a b c d : Fin 6, 2 * rEntryJ q x a b c d = zEval q x (rPoly a b c d) := by
  refine entryCase_elim
    (P := fun a b c d ↦ 2 * rEntryJ q x a b c d = zEval q x (rPoly a b c d))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c d hsw; rw [rEntryJ_weight_conserved _ _ _ _ _ _ hsw, mul_zero]
    have hb := Bool.eq_false_iff.mpr fun h ↦ hsw ((sameWeight_iff_bool a b c d).mpr h)
    simp [rPoly, hb, zEval]
  · intro a b
    have hsw : sameWeightB a b a b = true := (sameWeight_iff_bool a b a b).mp ⟨rfl, rfl⟩
    rw [rEntryJ_diag]; by_cases hab : a = b
    · subst hab; cases ha : isMidSpin a
      · simp [rPoly, hsw, ← midB_eq, ha, zEval_zMul, zEval_zSub, zEval]
      · simp [rPoly, hsw, ← midB_eq, ha, zpDiagMid, zEval_zMul, zEval_zSub, zEval_zMerge,
          zEval]; ring
    · by_cases hbar : b = barSpin a
      · subst hbar; cases ha : isMidSpin a <;>
          simp [rPoly, hsw, ← midB_eq, ← barB_eq, ha, hab, isMidSpin_barSpin, zpDiagMid,
            zEval_zMul, zEval_zSub, zEval_zMerge, zEval] <;> ring
      · simp [rPoly, hsw, ← midB_eq, ← barB_eq, hab, hbar, zEval_zMul, zEval_zSub, zEval]
        ring
  · intro a b ha hb hbar hab
    have hsw : sameWeightB a b b a = true :=
      (sameWeight_iff_bool a b b a).mp ⟨add_comm _ _, add_comm _ _⟩
    rw [rEntryJ_swap_active q x ha hb hbar hab]; by_cases hlt : a < b <;>
      simp [rPoly, hsw, ← midB_eq, ← barB_eq, ha, hb, hbar, hab, Ne.symm hab, hlt,
        zEval_zMul, zEval_zSub, zEval, zEps] <;> ring
  · intro a b d ha hb _ hdb
    rw [rEntryJ_leftMid_zero q x ha hb ha fun ⟨_, h⟩ ↦ hdb h.symm, mul_zero]
    have h1 : a ≠ b := fun h ↦ by rw [h, hb] at ha; cases ha
    have h2 : a ≠ barSpin b := fun h ↦ by rw [h, isMidSpin_barSpin, hb] at ha; cases ha
    simp [rPoly, hdb.symm, ← midB_eq, ← barB_eq, ha, hb, h1, h2, zEval]
  · intro a b c ha hb hc; rw [rEntryJ_leftMid_active q x ha hb hc]
    have hsw : ∀ a b c : Fin 6, midB a = false → midB b = true → midB c = true →
        sameWeightB a b c a = true := by decide
    have hswB := hsw a b c (midB_eq a ▸ ha) (midB_eq b ▸ hb) (midB_eq c ▸ hc)
    have hne1 : a ≠ b := fun h ↦ by rw [h, hb] at ha; cases ha
    have hne2 : b ≠ a := fun h ↦ by rw [h, ha] at hb; cases hb
    rcases isMidSpin_eq_or_barSpin hb hc with hcb | hcb <;>
      [rw [hcb] at hswB ⊢; rw [hcb] at hswB ⊢] <;> by_cases hlt : a < b <;>
      simp [rPoly, hswB, ← midB_eq, ← barB_eq, ha, hb, hne1, hne2, barSpin_ne_self,
        hlt, zEval_zNeg, zEval_zMul, zEval_zMerge, zEval_zSub, zEval, zEps] <;> ring
  · intro a b d ha hb hd; rw [rEntryJ_rightMid_active q x ha hb hd]
    have hsw : ∀ a b d : Fin 6, midB a = true → midB b = false → midB d = true →
        sameWeightB a b b d = true := by decide
    have hswB := hsw a b d (midB_eq a ▸ ha) (midB_eq b ▸ hb) (midB_eq d ▸ hd)
    have hne1 : a ≠ b := fun h ↦ by rw [h, hb] at ha; cases ha
    rcases isMidSpin_eq_or_barSpin ha hd with hda | hda <;>
      [rw [hda] at hswB ⊢; rw [hda] at hswB ⊢] <;> by_cases hlt : a < b <;>
      simp [rPoly, hswB, ← midB_eq, ← barB_eq, ha, hb, hne1, barSpin_ne_self,
        hlt, zEval_zNeg, zEval_zMul, zEval_zMerge, zEval_zSub, zEval, zEps] <;> ring
  · intro a b c ha hb _ hca
    rw [rEntryJ_rightMid_zero q x ha hb hb fun ⟨h, _⟩ ↦ hca h.symm, mul_zero]
    have h1 : b ≠ a := fun h ↦ by rw [h, ha] at hb; cases hb
    have h2 : b ≠ barSpin a := fun h ↦ by rw [h, isMidSpin_barSpin, ha] at hb; cases hb
    simp [rPoly, hca.symm, ← midB_eq, ← barB_eq, ha, hb, h1, h2, zEval]
  · intro a b c d ha hb hc hd hdiag; rw [rEntryJ_bothMid_bothMid q x ha hb hc hd hdiag]
    have hsw : ∀ a b c d : Fin 6, midB a = true → midB b = true → midB c = true →
        midB d = true → sameWeightB a b c d = true := by decide
    have hswB := hsw a b c d (midB_eq a ▸ ha) (midB_eq b ▸ hb) (midB_eq c ▸ hc) (midB_eq d ▸ hd)
    by_cases hbar : c = barSpin a ∧ d = barSpin b
    · rcases hbar with ⟨rfl, rfl⟩; by_cases hab : a = b
      · subst hab
        simp [rPoly, hswB, ← midB_eq, ← barB_eq, ha, (barSpin_ne_self a).symm,
          isMidSpin_barSpin, zpOffMid, zEval_zNeg, zEval_zMul, zEval_zSub, zEval, zEps]; ring
      · simp [rPoly, hswB, ← midB_eq, ← barB_eq, ha, hb, (barSpin_ne_self a).symm,
          isMidSpin_barSpin, hab, zpOffMid, zEval_zNeg, zEval_zMul, zEval_zSub, zEval, zEps]
        ring
    · simp [rPoly, hswB, ← midB_eq, ← barB_eq, ha, hb, hc, hd, hdiag, hbar, zEval]
  · intro a b c ha hb hc; rw [rEntryJ_bothMid_bar q x ha hb hc rfl]
    have hpre : ∀ a b c : Fin 6, midB a = true → midB b = true → midB c = false →
        sameWeightB a b c (barB c) = true ∧ (a == c && b == barB c) = false ∧
          midB (barB c) = false := by decide
    obtain ⟨hswB, hdiagB, hmidC⟩ :=
      hpre a b c (midB_eq a ▸ ha) (midB_eq b ▸ hb) (midB_eq c ▸ hc)
    simp only [barB_eq c, rPoly, hswB, hdiagB, hmidC, midB_eq a ▸ ha, midB_eq b ▸ hb,
      midB_eq c ▸ hc, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self,
      Bool.and_false, Bool.and_true, beq_self_eq_true, ↓reduceIte]
    rw [← barB_eq c]; exact zpOm_correct q x (by rw [isMidSpin_barSpin, hc]) hb ha
  · intro a c d ha hc hd; rw [rEntryJ_bar_bothMid q x ha rfl hc hd]
    have hpre : ∀ a c d : Fin 6, midB a = false → midB c = true → midB d = true →
        sameWeightB a (barB a) c d = true ∧ (a == c && barB a == d) = false ∧
          midB (barB a) = false := by decide
    obtain ⟨hswB, hdiagB, hmidA⟩ :=
      hpre a c d (midB_eq a ▸ ha) (midB_eq c ▸ hc) (midB_eq d ▸ hd)
    simp only [barB_eq a, rPoly, hswB, hdiagB, hmidA, midB_eq a ▸ ha, midB_eq c ▸ hc,
      midB_eq d ▸ hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self,
      Bool.and_false, Bool.and_true, bne_self_eq_false, ↓reduceIte]
    exact zpOm_correct q x ha hc hd
  · intro a c ha hc hac; rw [rEntryJ_tail q x ha rfl hc rfl hac]
    have hpre : ∀ a c : Fin 6, midB a = false → midB c = false → a ≠ c →
        sameWeightB a (barB a) c (barB c) = true ∧ (a == c && barB a == barB c) = false ∧
          midB (barB a) = false ∧ midB (barB c) = false := by decide
    obtain ⟨hswB, hdiagB, hmidA, hmidC⟩ := hpre a c (midB_eq a ▸ ha) (midB_eq c ▸ hc) hac
    simp only [barB_eq a, barB_eq c, rPoly, hswB, hdiagB, hmidA, hmidC, midB_eq a ▸ ha,
      midB_eq c ▸ hc, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self,
      Bool.and_false, Bool.and_true, bne_self_eq_false, beq_self_eq_true, ↓reduceIte]
    exact zpTail_correct q x ha hc

private theorem rPoly_degX :
    ∀ a b c d : Fin 6, (rPoly a b c d).all (fun t ↦ decide (t.2.1 ≤ 4)) = true := by decide

private theorem rEntryJ_pt (q x : ℂ) (a b c d : Fin 6) :
    rEntryJ q x b a d c = rEntryJ q x c d a b := by
  have hchk : ∀ a b c d : Fin 6, (zSub (rPoly b a d c) (rPoly c d a b)).isEmpty = true := by
    decide
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [rPoly_correct, rPoly_correct]
  exact zEval_eq_of_sub_empty q x (hchk a b c d)

theorem rMat_pt (γ u : ℂ) : swap21 (rMat γ u) = (rMat γ u)ᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [swap21_apply, Matrix.transpose_apply, rMat_apply]; rw [rEntryJ_pt]
theorem rMat_pt_partialTranspose (γ u : ℂ) :
    swap21 (rMat γ u) = partialTranspose1 (partialTranspose2 (rMat γ u)) := by
  rw [rMat_pt, partialTranspose1_partialTranspose2]

private theorem rEntryJ_one (q : ℂ) (a b c d : Fin 6) :
    rEntryJ q 1 a b c d = if a = d ∧ b = c then (q ^ 4 - 1) * (q ^ 8 - 1) else 0 := by
  let rhs := zMul [(0, 0, 2)] (zMul (zSub [(4, 0, 1)] [(0, 0, 1)]) (zSub [(8, 0, 1)] [(0, 0, 1)]))
  have hchk : ∀ a b c d : Fin 6,
      (zSub (zEvalX1 (rPoly a b c d)) (if a == d && b == c then rhs else [])).isEmpty = true := by
    decide
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [rPoly_correct, ← zEval_zEvalX1 q 1 (rPoly a b c d),
    zEval_eq_of_sub_empty q 1 (hchk a b c d)]
  by_cases h : a = d ∧ b = c
  · simp [h, rhs, zEval_zMul, zEval_zSub, zEval]
  · simp [h, zEval]

theorem rMat_regularity (γ : ℂ) : rMat γ 0 = xi γ 0 • permMat (Fin 6) ℂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [rMat_apply, Matrix.smul_apply, smul_eq_mul, permMat_apply, xi_def, Complex.exp_zero,
    rEntryJ_one]
  set q := Complex.exp (Complex.I * γ); have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hp (k : ℕ) : Complex.exp ((k : ℂ) * (Complex.I * γ)) = q ^ k := Complex.exp_nat_mul _ k
  have hxi : 4 * Complex.sinh (0 + 2 * Complex.I * γ) * Complex.sinh (0 + 4 * Complex.I * γ) =
      Complex.exp (-6 * Complex.I * γ) * ((q ^ 4 - 1) * (q ^ 8 - 1)) := by
    simp only [zero_add, Complex.sinh, Complex.exp_neg]
    rw [show 2 * Complex.I * γ = ((2 : ℕ) : ℂ) * (Complex.I * γ) by norm_num; ring, hp 2,
      show 4 * Complex.I * γ = ((4 : ℕ) : ℂ) * (Complex.I * γ) by norm_num; ring, hp 4,
      show -6 * Complex.I * γ = -(((6 : ℕ) : ℂ) * (Complex.I * γ)) by norm_num; ring,
      Complex.exp_neg, hp 6]; field_simp; ring
  rw [show (-2 * (0 : ℂ) - 6 * Complex.I * γ) = -6 * Complex.I * γ by ring, hxi]
  split_ifs <;> ring

private def uIdx (a : Fin 6) : Fin 6 :=
  match a with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5

private theorem rEntryJ_neg (q x : ℂ) (a b c d : Fin 6) :
    rEntryJ q (-x) a b c d = rEntryJ q x (uIdx a) b (uIdx c) d := by
  have hchk : ∀ a b c d : Fin 6,
      (zSub (zNegX (rPoly a b c d)) (rPoly (uIdx a) b (uIdx c) d)).isEmpty = true := by decide
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [rPoly_correct, rPoly_correct, ← zEval_zNegX]
  exact zEval_eq_of_sub_empty q x (hchk a b c d)

theorem rMat_quasiperiodic_left (γ u : ℂ) :
    rMat γ (u + Real.pi * Complex.I) = (uMat ⊗ₖ 1) * rMat γ u * (uMat ⊗ₖ 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have huZero (s t : Fin 6) (h : t ≠ uIdx s) : uMat s t = 0 ∧ uMat t s = 0 := by
    fin_cases s <;> fin_cases t <;> simp_all [uMat_apply, uIdx]
  rw [kronecker_conj_unique (rMat γ u) (a' := uIdx a) (b' := b) (c' := uIdx c) (d' := d)
    (fun x hx ↦ (huZero a x hx).1) (fun y hy ↦ by simp [hy.symm])
    (fun x hx ↦ (huZero c x hx).2) (fun y hy ↦ by simp [hy])]
  have huL : uMat a (uIdx a) = 1 := by fin_cases a <;> simp [uMat_apply, uIdx]
  have huR : uMat (uIdx c) c = 1 := by fin_cases c <;> simp [uMat_apply, uIdx]
  simp only [huL, huR, Matrix.one_apply_eq, mul_one, one_mul, rMat_apply]
  have hexp1 : Complex.exp (-2 * (u + Real.pi * Complex.I) - 6 * Complex.I * γ) =
      Complex.exp (-2 * u - 6 * Complex.I * γ) := by
    rw [show -2 * (u + Real.pi * Complex.I) - 6 * Complex.I * γ =
      (-2 * u - 6 * Complex.I * γ) + (-(2 * Real.pi * Complex.I)) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  rw [hexp1, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, rEntryJ_neg]

theorem rMat_quasiperiodic_right (γ u : ℂ) :
    rMat γ (u + Real.pi * Complex.I) = (1 ⊗ₖ uMat) * rMat γ u * (1 ⊗ₖ uMat) := by
  have h := congrArg (fun M ↦ (swap21 M)ᵀ) (rMat_quasiperiodic_left γ u)
  simp only [swap21_mul, swap21_kronecker, Matrix.transpose_mul, rMat_pt,
    Matrix.transpose_transpose] at h
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, uMat_transpose] at h
  simpa only [Matrix.mul_assoc] using h

theorem rMat_z2 (γ u : ℂ) : (uMat ⊗ₖ uMat) * rMat γ u * (uMat ⊗ₖ uMat) = rMat γ u := by
  have hlr := (rMat_quasiperiodic_left γ u).symm.trans (rMat_quasiperiodic_right γ u)
  calc (uMat ⊗ₖ uMat) * rMat γ u * (uMat ⊗ₖ uMat)
      = (1 ⊗ₖ uMat) * ((uMat ⊗ₖ 1) * rMat γ u * (uMat ⊗ₖ 1)) * (1 ⊗ₖ uMat) := by
        simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (1 ⊗ₖ uMat) * ((1 ⊗ₖ uMat) * rMat γ u * (1 ⊗ₖ uMat)) * (1 ⊗ₖ uMat) := by rw [hlr]
    _ = _ := by
        simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, uMat_sq,
          Matrix.one_kronecker_one, Matrix.one_mul]
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, uMat_sq,
          Matrix.one_kronecker_one]

private def vShift (a : Fin 6) : ℕ :=
  match a with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 4 | 5 => 6

private theorem rEntryJ_cross (q x : ℂ) (hx : x ≠ 0) (a b c d : Fin 6) :
    q ^ 14 * rEntryJ q x a b c d =
      q ^ (vShift a + vShift (barSpin c)) * x ^ 4 *
        rEntryJ q (q ^ 4 * x⁻¹) (barSpin a) d (barSpin c) b := by
  have hchk : ∀ a b c d : Fin 6,
      (zSub (zMulTerm 14 0 1 (rPoly a b c d))
        (zMulTerm (vShift a + vShift (barB c)) 0 1
          (zRevX4 4 (rPoly (barB a) d (barB c) b)))).isEmpty = true := by decide
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have h1 : 2 * (q ^ 14 * rEntryJ q x a b c d) =
      zEval q x (zMulTerm 14 0 1 (rPoly a b c d)) := by
    rw [zEval_zMulTerm]; simp [← rPoly_correct]; ring
  have h2 : 2 * (q ^ (vShift a + vShift (barSpin c)) * x ^ 4 *
        rEntryJ q (q ^ 4 * x⁻¹) (barSpin a) d (barSpin c) b) =
      zEval q x (zMulTerm (vShift a + vShift (barB c)) 0 1
        (zRevX4 4 (rPoly (barB a) d (barB c) b))) := by
    rw [zEval_zMulTerm, zEval_zRevX4 q x hx 4 _ (rPoly_degX _ _ _ _)]
    simp only [Int.cast_one, one_mul, pow_zero, mul_one, barB_eq, ← rPoly_correct]; ring
  rw [h1, h2]
  exact zEval_eq_of_sub_empty q x (hchk a b c d)

theorem rMat_crossing_t2 (γ u : ℂ) :
    rMat γ u =
      (vMat γ ⊗ₖ 1) * partialTranspose2 (rMat γ (4 * Complex.I * γ - u)) * (vMat γ ⊗ₖ 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [kronecker_conj_unique (partialTranspose2 (rMat γ (4 * Complex.I * γ - u)))
    (a' := barSpin a) (b' := b) (c' := barSpin c) (d' := d)
    (fun x hx ↦ by rw [vMat_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hx)
    (fun y hy ↦ by simp [hy.symm])
    (fun x hx ↦ by
      rw [vMat_apply, ite_eq_right_iff]; exact fun h ↦ absurd (by rw [h, barSpin_barSpin]) hx)
    (fun y hy ↦ by simp [hy])]
  simp only [Matrix.one_apply_eq, mul_one, partialTranspose2_apply, rMat_apply]
  set q := Complex.exp (Complex.I * γ); set x := Complex.exp u
  have hvVal (s : Fin 6) : vMat γ s (barSpin s) =
      Complex.exp (-3 * Complex.I * γ) * q ^ vShift s := by
    rw [vMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; fin_cases s
    · simp [vShift, q]
    all_goals dsimp only [vShift]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; first
      | exact congrArg Complex.exp (by push_cast; ring)
      | exact ((congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_zero).symm
  have hvVal' (s : Fin 6) : vMat γ (barSpin s) s =
      Complex.exp (-3 * Complex.I * γ) * q ^ vShift (barSpin s) := by
    simpa only [barSpin_barSpin] using hvVal (barSpin s)
  have hcrossX : Complex.exp (4 * Complex.I * γ - u) = q ^ 4 * x⁻¹ := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, ← Complex.exp_nat_mul]; congr 2; ring
  have hEntry := congrArg (q⁻¹ ^ 14 * ·) (rEntryJ_cross q x (Complex.exp_ne_zero u) a b c d)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_pow, one_mul] at hEntry
  rw [hvVal a, hvVal' c, hcrossX, hEntry]
  have hpref : Complex.exp (-2 * u - 6 * Complex.I * γ) * (q⁻¹ ^ 14 * x ^ 4) =
      Complex.exp (-3 * Complex.I * γ) * Complex.exp (-3 * Complex.I * γ) *
        Complex.exp (-2 * (4 * Complex.I * γ - u) - 6 * Complex.I * γ) := by
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  rw [pow_add]
  linear_combination (q ^ vShift a * q ^ vShift (barSpin c) *
    rEntryJ q (q ^ 4 * x⁻¹) (barSpin a) d (barSpin c) b) * hpref

theorem rMat_crossing_t1 (γ u : ℂ) :
    rMat γ u = (1 ⊗ₖ (vMat γ)ᵀ) * partialTranspose1 (rMat γ (4 * Complex.I * γ - u)) *
      (1 ⊗ₖ (vMat γ)ᵀ) := by
  have h := congrArg (fun M ↦ (swap21 M)ᵀ) (rMat_crossing_t2 γ u)
  simp only [swap21_mul, swap21_kronecker, Matrix.transpose_mul, rMat_pt,
    Matrix.transpose_transpose] at h
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one] at h
  have hpt : (swap21 (partialTranspose2 (rMat γ (4 * Complex.I * γ - u))))ᵀ =
      partialTranspose1 (rMat γ (4 * Complex.I * γ - u)) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp only [Matrix.transpose_apply, swap21_apply, partialTranspose2_apply,
      partialTranspose1_apply]
    simpa only [swap21_apply, Matrix.transpose_apply] using
      (congrFun (congrFun (rMat_pt γ (4 * Complex.I * γ - u)) (b, c)) (d, a)).symm
  rw [hpt] at h; simpa only [Matrix.mul_assoc] using h

theorem rMat_vProp (γ u : ℂ) :
    (vMat γ ⊗ₖ 1) * rMat γ u * (vMat γ ⊗ₖ 1) =
      (1 ⊗ₖ vMat γ) * swap21 (rMat γ u) * (1 ⊗ₖ vMat γ) := by
  have h2 : (vMat γ ⊗ₖ 1) * rMat γ u * (vMat γ ⊗ₖ 1) =
      partialTranspose2 (rMat γ (4 * Complex.I * γ - u)) := by
    nth_rw 1 [rMat_crossing_t2]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, vMat_sq,
      Matrix.one_kronecker_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, vMat_sq,
      Matrix.one_kronecker_one]
  have h1 : (1 ⊗ₖ (vMat γ)ᵀ) * rMat γ u * (1 ⊗ₖ (vMat γ)ᵀ) =
      partialTranspose1 (rMat γ (4 * Complex.I * γ - u)) := by
    nth_rw 1 [rMat_crossing_t1]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, vMat_transpose_sq,
      Matrix.one_kronecker_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, vMat_transpose_sq,
      Matrix.one_kronecker_one]
  have h1t := congrArg Matrix.transpose h1
  simp only [Matrix.transpose_mul, partialTranspose1_transpose, ← rMat_pt] at h1t
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_transpose] at h1t
  rw [h2, ← h1t, Matrix.mul_assoc]

private def wIdx (a : Fin 6) : Fin 6 :=
  match a with
  | 0 => 4 | 1 => 5 | 2 => 2 | 3 => 3 | 4 => 0 | 5 => 1
private def wSign (a : Fin 6) : ℤ :=
  match a with
  | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1
private def wDegX (a : Fin 6) : ℕ :=
  match a with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2

private theorem rEntryJ_w_symm (q x : ℂ) (a b c d : Fin 6) :
    ((wSign a * wSign b * wSign c * wSign d : ℤ) : ℂ) * x ^ (wDegX a + (2 - wDegX c)) *
      rEntryJ q x (wIdx a) (wIdx b) (wIdx c) (wIdx d) = x ^ 2 * rEntryJ q x a b c d := by
  have hchk : ∀ a b c d : Fin 6,
      (zSub (zMulTerm 0 (wDegX a + (2 - wDegX c)) (wSign a * wSign b * wSign c * wSign d)
          (rPoly (wIdx a) (wIdx b) (wIdx c) (wIdx d)))
        (zMulTerm 0 2 1 (rPoly a b c d))).isEmpty = true := by decide
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have h1 : 2 * (((wSign a * wSign b * wSign c * wSign d : ℤ) : ℂ) *
        x ^ (wDegX a + (2 - wDegX c)) * rEntryJ q x (wIdx a) (wIdx b) (wIdx c) (wIdx d)) =
      zEval q x (zMulTerm 0 (wDegX a + (2 - wDegX c)) (wSign a * wSign b * wSign c * wSign d)
        (rPoly (wIdx a) (wIdx b) (wIdx c) (wIdx d))) := by
    rw [zEval_zMulTerm, pow_zero, mul_one, ← rPoly_correct]; ring
  have h2 : 2 * (x ^ 2 * rEntryJ q x a b c d) = zEval q x (zMulTerm 0 2 1 (rPoly a b c d)) := by
    rw [zEval_zMulTerm]; simp [← rPoly_correct]; ring
  rw [h1, h2]
  exact zEval_eq_of_sub_empty q x (hchk a b c d)

theorem rMat_w_symm (γ u : ℂ) :
    (wMat u ⊗ₖ wMat 0) * rMat γ u * (wMat u ⊗ₖ wMat 0) = rMat γ u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [kronecker_conj_unique (rMat γ u) (a' := wIdx a) (b' := wIdx b) (c' := wIdx c)
    (d' := wIdx d) (fun x hx ↦ by fin_cases a <;> simp_all [wMat_apply, wIdx])
    (fun y hy ↦ by fin_cases b <;> simp_all [wMat_apply, wIdx])
    (fun x hx ↦ by fin_cases c <;> simp_all [wMat_apply, wIdx])
    (fun y hy ↦ by fin_cases d <;> simp_all [wMat_apply, wIdx])]
  simp only [rMat_apply]; set q := Complex.exp (Complex.I * γ); set x := Complex.exp u
  have hwU (s : Fin 6) : x * wMat u s (wIdx s) = (wSign s : ℂ) * x ^ wDegX s := by
    fin_cases s <;> simp [wMat_apply, wIdx, wSign, wDegX, x, Complex.exp_neg] <;> field_simp
  have hwU' (s : Fin 6) : x * wMat u (wIdx s) s = (wSign s : ℂ) * x ^ (2 - wDegX s) := by
    fin_cases s <;> simp [wMat_apply, wIdx, wSign, wDegX, x, Complex.exp_neg] <;> field_simp
  have hw0 (s : Fin 6) : wMat 0 s (wIdx s) = (wSign s : ℂ) := by
    fin_cases s <;> simp [wMat_apply, wIdx, wSign]
  have hw0' (s : Fin 6) : wMat 0 (wIdx s) s = (wSign s : ℂ) := by
    fin_cases s <;> simp [wMat_apply, wIdx, wSign]
  have hEntry : wMat u a (wIdx a) * wMat 0 b (wIdx b) *
      rEntryJ q x (wIdx a) (wIdx b) (wIdx c) (wIdx d) *
      (wMat u (wIdx c) c * wMat 0 (wIdx d) d) = rEntryJ q x a b c d := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero u))
    calc x ^ 2 * (wMat u a (wIdx a) * wMat 0 b (wIdx b) *
          rEntryJ q x (wIdx a) (wIdx b) (wIdx c) (wIdx d) *
          (wMat u (wIdx c) c * wMat 0 (wIdx d) d))
        = (x * wMat u a (wIdx a) * wMat 0 b (wIdx b) * (x * wMat u (wIdx c) c) *
            wMat 0 (wIdx d) d) * rEntryJ q x (wIdx a) (wIdx b) (wIdx c) (wIdx d) := by ring
      _ = ((wSign a * wSign b * wSign c * wSign d : ℤ) : ℂ) * x ^ (wDegX a + (2 - wDegX c)) *
            rEntryJ q x (wIdx a) (wIdx b) (wIdx c) (wIdx d) := by
          rw [hwU a, hw0 b, hwU' c, hw0' d]; push_cast; rw [pow_add]; ring
      _ = x ^ 2 * rEntryJ q x a b c d := rEntryJ_w_symm q x a b c d
  linear_combination Complex.exp (-2 * u - 6 * Complex.I * γ) * hEntry

/-! ### Braiding unitarity -/

private def zp (k : Fin 8) : Fin 6 × Fin 6 :=
  match k with
  | 0 => (0, 5) | 1 => (1, 4) | 2 => (2, 2) | 3 => (2, 3)
  | 4 => (3, 2) | 5 => (3, 3) | 6 => (4, 1) | 7 => (5, 0)
private def swapIdx (k : Fin 8) : Fin 8 :=
  match k with
  | 0 => 7 | 1 => 6 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 1 | 7 => 0
private def zpRHS (i j : Fin 8) : ZPoly2 :=
  if i == j then zMul [(0, 0, 4)] (zMul (zSub [(0, 2, 1)] [(4, 0, 1)])
    (zMul (zSub [(0, 2, 1)] [(8, 0, 1)]) (zMul (zSub [(0, 0, 1)] (zMul [(4, 0, 1)] [(0, 2, 1)]))
      (zSub [(0, 0, 1)] (zMul [(8, 0, 1)] [(0, 2, 1)]))))) else []
private theorem zpPoly_unitarity_check :
    ∀ i j : Fin 8, (zSub (zSum8 fun k ↦
      zMul (rPoly (zp i).1 (zp i).2 (zp k).1 (zp k).2)
        (zRevX4 0 (rPoly (zp (swapIdx k)).1 (zp (swapIdx k)).2
          (zp (swapIdx j)).1 (zp (swapIdx j)).2))) (zpRHS i j)).isEmpty = true := by
  decide
private def zeroPairBool (e f : Fin 6) : Bool :=
  (e == 0 && f == 5) || (e == 1 && f == 4) || (e == 2 && f == 2) || (e == 2 && f == 3) ||
  (e == 3 && f == 2) || (e == 3 && f == 3) || (e == 4 && f == 1) || (e == 5 && f == 0)
private def zpIdx (a b : Fin 6) : Fin 8 :=
  if a == 0 then 0 else if a == 1 then 1 else if a == 2 then (if b == 2 then 2 else 3)
  else if a == 3 then (if b == 2 then 4 else 5) else if a == 4 then 6 else 7
private theorem hWeight_add_eq_zero_iff_bool (e f : Fin 6) :
    (h1Weight e + h1Weight f = 0 ∧ h2Weight e + h2Weight f = 0) ↔ zeroPairBool e f = true := by
  fin_cases e <;> fin_cases f <;> simp [zeroPairBool]

private theorem sum_zeroWeight {M : Type*} [AddCommMonoid M] (g : Fin 6 → Fin 6 → M)
    (hg : ∀ e f : Fin 6, ¬(h1Weight e + h1Weight f = 0 ∧ h2Weight e + h2Weight f = 0) →
      g e f = 0) : ∑ e : Fin 6, ∑ f : Fin 6, g e f = ∑ k : Fin 8, g (zp k).1 (zp k).2 := by
  have hS : (Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p ↦ zeroPairBool p.1 p.2) =
      Finset.image zp Finset.univ := by decide
  have hzpInj : ∀ k1 k2 : Fin 8, zp k1 = zp k2 → k1 = k2 := by decide
  rw [← Fintype.sum_prod_type (fun p : Fin 6 × Fin 6 ↦ g p.1 p.2),
    ← Finset.sum_filter_of_ne (p := fun p ↦ zeroPairBool p.1 p.2) fun p _ h0 ↦
      by_contra fun hp ↦ h0 (hg p.1 p.2 fun h ↦ hp ((hWeight_add_eq_zero_iff_bool p.1 p.2).mp h)),
    hS]; exact Finset.sum_image fun _ _ _ _ h ↦ hzpInj _ _ h

private theorem sum_fin6_two {M : Type*} [AddCommMonoid M] (a b : Fin 6) (hab : a ≠ b)
    (g : Fin 6 → Fin 6 → M) (hg : ∀ e f, ¬(e = a ∧ f = b) → ¬(e = b ∧ f = a) → g e f = 0) :
    ∑ e : Fin 6, ∑ f : Fin 6, g e f = g a b + g b a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_single b (fun f _ hf ↦ hg a f (fun ⟨_, h⟩ ↦ hf h) (fun ⟨h, _⟩ ↦ hab h))
      (by simp),
    Finset.sum_eq_single a (fun f _ hf ↦ hg b f (fun ⟨h, _⟩ ↦ hab h.symm) (fun ⟨_, h⟩ ↦ hf h))
      (by simp), Finset.sum_eq_zero, add_zero]
  intro e he; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
  exact Finset.sum_eq_zero fun f _ ↦ hg e f (fun ⟨h, _⟩ ↦ he.2 h) (fun ⟨h, _⟩ ↦ he.1 h)

private theorem sum_fin6_three {M : Type*} [AddCommMonoid M]
    (e1 e2 e3 f1 f2 f3 : Fin 6) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (g : Fin 6 → Fin 6 → M)
    (hsupp : ∀ e f, (e = e1 ∧ f = f1) ∨ (e = e2 ∧ f = f2) ∨ (e = e3 ∧ f = f3) ∨ g e f = 0) :
    ∑ e : Fin 6, ∑ f : Fin 6, g e f = g e1 f1 + g e2 f2 + g e3 f3 := by
  have row (i j : Fin 6) (hi : ∀ f, f ≠ j → g i f = 0) : ∑ f : Fin 6, g i f = g i j :=
    Finset.sum_eq_single j (fun f _ hf ↦ hi f hf) (by simp)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ e2⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr
      ⟨h13.symm, Finset.mem_univ e3⟩⟩),
    row e1 f1 (fun f _ ↦ by rcases hsupp e1 f with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h <;> simp_all),
    row e2 f2 (fun f _ ↦ by rcases hsupp e2 f with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | h <;> simp_all),
    row e3 f3 (fun f _ ↦ by rcases hsupp e3 f with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | h <;> simp_all),
    Finset.sum_eq_zero, add_zero, add_assoc]
  intro e he'; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he'
  exact Finset.sum_eq_zero fun f _ ↦ by
    rcases hsupp e f with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | h <;> simp_all

private theorem rEntryJ_diag_ne (q x : ℂ) {a b : Fin 6} (hab : a ≠ b) (hbar : b ≠ barSpin a) :
    rEntryJ q x a b a b = q ^ 2 * (x ^ 2 - 1) * (x ^ 2 - q ^ 8) := by
  rw [rEntryJ_diag]; simp [hab, hbar]

private theorem rEntryJ_unitarity_leftMid (q x : ℂ) (hx : x ≠ 0) {a b c d : Fin 6}
    (ha : isMidSpin a = false) (hb : isMidSpin b = true) (hsw : SameWeight a b c d) :
    ∑ e : Fin 6, ∑ f : Fin 6, rEntryJ q x a b e f * rEntryJ q x⁻¹ f e d c =
      if a = c ∧ b = d then
        (x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8) * (x⁻¹ ^ 2 - q ^ 4) * (x⁻¹ ^ 2 - q ^ 8) else 0 := by
  have hne1 : a ≠ b := fun h ↦ by rw [h, hb] at ha; cases ha
  have hne2 : a ≠ barSpin b := fun h ↦ by rw [h, isMidSpin_barSpin, hb] at ha; cases ha
  have hne3 : b ≠ barSpin b := (barSpin_ne_self b).symm
  rw [sum_fin6_three a b (barSpin b) b a a hne1 hne2 hne3 _ fun e f ↦ by
    by_cases he : SameWeight a b e f
    · rcases sameWeight_oneMid ha hb he with ⟨_, _, heq⟩ | ⟨he', _, hfq⟩
      · rw [heq]; by_cases hfb : f = b
        · exact Or.inl ⟨rfl, hfb⟩
        · exact Or.inr <| Or.inr <| Or.inr <| by
            rw [rEntryJ_leftMid_zero q x ha hb ha fun ⟨_, h⟩ ↦ hfb h.symm, zero_mul]
      · rw [hfq]; rcases isMidSpin_eq_or_barSpin hb he' with heq | heq <;> rw [heq] <;>
          [exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    · exact Or.inr <| Or.inr <| Or.inr <| by
        rw [rEntryJ_weight_conserved _ _ _ _ _ _ he, zero_mul]]
  have hbb : isMidSpin (barSpin b) = true := by rw [isMidSpin_barSpin, hb]
  have hne4 : b ≠ barSpin a := fun h ↦ hne2 (by rw [h, barSpin_barSpin])
  have hne5 : barSpin b ≠ barSpin a := fun h ↦ hne1 (barSpin_inj.mp h).symm
  have h12 := rEntryJ_diag_ne q x hne1 hne4; have hlt_iff := (isMidSpin_lt_barSpin_iff ha hb).1
  have hgt : ¬(a < b) → b < a := (lt_or_gt_of_ne hne1).resolve_left
  rcases sameWeight_oneMid ha hb hsw with ⟨_, hd, hca⟩ | ⟨hc, _, hda⟩
  · rw [hca]; rcases isMidSpin_eq_or_barSpin hb hd with hd_eq | hd_eq <;> rw [hd_eq]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, h12,
        rEntryJ_leftMid_active q x ha hb hb, rEntryJ_leftMid_active q x ha hb hbb,
        rEntryJ_diag_ne q x⁻¹ hne1.symm hne2, rEntryJ_leftMid_active q x⁻¹ ha hb hb,
        rEntryJ_leftMid_active q x⁻¹ ha hbb hb]
      simp only [barSpin_ne_self, (barSpin_ne_self b).symm, ↓reduceIte]
      by_cases hlt : a < b <;> simp [hlt, ← hlt_iff] <;> field_simp <;> ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne3, h12, rEntryJ_leftMid_active q x ha hb hb,
        rEntryJ_leftMid_active q x ha hb hbb, rEntryJ_rightMid_zero q x⁻¹ hb ha ha fun ⟨h, _⟩ ↦
          hne3 h, rEntryJ_leftMid_active q x⁻¹ ha hb hbb, rEntryJ_leftMid_active q x⁻¹ ha hbb hbb]
      simp only [barSpin_ne_self, mul_zero, zero_add, ↓reduceIte]
      by_cases hlt : a < b <;> simp [hlt, ← hlt_iff] <;> field_simp <;> ring
  · rw [hda]; rcases isMidSpin_eq_or_barSpin hb hc with hc_eq | hc_eq <;> rw [hc_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne1, h12, rEntryJ_leftMid_active q x ha hb hb,
        rEntryJ_leftMid_active q x ha hb hbb, rEntryJ_rightMid_active q x⁻¹ hb ha hb,
        rEntryJ_diag_ne q x⁻¹ hne1 hne4, rEntryJ_leftMid_zero q x⁻¹ ha hbb ha fun ⟨_, h⟩ ↦
          hne3.symm h]
      simp only [barSpin_ne_self, mul_zero, add_zero, ↓reduceIte]
      by_cases hlt : a < b <;> simp [hlt, lt_asymm, hgt] <;> field_simp <;> ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne2, h12, rEntryJ_leftMid_active q x ha hb hb,
        rEntryJ_leftMid_active q x ha hb hbb, rEntryJ_rightMid_active q x⁻¹ hb ha hbb,
        rEntryJ_leftMid_zero q x⁻¹ ha hb ha fun ⟨_, h⟩ ↦ hne3 h, rEntryJ_diag_ne q x⁻¹ hne2 hne5]
      simp only [barSpin_ne_self, mul_zero, add_zero, ↓reduceIte]
      by_cases hlt : a < b <;> simp [hlt, lt_asymm, hgt] <;> field_simp <;> ring

private theorem rEntryJ_unitarity_core (q x : ℂ) (hx : x ≠ 0) {a b c d : Fin 6}
    (hnb : ¬(isMidSpin a = true ∧ isMidSpin b = false)) :
    ∑ e : Fin 6, ∑ f : Fin 6, rEntryJ q x a b e f * rEntryJ q x⁻¹ f e d c =
      if a = c ∧ b = d then
        (x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8) * (x⁻¹ ^ 2 - q ^ 4) * (x⁻¹ ^ 2 - q ^ 8) else 0 := by
  by_cases hsw : SameWeight a b c d; swap
  · rw [Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun f _ ↦ by
      by_cases h1 : SameWeight a b e f
      · rw [rEntryJ_weight_conserved q x⁻¹ f e d c fun h ↦ hsw
          ⟨by linear_combination h1.1 + h.1, by linear_combination h1.2 + h.2⟩, mul_zero]
      · rw [rEntryJ_weight_conserved q x a b e f h1, zero_mul]]
    split_ifs with h; · rcases h with ⟨rfl, rfl⟩; exact absurd ⟨rfl, rfl⟩ hsw
    · rfl
  by_cases hz : h1Weight a + h1Weight b = 0 ∧ h2Weight a + h2Weight b = 0
  · have hzcd : h1Weight c + h1Weight d = 0 ∧ h2Weight c + h2Weight d = 0 :=
      ⟨hsw.1.symm.trans hz.1, hsw.2.symm.trans hz.2⟩
    have hzpIdx : ∀ u v : Fin 6, zeroPairBool u v = true → zp (zpIdx u v) = (u, v) := by decide
    obtain ⟨i, hi⟩ : ∃ i, (a, b) = zp i :=
      ⟨zpIdx a b, (hzpIdx a b ((hWeight_add_eq_zero_iff_bool a b).mp hz)).symm⟩
    obtain ⟨j, hj⟩ : ∃ j, (c, d) = zp j :=
      ⟨zpIdx c d, (hzpIdx c d ((hWeight_add_eq_zero_iff_bool c d).mp hzcd)).symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hj
    rw [sum_zeroWeight _ fun e f hnef ↦ by rw [rEntryJ_weight_conserved q x (zp i).1 (zp i).2 e f
      fun h ↦ hnef ⟨h.1.symm.trans hz.1, h.2.symm.trans hz.2⟩, zero_mul]]
    have hswp : ∀ k : Fin 8, (zp k).2 = (zp (swapIdx k)).1 ∧
        (zp k).1 = (zp (swapIdx k)).2 := by decide
    have hzpInj : ∀ k1 k2 : Fin 8, zp k1 = zp k2 → k1 = k2 := by decide
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 4 hx))
    have hlhs : 4 * x ^ 4 * ∑ k : Fin 8, rEntryJ q x (zp i).1 (zp i).2 (zp k).1 (zp k).2 *
          rEntryJ q x⁻¹ (zp k).2 (zp k).1 (zp j).2 (zp j).1 =
        zEval q x (zSum8 fun k ↦ zMul (rPoly (zp i).1 (zp i).2 (zp k).1 (zp k).2)
          (zRevX4 0 (rPoly (zp (swapIdx k)).1 (zp (swapIdx k)).2
            (zp (swapIdx j)).1 (zp (swapIdx j)).2))) := by
      rw [zEval_zSum8, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zEval_zMul, zEval_zRevX4 q x hx 0 _ (rPoly_degX _ _ _ _), pow_zero, one_mul,
        ← rPoly_correct, (hswp k).1, (hswp k).2, (hswp j).1, (hswp j).2, ← rPoly_correct]; ring
    have hrhs : 4 * x ^ 4 * (if (zp i).1 = (zp j).1 ∧ (zp i).2 = (zp j).2 then
          (x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8) * (x⁻¹ ^ 2 - q ^ 4) * (x⁻¹ ^ 2 - q ^ 8) else 0) =
        zEval q x (zpRHS i j) := by
      have heq : ((zp i).1 = (zp j).1 ∧ (zp i).2 = (zp j).2) ↔ i = j :=
        ⟨fun ⟨h1, h2⟩ ↦ hzpInj i j (Prod.ext h1 h2), fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
      simp only [heq]; by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, zpRHS, beq_self_eq_true, zEval_zMul, zEval_zSub, zEval]
        have hinv (n : ℕ) : x ^ 2 * (x⁻¹ ^ 2 - q ^ n) = 1 - q ^ n * x ^ 2 := by
          rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hx, one_pow]; ring
        linear_combination 4 * (x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8) * x ^ 2 *
          (x⁻¹ ^ 2 - q ^ 8) * hinv 4 +
          4 * (x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8) * (1 - q ^ 4 * x ^ 2) * hinv 8
      · simp only [hij, ↓reduceIte, mul_zero, zpRHS, beq_false_of_ne hij, Bool.false_eq_true,
          zEval]
    exact hlhs.trans ((zEval_eq_of_sub_empty q x (zpPoly_unitarity_check i j)).trans hrhs.symm)
  · cases ha : isMidSpin a <;> cases hb : isMidSpin b
    · have hbar : b ≠ barSpin a := fun h ↦ by rw [h] at hz; exact hz (hWeight_add_barSpin a)
      have hbar' : a ≠ barSpin b := fun h ↦ hbar (by rw [h, barSpin_barSpin])
      by_cases hab : a = b
      · subst hab; have hcd : c = a ∧ d = a := by
          rcases sameWeight_twoNonMid ha ha hbar hsw with h | h <;> exact h
        rw [hcd.1, hcd.2, Finset.sum_eq_single a (fun e _ he ↦ Finset.sum_eq_zero fun f _ ↦ by
            rw [rEntryJ_weight_conserved q x a a e f fun h ↦ by
              rcases sameWeight_twoNonMid ha ha hbar h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact he h1,
              zero_mul]) (by simp),
          Finset.sum_eq_single a (fun f _ hf ↦ by
            rw [rEntryJ_weight_conserved q x a a a f fun h ↦ by
              rcases sameWeight_twoNonMid ha ha hbar h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hf h2,
              zero_mul]) (by simp)]
        simp only [and_self, ↓reduceIte, rEntryJ_diag, ha, Bool.not_false]; ring
      · rw [sum_fin6_two a b hab _ fun e f h1 h2 ↦ by
          rw [rEntryJ_weight_conserved q x a b e f fun h ↦ by
            rcases sameWeight_twoNonMid ha hb hbar h with h' | h' <;> [exact h1 h'; exact h2 h'],
            zero_mul]]
        rcases sameWeight_twoNonMid ha hb hbar hsw with ⟨hca, hdb⟩ | ⟨hcb, hda⟩
        · rw [hca, hdb, rEntryJ_diag_ne q x hab hbar, rEntryJ_diag_ne q x⁻¹ (Ne.symm hab) hbar',
            rEntryJ_swap_active q x ha hb hbar hab, rEntryJ_swap_active q x⁻¹ ha hb hbar hab]
          simp only [and_self, ↓reduceIte]
          by_cases hlt : a < b <;> simp [hlt] <;> field_simp <;> ring
        · rw [hcb, hda, rEntryJ_diag_ne q x hab hbar, rEntryJ_diag_ne q x⁻¹ hab hbar,
            rEntryJ_swap_active q x ha hb hbar hab,
            rEntryJ_swap_active q x⁻¹ hb ha hbar' (Ne.symm hab)]
          simp only [hab, Ne.symm hab, false_and, ↓reduceIte]; by_cases hlt : a < b
          · simp [hlt, lt_asymm hlt]; field_simp; ring
          · simp [hlt, (lt_or_gt_of_ne hab).resolve_left hlt]; field_simp; ring
    · exact rEntryJ_unitarity_leftMid q x hx ha hb hsw
    · exact absurd ⟨ha, hb⟩ hnb
    · exact absurd (hWeight_add_midSpin ha hb) hz

theorem rMat_unitarity (γ u : ℂ) :
    rMat γ u * swap21 (rMat γ (-u)) =
      (xi γ u * xi γ (-u)) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) := by
  have hCore (a b c d : Fin 6) (hnb : ¬(isMidSpin a = true ∧ isMidSpin b = false)) :
      (rMat γ u * swap21 (rMat γ (-u))) (a, b) (c, d) =
        if a = c ∧ b = d then xi γ u * xi γ (-u) else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, swap21_apply, rMat_apply]
    set q := Complex.exp (Complex.I * γ); set x := Complex.exp u
    have hsum : ∑ e : Fin 6, ∑ f : Fin 6,
          (Complex.exp (-2 * u - 6 * Complex.I * γ) * rEntryJ q x a b e f) *
            (Complex.exp (-2 * (-u) - 6 * Complex.I * γ) * rEntryJ q (Complex.exp (-u)) f e d c) =
        Complex.exp (-12 * Complex.I * γ) *
          ∑ e : Fin 6, ∑ f : Fin 6, rEntryJ q x a b e f * rEntryJ q x⁻¹ f e d c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Complex.exp_neg]
      linear_combination rEntryJ q x a b e f * rEntryJ q x⁻¹ f e d c *
        (by rw [← Complex.exp_add]; congr 1; ring : Complex.exp (-2 * u - 6 * Complex.I * γ) *
          Complex.exp (-2 * (-u) - 6 * Complex.I * γ) = Complex.exp (-12 * Complex.I * γ))
    rw [hsum, rEntryJ_unitarity_core q x (Complex.exp_ne_zero u) hnb]
    have hxi : xi γ u * xi γ (-u) = Complex.exp (-12 * Complex.I * γ) *
        ((x ^ 2 - q ^ 4) * (x ^ 2 - q ^ 8) * (x⁻¹ ^ 2 - q ^ 4) * (x⁻¹ ^ 2 - q ^ 8)) := by
      have hq : q ≠ 0 := Complex.exp_ne_zero _; have hx : x ≠ 0 := Complex.exp_ne_zero _
      have hp (k : ℕ) : Complex.exp ((k : ℂ) * (Complex.I * γ)) = q ^ k := Complex.exp_nat_mul _ k
      have h12 : Complex.exp (-12 * Complex.I * γ) = (q ^ 12)⁻¹ := by
        rw [show -12 * Complex.I * γ = -(((12 : ℕ) : ℂ) * (Complex.I * γ)) by push_cast; ring,
          Complex.exp_neg, hp 12]
      simp only [xi_def, Complex.sinh, Complex.exp_neg, Complex.exp_add,
        show 2 * Complex.I * γ = ((2 : ℕ) : ℂ) * (Complex.I * γ) by push_cast; ring, hp 2,
        show 4 * Complex.I * γ = ((4 : ℕ) : ℂ) * (Complex.I * γ) by push_cast; ring, hp 4, h12]
      field_simp; ring
    rw [hxi]; split_ifs <;> ring
  have hSwapV (w : ℂ) :
      swap21 (rMat γ w) = (vMat γ ⊗ₖ vMat γ) * rMat γ w * (vMat γ ⊗ₖ vMat γ) := by
    have h := congrArg (fun M ↦ (1 ⊗ₖ vMat γ) * M * (1 ⊗ₖ vMat γ)) (rMat_vProp γ w)
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      vMat_sq] at h
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      vMat_sq, Matrix.one_kronecker_one] at h
    simpa only [← Matrix.mul_assoc] using h.symm
  have hConj : rMat γ u * swap21 (rMat γ (-u)) =
      (vMat γ ⊗ₖ vMat γ) * swap21 (rMat γ u * swap21 (rMat γ (-u))) * (vMat γ ⊗ₖ vMat γ) := by
    have hu := congrArg swap21 (hSwapV u)
    simp only [swap21_mul, swap21_swap21, swap21_kronecker] at hu; nth_rw 1 [hu, hSwapV (-u)]
    calc ((vMat γ ⊗ₖ vMat γ) * swap21 (rMat γ u) * (vMat γ ⊗ₖ vMat γ)) *
          ((vMat γ ⊗ₖ vMat γ) * rMat γ (-u) * (vMat γ ⊗ₖ vMat γ))
        = (vMat γ ⊗ₖ vMat γ) * (swap21 (rMat γ u) * ((vMat γ ⊗ₖ vMat γ) * (vMat γ ⊗ₖ vMat γ)) *
            rMat γ (-u)) * (vMat γ ⊗ₖ vMat γ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, vMat_sq, Matrix.one_kronecker_one, Matrix.mul_one,
            swap21_mul, swap21_swap21]
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases hmid : isMidSpin a = true ∧ isMidSpin b = false
  · have hV0 (s x : Fin 6) (h : x ≠ barSpin s) : vMat γ s x = 0 := by
      rw [vMat_apply, ite_eq_right_iff]; exact fun e ↦ absurd e h
    have hV0' (s x : Fin 6) (h : x ≠ barSpin s) : vMat γ x s = 0 := by
      rw [vMat_apply, ite_eq_right_iff]; exact fun e ↦ absurd (by rw [e, barSpin_barSpin]) h
    rw [hConj, kronecker_conj_unique (swap21 (rMat γ u * swap21 (rMat γ (-u))))
      (a' := barSpin a) (b' := barSpin b) (c' := barSpin c) (d' := barSpin d)
      (hV0 a) (hV0 b) (hV0' c) (hV0' d), swap21_apply, hCore (barSpin b) (barSpin a) (barSpin d)
        (barSpin c) (by simp [isMidSpin_barSpin, hmid.2])]
    have hvSq (s : Fin 6) : vMat γ s (barSpin s) * vMat γ (barSpin s) s = 1 := by
      fin_cases s <;> simp [vMat_apply, ← Complex.exp_add]
    by_cases hbd : a = c ∧ b = d
    · rcases hbd with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      linear_combination (vMat γ b (barSpin b) * vMat γ (barSpin b) b * (xi γ u * xi γ (-u))) *
        hvSq a + (xi γ u * xi γ (-u)) * hvSq b
    · have hbd' : ¬(barSpin b = barSpin d ∧ barSpin a = barSpin c) := fun ⟨h1, h2⟩ ↦ hbd
        ⟨barSpin_inj.mp h2, barSpin_inj.mp h1⟩
      simp [hbd, hbd']
  · rw [hCore a b c d hmid]; split_ifs <;> ring

/-! ### Large-spectral-parameter asymptotics -/

private noncomputable def rTopCoeff (q : ℂ) (a b c d : Fin 6) : ℂ :=
  if a = c ∧ b = d then
    if a = b ∧ !isMidSpin a then 1 else if b = barSpin a ∧ !isMidSpin a then q ^ 4 else q ^ 2
  else 0

private def rTopPoly2 (a b c d : Fin 6) : ZPoly2 :=
  if a == c && b == d then
    if a == b && !midB a then [(0, 0, 2)]
    else if b == barB a && !midB a then [(4, 0, 2)] else [(2, 0, 2)]
  else []

private theorem rEntryJ_poly4 (q : ℂ) (a b c d : Fin 6) :
    ∃ k₄ k₃ k₂ k₁ k₀ : ℂ, (a ≤ c → k₄ = rTopCoeff q a b c d) ∧
      ∀ x : ℂ, rEntryJ q x a b c d = k₄ * x ^ 4 + k₃ * x ^ 3 + k₂ * x ^ 2 + k₁ * x + k₀ := by
  have hchk : ∀ a b c d : Fin 6, a ≤ c →
      (zSub (zSlice 4 (rPoly a b c d)) (rTopPoly2 a b c d)).isEmpty = true := by decide
  refine ⟨(1 / 2 : ℂ) * zCoeffX 4 q (rPoly a b c d), (1 / 2 : ℂ) * zCoeffX 3 q (rPoly a b c d),
    (1 / 2 : ℂ) * zCoeffX 2 q (rPoly a b c d), (1 / 2 : ℂ) * zCoeffX 1 q (rPoly a b c d),
    (1 / 2 : ℂ) * zCoeffX 0 q (rPoly a b c d), fun hac ↦ ?_, fun x ↦ ?_⟩
  · apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [← mul_assoc, mul_one_div_cancel (two_ne_zero : (2 : ℂ) ≠ 0), one_mul]
    change zEval q 1 (zSlice 4 (rPoly a b c d)) = 2 * rTopCoeff q a b c d
    rw [zEval_eq_of_sub_empty q 1 (hchk a b c d hac)]
    simp only [rTopPoly2, rTopCoeff, ← midB_eq, ← barB_eq]
    by_cases h1 : a = c ∧ b = d
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases h2 : a = b
      · subst h2; cases isMidSpin a <;> simp [zEval]
      · by_cases h3 : b = barSpin a
        · subst h3; cases isMidSpin a
          · simp [(barSpin_ne_self a).symm, zEval]
          · simp [zEval]
        · cases isMidSpin a
          · simp [h2, h3, zEval]
          · simp [zEval]
    · simp [h1, zEval]
  · apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [rPoly_correct, zEval_poly4 q x _ (rPoly_degX a b c d)]; ring

private theorem rMat_scaled_eq_poly (γ : ℂ) (a b c d : Fin 6) :
    ∃ k₄ k₃ k₂ k₁ k₀ : ℂ, (a ≤ c → k₄ = rTopCoeff (Complex.exp (Complex.I * γ)) a b c d) ∧
      ∀ u : ℂ, Complex.exp (-2 * u + 4 * Complex.I * γ) * rMat γ u (a, b) (c, d) =
        Complex.exp (-2 * Complex.I * γ) * (k₄ + k₃ * Complex.exp (-u) +
          k₂ * Complex.exp (-u) ^ 2 + k₁ * Complex.exp (-u) ^ 3 + k₀ * Complex.exp (-u) ^ 4) := by
  obtain ⟨k₄, k₃, k₂, k₁, k₀, hk₄, hp⟩ := rEntryJ_poly4 (Complex.exp (Complex.I * γ)) a b c d
  refine ⟨k₄, k₃, k₂, k₁, k₀, hk₄, fun u ↦ ?_⟩; rw [rMat_apply, hp]
  have h4 : Complex.exp (-2 * u + 4 * Complex.I * γ) * Complex.exp (-2 * u - 6 * Complex.I * γ) =
      Complex.exp (-2 * Complex.I * γ) * Complex.exp (-u) ^ 4 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : Complex.exp (-u) * Complex.exp u = 1 := by rw [← Complex.exp_add]; simp
  rw [← mul_assoc, h4, mul_assoc]; congr 1
  linear_combination k₄ * congrArg (· ^ 4) h1 + k₃ * Complex.exp (-u) * congrArg (· ^ 3) h1 +
    k₂ * Complex.exp (-u) ^ 2 * congrArg (· ^ 2) h1 + k₁ * Complex.exp (-u) ^ 3 * h1

private theorem rMat_scaled_tendsto_of_le (γ : ℂ) {a b c d : Fin 6} (hac : a ≤ c) :
    Filter.Tendsto
      (fun u : ℂ ↦ Complex.exp (-2 * u + 4 * Complex.I * γ) * rMat γ u (a, b) (c, d))
      (Filter.comap Complex.re Filter.atTop)
      (𝓝 (Complex.exp (-2 * Complex.I * γ) *
        rTopCoeff (Complex.exp (Complex.I * γ)) a b c d)) := by
  obtain ⟨k₄, k₃, k₂, k₁, k₀, hk₄, heq⟩ := rMat_scaled_eq_poly γ a b c d; simp_rw [heq, hk₄ hac]
  have hz : Filter.Tendsto (fun u : ℂ ↦ Complex.exp (-u))
      (Filter.comap Complex.re Filter.atTop) (𝓝 0) :=
    Complex.tendsto_exp_nhds_zero_iff.mpr
      (Filter.tendsto_neg_atBot_iff.mpr (Filter.tendsto_comap (f := Complex.re)))
  simpa using tendsto_const_nhds.mul ((((tendsto_const_nhds.add (tendsto_const_nhds.mul hz)).add
    (tendsto_const_nhds.mul (hz.pow 2))).add (tendsto_const_nhds.mul (hz.pow 3))).add
    (tendsto_const_nhds.mul (hz.pow 4)))

theorem rMat_scaled_diag_tendsto (γ : ℂ) (a b d : Fin 6) :
    Filter.Tendsto
      (fun u : ℂ ↦ Complex.exp (-2 * u + 4 * Complex.I * γ) * rMat γ u (a, b) (a, d))
      (Filter.comap Complex.re Filter.atTop)
      (𝓝 (if b = d then
        Complex.exp (if a = 0 then -2 * Complex.I * γ * h1Weight b
          else if a = 1 then -2 * Complex.I * γ * h2Weight b
          else if a = 4 then 2 * Complex.I * γ * h2Weight b
          else if a = 5 then 2 * Complex.I * γ * h1Weight b else 0)
      else 0)) := by
  convert rMat_scaled_tendsto_of_le γ (a := a) (b := b) (c := a) (d := d) le_rfl using 2
  by_cases hbd : b = d
  · subst hbd
    have hw : (if a = 0 then -2 * h1Weight b else if a = 1 then -2 * h2Weight b
        else if a = 4 then 2 * h2Weight b else if a = 5 then 2 * h1Weight b else 0) =
        if a = b ∧ !isMidSpin a then -2 else if b = barSpin a ∧ !isMidSpin a then 2 else 0 := by
      fin_cases a <;> fin_cases b <;> simp
    have hExp : (if a = 0 then -2 * Complex.I * γ * h1Weight b
        else if a = 1 then -2 * Complex.I * γ * h2Weight b
        else if a = 4 then 2 * Complex.I * γ * h2Weight b
        else if a = 5 then 2 * Complex.I * γ * h1Weight b else 0) =
        (if a = b ∧ !isMidSpin a then -2 else if b = barSpin a ∧ !isMidSpin a then 2 else 0) *
          (Complex.I * γ) := by rw [← hw]; split_ifs <;> ring
    have he (n : ℕ) : Complex.exp (-2 * Complex.I * γ) * (Complex.exp (Complex.I * γ)) ^ n =
        Complex.exp (((n : ℂ) - 2) * Complex.I * γ) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    simp only [rTopCoeff, and_self, ↓reduceIte, hExp]; by_cases h1 : a = b ∧ !isMidSpin a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        mul_one]; congr 1; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : b = barSpin a ∧ !isMidSpin a
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          he 4]; congr 1; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          he 2]; congr 1; ring
  · simp [rTopCoeff, hbd]

theorem rMat_scaled_upper_tendsto (γ : ℂ) {a b c d : Fin 6} (hac : a < c) :
    Filter.Tendsto
      (fun u : ℂ ↦ Complex.exp (-2 * u + 4 * Complex.I * γ) * rMat γ u (a, b) (c, d))
      (Filter.comap Complex.re Filter.atTop) (𝓝 0) := by
  simpa [rTopCoeff, ne_of_lt hac] using rMat_scaled_tendsto_of_le γ (b := b) (d := d) hac.le

theorem rMat_scaled_lower_bounded (γ : ℂ) :
    ∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → ∀ a b c d : Fin 6,
      ‖Complex.exp (-2 * u + 4 * Complex.I * γ) * rMat γ u (a, b) (c, d)‖ ≤ C := by
  have hEntry : ∀ p : (Fin 6 × Fin 6) × (Fin 6 × Fin 6), ∃ B : ℝ, ∀ u : ℂ, 0 ≤ u.re →
      ‖Complex.exp (-2 * u + 4 * Complex.I * γ) * rMat γ u p.1 p.2‖ ≤ B := fun p ↦ by
    obtain ⟨k₄, k₃, k₂, k₁, k₀, _, heq⟩ := rMat_scaled_eq_poly γ p.1.1 p.1.2 p.2.1 p.2.2
    refine ⟨‖Complex.exp (-2 * Complex.I * γ)‖ * (‖k₄‖ + ‖k₃‖ + ‖k₂‖ + ‖k₁‖ + ‖k₀‖),
      fun u hu ↦ ?_⟩
    rw [heq u, norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hm (c : ℂ) (n : ℕ) : ‖c * Complex.exp (-u) ^ n‖ ≤ ‖c‖ := by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀
        (norm_nonneg _) (by rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith))
    have hl (x y : ℂ) (a b : ℝ) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x + y‖ ≤ a + b :=
      (norm_add_le x y).trans (add_le_add hx hy)
    exact hl _ _ _ _ (hl _ _ _ _ (hl _ _ _ _ (hl _ _ _ _ le_rfl (by simpa using hm k₃ 1))
      (hm k₂ 2)) (hm k₁ 3)) (hm k₀ 4)
  let B : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) → ℝ := fun p ↦ Classical.choose (hEntry p)
  exact ⟨Finset.univ.sup' Finset.univ_nonempty B, fun u hu a b c d ↦
    (Classical.choose_spec (hEntry ((a, b), (c, d))) u hu).trans
      (Finset.le_sup' B (Finset.mem_univ ((a, b), (c, d))))⟩

end Papers.arxiv_2307_11511
