module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2306_07877.RationalModel
public import TauCeti.Analysis.Complex.ImplicitFunction
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Perron–Frobenius Theorem and Analytic Perturbation of the Dominant Eigenbranch

This module formalizes Section 4 (`\label{sec:primitive}`, Theorem 1 / `\label{teo:pf}` and
equations `\label{funzipsilon}`–`\label{quasipreale}`) of Massimiliano Goldwurm and Marco
Vignati, *Large deviation properties for pattern statistics in primitive rational models*
(`arXiv:2306.07877`):

1. **Theorem 1 (`\label{teo:pf}`, `perronFrobenius_of_isPrimitive`)**:
   for any primitive nonnegative matrix `T ∈ ℝ₊^{m × m}` (`m ≥ 1`), there exists `λ > 0`
   (`T.perronRoot`) such that:
   - **(i)** every eigenvalue `μ ≠ λ` of `T` satisfies `‖μ‖ < λ`;
   - **(ii)** `λ` admits strictly positive left and right eigenvectors `v` and `u` with
     `v ⬝ᵥ u = 1`;
   - **(iii)** `λ` is a simple root of the characteristic polynomial of `T`, and the left and
     right eigenspaces are one-dimensional (`v` and `u` unique up to scalar multiples);
   - **(iv)** if `A ∈ ℝ₊^{m × m}` satisfies `0 ≤ A ≤ T` entrywise and `α` is a complex eigenvalue
     of `A`, then `‖α‖ ≤ λ`, and `‖α‖ = λ` implies `A = T` (`norm_le_perronRoot_of_nonneg_le`,
     `eq_of_nonneg_le_of_norm_eigenvalue_eq`, `perronRoot_lt_of_le_ne`).
2. **Real and complex analytic Perron eigenbranch `y(z)`**:
   for a rational linear representation `R` with `R.totalMatrix` primitive:
   - `R.realWeightedMatrix t = e^t A + B` is primitive for every `t ∈ ℝ`;
   - `R.perronEig t := (R.realWeightedMatrix t).perronRoot` is strictly positive, real-analytic
     (`analyticAt_perronEig`), strictly increasing (`strictMono_perronEig`), and extends
     locally around any `t₀ ∈ ℝ` to a holomorphic eigenbranch `(y, u, v)` of `A e^z + B`
     satisfying `det (y(z) I - (A e^z + B)) = 0`, `y(t) = R.perronEig t` for real `t` near `t₀`,
     and uniform exponential spectral convergence `‖(y(z)⁻¹ • M(z))^n - u(z) v(z)'‖ ≤ C ε^n` on
     a complex neighborhood of `t₀` (`exists_holomorphic_perron_branch`).
3. **Exact first-derivative formula (`deriv_perronEig_eq`)**:
   for any normalized right/left Perron eigenvectors `u, v` of `A e^t + B`,
   `deriv R.perronEig t = v ⬝ᵥ ((e^t • A) *ᵥ u)`.

## Main declarations

* `perronFrobenius_of_isPrimitive`, `norm_le_perronRoot_of_nonneg_le`,
  `eq_of_nonneg_le_of_norm_eigenvalue_eq`, `perronRoot_lt_of_le_ne`
* `RationalLinearRep.isPrimitive_realWeightedMatrix`,
  `RationalLinearRep.perronEig`, `RationalLinearRep.perronEig_def`,
  `RationalLinearRep.perronEig_pos`, `RationalLinearRep.strictMono_perronEig`,
  `RationalLinearRep.exists_perronEigenvectors`,
  `RationalLinearRep.exists_realWeightedMatrix_pow_exp_bound`,
  `RationalLinearRep.exists_holomorphic_perron_branch`,
  `RationalLinearRep.analyticAt_perronEig`, `RationalLinearRep.deriv_perronEig_eq`

## Source correspondence

Corresponds to Section 4 (lines 390–470) of `main.tex`:
* Theorem 1 (`\label{teo:pf}`, lines 398–413): `perronFrobenius_of_isPrimitive`.
* Implicitly defined eigenvalue `y(z)` and `\label{funzipsilon}` (lines 418–428):
  `RationalLinearRep.exists_holomorphic_perron_branch`, `RationalLinearRep.analyticAt_perronEig`.
* Power asymptotics `(Ae^t + B)^n = y(t)^n u_t v_t' (1 + O(ε_t^n))` (lines 455–460):
  `RationalLinearRep.exists_realWeightedMatrix_pow_exp_bound`.
* First derivative `y'(t) = v_t' (e^t A) u_t` (lines 435, 495):
  `RationalLinearRep.deriv_perronEig_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix ProbabilityTheory Topology
open scoped BigOperators Matrix.Norms.Operator

/-! ### 1. Theorem 1: Perron–Frobenius for Primitive Matrices -/

namespace Papers.arxiv_2306_07877

section PerronFrobeniusTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Monotonicity of spectral radius / Perron root (Theorem 1(iv), weak part)**:
if `0 ≤ A ≤ T` entrywise and `α : ℂ` is an eigenvalue of `A`, then `‖α‖ ≤ T.perronRoot`. -/
theorem norm_le_perronRoot_of_nonneg_le {A T : Matrix ι ι ℝ} (hT : T.IsPrimitive)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hAT : ∀ i j, A i j ≤ T i j) {α : ℂ}
    (hα : α ∈ spectrum ℂ (A.map (↑) : Matrix ι ι ℂ)) :
    ‖α‖ ≤ T.perronRoot := by
  obtain ⟨r₀, _, hr₀_eq, u₀, _, hu₀, _, hTu₀, _, _⟩ :=
    hT.isIrreducible.exists_normalized_perron_eigenvectors
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hα
  have hAu₀ : A *ᵥ u₀ ≤ r₀ • u₀ := by
    intro i
    calc (A *ᵥ u₀) i = ∑ j, A i j * u₀ j := rfl
      _ ≤ ∑ j, T i j * u₀ j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAT i j) (hu₀ j).le
      _ = (T *ᵥ u₀) i := rfl
      _ = (r₀ • u₀) i := congrFun hTu₀ i
  rw [← hr₀_eq]
  exact norm_le_of_mulVec_le_smul hA_nn hu₀ hAu₀ hz hAz

/-- **Strict monotonicity (Theorem 1(iv), equality case)**:
if `T` is primitive, `0 ≤ A ≤ T` entrywise, and `A` has a complex eigenvalue `α` with
`‖α‖ = T.perronRoot`, then `A = T`. -/
theorem eq_of_nonneg_le_of_norm_eigenvalue_eq {A T : Matrix ι ι ℝ} (hT : T.IsPrimitive)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hAT : ∀ i j, A i j ≤ T i j) {α : ℂ}
    (hα : α ∈ spectrum ℂ (A.map (↑) : Matrix ι ι ℂ)) (hnorm : ‖α‖ = T.perronRoot) :
    A = T := by
  obtain ⟨r, _, hr_eq, u, _, hu, _, hTu, _, _⟩ :=
    hT.isIrreducible.exists_normalized_perron_eigenvectors
  rw [← hr_eq] at hnorm
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hα
  set y : ι → ℝ := fun i ↦ ‖z i‖
  have hy_nn : 0 ≤ y := fun i ↦ norm_nonneg (z i)
  have hy_ne : y ≠ 0 := fun hy0 ↦ hz (funext fun i ↦ norm_eq_zero.mp (congrFun hy0 i))
  have hry_le_Ay : r • y ≤ A *ᵥ y := by
    intro i
    calc (r • y) i = ‖α‖ * ‖z i‖ := by rw [Pi.smul_apply, smul_eq_mul, hnorm]
      _ = ‖α • z i‖ := by rw [smul_eq_mul, norm_mul]
      _ = ‖(A.map (↑) *ᵥ z) i‖ := by rw [← Pi.smul_apply, ← hAz]
      _ = ‖∑ j, (A i j : ℂ) * z j‖ := rfl
      _ ≤ ∑ j, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
      _ = ∑ j, A i j * y j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA_nn i j)]
      _ = (A *ᵥ y) i := rfl
  have hAy_le_Ty : A *ᵥ y ≤ T *ᵥ y := fun i ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAT i j) (hy_nn j)
  have hry_le_Ty : r • y ≤ T *ᵥ y := hry_le_Ay.trans hAy_le_Ty
  have hTy : T *ᵥ y = r • y :=
    hT.isIrreducible.mulVec_eq_smul_of_smul_le_mulVec hu hTu hry_le_Ty
  have hy_pos : ∀ i, 0 < y i := hT.isIrreducible.pos_of_mulVec_eq_smul hy_nn hy_ne hTy
  have hAy_eq_Ty : A *ᵥ y = T *ᵥ y := le_antisymm hAy_le_Ty (hTy.symm ▸ hry_le_Ay)
  ext i j
  have hrow : ∑ k, (T i k - A i k) * y k = 0 := by
    have h1 := congrFun hAy_eq_Ty i
    simp only [mulVec, dotProduct] at h1
    simp_rw [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hAT i k)) (hy_pos k).le).mp hrow j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hterm with hdiff | hyj
  · linarith
  · exact absurd hyj (hy_pos j).ne'

/-- Strict inequality of Perron roots: if `T` is primitive, `0 ≤ A ≤ T` entrywise, and `A ≠ T`,
then `A.perronRoot < T.perronRoot`. -/
theorem perronRoot_lt_of_le_ne {A T : Matrix ι ι ℝ} (hT : T.IsPrimitive)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hAT : ∀ i j, A i j ≤ T i j) (hne : A ≠ T) :
    A.perronRoot < T.perronRoot := by
  obtain ⟨rA, hrA_nn, hspecA, vA, _, hvA_ne, hAvA⟩ := exists_mulVec_eq_smul_of_nonneg hA_nn
  have hrA_mem : (rA : ℂ) ∈ spectrum ℂ (A.map (↑) : Matrix ι ι ℂ) := by
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Complex.ofReal ∘ vA, fun h0 ↦ hvA_ne (funext fun i ↦ ?_), ?_⟩
    · exact Complex.ofReal_injective (congrFun h0 i)
    · ext i
      have hi := congrFun hAvA i
      simp only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      exact_mod_cast hi
  have hrA_eq : rA = A.perronRoot := by
    have h1 : ENNReal.ofReal rA = spectralRadius ℂ (A.map (↑) : Matrix ι ι ℂ) := hspecA.symm
    have h2 : spectralRadius ℂ (A.map (↑) : Matrix ι ι ℂ) = ENNReal.ofReal A.perronRoot :=
      (spectralRadius_map_ofReal_eq_ofReal_perronRoot A).symm
    rw [h2] at h1
    have hpr := perronRoot_nonneg A
    have h3 := congrArg ENNReal.toReal h1
    simpa [ENNReal.toReal_ofReal hrA_nn, ENNReal.toReal_ofReal hpr] using h3
  rw [← hrA_eq]
  have hle : rA ≤ T.perronRoot := by
    have hnorm := norm_le_perronRoot_of_nonneg_le hT hA_nn hAT hrA_mem
    simpa [Real.norm_of_nonneg hrA_nn] using hnorm
  refine hle.lt_of_ne fun heq ↦ hne ?_
  refine eq_of_nonneg_le_of_norm_eigenvalue_eq hT hA_nn hAT hrA_mem ?_
  simpa [Real.norm_of_nonneg hrA_nn] using heq

/-- **Theorem 1 (`\label{teo:pf}`, Perron–Frobenius theorem for primitive matrices)**:
bundles all four parts (i)–(iv) for a primitive nonnegative real matrix `T` on a nonempty finite
index type `ι`. -/
theorem perronFrobenius_of_isPrimitive {T : Matrix ι ι ℝ} (hT : T.IsPrimitive) :
    ∃ (lam : ℝ) (u v : ι → ℝ),
      0 < lam ∧ lam = T.perronRoot ∧
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ v ⬝ᵥ u = 1 ∧
      T *ᵥ u = lam • u ∧ v ᵥ* T = lam • v ∧
      (∀ μ ∈ spectrum ℂ (T.map (↑) : Matrix ι ι ℂ), μ ≠ lam → ‖μ‖ < lam) ∧
      T.charpoly.rootMultiplicity lam = 1 ∧
      (∀ w : ι → ℝ, T *ᵥ w = lam • w → ∃ c : ℝ, w = c • u) ∧
      (∀ w : ι → ℝ, w ᵥ* T = lam • w → ∃ c : ℝ, w = c • v) ∧
      (∀ A : Matrix ι ι ℝ, (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ T i j) →
        ∀ α ∈ spectrum ℂ (A.map (↑) : Matrix ι ι ℂ),
          ‖α‖ ≤ lam ∧ (‖α‖ = lam → A = T)) := by
  obtain ⟨lam, hlam, hlam_eq, u, v, hu, hv, hTu, hTv, hvu⟩ :=
    hT.isIrreducible.exists_normalized_perron_eigenvectors
  refine ⟨lam, u, v, hlam, hlam_eq, hu, hv, hvu, hTu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← mulVec_transpose]
  · exact fun μ hμ hne ↦ hT.norm_lt_of_mem_spectrum hu hTu hμ hne
  · exact hT.isIrreducible.rootMultiplicity_charpoly_eq_one hu hTu
  · exact fun w hw ↦ hT.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hu hTu hw
  · intro w hw
    rw [← mulVec_transpose] at hw
    exact hT.isIrreducible.transpose.exists_eq_smul_of_mulVec_eq_smul hv hTv hw
  · intro A hAnn hAT α hα
    rw [hlam_eq]
    exact ⟨norm_le_perronRoot_of_nonneg_le hT hAnn hAT hα,
      fun heq ↦ eq_of_nonneg_le_of_norm_eigenvalue_eq hT hAnn hAT hα heq⟩

end PerronFrobeniusTheorem

/-! ### 2. Analytic Perron Eigenbranch and Quasi-Power Matrix Expansion for Primitive Models -/

namespace RationalLinearRep

variable {m : ℕ} (R : RationalLinearRep m)

/-- For every `t ∈ ℝ`, if `R.totalMatrix = A + B` is primitive, then `A e^t + B` is primitive. -/
theorem isPrimitive_realWeightedMatrix (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    (R.realWeightedMatrix t).IsPrimitive := by
  obtain ⟨_, k, hk, hpow⟩ := hprim
  refine ⟨R.realWeightedMatrix_nonneg t, k, hk, fun i j ↦ ?_⟩
  set c : ℝ := min (Real.exp t) 1
  have hc_pos : 0 < c := lt_min (Real.exp_pos t) zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hle : ∀ a b, c * R.totalMatrix a b ≤ R.realWeightedMatrix t a b := fun a b ↦ by
    rw [totalMatrix_def, realWeightedMatrix_def, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (R.matA_nonneg a b))
      (mul_le_mul_of_nonneg_right hc_le1 (R.matB_nonneg a b) |>.trans_eq (one_mul _))
  have hpow_le : ∀ n : ℕ, ∀ a b,
      c ^ n * (R.totalMatrix ^ n) a b ≤ (R.realWeightedMatrix t ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    | succ n ih =>
      intro a b
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc c ^ n * c * ∑ l, (R.totalMatrix ^ n) a l * R.totalMatrix l b
          = ∑ l, (c ^ n * (R.totalMatrix ^ n) a l) * (c * R.totalMatrix l b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ ≤ ∑ l, (R.realWeightedMatrix t ^ n) a l * R.realWeightedMatrix t l b := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (ih a l) (hle l b)
              (mul_nonneg hc_pos.le (R.totalMatrix_nonneg l b)) ?_
            exact Matrix.pow_apply_nonneg (R.realWeightedMatrix_nonneg t) n a l
  exact lt_of_lt_of_le (mul_pos (pow_pos hc_pos k) (hpow i j)) (hpow_le k i j)

/-- The dominant Perron–Frobenius eigenvalue `y(t)` of `A e^t + B` for real `t`. -/
noncomputable def perronEig (t : ℝ) : ℝ :=
  (R.realWeightedMatrix t).perronRoot

theorem perronEig_def (t : ℝ) : R.perronEig t = (R.realWeightedMatrix t).perronRoot := rfl

@[simp]
theorem perronEig_zero : R.perronEig 0 = R.totalMatrix.perronRoot := by
  simp [perronEig_def]

theorem perronEig_pos (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    0 < R.perronEig t := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨r₀, hr₀, hr₀_eq, _, _, _, _, _, _, _⟩ :=
    (R.isPrimitive_realWeightedMatrix hprim t).isIrreducible.exists_normalized_perron_eigenvectors
  rw [perronEig_def, ← hr₀_eq]
  exact hr₀

/-- Strictly positive normalized right and left Perron eigenvectors `u_t, v_t` of `A e^t + B`. -/
theorem exists_perronEigenvectors (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    ∃ u v : Fin m → ℝ,
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ v ⬝ᵥ u = 1 ∧
      R.realWeightedMatrix t *ᵥ u = R.perronEig t • u ∧
      v ᵥ* R.realWeightedMatrix t = R.perronEig t • v := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨r, _, hr_eq, u, v, hu, hv, hAu, hAv, hvu⟩ :=
    (R.isPrimitive_realWeightedMatrix hprim t).isIrreducible.exists_normalized_perron_eigenvectors
  rw [hr_eq] at hAu hAv
  refine ⟨u, v, hu, hv, hvu, hAu, ?_⟩
  rwa [← Matrix.mulVec_transpose]

/-- `R.perronEig` is strictly increasing on `ℝ` when `A ≠ 0` and `A + B` is primitive
(Section 4, line 454). -/
theorem strictMono_perronEig (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    StrictMono R.perronEig := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  intro s t hst
  have hprim_t := R.isPrimitive_realWeightedMatrix hprim t
  refine perronRoot_lt_of_le_ne hprim_t (R.realWeightedMatrix_nonneg s)
    (fun i j ↦ ?_) ?_
  · rw [realWeightedMatrix_def, realWeightedMatrix_def, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hexp : Real.exp s ≤ Real.exp t := (Real.exp_lt_exp.mpr hst).le
    gcongr
    exact R.matA_nonneg i j
  · intro heq
    have hdiff : (Real.exp t - Real.exp s) • R.matA = 0 := by
      ext i j
      have hij := congrFun (congrFun heq i) j
      simp only [realWeightedMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      linarith
    have hexp_ne : Real.exp t - Real.exp s ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_exp.mpr hst).ne'
    exact hR.matA_ne_zero ((smul_eq_zero.mp hdiff).resolve_left hexp_ne)

/-- Quantitative exponential convergence `(y(t)⁻¹ • (Ae^t + B))^n → vecMulVec u_t v_t`
(Section 4, lines 455–460). -/
theorem exists_realWeightedMatrix_pow_exp_bound (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    ∃ (u v : Fin m → ℝ) (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ C > 0,
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ v ⬝ᵥ u = 1 ∧
      R.realWeightedMatrix t *ᵥ u = R.perronEig t • u ∧
      v ᵥ* R.realWeightedMatrix t = R.perronEig t • v ∧
      ∀ n ≥ 1,
        ‖((R.perronEig t)⁻¹ • R.realWeightedMatrix t) ^ n - Matrix.vecMulVec u v‖ ≤ C * ε ^ n ∧
        ∀ i j, |(((R.perronEig t)⁻¹ • R.realWeightedMatrix t) ^ n) i j -
          Matrix.vecMulVec u v i j| ≤ C * ε ^ n := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨r, _, hr_eq, u, v, hu, hv, hvu, ε, hε, C, hC, hAu, hAv, _, _, _, _, hexp, _⟩ :=
    (R.isPrimitive_realWeightedMatrix hprim t).exists_perronProjection_exp_bound
  refine ⟨u, v, ε, hε, C, hC, hu, hv, hvu, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [perronEig_def, ← hr_eq]
    exact hAu
  · rw [← Matrix.mulVec_transpose, perronEig_def, ← hr_eq]
    exact hAv
  · rw [perronEig_def, ← hr_eq]
    exact hexp n hn

/-! ### 3. Local Holomorphic Perron Eigenbranch & Uniform Complex Quasi-Power Matrix Expansion -/

section ComplexAnalyticBranch

private lemma invertible_complex_eigen_deriv
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsPrimitive) {lam₀ : ℝ}
    (_hlam₀ : 0 < lam₀) {u₀ v₀ : Fin m → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (_hv₀ : ∀ i, 0 < v₀ i)
    (hMu : M *ᵥ u₀ = lam₀ • u₀) (hMv : Mᵀ *ᵥ v₀ = lam₀ • v₀) (hvu : v₀ ⬝ᵥ u₀ = 1) :
    let MC : Matrix (Fin m) (Fin m) ℂ := M.map Complex.ofReal
    let lamC : ℂ := lam₀
    let uC : Fin m → ℂ := Complex.ofReal ∘ u₀
    let vC : Fin m → ℂ := Complex.ofReal ∘ v₀
    let D : ((Fin m → ℂ) × ℂ) →L[ℂ] ((Fin m → ℂ) × ℂ) :=
      { toFun := fun p ↦ (MC *ᵥ p.1 - lamC • p.1 - p.2 • uC, vC ⬝ᵥ p.1)
        map_add' := fun p q ↦ by
          ext <;> simp [Matrix.mulVec_add, dotProduct_add]
          ring
        map_smul' := fun c p ↦ by
          ext <;> simp [Matrix.mulVec_smul, dotProduct_smul, smul_smul]
          ring
        cont := by fun_prop }
    D.IsInvertible := by
  intro MC lamC uC vC D
  have hinj : Function.Injective D.toLinearMap := by
    intro a b hab
    rw [← sub_eq_zero, ← map_sub] at hab
    suffices h0 : a - b = 0 from sub_eq_zero.mp h0
    let du := a.1 - b.1
    let dlam := a.2 - b.2
    have h1 : MC *ᵥ du - lamC • du - dlam • uC = 0 := by
      have := congrArg Prod.fst hab
      simpa [D, du, dlam] using this
    have h2 : vC ⬝ᵥ du = 0 := by
      have := congrArg Prod.snd hab
      simpa [D, du] using this
    have hvC_uC : vC ⬝ᵥ uC = 1 := by
      have : ((v₀ ⬝ᵥ u₀ : ℝ) : ℂ) = 1 := by exact_mod_cast hvu
      simpa [dotProduct, uC, vC] using this
    have hvC_MC : MCᵀ *ᵥ vC = lamC • vC := by
      ext i
      have hi := congrFun hMv i
      have hiC : ((Mᵀ *ᵥ v₀) i : ℂ) = ((lam₀ • v₀) i : ℂ) := congrArg Complex.ofReal hi
      simpa [MC, Matrix.mulVec, dotProduct, lamC, vC] using hiC
    have hdlam : dlam = 0 := by
      have hv1 := congrArg (fun w ↦ vC ⬝ᵥ w) h1
      have hvM_du : vC ⬝ᵥ (MC *ᵥ du) = lamC * (vC ⬝ᵥ du) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hvC_MC, smul_dotProduct,
          smul_eq_mul]
      simp only [dotProduct_sub, dotProduct_smul, hvM_du, h2, hvC_uC, smul_eq_mul, mul_zero,
        mul_one, sub_zero, zero_sub, dotProduct_zero, neg_eq_zero] at hv1
      exact hv1
    rw [hdlam] at h1
    simp only [zero_smul, sub_zero, sub_eq_zero] at h1
    let duRe : Fin m → ℝ := fun i ↦ (du i).re
    let duIm : Fin m → ℝ := fun i ↦ (du i).im
    have hMRe : M *ᵥ duRe = lam₀ • duRe := by
      ext i
      have hi := congrArg Complex.re (congrFun h1 i)
      simpa [MC, lamC, duRe, Matrix.mulVec, dotProduct] using hi
    have hMIm : M *ᵥ duIm = lam₀ • duIm := by
      ext i
      have hi := congrArg Complex.im (congrFun h1 i)
      simpa [MC, lamC, duIm, Matrix.mulVec, dotProduct] using hi
    obtain ⟨cRe, hcRe⟩ := hM.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hu₀ hMu hMRe
    obtain ⟨cIm, hcIm⟩ := hM.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hu₀ hMu hMIm
    have hdu_eq : du = ((cRe : ℂ) + Complex.I * (cIm : ℂ)) • uC := by
      ext i
      apply Complex.ext
      · have hre := congrFun hcRe i
        simpa [duRe, uC] using hre
      · have him := congrFun hcIm i
        simpa [duIm, uC] using him
    rw [hdu_eq, dotProduct_smul, smul_eq_mul, hvC_uC, mul_one] at h2
    have hdu0 : du = 0 := by rw [hdu_eq, h2, zero_smul]
    exact Prod.ext hdu0 hdlam
  have hsurj : Function.Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

private lemma differentiable_complexWeightedMatrix :
    Differentiable ℂ R.complexWeightedMatrix := by
  intro z
  have hL : R.complexWeightedMatrix =
      fun w ↦ Complex.exp w • R.matA.map Complex.ofReal + R.matB.map Complex.ofReal :=
    funext R.complexWeightedMatrix_def
  rw [hL]
  exact ((Complex.differentiable_exp.differentiableAt).smul_const _).add_const _

private lemma exists_holomorphic_eigen_side {t₀ : ℝ}
    {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM_diff : Differentiable ℂ M)
    {M₀ : Matrix (Fin m) (Fin m) ℝ} (hM₀_prim : M₀.IsPrimitive)
    (hM_at : M (t₀ : ℂ) = M₀.map Complex.ofReal)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {u₀ v₀ : Fin m → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) (hv₀ : ∀ i, 0 < v₀ i)
    (hMu₀ : M₀ *ᵥ u₀ = lam₀ • u₀) (hMv₀ : M₀ᵀ *ᵥ v₀ = lam₀ • v₀) (hvu₀ : v₀ ⬝ᵥ u₀ = 1)
    (hM_real : ∀ t : ℝ, M (t : ℂ) = (M (t : ℂ)).map (fun z ↦ ((z.re : ℝ) : ℂ))) :
    ∃ (u : ℂ → Fin m → ℂ) (y : ℂ → ℂ),
      AnalyticAt ℂ u (t₀ : ℂ) ∧
      AnalyticAt ℂ y (t₀ : ℂ) ∧
      u (t₀ : ℂ) = Complex.ofReal ∘ u₀ ∧
      y (t₀ : ℂ) = (lam₀ : ℂ) ∧
      (∀ᶠ z in 𝓝 (t₀ : ℂ), M z *ᵥ u z = y z • u z ∧ (Complex.ofReal ∘ v₀) ⬝ᵥ u z = 1) ∧
      (∀ᶠ t : ℝ in 𝓝 t₀, (∀ i, (u (t : ℂ) i).im = 0) ∧ (y (t : ℂ)).im = 0) := by
  set lam₀C : ℂ := (lam₀ : ℂ)
  set u₀C : Fin m → ℂ := Complex.ofReal ∘ u₀
  set v₀C : Fin m → ℂ := Complex.ofReal ∘ v₀
  let G : ℂ × ((Fin m → ℂ) × ℂ) → ((Fin m → ℂ) × ℂ) := fun p ↦
    (M p.1 *ᵥ p.2.1 - p.2.2 • p.2.1, v₀C ⬝ᵥ p.2.1 - 1)
  have hG_diff : ∀ p : ℂ × ((Fin m → ℂ) × ℂ), DifferentiableAt ℂ G p := fun p ↦ by
    have hMp : DifferentiableAt ℂ (fun q : ℂ × ((Fin m → ℂ) × ℂ) ↦ M q.1) p :=
      (hM_diff.comp differentiable_fst).differentiableAt
    have hu_diff : DifferentiableAt ℂ (fun q : ℂ × ((Fin m → ℂ) × ℂ) ↦ q.2.1) p :=
      (differentiable_fst.comp differentiable_snd).differentiableAt
    have hy_diff : DifferentiableAt ℂ (fun q : ℂ × ((Fin m → ℂ) × ℂ) ↦ q.2.2) p :=
      (differentiable_snd.comp differentiable_snd).differentiableAt
    have hmulVec : DifferentiableAt ℂ (fun q : ℂ × ((Fin m → ℂ) × ℂ) ↦ M q.1 *ᵥ q.2.1) p := by
      rw [differentiableAt_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun j _ ↦
        ((differentiableAt_pi.mp (differentiableAt_pi.mp hMp i) j).mul
          (differentiableAt_pi.mp hu_diff j))
    have hdot : DifferentiableAt ℂ (fun q : ℂ × ((Fin m → ℂ) × ℂ) ↦ v₀C ⬝ᵥ q.2.1 - 1) p := by
      simp only [dotProduct]
      exact (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_const _).mul (differentiableAt_pi.mp hu_diff j)).sub_const _
    exact (hmulVec.sub (hy_diff.smul hu_diff)).prodMk hdot
  have hG_base : G ((t₀ : ℂ), (u₀C, lam₀C)) = 0 := by
    apply Prod.ext
    · ext i
      have hi := congrFun hMu₀ i
      simp only [G, hM_at, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply, lam₀C, u₀C] at hi ⊢
      have hiC : (∑ j : Fin m, (M₀ i j : ℂ) * (u₀ j : ℂ)) = (lam₀ : ℂ) * (u₀ i : ℂ) := by
        exact_mod_cast hi
      simpa using sub_eq_zero.mpr hiC
    · have : v₀C ⬝ᵥ u₀C = 1 := by
        have h1 : ((v₀ ⬝ᵥ u₀ : ℝ) : ℂ) = 1 := by exact_mod_cast hvu₀
        simpa [dotProduct, v₀C, u₀C] using h1
      simp [G, this]
  have hG_inv : (fderiv ℂ G ((t₀ : ℂ), (u₀C, lam₀C)) ∘L
      ContinuousLinearMap.inr ℂ ℂ ((Fin m → ℂ) × ℂ)).IsInvertible := by
    let D : ((Fin m → ℂ) × ℂ) →L[ℂ] ((Fin m → ℂ) × ℂ) :=
      { toFun := fun p ↦
          (M₀.map Complex.ofReal *ᵥ p.1 - lam₀C • p.1 - p.2 • u₀C, v₀C ⬝ᵥ p.1)
        map_add' := fun p q ↦ by ext <;> simp [Matrix.mulVec_add, dotProduct_add]; ring
        map_smul' := fun c p ↦ by
          ext <;> simp [Matrix.mulVec_smul, dotProduct_smul, smul_smul]; ring
        cont := by fun_prop }
    have hD_eq : fderiv ℂ G ((t₀ : ℂ), (u₀C, lam₀C)) ∘L
        ContinuousLinearMap.inr ℂ ℂ ((Fin m → ℂ) × ℂ) = D := by
      have hslice : HasFDerivAt (fun p : (Fin m → ℂ) × ℂ ↦ G ((t₀ : ℂ), p)) D (u₀C, lam₀C) := by
        let L1 : ((Fin m → ℂ) × ℂ) →L[ℂ] (Fin m → ℂ) :=
          { toFun := fun dp ↦ M₀.map Complex.ofReal *ᵥ dp.1
            map_add' := fun a b ↦ by simp [Matrix.mulVec_add]
            map_smul' := fun c a ↦ by simp [Matrix.mulVec_smul]
            cont := by fun_prop }
        have h1 : HasFDerivAt (fun p : (Fin m → ℂ) × ℂ ↦ M (t₀ : ℂ) *ᵥ p.1) L1 (u₀C, lam₀C) := by
          have heq : (fun p : (Fin m → ℂ) × ℂ ↦ M (t₀ : ℂ) *ᵥ p.1) = L1 := by
            ext p i; simp [L1, hM_at]
          rw [heq]
          exact L1.hasFDerivAt
        let L2 : ((Fin m → ℂ) × ℂ) →L[ℂ] (Fin m → ℂ) :=
          (lam₀C • ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ) +
            (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).smulRight u₀C
        have h2 : HasFDerivAt (fun p : (Fin m → ℂ) × ℂ ↦ p.2 • p.1) L2 (u₀C, lam₀C) := by
          have hsmul := (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin m → ℂ) (F := ℂ)
            (p := (u₀C, lam₀C))).fun_smul
            (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin m → ℂ) (F := ℂ) (p := (u₀C, lam₀C)))
          refine hsmul.congr_fderiv ?_
          apply ContinuousLinearMap.ext
          rintro ⟨du, dlam⟩
          ext i
          rfl
        let L3 : ((Fin m → ℂ) × ℂ) →L[ℂ] ℂ :=
          { toFun := fun dp ↦ v₀C ⬝ᵥ dp.1
            map_add' := fun a b ↦ by simp [dotProduct_add]
            map_smul' := fun c a ↦ by simp [dotProduct_smul]
            cont := by fun_prop }
        have h3 : HasFDerivAt (fun p : (Fin m → ℂ) × ℂ ↦ v₀C ⬝ᵥ p.1 - 1) L3 (u₀C, lam₀C) :=
          L3.hasFDerivAt.sub_const 1
        convert (h1.sub h2).prodMk h3 using 1
        apply ContinuousLinearMap.ext
        rintro ⟨du, dlam⟩
        apply Prod.ext
        · ext i; simp [D, L1, L2]; ring
        · rfl
      have hcomp : HasFDerivAt (fun p : (Fin m → ℂ) × ℂ ↦ G ((t₀ : ℂ), p))
          (fderiv ℂ G ((t₀ : ℂ), (u₀C, lam₀C)) ∘L ContinuousLinearMap.inr ℂ ℂ ((Fin m → ℂ) × ℂ))
          (u₀C, lam₀C) := by
        let ι : (Fin m → ℂ) × ℂ → ℂ × ((Fin m → ℂ) × ℂ) := fun p ↦ ((t₀ : ℂ), p)
        have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℂ ℂ ((Fin m → ℂ) × ℂ)) (u₀C, lam₀C) :=
          (hasFDerivAt_const (𝕜 := ℂ) (t₀ : ℂ) (u₀C, lam₀C)).prodMk
            (hasFDerivAt_id (𝕜 := ℂ) (u₀C, lam₀C))
        exact (hG_diff _).hasFDerivAt.comp (u₀C, lam₀C) hι
      exact hcomp.unique hslice
    rw [hD_eq]
    exact invertible_complex_eigen_deriv hM₀_prim hlam₀ hu₀ hv₀ hMu₀ hMv₀ hvu₀
  obtain ⟨ψ, hψ_an, hψ_0, hψ_eq, hψ_uniq⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (Eventually.of_forall hG_diff) hG_inv
  rw [hG_base] at hψ_an hψ_0 hψ_eq hψ_uniq
  let u : ℂ → Fin m → ℂ := fun z ↦ (ψ (z, 0)).1
  let y : ℂ → ℂ := fun z ↦ (ψ (z, 0)).2
  have hψι_an : AnalyticAt ℂ (fun z ↦ ψ (z, 0)) (t₀ : ℂ) := by
    have hψ_at : AnalyticAt ℂ ψ ((t₀ : ℂ), (0 : (Fin m → ℂ) × ℂ)) := hψ_an.self_of_nhds
    have harg : AnalyticAt ℂ (fun z : ℂ ↦ (z, (0 : (Fin m → ℂ) × ℂ))) (t₀ : ℂ) :=
      analyticAt_id.prod analyticAt_const
    exact hψ_at.comp_of_eq harg rfl
  have hu_an : AnalyticAt ℂ u (t₀ : ℂ) := analyticAt_fst.comp hψι_an
  have hy_an : AnalyticAt ℂ y (t₀ : ℂ) := analyticAt_snd.comp hψι_an
  have h_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), M z *ᵥ u z = y z • u z ∧ v₀C ⬝ᵥ u z = 1 := by
    have htend : Tendsto (fun z : ℂ ↦ (z, (0 : (Fin m → ℂ) × ℂ))) (𝓝 (t₀ : ℂ))
        (𝓝 ((t₀ : ℂ), (0 : (Fin m → ℂ) × ℂ))) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [htend.eventually hψ_eq] with z hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [G, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  have hreal_ev : ∀ᶠ t : ℝ in 𝓝 t₀, (∀ i, (u (t : ℂ) i).im = 0) ∧ (y (t : ℂ)).im = 0 := by
    let conjMap : ℂ → ((Fin m → ℂ) × ℂ) := fun z ↦
      (fun i ↦ starRingEnd ℂ (u z i), starRingEnd ℂ (y z))
    have hconj_cont : ContinuousAt (fun t : ℝ ↦
        (((t : ℂ), conjMap (t : ℂ)), (0 : (Fin m → ℂ) × ℂ))) t₀ := by
      refine (Complex.continuous_ofReal.continuousAt.prodMk ?_).prodMk continuousAt_const
      refine (continuousAt_pi.mpr fun i ↦ Complex.continuous_conj.continuousAt.comp
        ((continuous_apply i).continuousAt.comp (hu_an.continuousAt.comp
          Complex.continuous_ofReal.continuousAt))).prodMk ?_
      exact Complex.continuous_conj.continuousAt.comp
        (hy_an.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hconj_at : (((t₀ : ℂ), conjMap (t₀ : ℂ)), (0 : (Fin m → ℂ) × ℂ)) =
        (((t₀ : ℂ), (u₀C, lam₀C)), 0) := by
      have hu0 : u (t₀ : ℂ) = u₀C := congrArg Prod.fst hψ_0
      have hy0 : y (t₀ : ℂ) = lam₀C := congrArg Prod.snd hψ_0
      have hconj_eq : conjMap (t₀ : ℂ) = (u₀C, lam₀C) := by
        apply Prod.ext
        · ext i
          have := congrFun hu0 i
          simp [conjMap, this, u₀C]
        · simp [conjMap, hy0, lam₀C]
      rw [hconj_eq]
    have htend_conj : Tendsto (fun t : ℝ ↦
        (((t : ℂ), conjMap (t : ℂ)), (0 : (Fin m → ℂ) × ℂ))) (𝓝 t₀)
        (𝓝 (((t₀ : ℂ), (u₀C, lam₀C)), 0)) := by
      simpa [hconj_at] using hconj_cont.tendsto
    have h_ev_real : ∀ᶠ t : ℝ in 𝓝 t₀,
        M (t : ℂ) *ᵥ u (t : ℂ) = y (t : ℂ) • u (t : ℂ) ∧ v₀C ⬝ᵥ u (t : ℂ) = 1 :=
      Complex.continuous_ofReal.continuousAt.tendsto.eventually h_ev
    filter_upwards [htend_conj.eventually hψ_uniq, h_ev_real] with t huniq ⟨hMu_t, hvu_t⟩
    have hG_conj : G ((t : ℂ), conjMap (t : ℂ)) = 0 := by
      have hMt : ∀ i j, starRingEnd ℂ (M (t : ℂ) i j) = M (t : ℂ) i j := fun i j ↦ by
        have hij := congrFun (congrFun (hM_real t) i) j
        simp only [Matrix.map_apply] at hij
        conv_lhs => rw [hij]
        simp only [Complex.conj_ofReal]
        exact hij.symm
      apply Prod.ext
      · ext i
        have hi := congrArg (starRingEnd ℂ) (congrFun hMu_t i)
        simp only [G, conjMap, Matrix.mulVec, dotProduct, map_sum, map_mul, hMt, Pi.smul_apply,
          smul_eq_mul, Pi.sub_apply] at hi ⊢
        exact sub_eq_zero.mpr hi
      · have hdot := congrArg (starRingEnd ℂ) hvu_t
        have hv0_conj : ∀ j, starRingEnd ℂ (v₀C j) = v₀C j := fun j ↦ by
          simp [v₀C, Complex.conj_ofReal]
        simp only [G, conjMap, dotProduct, map_sum, map_mul, hv0_conj, map_one] at hdot ⊢
        exact sub_eq_zero.mpr hdot
    have hψ_conj := huniq.mp hG_conj
    have heq_u : u (t : ℂ) = (conjMap (t : ℂ)).1 := by
      change (ψ ((t : ℂ), 0)).1 = _
      rw [← hψ_conj]
    have heq_y : y (t : ℂ) = (conjMap (t : ℂ)).2 := by
      change (ψ ((t : ℂ), 0)).2 = _
      rw [← hψ_conj]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := congrFun heq_u i
      change u (t : ℂ) i = starRingEnd ℂ (u (t : ℂ) i) at hi
      exact Complex.conj_eq_iff_im.mp hi.symm
    · change y (t : ℂ) = starRingEnd ℂ (y (t : ℂ)) at heq_y
      exact Complex.conj_eq_iff_im.mp heq_y.symm
  exact ⟨u, y, hu_an, hy_an, congrArg Prod.fst hψ_0, congrArg Prod.snd hψ_0, h_ev, hreal_ev⟩

/-- Local holomorphic eigenbranch and uniform exponential spectral convergence for `A e^z + B`
around any real point `t₀ : ℝ` (Section 4, lines 418–469). -/
theorem exists_holomorphic_perron_branch (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t₀ : ℝ) :
    ∃ (δ : ℝ) (y : ℂ → ℂ) (u v : ℂ → Fin m → ℂ) (ε : ℝ) (C : ℝ),
      0 < δ ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < C ∧
      AnalyticOnNhd ℂ y (Metric.ball (t₀ : ℂ) δ) ∧
      AnalyticOnNhd ℂ u (Metric.ball (t₀ : ℂ) δ) ∧
      AnalyticOnNhd ℂ v (Metric.ball (t₀ : ℂ) δ) ∧
      (∀ z ∈ Metric.ball (t₀ : ℂ) δ,
        y z ≠ 0 ∧
        (Matrix.scalar (Fin m) (y z) - R.complexWeightedMatrix z).det = 0 ∧
        R.complexWeightedMatrix z *ᵥ u z = y z • u z ∧
        (R.complexWeightedMatrix z)ᵀ *ᵥ v z = y z • v z ∧
        v z ⬝ᵥ u z = 1) ∧
      (∀ t : ℝ, ((t : ℂ) ∈ Metric.ball (t₀ : ℂ) δ) →
        y (t : ℂ) = (R.perronEig t : ℂ)) ∧
      (∀ t : ℝ, ((t : ℂ) ∈ Metric.ball (t₀ : ℂ) δ) →
        (∀ i, 0 < (u (t : ℂ) i).re ∧ (u (t : ℂ) i).im = 0) ∧
        (∀ i, 0 < (v (t : ℂ) i).re ∧ (v (t : ℂ) i).im = 0)) ∧
      (∀ z ∈ Metric.closedBall (t₀ : ℂ) (δ / 2), ∀ n ≥ 1,
        ‖((y z)⁻¹ • R.complexWeightedMatrix z) ^ n - Matrix.vecMulVec (u z) (v z)‖ ≤
          C * ε ^ n) := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨u₀, v₀, hu₀, hv₀, hvu₀, hMu₀, hvM₀⟩ := R.exists_perronEigenvectors hR hprim t₀
  have hprim₀ := R.isPrimitive_realWeightedMatrix hprim t₀
  have hlam₀_pos : 0 < R.perronEig t₀ := R.perronEig_pos hR hprim t₀
  have hvM₀' : (R.realWeightedMatrix t₀)ᵀ *ᵥ v₀ = R.perronEig t₀ • v₀ := by
    simpa [Matrix.mulVec_transpose] using hvM₀
  have hM_diff : Differentiable ℂ R.complexWeightedMatrix := R.differentiable_complexWeightedMatrix
  have hMT_diff : Differentiable ℂ (fun z ↦ (R.complexWeightedMatrix z)ᵀ) := by
    intro z
    have hL : (fun w ↦ (R.complexWeightedMatrix w)ᵀ) =
        fun w ↦ Complex.exp w • (R.matA.map Complex.ofReal)ᵀ +
          (R.matB.map Complex.ofReal)ᵀ := by
      ext w i j
      simp [complexWeightedMatrix_def]
    rw [hL]
    exact ((Complex.differentiable_exp.differentiableAt).smul_const _).add_const _
  have hM_real : ∀ t : ℝ, R.complexWeightedMatrix (t : ℂ) =
      (R.complexWeightedMatrix (t : ℂ)).map (fun z ↦ ((z.re : ℝ) : ℂ)) := fun t ↦ by
    ext i j
    simp [complexWeightedMatrix_ofReal]
  have hMT_real : ∀ t : ℝ, (R.complexWeightedMatrix (t : ℂ))ᵀ =
      ((R.complexWeightedMatrix (t : ℂ))ᵀ).map (fun z ↦ ((z.re : ℝ) : ℂ)) := fun t ↦ by
    ext i j
    simp [complexWeightedMatrix_ofReal]
  obtain ⟨u, y, hu_an, hy_an, hu_0, hy_0, hR_ev, hu_real_ev⟩ :=
    exists_holomorphic_eigen_side hM_diff hprim₀ (R.complexWeightedMatrix_ofReal t₀)
      hlam₀_pos hu₀ hv₀ hMu₀ hvM₀' hvu₀ hM_real
  obtain ⟨vRaw, yL, hvRaw_an, _, hvRaw_0, _, hL_ev, hv_real_ev⟩ :=
    exists_holomorphic_eigen_side hMT_diff hprim₀.transpose
      (by rw [R.complexWeightedMatrix_ofReal t₀, Matrix.transpose_map])
      hlam₀_pos hv₀ hu₀ hvM₀' (by simpa [Matrix.transpose_transpose] using hMu₀)
      (by rwa [dotProduct_comm]) hMT_real
  let dotUV : ℂ → ℂ := fun z ↦ vRaw z ⬝ᵥ u z
  have hdot_an : AnalyticAt ℂ dotUV (t₀ : ℂ) := by
    simp only [dotUV, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦
      ((analyticAt_pi_iff.mp hvRaw_an i)).mul ((analyticAt_pi_iff.mp hu_an i))
  have hdot_0 : dotUV (t₀ : ℂ) = 1 := by
    simp only [dotUV, hu_0, hvRaw_0]
    have h1 : ((v₀ ⬝ᵥ u₀ : ℝ) : ℂ) = 1 := by exact_mod_cast hvu₀
    simpa [dotProduct] using h1
  let v : ℂ → Fin m → ℂ := fun z ↦ (dotUV z)⁻¹ • vRaw z
  have hv_an : AnalyticAt ℂ v (t₀ : ℂ) :=
    (hdot_an.inv (by simp [hdot_0])).smul hvRaw_an
  have hdot_ne_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), dotUV z ≠ 0 :=
    hdot_an.continuousAt.eventually_ne (by simp [hdot_0])
  have hy_eq_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), yL z = y z := by
    filter_upwards [hR_ev, hL_ev, hdot_ne_ev] with z ⟨hRz, _⟩ ⟨hLz, _⟩ hdz
    have h1 : vRaw z ⬝ᵥ (R.complexWeightedMatrix z *ᵥ u z) = y z * dotUV z := by
      rw [hRz, dotProduct_smul, smul_eq_mul]
    have h2 : vRaw z ⬝ᵥ (R.complexWeightedMatrix z *ᵥ u z) = yL z * dotUV z := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLz, smul_dotProduct, smul_eq_mul]
    exact mul_right_cancel₀ hdz (h2.symm.trans h1)
  have hy_ne_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), y z ≠ 0 :=
    hy_an.continuousAt.eventually_ne (by rw [hy_0]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne')
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  let Q : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦
    (y z)⁻¹ • R.complexWeightedMatrix z - Matrix.vecMulVec (u z) (v z)
  obtain ⟨ρ₀, hρ₀, D₀, hD₀, hexp_uv, _⟩ :=
    hprim₀.exists_norm_pow_sub_vecMulVec_le hlam₀_pos hu₀ hMu₀ hvM₀' hvu₀
  have hQ₀_ev : ∀ n ≥ 1, ‖Q (t₀ : ℂ) ^ n‖ ≤ D₀ * ρ₀ ^ n := by
    intro n hn
    have hP₀ : Matrix.vecMulVec (u (t₀ : ℂ)) (v (t₀ : ℂ)) =
        (Matrix.vecMulVec u₀ v₀).map Complex.ofReal := by
      ext i j
      simp [v, hu_0, hvRaw_0, hdot_0, Matrix.vecMulVec_apply]
    have hpow_map : Q (t₀ : ℂ) ^ n =
        (((R.perronEig t₀)⁻¹ • R.realWeightedMatrix t₀ -
          Matrix.vecMulVec u₀ v₀) ^ n).map Complex.ofReal := by
      have hQ0 : Q (t₀ : ℂ) = ((R.perronEig t₀)⁻¹ • R.realWeightedMatrix t₀ -
          Matrix.vecMulVec u₀ v₀).map Complex.ofReal := by
        ext i j
        simp [Q, hy_0, R.complexWeightedMatrix_ofReal t₀, hP₀]
      rw [hQ0, ← funext Complex.ofRealHom_eq_coe]
      exact (Matrix.map_pow _ Complex.ofRealHom n).symm
    rw [hpow_map]
    have hmat_id := Matrix.pow_smul_eq_add_pow_sub_vecMulVec hlam₀_pos.ne' hMu₀ hvM₀' hvu₀ hn
    have hmat_sub : ((R.perronEig t₀)⁻¹ • R.realWeightedMatrix t₀ - Matrix.vecMulVec u₀ v₀) ^ n =
        ((R.perronEig t₀)⁻¹ • R.realWeightedMatrix t₀) ^ n - Matrix.vecMulVec u₀ v₀ := by
      rw [hmat_id, add_sub_cancel_left]
    rw [hmat_sub]
    have hnorm_map : ∀ A : Matrix (Fin m) (Fin m) ℝ,
        ‖A.map Complex.ofReal‖ = ‖A‖ := fun A ↦ by
      simp only [Matrix.linfty_opNorm_def]
      congr 1
      refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ext
      simp
    rw [hnorm_map]
    exact (hexp_uv n hn).1
  have hQ₀_lim : Tendsto (fun n : ℕ ↦ ‖Q (t₀ : ℂ) ^ n‖) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ D₀ * ρ₀ ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.1.le hρ₀.2).const_mul D₀
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact hQ₀_ev n hn
  obtain ⟨k, hk_norm, hk_ge1⟩ :=
    ((hQ₀_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_ge_atTop (1 : ℕ))).exists
  have hQ_cont : ContinuousAt Q (t₀ : ℂ) := by
    have h1 : ContinuousAt (fun z ↦ (y z)⁻¹ • R.complexWeightedMatrix z) (t₀ : ℂ) :=
      (hy_an.continuousAt.inv₀
        (by rw [hy_0]; exact Complex.ofReal_ne_zero.mpr hlam₀_pos.ne')).smul
        hM_diff.continuous.continuousAt
    have h2 : ContinuousAt (fun z ↦ Matrix.vecMulVec (u z) (v z)) (t₀ : ℂ) := by
      change ContinuousAt (fun z ↦ fun i j ↦ u z i * v z j) (t₀ : ℂ)
      rw [continuousAt_pi]
      intro i
      rw [continuousAt_pi]
      intro j
      exact ((continuous_apply i).continuousAt.comp hu_an.continuousAt).mul
        ((continuous_apply j).continuousAt.comp hv_an.continuousAt)
    exact h1.sub h2
  have hQk_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), ‖Q z ^ k‖ < 1 / 2 :=
    ((hQ_cont.pow k).norm).eventually_lt_const (lt_trans hk_norm (by norm_num))
  have hQ_bdd_ev : ∀ᶠ z in 𝓝 (t₀ : ℂ), ‖Q z‖ ≤ ‖Q (t₀ : ℂ)‖ + 1 :=
    (hQ_cont.norm).eventually_lt_const (lt_add_one _) |>.mono fun _ h ↦ h.le
  have hu_pos_ev : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ i, 0 < (u (t : ℂ) i).re := by
    rw [eventually_all]
    intro i
    have hcont : ContinuousAt (fun t : ℝ ↦ (u (t : ℂ) i).re) t₀ :=
      Complex.continuous_re.continuousAt.comp
        ((continuous_apply i).continuousAt.comp (hu_an.continuousAt.comp
          Complex.continuous_ofReal.continuousAt))
    exact hcont.eventually (Ioi_mem_nhds (by simpa [hu_0] using hu₀ i))
  have hv_pos_ev : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ i, 0 < (v (t : ℂ) i).re := by
    rw [eventually_all]
    intro i
    have hcont : ContinuousAt (fun t : ℝ ↦ (v (t : ℂ) i).re) t₀ :=
      Complex.continuous_re.continuousAt.comp
        ((continuous_apply i).continuousAt.comp (hv_an.continuousAt.comp
          Complex.continuous_ofReal.continuousAt))
    have hv₀_re : 0 < (v (t₀ : ℂ) i).re := by
      simpa [v, hvRaw_0, hdot_0] using hv₀ i
    exact hcont.eventually (Ioi_mem_nhds hv₀_re)
  have hdot_pos_ev : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < (dotUV (t : ℂ)).re ∧ (dotUV (t : ℂ)).im = 0 := by
    have hdot0_pos : 0 < (dotUV (t₀ : ℂ)).re := by
      rw [hdot_0]
      simp
    filter_upwards [hu_real_ev, hv_real_ev,
      (Complex.continuous_re.continuousAt.comp (hdot_an.continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).eventually
        (Ioi_mem_nhds hdot0_pos)] with t ⟨hui, _⟩ ⟨hvi, _⟩ hpos
    refine ⟨hpos, ?_⟩
    simp only [dotUV, dotProduct, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Complex.mul_im, hui i, hvi i]
  have hball_c : ∃ r₁ > 0,
      AnalyticOnNhd ℂ y (Metric.ball (t₀ : ℂ) r₁) ∧
      AnalyticOnNhd ℂ u (Metric.ball (t₀ : ℂ) r₁) ∧
      AnalyticOnNhd ℂ v (Metric.ball (t₀ : ℂ) r₁) ∧
      (∀ z ∈ Metric.ball (t₀ : ℂ) r₁,
        y z ≠ 0 ∧ yL z = y z ∧
        R.complexWeightedMatrix z *ᵥ u z = y z • u z ∧
        (R.complexWeightedMatrix z)ᵀ *ᵥ vRaw z = yL z • vRaw z ∧
        dotUV z ≠ 0 ∧ ‖Q z ^ k‖ < 1 / 2 ∧ ‖Q z‖ ≤ ‖Q (t₀ : ℂ)‖ + 1) := by
    obtain ⟨ry, hry, hy_on⟩ := Metric.eventually_nhds_iff.mp hy_an.eventually_analyticAt
    obtain ⟨ru, hru, hu_on⟩ := Metric.eventually_nhds_iff.mp hu_an.eventually_analyticAt
    obtain ⟨rv, hrv, hv_on⟩ := Metric.eventually_nhds_iff.mp hv_an.eventually_analyticAt
    have hall : ∀ᶠ z in 𝓝 (t₀ : ℂ),
        y z ≠ 0 ∧ yL z = y z ∧
        R.complexWeightedMatrix z *ᵥ u z = y z • u z ∧
        (R.complexWeightedMatrix z)ᵀ *ᵥ vRaw z = yL z • vRaw z ∧
        dotUV z ≠ 0 ∧ ‖Q z ^ k‖ < 1 / 2 ∧ ‖Q z‖ ≤ ‖Q (t₀ : ℂ)‖ + 1 := by
      filter_upwards [hy_ne_ev, hy_eq_ev, hR_ev, hL_ev, hdot_ne_ev, hQk_ev, hQ_bdd_ev] with
        z h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, h2, h3.1, h4.1, h5, h6, h7⟩
    obtain ⟨r₂, hr₂, hall_on⟩ := Metric.eventually_nhds_iff.mp hall
    refine ⟨min (min ry ru) (min rv r₂), lt_min (lt_min hry hru) (lt_min hrv hr₂),
      fun z hz ↦ hy_on ((Metric.mem_ball.mp hz).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))),
      fun z hz ↦ hu_on ((Metric.mem_ball.mp hz).trans_le
        ((min_le_left _ _).trans (min_le_right _ _))),
      fun z hz ↦ hv_on ((Metric.mem_ball.mp hz).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))),
      fun z hz ↦ hall_on ((Metric.mem_ball.mp hz).trans_le
        ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hball_r : ∃ r₂ > 0, ∀ t : ℝ, dist t t₀ < r₂ →
      (∀ i, (u (t : ℂ) i).im = 0) ∧ (y (t : ℂ)).im = 0 ∧
      (∀ i, 0 < (u (t : ℂ) i).re) ∧ (∀ i, 0 < (v (t : ℂ) i).re) ∧
      (∀ i, (vRaw (t : ℂ) i).im = 0) ∧
      0 < (dotUV (t : ℂ)).re ∧ (dotUV (t : ℂ)).im = 0 := by
    have hall_r : ∀ᶠ t : ℝ in 𝓝 t₀,
        (∀ i, (u (t : ℂ) i).im = 0) ∧ (y (t : ℂ)).im = 0 ∧
        (∀ i, 0 < (u (t : ℂ) i).re) ∧ (∀ i, 0 < (v (t : ℂ) i).re) ∧
        (∀ i, (vRaw (t : ℂ) i).im = 0) ∧
        0 < (dotUV (t : ℂ)).re ∧ (dotUV (t : ℂ)).im = 0 := by
      filter_upwards [hu_real_ev, hv_real_ev, hu_pos_ev, hv_pos_ev, hdot_pos_ev] with
        t ⟨hui, hyi⟩ ⟨hvi, _⟩ hup hvp ⟨hdp, hdi⟩
      exact ⟨hui, hyi, hup, hvp, hvi, hdp, hdi⟩
    exact Metric.eventually_nhds_iff.mp hall_r
  obtain ⟨r₁, hr₁, hy_on, hu_on, hv_on, hall_c⟩ := hball_c
  obtain ⟨r₂, hr₂, hall_r⟩ := hball_r
  set δ : ℝ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  set ε : ℝ := (1 / 2 : ℝ) ^ ((k : ℝ)⁻¹)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  have hε_lt1 : ε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hk_pos)
  set M_Q : ℝ := max (‖Q (t₀ : ℂ)‖ + 1) 1
  have hMQ_ge1 : 1 ≤ M_Q := le_max_right _ _
  set C : ℝ := 2 * M_Q ^ k + 1
  refine ⟨δ, y, u, v, ε, C, hδ, ⟨hε_pos, hε_lt1⟩, by positivity,
    hy_on.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hu_on.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hv_on.mono (Metric.ball_subset_ball (min_le_left _ _)), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz₁ : z ∈ Metric.ball (t₀ : ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
    obtain ⟨hyz, hyL_eq, hRu, hLv, hdz, _, _⟩ := hall_c z hz₁
    have hvu_z : v z ⬝ᵥ u z = 1 := by
      simp only [v, smul_dotProduct, smul_eq_mul]
      exact inv_mul_cancel₀ hdz
    have hv_eig : (R.complexWeightedMatrix z)ᵀ *ᵥ v z = y z • v z := by
      ext i
      have hi := congrFun hLv i
      simp only [v, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hi, hyL_eq]
      ring
    have hdet : (Matrix.scalar (Fin m) (y z) - R.complexWeightedMatrix z).det = 0 := by
      have hu_ne : u z ≠ 0 := fun h0 ↦ by
        rw [h0, dotProduct_zero] at hvu_z
        exact zero_ne_one hvu_z
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u z, hu_ne, ?_⟩
      ext i
      have hi := congrFun hRu i
      simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
        Pi.zero_apply]
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact sub_eq_zero.mpr hi.symm
    exact ⟨hyz, hdet, hRu, hv_eig, hvu_z⟩
  · intro t ht
    have hdist_r : dist t t₀ < r₂ := by
      have h1 : dist (t : ℂ) (t₀ : ℂ) < δ := Metric.mem_ball.mp ht
      have h2 : dist (t : ℂ) (t₀ : ℂ) = dist t t₀ := by
        rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      exact h2 ▸ h1.trans_le (min_le_right _ _)
    have hz₁ : (t : ℂ) ∈ Metric.ball (t₀ : ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _) ht
    obtain ⟨_, _, hRu, _, _, _, _⟩ := hall_c (t : ℂ) hz₁
    obtain ⟨hui, hyi, hup, _, _, _, _⟩ := hall_r t hdist_r
    let uR : Fin m → ℝ := fun i ↦ (u (t : ℂ) i).re
    let yR : ℝ := (y (t : ℂ)).re
    have hu_eq : u (t : ℂ) = Complex.ofReal ∘ uR := funext fun i ↦ by
      apply Complex.ext <;> simp [uR, hui i]
    have hy_eq : y (t : ℂ) = (yR : ℂ) := by
      apply Complex.ext <;> simp [yR, hyi]
    have hMuR : R.realWeightedMatrix t *ᵥ uR = yR • uR := by
      ext i
      have hi := congrFun hRu i
      rw [R.complexWeightedMatrix_ofReal t, hu_eq, hy_eq] at hi
      have hre := congrArg Complex.re hi
      simpa [Matrix.mulVec, dotProduct] using hre
    have hnn_y : 0 ≤ yR := by
      obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
      have h0 : 0 ≤ (R.realWeightedMatrix t *ᵥ uR) i₀ :=
        Matrix.mulVec_nonneg (R.realWeightedMatrix_nonneg t) (fun j ↦ (hup j).le) i₀
      rw [hMuR, Pi.smul_apply, smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_left h0 (hup i₀)
    have hr_eq : yR = R.perronEig t := by
      rw [perronEig_def]
      exact (Matrix.perronRoot_eq_of_isIrreducible_mulVec
        (R.isPrimitive_realWeightedMatrix hprim t).isIrreducible hnn_y hup hMuR).symm
    rw [hy_eq, hr_eq]
  · intro t ht
    have hdist_r : dist t t₀ < r₂ := by
      have h1 : dist (t : ℂ) (t₀ : ℂ) < δ := Metric.mem_ball.mp ht
      have h2 : dist (t : ℂ) (t₀ : ℂ) = dist t t₀ := by
        rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      exact h2 ▸ h1.trans_le (min_le_right _ _)
    obtain ⟨hui, _, hup, hvp, hvi, _, hdi⟩ := hall_r t hdist_r
    refine ⟨fun i ↦ ⟨hup i, hui i⟩, fun i ↦ ⟨hvp i, ?_⟩⟩
    have hdot_eq : dotUV (t : ℂ) = ((dotUV (t : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simp [hdi])
    have hvRaw_eq : vRaw (t : ℂ) i = ((vRaw (t : ℂ) i).re : ℂ) :=
      Complex.ext rfl (by simp [hvi i])
    change (((dotUV (t : ℂ))⁻¹ * vRaw (t : ℂ) i).im) = 0
    rw [hdot_eq, hvRaw_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro z hz n hn
    have hz₁ : z ∈ Metric.ball (t₀ : ℂ) r₁ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hz).trans_lt
        (lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _))
    obtain ⟨hyz, hyL_eq, hRu, hLv, hdz, hQk_lt, hQ_le⟩ := hall_c z hz₁
    have hvu_z : v z ⬝ᵥ u z = 1 := by
      simp only [v, smul_dotProduct, smul_eq_mul]
      exact inv_mul_cancel₀ hdz
    have hv_eig : (R.complexWeightedMatrix z)ᵀ *ᵥ v z = y z • v z := by
      ext i
      have hi := congrFun hLv i
      simp only [v, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hi, hyL_eq]
      ring
    have hpow_sub : ((y z)⁻¹ • R.complexWeightedMatrix z) ^ n - Matrix.vecMulVec (u z) (v z) =
        Q z ^ n := by
      have h1 := Matrix.pow_smul_eq_add_pow_sub_vecMulVec hyz hRu hv_eig hvu_z hn
      rw [h1, add_sub_cancel_left]
    rw [hpow_sub]
    let q := n / k
    let rem := n % k
    have hdiv : k * q + rem = n := Nat.div_add_mod n k
    have hrem_lt : rem < k := Nat.mod_lt n (by omega)
    have hQ_MQ : ‖Q z‖ ≤ M_Q := hQ_le.trans (le_max_left _ _)
    have h1_le : ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      norm_cast
      refine Finset.sup_le fun i _ ↦ ?_
      have hrow : ∑ j : Fin m, ‖(1 : Matrix (Fin m) (Fin m) ℂ) i j‖₊ = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
        · simp
      rw [hrow]
    have hrem_le : ‖Q z ^ rem‖ ≤ M_Q ^ k := by
      by_cases hrem0 : rem = 0
      · rw [hrem0, pow_zero]
        exact h1_le.trans (one_le_pow₀ hMQ_ge1)
      · exact (norm_pow_le' (Q z) (Nat.pos_of_ne_zero hrem0)).trans
          ((pow_le_pow_left₀ (norm_nonneg _) hQ_MQ rem).trans
            (pow_le_pow_right₀ hMQ_ge1 hrem_lt.le))
    have hq_le : ‖(Q z ^ k) ^ q‖ ≤ (1 / 2 : ℝ) ^ q := by
      by_cases hq0 : q = 0
      · rw [hq0, pow_zero, pow_zero]
        exact h1_le
      · exact (norm_pow_le' (Q z ^ k) (Nat.pos_of_ne_zero hq0)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hQk_lt.le q)
    have hQn_norm : ‖Q z ^ n‖ ≤ M_Q ^ k * (1 / 2 : ℝ) ^ q := by
      calc ‖Q z ^ n‖ = ‖(Q z ^ k) ^ q * Q z ^ rem‖ := by rw [← pow_mul, ← pow_add, hdiv]
        _ ≤ ‖(Q z ^ k) ^ q‖ * ‖Q z ^ rem‖ := norm_mul_le _ _
        _ ≤ (1 / 2 : ℝ) ^ q * M_Q ^ k :=
            mul_le_mul hq_le hrem_le (norm_nonneg _) (by positivity)
        _ = M_Q ^ k * (1 / 2 : ℝ) ^ q := mul_comm _ _
    have hpow_eps : (1 / 2 : ℝ) ^ q ≤ 2 * ε ^ n := by
      have heps_n : ε ^ n = (1 / 2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
        change ((1 / 2 : ℝ) ^ ((k : ℝ)⁻¹)) ^ n = (1 / 2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, ← div_eq_mul_inv]
      have hn_le_r : (n : ℝ) / (k : ℝ) ≤ (q : ℝ) + 1 := by
        rw [div_le_iff₀ hk_pos]
        have hn_lt : n < k * q + k := by
          have : k * q + rem < k * q + k := Nat.add_lt_add_left hrem_lt (k * q)
          rwa [hdiv] at this
        have : (n : ℝ) ≤ ((k * q + k : ℕ) : ℝ) := by exact_mod_cast hn_lt.le
        push_cast at this ⊢
        linarith
      have hhalf_pow : (1 / 2 : ℝ) ^ ((q : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn_le_r
      have hq1 : (1 / 2 : ℝ) ^ ((q : ℝ) + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ q := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_comm]
      linarith [heps_n, hhalf_pow, hq1]
    calc ‖Q z ^ n‖ ≤ M_Q ^ k * (1 / 2 : ℝ) ^ q := hQn_norm
      _ ≤ M_Q ^ k * (2 * ε ^ n) := mul_le_mul_of_nonneg_left hpow_eps (by positivity)
      _ = (2 * M_Q ^ k) * ε ^ n := by ring
      _ ≤ C * ε ^ n := by
          gcongr
          dsimp only [C]
          linarith

end ComplexAnalyticBranch

/-! ### 4. Real-Analyticity and Derivative Formula for `R.perronEig` -/

/-- `R.perronEig` is real-analytic at every `t₀ : ℝ` when `R.totalMatrix` is primitive
(Section 4, lines 426, 453). -/
theorem analyticAt_perronEig (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) (t₀ : ℝ) :
    AnalyticAt ℝ R.perronEig t₀ := by
  obtain ⟨δ, y, _, _, _, _, hδ, _, _, hy_an, _, _, _, hy_real, _, _⟩ :=
    R.exists_holomorphic_perron_branch hR hprim t₀
  have hy_an0 : AnalyticAt ℂ y (t₀ : ℂ) := hy_an (t₀ : ℂ) (Metric.mem_ball_self hδ)
  have hy_re_an : AnalyticAt ℝ (fun t : ℝ ↦ (y (t : ℂ)).re) t₀ := hy_an0.re_ofReal
  have hev : (fun t : ℝ ↦ (y (t : ℂ)).re) =ᶠ[𝓝 t₀] R.perronEig := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hmem : (t : ℂ) ∈ Metric.ball (t₀ : ℂ) δ := by
      simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using ht
    rw [hy_real t hmem, Complex.ofReal_re]
  exact hy_re_an.congr hev

/-- Exact first-derivative formula for `y(t) = R.perronEig t` (Section 4, lines 435, 495):
for any normalized positive eigenvectors `u, v` of `A e^t + B` (`v ⬝ᵥ u = 1`),
`deriv R.perronEig t = v ⬝ᵥ ((Real.exp t • R.matA) *ᵥ u)`. -/
theorem deriv_perronEig_eq (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) {t₀ : ℝ}
    {u v : Fin m → ℝ} (hu : ∀ i, 0 < u i) (_hv : ∀ i, 0 < v i) (hvu : v ⬝ᵥ u = 1)
    (hMu : R.realWeightedMatrix t₀ *ᵥ u = R.perronEig t₀ • u)
    (hvM : v ᵥ* R.realWeightedMatrix t₀ = R.perronEig t₀ • v) :
    deriv R.perronEig t₀ = v ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u) := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨δ, y, uC, _, _, _, hδ, _, _, hy_an, hu_an, _, hprop, hy_real, hu_real, _⟩ :=
    R.exists_holomorphic_perron_branch hR hprim t₀
  have hprim₀ := R.isPrimitive_realWeightedMatrix hprim t₀
  let uR : ℝ → Fin m → ℝ := fun t i ↦ (uC (t : ℂ) i).re
  have huR_an : AnalyticAt ℝ uR t₀ := by
    refine AnalyticAt.pi fun i ↦ ?_
    exact ((analyticAt_pi_iff.mp (hu_an (t₀ : ℂ) (Metric.mem_ball_self hδ)) i)).re_ofReal
  have huR_diff : DifferentiableAt ℝ uR t₀ := huR_an.differentiableAt
  have hy_diff : DifferentiableAt ℝ R.perronEig t₀ :=
    (R.analyticAt_perronEig hR hprim t₀).differentiableAt
  have hev_eig : (fun t ↦ R.realWeightedMatrix t *ᵥ uR t) =ᶠ[𝓝 t₀]
      fun t ↦ R.perronEig t • uR t := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hmem : (t : ℂ) ∈ Metric.ball (t₀ : ℂ) δ := by
      simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using ht
    have hRu := (hprop (t : ℂ) hmem).2.2.1
    have huy := hy_real t hmem
    have hur := (hu_real t hmem).1
    ext i
    have hi := congrArg Complex.re (congrFun hRu i)
    have huC_eq : uC (t : ℂ) = Complex.ofReal ∘ uR t := funext fun j ↦
      Complex.ext rfl (hur j).2
    rw [R.complexWeightedMatrix_ofReal t, huy, huC_eq] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  have hderiv_coord : ∀ i : Fin m,
      ((Real.exp t₀ • R.matA) *ᵥ uR t₀) i + (R.realWeightedMatrix t₀ *ᵥ deriv uR t₀) i =
      deriv R.perronEig t₀ * uR t₀ i + R.perronEig t₀ * deriv uR t₀ i := by
    intro i
    have hL_i : HasDerivAt (fun t ↦ (R.realWeightedMatrix t *ᵥ uR t) i)
        (((Real.exp t₀ • R.matA) *ᵥ uR t₀) i + (R.realWeightedMatrix t₀ *ᵥ deriv uR t₀) i) t₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have h1 : HasDerivAt (fun t ↦ R.realWeightedMatrix t i j) (Real.exp t₀ * R.matA i j) t₀ := by
        have heq : (fun t ↦ R.realWeightedMatrix t i j) =
            fun t ↦ Real.exp t * R.matA i j + R.matB i j := by
          ext t; simp [realWeightedMatrix_def]
        rw [heq]
        simpa using ((Real.hasDerivAt_exp t₀).mul_const (R.matA i j)).add_const (R.matB i j)
      have h2 : HasDerivAt (fun t ↦ uR t j) (deriv uR t₀ j) t₀ := by
        have hd : HasDerivAt uR (deriv uR t₀) t₀ := huR_diff.hasDerivAt
        exact (hasDerivAt_pi.mp hd) j
      simpa [add_comm] using h1.fun_mul h2
    have hR_i : HasDerivAt (fun t ↦ (R.perronEig t • uR t) i)
        (deriv R.perronEig t₀ * uR t₀ i + R.perronEig t₀ * deriv uR t₀ i) t₀ := by
      have h2 : HasDerivAt (fun t ↦ uR t i) (deriv uR t₀ i) t₀ :=
        (hasDerivAt_pi.mp huR_diff.hasDerivAt) i
      simpa [add_comm, mul_comm] using (hy_diff.hasDerivAt).fun_mul h2
    have hev_i : (fun t ↦ (R.realWeightedMatrix t *ᵥ uR t) i) =ᶠ[𝓝 t₀]
        fun t ↦ (R.perronEig t • uR t) i :=
      hev_eig.mono fun t ht ↦ congrFun ht i
    exact (hL_i.congr_of_eventuallyEq hev_i.symm).deriv.symm.trans hR_i.deriv
  have hderiv_eq : (Real.exp t₀ • R.matA) *ᵥ uR t₀ + R.realWeightedMatrix t₀ *ᵥ deriv uR t₀ =
      deriv R.perronEig t₀ • uR t₀ + R.perronEig t₀ • deriv uR t₀ := funext hderiv_coord
  have huR₀_eig : R.realWeightedMatrix t₀ *ᵥ uR t₀ = R.perronEig t₀ • uR t₀ :=
    hev_eig.self_of_nhds
  obtain ⟨c, hc_eq⟩ :=
    hprim₀.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hu hMu huR₀_eig
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : uR t₀ = 0 := by rw [hc_eq, hc0, zero_smul]
    have hur₀ := (hu_real t₀ (Metric.mem_ball_self hδ)).1 i₀
    have h00 := congrFun h0 i₀
    exact (hur₀.1).ne' h00
  have hv_dot := congrArg (fun w ↦ v ⬝ᵥ w) hderiv_eq
  have hv_M_du : v ⬝ᵥ (R.realWeightedMatrix t₀ *ᵥ deriv uR t₀) =
      R.perronEig t₀ * (v ⬝ᵥ deriv uR t₀) := by
    rw [Matrix.dotProduct_mulVec, hvM, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_M_du] at hv_dot
  have hc_dot : v ⬝ᵥ uR t₀ = c := by rw [hc_eq, dotProduct_smul, smul_eq_mul, hvu, mul_one]
  have hv_Au : v ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ uR t₀) =
      c * (v ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u)) := by
    rw [hc_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hc_dot, hv_Au] at hv_dot
  exact mul_left_cancel₀ hc_ne (by linarith)

end RationalLinearRep

end Papers.arxiv_2306_07877
