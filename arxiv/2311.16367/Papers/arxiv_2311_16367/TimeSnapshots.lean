module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Elena Cherkaev, Vladimir
   Druskin, Shari Moskow, Mikhail Zaslavsky, "Regularized Reduced Order
   Lippman-Schwinger-Lanczos Method for Inverse Scattering Problems in the Frequency Domain",
   arXiv:2311.16367 (v1), https://arxiv.org/abs/2311.16367. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2311_16367.SisoRom
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Time-Domain Wave Snapshots and Equivalence of Lanczos and Gram-Schmidt

Formalizes Section 4 of Baker, Cherkaev, Druskin, Moskow, and Zaslavsky (`arXiv:2311.16367v1`),
connecting frequency-domain reduced-order model (ROM) Lanczos orthogonalization with sequential
Gram-Schmidt orthogonalization of time-domain wave snapshots.

## Main declarations

- `Papers.arxiv_2311_16367.fdTimeStep`, `Papers.arxiv_2311_16367.fdChebyshevPoly`:
  Second-order leapfrog time-stepping recurrence and its Chebyshev-type polynomial expansion.
- `Papers.arxiv_2311_16367.span_fdTimeStep_eq_krylovSubspace`: Exact equality between the span
  of the first $k + 1$ discrete leapfrog snapshots and the order-$(k + 1)$ Krylov subspace
  $\mathcal{K}_{k+1}(A, d_0)$.
- `Papers.arxiv_2311_16367.posDefSqrt`, `Papers.arxiv_2311_16367.posDefInvSqrt`:
  Symmetric positive definite square roots of $M$ and $M^{-1}$.
- `Papers.arxiv_2311_16367.waveRomCosineOp`, `Papers.arxiv_2311_16367.waveRomCosineSol`:
  Exact spectral cosine propagator for the second-order wave ROM $M d''(t) + S d(t) = 0$ with
  $d(0) = M^{-1} b$ and $d'(0) = 0$.
- `Papers.arxiv_2311_16367.waveRomCosineSol_ode`,
  `Papers.arxiv_2311_16367.waveRomCosineSol_chebyshev`,
  `Papers.arxiv_2311_16367.waveRomCosineSol_three_term`,
  `Papers.arxiv_2311_16367.span_waveRomCosineSol_eq_krylovSubspace`:
  Second-order wave ODE verification, Chebyshev polynomial representation, three-term cosine
  recurrence, and non-aliased Krylov span equivalence.
- `Papers.arxiv_2311_16367.cosine_fd_printed_coeff_counterexample`: Concrete one-dimensional
  witness showing $2 \cos(\tau) \ne 2 - \tau$ at $\tau = 1$.
- `Papers.arxiv_2311_16367.lanczos_span_eq_krylovSubspace`,
  `Papers.arxiv_2311_16367.mGramSchmidt_eq_lanczos`: Equivalence (up to column signs, and
  uniquely under positive inner-product alignment) between $M$-Lanczos vectors and sequential
  $M$-Gram-Schmidt orthonormalization of time-domain snapshots.

## Source correspondence

- `version-1.0.tex`, Section 4 (`\label{ssec:time}`, lines 361–401): Equations `(20)`–`(22)`,
  Krylov span identity, and $M$-Lanczos / $M$-Gram-Schmidt
  equivalence.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_16367

open scoped Matrix

public section

/-! ### 1. Discrete second-order time-stepping recurrence and Krylov span -/

/-- Second-order leapfrog time-stepping recurrence with reflection initial condition
$d_1 = d_{-1}$, satisfying $d_{n+2} = (2I - c A) d_{n+1} - d_n$ and $d_1 = d_0 - \frac{c}{2} A d_0$.
-/
noncomputable def fdTimeStep {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (d0 : Fin m → ℝ) : ℕ → (Fin m → ℝ)
  | 0 => d0
  | 1 => d0 - (c / 2) • (A *ᵥ d0)
  | n + 2 =>
      ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - c • A) *ᵥ fdTimeStep A c d0 (n + 1) -
        fdTimeStep A c d0 n

theorem fdTimeStep_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (d0 : Fin m → ℝ) :
    fdTimeStep A c d0 = fun n ↦ match n with
      | 0 => d0
      | 1 => d0 - (c / 2) • (A *ᵥ d0)
      | k + 2 =>
          ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - c • A) *ᵥ fdTimeStep A c d0 (k + 1) -
            fdTimeStep A c d0 k := by
  ext n
  rcases n with _ | _ | k <;> rfl

@[simp]
theorem fdTimeStep_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (d0 : Fin m → ℝ) :
    fdTimeStep A c d0 0 = d0 := by simp [fdTimeStep]

@[simp]
theorem fdTimeStep_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (d0 : Fin m → ℝ) :
    fdTimeStep A c d0 1 = d0 - (c / 2) • (A *ᵥ d0) := by simp [fdTimeStep]

@[simp]
theorem fdTimeStep_succ_succ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (d0 : Fin m → ℝ)
    (n : ℕ) :
    fdTimeStep A c d0 (n + 2) =
      ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - c • A) *ᵥ fdTimeStep A c d0 (n + 1) -
        fdTimeStep A c d0 n := by simp [fdTimeStep]

/-- Reflection symmetry $d_1 + d_1 = (2I - c A) d_0$ corresponding to $d(\tau) = d(-\tau)$ at the
initial step. -/
theorem fdTimeStep_one_add_self {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (d0 : Fin m → ℝ) :
    fdTimeStep A c d0 1 + fdTimeStep A c d0 1 =
      ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - c • A) *ᵥ fdTimeStep A c d0 0 := by
  simp only [fdTimeStep_one, fdTimeStep_zero, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Polynomial family governing the discrete leapfrog time-stepping recurrence. -/
noncomputable def fdChebyshevPoly (c : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C 1 - Polynomial.C (c / 2) * Polynomial.X
  | n + 2 =>
      (Polynomial.C 2 - Polynomial.C c * Polynomial.X) * fdChebyshevPoly c (n + 1) -
        fdChebyshevPoly c n

theorem fdChebyshevPoly_def (c : ℝ) :
    fdChebyshevPoly c = fun n ↦ match n with
      | 0 => 1
      | 1 => Polynomial.C 1 - Polynomial.C (c / 2) * Polynomial.X
      | k + 2 =>
          (Polynomial.C 2 - Polynomial.C c * Polynomial.X) * fdChebyshevPoly c (k + 1) -
            fdChebyshevPoly c k := by
  ext n
  rcases n with _ | _ | k <;> rfl

@[simp]
theorem fdChebyshevPoly_zero (c : ℝ) : fdChebyshevPoly c 0 = 1 := by simp [fdChebyshevPoly]

@[simp]
theorem fdChebyshevPoly_one (c : ℝ) :
    fdChebyshevPoly c 1 = Polynomial.C 1 - Polynomial.C (c / 2) * Polynomial.X := by
  simp [fdChebyshevPoly]

@[simp]
theorem fdChebyshevPoly_succ_succ (c : ℝ) (n : ℕ) :
    fdChebyshevPoly c (n + 2) =
      (Polynomial.C 2 - Polynomial.C c * Polynomial.X) * fdChebyshevPoly c (n + 1) -
        fdChebyshevPoly c n := by simp [fdChebyshevPoly]

/-- Exact polynomial representation $d_n = P_n(A) d_0$ of the discrete leapfrog iterates. -/
theorem fdTimeStep_eq_aeval {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (d0 : Fin m → ℝ)
    (n : ℕ) :
    fdTimeStep A c d0 n = Polynomial.aeval A (fdChebyshevPoly c n) *ᵥ d0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      simp only [fdTimeStep_succ_succ, fdChebyshevPoly_succ_succ, map_sub, map_mul, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih1, ih0, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Matrix.ofNat_apply, Matrix.mulVec, dotProduct,
        Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, smul_eq_mul]

private lemma natDegree_C_sub_C_mul_X {a b : ℝ} (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have h1 : (Polynomial.C b * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ hb
  have h0 : (Polynomial.C a).natDegree < (Polynomial.C b * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]
    exact zero_lt_one
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt h0, h1]
  · rw [Polynomial.leadingCoeff_sub_of_degree_lt' (Polynomial.degree_lt_degree h0),
      Polynomial.leadingCoeff_C_mul_X]

private lemma fdChebyshevPoly_degree_and_leading {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    (fdChebyshevPoly c n).natDegree = n ∧ (fdChebyshevPoly c n).leadingCoeff ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · have hc2 : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero
      obtain ⟨hdeg, hlead⟩ := natDegree_C_sub_C_mul_X (a := 1) hc2
      rw [fdChebyshevPoly_one, hdeg, hlead]
      exact ⟨rfl, neg_ne_zero.mpr hc2⟩
    · obtain ⟨hdeg1, hlead1⟩ := ih (n + 1) (by omega)
      obtain ⟨hdeg0, _⟩ := ih n (by omega)
      obtain ⟨hdegq, hleadq⟩ := natDegree_C_sub_C_mul_X (a := 2) hc
      set q := Polynomial.C (2 : ℝ) - Polynomial.C c * Polynomial.X
      have hq_ne : q ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mp (by rw [hleadq]; exact neg_ne_zero.mpr hc)
      have hp1_ne : fdChebyshevPoly c (n + 1) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlead1
      have hmul_deg : (q * fdChebyshevPoly c (n + 1)).natDegree = n + 2 := by
        rw [Polynomial.natDegree_mul hq_ne hp1_ne, hdegq, hdeg1]
        omega
      have hmul_lead : (q * fdChebyshevPoly c (n + 1)).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_mul, hleadq]
        exact mul_ne_zero (neg_ne_zero.mpr hc) hlead1
      have hlt : (fdChebyshevPoly c n).natDegree < (q * fdChebyshevPoly c (n + 1)).natDegree := by
        rw [hdeg0, hmul_deg]
        omega
      rw [fdChebyshevPoly_succ_succ]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
      · rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt)]
        exact hmul_lead

/-- When $c \ne 0$, the $n$-th discrete leapfrog polynomial has exact degree $n$. -/
theorem natDegree_fdChebyshevPoly {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    (fdChebyshevPoly c n).natDegree = n :=
  (fdChebyshevPoly_degree_and_leading hc n).1

/-- When $c \ne 0$, the $n$-th discrete leapfrog polynomial has nonzero leading coefficient. -/
theorem leadingCoeff_fdChebyshevPoly {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    (fdChebyshevPoly c n).leadingCoeff ≠ 0 :=
  (fdChebyshevPoly_degree_and_leading hc n).2

private lemma aeval_mulVec_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Polynomial ℝ)
    (v : Fin m → ℝ) :
    Polynomial.aeval A p *ᵥ v = Polynomial.aeval A.mulVecLin p v := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (A.mulVecLin ^ k) v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVecLin_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mulVec, LinearMap.add_apply, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, LinearMap.smul_apply, hpow k]

private lemma aeval_mem_span_of_deg_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (d0 : Fin m → ℝ)
    (W : Submodule ℝ (Fin m → ℝ)) {j : ℕ} (hj : ∀ r < j, (A.mulVecLin ^ r) d0 ∈ W)
    {q : Polynomial ℝ} (hq : ∀ r ∈ q.support, r < j) :
    Polynomial.aeval A.mulVecLin q d0 ∈ W := by
  rw [q.as_sum_support_C_mul_X_pow, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem W fun r hr ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, LinearMap.smul_apply]
  exact W.smul_mem _ (hj r (hq r hr))

/-- Span equivalence for the discrete leapfrog recurrence: for any $c \ne 0$ and $k \in \mathbb{N}$,
$\mathrm{span}\{d_0, d_1, \dots, d_k\} = \mathcal{K}_{k+1}(A, d_0)$. -/
theorem span_fdTimeStep_eq_krylovSubspace {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : ℝ}
    (hc : c ≠ 0) (d0 : Fin m → ℝ) (k : ℕ) :
    Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ fdTimeStep A c d0 i) =
      Module.End.krylovSubspace A.mulVecLin d0 (k + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    refine SetLike.mem_coe.mpr ?_
    rw [fdTimeStep_eq_aeval, aeval_mulVec_eq, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
    refine ⟨fdChebyshevPoly c i, Polynomial.mem_degreeLT.mpr ?_, rfl⟩
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by rw [natDegree_fdChebyshevPoly hc i]; exact i.isLt))
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      set p := fdChebyshevPoly c j
      have hdeg : p.natDegree = j := natDegree_fdChebyshevPoly hc j
      have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_fdChebyshevPoly hc j
      have hp_mem : fdTimeStep A c d0 j ∈
          Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ fdTimeStep A c d0 i) :=
        Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      rw [fdTimeStep_eq_aeval, aeval_mulVec_eq] at hp_mem
      have hp_split : p = Polynomial.monomial j p.leadingCoeff + p.eraseLead := by
        calc
          p = p.eraseLead + Polynomial.monomial p.natDegree p.leadingCoeff :=
              (Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff p).symm
          _ = Polynomial.monomial j p.leadingCoeff + p.eraseLead := by
              rw [hdeg, add_comm]
      have hp_mem' : (Polynomial.aeval A.mulVecLin
          (Polynomial.monomial j p.leadingCoeff + p.eraseLead)) d0 ∈
          Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ fdTimeStep A c d0 i) := by
        simpa only [← hp_split] using hp_mem
      rw [map_add, LinearMap.add_apply, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply] at hp_mem'
      have herase_mem : Polynomial.aeval A.mulVecLin p.eraseLead d0 ∈
          Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ fdTimeStep A c d0 i) := by
        refine aeval_mem_span_of_deg_le A d0 _ (fun r hrj ↦ ih r hrj (hrj.trans hj)) fun r hr ↦ ?_
        exact hdeg ▸ Polynomial.lt_natDegree_of_mem_eraseLead_support hr
      have hsmul_mem : p.leadingCoeff • (A.mulVecLin ^ j) d0 ∈
          Submodule.span ℝ (Set.range fun i : Fin (k + 1) ↦ fdTimeStep A c d0 i) := by
        simpa using Submodule.sub_mem _ hp_mem' herase_mem
      have hinv := Submodule.smul_mem _ p.leadingCoeff⁻¹ hsmul_mem
      rwa [smul_smul, inv_mul_cancel₀ hlead, one_smul] at hinv

/-! ### 2. Continuous cosine wave-ROM propagator and Chebyshev representation -/

private lemma unitary_mul_transpose_self {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self U
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma unitary_transpose_mul_self {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self U
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma conj_diagonal_isSymm {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    (V * Matrix.diagonal d * Vᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma conj_diagonal_mul_conj_diagonal {m : ℕ} {V : Matrix (Fin m) (Fin m) ℝ}
    (hV : Vᵀ * V = 1) (d₁ d₂ : Fin m → ℝ) :
    (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ) =
      V * Matrix.diagonal (fun r ↦ d₁ r * d₂ r) * Vᵀ := by
  calc
    (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ)
      = V * Matrix.diagonal d₁ * (Vᵀ * V) * Matrix.diagonal d₂ * Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Vᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun r ↦ d₁ r * d₂ r) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- Symmetry (Hermitian property over $\mathbb{R}$) of the transformed stiffness matrix
$H = M^{-1/2} S M^{-1/2}$. -/
theorem transformedStiff_isHermitian {m : ℕ} {S M : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.IsSymm) (hM : M.PosDef) :
    (posDefInvSqrt hM * S * posDefInvSqrt hM).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hbi : posDefInvSqrt hM i b = posDefInvSqrt hM b i := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (posDefInvSqrt_isSymm hM) b) i
  have hja : posDefInvSqrt hM a j = posDefInvSqrt hM j a := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (posDefInvSqrt_isSymm hM) j) a
  have hSab : S a b = S b a := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS b) a
  rw [hbi, ← hSab, hja]
  ring

/-- Spectral cosine propagator operator $C(t) = M^{-1/2} U \mathrm{diag}(\cos(\omega_r t))
U^\top M^{1/2}$ associated with the symmetric transformed pencil $H = M^{-1/2} S M^{-1/2}$. -/
noncomputable def waveRomCosineOp {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsSymm) (hM : M.PosDef) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let hH := transformedStiff_isHermitian hS hM
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  posDefInvSqrt hM * U *
    Matrix.diagonal (fun r ↦ Real.cos (Real.sqrt (hH.eigenvalues r) * t)) *
    Uᵀ * posDefSqrt hM

theorem waveRomCosineOp_def {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (t : ℝ) :
    waveRomCosineOp S M hS hM t =
      let hH := transformedStiff_isHermitian hS hM
      let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
      posDefInvSqrt hM * U *
        Matrix.diagonal (fun r ↦ Real.cos (Real.sqrt (hH.eigenvalues r) * t)) *
        Uᵀ * posDefSqrt hM := by
  dsimp only [waveRomCosineOp]

/-- Exact cosine wave-ROM state trajectory
$d(t) = M^{-1/2} U \mathrm{diag}(\cos(\omega_r t)) U^\top M^{1/2} (M^{-1} b)$. -/
noncomputable def waveRomCosineSol {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsSymm) (hM : M.PosDef) (b : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  waveRomCosineOp S M hS hM t *ᵥ (M⁻¹ *ᵥ b)

theorem waveRomCosineSol_def {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) :
    waveRomCosineSol S M hS hM b =
      fun t ↦ waveRomCosineOp S M hS hM t *ᵥ (M⁻¹ *ᵥ b) := by
  ext t
  simp only [waveRomCosineSol]

@[simp]
theorem waveRomCosineSol_apply {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (t : ℝ) :
    waveRomCosineSol S M hS hM b t = waveRomCosineOp S M hS hM t *ᵥ (M⁻¹ *ᵥ b) := by
  simp only [waveRomCosineSol]

@[simp]
theorem waveRomCosineOp_zero {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) :
    waveRomCosineOp S M hS hM 0 = 1 := by
  dsimp only [waveRomCosineOp]
  simp only [mul_zero, Real.cos_zero, Matrix.diagonal_one, Matrix.mul_one]
  calc
    posDefInvSqrt hM * (transformedStiff_isHermitian hS hM).eigenvectorUnitary *
        ((transformedStiff_isHermitian hS hM).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        posDefSqrt hM
      = posDefInvSqrt hM *
          ((transformedStiff_isHermitian hS hM).eigenvectorUnitary *
            ((transformedStiff_isHermitian hS hM).eigenvectorUnitary :
              Matrix (Fin m) (Fin m) ℝ)ᵀ) *
          posDefSqrt hM := by simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hM * 1 * posDefSqrt hM := by rw [unitary_mul_transpose_self]
    _ = posDefInvSqrt hM * posDefSqrt hM := by rw [Matrix.mul_one]
    _ = 1 := posDefInvSqrt_mul_posDefSqrt hM

theorem waveRomCosineSol_zero {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) :
    waveRomCosineSol S M hS hM b 0 = M⁻¹ *ᵥ b := by
  rw [waveRomCosineSol_apply, waveRomCosineOp_zero, Matrix.one_mulVec]

private noncomputable def waveRomTrigVec {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (g : Fin m → ℝ) : Fin m → ℝ :=
  let hH := transformedStiff_isHermitian hS hM
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  (posDefInvSqrt hM * U * Matrix.diagonal g * Uᵀ * posDefSqrt hM) *ᵥ (M⁻¹ *ᵥ b)

private lemma hasDerivAt_waveRomTrigVec {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (g g' : Fin m → ℝ → ℝ) (t : ℝ)
    (hg : ∀ r : Fin m, HasDerivAt (g r) (g' r t) t) :
    HasDerivAt (fun s ↦ waveRomTrigVec S M hS hM b (fun r ↦ g r s))
      (waveRomTrigVec S M hS hM b (fun r ↦ g' r t)) t := by
  rw [hasDerivAt_pi]
  intro i
  dsimp only [waveRomTrigVec]
  set hH := transformedStiff_isHermitian hS hM
  set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set L : Matrix (Fin m) (Fin m) ℝ := posDefInvSqrt hM * U
  set y : Fin m → ℝ := (Uᵀ * posDefSqrt hM) *ᵥ (M⁻¹ *ᵥ b)
  have hcoord : ∀ (f : Fin m → ℝ),
      (((L * Matrix.diagonal f) * Uᵀ * posDefSqrt hM) *ᵥ (M⁻¹ *ᵥ b)) i =
        ∑ r : Fin m, L i r * y r * f r := by
    intro f
    have hassoc : (L * Matrix.diagonal f * Uᵀ * posDefSqrt hM) *ᵥ (M⁻¹ *ᵥ b) =
        L *ᵥ (Matrix.diagonal f *ᵥ y) := by
      simp only [y, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hassoc, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]
    ring
  simp_rw [hcoord]
  convert HasDerivAt.sum (u := Finset.univ) fun r _ ↦ (hg r).const_mul (L i r * y r) using 1
  ext s
  simp only [Finset.sum_apply]

/-- Exact second-order wave ODE $M d''(t) + S d(t) = 0$ and initial conditions $d(0) = M^{-1} b$,
$d'(0) = 0$ satisfied by `waveRomCosineSol` when $M^{-1/2} S M^{-1/2}$ is positive semidefinite.
-/
theorem waveRomCosineSol_ode {m : ℕ} {S M : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsSymm)
    (hM : M.PosDef) (hH_psd : (posDefInvSqrt hM * S * posDefInvSqrt hM).PosSemidef)
    (b : Fin m → ℝ) :
    waveRomCosineSol S M hS hM b 0 = M⁻¹ *ᵥ b ∧
      HasDerivAt (waveRomCosineSol S M hS hM b) 0 0 ∧
      ∀ t : ℝ, ∃ d' : ℝ → (Fin m → ℝ),
        (∀ s : ℝ, HasDerivAt (waveRomCosineSol S M hS hM b) (d' s) s) ∧
        ∃ d'' : Fin m → ℝ, HasDerivAt d' d'' t ∧
          M *ᵥ d'' + S *ᵥ waveRomCosineSol S M hS hM b t = 0 := by
  obtain ⟨ω, hω⟩ : ∃ ω : Fin m → ℝ,
      ∀ r, ω r = Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues r) :=
    ⟨_, fun _ ↦ rfl⟩
  let d' : ℝ → (Fin m → ℝ) := fun s ↦
    waveRomTrigVec S M hS hM b (fun r ↦ -ω r * Real.sin (ω r * s))
  have hd_eq : waveRomCosineSol S M hS hM b =
      fun s ↦ waveRomTrigVec S M hS hM b (fun r ↦ Real.cos (ω r * s)) := by
    ext s
    simp only [waveRomCosineSol_apply, waveRomCosineOp, waveRomTrigVec, hω]
  have hd1 : ∀ s : ℝ, HasDerivAt (waveRomCosineSol S M hS hM b) (d' s) s := by
    intro s
    rw [hd_eq]
    refine hasDerivAt_waveRomTrigVec S M hS hM b
      (fun r x ↦ Real.cos (ω r * x)) (fun r x ↦ -ω r * Real.sin (ω r * x)) s fun r ↦ ?_
    have hmul : HasDerivAt (fun x ↦ ω r * x) (ω r) s := by
      simpa using (hasDerivAt_id s).const_mul (ω r)
    have hcos := (Real.hasDerivAt_cos (ω r * s)).comp s hmul
    rw [show (-Real.sin (ω r * s) * ω r) = -ω r * Real.sin (ω r * s) by ring] at hcos
    exact hcos
  have hd'_zero : d' 0 = 0 := by
    have htrig_zero : ∀ g : Fin m → ℝ, g = (fun _ ↦ 0) → waveRomTrigVec S M hS hM b g = 0 := by
      rintro g rfl
      dsimp only [waveRomTrigVec]
      simp only [Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact htrig_zero _ (by ext r; simp)
  refine ⟨waveRomCosineSol_zero S M hS hM b, hd'_zero ▸ hd1 0, fun t ↦ ⟨d', hd1, ?_⟩⟩
  let d'' : Fin m → ℝ :=
    waveRomTrigVec S M hS hM b (fun r ↦ -(ω r ^ 2) * Real.cos (ω r * t))
  refine ⟨d'', ?_, ?_⟩
  · refine hasDerivAt_waveRomTrigVec S M hS hM b
      (fun r x ↦ -ω r * Real.sin (ω r * x)) (fun r _ ↦ -(ω r ^ 2) * Real.cos (ω r * t)) t
      fun r ↦ ?_
    have hmul : HasDerivAt (fun x ↦ ω r * x) (ω r) t := by
      simpa using (hasDerivAt_id t).const_mul (ω r)
    have hsin := ((Real.hasDerivAt_sin (ω r * t)).comp t hmul).const_mul (-ω r)
    rw [show (-ω r * (Real.cos (ω r * t) * ω r)) = -(ω r ^ 2) * Real.cos (ω r * t) by ring] at hsin
    exact hsin
  · generalize hH_def : transformedStiff_isHermitian hS hM = hH
    set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    have hω_sq : ∀ r : Fin m, -(ω r ^ 2) * Real.cos (ω r * t) =
        -(hH.eigenvalues r * Real.cos (ω r * t)) := by
      intro r
      have heig_nonneg : 0 ≤ hH.eigenvalues r := hH_def ▸ hH_psd.eigenvalues_nonneg r
      have hωr : ω r = Real.sqrt (hH.eigenvalues r) := by rw [hω, hH_def]
      rw [hωr, Real.sq_sqrt heig_nonneg, neg_mul]
    have hdiag_eq : Matrix.diagonal (fun r ↦ -(ω r ^ 2) * Real.cos (ω r * t)) =
        -(Matrix.diagonal hH.eigenvalues *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * t))) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.neg_apply, Matrix.mul_diagonal]
      split_ifs with h
      · subst h
        exact hω_sq i
      · simp
    have hH_spec : U * Matrix.diagonal hH.eigenvalues * Uᵀ =
        posDefInvSqrt hM * S * posDefInvSqrt hM := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem.symm
    have hM_mul_invSqrt : M * posDefInvSqrt hM = posDefSqrt hM := by
      calc
        M * posDefInvSqrt hM
          = (posDefSqrt hM * posDefSqrt hM) * posDefInvSqrt hM := by rw [posDefSqrt_mul_self]
        _ = posDefSqrt hM * (posDefSqrt hM * posDefInvSqrt hM) := by simp only [Matrix.mul_assoc]
        _ = posDefSqrt hM := by rw [posDefSqrt_mul_posDefInvSqrt, Matrix.mul_one]
    have hS_conj :
        posDefSqrt hM * (posDefInvSqrt hM * S * posDefInvSqrt hM) * posDefSqrt hM = S := by
      calc
        posDefSqrt hM * (posDefInvSqrt hM * S * posDefInvSqrt hM) * posDefSqrt hM
          = (posDefSqrt hM * posDefInvSqrt hM) * S * (posDefInvSqrt hM * posDefSqrt hM) := by
              simp only [Matrix.mul_assoc]
        _ = S := by
              rw [posDefSqrt_mul_posDefInvSqrt, posDefInvSqrt_mul_posDefSqrt, Matrix.one_mul,
                Matrix.mul_one]
    have hmat : M * (posDefInvSqrt hM * U *
        Matrix.diagonal (fun r ↦ -(ω r ^ 2) * Real.cos (ω r * t)) * Uᵀ * posDefSqrt hM) =
        -(S * waveRomCosineOp S M hS hM t) := by
      rw [hdiag_eq]
      calc
        M * (posDefInvSqrt hM * U *
            (-(Matrix.diagonal hH.eigenvalues * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)))) *
            Uᵀ * posDefSqrt hM)
          = -((M * posDefInvSqrt hM) * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
              (U * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)) * Uᵀ * posDefSqrt hM)) := by
              have hUU : Uᵀ * U = 1 := unitary_transpose_mul_self _
              calc
                M * (posDefInvSqrt hM * U *
                    (-(Matrix.diagonal hH.eigenvalues *
                      Matrix.diagonal (fun r ↦ Real.cos (ω r * t)))) *
                    Uᵀ * posDefSqrt hM)
                  = -((M * posDefInvSqrt hM) * U * Matrix.diagonal hH.eigenvalues *
                      1 * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)) * Uᵀ * posDefSqrt hM) := by
                      simp only [Matrix.mul_neg, Matrix.neg_mul]
                      rw [Matrix.mul_one]
                      simp only [Matrix.mul_assoc]
                _ = -((M * posDefInvSqrt hM) * U * Matrix.diagonal hH.eigenvalues *
                      (Uᵀ * U) * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)) * Uᵀ *
                      posDefSqrt hM) := by rw [hUU]
                _ = -((M * posDefInvSqrt hM) * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
                      (U * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)) * Uᵀ *
                        posDefSqrt hM)) := by simp only [Matrix.mul_assoc]
        _ = -(posDefSqrt hM * (posDefInvSqrt hM * S * posDefInvSqrt hM) *
              (posDefSqrt hM * posDefInvSqrt hM) *
              (U * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)) * Uᵀ * posDefSqrt hM)) := by
              rw [hM_mul_invSqrt, hH_spec, posDefSqrt_mul_posDefInvSqrt, Matrix.mul_one]
        _ = -((posDefSqrt hM * (posDefInvSqrt hM * S * posDefInvSqrt hM) * posDefSqrt hM) *
              (posDefInvSqrt hM * U * Matrix.diagonal (fun r ↦ Real.cos (ω r * t)) * Uᵀ *
                posDefSqrt hM)) := by simp only [Matrix.mul_assoc]
        _ = -(S * waveRomCosineOp S M hS hM t) := by
              rw [hS_conj]
              dsimp only [waveRomCosineOp, U]
              have hcos_fun :
                  (fun r ↦ Real.cos (ω r * t)) =
                    (fun r ↦ Real.cos (Real.sqrt (hH.eigenvalues r) * t)) := by
                funext r
                rw [hω, hH_def]
              rw [hcos_fun]
    have hd''_eq : d'' =
        (posDefInvSqrt hM * U *
          Matrix.diagonal (fun r ↦ -(ω r ^ 2) * Real.cos (ω r * t)) * Uᵀ * posDefSqrt hM) *ᵥ
            (M⁻¹ *ᵥ b) := by
      dsimp only [d'', waveRomTrigVec, U]
    rw [hd''_eq, waveRomCosineSol_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]

private lemma cosineBasis_isUnit {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) :
    let hH := transformedStiff_isHermitian hS hM
    let W := posDefInvSqrt hM * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    IsUnit W ∧ W⁻¹ = (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ * posDefSqrt hM := by
  intro hH W
  set Winv := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ * posDefSqrt hM
  have h1 : W * Winv = 1 := by
    calc
      W * Winv
        = posDefInvSqrt hM *
            ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
              (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
            posDefSqrt hM := by simp only [W, Winv, Matrix.mul_assoc]
      _ = 1 := by
            rw [unitary_mul_transpose_self, Matrix.mul_one, posDefInvSqrt_mul_posDefSqrt]
  have h2 : Winv * W = 1 := by
    calc
      Winv * W
        = (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            (posDefSqrt hM * posDefInvSqrt hM) *
            (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
              simp only [W, Winv, Matrix.mul_assoc]
      _ = 1 := by
            rw [posDefSqrt_mul_posDefInvSqrt, Matrix.mul_one, unitary_transpose_mul_self]
  exact ⟨⟨⟨W, Winv, h1, h2⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩

private lemma waveRomCosineOp_eq_conj_diagonal {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsSymm) (hM : M.PosDef) (t : ℝ) :
    let hH := transformedStiff_isHermitian hS hM
    let W := posDefInvSqrt hM * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    waveRomCosineOp S M hS hM t =
      W * Matrix.diagonal (fun r ↦ Real.cos (Real.sqrt (hH.eigenvalues r) * t)) * W⁻¹ := by
  intro hH W
  rw [(cosineBasis_isUnit S M hS hM).2]
  simp only [waveRomCosineOp, W, Matrix.mul_assoc]

private lemma inv_mul_stiff_eq_conj_diagonal {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsSymm) (hM : M.PosDef) :
    let hH := transformedStiff_isHermitian hS hM
    let W := posDefInvSqrt hM * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    M⁻¹ * S = W * Matrix.diagonal hH.eigenvalues * W⁻¹ := by
  intro hH W
  rw [(cosineBasis_isUnit S M hS hM).2]
  have hH_spec : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      posDefInvSqrt hM * S * posDefInvSqrt hM := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem.symm
  calc
    M⁻¹ * S
      = (posDefInvSqrt hM * posDefInvSqrt hM) * S * (posDefInvSqrt hM * posDefSqrt hM) := by
          rw [posDefInvSqrt_mul_self, posDefInvSqrt_mul_posDefSqrt, Matrix.mul_one]
    _ = posDefInvSqrt hM * (posDefInvSqrt hM * S * posDefInvSqrt hM) * posDefSqrt hM := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hM * ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
          Matrix.diagonal hH.eigenvalues *
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ) * posDefSqrt hM := by
          congr 1
          congr 1
          exact hH_spec.symm
    _ = W * Matrix.diagonal hH.eigenvalues *
          ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ * posDefSqrt hM) := by
          simp only [W, Matrix.mul_assoc]

/-- Exact trigonometric three-term recurrence for the cosine wave-ROM propagator for all
$i \in \mathbb{Z}$: $d(\tau(i + 1)) + d(\tau(i - 1)) = 2 C_\tau d(\tau i)$. -/
theorem waveRomCosineSol_three_term_int {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (tau : ℝ) (i : ℤ) :
    waveRomCosineSol S M hS hM b (((i + 1 : ℤ) : ℝ) * tau) +
      waveRomCosineSol S M hS hM b (((i - 1 : ℤ) : ℝ) * tau) =
      ((2 : ℝ) • waveRomCosineOp S M hS hM tau) *ᵥ
        waveRomCosineSol S M hS hM b ((i : ℝ) * tau) := by
  generalize hH_def : transformedStiff_isHermitian hS hM = hH
  let ω : Fin m → ℝ := fun r ↦ Real.sqrt (hH.eigenvalues r)
  have htrig : ∀ r : Fin m,
      Real.cos (ω r * (((i + 1 : ℤ) : ℝ) * tau)) +
        Real.cos (ω r * (((i - 1 : ℤ) : ℝ) * tau)) =
        2 * Real.cos (ω r * tau) * Real.cos (ω r * ((i : ℝ) * tau)) := by
    intro r
    have ha : ω r * (((i + 1 : ℤ) : ℝ) * tau) =
        ω r * ((i : ℝ) * tau) + ω r * tau := by
      push_cast
      ring
    have hb : ω r * (((i - 1 : ℤ) : ℝ) * tau) =
        ω r * ((i : ℝ) * tau) - ω r * tau := by
      push_cast
      ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    ring
  have hdiag_add :
      Matrix.diagonal (fun r ↦ Real.cos (ω r * (((i + 1 : ℤ) : ℝ) * tau))) +
        Matrix.diagonal (fun r ↦ Real.cos (ω r * (((i - 1 : ℤ) : ℝ) * tau))) =
        (2 : ℝ) • (Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau)))) := by
    ext j k
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      smul_eq_mul]
    split_ifs with h
    · subst h
      rw [htrig j]
      ring
    · simp
  rw [waveRomCosineSol_apply, waveRomCosineSol_apply, waveRomCosineSol_apply, ← Matrix.add_mulVec]
  conv_rhs => rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
  congr 1
  dsimp only [waveRomCosineOp]
  rw [hH_def]
  have hV : (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    unitary_transpose_mul_self hH.eigenvectorUnitary
  have hQP : posDefSqrt hM * posDefInvSqrt hM = 1 := posDefSqrt_mul_posDefInvSqrt hM
  generalize (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = V at hV ⊢
  change posDefInvSqrt hM * V *
        Matrix.diagonal (fun r ↦ Real.cos (ω r * (((i + 1 : ℤ) : ℝ) * tau))) * Vᵀ *
        posDefSqrt hM +
      posDefInvSqrt hM * V *
        Matrix.diagonal (fun r ↦ Real.cos (ω r * (((i - 1 : ℤ) : ℝ) * tau))) * Vᵀ *
        posDefSqrt hM =
      (2 : ℝ) • ((posDefInvSqrt hM * V *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) * Vᵀ * posDefSqrt hM) *
        (posDefInvSqrt hM * V *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau))) * Vᵀ * posDefSqrt hM))
  have hL :
      posDefInvSqrt hM * V *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * (((i + 1 : ℤ) : ℝ) * tau))) * Vᵀ *
          posDefSqrt hM +
        posDefInvSqrt hM * V *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * (((i - 1 : ℤ) : ℝ) * tau))) * Vᵀ *
          posDefSqrt hM =
      (2 : ℝ) • (posDefInvSqrt hM * V *
        (Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau)))) * Vᵀ * posDefSqrt hM) := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, hdiag_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have hR :
      (posDefInvSqrt hM * V * Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) * Vᵀ *
          posDefSqrt hM) *
        (posDefInvSqrt hM * V * Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau))) * Vᵀ *
          posDefSqrt hM) =
      posDefInvSqrt hM * V *
        (Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) *
          Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau)))) * Vᵀ * posDefSqrt hM := by
    calc
      (posDefInvSqrt hM * V * Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) * Vᵀ *
          posDefSqrt hM) *
        (posDefInvSqrt hM * V * Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau))) * Vᵀ *
          posDefSqrt hM)
        = posDefInvSqrt hM * ((V * Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) * Vᵀ) *
            ((posDefSqrt hM * posDefInvSqrt hM) *
            (V * Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau))) * Vᵀ))) *
            posDefSqrt hM := by simp only [Matrix.mul_assoc]
      _ = posDefInvSqrt hM *
            ((V * Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) * Vᵀ) *
            (V * Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau))) * Vᵀ)) *
            posDefSqrt hM := by rw [hQP, Matrix.one_mul]
      _ = posDefInvSqrt hM * V *
            (Matrix.diagonal (fun r ↦ Real.cos (ω r * tau)) *
              Matrix.diagonal (fun r ↦ Real.cos (ω r * ((i : ℝ) * tau)))) * Vᵀ *
            posDefSqrt hM := by
            rw [conj_diagonal_mul_conj_diagonal hV, Matrix.diagonal_mul_diagonal]
            simp only [Matrix.mul_assoc]
  rw [hL, hR]

/-- Natural-number form of the exact cosine three-term recurrence:
$d((i + 2)\tau) + d(i\tau) = 2 C_\tau d((i + 1)\tau)$. -/
theorem waveRomCosineSol_three_term {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (tau : ℝ) (i : ℕ) :
    waveRomCosineSol S M hS hM b (((i + 2 : ℕ) : ℝ) * tau) +
      waveRomCosineSol S M hS hM b ((i : ℝ) * tau) =
      ((2 : ℝ) • waveRomCosineOp S M hS hM tau) *ᵥ
        waveRomCosineSol S M hS hM b (((i + 1 : ℕ) : ℝ) * tau) := by
  have h := waveRomCosineSol_three_term_int S M hS hM b tau (i + 1 : ℕ)
  simpa [Nat.cast_add, add_assoc] using h

/-- Exact Chebyshev polynomial identity $d(i\tau) = T_i(C_\tau) (M^{-1} b)$ for the cosine
wave-ROM trajectory. -/
theorem waveRomCosineSol_chebyshev {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (tau : ℝ) (i : ℕ) :
    waveRomCosineSol S M hS hM b ((i : ℝ) * tau) =
      Polynomial.aeval (waveRomCosineOp S M hS hM tau) (Polynomial.Chebyshev.T ℝ i) *ᵥ
        (M⁻¹ *ᵥ b) := by
  rw [waveRomCosineSol_apply]
  congr 1
  have hunit := (cosineBasis_isUnit S M hS hM).1
  rw [waveRomCosineOp_eq_conj_diagonal S M hS hM tau,
    Matrix.aeval_conj_diagonal hunit _ rfl (Polynomial.Chebyshev.T ℝ i),
    waveRomCosineOp_eq_conj_diagonal S M hS hM ((i : ℝ) * tau)]
  congr 1
  congr 1
  congr 1
  ext r
  rw [Polynomial.Chebyshev.T_real_cos]
  congr 1
  push_cast
  ring

private lemma exists_poly_interpolate_finset (s : Finset ℝ) (f : ℝ → ℝ) :
    ∃ P : Polynomial ℝ, ∀ x ∈ s, P.eval x = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Q, hQ⟩ := ih
    let L : Polynomial ℝ := ∏ b ∈ s, (Polynomial.X - Polynomial.C b)
    have hL_ne : L.eval a ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      rintro rfl
      exact ha hb
    refine ⟨Q + Polynomial.C ((f a - Q.eval a) / L.eval a) * L, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · simp [div_mul_cancel₀ _ hL_ne]
    · have hLx : L.eval x = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hxs (by simp)
      simp [hQ x hxs, hLx]

/-- At every step $k \in \mathbb{N}$, the span of the first $k + 1$ cosine wave-ROM snapshots
$\{d(0), d(\tau), \dots, d(k\tau)\}$ equals the order-$(k + 1)$ Krylov subspace
$\mathcal{K}_{k+1}(C_\tau, M^{-1} b)$. -/
theorem span_waveRomCosineSol_eq_krylovSubspace_cosineOp {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsSymm) (hM : M.PosDef) (b : Fin m → ℝ) (tau : ℝ) (k : ℕ) :
    Submodule.span ℝ
        (Set.range fun i : Fin (k + 1) ↦ waveRomCosineSol S M hS hM b ((i : ℝ) * tau)) =
      Module.End.krylovSubspace (waveRomCosineOp S M hS hM tau).mulVecLin (M⁻¹ *ᵥ b) (k + 1) := by
  set C := waveRomCosineOp S M hS hM tau
  set d0 := M⁻¹ *ᵥ b
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [waveRomCosineSol_chebyshev, aeval_mulVec_eq]
    change Polynomial.aeval C.mulVecLin (Polynomial.Chebyshev.T ℝ i) d0 ∈
      Module.End.krylovSubspace C.mulVecLin d0 (k + 1)
    rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT]
    refine ⟨Polynomial.Chebyshev.T ℝ i, Polynomial.mem_degreeLT.mpr ?_, rfl⟩
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by rw [Polynomial.Chebyshev.natDegree_T]; exact i.isLt))
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      set p := Polynomial.Chebyshev.T ℝ j
      have hdeg : p.natDegree = j := Polynomial.Chebyshev.natDegree_T ℝ j
      have hlead : p.leadingCoeff ≠ 0 := by
        rcases j with _ | j
        · simp [p]
        · rw [Polynomial.Chebyshev.leadingCoeff_T]
          positivity
      have hp_mem : waveRomCosineSol S M hS hM b ((j : ℝ) * tau) ∈
          Submodule.span ℝ
            (Set.range fun i : Fin (k + 1) ↦ waveRomCosineSol S M hS hM b ((i : ℝ) * tau)) :=
        Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      rw [waveRomCosineSol_chebyshev, aeval_mulVec_eq] at hp_mem
      have hp_split : p = Polynomial.monomial j p.leadingCoeff + p.eraseLead := by
        calc
          p = p.eraseLead + Polynomial.monomial p.natDegree p.leadingCoeff :=
              (Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff p).symm
          _ = Polynomial.monomial j p.leadingCoeff + p.eraseLead := by
              rw [hdeg, add_comm]
      have hp_mem' : (Polynomial.aeval C.mulVecLin
          (Polynomial.monomial j p.leadingCoeff + p.eraseLead)) d0 ∈
          Submodule.span ℝ
            (Set.range fun i : Fin (k + 1) ↦ waveRomCosineSol S M hS hM b ((i : ℝ) * tau)) := by
        simpa only [← hp_split] using hp_mem
      rw [map_add, LinearMap.add_apply, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply] at hp_mem'
      have herase_mem : Polynomial.aeval C.mulVecLin p.eraseLead d0 ∈
          Submodule.span ℝ
            (Set.range fun i : Fin (k + 1) ↦ waveRomCosineSol S M hS hM b ((i : ℝ) * tau)) := by
        refine aeval_mem_span_of_deg_le C d0 _ (fun r hrj ↦ ih r hrj (hrj.trans hj)) fun r hr ↦ ?_
        exact hdeg ▸ Polynomial.lt_natDegree_of_mem_eraseLead_support hr
      have hsmul_mem : p.leadingCoeff • (C.mulVecLin ^ j) d0 ∈
          Submodule.span ℝ
            (Set.range fun i : Fin (k + 1) ↦ waveRomCosineSol S M hS hM b ((i : ℝ) * tau)) := by
        simpa using Submodule.sub_mem _ hp_mem' herase_mem
      have hinv := Submodule.smul_mem _ p.leadingCoeff⁻¹ hsmul_mem
      rwa [smul_smul, inv_mul_cancel₀ hlead, one_smul] at hinv

/-- Non-aliased cyclic Krylov subspace equivalence: when $\mu_r \mapsto \cos(\tau\sqrt{\mu_r})$
is injective on the eigenvalues of $H = M^{-1/2} S M^{-1/2}$, the cyclic Krylov subspaces of
$C_\tau$ and $A = M^{-1} S$ generated by $M^{-1} b$ coincide. -/
theorem krylovSubmodule_waveRomCosineOp_eq {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.IsSymm)
    (hM : M.PosDef) (b : Fin m → ℝ) (tau : ℝ)
    (hinj : ∀ r s : Fin m,
      Real.cos (Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues r) * tau) =
        Real.cos (Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues s) * tau) →
        (transformedStiff_isHermitian hS hM).eigenvalues r =
          (transformedStiff_isHermitian hS hM).eigenvalues s) :
    Module.End.krylovSubmodule (waveRomCosineOp S M hS hM tau).mulVecLin (M⁻¹ *ᵥ b) =
      Module.End.krylovSubmodule (M⁻¹ * S).mulVecLin (M⁻¹ *ᵥ b) := by
  obtain ⟨W, μ, γ, hunit, hμ, hγ, hA_diag, hC_diag⟩ :
      ∃ (W : Matrix (Fin m) (Fin m) ℝ) (μ γ : Fin m → ℝ),
        IsUnit W ∧
        (∀ r, μ r = (transformedStiff_isHermitian hS hM).eigenvalues r) ∧
        (∀ r, γ r = Real.cos (Real.sqrt (μ r) * tau)) ∧
        M⁻¹ * S = W * Matrix.diagonal μ * W⁻¹ ∧
        waveRomCosineOp S M hS hM tau = W * Matrix.diagonal γ * W⁻¹ :=
    ⟨_, _, _, (cosineBasis_isUnit S M hS hM).1, fun _ ↦ rfl, fun _ ↦ rfl,
      inv_mul_stiff_eq_conj_diagonal S M hS hM,
      waveRomCosineOp_eq_conj_diagonal S M hS hM tau⟩
  have hCQ : ∃ Q : Polynomial ℝ, Polynomial.aeval (M⁻¹ * S) Q = waveRomCosineOp S M hS hM tau := by
    obtain ⟨Q, hQ⟩ := exists_poly_interpolate_finset (Finset.univ.image μ)
      (fun x ↦ Real.cos (Real.sqrt x * tau))
    refine ⟨Q, ?_⟩
    rw [Matrix.aeval_conj_diagonal hunit μ hA_diag Q, hC_diag]
    congr 1
    congr 1
    congr 1
    ext r
    rw [hQ (μ r) (Finset.mem_image_of_mem μ (Finset.mem_univ r)), hγ r]
  have hAP : ∃ P : Polynomial ℝ, Polynomial.aeval (waveRomCosineOp S M hS hM tau) P = M⁻¹ * S := by
    classical
    let invF : ℝ → ℝ := fun y ↦
      if h : ∃ r : Fin m, γ r = y then μ (Classical.choose h) else 0
    obtain ⟨P, hP⟩ := exists_poly_interpolate_finset (Finset.univ.image γ) invF
    refine ⟨P, ?_⟩
    rw [Matrix.aeval_conj_diagonal hunit γ hC_diag P, hA_diag]
    congr 1
    congr 1
    congr 1
    ext r
    have hmem : γ r ∈ Finset.univ.image γ := Finset.mem_image_of_mem γ (Finset.mem_univ r)
    rw [hP (γ r) hmem]
    have hex : ∃ s : Fin m, γ s = γ r := ⟨r, rfl⟩
    simp only [invF, hex, ↓reduceDIte]
    have hspec :
        Real.cos (Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues
          (Classical.choose hex)) * tau) =
        Real.cos (Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues r) * tau) := by
      rw [← hμ _, ← hμ r, ← hγ _, ← hγ r]
      exact Classical.choose_spec hex
    exact (hμ _).trans ((hinj _ r hspec).trans (hμ r).symm)
  rcases hCQ with ⟨Q, hQ⟩
  rcases hAP with ⟨P, hP⟩
  refine le_antisymm ?_ ?_
  · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    refine SetLike.mem_coe.mpr ?_
    change ((waveRomCosineOp S M hS hM tau).mulVecLin ^ j) (M⁻¹ *ᵥ b) ∈
      Module.End.krylovSubmodule (M⁻¹ * S).mulVecLin (M⁻¹ *ᵥ b)
    rw [← Polynomial.aeval_X_pow (R := ℝ), ← aeval_mulVec_eq, ← hQ, ← Polynomial.aeval_comp,
      aeval_mulVec_eq]
    exact Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr
      ⟨(Polynomial.X ^ j).comp Q, rfl⟩
  · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    refine SetLike.mem_coe.mpr ?_
    change ((M⁻¹ * S).mulVecLin ^ j) (M⁻¹ *ᵥ b) ∈
      Module.End.krylovSubmodule (waveRomCosineOp S M hS hM tau).mulVecLin (M⁻¹ *ᵥ b)
    rw [← Polynomial.aeval_X_pow (R := ℝ), ← aeval_mulVec_eq, ← hP, ← Polynomial.aeval_comp,
      aeval_mulVec_eq]
    exact Module.End.mem_krylovSubmodule_iff_exists_aeval.mpr
      ⟨(Polynomial.X ^ j).comp P, rfl⟩

/-- Non-aliased Krylov span equivalence for $m$ (or more) cosine wave-ROM snapshots:
under eigenvalue non-aliasing, for every $k$ with $m \le k + 1$,
$\mathrm{span}\{d(0), d(\tau), \dots, d(k\tau)\} = \mathcal{K}_{k+1}(M^{-1} S, M^{-1} b)$. -/
theorem span_waveRomCosineSol_eq_krylovSubspace {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.IsSymm) (hM : M.PosDef) (b : Fin m → ℝ) (tau : ℝ)
    (hinj : ∀ r s : Fin m,
      Real.cos (Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues r) * tau) =
        Real.cos (Real.sqrt ((transformedStiff_isHermitian hS hM).eigenvalues s) * tau) →
        (transformedStiff_isHermitian hS hM).eigenvalues r =
          (transformedStiff_isHermitian hS hM).eigenvalues s)
    {k : ℕ} (hk : m ≤ k + 1) :
    Submodule.span ℝ
        (Set.range fun i : Fin (k + 1) ↦ waveRomCosineSol S M hS hM b ((i : ℝ) * tau)) =
      Module.End.krylovSubspace (M⁻¹ * S).mulVecLin (M⁻¹ *ᵥ b) (k + 1) := by
  have hk_eq_submod : ∀ B : Matrix (Fin m) (Fin m) ℝ,
      Module.End.krylovSubspace B.mulVecLin (M⁻¹ *ᵥ b) (k + 1) =
        Module.End.krylovSubmodule B.mulVecLin (M⁻¹ *ᵥ b) := by
    intro B
    refine le_antisymm ?_ ?_
    · rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
      exact le_iSup (fun n ↦ Module.End.krylovSubspace B.mulVecLin (M⁻¹ *ᵥ b) n) (k + 1)
    · rw [← Module.End.krylovSubspace_finrank_eq_krylovSubmodule]
      refine Module.End.krylovSubspace_mono _ _ (le_trans ?_ hk)
      simpa using Submodule.finrank_le (Module.End.krylovSubmodule B.mulVecLin (M⁻¹ *ᵥ b))
  rw [span_waveRomCosineSol_eq_krylovSubspace_cosineOp S M hS hM b tau k,
    hk_eq_submod (waveRomCosineOp S M hS hM tau),
    krylovSubmodule_waveRomCosineOp_eq S M hS hM b tau hinj,
    hk_eq_submod (M⁻¹ * S)]

/-- One-dimensional disproof showing that $2 \cos(\tau) \ne 2 - \tau$ at $\tau = 1$, and hence
that the exact cosine wave-ROM propagator and the printed discrete leapfrog recurrence differ at the
first time step. -/
theorem cosine_fd_printed_coeff_counterexample :
    ∃ hM1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef,
      2 * Real.cos 1 ≠ 2 - 1 ∧
        waveRomCosineSol (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 Matrix.isSymm_one hM1
            (fun _ ↦ 1) ((1 : ℕ) * (1 : ℝ)) 0 ≠
          fdTimeStep ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1) 1
            ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ fun _ ↦ 1) 1 0 := by
  have hM1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      exact h0
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial,
      Matrix.one_apply_eq, mul_one]
    exact mul_self_pos.mpr hx0
  have hcos_gt : (1 : ℝ) / 2 < Real.cos 1 := by
    have hlt : (1 : ℝ) < Real.pi / 3 := by
      have hpi := Real.pi_gt_three
      linarith
    have hcos_mono := Real.cos_lt_cos_of_nonneg_of_le_pi zero_le_one
      (by linarith [Real.pi_pos]) hlt
    simpa [Real.cos_pi_div_three] using hcos_mono
  refine ⟨hM1, by linarith, ?_⟩
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (Matrix.one_mul (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hH_mat : posDefInvSqrt hM1 * 1 * posDefInvSqrt hM1 = 1 := by
    rw [Matrix.mul_one, posDefInvSqrt_mul_self, hinv1]
  generalize hH_def :
      transformedStiff_isHermitian (Matrix.isSymm_one (n := Fin 1) (α := ℝ)) hM1 = hH
  have hU0 :
      (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
        (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    have hU := congr_fun (congr_fun (unitary_mul_transpose_self hH.eigenvectorUnitary) 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] using hU
  have heig : hH.eigenvalues 0 = 1 := by
    have h00 := congr_fun (congr_fun hH_mat 0) 0
    have hspec := congr_fun (congr_fun hH.spectral_theorem 0) 0
    rw [hspec] at h00
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq,
      RCLike.ofReal_real_eq_id, Function.comp_apply, Function.id_def, Matrix.one_apply_eq] at h00
    change (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * hH.eigenvalues 0 *
        (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 at h00
    have hprod :
        hH.eigenvalues 0 *
          ((hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
          (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 1 := by
      linarith [h00]
    rw [hU0, mul_one] at hprod
    exact hprod
  have hmul : posDefInvSqrt hM1 *
      (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) *
      Matrix.diagonal (fun r ↦ Real.cos (Real.sqrt (hH.eigenvalues r) * ((1 : ℕ) * (1 : ℝ)))) *
      (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
      posDefSqrt hM1 =
      Matrix.diagonal (fun _ ↦ Real.cos 1) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hcos1 : Real.cos (Real.sqrt (hH.eigenvalues 0) * ((1 : ℕ) * (1 : ℝ))) = Real.cos 1 := by
      rw [heig, Real.sqrt_one, Nat.cast_one, mul_one, one_mul]
    change posDefInvSqrt hM1 0 0 * (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
        Real.cos (Real.sqrt (hH.eigenvalues 0) * ((1 : ℕ) * (1 : ℝ))) *
        (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * posDefSqrt hM1 0 0 =
      Real.cos 1
    rw [hcos1]
    have hM := congr_fun (congr_fun (posDefInvSqrt_mul_posDefSqrt hM1) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at hM
    generalize (hH.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = u0 at hU0 ⊢
    generalize posDefInvSqrt hM1 0 0 = a0 at hM ⊢
    generalize posDefSqrt hM1 0 0 = b0 at hM ⊢
    calc
      a0 * u0 * Real.cos 1 * u0 * b0 = (a0 * b0) * (u0 * u0) * Real.cos 1 := by ring
      _ = 1 * 1 * Real.cos 1 := by rw [hM, hU0]
      _ = Real.cos 1 := by ring
  have hstep1 : waveRomCosineSol (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 Matrix.isSymm_one hM1
      (fun _ ↦ 1) ((1 : ℕ) * (1 : ℝ)) 0 = Real.cos 1 := by
    rw [waveRomCosineSol_apply, waveRomCosineOp_def, hH_def, hmul]
    simp [Matrix.mulVec, hinv1]
  have hstep2 : fdTimeStep ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1) 1
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ fun _ ↦ 1) 1 0 = 1 / 2 := by
    simp [fdTimeStep_one, hinv1]
    norm_num
  rw [hstep1, hstep2]
  linarith

/-! ### 3. Sequential $M$-Gram-Schmidt vs. $M$-Lanczos equivalence -/

/-- Nested Krylov span property of the $M$-Lanczos basis: if $A Q = Q T$ with lower-Hessenberg
$T$ having nonzero subdiagonal entries and $q_0 = \alpha d_0$ ($\alpha \ne 0$), then for every
$k < m$, $\mathrm{span}\{q_0, \dots, q_k\} = \mathcal{K}_{k+1}(A, d_0)$. -/
theorem lanczos_span_eq_krylovSubspace {m : ℕ} (A Q T : Matrix (Fin m) (Fin m) ℝ)
    (hAQ : A * Q = Q * T)
    (hT_upper : ∀ i j : Fin m, i.val + 1 < j.val → T j i = 0)
    (hT_sub_ne : ∀ (i : ℕ) (hi : i + 1 < m), T ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ 0)
    (d0 : Fin m → ℝ) {α : ℝ} (hα : α ≠ 0) {hm : 0 < m}
    (hq0 : Q.col ⟨0, hm⟩ = α • d0) (k : ℕ) (hk : k < m) :
    Submodule.span ℝ ((fun j : Fin m ↦ Q.col j) '' Set.Iic ⟨k, hk⟩) =
      Module.End.krylovSubspace A.mulVecLin d0 (k + 1) := by
  have hcol_mul : ∀ i : Fin m, A *ᵥ Q.col i = ∑ r : Fin m, T r i • Q.col r := by
    intro i
    ext l
    have h := congr_fun (congr_fun hAQ l) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h
  induction k with
  | zero =>
    have hIic : Set.Iic (⟨0, hm⟩ : Fin m) = {⟨0, hm⟩} := by
      ext j
      simp [Fin.ext_iff, Fin.le_iff_val_le_val]
    rw [hIic, Set.image_singleton, hq0, Module.End.krylovSubspace_one,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 α hα)]
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_lt hk
    have ihk := ih hk_lt
    set ik : Fin m := ⟨k, hk_lt⟩
    set ik1 : Fin m := ⟨k + 1, hk⟩
    have hIic_split :
        ((fun j : Fin m ↦ Q.col j) '' Set.Iic ik1) =
          insert (Q.col ik1) ((fun j : Fin m ↦ Q.col j) '' Set.Iic ik) := by
      ext x
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_insert_iff, Fin.le_iff_val_le_val, ik, ik1]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.of_le_succ hj with hle | heq
        · exact Or.inr ⟨j, hle, rfl⟩
        · exact Or.inl (congrArg Q.col (Fin.ext heq))
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨ik1, le_rfl, rfl⟩
        · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
    have hkrylov_succ :
        Module.End.krylovSubspace A.mulVecLin d0 (k + 2) =
          Module.End.krylovSubspace A.mulVecLin d0 (k + 1) ⊔
            (Module.End.krylovSubspace A.mulVecLin d0 (k + 1)).map A.mulVecLin := by
      refine le_antisymm ?_ ?_
      · rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨_ | j, hj, rfl⟩
        · exact Submodule.mem_sup_left (Module.End.mem_krylovSubspace_self (Nat.succ_pos k))
        · refine Submodule.mem_sup_right ⟨(A.mulVecLin ^ j) d0,
            Module.End.pow_apply_mem_krylovSubspace A.mulVecLin d0 (Nat.lt_of_succ_lt_succ hj), ?_⟩
          dsimp only
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      · refine sup_le (Module.End.krylovSubspace_mono _ _ (Nat.le_succ (k + 1))) ?_
        rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
        exact Module.End.pow_apply_mem_krylovSubspace A.mulVecLin d0 (Nat.succ_lt_succ hj)
    rw [hIic_split, Submodule.span_insert, ihk, hkrylov_succ]
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ le_sup_left
      rw [Submodule.span_singleton_le_iff_mem]
      have hqk_mem : Q.col ik ∈ Module.End.krylovSubspace A.mulVecLin d0 (k + 1) := by
        rw [← ihk]
        exact Submodule.subset_span ⟨ik, Set.mem_Iic.mpr le_rfl, rfl⟩
      have hAqk_mem : A *ᵥ Q.col ik ∈ Module.End.krylovSubspace A.mulVecLin d0 (k + 2) := by
        rw [hkrylov_succ]
        exact Submodule.mem_sup_right ⟨Q.col ik, hqk_mem, rfl⟩
      have hsum_split : A *ᵥ Q.col ik =
          T ik1 ik • Q.col ik1 + ∑ r ∈ Finset.Iic ik, T r ik • Q.col r := by
        rw [hcol_mul ik]
        have hsub : Finset.Iic ik1 ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun r _ hr ↦ ?_)]
        · have hIic_eq : Finset.Iic ik1 = insert ik1 (Finset.Iic ik) := by
            ext r
            simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
              ik, ik1]
            omega
          have hnot_mem : ik1 ∉ Finset.Iic ik := by
            simp [Finset.mem_Iic, Fin.le_iff_val_le_val, ik, ik1]
          rw [hIic_eq, Finset.sum_insert hnot_mem]
        · simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, not_le, ik1] at hr
          rw [hT_upper ik r hr, zero_smul]
      have htail_mem : ∑ r ∈ Finset.Iic ik, T r ik • Q.col r ∈
          Module.End.krylovSubspace A.mulVecLin d0 (k + 2) := by
        rw [hkrylov_succ]
        refine Submodule.mem_sup_left ?_
        rw [← ihk]
        refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨r, Finset.mem_Iic.mp hr, rfl⟩
      have hsmul_mem : T ik1 ik • Q.col ik1 ∈
          Module.End.krylovSubspace A.mulVecLin d0 (k + 2) := by
        have hdiff := Submodule.sub_mem _ hAqk_mem htail_mem
        rw [hsum_split, add_sub_cancel_right] at hdiff
        exact hdiff
      have hsub_ne := hT_sub_ne k hk
      have hinv := Submodule.smul_mem _ (T ik1 ik)⁻¹ hsmul_mem
      rwa [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul, hkrylov_succ] at hinv
    · refine sup_le le_sup_right ?_
      rw [← ihk, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      change A *ᵥ Q.col j ∈
        (ℝ ∙ Q.col ik1) ⊔ Submodule.span ℝ ((fun r : Fin m ↦ Q.col r) '' Set.Iic ik)
      rw [hcol_mul j]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases hr : r.val ≤ k + 1
      · rcases Nat.of_le_succ hr with hle | heq
        · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span ⟨r, hle, rfl⟩
        · have hr_eq : r = ik1 := Fin.ext heq
          rw [hr_eq]
          exact Submodule.mem_sup_left
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      · push Not at hr
        have hj_le : j.val ≤ k := hj
        rw [hT_upper j r (by omega), zero_smul]
        exact Submodule.zero_mem _

private lemma orthonormal_eq_gramSchmidtNormed_of_nested_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (q d : Fin m → E)
    (hq : Orthonormal ℝ q) (hd : LinearIndependent ℝ d)
    (hspan : ∀ r : Fin m, Submodule.span ℝ (q '' Set.Iic r) = Submodule.span ℝ (d '' Set.Iic r))
    (i : Fin m) :
    (q i = InnerProductSpace.gramSchmidtNormed ℝ d i ∨
      q i = -InnerProductSpace.gramSchmidtNormed ℝ d i) ∧
      (0 < inner ℝ (q i) (d i) → q i = InnerProductSpace.gramSchmidtNormed ℝ d i) := by
  set g : Fin m → E := InnerProductSpace.gramSchmidtNormed ℝ d
  have hg_ortho : Orthonormal ℝ g := InnerProductSpace.gramSchmidtNormed_orthonormal hd
  have hspan_g_eq_q : ∀ r : Fin m,
      Submodule.span ℝ (g '' Set.Iic r) = Submodule.span ℝ (q '' Set.Iic r) := by
    intro r
    rw [InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iic, hspan r]
  have hqi_mem : q i ∈ Submodule.span ℝ (g '' Set.Iic i) := by
    rw [hspan_g_eq_q i]
    exact Submodule.subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hqi_ortho_lt : ∀ j : Fin m, j < i → inner ℝ (g j) (q i) = 0 := by
    intro j hji
    have hgj_mem : g j ∈ Submodule.span ℝ (q '' Set.Iic j) := by
      rw [← hspan_g_eq_q j]
      exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    have h_ortho : ∀ x ∈ Submodule.span ℝ (q '' Set.Iic j), inner ℝ x (q i) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, hrj, rfl⟩
        exact hq.2 (lt_of_le_of_lt hrj hji).ne
      | zero => exact inner_zero_left _
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]
    exact h_ortho (g j) hgj_mem
  have hqi_eq_smul : q i = inner ℝ (g i) (q i) • g i := by
    have hrange : g '' Set.Iic i = Set.range (fun j : Finset.Iic i ↦ g j.1) := by
      ext x
      simp
    rw [hrange, Finsupp.mem_span_range_iff_exists_finsupp] at hqi_mem
    rcases hqi_mem with ⟨c, hc_sum⟩
    have hcoeff : ∀ j : Finset.Iic i, c j = inner ℝ (g j.1) (q i) := by
      intro j
      rw [← hc_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), inner_sum]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, hg_ortho.1 j.1, one_pow, mul_one]
      · intro r _ hrj
        rw [inner_smul_right, hg_ortho.2 (Subtype.coe_ne_coe.mpr hrj.symm), mul_zero]
    let i0 : Finset.Iic i := ⟨i, Finset.mem_Iic.mpr le_rfl⟩
    rw [← hc_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
    · rw [hcoeff i0, inner_smul_right, real_inner_self_eq_norm_sq, hg_ortho.1 i, one_pow, mul_one]
    · intro j _ hji
      have hlt : j.1 < i := lt_of_le_of_ne (Finset.mem_Iic.mp j.2) (Subtype.coe_ne_coe.mpr hji)
      rw [hcoeff j, hqi_ortho_lt j.1 hlt, zero_smul]
  have hnorm_one : ‖q i‖ = 1 := hq.1 i
  have hinner_abs : |inner ℝ (g i) (q i)| = 1 := by
    have hn := congrArg norm hqi_eq_smul
    rw [hnorm_one, norm_smul, hg_ortho.1 i, mul_one, Real.norm_eq_abs] at hn
    exact hn.symm
  rcases abs_eq zero_le_one |>.mp hinner_abs with hpos_c | hneg_c
  · refine ⟨Or.inl (by rw [hqi_eq_smul, hpos_c, one_smul]), fun _ ↦ ?_⟩
    rw [hqi_eq_smul, hpos_c, one_smul]
  · refine ⟨Or.inr (by rw [hqi_eq_smul, hneg_c, neg_one_smul]), fun halign ↦ ?_⟩
    exfalso
    set gs := InnerProductSpace.gramSchmidt ℝ d i
    have hgs_ne : gs ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero i hd
    have hgs_norm_pos : 0 < ‖gs‖ := norm_pos_iff.mpr hgs_ne
    have hdi_decomp : d i = ‖gs‖ • g i +
        ∑ j ∈ Finset.Iio i, (ℝ ∙ InnerProductSpace.gramSchmidt ℝ d j).starProjection (d i) := by
      have h1 := InnerProductSpace.gramSchmidt_def' ℝ d i
      have h2 : InnerProductSpace.gramSchmidt ℝ d i = ‖gs‖ • g i := by
        change gs = ‖gs‖ • ((‖gs‖ : ℝ)⁻¹ • gs)
        rw [smul_smul, mul_inv_cancel₀ hgs_norm_pos.ne', one_smul]
      rw [h2] at h1
      exact h1
    have hproj_ortho : inner ℝ (q i)
        (∑ j ∈ Finset.Iio i,
          (ℝ ∙ InnerProductSpace.gramSchmidt ℝ d j).starProjection (d i)) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j < i := Finset.mem_Iio.mp hj
      have hpj_mem : (ℝ ∙ InnerProductSpace.gramSchmidt ℝ d j).starProjection (d i) ∈
          Submodule.span ℝ (q '' Set.Iic j) := by
        rw [← hspan_g_eq_q j, InnerProductSpace.span_gramSchmidtNormed,
          InnerProductSpace.span_gramSchmidt_Iic]
        have hmem_span : (ℝ ∙ InnerProductSpace.gramSchmidt ℝ d j).starProjection (d i) ∈
            ℝ ∙ InnerProductSpace.gramSchmidt ℝ d j := Submodule.coe_mem _
        rw [Submodule.mem_span_singleton] at hmem_span
        rcases hmem_span with ⟨c, hc⟩
        rw [← hc]
        exact Submodule.smul_mem _ c
          (InnerProductSpace.gramSchmidt_mem_span ℝ d (le_rfl : j ≤ j))
      rw [real_inner_comm]
      have h_ortho : ∀ x ∈ Submodule.span ℝ (q '' Set.Iic j), inner ℝ x (q i) = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨r, hrj, rfl⟩
          exact hq.2 (lt_of_le_of_lt hrj hji).ne
        | zero => exact inner_zero_left _
        | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
        | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]
      exact h_ortho _ hpj_mem
    have hinner_di : inner ℝ (q i) (d i) = -‖gs‖ := by
      rw [hdi_decomp, inner_add_right, hproj_ortho, add_zero, inner_smul_right, real_inner_comm,
        hneg_c]
      ring
    linarith

private lemma mInner_eq_dotProduct_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.PosDef) (x y : Fin m → ℝ) :
    @inner ℝ (Fin m → ℝ)
        (@InnerProductSpace.toInner ℝ (Fin m → ℝ) _
          (M.toNormedAddCommGroup hM).toSeminormedAddCommGroup
          (M.toInnerProductSpace hM.posSemidef)) x y =
      x ⬝ᵥ (M *ᵥ y) := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.1
  have hnorm_sq : ∀ z : Fin m → ℝ,
      @norm (Fin m → ℝ) (M.toNormedAddCommGroup hM).toNorm z *
        @norm (Fin m → ℝ) (M.toNormedAddCommGroup hM).toNorm z = z ⬝ᵥ (M *ᵥ z) := by
    intro z
    have hnonneg : 0 ≤ (M *ᵥ z) ⬝ᵥ star z := by
      rw [dotProduct_comm]
      exact hM.posSemidef.re_dotProduct_nonneg z
    have hnorm : @norm (Fin m → ℝ) (M.toNormedAddCommGroup hM).toNorm z =
        Real.sqrt ((M *ᵥ z) ⬝ᵥ star z) := rfl
    rw [hnorm, Real.mul_self_sqrt hnonneg, dotProduct_comm, star_trivial]
  rw [@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (Fin m → ℝ) (M.toNormedAddCommGroup hM).toSeminormedAddCommGroup
    (M.toInnerProductSpace hM.posSemidef) x y, hnorm_sq (x + y), hnorm_sq x, hnorm_sq y]
  have hyx : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    congr 1
    rw [← Matrix.vecMul_transpose, hsymm.eq]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hyx]
  ring

private lemma mOrthonormal_of_transpose_mul_mul_eq_one {m : ℕ}
    {M Q : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hQ : Qᵀ * M * Q = 1) :
    @Orthonormal ℝ (Fin m → ℝ) _
      (M.toNormedAddCommGroup hM).toSeminormedAddCommGroup
      (M.toInnerProductSpace hM.posSemidef) (Fin m) (fun i : Fin m ↦ Q.col i) := by
  rw [@orthonormal_iff_ite ℝ (Fin m → ℝ) _
    (M.toNormedAddCommGroup hM).toSeminormedAddCommGroup
    (M.toInnerProductSpace hM.posSemidef) (Fin m)]
  intro i j
  rw [mInner_eq_dotProduct_mulVec M hM]
  have hij := congr_fun (congr_fun hQ i) j
  have hdot : Q.col i ⬝ᵥ (M *ᵥ Q.col j) = (Qᵀ * M * Q) i j := by
    calc
      Q.col i ⬝ᵥ (M *ᵥ Q.col j)
        = ∑ a, Q a i * (∑ b, M a b * Q b j) := by
            simp [dotProduct, Matrix.mulVec, Matrix.col_apply]
      _ = ∑ b, (∑ a, Q a i * M a b) * Q b j := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
      _ = (Qᵀ * M * Q) i j := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hdot, hij, Matrix.one_apply]

/-- Sequential $M$-Gram-Schmidt vs. $M$-Lanczos equivalence: any $M$-orthonormal basis
$(q_0, \dots, q_{m-1})$ sharing nested Krylov subspaces with linearly independent snapshots
$(d_0, \dots, d_{m-1})$ agrees with sequential $M$-Gram-Schmidt orthonormalization up to signs,
and coincides identically whenever $q_i^\top M d_i > 0$. -/
theorem mGramSchmidt_eq_lanczos {m : ℕ} (A M Q : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef)
    (hQ : Qᵀ * M * Q = 1) (d0 : Fin m → ℝ) (d : Fin m → (Fin m → ℝ))
    (hd_li : LinearIndependent ℝ d)
    (hspan_Q : ∀ (k : ℕ) (hk : k < m),
      Submodule.span ℝ ((fun j : Fin m ↦ Q.col j) '' Set.Iic ⟨k, hk⟩) =
        Module.End.krylovSubspace A.mulVecLin d0 (k + 1))
    (hspan_d : ∀ (k : ℕ) (hk : k < m),
      Submodule.span ℝ (d '' Set.Iic ⟨k, hk⟩) =
        Module.End.krylovSubspace A.mulVecLin d0 (k + 1))
    (i : Fin m) :
    let g := @InnerProductSpace.gramSchmidtNormed ℝ (Fin m → ℝ) _
      (M.toNormedAddCommGroup hM) (M.toInnerProductSpace hM.posSemidef)
      (Fin m) _ _ d i
    (Q.col i = g ∨ Q.col i = -g) ∧
      (0 < Q.col i ⬝ᵥ (M *ᵥ d i) → Q.col i = g) := by
  have h := @orthonormal_eq_gramSchmidtNormed_of_nested_span
    (Fin m → ℝ) (M.toNormedAddCommGroup hM) (M.toInnerProductSpace hM.posSemidef)
    m (fun j : Fin m ↦ Q.col j) d
    (mOrthonormal_of_transpose_mul_mul_eq_one hM hQ) hd_li
    (fun r ↦ (hspan_Q r.val r.isLt).trans (hspan_d r.val r.isLt).symm) i
  refine ⟨h.1, fun halign ↦ h.2 ?_⟩
  rwa [mInner_eq_dotProduct_mulVec M hM]

end

end Papers.arxiv_2311_16367
