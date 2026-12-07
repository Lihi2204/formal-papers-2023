module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Van Vu, Tomotaka Kuwahara, Keiji Saito,
   "Optimal light cone for macroscopic particle transport in long-range systems: A quantum speed
   limit approach", arXiv:2307.01059 (v2), https://arxiv.org/abs/2307.01059, DOI:
   https://doi.org/10.22331/q-2024-09-25-1483. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01059.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Two-Site Bosonic State Transfer via Sylvester--Kac Diagonalization

Formalization of the two-site $M$-boson reduction, explicit Sylvester--Kac polynomial
diagonalization, pure-state transfer amplitudes, density-matrix conjugation, and von Neumann
quantum trajectories for Lemmas 1 and 3 (`lem:state.trans` and `lem:state.trans3`) of
`main.tex` (`arXiv:2307.01059v2`, Appendix `\label{app:method}`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `twoSiteConfig`, `twoSiteEquiv`, `mottKet`, `mottProj_isDensityMatrix`:
  two-site $M$-boson Fock basis identification `Fin (M + 1) ≃ FockConfig (Fin 2) M` and Mott
  basis kets/density projections.
- `twoSiteHop`, `twoSiteHopModel`, `twoSiteDensityTunneling`, `sylvesterSymMatrix`,
  `sylvesterKacMatrix`: two-site hopping and density-induced tunneling Hamiltonians and their
  tridiagonal Sylvester representations.
- `sylvesterRightEigMat`, `sylvesterLeftEigMat`:
  explicit left/right eigenvector matrices of the Sylvester--Kac matrix via generating polynomials
  $(1 + X)^{M - k} (1 - X)^k$.
- `lemma1_state_transfer`, `lemma1_vonNeumann_trajectory`:
  Lemma 1 (`lem:state.trans`): exact $|M - 1, 1\rangle \leftrightarrow |1, M - 1\rangle$ state
  transfer at $t = \pi / (2 J M)$ under the density-induced tunneling Hamiltonian.
- `lemma3_state_transfer`, `lemma3_vonNeumann_trajectory`, `lemma3_isVonNeumannEvolution`:
  Lemma 3 (`lem:state.trans3`): exact $|M - 1, 1\rangle \leftrightarrow |1, M - 1\rangle$ state
  transfer at $t = \pi / (2 J)$ under the two-site hopping Hamiltonian.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.01059v2`), Appendix
`\label{app:method}`, Lemma 1 and Lemma 3.

## Formalization Notes

See `README.md#formalization-notes` §2.1 (sign exponent in Eq. `\label{eq:prop.tmp7}`, leaving
modulus `1` unaffected).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01059

open Complex Filter Set
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Two-Site Fock Basis, Mott Kets, and Two-Site Hamiltonians -/

section TwoSiteBasis

/-- Two-site `M`-boson Mott configuration `|m, M - m⟩` indexed by `m : Fin (M + 1)`. -/
def twoSiteConfig (M : ℕ) (m : Fin (M + 1)) : FockConfig (Fin 2) M where
  occ i := if i = 0 then m.1 else M - m.1
  sum_eq := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, Fin.isValue, h10]
    have hm : m.1 ≤ M := Nat.lt_succ_iff.mp m.isLt
    omega

@[simp, grind =]
lemma twoSiteConfig_occ (M : ℕ) (m : Fin (M + 1)) (i : Fin 2) :
    (twoSiteConfig M m).occ i = if i = 0 then m.1 else M - m.1 := by rfl

/-- Canonical equivalence `Fin (M + 1) ≃ FockConfig (Fin 2) M` sending `m` to `|m, M - m⟩`. -/
def twoSiteEquiv (M : ℕ) : Fin (M + 1) ≃ FockConfig (Fin 2) M where
  toFun := twoSiteConfig M
  invFun v := ⟨v.occ 0, Nat.lt_succ_of_le (v.occ_le 0)⟩
  left_inv m := by ext; simp
  right_inv v := by
    ext i
    have hv : v.occ 0 + v.occ 1 = M := by simpa [Fin.sum_univ_two] using v.sum_eq
    fin_cases i
    · simp
    · simp; omega

@[simp]
lemma twoSiteEquiv_apply (M : ℕ) (m : Fin (M + 1)) :
    twoSiteEquiv M m = twoSiteConfig M m := by rfl

@[simp]
lemma twoSiteEquiv_symm_apply (M : ℕ) (v : FockConfig (Fin 2) M) :
    (twoSiteEquiv M).symm v = ⟨v.occ 0, Nat.lt_succ_of_le (v.occ_le 0)⟩ := by rfl

lemma twoSiteConfig_injective (M : ℕ) : Function.Injective (twoSiteConfig M) :=
  (twoSiteEquiv M).injective

lemma twoSiteConfig_hopConfig_zero_one {M : ℕ} (n : Fin (M + 1))
    (hn : 0 < (twoSiteConfig M n).occ 1) :
    FockConfig.hopConfig (twoSiteConfig M n) 0 1 (by decide) hn =
      twoSiteConfig M ⟨n.1 + 1, by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [twoSiteConfig_occ, h10, ↓reduceIte] at hn
        omega⟩ := by
  ext i
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i
  · simp
  · simp [h10]; omega

lemma twoSiteConfig_hopConfig_one_zero {M : ℕ} (n : Fin (M + 1))
    (hn : 0 < (twoSiteConfig M n).occ 0) :
    FockConfig.hopConfig (twoSiteConfig M n) 1 0 (by decide) hn =
      twoSiteConfig M ⟨n.1 - 1, by omega⟩ := by
  ext i
  fin_cases i
  · simp
  · simp; simp only [twoSiteConfig_occ, ↓reduceIte] at hn; omega

/-- Mott basis ket vector `|v⟩ : FockConfig Λ N → ℂ` equal to `1` at `v` and `0` elsewhere. -/
def mottKet {Λ : Type*} [Fintype Λ] {N : ℕ} (v : FockConfig Λ N) : FockConfig Λ N → ℂ :=
  Pi.single v 1

lemma mottKet_def {Λ : Type*} [Fintype Λ] {N : ℕ} (v : FockConfig Λ N) :
    mottKet v = Pi.single v 1 := by rfl

@[simp, grind =]
lemma mottKet_apply {Λ : Type*} [Fintype Λ] {N : ℕ} (v u : FockConfig Λ N) :
    mottKet v u = if u = v then 1 else 0 := by
  rw [mottKet_def, Pi.single_apply]

/-- Every Mott basis projection `mottProj v` is a valid quantum density matrix. -/
theorem mottProj_isDensityMatrix {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
    (v : FockConfig Λ N) : (mottProj v).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [mottProj_def, Matrix.posSemidef_diagonal_iff]
    intro u; split_ifs <;> simp
  · rw [mottProj_def, Matrix.trace_diagonal]; simp

end TwoSiteBasis

section TwoSiteHamiltonians

/-- Two-site bosonic hopping Hamiltonian `J (b₀† b₁ + b₁† b₀)` on `Fin 2`. -/
def twoSiteHop (J : ℝ) (M : ℕ) :
    Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
  (J : ℂ) • (bosonHop 0 1 + bosonHop 1 0)

lemma twoSiteHop_def (J : ℝ) (M : ℕ) :
    twoSiteHop J M = (J : ℂ) • (bosonHop 0 1 + bosonHop 1 0) := by rfl

theorem twoSiteHop_isHermitian (J : ℝ) (M : ℕ) : (twoSiteHop J M).IsHermitian := by
  rw [twoSiteHop_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_add, conjTranspose_bosonHop,
    conjTranspose_bosonHop, add_comm]

/-- `twoSiteHop J M` realized as a time-independent `LongRangeBoseHubbard (Fin 2) M` model. -/
def twoSiteHopModel (J : ℝ) (M : ℕ) : LongRangeBoseHubbard (Fin 2) M where
  hopping _ _ _ := J
  hopping_symm _ _ _ := rfl
  interaction _ := 0
  interaction_diag _ := (isDiagonalInMottBasis_iff _).2 ⟨fun _ ↦ 0, by simp⟩

lemma twoSiteHopModel_hamiltonian (J : ℝ) (M : ℕ) (t : ℝ) :
    (twoSiteHopModel J M).hamiltonian t = twoSiteHop J M := by
  rw [LongRangeBoseHubbard.hamiltonian_def, twoSiteHop_def]
  simp [twoSiteHopModel, Fin.sum_univ_two, Finset.sum_filter, smul_add]

/-- Two-site density-induced tunneling Hamiltonian from Lemma 1 (`lem:state.trans`):
`J (b₀† b₁ + b₁† b₀) + J (b₁† (n₀ + n₁) b₀ + b₀† (n₀ + n₁) b₁)`. -/
def twoSiteDensityTunneling (J : ℝ) (M : ℕ) :
    Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
  (J : ℂ) •
    (bosonHop (0 : Fin 2) (1 : Fin 2) + bosonHop (1 : Fin 2) (0 : Fin 2) +
      bosonCreate (1 : Fin 2) *
        (bosonNumber (Λ := Fin 2) (N := M - 1) 0 +
          bosonNumber (Λ := Fin 2) (N := M - 1) 1) *
        bosonAnnihil (0 : Fin 2) +
      bosonCreate (0 : Fin 2) *
        (bosonNumber (Λ := Fin 2) (N := M - 1) 0 +
          bosonNumber (Λ := Fin 2) (N := M - 1) 1) *
        bosonAnnihil (1 : Fin 2))

lemma twoSiteDensityTunneling_def (J : ℝ) (M : ℕ) :
    twoSiteDensityTunneling J M =
      (J : ℂ) •
        (bosonHop (0 : Fin 2) (1 : Fin 2) + bosonHop (1 : Fin 2) (0 : Fin 2) +
          bosonCreate (1 : Fin 2) *
            (bosonNumber (Λ := Fin 2) (N := M - 1) 0 +
              bosonNumber (Λ := Fin 2) (N := M - 1) 1) *
            bosonAnnihil (0 : Fin 2) +
          bosonCreate (0 : Fin 2) *
            (bosonNumber (Λ := Fin 2) (N := M - 1) 0 +
              bosonNumber (Λ := Fin 2) (N := M - 1) 1) *
            bosonAnnihil (1 : Fin 2)) := by rfl

theorem twoSiteDensityTunneling_isHermitian (J : ℝ) (M : ℕ) :
    (twoSiteDensityTunneling J M).IsHermitian := by
  rw [twoSiteDensityTunneling_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  have hN :
      (bosonNumber (Λ := Fin 2) (N := M - 1) 0 +
        bosonNumber (Λ := Fin 2) (N := M - 1) 1).IsHermitian :=
    (bosonNumber_isHermitian 0).add (bosonNumber_isHermitian 1)
  simp only [Matrix.conjTranspose_add, conjTranspose_bosonHop, Matrix.mul_assoc,
    Matrix.conjTranspose_mul, conjTranspose_bosonAnnihil, conjTranspose_bosonCreate, hN.eq]
  abel

theorem twoSiteDensityTunneling_eq_smul (J : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    twoSiteDensityTunneling J M = (M : ℂ) • twoSiteHop J M := by
  have hnum :
      bosonNumber (Λ := Fin 2) (N := M - 1) 0 + bosonNumber (Λ := Fin 2) (N := M - 1) 1 =
        ((M - 1 : ℕ) : ℂ) • (1 : Matrix _ _ ℂ) := by
    have hreg :
        regionNumber (Λ := Fin 2) (N := M - 1) Finset.univ =
          bosonNumber (Λ := Fin 2) (N := M - 1) 0 +
            bosonNumber (Λ := Fin 2) (N := M - 1) 1 := by
      rw [regionNumber_def, Fin.sum_univ_two]
    rw [← hreg, regionNumber_univ]
  rw [twoSiteDensityTunneling_def, twoSiteHop_def, hnum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← bosonHop_def]
  have hcast : (1 : ℂ) + ((M - 1 : ℕ) : ℂ) = (M : ℂ) := by norm_cast; omega
  rw [smul_comm (M : ℂ) (J : ℂ)]
  congr 1
  calc
    bosonHop (0 : Fin 2) 1 + bosonHop (1 : Fin 2) 0 +
        ((M - 1 : ℕ) : ℂ) • bosonHop (1 : Fin 2) 0 +
        ((M - 1 : ℕ) : ℂ) • bosonHop (0 : Fin 2) 1
      = (1 : ℂ) • (bosonHop 0 1 + bosonHop 1 0) +
          ((M - 1 : ℕ) : ℂ) • (bosonHop 0 1 + bosonHop 1 0) := by
        rw [one_smul, smul_add]; abel
    _ = (M : ℂ) • (bosonHop 0 1 + bosonHop 1 0) := by rw [← add_smul, hcast]

/-- Real symmetric tridiagonal Sylvester matrix `G` of size `(M + 1) × (M + 1)`. -/
def sylvesterSymMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun m n ↦
    if n.1 + 1 = m.1 then Real.sqrt ((m.1 : ℝ) * ((M - m.1 + 1 : ℕ) : ℝ))
    else if m.1 + 1 = n.1 then Real.sqrt (((m.1 + 1 : ℕ) : ℝ) * ((M - m.1 : ℕ) : ℝ))
    else 0

lemma sylvesterSymMatrix_def (M : ℕ) :
    sylvesterSymMatrix M =
      Matrix.of fun m n ↦
        if n.1 + 1 = m.1 then Real.sqrt ((m.1 : ℝ) * ((M - m.1 + 1 : ℕ) : ℝ))
        else if m.1 + 1 = n.1 then Real.sqrt (((m.1 + 1 : ℕ) : ℝ) * ((M - m.1 : ℕ) : ℝ))
        else 0 := by rfl

@[simp, grind =]
lemma sylvesterSymMatrix_apply (M : ℕ) (m n : Fin (M + 1)) :
    sylvesterSymMatrix M m n =
      if n.1 + 1 = m.1 then Real.sqrt ((m.1 : ℝ) * ((M - m.1 + 1 : ℕ) : ℝ))
      else if m.1 + 1 = n.1 then Real.sqrt (((m.1 + 1 : ℕ) : ℝ) * ((M - m.1 : ℕ) : ℝ))
      else 0 := by rfl

theorem sylvesterSymMatrix_isSymm (M : ℕ) : (sylvesterSymMatrix M).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, sylvesterSymMatrix_apply]
  have hm : m.1 ≤ M := Nat.lt_succ_iff.mp m.isLt
  have hn : n.1 ≤ M := Nat.lt_succ_iff.mp n.isLt
  by_cases h1 : n.1 + 1 = m.1
  · have h2 : ¬ m.1 + 1 = n.1 := by omega
    simp [h1, h2, show M - n.1 = M - m.1 + 1 by omega]
  · by_cases h2 : m.1 + 1 = n.1
    · simp [h1, h2, show M - m.1 = M - n.1 + 1 by omega]
    · simp [h1, h2]

theorem twoSiteHop_submatrix_twoSiteEquiv (J : ℝ) (M : ℕ) :
    (twoSiteHop J M).submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
      (J : ℂ) • (sylvesterSymMatrix M).map Complex.ofReal := by
  ext m n
  simp only [Matrix.submatrix_apply, twoSiteEquiv_apply, twoSiteHop_def, Matrix.smul_apply,
    Matrix.add_apply, Matrix.map_apply, sylvesterSymMatrix_apply, smul_eq_mul]
  congr 1
  have hm_le : m.1 ≤ M := Nat.lt_succ_iff.mp m.isLt
  have hn_le : n.1 ≤ M := Nat.lt_succ_iff.mp n.isLt
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have ht1 :
      bosonHop (Λ := Fin 2) (N := M) 0 1 (twoSiteConfig M m) (twoSiteConfig M n) =
        if n.1 + 1 = m.1 then
          (Real.sqrt ((m.1 : ℝ) * ((M - m.1 + 1 : ℕ) : ℝ)) : ℂ) else 0 := by
    rw [bosonHop_apply_ne (by decide)]
    by_cases hnm : n.1 + 1 = m.1
    · simp only [hnm, ↓reduceIte]; split_ifs with hv heq
      · simp only [twoSiteConfig_occ, Fin.isValue, h10, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        congr 2; rw [show M - n.1 = M - m.1 + 1 by omega, hnm]
      · exfalso; apply heq; rw [twoSiteConfig_hopConfig_zero_one n hv]
        congr 1; ext; exact hnm.symm
      · simp only [twoSiteConfig_occ, h10, ↓reduceIte] at hv; omega
    · simp only [hnm, ↓reduceIte]; split_ifs with hv heq
      · rw [twoSiteConfig_hopConfig_zero_one n hv] at heq
        exact absurd (congrArg Fin.val ((twoSiteConfig_injective M) heq)).symm hnm
      · rfl
      · rfl
  have ht2 :
      bosonHop (Λ := Fin 2) (N := M) 1 0 (twoSiteConfig M m) (twoSiteConfig M n) =
        if m.1 + 1 = n.1 then
          (Real.sqrt (((m.1 + 1 : ℕ) : ℝ) * ((M - m.1 : ℕ) : ℝ)) : ℂ) else 0 := by
    rw [bosonHop_apply_ne (by decide)]
    by_cases hmn : m.1 + 1 = n.1
    · simp only [hmn, ↓reduceIte]; split_ifs with hv heq
      · simp only [twoSiteConfig_occ, Fin.isValue, h10, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        congr 2; rw [show M - n.1 + 1 = M - m.1 by omega, ← hmn]; push_cast; ring
      · exfalso; apply heq; rw [twoSiteConfig_hopConfig_one_zero n hv]
        congr 1; ext; simp; omega
      · simp only [twoSiteConfig_occ, ↓reduceIte] at hv; omega
    · simp only [hmn, ↓reduceIte]; split_ifs with hv heq
      · rw [twoSiteConfig_hopConfig_one_zero n hv] at heq
        have hidx := congrArg Fin.val ((twoSiteConfig_injective M) heq)
        simp only [twoSiteConfig_occ, ↓reduceIte] at hv; change m.1 = n.1 - 1 at hidx; omega
      · rfl
      · rfl
  rw [ht1, ht2]
  by_cases h1 : n.1 + 1 = m.1
  · have h2 : ¬ m.1 + 1 = n.1 := by omega
    simp [h1, h2]
  · by_cases h2 : m.1 + 1 = n.1 <;> simp [h1, h2]

theorem twoSiteDensityTunneling_submatrix_twoSiteEquiv (J : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (twoSiteDensityTunneling J M).submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
      ((J * M : ℝ) : ℂ) • (sylvesterSymMatrix M).map Complex.ofReal := by
  ext m n
  rw [twoSiteDensityTunneling_eq_smul J hM, Matrix.submatrix_apply, Matrix.smul_apply,
    ← Matrix.submatrix_apply (twoSiteHop J M) (twoSiteEquiv M) (twoSiteEquiv M),
    twoSiteHop_submatrix_twoSiteEquiv]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  push_cast; ring

end TwoSiteHamiltonians

/-! ### 2. Sylvester--Kac Similarity and Polynomial Diagonalization -/

section SylvesterKac

/-- Nonsymmetric Sylvester--Kac tridiagonal matrix `G̃` of size `(M + 1) × (M + 1)`. -/
def sylvesterKacMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun m n ↦
    if n.1 + 1 = m.1 then ((M - m.1 + 1 : ℕ) : ℝ)
    else if m.1 + 1 = n.1 then ((m.1 + 1 : ℕ) : ℝ)
    else 0

lemma sylvesterKacMatrix_def (M : ℕ) :
    sylvesterKacMatrix M =
      Matrix.of fun m n ↦
        if n.1 + 1 = m.1 then ((M - m.1 + 1 : ℕ) : ℝ)
        else if m.1 + 1 = n.1 then ((m.1 + 1 : ℕ) : ℝ)
        else 0 := by rfl

@[simp, grind =]
lemma sylvesterKacMatrix_apply (M : ℕ) (m n : Fin (M + 1)) :
    sylvesterKacMatrix M m n =
      if n.1 + 1 = m.1 then ((M - m.1 + 1 : ℕ) : ℝ)
      else if m.1 + 1 = n.1 then ((m.1 + 1 : ℕ) : ℝ)
      else 0 := by rfl

/-- Diagonal similarity scale `γ_m = √(C(M, m))` intertwining `G` and `G̃`. -/
def sylvesterDiagScale (M : ℕ) (m : Fin (M + 1)) : ℝ := Real.sqrt (Nat.choose M m.1)

lemma sylvesterDiagScale_def (M : ℕ) (m : Fin (M + 1)) :
    sylvesterDiagScale M m = Real.sqrt (Nat.choose M m.1) := by rfl

lemma sylvesterDiagScale_pos (M : ℕ) (m : Fin (M + 1)) : 0 < sylvesterDiagScale M m :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp m.isLt)))

lemma sylvesterDiagScale_one_eq {M : ℕ} (hM : 1 ≤ M) :
    sylvesterDiagScale M ⟨1, by omega⟩ = sylvesterDiagScale M ⟨M - 1, by omega⟩ := by
  rw [sylvesterDiagScale_def, sylvesterDiagScale_def, ← Nat.choose_symm hM]

theorem diagonal_mul_sylvesterSymMatrix_mul_diagonal (M : ℕ) :
    Matrix.diagonal (sylvesterDiagScale M) * sylvesterSymMatrix M *
        Matrix.diagonal (fun n ↦ (sylvesterDiagScale M n)⁻¹) =
      sylvesterKacMatrix M := by
  ext m n
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, sylvesterSymMatrix_apply,
    sylvesterKacMatrix_apply]
  have hm_le : m.1 ≤ M := Nat.lt_succ_iff.mp m.isLt
  have hn_le : n.1 ≤ M := Nat.lt_succ_iff.mp n.isLt
  have hne : Real.sqrt (M.choose n.1 : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.choose_pos hn_le))
  by_cases h1 : n.1 + 1 = m.1
  · simp only [h1, ↓reduceIte]
    have hchoose := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq M n.1)
    push_cast at hchoose
    have hsub : M - n.1 = M - m.1 + 1 := by omega
    rw [sylvesterDiagScale_def, sylvesterDiagScale_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    have hrad :
        (M.choose m.1 : ℝ) * ((m.1 : ℝ) * ((M - m.1 + 1 : ℕ) : ℝ)) =
          (M.choose n.1 : ℝ) * ((M - m.1 + 1 : ℕ) : ℝ) ^ 2 := by
      have hcm : (M.choose m.1 : ℝ) = (M.choose (n.1 + 1) : ℝ) := by rw [h1]
      have hm_eq : (m.1 : ℝ) = (n.1 : ℝ) + 1 := by exact_mod_cast h1.symm
      have hsub_eq : ((M - n.1 : ℕ) : ℝ) = ((M - m.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
      rw [hcm, hm_eq, ← hsub_eq, ← mul_assoc, hchoose]; ring
    rw [hrad, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
      mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  · by_cases h2 : m.1 + 1 = n.1
    · simp only [h1, ↓reduceIte, h2]
      have hchoose := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq M m.1)
      push_cast at hchoose
      rw [sylvesterDiagScale_def, sylvesterDiagScale_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      have hrad :
          (M.choose m.1 : ℝ) * ((n.1 : ℝ) * ((M - m.1 : ℕ) : ℝ)) =
            (M.choose n.1 : ℝ) * ((n.1 : ℝ) ^ 2) := by
        rw [← h2]; push_cast; nlinarith [hchoose]
      rw [hrad, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
        mul_right_comm, mul_inv_cancel₀ hne, one_mul]
    · simp [h1, h2]

theorem sylvesterSymMatrix_eq_diagonal_mul_kac (M : ℕ) :
    sylvesterSymMatrix M =
      Matrix.diagonal (fun n ↦ (sylvesterDiagScale M n)⁻¹) * sylvesterKacMatrix M *
        Matrix.diagonal (sylvesterDiagScale M) := by
  have hL :
      Matrix.diagonal (fun n ↦ (sylvesterDiagScale M n)⁻¹) *
          Matrix.diagonal (sylvesterDiagScale M) = 1 := by
    ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [(sylvesterDiagScale_pos M i).ne']
    · simp [hij]
  rw [← diagonal_mul_sylvesterSymMatrix_mul_diagonal]
  calc
    sylvesterSymMatrix M = 1 * sylvesterSymMatrix M * 1 := by simp
    _ = (Matrix.diagonal (fun n ↦ (sylvesterDiagScale M n)⁻¹) *
          Matrix.diagonal (sylvesterDiagScale M)) * sylvesterSymMatrix M *
        (Matrix.diagonal (fun n ↦ (sylvesterDiagScale M n)⁻¹) *
          Matrix.diagonal (sylvesterDiagScale M)) := by rw [hL]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Right eigenvector matrix `R` of `sylvesterKacMatrix M`. -/
def sylvesterRightEigMat (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun m k ↦
    (((1 + Polynomial.X) ^ (M - k.1) * (1 - Polynomial.X) ^ k.1) : Polynomial ℝ).coeff m.1

lemma sylvesterRightEigMat_def (M : ℕ) :
    sylvesterRightEigMat M =
      Matrix.of fun m k ↦
        (((1 + Polynomial.X) ^ (M - k.1) * (1 - Polynomial.X) ^ k.1) : Polynomial ℝ).coeff
          m.1 := by rfl

@[simp, grind =]
lemma sylvesterRightEigMat_apply (M : ℕ) (m k : Fin (M + 1)) :
    sylvesterRightEigMat M m k =
      (((1 + Polynomial.X) ^ (M - k.1) * (1 - Polynomial.X) ^ k.1) : Polynomial ℝ).coeff
        m.1 := by rfl

/-- Left eigenvector matrix `L` of `sylvesterKacMatrix M` satisfying `R * L = 1` and
`L * R = 1`. -/
def sylvesterLeftEigMat (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun k m ↦
    (2 : ℝ)⁻¹ ^ M *
      (((1 - Polynomial.X) ^ m.1 * (1 + Polynomial.X) ^ (M - m.1)) : Polynomial ℝ).coeff k.1

lemma sylvesterLeftEigMat_def (M : ℕ) :
    sylvesterLeftEigMat M =
      Matrix.of fun k m ↦
        (2 : ℝ)⁻¹ ^ M *
          (((1 - Polynomial.X) ^ m.1 * (1 + Polynomial.X) ^ (M - m.1)) : Polynomial ℝ).coeff
            k.1 := by rfl

@[simp, grind =]
lemma sylvesterLeftEigMat_apply (M : ℕ) (k m : Fin (M + 1)) :
    sylvesterLeftEigMat M k m =
      (2 : ℝ)⁻¹ ^ M *
        (((1 - Polynomial.X) ^ m.1 * (1 + Polynomial.X) ^ (M - m.1)) : Polynomial ℝ).coeff
          k.1 := by rfl

private lemma one_add_X_mul_derivative_pow (n : ℕ) :
    (1 + Polynomial.X : Polynomial ℝ) * Polynomial.derivative ((1 + Polynomial.X) ^ n) =
      Polynomial.C (n : ℝ) * (1 + Polynomial.X) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_pow_succ, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, mul_one]
    push_cast; ring

private lemma one_sub_X_mul_derivative_pow (n : ℕ) :
    (1 - Polynomial.X : Polynomial ℝ) * Polynomial.derivative ((1 - Polynomial.X) ^ n) =
      -Polynomial.C (n : ℝ) * (1 - Polynomial.X) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_pow_succ, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub]
    push_cast; ring

private lemma sylvesterPoly_ode {M k : ℕ} (hk : k ≤ M) :
    (1 - Polynomial.X ^ 2 : Polynomial ℝ) *
        Polynomial.derivative ((1 + Polynomial.X) ^ (M - k) * (1 - Polynomial.X) ^ k) =
      (Polynomial.C ((M : ℝ) - 2 * (k : ℝ)) - Polynomial.C (M : ℝ) * Polynomial.X) *
        ((1 + Polynomial.X) ^ (M - k) * (1 - Polynomial.X) ^ k) := by
  rw [show (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (1 + Polynomial.X) * (1 - Polynomial.X) by ring, Polynomial.derivative_mul]
  calc
    (1 + Polynomial.X) * (1 - Polynomial.X) *
        (Polynomial.derivative ((1 + Polynomial.X) ^ (M - k)) * (1 - Polynomial.X) ^ k +
          (1 + Polynomial.X) ^ (M - k) * Polynomial.derivative ((1 - Polynomial.X) ^ k))
      = (1 - Polynomial.X) *
            ((1 + Polynomial.X) * Polynomial.derivative ((1 + Polynomial.X) ^ (M - k))) *
            (1 - Polynomial.X) ^ k +
          (1 + Polynomial.X) * (1 + Polynomial.X) ^ (M - k) *
            ((1 - Polynomial.X) * Polynomial.derivative ((1 - Polynomial.X) ^ k)) := by ring
    _ = ((1 - Polynomial.X) * Polynomial.C ((M - k : ℕ) : ℝ) -
            (1 + Polynomial.X) * Polynomial.C (k : ℝ)) *
          ((1 + Polynomial.X) ^ (M - k) * (1 - Polynomial.X) ^ k) := by
        rw [one_add_X_mul_derivative_pow, one_sub_X_mul_derivative_pow]; ring
    _ = _ := by
        rw [Nat.cast_sub hk]
        simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat]; ring

private lemma sylvesterPoly_natDegree_le {M a b : ℕ} (hab : a + b = M) :
    (((1 + Polynomial.X : Polynomial ℝ) ^ a * (1 - Polynomial.X) ^ b)).natDegree ≤ M := by
  have h1 : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)
  have h2 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)
  calc
    (((1 + Polynomial.X : Polynomial ℝ) ^ a * (1 - Polynomial.X) ^ b)).natDegree
      ≤ ((1 + Polynomial.X : Polynomial ℝ) ^ a).natDegree +
          ((1 - Polynomial.X : Polynomial ℝ) ^ b).natDegree := Polynomial.natDegree_mul_le
    _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
        · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)
    _ = M := by omega

/-- Exact diagonalization of `sylvesterKacMatrix M`: `G̃ R = R diag(M - 2k)`. -/
theorem sylvesterKacMatrix_mul_rightEigMat (M : ℕ) :
    sylvesterKacMatrix M * sylvesterRightEigMat M =
      sylvesterRightEigMat M * Matrix.diagonal (fun k ↦ (M : ℝ) - 2 * (k.1 : ℝ)) := by
  ext m k
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  let f : Polynomial ℝ := (1 + Polynomial.X) ^ (M - k.1) * (1 - Polynomial.X) ^ k.1
  have hk : k.1 ≤ M := Nat.lt_succ_iff.mp k.isLt
  have hm : m.1 ≤ M := Nat.lt_succ_iff.mp m.isLt
  have hdeg : f.natDegree ≤ M := sylvesterPoly_natDegree_le (by omega)
  have hode := congrArg (fun p : Polynomial ℝ ↦ p.coeff m.1) (sylvesterPoly_ode hk)
  have hL :
      ((1 - Polynomial.X ^ 2 : Polynomial ℝ) * Polynomial.derivative f).coeff m.1 =
        ((m.1 : ℝ) + 1) * f.coeff (m.1 + 1) -
          if 2 ≤ m.1 then ((m.1 - 1 : ℕ) : ℝ) * f.coeff (m.1 - 1) else 0 := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_derivative,
      Polynomial.coeff_X_pow_mul']
    split_ifs with h2
    · rw [Polynomial.coeff_derivative, show m.1 - 2 + 1 = m.1 - 1 by omega]
      have hc : ((m.1 - 2 : ℕ) : ℝ) + 1 = ((m.1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m.1 - 2 + 1 = m.1 - 1)
      rw [← hc]; ring
    · ring
  have hR :
      ((Polynomial.C ((M : ℝ) - 2 * (k.1 : ℝ)) - Polynomial.C (M : ℝ) * Polynomial.X) *
          f).coeff m.1 =
        ((M : ℝ) - 2 * (k.1 : ℝ)) * f.coeff m.1 -
          if 1 ≤ m.1 then (M : ℝ) * f.coeff (m.1 - 1) else 0 := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
    congr 1; cases hm0 : m.1 <;> simp [Polynomial.coeff_X_mul]
  change ((1 - Polynomial.X ^ 2 : Polynomial ℝ) * Polynomial.derivative f).coeff m.1 = _ at hode
  rw [hL, hR] at hode
  have hsum :
      ∑ n : Fin (M + 1), sylvesterKacMatrix M m n * sylvesterRightEigMat M n k =
        (if 1 ≤ m.1 then ((M - m.1 + 1 : ℕ) : ℝ) * f.coeff (m.1 - 1) else 0) +
          (if m.1 < M then ((m.1 + 1 : ℕ) : ℝ) * f.coeff (m.1 + 1) else 0) := by
    have hsplit : ∀ n : Fin (M + 1),
        sylvesterKacMatrix M m n * sylvesterRightEigMat M n k =
          (if n.1 + 1 = m.1 then ((M - m.1 + 1 : ℕ) : ℝ) * f.coeff n.1 else 0) +
            (if m.1 + 1 = n.1 then ((m.1 + 1 : ℕ) : ℝ) * f.coeff n.1 else 0) := fun n ↦ by
      rw [sylvesterKacMatrix_apply, sylvesterRightEigMat_apply]
      change (if n.1 + 1 = m.1 then _ else if m.1 + 1 = n.1 then _ else 0) * f.coeff n.1 = _
      by_cases h1 : n.1 + 1 = m.1
      · have h2 : ¬ m.1 + 1 = n.1 := by omega
        simp [h1, h2]
      · by_cases h2 : m.1 + 1 = n.1 <;> simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases hm1 : 1 ≤ m.1
      · simp only [hm1, ↓reduceIte]
        have heq := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin (M + 1))))
          ⟨m.1 - 1, by omega⟩ (Finset.mem_univ _)
          (f := fun n : Fin (M + 1) ↦
            if n.1 + 1 = m.1 then ((M - m.1 + 1 : ℕ) : ℝ) * f.coeff n.1 else 0)
          (fun n _ hn ↦ ite_eq_right_iff.mpr fun hnm ↦ absurd (Fin.ext (by simp; omega)) hn)
        simpa [Nat.sub_add_cancel hm1] using heq
      · simp only [hm1, ↓reduceIte]
        exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun hnm ↦ by omega
    · by_cases hmM : m.1 < M
      · simp only [hmM, ↓reduceIte]
        have heq := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin (M + 1))))
          ⟨m.1 + 1, by omega⟩ (Finset.mem_univ _)
          (f := fun n : Fin (M + 1) ↦
            if m.1 + 1 = n.1 then ((m.1 + 1 : ℕ) : ℝ) * f.coeff n.1 else 0)
          (fun n _ hn ↦ ite_eq_right_iff.mpr fun hmn ↦ absurd (Fin.ext (by simp; omega)) hn)
        simpa using heq
      · simp only [hmM, ↓reduceIte]
        exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun hmn ↦ by omega
  rw [hsum]
  change (if 1 ≤ m.1 then ((M - m.1 + 1 : ℕ) : ℝ) * f.coeff (m.1 - 1) else 0) +
      (if m.1 < M then ((m.1 + 1 : ℕ) : ℝ) * f.coeff (m.1 + 1) else 0) =
    f.coeff m.1 * ((M : ℝ) - 2 * (k.1 : ℝ))
  have htop :
      (if m.1 < M then ((m.1 + 1 : ℕ) : ℝ) * f.coeff (m.1 + 1) else 0) =
        ((m.1 : ℝ) + 1) * f.coeff (m.1 + 1) := by
    by_cases hmM : m.1 < M
    · simp [hmM]
    · have hcz : f.coeff (m.1 + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hmM, hcz]
  rw [htop]
  by_cases hm0 : m.1 = 0
  · simp [hm0] at hode ⊢; linarith
  · by_cases hm1 : m.1 = 1
    · simp only [hm1] at hode ⊢
      norm_num at hode ⊢
      rw [show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ M))]
      linarith
    · have h1m : 1 ≤ m.1 := by omega
      have h2m : 2 ≤ m.1 := by omega
      simp only [h1m, ↓reduceIte, h2m] at hode ⊢
      rw [show ((M - m.1 + 1 : ℕ) : ℝ) = (M : ℝ) - ((m.1 - 1 : ℕ) : ℝ) by
        rw [show M - m.1 + 1 = M - (m.1 - 1) by omega, Nat.cast_sub (by omega)]]
      linarith

private lemma sum_leftEigMat_smul_poly (M : ℕ) (m : Fin (M + 1)) :
    ∑ k : Fin (M + 1),
        sylvesterLeftEigMat M k m •
          ((1 + Polynomial.X : Polynomial ℝ) ^ (M - k.1) * (1 - Polynomial.X) ^ k.1) =
      Polynomial.X ^ m.1 := by
  let P : Polynomial ℝ := ∑ k : Fin (M + 1),
    sylvesterLeftEigMat M k m •
      ((1 + Polynomial.X : Polynomial ℝ) ^ (M - k.1) * (1 - Polynomial.X) ^ k.1)
  refine Polynomial.eq_of_infinite_eval_eq P (Polynomial.X ^ m.1) ?_
  have hinf : (Set.range fun n : ℕ ↦ (n : ℝ) + 1).Infinite :=
    Set.infinite_range_of_injective fun a b h ↦ Nat.cast_injective (add_right_cancel h)
  refine hinf.mono ?_
  rintro _ ⟨n, rfl⟩
  have h1x : 1 + ((n : ℝ) + 1) ≠ 0 := by positivity
  let ξ : ℝ := (1 - ((n : ℝ) + 1)) / (1 + ((n : ℝ) + 1))
  let Q : Polynomial ℝ := (1 - Polynomial.X) ^ m.1 * (1 + Polynomial.X) ^ (M - m.1)
  have hm : m.1 ≤ M := Nat.lt_succ_iff.mp m.isLt
  have hQdeg : Q.natDegree < M + 1 := by
    rw [show Q = (1 + Polynomial.X) ^ (M - m.1) * (1 - Polynomial.X) ^ m.1 by dsimp [Q]; ring]
    exact Nat.lt_succ_of_le (sylvesterPoly_natDegree_le (by omega))
  have hQeval : Q.eval ξ = ∑ k : Fin (M + 1), Q.coeff k.1 * ξ ^ k.1 := by
    rw [Polynomial.eval_eq_sum_range' hQdeg, ← Fin.sum_univ_eq_sum_range]
  have h1mξ : 1 - ξ = 2 * ((n : ℝ) + 1) / (1 + ((n : ℝ) + 1)) := by
    dsimp [ξ]; field_simp [h1x]; ring
  have h1pξ : 1 + ξ = 2 / (1 + ((n : ℝ) + 1)) := by
    dsimp [ξ]; field_simp [h1x]; ring
  have hQdirect :
      (2 : ℝ)⁻¹ ^ M * (1 + ((n : ℝ) + 1)) ^ M * Q.eval ξ = ((n : ℝ) + 1) ^ m.1 := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, h1mξ, h1pξ]
    have h2 : (2 : ℝ) ^ M = 2 ^ m.1 * 2 ^ (M - m.1) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have hx : (1 + ((n : ℝ) + 1)) ^ M =
        (1 + ((n : ℝ) + 1)) ^ m.1 * (1 + ((n : ℝ) + 1)) ^ (M - m.1) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    rw [inv_pow, h2, hx, mul_inv, div_pow, div_pow, mul_pow]
    field_simp [h1x]
  have hQsum :
      (2 : ℝ)⁻¹ ^ M * (1 + ((n : ℝ) + 1)) ^ M * Q.eval ξ = P.eval ((n : ℝ) + 1) := by
    rw [hQeval, Finset.mul_sum]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 ≤ M := Nat.lt_succ_iff.mp k.isLt
    have hx : (1 + ((n : ℝ) + 1)) ^ M =
        (1 + ((n : ℝ) + 1)) ^ (M - k.1) * (1 + ((n : ℝ) + 1)) ^ k.1 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sylvesterLeftEigMat_apply]
    rw [hx, div_pow]
    field_simp [h1x]
    ring
  rw [Set.mem_ofPred_eq, ← hQsum, hQdirect, Polynomial.eval_pow, Polynomial.eval_X]

theorem sylvesterRightEigMat_mul_leftEigMat (M : ℕ) :
    sylvesterRightEigMat M * sylvesterLeftEigMat M = 1 := by
  ext i m
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpoly := congrArg (fun p : Polynomial ℝ ↦ p.coeff i.1) (sum_leftEigMat_smul_poly M m)
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hpoly
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hpoly
  have hL :
      ∑ k : Fin (M + 1), sylvesterRightEigMat M i k * sylvesterLeftEigMat M k m =
        ∑ k : Fin (M + 1),
          sylvesterLeftEigMat M k m *
            (((1 + Polynomial.X : Polynomial ℝ) ^ (M - k.1) *
              (1 - Polynomial.X) ^ k.1).coeff i.1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [sylvesterRightEigMat_apply, mul_comm]
  rw [hL, hpoly]
  by_cases him : i = m
  · subst him; simp
  · have hval : i.1 ≠ m.1 := fun h ↦ him (Fin.ext h)
    simp [him, hval]

theorem sylvesterLeftEigMat_mul_rightEigMat (M : ℕ) :
    sylvesterLeftEigMat M * sylvesterRightEigMat M = 1 :=
  mul_eq_one_comm.mp (sylvesterRightEigMat_mul_leftEigMat M)

end SylvesterKac

/-! ### 3. Exponential Evaluation at `t = π / 2` and General Unitary State Transfer -/

section ExponentialAndUnitary

private lemma submatrix_pow_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Semiring R] (A : Matrix α α R) (e : β ≃ α) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, pow_succ]

lemma exp_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (e : β ≃ α) :
    (NormedSpace.exp A).submatrix e e = NormedSpace.exp (A.submatrix e e) := by
  ext i j
  rw [Matrix.submatrix_apply]
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq A (A.submatrix e e) (e i) (e j) i j
    (fun k ↦ by rw [submatrix_pow_equiv, Matrix.submatrix_apply])

private lemma coeff_one_add_X_pow_zero (n : ℕ) :
    ((1 + Polynomial.X : Polynomial ℝ) ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      add_zero, ih]

private lemma coeff_one_add_X_pow_one (n : ℕ) :
    ((1 + Polynomial.X : Polynomial ℝ) ^ n).coeff 1 = (n : ℝ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X, ih,
      coeff_one_add_X_pow_zero]
    push_cast; ring

private lemma coeff_one_sub_X_pow (n j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ n).coeff j = (-1 : ℝ) ^ j * (n.choose j : ℝ) := by
  induction n generalizing j with
  | zero => cases j <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub]
    cases j with
    | zero => rw [Polynomial.coeff_mul_X_zero, sub_zero, ih 0]; simp
    | succ j =>
      rw [Polynomial.coeff_mul_X, ih (j + 1), ih j, Nat.choose_succ_succ]
      push_cast; ring

private lemma sylvesterRightEigMat_one_apply {M : ℕ} (hM : 1 ≤ M) (k : Fin (M + 1)) :
    sylvesterRightEigMat M ⟨1, by omega⟩ k = (M : ℝ) - 2 * (k.1 : ℝ) := by
  rw [sylvesterRightEigMat_apply, Polynomial.mul_coeff_one, coeff_one_add_X_pow_zero,
    coeff_one_add_X_pow_one, coeff_one_sub_X_pow, coeff_one_sub_X_pow]
  have hk : k.1 ≤ M := Nat.lt_succ_iff.mp k.isLt
  rw [show ((M - k.1 : ℕ) : ℝ) = (M : ℝ) - (k.1 : ℝ) from Nat.cast_sub hk]
  simp only [pow_zero, one_mul, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, mul_one]
  ring

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem exp_sylvesterKacMatrix_pi_div_two {M : ℕ} (hM : 1 ≤ M) :
    NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) •
        (sylvesterKacMatrix M).map Complex.ofReal)
      ⟨1, by omega⟩ ⟨M - 1, by omega⟩ =
      Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) := by
  let R : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := (sylvesterRightEigMat M).map Complex.ofReal
  let L : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := (sylvesterLeftEigMat M).map Complex.ofReal
  let K : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := (sylvesterKacMatrix M).map Complex.ofReal
  let D : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    Matrix.diagonal fun k : Fin (M + 1) ↦ ((M : ℂ) - 2 * (k.1 : ℂ))
  have hRL : R * L = 1 := by
    rw [← map_ofReal_mul, sylvesterRightEigMat_mul_leftEigMat, map_ofReal_one]
  have hLR : L * R = 1 := by
    rw [← map_ofReal_mul, sylvesterLeftEigMat_mul_rightEigMat, map_ofReal_one]
  have hKR : K * R = R * D := by
    have h := congrArg (fun A : Matrix _ _ ℝ ↦ A.map Complex.ofReal)
      (sylvesterKacMatrix_mul_rightEigMat M)
    rw [map_ofReal_mul, map_ofReal_mul, Matrix.diagonal_map Complex.ofReal_zero] at h
    simpa [K, R, D] using h
  have hK : K = R * D * L := by
    calc K = K * (R * L) := by rw [hRL, Matrix.mul_one]
      _ = (K * R) * L := by rw [Matrix.mul_assoc]
      _ = R * D * L := by rw [hKR]
  let u : (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)ˣ := ⟨R, L, hRL, hLR⟩
  let c : ℂ := -Complex.I * (Real.pi / 2 : ℂ)
  have hexp : NormedSpace.exp (c • K) = R * NormedSpace.exp (c • D) * L := by
    have hcK :
        c • K = (u : Matrix _ _ ℂ) * (c • D) * ((u⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) := by
      change c • K = R * (c • D) * L; rw [Matrix.mul_smul, Matrix.smul_mul, hK]
    rw [hcK]; exact Matrix.exp_units_conj u (c • D)
  have hexpD :
      NormedSpace.exp (c • D) =
        Matrix.diagonal fun k : Fin (M + 1) ↦ Complex.exp (c * ((M : ℂ) - 2 * (k.1 : ℂ))) := by
    have hcD : c • D = Matrix.diagonal fun k : Fin (M + 1) ↦ c * ((M : ℂ) - 2 * (k.1 : ℂ)) := by
      ext i j; simp only [D, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hcD, Matrix.exp_diagonal]; congr 1; ext k; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hexp, hexpD, Matrix.mul_assoc, Matrix.mul_apply]
  let w : ℕ → ℝ := fun k ↦
    if k = 0 then ((M - 1).choose 0 : ℝ)
    else ((M - 1).choose k : ℝ) - ((M - 1).choose (k - 1) : ℝ)
  have hsum :
      ∑ k : Fin (M + 1),
          R ⟨1, by omega⟩ k *
            (Matrix.diagonal (fun k : Fin (M + 1) ↦
                Complex.exp (c * ((M : ℂ) - 2 * (k.1 : ℂ)))) * L)
              k ⟨M - 1, by omega⟩ =
        Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) *
          (((2 : ℝ)⁻¹ ^ M *
            ∑ k ∈ Finset.range (M + 1), ((M : ℝ) - 2 * (k : ℝ)) * w k : ℝ) : ℂ) := by
    simp_rw [Matrix.diagonal_mul]
    let g : ℕ → ℂ := fun k ↦
      if hk : k < M + 1 then
        R ⟨1, by omega⟩ ⟨k, hk⟩ *
          (Complex.exp (c * ((M : ℂ) - 2 * (k : ℂ))) * L ⟨k, hk⟩ ⟨M - 1, by omega⟩)
      else 0
    have hrew :
        (∑ k : Fin (M + 1),
            R ⟨1, by omega⟩ k *
              (Complex.exp (c * ((M : ℂ) - 2 * (k.1 : ℂ))) * L k ⟨M - 1, by omega⟩)) =
          ∑ k ∈ Finset.range (M + 1), g k := by
      rw [← Fin.sum_univ_eq_sum_range g]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      split_ifs with hk
      · rfl
      · exact absurd k.isLt hk
    rw [hrew, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (M + 1),
        g k =
          Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) *
            (((2 : ℝ)⁻¹ ^ M * (((M : ℝ) - 2 * (k : ℝ)) * w k) : ℝ) : ℂ) := by
      intro k hk_mem
      have hk_lt : k < M + 1 := Finset.mem_range.mp hk_mem
      simp only [g, hk_lt, ↓reduceDIte]
      have hR1 : R ⟨1, by omega⟩ ⟨k, hk_lt⟩ = (M : ℂ) - 2 * (k : ℂ) := by
        simp only [R, Matrix.map_apply, sylvesterRightEigMat_one_apply hM]; push_cast; rfl
      have hexp_k :
          Complex.exp (c * ((M : ℂ) - 2 * (k : ℂ))) =
            Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) * (-1 : ℂ) ^ k := by
        have harg : c * ((M : ℂ) - 2 * (k : ℂ)) =
            -Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ) + (k : ℕ) * (Real.pi * Complex.I) := by
          dsimp [c]; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hL1 :
          L ⟨k, hk_lt⟩ ⟨M - 1, by omega⟩ = (((2 : ℝ)⁻¹ ^ M * ((-1 : ℝ) ^ k * w k) : ℝ) : ℂ) := by
        simp only [L, Matrix.map_apply, sylvesterLeftEigMat_apply]
        congr 1
        rw [show M - (M - 1) = 1 by omega, pow_one, mul_add, mul_one, Polynomial.coeff_add]
        cases k with
        | zero => rw [Polynomial.coeff_mul_X_zero, add_zero, coeff_one_sub_X_pow]; simp [w]
        | succ k' =>
          rw [Polynomial.coeff_mul_X, coeff_one_sub_X_pow, coeff_one_sub_X_pow]
          simp only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, pow_succ (-1 : ℝ) k']
          ring
      rw [hR1, hexp_k, hL1]
      have hneg1 : (-1 : ℂ) ^ k * (((-1 : ℝ) ^ k : ℝ) : ℂ) = 1 := by
        push_cast; rw [← mul_pow]; simp
      calc
        ((M : ℂ) - 2 * (k : ℂ)) *
            (Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) * (-1 : ℂ) ^ k *
              (((2 : ℝ)⁻¹ ^ M * ((-1 : ℝ) ^ k * w k) : ℝ) : ℂ))
          = Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) *
              (((-1 : ℂ) ^ k * (((-1 : ℝ) ^ k : ℝ) : ℂ)) *
                (((2 : ℝ)⁻¹ ^ M * (((M : ℝ) - 2 * (k : ℝ)) * w k) : ℝ) : ℂ)) := by
            push_cast; ring
        _ = _ := by rw [hneg1, one_mul]
    rw [Finset.sum_congr rfl hterm]
    push_cast; simp_rw [← Finset.mul_sum]
  rw [hsum]
  have hreal_sum :
      (2 : ℝ)⁻¹ ^ M * ∑ k ∈ Finset.range (M + 1), ((M : ℝ) - 2 * (k : ℝ)) * w k = 1 := by
    have hsplit_term : ∀ k : ℕ,
        ((M : ℝ) - 2 * (k : ℝ)) * w k =
          ((M : ℝ) - 2 * (k : ℝ)) * ((M - 1).choose k : ℝ) -
            (if k = 0 then 0 else ((M : ℝ) - 2 * (k : ℝ)) * ((M - 1).choose (k - 1) : ℝ)) := by
      intro k; cases k <;> simp [w, mul_sub]
    simp_rw [hsplit_term, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ k ∈ Finset.range (M + 1), ((M : ℝ) - 2 * (k : ℝ)) * ((M - 1).choose k : ℝ) =
          ∑ k ∈ Finset.range M, ((M : ℝ) - 2 * (k : ℝ)) * ((M - 1).choose k : ℝ) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hsum2 :
        ∑ k ∈ Finset.range (M + 1),
            (if k = 0 then (0 : ℝ)
            else ((M : ℝ) - 2 * (k : ℝ)) * ((M - 1).choose (k - 1) : ℝ)) =
          ∑ k ∈ Finset.range M, ((M : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * ((M - 1).choose k : ℝ) := by
      rw [Finset.sum_range_succ']; simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    have hdiff : ∀ k : ℕ,
        ((M : ℝ) - 2 * (k : ℝ)) * ((M - 1).choose k : ℝ) -
            ((M : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * ((M - 1).choose k : ℝ) =
          2 * ((M - 1).choose k : ℝ) := fun k ↦ by push_cast; ring
    simp_rw [hdiff, ← Finset.mul_sum]
    have hm1 : (M - 1) + 1 = M := by omega
    have hchoose_sum : ∑ k ∈ Finset.range M, ((M - 1).choose k : ℝ) = (2 ^ (M - 1) : ℝ) := by
      rw [← hm1]; exact_mod_cast Nat.sum_range_choose (M - 1)
    rw [hchoose_sum, show (2 : ℝ) * (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ M by
      conv_rhs => rw [← hm1, pow_succ'], ← mul_pow]
    simp
  rw [hreal_sum]; simp

theorem exp_sylvesterSymMatrix_pi_div_two {M : ℕ} (hM : 1 ≤ M) :
    NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) •
        (sylvesterSymMatrix M).map Complex.ofReal)
      ⟨1, by omega⟩ ⟨M - 1, by omega⟩ =
      Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) ∧
    NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) •
        (sylvesterSymMatrix M).map Complex.ofReal)
      ⟨M - 1, by omega⟩ ⟨1, by omega⟩ =
      Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) := by
  let P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    Matrix.diagonal fun n ↦ (sylvesterDiagScale M n : ℂ)
  let Pinv : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    Matrix.diagonal fun n ↦ ((sylvesterDiagScale M n)⁻¹ : ℂ)
  have hPPinv : P * Pinv = 1 := by
    ext i j; simp only [P, Pinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_ne_zero.mpr (sylvesterDiagScale_pos M i).ne']
    · simp [hij]
  have hPinvP : Pinv * P = 1 := by
    ext i j; simp only [P, Pinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_ne_zero.mpr (sylvesterDiagScale_pos M i).ne']
    · simp [hij]
  let u : (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)ˣ := ⟨P, Pinv, hPPinv, hPinvP⟩
  let c : ℂ := -Complex.I * (Real.pi / 2 : ℂ)
  have hsim := congrArg (fun A : Matrix _ _ ℝ ↦ A.map Complex.ofReal)
    (sylvesterSymMatrix_eq_diagonal_mul_kac M)
  rw [map_ofReal_mul, map_ofReal_mul, Matrix.diagonal_map Complex.ofReal_zero,
    Matrix.diagonal_map Complex.ofReal_zero] at hsim
  have hexp :
      NormedSpace.exp (c • (sylvesterSymMatrix M).map Complex.ofReal) =
        Pinv * NormedSpace.exp (c • (sylvesterKacMatrix M).map Complex.ofReal) * P := by
    have hconj :
        c • (sylvesterSymMatrix M).map Complex.ofReal =
          ((u⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) *
            (c • (sylvesterKacMatrix M).map Complex.ofReal) * (u : Matrix _ _ ℂ) := by
      change c • (sylvesterSymMatrix M).map Complex.ofReal =
        Pinv * (c • (sylvesterKacMatrix M).map Complex.ofReal) * P
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simpa [P, Pinv, Function.comp_def] using congrArg (c • ·) hsim
    rw [hconj]; exact Matrix.exp_units_conj' u (c • (sylvesterKacMatrix M).map Complex.ofReal)
  have h1 :
      NormedSpace.exp (c • (sylvesterSymMatrix M).map Complex.ofReal)
        ⟨1, by omega⟩ ⟨M - 1, by omega⟩ =
        Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) := by
    rw [hexp, Matrix.mul_diagonal, Matrix.diagonal_mul, exp_sylvesterKacMatrix_pi_div_two hM,
      sylvesterDiagScale_one_eq hM]
    have hne : (sylvesterDiagScale M ⟨M - 1, by omega⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sylvesterDiagScale_pos M _).ne'
    field_simp [hne]
  have hsymm : (NormedSpace.exp (c • (sylvesterSymMatrix M).map Complex.ofReal)).IsSymm := by
    refine Matrix.IsSymm.exp ?_
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [(sylvesterSymMatrix_isSymm M).apply j i]
  have h2 :
      NormedSpace.exp (c • (sylvesterSymMatrix M).map Complex.ofReal)
        ⟨M - 1, by omega⟩ ⟨1, by omega⟩ =
        Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ)) := by
    have ht := congrArg (fun A : Matrix _ _ ℂ ↦ A ⟨M - 1, by omega⟩ ⟨1, by omega⟩) hsymm.eq
    rw [Matrix.transpose_apply] at ht; rw [← ht, h1]
  exact ⟨h1, h2⟩

theorem norm_exp_sylvesterSymMatrix_pi_div_two {M : ℕ} (hM : 1 ≤ M) :
    ‖NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) •
        (sylvesterSymMatrix M).map Complex.ofReal)
      ⟨1, by omega⟩ ⟨M - 1, by omega⟩‖ = 1 ∧
    ‖NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) •
        (sylvesterSymMatrix M).map Complex.ofReal)
      ⟨M - 1, by omega⟩ ⟨1, by omega⟩‖ = 1 := by
  obtain ⟨h1, h2⟩ := exp_sylvesterSymMatrix_pi_div_two hM
  have hnorm : ‖Complex.exp (-Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ))‖ = 1 := by
    rw [show -Complex.I * (Real.pi / 2 : ℂ) * (M : ℂ) =
        ((-(Real.pi / 2 * (M : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  exact ⟨h1 ▸ hnorm, h2 ▸ hnorm⟩

theorem exp_neg_I_smul_isUnitary {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = 1 ∧
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ = 1 := by
  have hconj :
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
        NormedSpace.exp (-((-Complex.I * (t : ℂ)) • H)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, ← neg_smul]
    congr 2; simp [Complex.conj_ofReal]
  rw [hconj]
  exact ⟨Matrix.exp_neg_mul_exp _, Matrix.exp_mul_exp_neg _⟩

theorem unitary_state_transfer_of_norm_apply_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) {u v : α} (hnorm : ‖U v u‖ = 1) :
    (∀ w : α, w ≠ v → U w u = 0) ∧
      U *ᵥ Pi.single u (1 : ℂ) = U v u • Pi.single v (1 : ℂ) ∧
      ‖(U *ᵥ Pi.single u (1 : ℂ)) v‖ = 1 ∧
      ‖star (Pi.single v (1 : ℂ)) ⬝ᵥ (U *ᵥ Pi.single u (1 : ℂ))‖ = 1 ∧
      U * Matrix.diagonal (fun x ↦ if x = u then (1 : ℂ) else 0) * Uᴴ =
        Matrix.diagonal (fun x ↦ if x = v then (1 : ℂ) else 0) := by
  have hcol : ∑ w : α, ‖U w u‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re (congrFun₂ hU u u)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h1
    have hterm : ∀ w : α, (Uᴴ u w * U w u).re = ‖U w u‖ ^ 2 := fun w ↦ by
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simpa only [hterm] using h1
  have herase : ∑ w ∈ Finset.univ.erase v, ‖U w u‖ ^ 2 = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun w ↦ ‖U w u‖ ^ 2) (Finset.mem_univ v)
    rw [hcol, hnorm, one_pow] at hsplit; linarith
  have hzero : ∀ w : α, w ≠ v → U w u = 0 := fun w hwv ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp herase w
        (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩)))
  have hmulVec : U *ᵥ Pi.single u (1 : ℂ) = U v u • Pi.single v (1 : ℂ) := by
    ext w
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv, hzero w hwv]
  have hket_norm : ‖(U *ᵥ Pi.single u (1 : ℂ)) v‖ = 1 := by
    rw [hmulVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, hnorm]
  have hdot_norm : ‖star (Pi.single v (1 : ℂ)) ⬝ᵥ (U *ᵥ Pi.single u (1 : ℂ))‖ = 1 := by
    have hdot : star (Pi.single v (1 : ℂ)) ⬝ᵥ (U *ᵥ Pi.single u (1 : ℂ)) = U v u := by
      rw [hmulVec, dotProduct_smul, smul_eq_mul]
      have hself : star (Pi.single v (1 : ℂ)) ⬝ᵥ Pi.single v (1 : ℂ) = 1 := by
        rw [dotProduct]; refine (Finset.sum_eq_single v ?_ (by simp)).trans (by simp)
        intro x _ hxv; simp [hxv]
      rw [hself, mul_one]
    rw [hdot, hnorm]
  refine ⟨hzero, hmulVec, hket_norm, hdot_norm, ?_⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hleft :
      ∑ x : α, (U * Matrix.diagonal fun x ↦ if x = u then (1 : ℂ) else 0) a x * Uᴴ x b =
        U a u * star (U b u) := by
    simp_rw [Matrix.mul_diagonal]
    refine (Finset.sum_eq_single u ?_ (by simp)).trans (by simp)
    intro x _ hxu; simp [hxu]
  rw [hleft]
  by_cases hav : a = v
  · subst hav
    by_cases hbv : a = b
    · subst hbv
      simp only [↓reduceIte]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    · simp [hbv, hzero b (Ne.symm hbv)]
  · simp [hav, hzero a hav]

section OperatorDeriv

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_unitary_conj_entry {α : Type*} [Fintype α] [DecidableEq α]
    (H ρ₀ : Matrix α α ℂ) (s : ℝ) (i j : α) :
    HasDerivAt
      (fun r : ℝ ↦
        (NormedSpace.exp (r • (-Complex.I • H)) * ρ₀ *
          NormedSpace.exp (r • (Complex.I • H))) i j)
      ((-Complex.I •
        (H *
          (NormedSpace.exp (s • (-Complex.I • H)) * ρ₀ *
            NormedSpace.exp (s • (Complex.I • H))) -
          (NormedSpace.exp (s • (-Complex.I • H)) * ρ₀ *
            NormedSpace.exp (s • (Complex.I • H))) * H)) i j) s := by
  let F : ℝ → Matrix α α ℂ := fun r ↦
    NormedSpace.exp (r • (-Complex.I • H)) * ρ₀ * NormedSpace.exp (r • (Complex.I • H))
  let F' : Matrix α α ℂ := -Complex.I • (H * F s - F s * H)
  have hdL := hasDerivAt_exp_smul_const' (-Complex.I • H) s
  have hdR := hasDerivAt_exp_smul_const (Complex.I • H) s
  have hop : HasDerivAt F F' s :=
    (((hdL.mul_const ρ₀).mul hdR).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
      dsimp only [F, F']
      simp only [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
        smul_sub]
      abel)
  have hop' := hasDerivAt_iff_tendsto.mp hop
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hop'
    (fun _ ↦ by positivity) (fun r ↦ ?_)
  exact mul_le_mul_of_nonneg_left
    (Matrix.norm_apply_le_linfty_opNorm (F r - F s - (r - s) • F') i j) (by positivity)

end OperatorDeriv

theorem hasDerivAt_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (ρ₀ : Matrix α α ℂ) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • H) * ρ₀ *
          (NormedSpace.exp ((-Complex.I * (r : ℂ)) • H))ᴴ)
      (-Complex.I •
        (H *
          (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * ρ₀ *
            (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))ᴴ) -
          (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * ρ₀ *
            (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))ᴴ) * H)) s := by
  have hL : ∀ r : ℝ, (-Complex.I * (r : ℂ)) • H = r • (-Complex.I • H) := fun r ↦ by
    ext a b; simp [Complex.real_smul]; ring
  have hR : ∀ r : ℝ, (NormedSpace.exp ((-Complex.I * (r : ℂ)) • H))ᴴ =
      NormedSpace.exp (r • (Complex.I • H)) := fun r ↦ by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1; ext a b; simp [Complex.real_smul, Complex.conj_ofReal]; ring
  simp_rw [hR, hL]
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  exact hasDerivAt_unitary_conj_entry H ρ₀ s i j

end ExponentialAndUnitary

/-! ### 4. Main State-Transfer Theorems (Lemma 1 & Lemma 3) -/

section MainTheorems

private lemma twoSiteTransfer_of_submatrix_eq {M : ℕ}
    {H : Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ}
    (hH : H.IsHermitian) (hM : 1 ≤ M) {t c : ℝ} (htc : t * c = Real.pi / 2)
    (hsub : H.submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
      (c : ℂ) • (sylvesterSymMatrix M).map Complex.ofReal) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨M - 1, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨1, by omega⟩
    let U : Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖(U *ᵥ mottKet u) v‖ = 1 ∧ ‖(U *ᵥ mottKet v) u‖ = 1 ∧
      ‖star (mottKet v) ⬝ᵥ (U *ᵥ mottKet u)‖ = 1 ∧
      ‖star (mottKet u) ⬝ᵥ (U *ᵥ mottKet v)‖ = 1 ∧
      U * mottProj u * Uᴴ = mottProj v ∧ U * mottProj v * Uᴴ = mottProj u := by
  intro u v U
  have hunit := exp_neg_I_smul_isUnitary hH t
  have hsub_smul :
      ((-Complex.I * (t : ℂ)) • H).submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
        (-Complex.I * (Real.pi / 2 : ℂ)) • (sylvesterSymMatrix M).map Complex.ofReal := by
    ext m n
    rw [Matrix.submatrix_apply, Matrix.smul_apply,
      ← Matrix.submatrix_apply H (twoSiteEquiv M) (twoSiteEquiv M), hsub]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [← mul_assoc]
    congr 1
    calc
      -Complex.I * (t : ℂ) * (c : ℂ) = -Complex.I * ((t * c : ℝ) : ℂ) := by push_cast; ring
      _ = -Complex.I * (Real.pi / 2 : ℂ) := by rw [htc]; push_cast; rfl
  have hexp_sub :
      U.submatrix (twoSiteEquiv M) (twoSiteEquiv M) =
        NormedSpace.exp ((-Complex.I * (Real.pi / 2 : ℂ)) •
          (sylvesterSymMatrix M).map Complex.ofReal) := by
    dsimp [U]; rw [exp_submatrix_equiv, hsub_smul]
  obtain ⟨hnorm_uv, hnorm_vu⟩ := norm_exp_sylvesterSymMatrix_pi_div_two hM
  have hUvu : ‖U v u‖ = 1 := by
    have he := congrArg (fun A : Matrix _ _ ℂ ↦ A ⟨1, by omega⟩ ⟨M - 1, by omega⟩) hexp_sub
    rw [Matrix.submatrix_apply, twoSiteEquiv_apply, twoSiteEquiv_apply] at he
    exact (congrArg norm he).trans hnorm_uv
  have hUuv : ‖U u v‖ = 1 := by
    have he := congrArg (fun A : Matrix _ _ ℂ ↦ A ⟨M - 1, by omega⟩ ⟨1, by omega⟩) hexp_sub
    rw [Matrix.submatrix_apply, twoSiteEquiv_apply, twoSiteEquiv_apply] at he
    exact (congrArg norm he).trans hnorm_vu
  have htr_uv := unitary_state_transfer_of_norm_apply_eq_one hunit.1 hUvu
  have htr_vu := unitary_state_transfer_of_norm_apply_eq_one hunit.1 hUuv
  simp only [← mottKet_def, ← mottProj_def] at htr_uv htr_vu
  exact ⟨hunit.1, hunit.2, htr_uv.2.2.1, htr_vu.2.2.1,
    htr_uv.2.2.2.1, htr_vu.2.2.2.1, htr_uv.2.2.2.2, htr_vu.2.2.2.2⟩

/-- **Lemma 1** (`lem:state.trans`): For any `M ≥ 3` and `J ≠ 0`, the two-site density-induced
tunneling Hamiltonian `twoSiteDensityTunneling J M` accomplishes the state transformation
`|M - 1, 1⟩ ↔ |1, M - 1⟩` at time `t = π / (2 J M)`. -/
theorem lemma1_state_transfer {J : ℝ} (hJ : J ≠ 0) {M : ℕ} (hM : 3 ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨M - 1, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨1, by omega⟩
    let t : ℝ := Real.pi / (2 * J * M)
    let U : Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoSiteDensityTunneling J M)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖(U *ᵥ mottKet u) v‖ = 1 ∧ ‖(U *ᵥ mottKet v) u‖ = 1 ∧
      ‖star (mottKet v) ⬝ᵥ (U *ᵥ mottKet u)‖ = 1 ∧
      ‖star (mottKet u) ⬝ᵥ (U *ᵥ mottKet v)‖ = 1 ∧
      U * mottProj u * Uᴴ = mottProj v ∧ U * mottProj v * Uᴴ = mottProj u := by
  have hM1 : 1 ≤ M := by omega
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact twoSiteTransfer_of_submatrix_eq (twoSiteDensityTunneling_isHermitian J M) hM1
    (c := J * M) (by field_simp [hJ, hM0])
    (twoSiteDensityTunneling_submatrix_twoSiteEquiv J hM1)

/-- Explicit density-matrix von Neumann trajectory for Lemma 1 (`lem:state.trans`) carrying
`mottProj |M - 1, 1⟩` to `mottProj |1, M - 1⟩` at `t = π / (2 J M)`. -/
theorem lemma1_vonNeumann_trajectory {J : ℝ} (hJ : J ≠ 0) {M : ℕ} (hM : 3 ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨M - 1, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨1, by omega⟩
    let H := twoSiteDensityTunneling J M
    let ρ : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ := fun s ↦
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * mottProj u *
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))ᴴ
    (∀ s : ℝ, (ρ s).IsDensityMatrix) ∧
      (∀ s : ℝ, HasDerivAt ρ (-Complex.I • (H * ρ s - ρ s * H)) s) ∧
      ρ 0 = mottProj u ∧
      ρ (Real.pi / (2 * J * M)) = mottProj v := by
  intro u v H ρ
  have hH := twoSiteDensityTunneling_isHermitian J M
  have hρ0 := mottProj_isDensityMatrix u
  have hmain := lemma1_state_transfer hJ hM
  refine ⟨fun s ↦ hρ0.conj_of_conjTranspose_mul_self (exp_neg_I_smul_isUnitary hH s).1,
    fun s ↦ hasDerivAt_unitary_conj hH (mottProj u) s, by simp [ρ], hmain.2.2.2.2.2.2.1⟩

/-- **Lemma 3** (`lem:state.trans3`): For any `M ≥ 3` and `J ≠ 0`, the two-site hopping
Hamiltonian `twoSiteHop J M = J (b₀† b₁ + b₁† b₀)` accomplishes the state transformation
`|M - 1, 1⟩ ↔ |1, M - 1⟩` at time `t = π / (2 J)`. -/
theorem lemma3_state_transfer {J : ℝ} (hJ : J ≠ 0) {M : ℕ} (hM : 3 ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨M - 1, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨1, by omega⟩
    let t : ℝ := Real.pi / (2 * J)
    let U : Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • twoSiteHop J M)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖(U *ᵥ mottKet u) v‖ = 1 ∧ ‖(U *ᵥ mottKet v) u‖ = 1 ∧
      ‖star (mottKet v) ⬝ᵥ (U *ᵥ mottKet u)‖ = 1 ∧
      ‖star (mottKet u) ⬝ᵥ (U *ᵥ mottKet v)‖ = 1 ∧
      U * mottProj u * Uᴴ = mottProj v ∧ U * mottProj v * Uᴴ = mottProj u := by
  exact twoSiteTransfer_of_submatrix_eq (twoSiteHop_isHermitian J M) (by omega)
    (c := J) (by field_simp [hJ]) (twoSiteHop_submatrix_twoSiteEquiv J M)

/-- Explicit density-matrix von Neumann trajectory for Lemma 3 (`lem:state.trans3`) carrying
`mottProj |M - 1, 1⟩` to `mottProj |1, M - 1⟩` at `t = π / (2 J)`. -/
theorem lemma3_vonNeumann_trajectory {J : ℝ} (hJ : J ≠ 0) {M : ℕ} (hM : 3 ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨M - 1, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨1, by omega⟩
    let H := twoSiteHop J M
    let ρ : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ := fun s ↦
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * mottProj u *
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))ᴴ
    (∀ s : ℝ, (ρ s).IsDensityMatrix) ∧
      (∀ s : ℝ, HasDerivAt ρ (-Complex.I • (H * ρ s - ρ s * H)) s) ∧
      ρ 0 = mottProj u ∧
      ρ (Real.pi / (2 * J)) = mottProj v := by
  intro u v H ρ
  have hH := twoSiteHop_isHermitian J M
  have hρ0 := mottProj_isDensityMatrix u
  have hmain := lemma3_state_transfer hJ hM
  refine ⟨fun s ↦ hρ0.conj_of_conjTranspose_mul_self (exp_neg_I_smul_isUnitary hH s).1,
    fun s ↦ hasDerivAt_unitary_conj hH (mottProj u) s, by simp [ρ], hmain.2.2.2.2.2.2.1⟩

/-- `IsVonNeumannEvolution` realization of Lemma 3 (`lem:state.trans3`) on `[0, π / (2 J)]`
for `0 < J`. -/
theorem lemma3_isVonNeumannEvolution {J : ℝ} (hJ : 0 < J) {M : ℕ} (hM : 3 ≤ M) :
    let u : FockConfig (Fin 2) M := twoSiteConfig M ⟨M - 1, by omega⟩
    let v : FockConfig (Fin 2) M := twoSiteConfig M ⟨1, by omega⟩
    let t : ℝ := Real.pi / (2 * J)
    let ρ : ℝ → Matrix (FockConfig (Fin 2) M) (FockConfig (Fin 2) M) ℂ := fun s ↦
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • twoSiteHop J M) * mottProj u *
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • twoSiteHop J M))ᴴ
    IsVonNeumannEvolution (twoSiteHopModel J M) ρ t ∧ ρ 0 = mottProj u ∧ ρ t = mottProj v := by
  intro u v t ρ
  have htraj := lemma3_vonNeumann_trajectory hJ.ne' hM
  refine ⟨⟨fun s _ ↦ htraj.1 s, fun s _ ↦ ?_, fun _ _ ↦ continuousOn_const⟩, htraj.2.2⟩
  rw [twoSiteHopModel_hamiltonian]
  exact htraj.2.1 s

end MainTheorems

end Papers.arxiv_2307_01059
