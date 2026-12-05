module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Physics Claire Kluber, "Trotterization in
   Quantum Theory", arXiv:2310.13296 (v1), https://arxiv.org/abs/2310.13296. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2310_13296.TrotterFormula
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Applications: Spectral Diagonalization, Matrix Trotterization, and Euler Limits

Formalizes Section 3 (`main.tex:238-260`):

* `Papers.«arxiv-2310.13296».hermitian_pow_spectral` and `hermitian_exp_spectral`: spectral
  diagonalization $A = U D U^\dagger$, $A^m = U D^m U^\dagger$, and $e^A = U e^D U^\dagger$
  (Equation `(14)`, `\label{eq:slow}`, `main.tex:239-242`).
* `Papers.«arxiv-2310.13296».tendsto_trotter_exp_mul_exp`,
  `Papers.«arxiv-2310.13296».one_add_mul_one_add_eq`,
  `Papers.«arxiv-2310.13296».tendsto_trotter_firstOrder_prod`, and
  `Papers.«arxiv-2310.13296».tendsto_trotter_euler_sum`: Banach-algebra Lie–Trotter and
  first-order Euler product formulas (`main.tex:245-255`).
* `Papers.«arxiv-2310.13296».matrix_tendsto_trotter_exp`,
  `Papers.«arxiv-2310.13296».matrix_tendsto_trotter_firstOrder_prod`, and
  `Papers.«arxiv-2310.13296».matrix_tendsto_trotter_euler_sum`: finite-dimensional $n \times n$
  complex matrix specializations (`main.tex:245-255`).
* `Papers.«arxiv-2310.13296».real_exp_eq_lim_one_add_div_pow`: real Euler exponential limit
  $e^x = \lim_{n \to \infty} (1 + x / n)^n$ (`main.tex:258`).
-/

public section

namespace Papers.arxiv_2310_13296

open Matrix Filter
open scoped Matrix Topology

noncomputable section

section SpectralDiagonalization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral decomposition of a Hermitian matrix (`main.tex:239`):
`A = U * D * Uᴴ` where `U = hA.eigenvectorUnitary` is unitary and
`D = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))`. -/
theorem hermitian_spectral_decomp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem

/-- Powers of a diagonalized Hermitian matrix (`main.tex:239`):
`A ^ m = U * D ^ m * Uᴴ` for every `m : ℕ`. -/
theorem hermitian_pow_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) (m : ℕ) :
    A ^ m = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) ^ m *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU_mul : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_mul' : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose] using h
  induction m with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    exact hU_mul.symm
  | succ m ih =>
    have hdecomp := hermitian_spectral_decomp hA
    calc A ^ (m + 1) = A ^ m * A := pow_succ A m
      _ = (U * D ^ m * Uᴴ) * (U * D * Uᴴ) := by
          rw [ih]
          conv_lhs => rhs; rw [hdecomp]
      _ = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D ^ m * 1 * D * Uᴴ := by rw [hU_mul']
      _ = U * (D ^ m * D) * Uᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * D ^ (m + 1) * Uᴴ := by rw [← pow_succ]

/-- Equation `(14)` (`\label{eq:slow}`, `main.tex:240-242`):
the exponential of a Hermitian matrix satisfies `e^A = U * e^D * Uᴴ`. -/
theorem hermitian_exp_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp A =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        NormedSpace.exp (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hU_mul : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_mul' : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨Uᴴ, hU_mul, hU_mul'⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  conv_lhs => rw [hermitian_spectral_decomp hA]
  change NormedSpace.exp (U * D * Uᴴ) = U * NormedSpace.exp D * Uᴴ
  rw [← hU_inv, Matrix.exp_conj U D hU_unit]

/-- Explicit eigenvalue-exponential form of Equation `(14)` (`main.tex:240-242`):
`e^A = U * diag(e^{λ_i}) * Uᴴ`. -/
theorem hermitian_exp_spectral_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp A =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => Complex.exp (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hermitian_exp_spectral hA, Matrix.exp_diagonal]
  congr 2
  congr 1
  ext i
  rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun k : ℕ =>
      (k.factorial : ℚ)⁻¹ • (fun j => (hA.eigenvalues j : ℂ)) ^ k) := by
    rw [Pi.summable]
    intro j
    have h := (NormedSpace.expSeries_div_hasSum_exp (hA.eigenvalues j : ℂ)).summable
    refine h.congr fun k => ?_
    simp [Rat.smul_def, div_eq_inv_mul]
  exact (Pi.hasSum.mp hsum.hasSum i).tsum_eq.symm

end SpectralDiagonalization

section BanachAlgebraTrotter

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

omit [NormedAlgebra ℂ E] [CompleteSpace E] in
private theorem norm_pow_le_exp_of_norm_one_le (h1 : ‖(1 : E)‖ ≤ 1) {Z : E} {r : ℝ}
    (hZ : ‖Z‖ ≤ Real.exp r) (k : ℕ) :
    ‖Z ^ k‖ ≤ Real.exp ((k : ℝ) * r) := by
  induction k with
  | zero =>
    simpa using h1
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
    calc ‖Z ^ k * Z‖ ≤ ‖Z ^ k‖ * ‖Z‖ := norm_mul_le _ _
      _ ≤ Real.exp ((k : ℝ) * r) * Real.exp r :=
        mul_le_mul ih hZ (norm_nonneg _) (Real.exp_pos _).le

omit [NormedAlgebra ℂ E] [CompleteSpace E] in
private theorem tendsto_pow_sub_pow_of_sub_le_div_sq (h1 : ‖(1 : E)‖ ≤ 1)
    {X Y : ℕ → E} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hX : ∀ N : ℕ, 1 ≤ N → ‖X N‖ ≤ Real.exp (C / (N : ℝ)))
    (hY : ∀ N : ℕ, 1 ≤ N → ‖Y N‖ ≤ Real.exp (C / (N : ℝ)))
    (hXY : ∀ N : ℕ, 1 ≤ N → ‖X N - Y N‖ ≤ K / (N : ℝ) ^ 2) :
    Tendsto (fun N : ℕ => ‖X N ^ N - Y N ^ N‖) atTop (𝓝 (0 : ℝ)) := by
  have hbound : ∀ N : ℕ, 1 ≤ N → ‖X N ^ N - Y N ^ N‖ ≤ (K * Real.exp C) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [pow_sub_pow_eq_sum_left (X N) (Y N) N]
    calc ‖∑ j ∈ Finset.range N, X N ^ j * (X N - Y N) * Y N ^ (N - 1 - j)‖
        ≤ ∑ j ∈ Finset.range N, ‖X N ^ j * (X N - Y N) * Y N ^ (N - 1 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, (Real.exp C * (K / (N : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlt : j < N := Finset.mem_range.mp hj
          have hXj : ‖X N ^ j‖ ≤ Real.exp ((j : ℝ) * (C / (N : ℝ))) :=
            norm_pow_le_exp_of_norm_one_le h1 (hX N hN) j
          have hYj : ‖Y N ^ (N - 1 - j)‖ ≤ Real.exp (((N - 1 - j : ℕ) : ℝ) * (C / (N : ℝ))) :=
            norm_pow_le_exp_of_norm_one_le h1 (hY N hN) (N - 1 - j)
          have hexp_le : Real.exp ((j : ℝ) * (C / (N : ℝ))) *
              Real.exp (((N - 1 - j : ℕ) : ℝ) * (C / (N : ℝ))) ≤ Real.exp C := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hsum_le : ((j : ℝ) + ((N - 1 - j : ℕ) : ℝ)) ≤ (N : ℝ) := by
              exact_mod_cast (by omega : j + (N - 1 - j) ≤ N)
            calc (j : ℝ) * (C / (N : ℝ)) + ((N - 1 - j : ℕ) : ℝ) * (C / (N : ℝ))
                = ((j : ℝ) + ((N - 1 - j : ℕ) : ℝ)) * (C / (N : ℝ)) := by ring
              _ ≤ (N : ℝ) * (C / (N : ℝ)) := by gcongr
              _ = C := mul_div_cancel₀ C hNpos.ne'
          calc ‖X N ^ j * (X N - Y N) * Y N ^ (N - 1 - j)‖
              ≤ ‖X N ^ j * (X N - Y N)‖ * ‖Y N ^ (N - 1 - j)‖ := norm_mul_le _ _
            _ ≤ (‖X N ^ j‖ * ‖X N - Y N‖) * ‖Y N ^ (N - 1 - j)‖ := by
                gcongr
                exact norm_mul_le _ _
            _ ≤ (Real.exp ((j : ℝ) * (C / (N : ℝ))) * (K / (N : ℝ) ^ 2)) *
                  Real.exp (((N - 1 - j : ℕ) : ℝ) * (C / (N : ℝ))) := by
                gcongr
                exact hXY N hN
            _ = (Real.exp ((j : ℝ) * (C / (N : ℝ))) *
                  Real.exp (((N - 1 - j : ℕ) : ℝ) * (C / (N : ℝ)))) * (K / (N : ℝ) ^ 2) := by ring
            _ ≤ Real.exp C * (K / (N : ℝ) ^ 2) := by gcongr
      _ = (N : ℝ) * (Real.exp C * (K / (N : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (K * Real.exp C) / (N : ℝ) := by
          field_simp [hNpos.ne']
  have hlim : Tendsto (fun N : ℕ => (K * Real.exp C) / (N : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hbound N hN

omit [CompleteSpace E] in
private theorem norm_exp_le_exp_norm (h1 : ‖(1 : E)‖ ≤ 1) (Z : E) :
    ‖NormedSpace.exp Z‖ ≤ Real.exp ‖Z‖ := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum_real : HasSum (fun n : ℕ => ‖Z‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖Z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖Z‖
  have hterm : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹) • Z ^ n‖ ≤ ‖Z‖ ^ n / (n.factorial : ℝ) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h1
    · gcongr
      exact norm_pow_le' Z hn
  have hsummable : Summable (fun n : ℕ => ‖((n.factorial : ℂ)⁻¹) • Z ^ n‖) :=
    hsum_real.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • Z ^ n‖
      ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) • Z ^ n‖ := norm_tsum_le_tsum_norm hsummable
    _ ≤ ∑' n : ℕ, (‖Z‖ ^ n / (n.factorial : ℝ)) :=
        hsummable.tsum_le_tsum hterm hsum_real.summable
    _ = Real.exp ‖Z‖ := hsum_real.tsum_eq

private theorem norm_exp_sub_one_sub_le (Z : E) :
    ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ _
  have hhas : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Z ^ n) (NormedSpace.exp Z) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) Z
  have hdrop : HasSum (fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) • Z ^ (k + 2))
      (NormedSpace.exp Z - ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • Z ^ i) :=
    (hasSum_nat_add_iff' 2).mpr hhas
  have hfin2 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • Z ^ i = 1 + Z := by
    simp [Finset.sum_range_succ]
  rw [hfin2, ← sub_sub] at hdrop
  have hsum_real : HasSum (fun k : ℕ => ‖Z‖ ^ 2 * (‖Z‖ ^ k / (k.factorial : ℝ)))
      (‖Z‖ ^ 2 * Real.exp ‖Z‖) := by
    have h0 : HasSum (fun k : ℕ => ‖Z‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖Z‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖Z‖
    exact h0.mul_left (‖Z‖ ^ 2)
  have hterm : ∀ k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • Z ^ (k + 2)‖ ≤
      ‖Z‖ ^ 2 * (‖Z‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hinv_le : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ hfac_pos hfac
    have hpow : ‖Z ^ (k + 2)‖ ≤ ‖Z‖ ^ (k + 2) := norm_pow_le' Z (by omega)
    calc ((k + 2).factorial : ℝ)⁻¹ * ‖Z ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + 2) := by gcongr
      _ = ‖Z‖ ^ 2 * (‖Z‖ ^ k / (k.factorial : ℝ)) := by
          rw [pow_add, div_eq_mul_inv]
          ring
  have hsummable : Summable (fun k : ℕ => ‖(((k + 2).factorial : ℂ)⁻¹) • Z ^ (k + 2)‖) :=
    hsum_real.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [← hdrop.tsum_eq]
  calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • Z ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹) • Z ^ (k + 2)‖ :=
        norm_tsum_le_tsum_norm hsummable
    _ ≤ ∑' k : ℕ, (‖Z‖ ^ 2 * (‖Z‖ ^ k / (k.factorial : ℝ))) :=
        hsummable.tsum_le_tsum hterm hsum_real.summable
    _ = ‖Z‖ ^ 2 * Real.exp ‖Z‖ := hsum_real.tsum_eq

private theorem exp_div_pow_eq (Z : E) {N : ℕ} (hN : N ≠ 0) :
    (NormedSpace.exp (((N : ℂ)⁻¹) • Z)) ^ N = NormedSpace.exp Z := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℂ _
  have hpow : ∀ k : ℕ, (NormedSpace.exp (((N : ℂ)⁻¹) • Z)) ^ k =
      NormedSpace.exp (((k : ℂ) * (N : ℂ)⁻¹) • Z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute]
      · congr 1
        rw [← add_smul, Nat.cast_succ, add_mul, one_mul]
      · exact ((Commute.refl Z).smul_left _).smul_right _
  rw [hpow N, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]

omit [CompleteSpace E] in
/-- Algebraic expansion (`main.tex:253`):
`(1 + N⁻¹ • A) * (1 + N⁻¹ • B) = 1 + N⁻¹ • A + N⁻¹ • B + (N²)⁻¹ • (A * B)`. -/
theorem one_add_mul_one_add_eq (A B : E) (N : ℕ) :
    (1 + ((N : ℂ)⁻¹) • A) * (1 + ((N : ℂ)⁻¹) • B) =
      1 + ((N : ℂ)⁻¹) • A + ((N : ℂ)⁻¹) • B + (((N : ℂ) ^ 2)⁻¹) • (A * B) := by
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, ← sq, ← inv_pow]
  abel

/-- **Lie–Trotter product formula in a Banach algebra** (`main.tex:251`):
for any elements `A, B` of a complete normed `ℂ`-algebra with `‖1‖ ≤ 1`,
`(e^{A/N} e^{B/N})^N → e^{A+B}` as `N → ∞`. -/
theorem tendsto_trotter_exp_mul_exp (h1 : ‖(1 : E)‖ ≤ 1) (A B : E) :
    Tendsto (fun N : ℕ =>
        (NormedSpace.exp (((N : ℂ)⁻¹) • A) * NormedSpace.exp (((N : ℂ)⁻¹) • B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let C : ℝ := ‖A‖ + ‖B‖
  have hC : 0 ≤ C := by positivity
  let K : ℝ := (‖A‖ + ‖B‖) ^ 2 * Real.exp C + ‖A‖ ^ 2 * Real.exp C +
    ‖B‖ ^ 2 * Real.exp C + ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ ^ 2 * Real.exp C +
    ‖A‖ ^ 2 * Real.exp C * ‖B‖ + ‖A‖ ^ 2 * Real.exp C * (‖B‖ ^ 2 * Real.exp C)
  have hK : 0 ≤ K := by positivity
  let X : ℕ → E := fun N => NormedSpace.exp (((N : ℂ)⁻¹) • (A + B))
  let Y : ℕ → E := fun N =>
    NormedSpace.exp (((N : ℂ)⁻¹) • A) * NormedSpace.exp (((N : ℂ)⁻¹) • B)
  have hX : ∀ N : ℕ, 1 ≤ N → ‖X N‖ ≤ Real.exp (C / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ‖X N‖ ≤ Real.exp ‖((N : ℂ)⁻¹) • (A + B)‖ := norm_exp_le_exp_norm h1 _
      _ ≤ Real.exp (C / (N : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (norm_add_le A B) hNpos.le
  have hY : ∀ N : ℕ, 1 ≤ N → ‖Y N‖ ≤ Real.exp (C / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ‖Y N‖
        ≤ ‖NormedSpace.exp (((N : ℂ)⁻¹) • A)‖ * ‖NormedSpace.exp (((N : ℂ)⁻¹) • B)‖ :=
          norm_mul_le _ _
      _ ≤ Real.exp ‖((N : ℂ)⁻¹) • A‖ * Real.exp ‖((N : ℂ)⁻¹) • B‖ :=
          mul_le_mul (norm_exp_le_exp_norm h1 _) (norm_exp_le_exp_norm h1 _)
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (C / (N : ℝ)) := by
          rw [← Real.exp_add, norm_smul, norm_smul, norm_inv, Complex.norm_natCast]
          congr 1
          dsimp [C]
          field_simp [hNpos.ne']
  have hXY : ∀ N : ℕ, 1 ≤ N → ‖X N - Y N‖ ≤ K / (N : ℝ) ^ 2 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set rA : E := NormedSpace.exp (((N : ℂ)⁻¹) • A) - 1 - ((N : ℂ)⁻¹) • A
    set rB : E := NormedSpace.exp (((N : ℂ)⁻¹) • B) - 1 - ((N : ℂ)⁻¹) • B
    set rAB : E := NormedSpace.exp (((N : ℂ)⁻¹) • (A + B)) - 1 - ((N : ℂ)⁻¹) • (A + B)
    have hrA : ‖rA‖ ≤ (‖A‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by
      have h0 := norm_exp_sub_one_sub_le (((N : ℂ)⁻¹) • A)
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_pow] at h0
      have hexp : Real.exp (‖A‖ / (N : ℝ)) ≤ Real.exp C := by
        apply Real.exp_le_exp.mpr
        calc ‖A‖ / (N : ℝ) ≤ ‖A‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg A) zero_lt_one hNge
          _ = ‖A‖ := div_one _
          _ ≤ C := le_add_of_nonneg_right (norm_nonneg B)
      calc ‖rA‖ ≤ (‖A‖ ^ 2 / (N : ℝ) ^ 2) * Real.exp (‖A‖ / (N : ℝ)) := h0
        _ ≤ (‖A‖ ^ 2 / (N : ℝ) ^ 2) * Real.exp C := by gcongr
        _ = (‖A‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by ring
    have hrB : ‖rB‖ ≤ (‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by
      have h0 := norm_exp_sub_one_sub_le (((N : ℂ)⁻¹) • B)
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_pow] at h0
      have hexp : Real.exp (‖B‖ / (N : ℝ)) ≤ Real.exp C := by
        apply Real.exp_le_exp.mpr
        calc ‖B‖ / (N : ℝ) ≤ ‖B‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg B) zero_lt_one hNge
          _ = ‖B‖ := div_one _
          _ ≤ C := le_add_of_nonneg_left (norm_nonneg A)
      calc ‖rB‖ ≤ (‖B‖ ^ 2 / (N : ℝ) ^ 2) * Real.exp (‖B‖ / (N : ℝ)) := h0
        _ ≤ (‖B‖ ^ 2 / (N : ℝ) ^ 2) * Real.exp C := by gcongr
        _ = (‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by ring
    have hrAB : ‖rAB‖ ≤ ((‖A‖ + ‖B‖) ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by
      have h0 := norm_exp_sub_one_sub_le (((N : ℂ)⁻¹) • (A + B))
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_pow] at h0
      have hnorm : ‖A + B‖ ≤ C := norm_add_le A B
      have hexp : Real.exp (‖A + B‖ / (N : ℝ)) ≤ Real.exp C := by
        apply Real.exp_le_exp.mpr
        calc ‖A + B‖ / (N : ℝ) ≤ C / (N : ℝ) := div_le_div_of_nonneg_right hnorm hNpos.le
          _ ≤ C / 1 := div_le_div_of_nonneg_left hC zero_lt_one hNge
          _ = C := div_one _
      calc ‖rAB‖ ≤ (‖A + B‖ ^ 2 / (N : ℝ) ^ 2) * Real.exp (‖A + B‖ / (N : ℝ)) := h0
        _ ≤ (C ^ 2 / (N : ℝ) ^ 2) * Real.exp C := by gcongr
        _ = ((‖A‖ + ‖B‖) ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by dsimp [C]; ring
    have hsplit : X N - Y N =
        rAB - rA - rB - (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) -
        (((N : ℂ)⁻¹) • A) * rB - rA * (((N : ℂ)⁻¹) • B) - rA * rB := by
      have heA : NormedSpace.exp (((N : ℂ)⁻¹) • A) = 1 + ((N : ℂ)⁻¹) • A + rA := by
        dsimp [rA]; abel
      have heB : NormedSpace.exp (((N : ℂ)⁻¹) • B) = 1 + ((N : ℂ)⁻¹) • B + rB := by
        dsimp [rB]; abel
      have heAB : X N = 1 + ((N : ℂ)⁻¹) • A + ((N : ℂ)⁻¹) • B + rAB := by
        dsimp [X, rAB]; rw [smul_add]; abel
      dsimp [Y]
      rw [heAB, heA, heB]
      simp only [add_mul, mul_add, one_mul, mul_one]
      abel
    rw [hsplit]
    have h1n : ‖(((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)‖ ≤ (‖A‖ * ‖B‖) / (N : ℝ) ^ 2 := by
      calc ‖(((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)‖
          ≤ ‖((N : ℂ)⁻¹) • A‖ * ‖((N : ℂ)⁻¹) • B‖ := norm_mul_le _ _
        _ = (‖A‖ * ‖B‖) / (N : ℝ) ^ 2 := by
            rw [norm_smul, norm_smul, norm_inv, Complex.norm_natCast]
            ring
    have h2n : ‖(((N : ℂ)⁻¹) • A) * rB‖ ≤ (‖A‖ * ‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by
      have hN3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (N : ℝ)]
      calc ‖(((N : ℂ)⁻¹) • A) * rB‖
          ≤ ‖((N : ℂ)⁻¹) • A‖ * ‖rB‖ := norm_mul_le _ _
        _ ≤ ((N : ℝ)⁻¹ * ‖A‖) * ((‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2) := by
            rw [norm_smul, norm_inv, Complex.norm_natCast]
            gcongr
        _ = (‖A‖ * ‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 3 := by ring
        _ ≤ (‖A‖ * ‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN3
    have h3n : ‖rA * (((N : ℂ)⁻¹) • B)‖ ≤ (‖A‖ ^ 2 * Real.exp C * ‖B‖) / (N : ℝ) ^ 2 := by
      have hN3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (N : ℝ)]
      calc ‖rA * (((N : ℂ)⁻¹) • B)‖
          ≤ ‖rA‖ * ‖((N : ℂ)⁻¹) • B‖ := norm_mul_le _ _
        _ ≤ ((‖A‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2) * ((N : ℝ)⁻¹ * ‖B‖) := by
            rw [norm_smul, norm_inv, Complex.norm_natCast]
            gcongr
        _ = (‖A‖ ^ 2 * Real.exp C * ‖B‖) / (N : ℝ) ^ 3 := by ring
        _ ≤ (‖A‖ ^ 2 * Real.exp C * ‖B‖) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN3
    have h4n : ‖rA * rB‖ ≤ (‖A‖ ^ 2 * Real.exp C * (‖B‖ ^ 2 * Real.exp C)) / (N : ℝ) ^ 2 := by
      have hN4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
        have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (N : ℝ)]
      calc ‖rA * rB‖ ≤ ‖rA‖ * ‖rB‖ := norm_mul_le _ _
        _ ≤ ((‖A‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2) * ((‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2) :=
            mul_le_mul hrA hrB (norm_nonneg _) (by positivity)
        _ = (‖A‖ ^ 2 * Real.exp C * (‖B‖ ^ 2 * Real.exp C)) / (N : ℝ) ^ 4 := by ring
        _ ≤ (‖A‖ ^ 2 * Real.exp C * (‖B‖ ^ 2 * Real.exp C)) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN4
    have htri : ‖rAB - rA - rB - (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) -
          (((N : ℂ)⁻¹) • A) * rB - rA * (((N : ℂ)⁻¹) • B) - rA * rB‖ ≤
        ‖rAB‖ + ‖rA‖ + ‖rB‖ + ‖(((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)‖ +
          ‖(((N : ℂ)⁻¹) • A) * rB‖ + ‖rA * (((N : ℂ)⁻¹) • B)‖ + ‖rA * rB‖ := by
      have s1 := norm_sub_le (rAB - rA - rB - (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) -
        (((N : ℂ)⁻¹) • A) * rB - rA * (((N : ℂ)⁻¹) • B)) (rA * rB)
      have s2 := norm_sub_le (rAB - rA - rB - (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) -
        (((N : ℂ)⁻¹) • A) * rB) (rA * (((N : ℂ)⁻¹) • B))
      have s3 := norm_sub_le (rAB - rA - rB - (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B))
        ((((N : ℂ)⁻¹) • A) * rB)
      have s4 := norm_sub_le (rAB - rA - rB) ((((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B))
      have s5 := norm_sub_le (rAB - rA) rB
      have s6 := norm_sub_le rAB rA
      linarith
    calc ‖rAB - rA - rB - (((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B) -
          (((N : ℂ)⁻¹) • A) * rB - rA * (((N : ℂ)⁻¹) • B) - rA * rB‖
        ≤ ‖rAB‖ + ‖rA‖ + ‖rB‖ + ‖(((N : ℂ)⁻¹) • A) * (((N : ℂ)⁻¹) • B)‖ +
          ‖(((N : ℂ)⁻¹) • A) * rB‖ + ‖rA * (((N : ℂ)⁻¹) • B)‖ + ‖rA * rB‖ := htri
      _ ≤ ((‖A‖ + ‖B‖) ^ 2 * Real.exp C) / (N : ℝ) ^ 2 +
          (‖A‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 +
          (‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 +
          (‖A‖ * ‖B‖) / (N : ℝ) ^ 2 +
          (‖A‖ * ‖B‖ ^ 2 * Real.exp C) / (N : ℝ) ^ 2 +
          (‖A‖ ^ 2 * Real.exp C * ‖B‖) / (N : ℝ) ^ 2 +
          (‖A‖ ^ 2 * Real.exp C * (‖B‖ ^ 2 * Real.exp C)) / (N : ℝ) ^ 2 := by linarith
      _ = K / (N : ℝ) ^ 2 := by dsimp [K]; ring
  have hnorm_lim := tendsto_pow_sub_pow_of_sub_le_div_sq h1 hC hK hX hY hXY
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_sub_rev, exp_div_pow_eq (A + B) (by omega)]

/-- **First-order Trotter product limit** (`main.tex:252-253`):
`((1 + N⁻¹ • A) * (1 + N⁻¹ • B))^N → e^{A+B}` as `N → ∞`. -/
theorem tendsto_trotter_firstOrder_prod (h1 : ‖(1 : E)‖ ≤ 1) (A B : E) :
    Tendsto (fun N : ℕ => ((1 + ((N : ℂ)⁻¹) • A) * (1 + ((N : ℂ)⁻¹) • B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let C : ℝ := ‖A‖ + ‖B‖
  have hC : 0 ≤ C := by positivity
  let K : ℝ := (‖A‖ + ‖B‖) ^ 2 * Real.exp C + ‖A‖ * ‖B‖
  have hK : 0 ≤ K := by positivity
  let X : ℕ → E := fun N => NormedSpace.exp (((N : ℂ)⁻¹) • (A + B))
  let Y : ℕ → E := fun N => (1 + ((N : ℂ)⁻¹) • A) * (1 + ((N : ℂ)⁻¹) • B)
  have hX : ∀ N : ℕ, 1 ≤ N → ‖X N‖ ≤ Real.exp (C / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ‖X N‖ ≤ Real.exp ‖((N : ℂ)⁻¹) • (A + B)‖ := norm_exp_le_exp_norm h1 _
      _ ≤ Real.exp (C / (N : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (norm_add_le A B) hNpos.le
  have hY : ∀ N : ℕ, 1 ≤ N → ‖Y N‖ ≤ Real.exp (C / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA1 : ‖1 + ((N : ℂ)⁻¹) • A‖ ≤ Real.exp (‖A‖ / (N : ℝ)) := by
      calc ‖1 + ((N : ℂ)⁻¹) • A‖ ≤ ‖(1 : E)‖ + ‖((N : ℂ)⁻¹) • A‖ := norm_add_le _ _
        _ ≤ 1 + ‖A‖ / (N : ℝ) := by
            rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
            linarith
        _ ≤ Real.exp (‖A‖ / (N : ℝ)) := by linarith [Real.add_one_le_exp (‖A‖ / (N : ℝ))]
    have hB1 : ‖1 + ((N : ℂ)⁻¹) • B‖ ≤ Real.exp (‖B‖ / (N : ℝ)) := by
      calc ‖1 + ((N : ℂ)⁻¹) • B‖ ≤ ‖(1 : E)‖ + ‖((N : ℂ)⁻¹) • B‖ := norm_add_le _ _
        _ ≤ 1 + ‖B‖ / (N : ℝ) := by
            rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
            linarith
        _ ≤ Real.exp (‖B‖ / (N : ℝ)) := by linarith [Real.add_one_le_exp (‖B‖ / (N : ℝ))]
    calc ‖Y N‖ ≤ ‖1 + ((N : ℂ)⁻¹) • A‖ * ‖1 + ((N : ℂ)⁻¹) • B‖ := norm_mul_le _ _
      _ ≤ Real.exp (‖A‖ / (N : ℝ)) * Real.exp (‖B‖ / (N : ℝ)) :=
          mul_le_mul hA1 hB1 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (C / (N : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [C]
          field_simp [hNpos.ne']
  have hXY : ∀ N : ℕ, 1 ≤ N → ‖X N - Y N‖ ≤ K / (N : ℝ) ^ 2 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hdiff : X N - Y N =
        (NormedSpace.exp (((N : ℂ)⁻¹) • (A + B)) - 1 - ((N : ℂ)⁻¹) • (A + B)) -
          (((N : ℂ) ^ 2)⁻¹) • (A * B) := by
      dsimp [X, Y]
      rw [one_add_mul_one_add_eq, smul_add]
      abel
    rw [hdiff]
    have hrAB : ‖NormedSpace.exp (((N : ℂ)⁻¹) • (A + B)) - 1 - ((N : ℂ)⁻¹) • (A + B)‖ ≤
        ((‖A‖ + ‖B‖) ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by
      have h0 := norm_exp_sub_one_sub_le (((N : ℂ)⁻¹) • (A + B))
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_pow] at h0
      have hnorm : ‖A + B‖ ≤ C := norm_add_le A B
      have hexp : Real.exp (‖A + B‖ / (N : ℝ)) ≤ Real.exp C := by
        apply Real.exp_le_exp.mpr
        calc ‖A + B‖ / (N : ℝ) ≤ C / (N : ℝ) := div_le_div_of_nonneg_right hnorm hNpos.le
          _ ≤ C / 1 := div_le_div_of_nonneg_left hC zero_lt_one hNge
          _ = C := div_one _
      calc _ ≤ (‖A + B‖ ^ 2 / (N : ℝ) ^ 2) * Real.exp (‖A + B‖ / (N : ℝ)) := h0
        _ ≤ (C ^ 2 / (N : ℝ) ^ 2) * Real.exp C := by gcongr
        _ = ((‖A‖ + ‖B‖) ^ 2 * Real.exp C) / (N : ℝ) ^ 2 := by dsimp [C]; ring
    have hprod : ‖(((N : ℂ) ^ 2)⁻¹) • (A * B)‖ ≤ (‖A‖ * ‖B‖) / (N : ℝ) ^ 2 := by
      rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_mul_le A B) (by positivity)
    calc ‖(NormedSpace.exp (((N : ℂ)⁻¹) • (A + B)) - 1 - ((N : ℂ)⁻¹) • (A + B)) -
            (((N : ℂ) ^ 2)⁻¹) • (A * B)‖
        ≤ ‖NormedSpace.exp (((N : ℂ)⁻¹) • (A + B)) - 1 - ((N : ℂ)⁻¹) • (A + B)‖ +
            ‖(((N : ℂ) ^ 2)⁻¹) • (A * B)‖ := norm_sub_le _ _
      _ ≤ ((‖A‖ + ‖B‖) ^ 2 * Real.exp C) / (N : ℝ) ^ 2 + (‖A‖ * ‖B‖) / (N : ℝ) ^ 2 := by linarith
      _ = K / (N : ℝ) ^ 2 := by dsimp [K]; ring
  have hnorm_lim := tendsto_pow_sub_pow_of_sub_le_div_sq h1 hC hK hX hY hXY
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_sub_rev, exp_div_pow_eq (A + B) (by omega)]

/-- **Banach-algebra Euler exponential limit** (`main.tex:254`):
`(1 + N⁻¹ • (A + B))^N → e^{A+B}` as `N → ∞`. -/
theorem tendsto_trotter_euler_sum (h1 : ‖(1 : E)‖ ≤ 1) (A B : E) :
    Tendsto (fun N : ℕ => (1 + ((N : ℂ)⁻¹) • (A + B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have h := tendsto_trotter_firstOrder_prod h1 (A + B) (0 : E)
  simpa using h

end BanachAlgebraTrotter

section MatrixAndRealApplications

variable {n : Type*} [Fintype n] [DecidableEq n]

private def matrixToCLM : Matrix n n ℂ →+* ((n → ℂ) →L[ℂ] (n → ℂ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  map_one' := by
    ext x i
    simp
  map_mul' A B := by
    ext x i
    simp [Matrix.toLin'_mul]
  map_zero' := by
    ext x i
    simp
  map_add' A B := by
    ext x i
    simp

private theorem continuous_clmToMatrix :
    Continuous (fun f : (n → ℂ) →L[ℂ] (n → ℂ) => LinearMap.toMatrix' f.toLinearMap) := by
  let L : ((n → ℂ) →L[ℂ] (n → ℂ)) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun f => LinearMap.toMatrix' f.toLinearMap
      map_add' := fun f g => by simp [map_add]
      map_smul' := fun c f => by simp [map_smul] }
  exact L.continuous_of_finiteDimensional

private theorem clmToMatrix_matrixToCLM (A : Matrix n n ℂ) :
    LinearMap.toMatrix' (matrixToCLM A).toLinearMap = A := by
  change LinearMap.toMatrix' (Matrix.toLin' A) = A
  exact LinearEquiv.symm_apply_apply Matrix.toLin' A

private theorem matrixToCLM_clmToMatrix (f : (n → ℂ) →L[ℂ] (n → ℂ)) :
    matrixToCLM (LinearMap.toMatrix' f.toLinearMap) = f := by
  ext x i
  change (Matrix.toLin' (Matrix.toLin'.symm f.toLinearMap)) x i = f x i
  rw [LinearEquiv.apply_symm_apply Matrix.toLin' f.toLinearMap]
  rfl

private theorem matrixToCLM_smul (c : ℂ) (A : Matrix n n ℂ) :
    matrixToCLM (c • A) = c • matrixToCLM A := by
  ext x i
  simp [matrixToCLM]

private theorem matrixToCLM_exp (A : Matrix n n ℂ) :
    matrixToCLM (NormedSpace.exp A) = NormedSpace.exp (matrixToCLM A) := by
  let _i : Module ℚ (n → ℂ) := Module.compHom (n → ℂ) (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ ((n → ℂ) →L[ℂ] (n → ℂ)) := .restrictScalars ℚ ℂ _
  let clmToMatrixAdd : ((n → ℂ) →L[ℂ] (n → ℂ)) →+ Matrix n n ℂ :=
    { toFun := fun f => LinearMap.toMatrix' f.toLinearMap
      map_zero' := by simp
      map_add' := fun f g => by simp [map_add] }
  have hhas_clm : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (matrixToCLM A) ^ k)
      (NormedSpace.exp (matrixToCLM A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (matrixToCLM A)
  have hhas_mat : HasSum (fun k : ℕ => ((k.factorial : ℚ)⁻¹) • A ^ k)
      (clmToMatrixAdd (NormedSpace.exp (matrixToCLM A))) := by
    have hmap := hhas_clm.map clmToMatrixAdd continuous_clmToMatrix
    refine hmap.congr_fun fun k => ?_
    symm
    change LinearMap.toMatrix' ((((k.factorial : ℂ)⁻¹) • (matrixToCLM A) ^ k).toLinearMap) =
      ((k.factorial : ℚ)⁻¹) • A ^ k
    rw [← map_pow matrixToCLM, ← matrixToCLM_smul, clmToMatrix_matrixToCLM]
    ext i j
    simp [Rat.smul_def]
  have hexp_eq : NormedSpace.exp A = clmToMatrixAdd (NormedSpace.exp (matrixToCLM A)) := by
    rw [NormedSpace.exp_eq_tsum_rat]
    exact hhas_mat.tsum_eq
  rw [hexp_eq]
  exact matrixToCLM_clmToMatrix (NormedSpace.exp (matrixToCLM A))

/-- **Finite-dimensional Matrix Trotterization** (`main.tex:251`):
for any $n \times n$ complex matrices $A, B$,
$\lim_{N \to \infty} (e^{A/N} e^{B/N})^N = e^{A+B}$. -/
theorem matrix_tendsto_trotter_exp (A B : Matrix n n ℂ) :
    Tendsto (fun N : ℕ =>
        (NormedSpace.exp (((N : ℂ)⁻¹) • A) * NormedSpace.exp (((N : ℂ)⁻¹) • B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have hclm := tendsto_trotter_exp_mul_exp
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := n → ℂ))
    (matrixToCLM A) (matrixToCLM B)
  have htrans := (continuous_clmToMatrix.tendsto _).comp hclm
  have hlim : LinearMap.toMatrix' (NormedSpace.exp (matrixToCLM A + matrixToCLM B)).toLinearMap =
      NormedSpace.exp (A + B) := by
    rw [← map_add, ← matrixToCLM_exp, clmToMatrix_matrixToCLM]
  rw [hlim] at htrans
  refine htrans.congr fun N => ?_
  simp only [Function.comp_def, ← matrixToCLM_smul, ← matrixToCLM_exp, ← map_mul, ← map_pow,
    clmToMatrix_matrixToCLM]

/-- **First-order Matrix Trotterization** (`main.tex:252-253`):
for any $n \times n$ complex matrices $A, B$,
$\lim_{N \to \infty} ((I + A/N)(I + B/N))^N = e^{A+B}$. -/
theorem matrix_tendsto_trotter_firstOrder_prod (A B : Matrix n n ℂ) :
    Tendsto (fun N : ℕ => ((1 + ((N : ℂ)⁻¹) • A) * (1 + ((N : ℂ)⁻¹) • B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have hclm := tendsto_trotter_firstOrder_prod
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := n → ℂ))
    (matrixToCLM A) (matrixToCLM B)
  have htrans := (continuous_clmToMatrix.tendsto _).comp hclm
  have hlim : LinearMap.toMatrix' (NormedSpace.exp (matrixToCLM A + matrixToCLM B)).toLinearMap =
      NormedSpace.exp (A + B) := by
    rw [← map_add, ← matrixToCLM_exp, clmToMatrix_matrixToCLM]
  rw [hlim] at htrans
  refine htrans.congr fun N => ?_
  simp only [Function.comp_def, ← matrixToCLM_smul, ← map_one matrixToCLM, ← map_add,
    ← map_mul, ← map_pow, clmToMatrix_matrixToCLM]

/-- **Matrix Euler Exponential Limit** (`main.tex:254`):
for any $n \times n$ complex matrices $A, B$,
$\lim_{N \to \infty} (I + (A + B)/N)^N = e^{A+B}$. -/
theorem matrix_tendsto_trotter_euler_sum (A B : Matrix n n ℂ) :
    Tendsto (fun N : ℕ => (1 + ((N : ℂ)⁻¹) • (A + B)) ^ N)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have h := matrix_tendsto_trotter_firstOrder_prod (A + B) (0 : Matrix n n ℂ)
  simpa using h

/-- **Real Euler Exponential Limit** (`main.tex:258`):
for every $x \in \mathbb{R}$, $\lim_{n \to \infty} (1 + x / n)^n = e^x$. -/
theorem real_exp_eq_lim_one_add_div_pow (x : ℝ) :
    Tendsto (fun n : ℕ => (1 + x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp x)) := by
  have hc := tendsto_trotter_euler_sum (E := ℂ) (by simp) (x : ℂ) (0 : ℂ)
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hlim : (NormedSpace.exp ((x : ℂ) + 0)).re = Real.exp x := by
    rw [add_zero, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun n => ?_
  simp only [Function.comp_def, add_zero, smul_eq_mul]
  have hval : (1 + ((n : ℂ)⁻¹) * (x : ℂ)) ^ n = (((1 + x / (n : ℝ)) ^ n : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_inv_mul]
  rw [hval, Complex.ofReal_re]

end MatrixAndRealApplications

end

end Papers.arxiv_2310_13296
