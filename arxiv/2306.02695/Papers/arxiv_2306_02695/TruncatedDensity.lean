module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, J. M. Isidro,
   Rudranil Roy, "Thermality of the zero-point length and gravitational selfduality",
   arXiv:2306.02695 (v1), https://arxiv.org/abs/2306.02695v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02695.CompleteOscillator

/-!
# Truncated Harmonic Oscillator: Parity Density Matrices, Diagonals, and Trace Integrals

This module formalizes the truncated harmonic oscillator density operators (positivity,
self-adjointness, trace-class membership, canonical trace, density-operator normalization, and
zero-truncation parity complementarity), position-space diagonals, normalized probability density,
finite geometric Boltzmann sums, and trace-normalization integrals from Section 2.3.1 and
Appendix 5.1 of `arXiv:2306.02695v1`.

## Source correspondence (`main.tex`, `arXiv:2306.02695v1`)

- Sec. 2.3.1 (`\ref{452}`, `\ref{550}`, `\ref{600}`, `\ref{603}`, line 245): `rhoTruncOp`,
  `hasSum_rhoTruncOp`, `isPositive_rhoTruncOp`, `nonneg_rhoTruncOp`, `isSelfAdjoint_rhoTruncOp`,
  `mem_traceClass_rhoTruncOp`, `operatorTrace_rhoTruncOp`, `isDensityOperator_rhoTruncOp`,
  `zTrunc_zero_add_one`, `rhoTruncOp_zero_add_one`, `rhoTruncOp_eq_sub`, `fTruncEven`, `fTruncOdd`,
  `rhoTruncDiag`, `hasSum_rhoTruncDiag`, `inv_zTrunc_mul_rhoTruncDiag_even`,
  `inv_zTrunc_mul_rhoTruncDiag_odd`, `inv_zTrunc_mul_rhoTruncDiag_nonneg`,
  `integral_inv_zTrunc_mul_rhoTruncDiag`.
- App. 5.1 (`\ref{551}`–`\ref{580}`): `rhoTruncOp_eq_even`, `rhoTruncOp_eq_odd`,
  `rhoTruncDiag_even`, `rhoTruncDiag_odd`, `sum_even_boltzmann_range`, `sum_odd_boltzmann_range`,
  `integral_fTruncEven`, `integral_fTruncOdd`, `integral_rhoTruncDiag_even_sub`,
  `integral_rhoTruncDiag_even`, `integral_rhoTruncDiag_odd_sub`, `integral_rhoTruncDiag_odd`,
  `integral_rhoTruncDiag`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Truncated Density Operators -/

/-- Truncated harmonic oscillator thermal density operator $\varrho_d(\beta)$ retaining states
`|n⟩` with `d ≤ n` and `n % 2 = d % 2`. -/
def rhoTruncOp (d : ℕ) (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
    if d ≤ n ∧ n % 2 = d % 2 then
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0

/-- Definitional unfolding of `rhoTruncOp`. -/
theorem rhoTruncOp_def (d : ℕ) (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoTruncOp d lam0 hlam beta hbar omega = diagSumCLM (scaledHermiteHilbertBasis lam0 hlam)
      fun n : ℕ ↦ if d ≤ n ∧ n % 2 = d % 2 then Complex.exp (-(((n : ℂ) + 1 / 2) *
        (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0 := by rfl

private lemma summable_norm_trunc_boltzmann {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) (p : ℕ → Prop) [DecidablePred p] :
    Summable fun n : ℕ ↦ ‖if p n then
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0‖ :=
  (summable_norm_boltzmann_ofReal hpos).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun _ ↦ by split_ifs <;> simp

/-- Spectral series $\varrho_d(\beta) =
\sum_{n=0}^{\infty} e^{-(d + 2n + 1/2)\beta\hbar\omega} |d + 2n\rangle\langle d + 2n|$. -/
theorem hasSum_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    HasSum (fun n : ℕ ↦ Complex.exp (-((((d + 2 * n : ℕ) : ℂ) + 1 / 2) * (beta : ℂ) *
        (hbar : ℂ) * (omega : ℂ))) • InnerProductSpace.rankOne ℂ
          (scaledHermiteEigenstate lam0 hlam (d + 2 * n))
          (scaledHermiteEigenstate lam0 hlam (d + 2 * n)))
      (rhoTruncOp d lam0 hlam beta hbar omega) := by
  let μ : ℕ → ℂ := fun m ↦ if d ≤ m ∧ m % 2 = d % 2 then
    Complex.exp (-(((m : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0
  have hdiag : HasSum (fun m ↦ μ m • InnerProductSpace.rankOne ℂ
        (scaledHermiteEigenstate lam0 hlam m) (scaledHermiteEigenstate lam0 hlam m))
      (rhoTruncOp d lam0 hlam beta hbar omega) := by
    rw [rhoTruncOp_def]; simpa only [scaledHermiteEigenstate_def] using
      hasSum_diagSumCLM _ (summable_norm_trunc_boltzmann hpos (fun m ↦ d ≤ m ∧ m % 2 = d % 2))
  have hzero : ∀ m ∉ Set.range (fun n : ℕ ↦ d + 2 * n),
      μ m • InnerProductSpace.rankOne ℂ (scaledHermiteEigenstate lam0 hlam m)
        (scaledHermiteEigenstate lam0 hlam m) = 0 := fun m hm ↦ by
    simp [μ, show ¬(d ≤ m ∧ m % 2 = d % 2) from fun ⟨_, _⟩ ↦ hm ⟨(m - d) / 2, by dsimp; omega⟩]
  refine ((Function.Injective.hasSum_iff (fun _ _ h ↦ by omega) hzero).mpr hdiag).congr_fun ?_
  intro n; simp [μ, show d ≤ d + 2 * n ∧ (d + 2 * n) % 2 = d % 2 by omega]

/-- Eigenvalue action of `rhoTruncOp` on the scaled Hermite eigenstate `|n⟩`. -/
theorem rhoTruncOp_apply_eigenstate (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (n : ℕ) :
    rhoTruncOp d lam0 hlam beta hbar omega (scaledHermiteEigenstate lam0 hlam n) =
      (if d ≤ n ∧ n % 2 = d % 2 then Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) *
        (hbar : ℂ) * (omega : ℂ))) else 0) • scaledHermiteEigenstate lam0 hlam n := by
  rw [rhoTruncOp_def, scaledHermiteEigenstate_def]
  exact diagSumCLM_apply_basis _ (summable_norm_trunc_boltzmann hpos _) n

private lemma rhoTruncOp_eq_sub_parity (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, p n ↔ n % 2 = d % 2) :
    rhoTruncOp d lam0 hlam beta hbar omega =
      diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) (fun n : ℕ ↦ if p n then
          Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0) -
        ∑ n ∈ (Finset.range d).filter p, Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) *
          (hbar : ℂ) * (omega : ℂ))) • InnerProductSpace.rankOne ℂ
            (scaledHermiteEigenstate lam0 hlam n) (scaledHermiteEigenstate lam0 hlam n) := by
  let c : ℕ → ℂ := fun n ↦
    Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))
  let a := fun n ↦ (if p n then c n else 0) • InnerProductSpace.rankOne ℂ
    (scaledHermiteEigenstate lam0 hlam n) (scaledHermiteEigenstate lam0 hlam n)
  have hfull : HasSum a (diagSumCLM (scaledHermiteHilbertBasis lam0 hlam)
      fun n ↦ if p n then c n else 0) := by
    simpa only [a, scaledHermiteEigenstate_def] using
      hasSum_diagSumCLM _ (summable_norm_trunc_boltzmann hpos p)
  have hzero : ∀ m ∉ Set.range (fun n : ℕ ↦ n + d), (if d ≤ m then a m else 0) = 0 :=
    fun m hm ↦ by simp [show ¬d ≤ m from fun _ ↦ hm ⟨m - d, by dsimp; omega⟩]
  have htail := (Function.Injective.hasSum_iff (add_left_injective d) hzero).mp
    (((hasSum_nat_add_iff' d).mpr hfull).congr_fun fun _ ↦ by simp)
  have htrunc : HasSum (fun m ↦ if d ≤ m then a m else 0)
      (rhoTruncOp d lam0 hlam beta hbar omega) := by
    rw [rhoTruncOp_def]
    refine (hasSum_diagSumCLM _ (summable_norm_trunc_boltzmann hpos
      (fun m ↦ d ≤ m ∧ m % 2 = d % 2))).congr_fun fun m ↦ ?_
    simp only [a, c, scaledHermiteEigenstate_def, hp m]
    by_cases hdm : d ≤ m <;> by_cases hmod : m % 2 = d % 2 <;> simp [hdm, hmod]
  rw [show ∑ n ∈ (Finset.range d).filter p,
        c n • InnerProductSpace.rankOne ℂ (scaledHermiteEigenstate lam0 hlam n)
          (scaledHermiteEigenstate lam0 hlam n) = ∑ n ∈ Finset.range d, a n from by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases h : p n <;> simp [a, h]]
  exact htrunc.unique htail

/-- Parity-tail representation of `rhoTruncOp`. -/
theorem rhoTruncOp_eq_sub (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoTruncOp d lam0 hlam beta hbar omega =
      diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) (fun n : ℕ ↦ if n % 2 = d % 2 then
          Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0) -
        ∑ n ∈ (Finset.range d).filter (fun n ↦ n % 2 = d % 2), Complex.exp (-(((n : ℂ) + 1 / 2) *
          (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) • InnerProductSpace.rankOne ℂ
            (scaledHermiteEigenstate lam0 hlam n) (scaledHermiteEigenstate lam0 hlam n) :=
  rhoTruncOp_eq_sub_parity d hlam hpos (fun n ↦ n % 2 = d % 2) fun _ ↦ Iff.rfl

/-- Even-$d$ operator identity: `rhoTruncOp d` equals `rhoHoEvenOp` minus the even `n < d` sum. -/
theorem rhoTruncOp_eq_even {d : ℕ} (hd : Even d) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoTruncOp d lam0 hlam beta hbar omega = rhoHoEvenOp lam0 hlam beta hbar omega -
        ∑ n ∈ (Finset.range d).filter Even, Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) *
          (hbar : ℂ) * (omega : ℂ))) • InnerProductSpace.rankOne ℂ
            (scaledHermiteEigenstate lam0 hlam n) (scaledHermiteEigenstate lam0 hlam n) := by
  rw [rhoHoEvenOp_def]; exact rhoTruncOp_eq_sub_parity d hlam hpos Even
    fun n ↦ by rw [Nat.even_iff, Nat.even_iff.mp hd]

/-- Odd-$d$ operator identity: `rhoTruncOp d` equals `rhoHoOddOp` minus the odd `n < d` sum. -/
theorem rhoTruncOp_eq_odd {d : ℕ} (hd : Odd d) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoTruncOp d lam0 hlam beta hbar omega = rhoHoOddOp lam0 hlam beta hbar omega -
        ∑ n ∈ (Finset.range d).filter Odd, Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) *
          (hbar : ℂ) * (omega : ℂ))) • InnerProductSpace.rankOne ℂ
            (scaledHermiteEigenstate lam0 hlam n) (scaledHermiteEigenstate lam0 hlam n) := by
  rw [rhoHoOddOp_def]; exact rhoTruncOp_eq_sub_parity d hlam hpos Odd
    fun n ↦ by rw [Nat.odd_iff, Nat.odd_iff.mp hd]

private lemma truncBoltzmann_nonneg (d : ℕ) (beta hbar omega : ℝ) (n : ℕ) :
    0 ≤ if d ≤ n ∧ n % 2 = d % 2 then
      Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 := by
  split_ifs <;> positivity

private lemma summable_truncBoltzmann (d : ℕ) {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) :
    Summable fun n : ℕ ↦ if d ≤ n ∧ n % 2 = d % 2 then
      Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 :=
  (summable_boltzmann_real hpos).of_nonneg_of_le (truncBoltzmann_nonneg d beta hbar omega)
    fun _ ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

private lemma rhoTruncOp_ofReal (d : ℕ) (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoTruncOp d lam0 hlam beta hbar omega = diagSumCLM (scaledHermiteHilbertBasis lam0 hlam)
      fun n : ℕ ↦ ((if d ≤ n ∧ n % 2 = d % 2 then
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 : ℝ) : ℂ) := by
  rw [rhoTruncOp_def]
  congr 1
  ext n
  split_ifs
  · exact boltzmann_ofReal n beta hbar omega
  · exact Complex.ofReal_zero.symm

/-- Positivity of `rhoTruncOp` for `0 < beta * hbar * omega`. -/
theorem isPositive_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (rhoTruncOp d lam0 hlam beta hbar omega).IsPositive := by
  rw [rhoTruncOp_ofReal]
  exact isPositive_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (truncBoltzmann_nonneg d beta hbar omega) (summable_truncBoltzmann d hpos)

/-- Loewner nonnegativity `0 ≤ rhoTruncOp` for `0 < beta * hbar * omega`. -/
theorem nonneg_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : 0 ≤ rhoTruncOp d lam0 hlam beta hbar omega :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rhoTruncOp d hlam hpos)

/-- Self-adjointness of `rhoTruncOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : IsSelfAdjoint (rhoTruncOp d lam0 hlam beta hbar omega) :=
  (isPositive_rhoTruncOp d hlam hpos).isSelfAdjoint

/-- Trace-class membership of `rhoTruncOp` for `0 < beta * hbar * omega`. -/
theorem mem_traceClass_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoTruncOp d lam0 hlam beta hbar omega ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule := by
  rw [rhoTruncOp_ofReal]
  exact mem_traceClass_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (truncBoltzmann_nonneg d beta hbar omega) (summable_truncBoltzmann d hpos)

/-- Canonical trace $\mathrm{Tr}(\varrho_d(\beta)) = Z_d(\beta)$. -/
theorem operatorTrace_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    (rhoTruncOp d lam0 hlam beta hbar omega).operatorTrace =
      ((zTrunc d beta hbar omega : ℝ) : ℂ) := by
  rw [rhoTruncOp_ofReal, zTrunc_eq_tsum_ite]
  exact operatorTrace_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (truncBoltzmann_nonneg d beta hbar omega) (summable_truncBoltzmann d hpos)

/-- Normalized truncated operator $Z_d(\beta)^{-1} \varrho_d(\beta)$ is a density operator
for `0 < beta * hbar * omega`. -/
theorem isDensityOperator_rhoTruncOp (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    (((zTrunc d beta hbar omega : ℝ) : ℂ)⁻¹ •
      rhoTruncOp d lam0 hlam beta hbar omega).IsDensityOperator := by
  rw [rhoTruncOp_ofReal, zTrunc_eq_tsum_ite]
  exact isDensityOperator_smul_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (truncBoltzmann_nonneg d beta hbar omega) (summable_truncBoltzmann d hpos)
    (by simpa only [zTrunc_eq_tsum_ite] using zTrunc_pos d hpos)

/-- Zero-truncation partition function complementarity $Z_0(\beta) + Z_1(\beta) =
Z_{\mathrm{ho}}(\beta)$. -/
theorem zTrunc_zero_add_one {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    zTrunc 0 beta hbar omega + zTrunc 1 beta hbar omega = zHo beta hbar omega := by
  rw [← zHoEven_eq_zTrunc_zero, ← zHoOdd_eq_zTrunc_one, zHoEven_add_zHoOdd hpos]

/-- Zero-truncation operator complementarity $\varrho_0(\beta) + \varrho_1(\beta) =
\varrho_{\mathrm{ho}}(\beta)$. -/
theorem rhoTruncOp_zero_add_one {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoTruncOp 0 lam0 hlam beta hbar omega + rhoTruncOp 1 lam0 hlam beta hbar omega =
      rhoHoOp lam0 hlam beta hbar omega := by
  have h0 : rhoTruncOp 0 lam0 hlam beta hbar omega = rhoHoEvenOp lam0 hlam beta hbar omega := by
    rw [rhoTruncOp_eq_even Even.zero hlam hpos, Finset.range_zero, Finset.filter_empty,
      Finset.sum_empty, sub_zero]
  have h1 : rhoTruncOp 1 lam0 hlam beta hbar omega = rhoHoOddOp lam0 hlam beta hbar omega := by
    have hf : (Finset.range 1).filter Odd = ∅ := by decide
    rw [rhoTruncOp_eq_odd odd_one hlam hpos, hf, Finset.sum_empty, sub_zero]
  rw [h0, h1, rhoHoEvenOp_add_rhoHoOddOp hlam hpos]

/-! ### 2. Truncated Position Diagonal -/

/-- Finite even-parity thermal subtraction $f_d^{\mathrm{even}}(q; \beta)$. -/
def fTruncEven (d : ℕ) (lam0 beta hbar omega q : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range d).filter Even,
    Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) * scaledHermiteFunction lam0 n q ^ 2

/-- Definitional unfolding of `fTruncEven`. -/
theorem fTruncEven_def (d : ℕ) (lam0 beta hbar omega q : ℝ) :
    fTruncEven d lam0 beta hbar omega q = ∑ n ∈ (Finset.range d).filter Even,
      Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
        scaledHermiteFunction lam0 n q ^ 2 := by rfl

/-- Finite odd-parity thermal subtraction $f_d^{\mathrm{odd}}(q; \beta)$. -/
def fTruncOdd (d : ℕ) (lam0 beta hbar omega q : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range d).filter Odd,
    Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) * scaledHermiteFunction lam0 n q ^ 2

/-- Definitional unfolding of `fTruncOdd`. -/
theorem fTruncOdd_def (d : ℕ) (lam0 beta hbar omega q : ℝ) :
    fTruncOdd d lam0 beta hbar omega q = ∑ n ∈ (Finset.range d).filter Odd,
      Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
        scaledHermiteFunction lam0 n q ^ 2 := by rfl

/-- Diagonal position density $\varrho_d(q; \beta)$ dispatched on the parity of `d`. -/
def rhoTruncDiag (d : ℕ) (lam0 beta hbar omega q : ℝ) : ℝ :=
  if Even d then rhoHoEvenDiag lam0 beta hbar omega q - fTruncEven d lam0 beta hbar omega q
  else rhoHoOddDiag lam0 beta hbar omega q - fTruncOdd d lam0 beta hbar omega q

/-- Definitional unfolding of `rhoTruncDiag`. -/
theorem rhoTruncDiag_def (d : ℕ) (lam0 beta hbar omega q : ℝ) :
    rhoTruncDiag d lam0 beta hbar omega q =
      if Even d then rhoHoEvenDiag lam0 beta hbar omega q - fTruncEven d lam0 beta hbar omega q
      else rhoHoOddDiag lam0 beta hbar omega q - fTruncOdd d lam0 beta hbar omega q := by rfl

/-- Even-$d$ formula for `rhoTruncDiag`. -/
theorem rhoTruncDiag_even {d : ℕ} (hd : Even d) (lam0 beta hbar omega q : ℝ) :
    rhoTruncDiag d lam0 beta hbar omega q = rhoHoEvenDiag lam0 beta hbar omega q -
      fTruncEven d lam0 beta hbar omega q := by simp only [rhoTruncDiag_def, hd, ↓reduceIte]

/-- Odd-$d$ formula for `rhoTruncDiag`. -/
theorem rhoTruncDiag_odd {d : ℕ} (hd : Odd d) (lam0 beta hbar omega q : ℝ) :
    rhoTruncDiag d lam0 beta hbar omega q = rhoHoOddDiag lam0 beta hbar omega q -
      fTruncOdd d lam0 beta hbar omega q := by
  simp only [rhoTruncDiag_def, Nat.not_even_iff_odd.mpr hd, ↓reduceIte]

/-- Normalized even-$d$ probability distribution $Z_d(\beta)^{-1}\varrho_d^{\mathrm{even}}$. -/
theorem inv_zTrunc_mul_rhoTruncDiag_even {d : ℕ} (hd : Even d) (lam0 beta hbar omega q : ℝ) :
    (zTrunc d beta hbar omega)⁻¹ * rhoTruncDiag d lam0 beta hbar omega q =
      (zTrunc d beta hbar omega)⁻¹ * (rhoHoEvenDiag lam0 beta hbar omega q -
        fTruncEven d lam0 beta hbar omega q) := by rw [rhoTruncDiag_even hd]

/-- Normalized odd-$d$ probability distribution $Z_d(\beta)^{-1}\varrho_d^{\mathrm{odd}}$. -/
theorem inv_zTrunc_mul_rhoTruncDiag_odd {d : ℕ} (hd : Odd d) (lam0 beta hbar omega q : ℝ) :
    (zTrunc d beta hbar omega)⁻¹ * rhoTruncDiag d lam0 beta hbar omega q =
      (zTrunc d beta hbar omega)⁻¹ * (rhoHoOddDiag lam0 beta hbar omega q -
        fTruncOdd d lam0 beta hbar omega q) := by rw [rhoTruncDiag_odd hd]

private lemma hasSum_shift_step2 {g : ℕ → ℝ} {p : ℕ → Prop} [DecidablePred p] {d : ℕ} {R : ℝ}
    (hsum : HasSum (fun n : ℕ ↦ if p n then g n else 0) R)
    (hiff : ∀ m : ℕ, p (m + d) ↔ ∃ n : ℕ, m = 2 * n) :
    HasSum (fun n : ℕ ↦ g (d + 2 * n)) (R - ∑ i ∈ (Finset.range d).filter p, g i) := by
  have hshift : HasSum (fun m : ℕ ↦ if p (m + d) then g (m + d) else 0)
      (R - ∑ i ∈ (Finset.range d).filter p, g i) := by
    rw [Finset.sum_filter]; exact (hasSum_nat_add_iff' d).mpr hsum
  have hzero : ∀ m ∉ Set.range (fun n : ℕ ↦ 2 * n),
      (if p (m + d) then g (m + d) else 0) = 0 := fun m hm ↦ by
    simp [show ¬p (m + d) from fun h ↦ hm (let ⟨n, hn⟩ := (hiff m).mp h; ⟨n, hn.symm⟩)]
  refine ((Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) hzero).mpr
    hshift).congr_fun fun n ↦ ?_
  have hp : p (d + 2 * n) := add_comm d (2 * n) ▸ (hiff (2 * n)).mpr ⟨n, rfl⟩
  simp only [Function.comp_apply, add_comm (2 * n) d, hp, ↓reduceIte]

/-- Spectral series $\sum_{n=0}^{\infty} e^{-(d + 2n + 1/2)\beta\hbar\omega}
(\psi_{d+2n}^{(\lambda_0)}(q))^2 = \varrho_d(q; \beta)$. -/
theorem hasSum_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)) *
        scaledHermiteFunction lam0 (d + 2 * n) q ^ 2)
      (rhoTruncDiag d lam0 beta hbar omega q) := by
  rcases Nat.even_or_odd d with hd | hd
  · rw [rhoTruncDiag_even hd, fTruncEven_def]
    exact hasSum_shift_step2 (hasSum_rhoHoEvenDiag hlam hpos q) fun m ↦ by
      rw [Nat.even_add]; simp [hd, even_iff_exists_two_mul]
  · rw [rhoTruncDiag_odd hd, fTruncOdd_def]
    refine hasSum_shift_step2 (hasSum_rhoHoOddDiag hlam hpos q) fun m ↦ ?_
    rcases hd with ⟨r, rfl⟩; exact ⟨fun ⟨k, _⟩ ↦ ⟨k - r, by omega⟩, fun ⟨n, _⟩ ↦ ⟨r + n, by omega⟩⟩

/-- Nonnegativity `0 ≤ rhoTruncDiag d lam0 beta hbar omega q`. -/
theorem rhoTruncDiag_nonneg (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) : 0 ≤ rhoTruncDiag d lam0 beta hbar omega q :=
  (hasSum_rhoTruncDiag d hlam hpos q).nonneg fun _ ↦ by positivity

/-- Even spatial parity of `rhoTruncDiag` under `q ↦ -q`. -/
theorem rhoTruncDiag_neg (d : ℕ) (lam0 beta hbar omega q : ℝ) :
    rhoTruncDiag d lam0 beta hbar omega (-q) = rhoTruncDiag d lam0 beta hbar omega q := by
  simp [rhoTruncDiag_def, fTruncEven_def, fTruncOdd_def, rhoHoEvenDiag_def, rhoHoOddDiag_def,
    scaledHermiteFunction_sq_neg]

/-! ### 3. Appendix 5.1 Finite Boltzmann Sums and Consistency Integrals -/

private lemma sum_range_boltzmann_step2 (a k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∑ j ∈ Finset.range k, Real.exp (-(((a + 2 * j : ℕ) : ℝ) + 1 / 2) * x) =
      (1 / 2 : ℝ) * (Real.exp (-((a : ℝ) - 1 / 2) * x) -
        Real.exp (-(((a + 2 * k : ℕ) : ℝ) - 1 / 2) * x)) * Real.csch x := by
  have hr : Real.exp (-(2 * x)) ≠ 1 := by simp [hx]
  have hdiff : Real.exp x - Real.exp (-x) ≠ 0 :=
    fun h0 ↦ Real.sinh_ne_zero.mpr hx (by rw [Real.sinh_eq, h0, zero_div])
  rw [show (fun j : ℕ ↦ Real.exp (-(((a + 2 * j : ℕ) : ℝ) + 1 / 2) * x)) = fun j ↦
      Real.exp (-((a : ℝ) + 1 / 2) * x) * (Real.exp (-(2 * x))) ^ j from funext fun j ↦ by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring,
    ← Finset.mul_sum, geom_sum_eq hr, Real.csch_def, Real.sinh_eq, inv_div]
  have hden : Real.exp x * (Real.exp (-(2 * x)) - 1) = -(Real.exp x - Real.exp (-x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show x + -(2 * x) = -x by ring]; ring
  have hnum : Real.exp (-((a : ℝ) + 1 / 2) * x) * Real.exp x * (Real.exp (-(2 * x)) ^ k - 1) =
      Real.exp (-(((a + 2 * k : ℕ) : ℝ) - 1 / 2) * x) - Real.exp (-((a : ℝ) - 1 / 2) * x) := by
    rw [mul_sub, mul_one, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [show Real.exp (-((a : ℝ) + 1 / 2) * x) * ((Real.exp (-(2 * x)) ^ k - 1) /
      (Real.exp (-(2 * x)) - 1)) = (Real.exp (-((a : ℝ) + 1 / 2) * x) * Real.exp x *
      (Real.exp (-(2 * x)) ^ k - 1)) / (Real.exp x * (Real.exp (-(2 * x)) - 1)) by
    field_simp [(Real.exp_pos x).ne', sub_ne_zero.mpr hr], hnum, hden]
  field_simp [hdiff]; ring

/-- Closed-form finite geometric sum over even states below even `d`. -/
theorem sum_even_boltzmann_range {d : ℕ} (hd : Even d) {x : ℝ} (hx : x ≠ 0) :
    ∑ n ∈ (Finset.range d).filter Even, Real.exp (-((n : ℝ) + 1 / 2) * x) =
      (1 / 2 : ℝ) * (Real.exp (x / 2) - Real.exp (-((d : ℝ) - 1 / 2) * x)) * Real.csch x := by
  rcases even_iff_exists_two_mul.mp hd with ⟨k, rfl⟩
  rw [show (Finset.range (2 * k)).filter Even = (Finset.range k).image (2 * ·) from by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨_, h⟩ ↦ let ⟨j, _⟩ := even_iff_exists_two_mul.mp h; ⟨j, by omega, by omega⟩,
        fun ⟨j, _, h⟩ ↦ ⟨by omega, h ▸ even_two_mul j⟩⟩,
    Finset.sum_image fun _ _ _ _ h ↦ by omega]
  have hst := sum_range_boltzmann_step2 0 k hx; simp only [zero_add, Nat.cast_zero] at hst
  rwa [show -((0 : ℝ) - 1 / 2) * x = x / 2 by ring] at hst

/-- Closed-form finite geometric sum over odd states below odd `d`. -/
theorem sum_odd_boltzmann_range {d : ℕ} (hd : Odd d) {x : ℝ} (hx : x ≠ 0) :
    ∑ n ∈ (Finset.range d).filter Odd, Real.exp (-((n : ℝ) + 1 / 2) * x) =
      (1 / 2 : ℝ) * (Real.exp (-(x / 2)) - Real.exp (-((d : ℝ) - 1 / 2) * x)) *
        Real.csch x := by
  rcases hd with ⟨k, rfl⟩
  rw [show (Finset.range (2 * k + 1)).filter Odd = (Finset.range k).image (1 + 2 * ·) from by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨j, _⟩⟩ ↦ ⟨j, by omega, by omega⟩, fun ⟨j, _, _⟩ ↦ ⟨by omega, ⟨j, by omega⟩⟩⟩,
    Finset.sum_image fun _ _ _ _ h ↦ by omega]
  have hst := sum_range_boltzmann_step2 1 k hx; simp only [Nat.cast_one] at hst
  rwa [Nat.add_comm 1 (2 * k), show -((1 : ℝ) - 1 / 2) * x = -(x / 2) by ring] at hst

private lemma integral_sum_hermite_sq (s : Finset ℕ) {lam0 : ℝ} (hlam : 0 < lam0)
    (beta hbar omega : ℝ) :
    ∫ q : ℝ, ∑ n ∈ s, Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
        scaledHermiteFunction lam0 n q ^ 2 =
      ∑ n ∈ s, Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  rw [integral_finsetSum _ fun n _ ↦ by
    simpa only [sq] using (integrable_scaledHermiteFunction_mul lam0 n n).const_mul _]
  exact Finset.sum_congr rfl fun n _ ↦ by
    simp only [integral_const_mul, sq, integral_scaledHermiteFunction_mul hlam n n, ↓reduceIte,
      mul_one]

/-- Integrability of `fTruncEven d lam0 beta hbar omega` on `ℝ`. -/
theorem integrable_fTruncEven (d : ℕ) (lam0 beta hbar omega : ℝ) :
    Integrable (fun q : ℝ ↦ fTruncEven d lam0 beta hbar omega q) := by
  simp_rw [fTruncEven_def]; exact integrable_finsetSum _ fun n _ ↦ by
    simpa only [sq] using (integrable_scaledHermiteFunction_mul lam0 n n).const_mul _

/-- Integrability of `fTruncOdd d lam0 beta hbar omega` on `ℝ`. -/
theorem integrable_fTruncOdd (d : ℕ) (lam0 beta hbar omega : ℝ) :
    Integrable (fun q : ℝ ↦ fTruncOdd d lam0 beta hbar omega q) := by
  simp_rw [fTruncOdd_def]; exact integrable_finsetSum _ fun n _ ↦ by
    simpa only [sq] using (integrable_scaledHermiteFunction_mul lam0 n n).const_mul _

/-- Integrability of `rhoTruncDiag d lam0 beta hbar omega` on `ℝ`. -/
theorem integrable_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ rhoTruncDiag d lam0 beta hbar omega q) := by
  rcases Nat.even_or_odd d with hd | hd
  · simp_rw [rhoTruncDiag_even hd]
    exact (integrable_rhoHoEvenDiag hlam hpos).sub (integrable_fTruncEven d _ _ _ _)
  · simp_rw [rhoTruncDiag_odd hd]
    exact (integrable_rhoHoOddDiag hlam hpos).sub (integrable_fTruncOdd d _ _ _ _)

/-- Spatial integral of `fTruncEven` for `0 < lam0`. -/
theorem integral_fTruncEven (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    ∫ q : ℝ, fTruncEven d lam0 beta hbar omega q = ∑ n ∈ (Finset.range d).filter Even,
      Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [fTruncEven_def]; exact integral_sum_hermite_sq _ hlam beta hbar omega

/-- Spatial integral of `fTruncOdd` for `0 < lam0`. -/
theorem integral_fTruncOdd (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    ∫ q : ℝ, fTruncOdd d lam0 beta hbar omega q = ∑ n ∈ (Finset.range d).filter Odd,
      Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [fTruncOdd_def]; exact integral_sum_hermite_sq _ hlam beta hbar omega

/-- Even-$d$ consistency integral splitting. -/
theorem integral_rhoTruncDiag_even_sub {d : ℕ} (hd : Even d) {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoTruncDiag d lam0 beta hbar omega q = zHoEven beta hbar omega -
      ∑ n ∈ (Finset.range d).filter Even,
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [rhoTruncDiag_even hd]
  rw [integral_sub (integrable_rhoHoEvenDiag hlam hpos) (integrable_fTruncEven d _ _ _ _),
    integral_rhoHoEvenDiag_eq_zHoEven hlam hpos, integral_fTruncEven d hlam]

/-- Even-$d$ trace integral $\int \varrho_d\,dq =
\frac{1}{2}e^{-(d-1/2)\beta\hbar\omega}\mathrm{csch}(\beta\hbar\omega)$. -/
theorem integral_rhoTruncDiag_even {d : ℕ} (hd : Even d) {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoTruncDiag d lam0 beta hbar omega q = (1 / 2 : ℝ) *
      Real.exp (-((d : ℝ) - 1 / 2) * (beta * hbar * omega)) * Real.csch (beta * hbar * omega) := by
  rw [integral_rhoTruncDiag_even_sub hd hlam hpos, zHoEven_eq hpos,
    sum_even_boltzmann_range hd hpos.ne']; ring

/-- Odd-$d$ consistency integral splitting. -/
theorem integral_rhoTruncDiag_odd_sub {d : ℕ} (hd : Odd d) {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoTruncDiag d lam0 beta hbar omega q = zHoOdd beta hbar omega -
      ∑ n ∈ (Finset.range d).filter Odd,
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [rhoTruncDiag_odd hd]
  rw [integral_sub (integrable_rhoHoOddDiag hlam hpos) (integrable_fTruncOdd d _ _ _ _),
    integral_rhoHoOddDiag_eq_zHoOdd hlam hpos, integral_fTruncOdd d hlam]

/-- Odd-$d$ trace integral $\int \varrho_d\,dq =
\frac{1}{2}e^{-(d-1/2)\beta\hbar\omega}\mathrm{csch}(\beta\hbar\omega)$. -/
theorem integral_rhoTruncDiag_odd {d : ℕ} (hd : Odd d) {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoTruncDiag d lam0 beta hbar omega q = (1 / 2 : ℝ) *
      Real.exp (-((d : ℝ) - 1 / 2) * (beta * hbar * omega)) * Real.csch (beta * hbar * omega) := by
  rw [integral_rhoTruncDiag_odd_sub hd hlam hpos, zHoOdd_eq hpos,
    sum_odd_boltzmann_range hd hpos.ne']; ring

/-- Trace normalization integral $\int_{-\infty}^{\infty} \varrho_d(q; \beta)\,dq = Z_d(\beta)$. -/
theorem integral_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoTruncDiag d lam0 beta hbar omega q = zTrunc d beta hbar omega := by
  rcases Nat.even_or_odd d with hd | hd
  · exact (integral_rhoTruncDiag_even hd hlam hpos).trans (zTrunc_eq d hpos).symm
  · exact (integral_rhoTruncDiag_odd hd hlam hpos).trans (zTrunc_eq d hpos).symm

/-- Nonnegativity of the normalized truncated thermal probability density
$Z_d(\beta)^{-1} \varrho_d(q; \beta)$. -/
theorem inv_zTrunc_mul_rhoTruncDiag_nonneg (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    0 ≤ (zTrunc d beta hbar omega)⁻¹ * rhoTruncDiag d lam0 beta hbar omega q :=
  mul_nonneg (inv_nonneg.mpr (zTrunc_pos d hpos).le) (rhoTruncDiag_nonneg d hlam hpos q)

/-- Unit normalization $\int_{-\infty}^{\infty} Z_d(\beta)^{-1}\varrho_d(q; \beta)\,dq = 1$. -/
theorem integral_inv_zTrunc_mul_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, (zTrunc d beta hbar omega)⁻¹ * rhoTruncDiag d lam0 beta hbar omega q = 1 := by
  rw [integral_const_mul, integral_rhoTruncDiag d hlam hpos,
    inv_mul_cancel₀ (zTrunc_pos d hpos).ne']

end Papers.arxiv_2306_02695

end
