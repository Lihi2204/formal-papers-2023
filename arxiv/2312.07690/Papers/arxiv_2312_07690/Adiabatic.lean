module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro C. S. Costa, Dong An, Ryan Babbush,
   Dominic Berry, "The discrete adiabatic quantum linear system solver has lower constant
   factors than the randomized adiabatic solver", arXiv:2312.07690,
   https://arxiv.org/abs/2312.07690, DOI: https://doi.org/10.22331/q-2025-10-20-1887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07690.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adiabatic Hamiltonians, Spectral Gaps, and Schedules (Section 2 of arXiv:2312.07690)

Formalization of the background adiabatic quantum linear system solver (QLSP) theory in
Section 2 (`sec:back`, `sec:PD`, `sec:non_herm`, `sec:RD`) of Costa, An, Babbush, and Berry,
`arXiv:2312.07690`:

* Positive-definite QLSP Hamiltonians `H_0`, `H_1`, `H(s)`: Hermiticity, zero eigenstates
  `|0, b⟩`, `|0, A⁻¹ b⟩`, `|0, A_f⁻¹ b⟩`, and exact spectral gap lower bound
  `Δ_0(f) = 1 - f + f / κ` (Eqs. 1–4).
* Discrete quantum walk schedule `f(s)` (Eqs. 5–7): boundary conditions `f(0) = 0`, `f(1) = 1`,
  monotonicity, exact ODE `f'(s) = d_p Δ_0(s)^p`, normalization integral
  `d_p = ∫₀¹ (1 - u + u / κ)^{-p} du`, and formalization-note counterexample for integrating
  with respect to `s` instead of `u` (L216).
* Non-Hermitian Hermitianization `𝐀`, `A(f)`, `H(s)` (Eqs. 8–12): Hermiticity, zero
  eigenstates, block-diagonal identity for `A(f)²`, exact spectral gap lower bound
  `√((1 - f)² + (f / κ)²) ≥ (1 - f + f / κ) / √2`, linear interpolation equivalence, and
  formalization-note counterexample for the swapped `σ_+`/`σ_-` convention in Eq. (11)
  (`eq:H0H1_general`, L260–263).
* Randomized adiabatic schedule `f(v)` and endpoints `v_a`, `v_b` (Section 2.2, L284–347):
  exact boundary values `f(v_a) = 0`, `f(v_b) = 1`, monotonicity, eigenpath ODE
  `f'(v) = √((1 - f(v))² + (f(v) / κ)²) / √2`, logarithmic length `v_b - v_a = Θ(log κ)`,
  unitarity of the randomized evolution operator `∏ e^{-i t_j H(v_j)}`, step-count fidelity
  inequality `(1 - (v_b - v_a)² / q²)^q ≥ 1 - δ`, and the leading-order constant comparison
  `2 < 3 e / 2` (L347).
-/

public section

namespace Papers.arxiv_2312_07690

open Matrix Finset Real
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### General Spectral Gap Lemma for Off-Diagonal Block Hamiltonians -/

private lemma star_vecMul_eq_star_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ᵥ* M = star (Mᴴ *ᵥ v) := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- General spectral gap lower bound for an off-diagonal Hermitian block matrix
`H = [[0, M Q_b], [Q_b M, 0]]`: if `M` is Hermitian and satisfies `c ‖v‖ ≤ ‖M v‖` for all `v`,
then every nonzero eigenvalue `μ` of `H` satisfies `c ≤ ‖μ‖`. -/
theorem blockOffDiag_eigenvalue_norm_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1)
    {c : ℝ} (hMc : ∀ v : EuclideanSpace ℂ ι, c * ‖v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖)
    {w : EuclideanSpace ℂ (Bool × ι)} (hw : w ≠ 0) {μ : ℂ} (hμ : μ ≠ 0)
    (heig : (ketBraBit false true ⊗ₖ (M * projPerp b) +
      ketBraBit true false ⊗ₖ (projPerp b * M)) *ᵥ w.ofLp = μ • w.ofLp) :
    c ≤ ‖μ‖ := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ w.ofLp (false, i)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ w.ofLp (true, i)
  have htop : (M * projPerp b) *ᵥ v.ofLp = μ • u.ofLp := by
    ext i
    have h := congrFun heig (false, i)
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ketBraBit_kronecker_mulVec, ↓reduceIte, Bool.false_eq_true, add_zero] at h
    exact h
  have hbot : (projPerp b * M) *ᵥ u.ofLp = μ • v.ofLp := by
    ext i
    have h := congrFun heig (true, i)
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ketBraBit_kronecker_mulVec, Bool.true_eq_false, ↓reduceIte, zero_add] at h
    exact h
  have hv_range : projPerp b *ᵥ v.ofLp = v.ofLp := by
    refine projPerp_mulVec_of_eq hb (w := μ⁻¹ • (M *ᵥ u.ofLp)) ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hbot, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hMv : M *ᵥ v.ofLp = μ • u.ofLp := by
    rw [← hv_range, Matrix.mulVec_mulVec, htop]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hu0 : u = 0 := by
      have hμu : μ • u.ofLp = 0 := by
        rw [← hMv, hv0]
        simp
      ext i
      have hi := congrFun hμu i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hμ
    apply hw
    ext ⟨a, i⟩
    cases a
    · exact congrFun (congrArg WithLp.ofLp hu0) i
    · exact congrFun (congrArg WithLp.ofLp hv0) i
  have hdot_eq : μ * (star v.ofLp ⬝ᵥ v.ofLp) = star μ * (star u.ofLp ⬝ᵥ u.ofLp) := by
    have h1 : μ * (star v.ofLp ⬝ᵥ v.ofLp) = star v.ofLp ⬝ᵥ (μ • v.ofLp) := by
      rw [dotProduct_smul, smul_eq_mul]
    rw [h1, ← hbot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hQv : star v.ofLp ᵥ* projPerp b = star v.ofLp := by
      rw [star_vecMul_eq_star_mulVec, projPerp_isHermitian b, hv_range]
    have hstep1 : star v.ofLp ᵥ* projPerp b ⬝ᵥ (M *ᵥ u.ofLp) =
        star (M *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by
      rw [hQv, Matrix.dotProduct_mulVec, star_vecMul_eq_star_mulVec, hM]
    rw [hstep1, hMv, star_smul, smul_dotProduct, smul_eq_mul]
  have hnorm_eq : ‖u‖ = ‖v‖ := by
    have hnorm_dot : ‖μ * (star v.ofLp ⬝ᵥ v.ofLp)‖ = ‖star μ * (star u.ofLp ⬝ᵥ u.ofLp)‖ :=
      congrArg norm hdot_eq
    have hdv : star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      simpa [dotProduct] using sum_star_mul_self_eq_norm_sq v
    have hdu : star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      simpa [dotProduct] using sum_star_mul_self_eq_norm_sq u
    rw [hdv, hdu, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hnorm_dot
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hμ) hnorm_dot.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hbound := hMc v
  have hMv_norm : ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ = ‖μ‖ * ‖v‖ := by
    have heq : WithLp.toLp 2 (M *ᵥ v.ofLp) = μ • u := by
      ext i; exact congrFun hMv i
    rw [heq, norm_smul, hnorm_eq]
  rw [hMv_norm] at hbound
  exact le_of_mul_le_mul_right hbound (norm_pos_iff.mpr hv_ne)

/-! ### Positive-Definite QLSP Hamiltonians and Spectral Gap (Section 2.1.1) -/

/-- `H_0` is Hermitian for any vector `b` (Eq. 2). -/
theorem pdH0_isHermitian {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    (pdH0 b).IsHermitian := by
  rw [pdH0_eq_blocks, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ketBraBit_conjTranspose, ketBraBit_conjTranspose, projPerp_isHermitian, add_comm]

/-- `H_1` is Hermitian whenever `A` is Hermitian (Eq. 3). -/
theorem pdH1_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : EuclideanSpace ℂ ι) :
    (pdH1 A b).IsHermitian := by
  rw [pdH1_eq_blocks, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ketBraBit_conjTranspose, ketBraBit_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, projPerp_isHermitian, hA, add_comm]

/-- `H(s) = (1 - f) H_0 + f H_1` is Hermitian whenever `A` is Hermitian (Eq. 1). -/
theorem pdHamiltonian_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    (pdHamiltonian A b f).IsHermitian := by
  rw [pdHamiltonian_eq_linear, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal, pdH0_isHermitian, pdH1_isHermitian hA]

/-- `|0, b⟩` is a zero-eigenstate of `H_0` (Section 2.1.1, L204). -/
theorem pdH0_mulVec_zeroKetProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    pdH0 b *ᵥ (zeroKetProd b).ofLp = 0 := by
  rw [pdH0_eq_blocks]
  ext ⟨a, i⟩
  simp only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, ketBraBit_kronecker_mulVec,
    zeroKetProd_apply]
  cases a
  · simp [Matrix.mulVec, dotProduct]
  · simp [projPerp_mulVec_self hb]

/-- `|0, A⁻¹ b⟩` is a zero-eigenstate of `H_1` (Section 2.1.1, L204). -/
theorem pdH1_mulVec_zeroKetProd_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    pdH1 A b *ᵥ (zeroKetProd (WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp))).ofLp = 0 := by
  rw [pdH1_eq_blocks]
  ext ⟨a, i⟩
  simp only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, ketBraBit_kronecker_mulVec,
    zeroKetProd_apply]
  cases a
  · simp [Matrix.mulVec, dotProduct]
  · have hmul : (projPerp b * A) *ᵥ (A⁻¹ *ᵥ b.ofLp) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one,
        projPerp_mulVec_self hb]
    simpa using congrFun hmul i

/-- `|0, A_f⁻¹ b⟩` is a zero-eigenstate of `H(s)` whenever `A_f = (1 - f) I + f A` is invertible. -/
theorem pdHamiltonian_mulVec_zeroKetProd_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) (f : ℝ)
    (hAf : IsUnit (((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A).det) :
    pdHamiltonian A b f *ᵥ
      (zeroKetProd (WithLp.toLp 2
        ((((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A)⁻¹ *ᵥ b.ofLp))).ofLp = 0 := by
  rw [pdHamiltonian_eq_blocks]
  ext ⟨a, i⟩
  simp only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, ketBraBit_kronecker_mulVec,
    zeroKetProd_apply]
  cases a
  · simp [Matrix.mulVec, dotProduct]
  · set Af : Matrix ι ι ℂ := ((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A
    have hmul : (projPerp b * Af) *ᵥ (Af⁻¹ *ᵥ b.ofLp) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv Af hAf, Matrix.mul_one,
        projPerp_mulVec_self hb]
    simpa using congrFun hmul i

/-- Spectral gap lower bound `Δ_0(f) = 1 - f + f / κ` for positive-definite `A` (Eq. 4,
`eq:gapSc`, L209). -/
noncomputable def pdGapLowerBound (κ f : ℝ) : ℝ :=
  1 - f + f / κ

/-- **Positive-definite spectral gap lower bound** (Eq. 4, `eq:gapSc`): if `A` is Hermitian with
`A ⪰ κ⁻¹ I`, `f ∈ [0, 1]`, and `‖b‖ = 1`, then every nonzero eigenvalue `μ` of
`pdHamiltonian A b f` satisfies `1 - f + f / κ ≤ ‖μ‖`. -/
theorem pdHamiltonian_eigenvalue_norm_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {κ : ℝ}
    (hA_lb : (A - ((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) {f : ℝ} (hf0 : 0 ≤ f)
    {w : EuclideanSpace ℂ (Bool × ι)} (hw : w ≠ 0) {μ : ℂ} (hμ : μ ≠ 0)
    (heig : pdHamiltonian A b f *ᵥ w.ofLp = μ • w.ofLp) :
    pdGapLowerBound κ f ≤ ‖μ‖ := by
  set Af : Matrix ι ι ℂ := ((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A
  have hAf_herm : Af.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal, hA]
  have hAf_lb : ∀ v : EuclideanSpace ℂ ι,
      pdGapLowerBound κ f * ‖v‖ ≤ ‖WithLp.toLp 2 (Af *ᵥ v.ofLp)‖ := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    have hpsd : (Af - ((pdGapLowerBound κ f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have heq : Af - ((pdGapLowerBound κ f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
          ((f : ℝ) : ℂ) • (A - ((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
        ext i j
        simp only [Af, pdGapLowerBound, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        push_cast
        split_ifs <;> ring
      rw [heq]
      exact hA_lb.smul (Complex.le_def.mpr ⟨by simpa using hf0, by simp⟩)
    have hnonneg : (0 : ℂ) ≤ star v.ofLp ⬝ᵥ
        ((Af - ((pdGapLowerBound κ f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v.ofLp) :=
      hpsd.dotProduct_mulVec_nonneg v.ofLp
    have hre : 0 ≤ (star v.ofLp ⬝ᵥ
        ((Af - ((pdGapLowerBound κ f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v.ofLp)).re :=
      (Complex.le_def.mp hnonneg).1
    have hsub : star v.ofLp ⬝ᵥ
        ((Af - ((pdGapLowerBound κ f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v.ofLp) =
        star v.ofLp ⬝ᵥ (Af *ᵥ v.ofLp) -
        ((pdGapLowerBound κ f : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      congr 2
      simpa [dotProduct] using sum_star_mul_self_eq_norm_sq v
    rw [hsub, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hcs : (star v.ofLp ⬝ᵥ (Af *ᵥ v.ofLp)).re ≤ ‖v‖ * ‖WithLp.toLp 2 (Af *ᵥ v.ofLp)‖ := by
      have hinner : star v.ofLp ⬝ᵥ (Af *ᵥ v.ofLp) =
          @inner ℂ _ _ v (WithLp.toLp 2 (Af *ᵥ v.ofLp)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hinner]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm v _)
    have hmul : pdGapLowerBound κ f * ‖v‖ ^ 2 ≤ ‖v‖ * ‖WithLp.toLp 2 (Af *ᵥ v.ofLp)‖ :=
      le_trans (by linarith) hcs
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    nlinarith
  rw [pdHamiltonian_eq_blocks] at heig
  exact blockOffDiag_eigenvalue_norm_ge hAf_herm hb hAf_lb hw hμ heig

/-! ### Discrete Quantum Walk Schedule Function (Eqs. 5–7, `eq:gapCon`, `eq:sched1`) -/

/-- Schedule function `f(s)` for the discrete quantum walk adiabatic solver
(Eq. 6, `eq:sched1`, L219). -/
noncomputable def qwSchedule (κ p s : ℝ) : ℝ :=
  (κ / (κ - 1)) * (1 - (1 + s * (κ ^ (p - 1) - 1)) ^ (1 / (1 - p)))

/-- Normalization constant `d_p = ∫₀¹ (1 - u + u/κ)^{-p} du = κ(κ^{p-1} - 1)/((κ - 1)(p - 1))`
for Eq. (5) (`eq:gapCon`). -/
noncomputable def qwScheduleNormConst (κ p : ℝ) : ℝ :=
  κ * (κ ^ (p - 1) - 1) / ((κ - 1) * (p - 1))

/-- Discrete-step gap lower bounds `Δ_k(s) = 1 - f(s + k/T) + f(s + k/T)/κ`
(Eq. 7, `eq:Gaps`, L226). -/
noncomputable def discreteGap (κ p T : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  pdGapLowerBound κ (qwSchedule κ p (s + (k : ℝ) / T))

/-- Positivity of the base `1 + s (κ^{p-1} - 1)` for `κ > 0` and `s ∈ [0, 1]`. -/
theorem qwSchedule_base_pos {κ p s : ℝ} (hκ : 0 < κ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 + s * (κ ^ (p - 1) - 1) := by
  have hpow : 0 < κ ^ (p - 1) := Real.rpow_pos_of_pos hκ (p - 1)
  have heq : 1 + s * (κ ^ (p - 1) - 1) = (1 - s) + s * κ ^ (p - 1) := by ring
  rw [heq]
  by_cases hs : s = 0
  · subst hs; norm_num
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have h2 : 0 < s * κ ^ (p - 1) := mul_pos hspos hpow
    linarith

/-- Initial boundary value `f(0) = 0` of `qwSchedule` (L216, Eq. 6). -/
theorem qwSchedule_zero (κ p : ℝ) : qwSchedule κ p 0 = 0 := by
  simp [qwSchedule]

/-- Final boundary value `f(1) = 1` of `qwSchedule` (L216, Eq. 6). -/
theorem qwSchedule_one {κ p : ℝ} (hκ : 1 < κ) (hp : p ≠ 1) :
    qwSchedule κ p 1 = 1 := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hexp : (κ ^ (p - 1)) ^ (1 / (1 - p)) = κ⁻¹ := by
    rw [← Real.rpow_mul hκ0.le]
    have hmul : (p - 1) * (1 / (1 - p)) = -1 := by field_simp [h1p]; ring
    rw [hmul, Real.rpow_neg_one]
  rw [qwSchedule, one_mul, add_sub_cancel, hexp]
  field_simp [hκ0.ne', hκ1]

/-- Exact formula `Δ_0(f(s)) = (1 + s (κ^{p-1} - 1))^{1 / (1 - p)}` for `κ > 1`. -/
theorem pdGapLowerBound_qwSchedule {κ p s : ℝ} (hκ : 1 < κ) :
    pdGapLowerBound κ (qwSchedule κ p s) = (1 + s * (κ ^ (p - 1) - 1)) ^ (1 / (1 - p)) := by
  have hκ0 : κ ≠ 0 := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  rw [pdGapLowerBound, qwSchedule]
  field_simp [hκ0, hκ1]
  ring

/-- `qwSchedule κ p` maps `[0, 1]` into `[0, 1]` for `κ > 1` and `p ≠ 1`. -/
theorem qwSchedule_mem_Icc {κ p s : ℝ} (hκ : 1 < κ) (hp : p ≠ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    qwSchedule κ p s ∈ Set.Icc 0 1 := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 0 < κ - 1 := by linarith
  have hbase_pos := qwSchedule_base_pos (p := p) hκ0 hs0 hs1
  have hgap_le : pdGapLowerBound κ (qwSchedule κ p s) ≤ 1 := by
    rw [pdGapLowerBound_qwSchedule hκ]
    rcases lt_or_gt_of_ne hp with hplt | hpgt
    · have h1p : 0 < 1 - p := by linarith
      have hpow_le : κ ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ.le (by linarith)
      have hbase_le : 1 + s * (κ ^ (p - 1) - 1) ≤ 1 := by nlinarith
      exact Real.rpow_le_one hbase_pos.le hbase_le (by positivity)
    · have hp1 : 0 < p - 1 := by linarith
      have hpow_ge : 1 ≤ κ ^ (p - 1) := Real.one_le_rpow hκ.le hp1.le
      have hbase_ge : 1 ≤ 1 + s * (κ ^ (p - 1) - 1) := by nlinarith
      have hneg : 1 / (1 - p) ≤ 0 := by
        rw [div_nonpos_iff]; left; exact ⟨zero_le_one, by linarith⟩
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase_ge hneg
  have hgap_ge : κ⁻¹ ≤ pdGapLowerBound κ (qwSchedule κ p s) := by
    rw [pdGapLowerBound_qwSchedule hκ]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    have hκinv : κ⁻¹ = (κ ^ (p - 1)) ^ (1 / (1 - p)) := by
      rw [← Real.rpow_mul hκ0.le]
      have hmul : (p - 1) * (1 / (1 - p)) = -1 := by field_simp [h1p]; ring
      rw [hmul, Real.rpow_neg_one]
    rw [hκinv]
    rcases lt_or_gt_of_ne hp with hplt | hpgt
    · have h1p_pos : 0 < 1 - p := by linarith
      have hpow_le : κ ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ.le (by linarith)
      have hle : κ ^ (p - 1) ≤ 1 + s * (κ ^ (p - 1) - 1) := by nlinarith
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hκ0 _).le hle (by positivity)
    · have hp1 : 0 < p - 1 := by linarith
      have hpow_ge : 1 ≤ κ ^ (p - 1) := Real.one_le_rpow hκ.le hp1.le
      have hle : 1 + s * (κ ^ (p - 1) - 1) ≤ κ ^ (p - 1) := by nlinarith
      have hneg : 1 / (1 - p) ≤ 0 := by
        rw [div_nonpos_iff]; left; exact ⟨zero_le_one, by linarith⟩
      exact Real.rpow_le_rpow_of_nonpos hbase_pos hle hneg
  have hgap_eq : pdGapLowerBound κ (qwSchedule κ p s) = 1 - qwSchedule κ p s * (κ - 1) / κ := by
    rw [pdGapLowerBound]; field_simp [hκ0.ne']; ring
  rw [hgap_eq] at hgap_le hgap_ge
  constructor
  · have hmul : 0 ≤ qwSchedule κ p s * (κ - 1) / κ := by linarith
    have hmul' : 0 ≤ qwSchedule κ p s * ((κ - 1) / κ) := by
      simpa [mul_div_assoc] using hmul
    exact nonneg_of_mul_nonneg_left hmul' (div_pos hκ1 hκ0)
  · have hmul : qwSchedule κ p s * ((κ - 1) / κ) ≤ (κ - 1) / κ := by
      have : 1 - κ⁻¹ = (κ - 1) / κ := by field_simp [hκ0.ne']
      linarith [show qwSchedule κ p s * (κ - 1) / κ = qwSchedule κ p s * ((κ - 1) / κ) by ring]
    exact le_of_mul_le_mul_right (by simpa using hmul) (div_pos hκ1 hκ0)

/-- **Schedule ODE verification** (Eqs. 5–6, `eq:gapCon`, `eq:sched1`): for `κ > 1`, `p ≠ 1`,
and `s ∈ [0, 1]`, the schedule `f(s) = qwSchedule κ p s` satisfies `f'(s) = d_p Δ_0(f(s))^p`. -/
theorem hasDerivAt_qwSchedule {κ p s : ℝ} (hκ : 1 < κ) (hp : p ≠ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasDerivAt (qwSchedule κ p)
      (qwScheduleNormConst κ p * (pdGapLowerBound κ (qwSchedule κ p s)) ^ p) s := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hbase_pos : 0 < 1 + s * (κ ^ (p - 1) - 1) := qwSchedule_base_pos hκ0 hs0 hs1
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t * (κ ^ (p - 1) - 1)) (κ ^ (p - 1) - 1) s := by
    simpa using ((hasDerivAt_id s).mul_const (κ ^ (p - 1) - 1)).const_add 1
  have hrpow := hlin.rpow_const (p := 1 / (1 - p)) (Or.inl hbase_pos.ne')
  have hsub := hrpow.const_sub 1
  have hfull := hsub.const_mul (κ / (κ - 1))
  change HasDerivAt (fun t : ℝ ↦ (κ / (κ - 1)) * (1 - (1 + t * (κ ^ (p - 1) - 1)) ^ (1 / (1 - p))))
    _ s
  convert hfull using 1
  rw [pdGapLowerBound_qwSchedule hκ, ← Real.rpow_mul hbase_pos.le, qwScheduleNormConst]
  have hexp : 1 / (1 - p) * p = 1 / (1 - p) - 1 := by field_simp [h1p]; ring
  rw [hexp]
  field_simp [hκ1, h1p, hp1]
  ring

/-- **Normalization constant integral** (L216, Eq. 5): integrating `Δ_0(u)^{-p}` over the schedule
variable `u ∈ [0, 1]` yields `d_p = qwScheduleNormConst κ p`. -/
theorem integral_pdGapLowerBound_rpow {κ p : ℝ} (hκ : 1 < κ) (hp : p ≠ 1) :
    ∫ u in (0 : ℝ)..1, (pdGapLowerBound κ u) ^ (-p) = qwScheduleNormConst κ p := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  let F : ℝ → ℝ := fun u ↦ -(κ / ((κ - 1) * (1 - p))) * (pdGapLowerBound κ u) ^ (1 - p)
  have hgap_pos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < pdGapLowerBound κ u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [pdGapLowerBound]
    have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have h2 : 0 ≤ u / κ := div_nonneg hu.1 hκ0.le
    by_cases hu0 : u = 0
    · subst hu0; norm_num
    · have : 0 < u / κ := div_pos (lt_of_le_of_ne hu.1 (Ne.symm hu0)) hκ0
      linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((pdGapLowerBound κ u) ^ (-p)) u := by
    intro u hu
    have hlin : HasDerivAt (pdGapLowerBound κ) (-(κ - 1) / κ) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x / κ) (0 - 1 + 1 / κ) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((hasDerivAt_id u).div_const κ)
      have hval : (0 : ℝ) - 1 + 1 / κ = -(κ - 1) / κ := by field_simp [hκ0.ne']; ring
      rw [hval] at h1
      exact h1
    have hrpow := hlin.rpow_const (p := 1 - p) (Or.inl (hgap_pos u hu).ne')
    have hF := hrpow.const_mul (-(κ / ((κ - 1) * (1 - p))))
    convert hF using 1
    have hexp : 1 - p - 1 = -p := by ring
    rw [hexp]
    field_simp [hκ0.ne', hκ1, h1p]
  have hcont : ContinuousOn (fun u ↦ (pdGapLowerBound κ u) ^ (-p)) (Set.uIcc 0 1) := by
    refine ContinuousOn.rpow_const ?_ (fun u hu ↦ Or.inl (hgap_pos u hu).ne')
    exact ((continuous_const.sub continuous_id).add (continuous_id.div_const κ)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, pdGapLowerBound]
  have h0 : (1 - (0 : ℝ) + 0 / κ) ^ (1 - p) = 1 := by simp
  have h1 : (1 - (1 : ℝ) + 1 / κ) ^ (1 - p) = κ ^ (p - 1) := by
    have : 1 - (1 : ℝ) + 1 / κ = κ⁻¹ := by ring
    rw [this, Real.inv_rpow hκ0.le, ← Real.rpow_neg hκ0.le]
    congr 1; ring
  rw [h0, h1, qwScheduleNormConst]
  field_simp [hκ1, h1p, hp1]
  ring

/-- **Formalization-note witness (L216 variable overloading)**: integrating `Δ_0(f(s))^{-p}` with
respect to the time variable `s ∈ [0, 1]` at `κ = 2, p = 2` gives `7 / 3 ≠ 2 = d_2`, confirming
that the integration variable `u` in `d_p = ∫₀¹ Δ_0^{-p}(u) du` (L216) is the schedule value
`u = f ∈ [0, 1]` rather than the time parameter `s`. -/
theorem qwSchedule_time_integral_ne_normConst :
    (∫ s in (0 : ℝ)..1, (pdGapLowerBound 2 (qwSchedule 2 2 s)) ^ (-(2 : ℝ))) = 7 / 3 ∧
      qwScheduleNormConst 2 2 = 2 ∧
      (∫ s in (0 : ℝ)..1, (pdGapLowerBound 2 (qwSchedule 2 2 s)) ^ (-(2 : ℝ))) ≠
        qwScheduleNormConst 2 2 := by
  have hfun : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (pdGapLowerBound 2 (qwSchedule 2 2 s)) ^ (-(2 : ℝ)) = (1 + s) ^ 2 := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [pdGapLowerBound_qwSchedule (by norm_num : (1 : ℝ) < 2)]
    have hbase : 1 + s * ((2 : ℝ) ^ ((2 : ℝ) - 1) - 1) = 1 + s := by norm_num
    rw [hbase, ← Real.rpow_mul (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s)]
    norm_num
  have hint :
      (∫ s in (0 : ℝ)..1, (pdGapLowerBound 2 (qwSchedule 2 2 s)) ^ (-(2 : ℝ))) = 7 / 3 := by
    rw [intervalIntegral.integral_congr hfun]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 3 / 3) ((1 + s) ^ 2) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id s).const_add 1
      have h2 := (h1.pow 3).div_const (3 : ℝ)
      convert h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.add continuous_id).pow 2).continuousOn.intervalIntegrable)]
    norm_num
  have hconst : qwScheduleNormConst 2 2 = 2 := by
    rw [qwScheduleNormConst]; norm_num
  refine ⟨hint, hconst, ?_⟩
  rw [hint, hconst]; norm_num

/-! ### Non-Hermitian QLSP Hamiltonians and Spectral Gap (Section 2.1.2, Eqs. 8–12) -/

/-- `𝐀 = [[0, A], [A†, 0]]` is Hermitian for every square matrix `A` (Eq. 8). -/
theorem hermitianDilation_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (hermitianDilation A).IsHermitian := by
  rw [hermitianDilation_eq_blocks, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ketBraBit_conjTranspose, ketBraBit_conjTranspose, Matrix.conjTranspose_conjTranspose,
    add_comm]

/-- `A(f) = (1 - f)(σ_z ⊗ I) + f 𝐀` is Hermitian for every `A` and `f : ℝ` (Eq. 10). -/
theorem nonHermAf_isHermitian {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (f : ℝ) :
    (nonHermAf A f).IsHermitian := by
  rw [nonHermAf_eq_blocks, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, ketBraBit_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
  abel

/-- `H(s) = [[0, A(f) Q_b], [Q_b A(f), 0]]` is Hermitian (Eq. 9). -/
theorem nonHermHamiltonian_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    (nonHermHamiltonian A b f).IsHermitian := by
  rw [nonHermHamiltonian_eq_blocks, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ketBraBit_conjTranspose, ketBraBit_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, projPerp_isHermitian, nonHermAf_isHermitian, add_comm]

/-- Exact block-diagonal formula for `A(f)²`: the off-diagonal cross terms cancel identically. -/
theorem nonHermAf_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (f : ℝ) :
    nonHermAf A f * nonHermAf A f =
      ketBraBit false false ⊗ₖ
        ((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((f ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) +
      ketBraBit true true ⊗ₖ
        ((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((f ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) := by
  rw [nonHermAf_eq_blocks]
  set c : ℂ := ((1 - f : ℝ) : ℂ)
  have hc2 : c * c = (((1 - f) ^ 2 : ℝ) : ℂ) := by
    simp only [c]; push_cast; ring
  have hf2 : (f : ℂ) * (f : ℂ) = ((f ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, ketBraBit_mul,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.zero_kronecker,
    add_zero, zero_add]
  have hneg_kron : ∀ (X : Matrix Bool Bool ℂ) (Y : Matrix ι ι ℂ), X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
    intro X Y; ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply]
  have hcf : c * (f : ℂ) = (f : ℂ) * c := mul_comm c (f : ℂ)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
    one_mul, mul_one, smul_neg, neg_neg, smul_smul, hc2, hf2, hcf, hneg_kron,
    Matrix.kronecker_add, Matrix.kronecker_smul]
  abel

/-- Spectral gap lower bound `√((1 - f)² + (f / κ)²)` for non-Hermitian `A` (L267). -/
noncomputable def nonHermGapLowerBound (κ f : ℝ) : ℝ :=
  Real.sqrt ((1 - f) ^ 2 + (f / κ) ^ 2)

/-- **Non-Hermitian spectral gap lower bound** (Section 2.1.2, L267): if `A` is invertible with
`‖A⁻¹‖ ≤ κ` (`κ > 0`) in the spectral (`l²`-operator) norm and `‖b‖ = 1`, then every nonzero
eigenvalue `μ` of `nonHermHamiltonian A b f` satisfies `√((1 - f)² + (f / κ)²) ≤ ‖μ‖`. -/
theorem nonHermHamiltonian_eigenvalue_norm_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {κ : ℝ} (hκ : 0 < κ) (hinv : ‖A⁻¹‖ ≤ κ)
    {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) (f : ℝ)
    {w : EuclideanSpace ℂ (Bool × Bool × ι)} (hw : w ≠ 0) {μ : ℂ} (hμ : μ ≠ 0)
    (heig : nonHermHamiltonian A b f *ᵥ w.ofLp = μ • w.ofLp) :
    nonHermGapLowerBound κ f ≤ ‖μ‖ := by
  have hb0 : ‖zeroKetProd b‖ = 1 := by rw [norm_zeroKetProd, hb]
  have hA_lb : ∀ u : EuclideanSpace ℂ ι, ‖u‖ / κ ≤ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ := by
    intro u
    have hu_eq : u = (EuclideanSpace.equiv ι ℂ).symm (A⁻¹ *ᵥ (WithLp.toLp 2 (A *ᵥ u.ofLp))) := by
      ext i
      have h := congrFun (by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] :
        A⁻¹ *ᵥ (A *ᵥ u.ofLp) = u.ofLp) i
      simpa using h.symm
    have hle : ‖u‖ ≤ ‖A⁻¹‖ * ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ := by
      conv_lhs => rw [hu_eq]
      exact Matrix.l2_opNorm_mulVec A⁻¹ (WithLp.toLp 2 (A *ᵥ u.ofLp))
    rw [div_le_iff₀ hκ]
    calc
      ‖u‖ ≤ ‖A⁻¹‖ * ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ := hle
      _ ≤ κ * ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ * κ := mul_comm _ _
  have hAstar_lb : ∀ u : EuclideanSpace ℂ ι, ‖u‖ / κ ≤ ‖WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp)‖ := by
    intro u
    have hinv_star : (A⁻¹)ᴴ * Aᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv A hA, Matrix.conjTranspose_one]
    have hu_eq : u =
        (EuclideanSpace.equiv ι ℂ).symm ((A⁻¹)ᴴ *ᵥ (WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp))) := by
      ext i
      have h := congrFun (by
        rw [Matrix.mulVec_mulVec, hinv_star, Matrix.one_mulVec] :
        (A⁻¹)ᴴ *ᵥ (Aᴴ *ᵥ u.ofLp) = u.ofLp) i
      simpa using h.symm
    have hle : ‖u‖ ≤ ‖(A⁻¹)ᴴ‖ * ‖WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp)‖ := by
      conv_lhs => rw [hu_eq]
      exact Matrix.l2_opNorm_mulVec (A⁻¹)ᴴ (WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp))
    have hstar_norm : ‖(A⁻¹)ᴴ‖ = ‖A⁻¹‖ := norm_star A⁻¹
    rw [hstar_norm] at hle
    rw [div_le_iff₀ hκ]
    calc
      ‖u‖ ≤ ‖A⁻¹‖ * ‖WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp)‖ := hle
      _ ≤ κ * ‖WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp)‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp)‖ * κ := mul_comm _ _
  have hAf_lb : ∀ z : EuclideanSpace ℂ (Bool × ι),
      nonHermGapLowerBound κ f * ‖z‖ ≤ ‖WithLp.toLp 2 (nonHermAf A f *ᵥ z.ofLp)‖ := by
    intro z
    let u0 : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ z.ofLp (false, i)
    let u1 : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ z.ofLp (true, i)
    have hz_sq : ‖z‖ ^ 2 = ‖u0‖ ^ 2 + ‖u1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, add_comm]
    have hAf_sq : ‖WithLp.toLp 2 (nonHermAf A f *ᵥ z.ofLp)‖ ^ 2 =
        (1 - f) ^ 2 * ‖u0‖ ^ 2 + f ^ 2 * ‖WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp)‖ ^ 2 +
        (1 - f) ^ 2 * ‖u1‖ ^ 2 + f ^ 2 * ‖WithLp.toLp 2 (A *ᵥ u1.ofLp)‖ ^ 2 := by
      have hcomplex : ((‖WithLp.toLp 2 (nonHermAf A f *ᵥ z.ofLp)‖ ^ 2 : ℝ) : ℂ) =
          star z.ofLp ⬝ᵥ ((nonHermAf A f * nonHermAf A f) *ᵥ z.ofLp) := by
        rw [← sum_star_mul_self_eq_norm_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          star_vecMul_eq_star_mulVec, nonHermAf_isHermitian A f]
        rfl
      rw [nonHermAf_mul_self] at hcomplex
      have hdot_expand :
          star z.ofLp ⬝ᵥ
            ((ketBraBit false false ⊗ₖ
                ((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((f ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) +
              ketBraBit true true ⊗ₖ
                ((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((f ^ 2 : ℝ) : ℂ) • (Aᴴ * A))) *ᵥ
              z.ofLp) =
          (((1 - f) ^ 2 * ‖u0‖ ^ 2 + f ^ 2 * ‖WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp)‖ ^ 2 +
            (1 - f) ^ 2 * ‖u1‖ ^ 2 + f ^ 2 * ‖WithLp.toLp 2 (A *ᵥ u1.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.add_mulVec, dotProduct_add]
        have hpart0 : star z.ofLp ⬝ᵥ ((ketBraBit false false ⊗ₖ
            ((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              ((f ^ 2 : ℝ) : ℂ) • (A * Aᴴ))) *ᵥ z.ofLp) =
            (((1 - f) ^ 2 * ‖u0‖ ^ 2 + f ^ 2 * ‖WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
            ketBraBit_kronecker_mulVec, ↓reduceIte, Bool.true_eq_false, mul_zero,
            Finset.sum_const_zero, zero_add]
          change star u0.ofLp ⬝ᵥ
            (((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              ((f ^ 2 : ℝ) : ℂ) • (A * Aᴴ)) *ᵥ u0.ofLp) = _
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hAstar_sq : star u0.ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ u0.ofLp) =
              ((‖WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_vecMul_eq_star_mulVec]
            simpa [dotProduct] using sum_star_mul_self_eq_norm_sq (WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp))
          have hu0_sq : star u0.ofLp ⬝ᵥ u0.ofLp = ((‖u0‖ ^ 2 : ℝ) : ℂ) := by
            simpa [dotProduct] using sum_star_mul_self_eq_norm_sq u0
          rw [hu0_sq, hAstar_sq]
          push_cast; ring
        have hpart1 : star z.ofLp ⬝ᵥ ((ketBraBit true true ⊗ₖ
            ((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              ((f ^ 2 : ℝ) : ℂ) • (Aᴴ * A))) *ᵥ z.ofLp) =
            (((1 - f) ^ 2 * ‖u1‖ ^ 2 + f ^ 2 * ‖WithLp.toLp 2 (A *ᵥ u1.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
            ketBraBit_kronecker_mulVec, Bool.false_eq_true, ↓reduceIte, mul_zero,
            Finset.sum_const_zero, add_zero]
          change star u1.ofLp ⬝ᵥ
            (((((1 - f) ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              ((f ^ 2 : ℝ) : ℂ) • (Aᴴ * A)) *ᵥ u1.ofLp) = _
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hA_sq : star u1.ofLp ⬝ᵥ ((Aᴴ * A) *ᵥ u1.ofLp) =
              ((‖WithLp.toLp 2 (A *ᵥ u1.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_vecMul_eq_star_mulVec,
              Matrix.conjTranspose_conjTranspose]
            simpa [dotProduct] using sum_star_mul_self_eq_norm_sq (WithLp.toLp 2 (A *ᵥ u1.ofLp))
          have hu1_sq : star u1.ofLp ⬝ᵥ u1.ofLp = ((‖u1‖ ^ 2 : ℝ) : ℂ) := by
            simpa [dotProduct] using sum_star_mul_self_eq_norm_sq u1
          rw [hu1_sq, hA_sq]
          push_cast; ring
        rw [hpart0, hpart1]
        push_cast; ring
      exact Complex.ofReal_injective (hcomplex.trans hdot_expand)
    have hsq_le : (nonHermGapLowerBound κ f * ‖z‖) ^ 2 ≤
        ‖WithLp.toLp 2 (nonHermAf A f *ᵥ z.ofLp)‖ ^ 2 := by
      rw [mul_pow, nonHermGapLowerBound, Real.sq_sqrt (by positivity), hz_sq, hAf_sq]
      have h0 : (‖u0‖ / κ) ^ 2 ≤ ‖WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp)‖ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hκ.le) (hAstar_lb u0) 2
      have h1 : (‖u1‖ / κ) ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ u1.ofLp)‖ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hκ.le) (hA_lb u1) 2
      have h0' : (f / κ) ^ 2 * ‖u0‖ ^ 2 ≤ f ^ 2 * ‖WithLp.toLp 2 (Aᴴ *ᵥ u0.ofLp)‖ ^ 2 := by
        have : (f / κ) ^ 2 * ‖u0‖ ^ 2 = f ^ 2 * (‖u0‖ / κ) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h0 (sq_nonneg f)
      have h1' : (f / κ) ^ 2 * ‖u1‖ ^ 2 ≤ f ^ 2 * ‖WithLp.toLp 2 (A *ᵥ u1.ofLp)‖ ^ 2 := by
        have : (f / κ) ^ 2 * ‖u1‖ ^ 2 = f ^ 2 * (‖u1‖ / κ) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg f)
      linarith
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hsq_le
  rw [nonHermHamiltonian_eq_blocks] at heig
  exact blockOffDiag_eigenvalue_norm_ge (nonHermAf_isHermitian A f) hb0 hAf_lb hw hμ heig

/-- **Non-Hermitian vs. PD gap inequality** (Eq. 12, L271): for `0 ≤ f ≤ 1` and `κ > 0`,
`√((1 - f)² + (f / κ)²) ≥ (1 - f + f / κ) / √2`. -/
theorem nonHermGapLowerBound_ge_pdGapLowerBound_div_sqrt_two {κ f : ℝ}
    (hκ : 0 < κ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    pdGapLowerBound κ f / Real.sqrt 2 ≤ nonHermGapLowerBound κ f := by
  rw [pdGapLowerBound, nonHermGapLowerBound]
  have hnonneg : 0 ≤ (1 - f + f / κ) / Real.sqrt 2 :=
    div_nonneg (by linarith [div_nonneg hf0 hκ.le]) (Real.sqrt_nonneg 2)
  refine (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by positivity), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg ((1 - f) - f / κ)]

/-- Initial zero-eigenstate `|0, 0, b⟩` of `nonHermHamiltonian A b 0`. -/
theorem nonHermHamiltonian_zero_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    nonHermHamiltonian A b 0 *ᵥ (zeroKetProd (zeroKetProd b)).ofLp = 0 := by
  have hb0 : ‖zeroKetProd b‖ = 1 := by rw [norm_zeroKetProd, hb]
  rw [nonHermHamiltonian_eq_blocks]
  ext ⟨a, c, i⟩
  simp only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, ketBraBit_kronecker_mulVec,
    zeroKetProd_apply]
  cases a
  · simp [Matrix.mulVec, dotProduct]
  · have hAf0 : nonHermAf A 0 *ᵥ (zeroKetProd b).ofLp = (zeroKetProd b).ofLp := by
      rw [nonHermAf_eq_blocks]
      ext ⟨d, j⟩
      simp only [Matrix.add_mulVec, Pi.add_apply, ketBraBit_kronecker_mulVec,
        zeroKetProd_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
      cases d <;> simp [Matrix.mulVec, dotProduct]
    have hmul : (projPerp (zeroKetProd b) * nonHermAf A 0) *ᵥ (zeroKetProd b).ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hAf0, projPerp_mulVec_self hb0]
    simpa [zeroKetProd_apply] using congrFun hmul (c, i)

/-- Final zero-eigenstate `|0, 1, A⁻¹ b⟩` of `nonHermHamiltonian A b 1`. -/
theorem nonHermHamiltonian_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    nonHermHamiltonian A b 1 *ᵥ
      (zeroKetProd (oneKetProd (WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)))).ofLp = 0 := by
  have hb0 : ‖zeroKetProd b‖ = 1 := by rw [norm_zeroKetProd, hb]
  rw [nonHermHamiltonian_eq_blocks]
  ext ⟨a, c, i⟩
  simp only [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, ketBraBit_kronecker_mulVec,
    zeroKetProd_apply]
  cases a
  · simp [Matrix.mulVec, dotProduct]
  · have hAf1 : nonHermAf A 1 *ᵥ (oneKetProd (WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp))).ofLp =
        (zeroKetProd b).ofLp := by
      rw [nonHermAf_eq_blocks]
      ext ⟨d, j⟩
      simp only [Matrix.add_mulVec, Pi.add_apply, ketBraBit_kronecker_mulVec,
        oneKetProd_apply, zeroKetProd_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.neg_mulVec]
      cases d
      · have h := congrFun (by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec] :
          A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp) j
        simpa using h
      · simp [Matrix.mulVec, dotProduct]
    have hmul : (projPerp (zeroKetProd b) * nonHermAf A 1) *ᵥ
        (oneKetProd (WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp))).ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hAf1, projPerp_mulVec_self hb0]
    simpa [oneKetProd_apply] using congrFun hmul (c, i)

/-- Repaired initial Hamiltonian `H_0` for non-Hermitian `A` matching Eq. (9) (with upper-right
`|0⟩⟨1|` and lower-left `|1⟩⟨0|`). -/
noncomputable def nonHermH0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℂ ι) : Matrix (Bool × Bool × ι) (Bool × Bool × ι) ℂ :=
  ketBraBit false true ⊗ₖ ((Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) *
      projPerp (zeroKetProd b)) +
    ketBraBit true false ⊗ₖ (projPerp (zeroKetProd b) *
      (Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)))

/-- Repaired final Hamiltonian `H_1` for non-Hermitian `A` matching Eq. (9). -/
noncomputable def nonHermH1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    Matrix (Bool × Bool × ι) (Bool × Bool × ι) ℂ :=
  ketBraBit false true ⊗ₖ (hermitianDilation A * projPerp (zeroKetProd b)) +
    ketBraBit true false ⊗ₖ (projPerp (zeroKetProd b) * hermitianDilation A)

/-- Linear interpolation identity `nonHermHamiltonian A b f = (1 - f) H_0 + f H_1`
(repaired Eq. 11 matching Eq. 9). -/
theorem nonHermHamiltonian_eq_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    nonHermHamiltonian A b f =
      ((1 - f : ℝ) : ℂ) • nonHermH0 b + (f : ℂ) • nonHermH1 A b := by
  rw [nonHermHamiltonian_eq_blocks, nonHermH0, nonHermH1]
  have hAf : nonHermAf A f =
      ((1 - f : ℝ) : ℂ) • (Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) +
      (f : ℂ) • hermitianDilation A := by
    rw [nonHermAf_eq_blocks, pauliZ_eq_ketBraBit, hermitianDilation_eq_blocks]
    ext ⟨a, i⟩ ⟨c, j⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.kroneckerMap_apply, ketBraBit_apply, smul_eq_mul]
    cases a <;> cases c <;> simp
  rw [hAf, add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.kronecker_add, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul,
    Matrix.kronecker_smul, Matrix.kronecker_smul, smul_add, smul_add]
  abel

/-- Literal Eq. (11) (`eq:H0H1_general`, L260–263) `H_0` using `σ_+ = |1⟩⟨0|` and
`σ_- = |0⟩⟨1|`. -/
noncomputable def nonHermH0Literal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : EuclideanSpace ℂ ι) : Matrix (Bool × Bool × ι) (Bool × Bool × ι) ℂ :=
  ketBraBit true false ⊗ₖ ((Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) *
      projPerp (zeroKetProd b)) +
    ketBraBit false true ⊗ₖ (projPerp (zeroKetProd b) *
      (Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)))

/-- Literal Eq. (11) (`eq:H0H1_general`, L261–263) `H_1` using `σ_+ = |1⟩⟨0|` and
`σ_- = |0⟩⟨1|`. -/
noncomputable def nonHermH1Literal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    Matrix (Bool × Bool × ι) (Bool × Bool × ι) ℂ :=
  ketBraBit true false ⊗ₖ (hermitianDilation A * projPerp (zeroKetProd b)) +
    ketBraBit false true ⊗ₖ (projPerp (zeroKetProd b) * hermitianDilation A)

/-- **Formalization-note witness (Eq. 11 vs Eq. 9, L260–263)**: using the literal definitions
`σ_+ = |1⟩⟨0|` and `σ_- = |0⟩⟨1|` from L263 produces `(X ⊗ I) H(s) (X ⊗ I)`, which differs from
Eq. (9) on the concrete `1 × 1` identity matrix `A = 1`, `b = |0⟩`, `f = 1`. -/
theorem nonHermHamiltonianLiteral_ne_nonHermHamiltonian :
    let A : Matrix Unit Unit ℂ := 1
    let b : EuclideanSpace ℂ Unit := Cslib.Quantum.ket ()
    ((1 - (1 : ℝ) : ℝ) : ℂ) • nonHermH0Literal b + ((1 : ℝ) : ℂ) • nonHermH1Literal A b ≠
      nonHermHamiltonian A b 1 := by
  intro A b h
  have hentry := congrFun (congrFun h (false, true, ())) (true, false, ())
  simp only [nonHermH0Literal, nonHermH1Literal, nonHermHamiltonian_eq_blocks,
    nonHermAf_eq_blocks, hermitianDilation_eq_blocks, projPerp_apply, zeroKetProd_apply,
    Cslib.Quantum.ket_apply, ketBraBit_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Matrix.neg_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
    smul_eq_mul, A, b] at hentry
  norm_num at hentry

/-! ### Randomized Adiabatic Schedule and Evolution (Section 2.2, `sec:RD`, L276–353) -/

/-- Frequency parameter `√(κ² + 1) / (√2 · κ)` in the randomized schedule (L285). -/
noncomputable def rmFreq (κ : ℝ) : ℝ :=
  Real.sqrt (κ ^ 2 + 1) / (Real.sqrt 2 * κ)

/-- Schedule function `f(v)` for the randomized adiabatic solver (Section 2.2, L285). -/
noncomputable def rmSchedule (κ v : ℝ) : ℝ :=
  (-κ ^ 2 * Real.exp (-v * rmFreq κ) + Real.exp (v * rmFreq κ) + 2 * κ ^ 2) /
    (2 * (κ ^ 2 + 1))

/-- Initial parameter `v_a` of the randomized adiabatic schedule (Section 2.2, L289). -/
noncomputable def rmVa (κ : ℝ) : ℝ :=
  (Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1)) *
    Real.log (κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2)

/-- Final parameter `v_b` of the randomized adiabatic schedule (Section 2.2, L290). -/
noncomputable def rmVb (κ : ℝ) : ℝ :=
  (Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1)) *
    Real.log (Real.sqrt (1 + κ ^ 2) + 1)

/-- Grid points `v_j = v_a + j (v_b - v_a) / q` for the randomized method (L298). -/
noncomputable def rmTimeGrid (κ : ℝ) (q j : ℕ) : ℝ :=
  rmVa κ + (j : ℝ) * (rmVb κ - rmVa κ) / (q : ℝ)

private lemma rmVa_arg_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2 := by
  have hlt : κ < Real.sqrt (1 + κ ^ 2) := by
    calc
      κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ.le).symm
      _ < Real.sqrt (1 + κ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg κ) (by linarith)
  nlinarith

private lemma rmVb_arg_pos (κ : ℝ) : 0 < Real.sqrt (1 + κ ^ 2) + 1 := by
  positivity

private lemma sqrt_one_add_sq_sub_mul_add (κ : ℝ) :
    (Real.sqrt (1 + κ ^ 2) - κ) * (Real.sqrt (1 + κ ^ 2) + κ) = 1 := by
  have hsq : Real.sqrt (1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Initial boundary value `f(v_a) = 0` for the randomized schedule (Section 2.2, L292). -/
theorem rmSchedule_rmVa {κ : ℝ} (hκ : 0 < κ) :
    rmSchedule κ (rmVa κ) = 0 := by
  have hsq : 0 < Real.sqrt (κ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : rmVa κ * rmFreq κ = Real.log (κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2) := by
    rw [rmVa, rmFreq]
    field_simp [hsq.ne', h2.ne', hκ.ne']
  have harg := rmVa_arg_pos hκ
  have hexp : Real.exp (rmVa κ * rmFreq κ) = κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2 := by
    rw [hprod, Real.exp_log harg]
  have hneg_exp : Real.exp (-(rmVa κ) * rmFreq κ) = (Real.sqrt (1 + κ ^ 2) + κ) / κ := by
    rw [neg_mul, Real.exp_neg, hexp]
    have hmul : (κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2) * ((Real.sqrt (1 + κ ^ 2) + κ) / κ) = 1 := by
      have hdiff := sqrt_one_add_sq_sub_mul_add κ
      field_simp [hκ.ne']
      nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  rw [rmSchedule, hexp, hneg_exp]
  rw [div_eq_zero_iff]
  left
  field_simp [hκ.ne']
  ring

/-- Final boundary value `f(v_b) = 1` for the randomized schedule (Section 2.2, L292). -/
theorem rmSchedule_rmVb {κ : ℝ} (hκ : 0 < κ) :
    rmSchedule κ (rmVb κ) = 1 := by
  have hsq : 0 < Real.sqrt (κ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : rmVb κ * rmFreq κ = Real.log (Real.sqrt (1 + κ ^ 2) + 1) := by
    rw [rmVb, rmFreq]
    field_simp [hsq.ne', h2.ne', hκ.ne']
  have harg := rmVb_arg_pos κ
  have hexp : Real.exp (rmVb κ * rmFreq κ) = Real.sqrt (1 + κ ^ 2) + 1 := by
    rw [hprod, Real.exp_log harg]
  have hneg_exp : Real.exp (-(rmVb κ) * rmFreq κ) = (Real.sqrt (1 + κ ^ 2) - 1) / κ ^ 2 := by
    rw [neg_mul, Real.exp_neg, hexp]
    have hsq1 : Real.sqrt (1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 := Real.sq_sqrt (by positivity)
    have hmul : (Real.sqrt (1 + κ ^ 2) + 1) * ((Real.sqrt (1 + κ ^ 2) - 1) / κ ^ 2) = 1 := by
      field_simp [hκ.ne']
      nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  rw [rmSchedule, hexp, hneg_exp]
  have hdenom : (2 * (κ ^ 2 + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hdenom, hκ.ne']
  ring

/-- `v_a < v_b` for every `κ > 0`. -/
theorem rmVa_lt_rmVb {κ : ℝ} (hκ : 0 < κ) : rmVa κ < rmVb κ := by
  have hpref : 0 < Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1) := by positivity
  rw [rmVa, rmVb]
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (rmVa_arg_pos hκ) ?_) hpref
  have hlt : κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2 < 1 := by
    have hdiff := sqrt_one_add_sq_sub_mul_add κ
    have hsqrt_pos : 0 < Real.sqrt (1 + κ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : κ < Real.sqrt (1 + κ ^ 2) + κ := by linarith
    have h2 : κ * (Real.sqrt (1 + κ ^ 2) - κ) <
        (Real.sqrt (1 + κ ^ 2) + κ) * (Real.sqrt (1 + κ ^ 2) - κ) := by
      refine mul_lt_mul_of_pos_right h1 ?_
      have : 0 < κ * Real.sqrt (1 + κ ^ 2) - κ ^ 2 := rmVa_arg_pos hκ
      nlinarith
    linarith
  have hgt : (1 : ℝ) < Real.sqrt (1 + κ ^ 2) + 1 := by
    have : 0 < Real.sqrt (1 + κ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  linarith

/-- **Randomized schedule ODE**: `f'(v) = √((1 - f(v))² + (f(v) / κ)²) / √2` for all `v : ℝ`
and `κ > 0`. -/
theorem hasDerivAt_rmSchedule {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    HasDerivAt (rmSchedule κ) (nonHermGapLowerBound κ (rmSchedule κ v) / Real.sqrt 2) v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t * rmFreq κ) (-rmFreq κ) v := by
    simpa using ((hasDerivAt_id v).neg).mul_const (rmFreq κ)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * rmFreq κ) (rmFreq κ) v := by
    simpa using (hasDerivAt_id v).mul_const (rmFreq κ)
  have hnum : HasDerivAt
      (fun t : ℝ ↦ -κ ^ 2 * Real.exp (-t * rmFreq κ) + Real.exp (t * rmFreq κ) + 2 * κ ^ 2)
      (-κ ^ 2 * (Real.exp (-v * rmFreq κ) * (-rmFreq κ)) +
        Real.exp (v * rmFreq κ) * rmFreq κ) v := by
    simpa using (((h1.exp.const_mul (-κ ^ 2)).add h2.exp).add_const (2 * κ ^ 2))
  have hfull := hnum.div_const (2 * (κ ^ 2 + 1))
  change HasDerivAt
    (fun t : ℝ ↦ (-κ ^ 2 * Real.exp (-t * rmFreq κ) + Real.exp (t * rmFreq κ) + 2 * κ ^ 2) /
      (2 * (κ ^ 2 + 1))) _ v
  convert hfull using 1
  set E := Real.exp (v * rmFreq κ)
  set Em := Real.exp (-v * rmFreq κ)
  have hEEm : E * Em = 1 := by
    simp only [E, Em, ← Real.exp_add]
    have : v * rmFreq κ + -v * rmFreq κ = 0 := by ring
    rw [this, Real.exp_zero]
  have hderiv_pos : 0 ≤ (-κ ^ 2 * (Em * -rmFreq κ) + E * rmFreq κ) / (2 * (κ ^ 2 + 1)) := by
    have hfreq : 0 < rmFreq κ := by rw [rmFreq]; positivity
    have hnum_eq : -κ ^ 2 * (Em * -rmFreq κ) + E * rmFreq κ =
        (κ ^ 2 * Em + E) * rmFreq κ := by ring
    rw [hnum_eq]
    have : 0 < E := Real.exp_pos _
    have : 0 < Em := Real.exp_pos _
    positivity
  have hgap_nonneg : 0 ≤ nonHermGapLowerBound κ (rmSchedule κ v) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (sq_eq_sq₀ hgap_nonneg hderiv_pos).mp ?_
  rw [div_pow, nonHermGapLowerBound, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), rmSchedule]
  have hsched : rmSchedule κ v = (-κ ^ 2 * Em + E + 2 * κ ^ 2) / (2 * (κ ^ 2 + 1)) := rfl
  change ((1 - (-κ ^ 2 * Em + E + 2 * κ ^ 2) / (2 * (κ ^ 2 + 1))) ^ 2 +
      ((-κ ^ 2 * Em + E + 2 * κ ^ 2) / (2 * (κ ^ 2 + 1)) / κ) ^ 2) / 2 =
    ((-κ ^ 2 * (Em * -rmFreq κ) + E * rmFreq κ) / (2 * (κ ^ 2 + 1))) ^ 2
  rw [rmFreq]
  have hsq : Real.sqrt (κ ^ 2 + 1) ^ 2 = κ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hden1 : (κ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hden2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hκ.ne', hden1, hden2]
  rw [hsq, hsq2]
  linear_combination -8 * κ ^ 2 * (κ ^ 2 + 1) * hEEm

/-- The randomized schedule `rmSchedule κ` is strictly increasing on `ℝ`. -/
theorem rmSchedule_strictMono {κ : ℝ} (hκ : 0 < κ) : StrictMono (rmSchedule κ) := by
  refine strictMono_of_deriv_pos fun v ↦ ?_
  rw [(hasDerivAt_rmSchedule hκ v).deriv]
  refine div_pos ?_ (Real.sqrt_pos.mpr (by norm_num))
  rw [nonHermGapLowerBound]
  refine Real.sqrt_pos.mpr ?_
  by_cases h1 : rmSchedule κ v = 1
  · rw [h1]; positivity
  · have : 0 < (1 - rmSchedule κ v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1))
    positivity

/-- Exact closed form for the schedule interval length `v_b - v_a` (Section 2.2, L328). -/
theorem rmVb_sub_rmVa_eq {κ : ℝ} (hκ : 0 < κ) :
    rmVb κ - rmVa κ =
      (Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1)) *
        Real.log ((Real.sqrt (1 + κ ^ 2) + 1) * (Real.sqrt (1 + κ ^ 2) + κ) / κ) := by
  rw [rmVb, rmVa, ← mul_sub, ← Real.log_div (rmVb_arg_pos κ).ne' (rmVa_arg_pos hκ).ne']
  congr 2
  have hdiff := sqrt_one_add_sq_sub_mul_add κ
  have harg := rmVa_arg_pos hκ
  rw [div_eq_div_iff harg.ne' hκ.ne']
  nlinarith

/-- Logarithmic upper bound on `v_b - v_a` for `κ ≥ 1`: `v_b - v_a ≤ √2 · log (6 κ)`. -/
theorem rmVb_sub_rmVa_le {κ : ℝ} (hκ : 1 ≤ κ) :
    rmVb κ - rmVa κ ≤ Real.sqrt 2 * Real.log (6 * κ) := by
  have hκ0 : 0 < κ := by linarith
  rw [rmVb_sub_rmVa_eq hκ0]
  have hfrac_le : Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1) ≤ Real.sqrt 2 := by
    have hκ_le : κ ≤ Real.sqrt (κ ^ 2 + 1) := by
      calc
        κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ0.le).symm
        _ ≤ Real.sqrt (κ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    exact mul_le_mul_of_nonneg_left hκ_le (Real.sqrt_nonneg 2)
  have harg_le : (Real.sqrt (1 + κ ^ 2) + 1) * (Real.sqrt (1 + κ ^ 2) + κ) / κ ≤ 6 * κ := by
    rw [div_le_iff₀ hκ0]
    have hsq_le' : Real.sqrt (1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (1 + κ ^ 2) ≤ 3 / 2 * κ := by
      calc
        Real.sqrt (1 + κ ^ 2) ≤ Real.sqrt ((3 / 2 * κ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        _ = 3 / 2 * κ := Real.sqrt_sq (by linarith)
    nlinarith
  have harg_pos : 0 < (Real.sqrt (1 + κ ^ 2) + 1) * (Real.sqrt (1 + κ ^ 2) + κ) / κ := by
    positivity
  have hlog_le : Real.log ((Real.sqrt (1 + κ ^ 2) + 1) * (Real.sqrt (1 + κ ^ 2) + κ) / κ) ≤
      Real.log (6 * κ) := Real.log_le_log harg_pos harg_le
  have hlog_nonneg : 0 ≤ Real.log (6 * κ) := Real.log_nonneg (by linarith)
  exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans
    (mul_le_mul_of_nonneg_right hfrac_le hlog_nonneg)

/-- Logarithmic lower bound on `v_b - v_a` for `κ ≥ 1`: `log (2 κ) ≤ v_b - v_a`. -/
theorem log_two_mul_le_rmVb_sub_rmVa {κ : ℝ} (hκ : 1 ≤ κ) :
    Real.log (2 * κ) ≤ rmVb κ - rmVa κ := by
  have hκ0 : 0 < κ := by linarith
  rw [rmVb_sub_rmVa_eq hκ0]
  have hfrac_ge : 1 ≤ Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1) := by
    rw [one_le_div (Real.sqrt_pos.mpr (by positivity))]
    have hsq : Real.sqrt (κ ^ 2 + 1) ≤ Real.sqrt (2 * κ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hmul : Real.sqrt (2 * κ ^ 2) = Real.sqrt 2 * κ := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hκ0.le]
    linarith
  have harg_ge : 2 * κ ≤ (Real.sqrt (1 + κ ^ 2) + 1) * (Real.sqrt (1 + κ ^ 2) + κ) / κ := by
    rw [le_div_iff₀ hκ0]
    have hsq : κ ≤ Real.sqrt (1 + κ ^ 2) := by
      calc
        κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ0.le).symm
        _ ≤ Real.sqrt (1 + κ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hlog_ge : Real.log (2 * κ) ≤
      Real.log ((Real.sqrt (1 + κ ^ 2) + 1) * (Real.sqrt (1 + κ ^ 2) + κ) / κ) :=
    Real.log_le_log (by positivity) harg_ge
  have hlog_nonneg : 0 ≤ Real.log (2 * κ) := Real.log_nonneg (by linarith)
  calc
    Real.log (2 * κ) = 1 * Real.log (2 * κ) := (one_mul _).symm
    _ ≤ (Real.sqrt 2 * κ / Real.sqrt (κ ^ 2 + 1)) * Real.log (2 * κ) :=
      mul_le_mul_of_nonneg_right hfrac_ge hlog_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog_ge (by positivity)

/-- Randomized evolution operator `∏_{j=1}^q exp(-i t_j H(v_j))` (Eq. 16, `eqn:RM_operator`,
L295), defined for any family of Hamiltonians `H : ℕ → Matrix ι ι ℂ` and real evolution times
`t : ℕ → ℝ`. -/
noncomputable def rmEvolutionOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℕ → Matrix ι ι ℂ) (t : ℕ → ℝ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | q + 1 => NormedSpace.exp ((-Complex.I * (t q : ℂ)) • H q) * rmEvolutionOp H t q

/-- **Unitarity of the randomized evolution operator** (Eq. 16, `eqn:RM_operator`): if every
`H j` is Hermitian, then `rmEvolutionOp H t q` is unitary. -/
theorem rmEvolutionOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℕ → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) (t : ℕ → ℝ) (q : ℕ) :
    rmEvolutionOp H t q ∈ Matrix.unitaryGroup ι ℂ := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  induction q with
  | zero => exact one_mem _
  | succ q ih =>
    rw [rmEvolutionOp]
    refine mul_mem ?_ ih
    have hskew : (-Complex.I * (t q : ℂ)) • H q ∈ skewAdjoint (Matrix ι ι ℂ) := by
      rw [skewAdjoint.mem_iff]
      change (((-Complex.I * (t q : ℂ)) • H q)ᴴ) = -((-Complex.I * (t q : ℂ)) • H q)
      rw [Matrix.conjTranspose_smul, hH q, ← neg_smul]
      congr 1
      simp [RCLike.star_def]
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew

/-- **Randomized method step-count fidelity inequality** (Eq. 19, L326): for `0 < δ ≤ 1`,
interval length `L ≥ 0`, and `q : ℕ` satisfying `L² / δ ≤ q` (with `q ≥ 1`),
`(1 - L² / q²)^q ≥ 1 - δ`. -/
theorem rmFidelity_step_bound {L δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {q : ℕ} (hq_pos : 0 < q) (hq : L ^ 2 / δ ≤ (q : ℝ)) :
    1 - δ ≤ (1 - L ^ 2 / (q : ℝ) ^ 2) ^ q := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hL2_le : L ^ 2 / (q : ℝ) ≤ δ := by
    rw [div_le_iff₀ hq0]
    have hmul : L ^ 2 ≤ (q : ℝ) * δ := (div_le_iff₀ hδ0).mp hq
    linarith
  have hterm_ge : -2 ≤ -(L ^ 2 / (q : ℝ) ^ 2) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have h1 : L ^ 2 / (q : ℝ) ^ 2 ≤ L ^ 2 / (q : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hq0) hq0]
      have hq_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hq_sq (sq_nonneg L)
    linarith
  have hbern := one_add_mul_le_pow hterm_ge q
  have hsimp : 1 + (q : ℝ) * -(L ^ 2 / (q : ℝ) ^ 2) = 1 - L ^ 2 / (q : ℝ) := by
    field_simp [hq0.ne']
    ring
  have hbase : 1 + -(L ^ 2 / (q : ℝ) ^ 2) = 1 - L ^ 2 / (q : ℝ) ^ 2 := by ring
  rw [hsimp, hbase] at hbern
  linarith

/-- **Leading-order Hamiltonian simulation constant comparison** (Section 2.2, L347):
the asymptotic BBN constant `2` is strictly smaller than the JLPSS constant `3 e / 2`. -/
theorem hsim_leading_constant_lt : (2 : ℝ) < 3 * Real.exp 1 / 2 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  linarith

end Papers.arxiv_2312_07690
