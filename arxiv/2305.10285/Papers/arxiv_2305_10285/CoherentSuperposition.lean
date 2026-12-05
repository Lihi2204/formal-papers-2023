module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import Papers.arxiv_2305_10285.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Coherently Superposed Channels and Quantum Unital Otto Engine

Formalizes Section III of El Makouri, Slaoui, and Ahl Laamara (`arXiv:2305.10285v1`), covering
coherently superposed channels (`csKraus`, `csKrausNorm`, Eqs. `Eq3`, `ICOCS`), the projective
unital channel in CS (Eqs. 684–705 and Appendix B `0 ≤ θ ≤ 1 / 2`), the CS path measure and
characteristic function `chiCS` (Eqs. 711–736), first cumulants (`avgQMCS`, `avgQTCS`, `avgWCS`),
refutation and repair of the Eq. (759) numerator typo, `|-⟩_c` enhancement / `|+⟩_c` degradation,
Otto efficiency bounds, and non-positivity `avgQTCS ≤ 0`.

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Section III (lines 625–810), Figure `CSC.pdf`, and Appendix B
  (lines 959–995).
* Eq. (759) (`symeta`) prints `2 * δ * (1 - 2 * δ)` in the numerator instead of `2 * δ * (1 - δ)`;
  `erratum_eq759_counterexample` refutes the literal formula and `symEtaCS_eq_repaired` proves
  the repaired identity.
* Eq. (720) (`FKM`) prints `{}_2⟨l|` in the interference term instead of `{}_1⟨l|`; `csPathProb`
  uses `{}_1⟨l| V |m⟩_2` matching Eq. (711).
-/

public section

noncomputable section

open Matrix Complex MeasureTheory
open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2305_10285

/-! ### Auxiliary real, complex, and matrix lemmas -/

private lemma tanh_neg_eq (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
    neg_div]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  refine div_pos ?_ (Real.cosh_pos x)
  linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.tanh_zero]
  · exact (tanh_pos_of_pos hpos).le

private lemma sqrt_mul_one_sub_nonneg_le_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ Real.sqrt (α * (1 - α)) ∧ Real.sqrt (α * (1 - α)) ≤ 1 / 2 := by
  have hprod : 0 ≤ α * (1 - α) := mul_nonneg hα0 (sub_nonneg.mpr hα1)
  have h0 : 0 ≤ Real.sqrt (α * (1 - α)) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (α * (1 - α)) ^ 2 = α * (1 - α) := Real.sq_sqrt hprod
  refine ⟨h0, ?_⟩
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg (α - 1 / 2)]

private lemma one_sub_two_mul_bounds_cs {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ a + b - 2 * a * b ∧ a + b - 2 * a * b ≤ 1 := by
  have h1 : 0 ≤ a * (1 - b) + b * (1 - a) := by positivity
  have h2 : 0 ≤ (1 - a) * (1 - b) + a * b := by positivity
  constructor <;> linarith

private lemma sum_kronecker {ι l m n p R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : ι → Matrix l m R) (B : Matrix n p R) :
    (∑ i, A i ⊗ₖ B) = (∑ i, A i) ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma partialTraceRight_sum {ι m n R : Type*} [Fintype n] [AddCommMonoid R]
    (s : Finset ι) (f : ι → Matrix (m × n) (m × n) R) :
    Matrix.partialTraceRight (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.partialTraceRight (f i) := by
  ext i j; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply]; exact Finset.sum_comm

/-! ### Coherently superposed quantum channels (Sec. III.A, Eqs. 630–680) -/

/-- Unnormalized Kraus operators `T_{i,j} = K_i ⊗ |0⟩⟨0| + Ktilde_j ⊗ |1⟩⟨1|` (Eq. 630). -/
def csKraus {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  K p.1 ⊗ₖ Matrix.single (0 : Fin 2) 0 1 + Ktilde p.2 ⊗ₖ Matrix.single (1 : Fin 2) 1 1

lemma csKraus_def {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin N × Fin N) :
    csKraus K Ktilde p =
      K p.1 ⊗ₖ Matrix.single (0 : Fin 2) 0 1 + Ktilde p.2 ⊗ₖ Matrix.single (1 : Fin 2) 1 1 :=
  by rfl

/-- Normalized Kraus operators `T'_{i,j} = T_{i,j} / √N` (Eq. 653). -/
def csKrausNorm {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) • csKraus K Ktilde p

lemma csKrausNorm_def {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin N × Fin N) :
    csKrausNorm K Ktilde p = ((Real.sqrt N : ℂ)⁻¹) • csKraus K Ktilde p := by rfl

private lemma single_two_conjTranspose (a b : Fin 2) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
  ext i j; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

private lemma single_two_mul_single (a b c d : Fin 2) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d (1 : ℂ) else 0 := by
  ext i j; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply]

private lemma single_zero_add_one :
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Normalization sum `∑_{i,j} T_{i,j}ᴴ T_{i,j} = N • 1` (Eq. 647). -/
theorem sum_csKraus_conjTranspose_mul {N : ℕ}
    {K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : ∑ i : Fin N, (K i)ᴴ * K i = 1)
    (hKt : ∑ j : Fin N, (Ktilde j)ᴴ * Ktilde j = 1) :
    ∑ p : Fin N × Fin N, (csKraus K Ktilde p)ᴴ * csKraus K Ktilde p = (N : ℂ) • 1 := by
  have hterm (p : Fin N × Fin N) :
      (csKraus K Ktilde p)ᴴ * csKraus K Ktilde p =
        ((K p.1)ᴴ * K p.1) ⊗ₖ Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
          ((Ktilde p.2)ᴴ * Ktilde p.2) ⊗ₖ Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
    rw [csKraus_def, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, single_two_conjTranspose, single_two_conjTranspose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      single_two_mul_single, single_two_mul_single, single_two_mul_single, single_two_mul_single]
    simp
  simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin N, ∑ _x_1 : Fin N,
      ((K x)ᴴ * K x) ⊗ₖ Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) =
      (N : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
    rw [Finset.sum_comm]; simp [sum_kronecker, hK, Nat.cast_smul_eq_nsmul]
  have h2 : (∑ _x : Fin N, ∑ y : Fin N,
      ((Ktilde y)ᴴ * Ktilde y) ⊗ₖ Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) =
      (N : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)) := by
    simp [sum_kronecker, hKt, Nat.cast_smul_eq_nsmul]
  rw [h1, h2, ← smul_add, ← Matrix.kronecker_add, single_zero_add_one, Matrix.one_kronecker_one]

/-- For `N > 0`, the normalized coherent-superposition Kraus map is a quantum channel
(Eq. 653). -/
theorem isQuantumChannel_csKrausNorm {N : ℕ} (hN : 0 < N)
    {K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : ∑ i : Fin N, (K i)ᴴ * K i = 1)
    (hKt : ∑ j : Fin N, (Ktilde j)ᴴ * Ktilde j = 1) :
    Matrix.IsQuantumChannel (Matrix.krausChannel (csKrausNorm K Ktilde)) := by
  refine Matrix.isQuantumChannel_krausChannel ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hprod (p : Fin N × Fin N) :
      (csKrausNorm K Ktilde p)ᴴ * csKrausNorm K Ktilde p =
        ((N : ℂ)⁻¹) • ((csKraus K Ktilde p)ᴴ * csKraus K Ktilde p) := by
    have hsq : (Real.sqrt (N : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hNpos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp only [csKrausNorm_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq]
  simp_rw [hprod, ← Finset.smul_sum, sum_csKraus_conjTranspose_mul hK hKt, smul_smul,
    inv_mul_cancel₀ hN0, one_smul]

/-- Initial control qubit ket `|ψ_c⟩ = √α |0⟩_c + √(1 - α) |1⟩_c` (line 655). -/
def csControlKet (α : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt α : ℂ), (Real.sqrt (1 - α) : ℂ)]

lemma csControlKet_def (α : ℝ) :
    csControlKet α = ![(Real.sqrt α : ℂ), (Real.sqrt (1 - α) : ℂ)] := by rfl

@[simp] lemma csControlKet_zero (α : ℝ) : csControlKet α 0 = (Real.sqrt α : ℂ) := by rfl
@[simp] lemma csControlKet_one (α : ℝ) : csControlKet α 1 = (Real.sqrt (1 - α) : ℂ) := by rfl

/-- Initial control qubit density matrix `ρ_c = |ψ_c⟩⟨ψ_c|` (line 655). -/
def csControlState (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (csControlKet α) (star (csControlKet α))

lemma csControlState_def (α : ℝ) :
    csControlState α = Matrix.vecMulVec (csControlKet α) (star (csControlKet α)) := by rfl

/-- For `α ∈ [0, 1]`, `csControlState α` is a valid density matrix. -/
theorem isDensityMatrix_csControlState {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (csControlState α).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [csControlState_def]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [csControlState_def]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.vecMulVec_apply, Pi.star_apply,
      csControlKet_zero, csControlKet_one, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hα0, Real.mul_self_sqrt (sub_nonneg.mpr hα1),
      ← Complex.ofReal_add]
    norm_num

private lemma csControlState_eq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    csControlState α =
      (α : ℂ) • Matrix.single (0 : Fin 2) 0 1 +
        ((1 - α : ℝ) : ℂ) • Matrix.single (1 : Fin 2) 1 1 +
        (Real.sqrt (α * (1 - α)) : ℂ) •
          (Matrix.single (0 : Fin 2) 1 1 + Matrix.single (1 : Fin 2) 0 1) := by
  have hsq : Real.sqrt α * Real.sqrt (1 - α) = Real.sqrt (α * (1 - α)) :=
    (Real.sqrt_mul hα0 (1 - α)).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [csControlState_def, Matrix.vecMulVec_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hα0, Real.mul_self_sqrt (sub_nonneg.mpr hα1), hsq,
      mul_comm (Real.sqrt (1 - α))]

/-- Fourier basis states `|+⟩_c = (|1⟩_c + |0⟩_c)/√2` (`true`) and
`|-⟩_c = (|1⟩_c - |0⟩_c)/√2` (`false`) (line 668). -/
def csFourierVec (s : Bool) : Fin 2 → ℂ :=
  ![(((if s then 1 else -1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]

lemma csFourierVec_def (s : Bool) :
    csFourierVec s =
      ![(((if s then 1 else -1 : ℝ) / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)] :=
  by rfl

/-- Rank-1 Fourier basis projector `|±⟩_c⟨±|` (line 668). -/
def csFourierProj (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (csFourierVec s) (star (csFourierVec s))

lemma csFourierProj_def (s : Bool) :
    csFourierProj s = Matrix.vecMulVec (csFourierVec s) (star (csFourierVec s)) := by rfl

private lemma csFourierProj_entries (s : Bool) :
    csFourierProj s 0 0 = (1 / 2 : ℂ) ∧ csFourierProj s 1 1 = (1 / 2 : ℂ) ∧
      csFourierProj s 0 1 = ((if s then 1 else -1 : ℂ) / 2) ∧
      csFourierProj s 1 0 = ((if s then 1 else -1 : ℂ) / 2) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases s <;>
    simp only [csFourierProj_def, csFourierVec_def, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, ← Complex.ofReal_mul, div_mul_div_comm, hsq] <;>
    exact ⟨by norm_num, by norm_num, by push_cast; norm_num, by push_cast; norm_num⟩

/-- Orthogonality and completeness of the Fourier basis projectors: `|+⟩⟨+| + |-⟩⟨-| = 1`. -/
@[simp]
theorem csFourierProj_true_add_false : csFourierProj true + csFourierProj false = 1 := by
  have ht := csFourierProj_entries true; have hf := csFourierProj_entries false
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2] <;> norm_num

/-- Each Fourier basis projector `csFourierProj s` is a pure density matrix. -/
theorem isDensityMatrix_csFourierProj (s : Bool) : (csFourierProj s).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [csFourierProj_def]; exact Matrix.posSemidef_vecMulVec_self_star _
  · have h := csFourierProj_entries s
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h.1, h.2.1]; norm_num

/-- Expanded coherent-superposition channel action `S(ρ_s ⊗ ρ_c)` (Eq. 662 `Eq3`). -/
theorem csChannel_kronecker_apply {N : ℕ} (hN : 0 < N)
    (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Matrix.krausChannel (csKrausNorm K Ktilde) (ρ_s ⊗ₖ csControlState α) =
      ((N : ℂ)⁻¹) • ∑ i : Fin N, ∑ j : Fin N,
        ((K i * ρ_s * (K i)ᴴ) ⊗ₖ ((α : ℂ) • Matrix.single (0 : Fin 2) 0 1) +
          (Ktilde j * ρ_s * (Ktilde j)ᴴ) ⊗ₖ (((1 - α : ℝ) : ℂ) • Matrix.single (1 : Fin 2) 1 1) +
          (Real.sqrt (α * (1 - α)) : ℂ) •
            ((K i * ρ_s * (Ktilde j)ᴴ) ⊗ₖ Matrix.single (0 : Fin 2) 1 1 +
              (Ktilde j * ρ_s * (K i)ᴴ) ⊗ₖ Matrix.single (1 : Fin 2) 0 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (i j : Fin N) :
      csKraus K Ktilde (i, j) * (ρ_s ⊗ₖ csControlState α) * (csKraus K Ktilde (i, j))ᴴ =
        (K i * ρ_s * (K i)ᴴ) ⊗ₖ ((α : ℂ) • Matrix.single (0 : Fin 2) 0 1) +
          (Ktilde j * ρ_s * (Ktilde j)ᴴ) ⊗ₖ (((1 - α : ℝ) : ℂ) • Matrix.single (1 : Fin 2) 1 1) +
          (Real.sqrt (α * (1 - α)) : ℂ) •
            ((K i * ρ_s * (Ktilde j)ᴴ) ⊗ₖ Matrix.single (0 : Fin 2) 1 1 +
              (Ktilde j * ρ_s * (K i)ᴴ) ⊗ₖ Matrix.single (1 : Fin 2) 0 1) := by
    rw [csKraus_def, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, single_two_conjTranspose, single_two_conjTranspose,
      csControlState_eq hα0 hα1]
    simp only [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul]
    simp only [single_two_mul_single, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.zero_mul,
      Matrix.kronecker_zero, smul_zero, add_zero, zero_add, smul_add]
    abel
  have hnorm (p : Fin N × Fin N) :
      csKrausNorm K Ktilde p * (ρ_s ⊗ₖ csControlState α) * (csKrausNorm K Ktilde p)ᴴ =
        ((N : ℂ)⁻¹) • (csKraus K Ktilde p * (ρ_s ⊗ₖ csControlState α) *
          (csKraus K Ktilde p)ᴴ) := by
    have hsq : (Real.sqrt (N : ℝ) : ℂ)⁻¹ * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hNpos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp only [csKrausNorm_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    rw [mul_comm (star _), hsq]
  rw [Matrix.krausChannel_apply, Fintype.sum_prod_type]
  simp_rw [hnorm, hterm, ← Finset.smul_sum]

/-- Unnormalized post-selected system operator `⟨±|_c S(ρ_s ⊗ ρ_c) |±⟩_c`. -/
def csPostSelectUnnorm {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.partialTraceRight
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ csFourierProj s) *
      Matrix.krausChannel (csKrausNorm K Ktilde) (ρ_s ⊗ₖ csControlState α))

lemma csPostSelectUnnorm_def {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (s : Bool) :
    csPostSelectUnnorm K Ktilde ρ_s α s = Matrix.partialTraceRight
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ csFourierProj s) *
        Matrix.krausChannel (csKrausNorm K Ktilde) (ρ_s ⊗ₖ csControlState α)) := by rfl

/-- Success probability `p_± = Tr(⟨±|_c S(ρ_s ⊗ ρ_c) |±⟩_c)` (Eq. 680). -/
def csSuccessProb {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (s : Bool) : ℝ :=
  Complex.re (csPostSelectUnnorm K Ktilde ρ_s α s).trace

lemma csSuccessProb_def {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (s : Bool) :
    csSuccessProb K Ktilde ρ_s α s = Complex.re (csPostSelectUnnorm K Ktilde ρ_s α s).trace :=
  by rfl

/-- Normalized post-selected system state `⟨±|_c S(ρ_s ⊗ ρ_c) |±⟩_c / p_±` (Eq. 671). -/
def csPostSelectState {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (csSuccessProb K Ktilde ρ_s α s)⁻¹ • csPostSelectUnnorm K Ktilde ρ_s α s

lemma csPostSelectState_def {N : ℕ} (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (s : Bool) :
    csPostSelectState K Ktilde ρ_s α s =
      (csSuccessProb K Ktilde ρ_s α s)⁻¹ • csPostSelectUnnorm K Ktilde ρ_s α s := by rfl

private lemma trace_csFourierProj_mul_single (s : Bool) :
    (csFourierProj s * Matrix.single (0 : Fin 2) 0 1).trace = (1 / 2 : ℂ) ∧
      (csFourierProj s * Matrix.single (1 : Fin 2) 1 1).trace = (1 / 2 : ℂ) ∧
      (csFourierProj s * Matrix.single (0 : Fin 2) 1 1).trace = ((if s then 1 else -1 : ℂ) / 2) ∧
      (csFourierProj s * Matrix.single (1 : Fin 2) 0 1).trace =
        ((if s then 1 else -1 : ℂ) / 2) := by
  have h := csFourierProj_entries s
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two,
      h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Explicit Kraus expansion of the unnormalized post-selected state (numerator of Eq. 671). -/
theorem csPostSelectUnnorm_eq {N : ℕ} (hN : 0 < N)
    (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    csPostSelectUnnorm K Ktilde ρ_s α s =
      ((2 * (N : ℂ))⁻¹) • ∑ i : Fin N, ∑ j : Fin N,
        ((α : ℂ) • (K i * ρ_s * (K i)ᴴ) +
          ((1 - α : ℝ) : ℂ) • (Ktilde j * ρ_s * (Ktilde j)ᴴ) +
          (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) •
            (K i * ρ_s * (Ktilde j)ᴴ + Ktilde j * ρ_s * (K i)ᴴ)) := by
  have htr := trace_csFourierProj_mul_single s
  rw [csPostSelectUnnorm_def, csChannel_kronecker_apply hN K Ktilde ρ_s hα0 hα1, Matrix.mul_smul,
    Matrix.partialTraceRight_smul, Matrix.mul_sum, partialTraceRight_sum]
  have hinner (i : Fin N) : Matrix.partialTraceRight (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      csFourierProj s) * ∑ j : Fin N,
        ((K i * ρ_s * (K i)ᴴ) ⊗ₖ ((α : ℂ) • Matrix.single (0 : Fin 2) 0 1) +
          (Ktilde j * ρ_s * (Ktilde j)ᴴ) ⊗ₖ (((1 - α : ℝ) : ℂ) • Matrix.single (1 : Fin 2) 1 1) +
          (Real.sqrt (α * (1 - α)) : ℂ) •
            ((K i * ρ_s * (Ktilde j)ᴴ) ⊗ₖ Matrix.single (0 : Fin 2) 1 1 +
              (Ktilde j * ρ_s * (K i)ᴴ) ⊗ₖ Matrix.single (1 : Fin 2) 0 1))) =
      (2⁻¹ : ℂ) • ∑ j : Fin N,
        ((α : ℂ) • (K i * ρ_s * (K i)ᴴ) +
          ((1 - α : ℝ) : ℂ) • (Ktilde j * ρ_s * (Ktilde j)ᴴ) +
          (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) •
            (K i * ρ_s * (Ktilde j)ᴴ + Ktilde j * ρ_s * (K i)ᴴ)) := by
    rw [Matrix.mul_sum, partialTraceRight_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
      Matrix.partialTraceRight_kronecker, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, one_div, smul_add, smul_smul,
        Complex.ofReal_mul, mul_comm _ (2⁻¹ : ℂ)]
      rw [show (Real.sqrt (α * (1 - α)) : ℂ) * (-1 / 2 : ℂ) =
          (2⁻¹ : ℂ) * (((-1 : ℝ) : ℂ) * (Real.sqrt (α * (1 - α)) : ℂ)) by push_cast; ring]
    · simp only [↓reduceIte, one_div, smul_add, smul_smul, one_mul, mul_comm _ (2⁻¹ : ℂ)]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [hinner, ← Finset.smul_sum, smul_smul]
  congr 1
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hN0)
  field_simp [hN0]

private lemma csPostSelectUnnorm_eq_kraus_sum {N : ℕ} (hN : 0 < N)
    (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    csPostSelectUnnorm K Ktilde ρ_s α s =
      ((2 * (N : ℂ))⁻¹) • ∑ p : Fin N × Fin N,
        ((Real.sqrt α : ℂ) • K p.1 +
            (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2) *
          ρ_s *
          ((Real.sqrt α : ℂ) • K p.1 +
            (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2)ᴴ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have ha : (Real.sqrt α : ℂ) * star (Real.sqrt α : ℂ) = (α : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα0]
  have hb : (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) *
      star (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; cases s <;> simp [Real.mul_self_sqrt h1α]
  have hab : (Real.sqrt α : ℂ) *
      star (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) =
      (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [mul_left_comm, ← Real.sqrt_mul hα0]
  have hba : (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) *
      star (Real.sqrt α : ℂ) =
      (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) := by
    rw [← hab, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]
  rw [csPostSelectUnnorm_eq hN K Ktilde ρ_s hα0 hα1 s, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star _),
    ha, hb, hab, hba, smul_add]
  abel

/-- The unnormalized post-selected operator is positive semidefinite whenever `ρ_s` is. -/
theorem posSemidef_csPostSelectUnnorm {N : ℕ} (hN : 0 < N)
    (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    {ρ_s : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ_s.PosSemidef)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    (csPostSelectUnnorm K Ktilde ρ_s α s).PosSemidef := by
  rw [csPostSelectUnnorm_eq_kraus_sum hN K Ktilde ρ_s hα0 hα1 s]
  have hsum : (∑ p : Fin N × Fin N,
      ((Real.sqrt α : ℂ) • K p.1 +
          (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2) *
        ρ_s *
        ((Real.sqrt α : ℂ) • K p.1 +
          (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun p _ ↦ hρ.mul_mul_conjTranspose_same _
  have hcoe : ((2 * (N : ℂ))⁻¹) •
      (∑ p : Fin N × Fin N,
        ((Real.sqrt α : ℂ) • K p.1 +
            (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2) *
          ρ_s *
          ((Real.sqrt α : ℂ) • K p.1 +
            (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2)ᴴ) =
      ((2 * (N : ℝ))⁻¹ : ℝ) •
        (∑ p : Fin N × Fin N,
          ((Real.sqrt α : ℂ) • K p.1 +
              (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2) *
            ρ_s *
            ((Real.sqrt α : ℂ) • K p.1 +
              (((if s then 1 else -1 : ℝ) * Real.sqrt (1 - α) : ℝ) : ℂ) • Ktilde p.2)ᴴ) := by
    rw [← Complex.coe_smul]; push_cast; rfl
  rw [hcoe]
  exact hsum.smul (by positivity)

/-- `csSuccessProb` is non-negative for positive semidefinite `ρ_s`. -/
theorem csSuccessProb_nonneg {N : ℕ} (hN : 0 < N)
    (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    {ρ_s : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ_s.PosSemidef)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    0 ≤ csSuccessProb K Ktilde ρ_s α s := by
  rw [csSuccessProb_def]
  exact (Complex.nonneg_iff.mp
    (posSemidef_csPostSelectUnnorm hN K Ktilde hρ hα0 hα1 s).trace_nonneg).1

/-- The Fourier post-selection probabilities sum to `1`. -/
theorem csSuccessProb_true_add_false {N : ℕ} (hN : 0 < N)
    {K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : ∑ i : Fin N, (K i)ᴴ * K i = 1) (hKt : ∑ j : Fin N, (Ktilde j)ᴴ * Ktilde j = 1)
    {ρ_s : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ_s.IsDensityMatrix)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    csSuccessProb K Ktilde ρ_s α true + csSuccessProb K Ktilde ρ_s α false = 1 := by
  have hadd : csPostSelectUnnorm K Ktilde ρ_s α true + csPostSelectUnnorm K Ktilde ρ_s α false =
      Matrix.partialTraceRight
        (Matrix.krausChannel (csKrausNorm K Ktilde) (ρ_s ⊗ₖ csControlState α)) := by
    simp only [csPostSelectUnnorm_def, ← Matrix.partialTraceRight_add, ← Matrix.add_mul,
      ← Matrix.kronecker_add, csFourierProj_true_add_false, Matrix.one_kronecker_one,
      Matrix.one_mul]
  have htr : (csPostSelectUnnorm K Ktilde ρ_s α true +
      csPostSelectUnnorm K Ktilde ρ_s α false).trace = 1 := by
    rw [hadd, Matrix.trace_partialTraceRight,
      (isQuantumChannel_csKrausNorm hN hK hKt).isTracePreservingMap (ρ_s ⊗ₖ csControlState α),
      Matrix.trace_kronecker, hρ.trace, (isDensityMatrix_csControlState hα0 hα1).trace, mul_one]
  simpa [csSuccessProb_def, Matrix.trace_add] using congrArg Complex.re htr

/-- When `csSuccessProb > 0`, `csPostSelectState` is a valid density matrix. -/
theorem isDensityMatrix_csPostSelectState {N : ℕ} (hN : 0 < N)
    (K Ktilde : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    {ρ_s : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ_s.PosSemidef)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool)
    (hp : 0 < csSuccessProb K Ktilde ρ_s α s) :
    (csPostSelectState K Ktilde ρ_s α s).IsDensityMatrix := by
  have hpsd := posSemidef_csPostSelectUnnorm hN K Ktilde hρ hα0 hα1 s
  have htr : (csPostSelectUnnorm K Ktilde ρ_s α s).trace =
      (csSuccessProb K Ktilde ρ_s α s : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [csPostSelectState_def]; exact hpsd.smul (inv_nonneg.mpr hp.le)
  · rw [csPostSelectState_def, Matrix.trace_smul, htr, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hp.ne', Complex.ofReal_one]

private lemma csPostSelectUnnorm_icocs {N : ℕ} (hN : 0 < N)
    (K : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    csPostSelectUnnorm K K ρ_s α s =
      (1 / 2 : ℂ) • (∑ i : Fin N, K i * ρ_s * (K i)ᴴ) +
        (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) / N : ℝ) : ℂ) •
          ∑ i : Fin N, ∑ j : Fin N, K i * ρ_s * (K j)ᴴ := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [csPostSelectUnnorm_eq hN K K ρ_s hα0 hα1 s]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
  have hs1 : (∑ i : Fin N, ∑ _j : Fin N, K i * ρ_s * (K i)ᴴ) =
      (N : ℂ) • ∑ i : Fin N, K i * ρ_s * (K i)ᴴ := by
    simp [← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum]
  have hs2 : (∑ _i : Fin N, ∑ j : Fin N, K j * ρ_s * (K j)ᴴ) =
      (N : ℂ) • ∑ j : Fin N, K j * ρ_s * (K j)ᴴ := by
    simp [← Nat.cast_smul_eq_nsmul ℂ]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, K j * ρ_s * (K i)ᴴ) =
      ∑ i : Fin N, ∑ j : Fin N, K i * ρ_s * (K j)ᴴ := Finset.sum_comm
  rw [hs1, hs2, hswap, ← two_smul ℂ (∑ i : Fin N, ∑ j : Fin N, K i * ρ_s * (K j)ᴴ),
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    ← add_smul]
  have hc1 : (2 * (N : ℂ))⁻¹ * ((α : ℂ) * (N : ℂ)) +
      (2 * (N : ℂ))⁻¹ * (((1 - α : ℝ) : ℂ) * (N : ℂ)) = (1 / 2 : ℂ) := by
    push_cast; field_simp [hN_ne]; ring
  have hc2 : (2 * (N : ℂ))⁻¹ *
      ((((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) * 2) =
      (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) / N : ℝ) : ℂ) := by
    push_cast; field_simp [hN_ne]
  rw [show (2 * (N : ℂ))⁻¹ * (α : ℂ) * (N : ℂ) +
      (2 * (N : ℂ))⁻¹ * ((1 - α : ℝ) : ℂ) * (N : ℂ) = (1 / 2 : ℂ) by
      simp only [mul_assoc]; exact hc1,
    show (2 * (N : ℂ))⁻¹ * (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ) * 2 =
      (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) / N : ℝ) : ℂ) by
      simp only [mul_assoc]; exact hc2]

/-- When `Ktilde = K`, `csSuccessProb` simplifies to Eq. (680). -/
theorem csSuccessProb_eq_icocs {N : ℕ} (hN : 0 < N)
    (K : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hK : ∑ i : Fin N, (K i)ᴴ * K i = 1)
    {ρ_s : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ_s.IsDensityMatrix)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    csSuccessProb K K ρ_s α s =
      1 / 2 + ((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / N) *
        Complex.re (∑ i : Fin N, ∑ j : Fin N, (K i * ρ_s * (K j)ᴴ).trace) := by
  have hsum : (∑ i : Fin N, K i * ρ_s * (K i)ᴴ).trace = 1 := by
    simpa [Matrix.krausChannel_apply] using
      ((Matrix.isQuantumChannel_krausChannel hK).isTracePreservingMap ρ_s).trans hρ.trace
  rw [csSuccessProb_def, csPostSelectUnnorm_icocs hN K ρ_s hα0 hα1 s, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, hsum, smul_eq_mul, smul_eq_mul, mul_one]
  simp_rw [Matrix.trace_sum]
  simp [Complex.mul_re]

/-- When `Ktilde = K`, `csPostSelectState` simplifies to Eq. (676) (`ICOCS`). -/
theorem csPostSelect_eq_icocs {N : ℕ} (hN : 0 < N)
    (K : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ_s : Matrix (Fin 2) (Fin 2) ℂ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool)
    (hp : csSuccessProb K K ρ_s α s ≠ 0) :
    csPostSelectState K K ρ_s α s =
      (csSuccessProb K K ρ_s α s)⁻¹ •
        ((1 / 2 : ℂ) • (∑ i : Fin N, K i * ρ_s * (K i)ᴴ) +
          (((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) / N : ℝ) : ℂ) •
            ∑ i : Fin N, ∑ j : Fin N, K i * ρ_s * (K j)ᴴ) :=
  MulAction.injective₀ hp (by
    dsimp only
    rw [csPostSelectState_def, smul_smul, smul_smul, mul_inv_cancel₀ hp, one_smul, one_smul,
      csPostSelectUnnorm_icocs hN K ρ_s hα0 hα1 s])

/-! ### Projective unital map in a coherent superposition (Sec. III.B, Eqs. 684–705) -/

/-- Post-selection success probability `p_± = (1 ± √(α(1-α))) / 2` for a projective unital
channel (Eq. 704). -/
def csProjProb (α : ℝ) (s : Bool) : ℝ :=
  (1 + (if s then 1 else -1) * Real.sqrt (α * (1 - α))) / 2

lemma csProjProb_def (α : ℝ) (s : Bool) :
    csProjProb α s = (1 + (if s then 1 else -1) * Real.sqrt (α * (1 - α))) / 2 := by rfl

/-- `csProjProb α s ≥ 1 / 4` for all `α ∈ [0, 1]` and `s : Bool`. -/
theorem csProjProb_ge_quarter (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    1 / 4 ≤ csProjProb α s := by
  have ⟨h0, hle⟩ := sqrt_mul_one_sub_nonneg_le_half hα0 hα1
  rw [csProjProb_def]; cases s <;> simp <;> linarith

theorem csProjProb_pos (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    0 < csProjProb α s :=
  lt_of_lt_of_le (by norm_num) (csProjProb_ge_quarter α hα0 hα1 s)

theorem csProjProb_false_at_half : csProjProb (1 / 2) false = 1 / 4 := by
  have h : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [csProjProb_def]; simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, h]; norm_num

/-- `p_-` lies in `[1 / 4, 1 / 2]`, while `p_+` lies in `[1 / 2, 3 / 4]`. -/
theorem csProjProb_bounds (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 / 4 ≤ csProjProb α false ∧ csProjProb α false ≤ 1 / 2) ∧
      (1 / 2 ≤ csProjProb α true ∧ csProjProb α true ≤ 3 / 4) := by
  have ⟨h0, hle⟩ := sqrt_mul_one_sub_nonneg_le_half hα0 hα1
  rw [csProjProb_def, csProjProb_def]
  refine ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩

private lemma sum_proj_cross_eq {π : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hSum : π 0 + π 1 = 1) (ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2, π i * ρ₂ * (π j)ᴴ = ρ₂ := by
  have hsum_pi : ∑ i : Fin 2, π i = 1 := by rw [Fin.sum_univ_two, hSum]
  simp_rw [← Matrix.mul_sum, ← Matrix.conjTranspose_sum, ← Matrix.sum_mul, hsum_pi,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- For orthogonal projectors `π₀, π₁` summing to `1`, `csSuccessProb` equals `csProjProb`
(Eq. 704). -/
theorem csSuccessProb_proj_eq (π : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ i, (π i).IsHermitian) (hIdem : ∀ i, π i * π i = π i)
    (hSum : π 0 + π 1 = 1) {ρ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ₂.IsDensityMatrix)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    csSuccessProb π π ρ₂ α s = csProjProb α s := by
  have hK : ∑ i : Fin 2, (π i)ᴴ * π i = 1 := by
    rw [Fin.sum_univ_two, (hHerm 0).eq, (hHerm 1).eq, hIdem 0, hIdem 1, hSum]
  have hcross : (∑ i : Fin 2, ∑ j : Fin 2, (π i * ρ₂ * (π j)ᴴ).trace) = 1 := by
    simp_rw [← Matrix.trace_sum]; rw [sum_proj_cross_eq hSum ρ₂, hρ.trace]
  rw [csSuccessProb_eq_icocs (by norm_num) π hK hρ hα0 hα1 s, hcross, csProjProb_def]
  simp [Complex.one_re]; ring

theorem csProjProb_true_add_false (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    csProjProb α true + csProjProb α false = 1 := by
  let π : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ basisProj 1 i
  let ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := ((Fintype.card (Fin 2) : ℝ)⁻¹) • 1
  have hHerm : ∀ i, (π i).IsHermitian := fun i ↦ (posSemidef_basisProj 1 i).isHermitian
  have hIdem : ∀ i, π i * π i = π i := fun i ↦ by fin_cases i <;> simp [π, basisProj_def]
  have hSum : π 0 + π 1 = 1 := basisProj_zero_add_one 1
  have hK : ∑ i : Fin 2, (π i)ᴴ * π i = 1 := by
    rw [Fin.sum_univ_two, (hHerm 0).eq, (hHerm 1).eq, hIdem 0, hIdem 1, hSum]
  have hρ : ρ₂.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
  rw [← csSuccessProb_proj_eq π hHerm hIdem hSum hρ hα0 hα1 true,
    ← csSuccessProb_proj_eq π hHerm hIdem hSum hρ hα0 hα1 false]
  exact csSuccessProb_true_add_false (by norm_num) hK hK hρ hα0 hα1

/-- Simplified post-selected state `ρ₃^±` at point `C` (Eq. 696). -/
theorem csPostSelectState_proj_eq (π : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ i, (π i).IsHermitian) (hIdem : ∀ i, π i * π i = π i)
    (hSum : π 0 + π 1 = 1) {ρ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ₂.IsDensityMatrix)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    csPostSelectState π π ρ₂ α s =
      (2 * csProjProb α s)⁻¹ • (∑ j : Fin 2, π j * ρ₂ * (π j)ᴴ) +
        (((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / (2 * csProjProb α s) : ℝ) : ℂ) •
          ρ₂ := by
  have hsp := csSuccessProb_proj_eq π hHerm hIdem hSum hρ hα0 hα1 s
  have hp : csSuccessProb π π ρ₂ α s ≠ 0 := hsp ▸ (csProjProb_pos α hα0 hα1 s).ne'
  rw [csPostSelect_eq_icocs (by norm_num) π ρ₂ hα0 hα1 s hp, hsp,
    sum_proj_cross_eq hSum ρ₂, smul_add]
  simp only [Nat.cast_ofNat]
  have hc1 : (csProjProb α s)⁻¹ • ((1 / 2 : ℂ) • ∑ j : Fin 2, π j * ρ₂ * (π j)ᴴ) =
      (2 * csProjProb α s)⁻¹ • ∑ j : Fin 2, π j * ρ₂ * (π j)ᴴ := by
    rw [← Complex.coe_smul, smul_smul, ← Complex.coe_smul]; congr 1; push_cast; ring
  have hc2 : (csProjProb α s)⁻¹ •
      ((((if s then 1 else -1 : ℝ) * Real.sqrt (α * (1 - α)) / 2 : ℝ) : ℂ) • ρ₂) =
      (((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / (2 * csProjProb α s) : ℝ) : ℂ) •
        ρ₂ := by
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  rw [hc1, hc2]

/-- Compressed post-selected state `ρ₄^± = V ρ₃^± Vᴴ` at point `D` (Eq. 699). -/
theorem csPostSelectState_proj_compressed_eq (π : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ i, (π i).IsHermitian) (hIdem : ∀ i, π i * π i = π i)
    (hSum : π 0 + π 1 = 1) (V : Matrix.unitaryGroup (Fin 2) ℂ)
    {ρ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ₂.IsDensityMatrix)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Bool) :
    V.1 * csPostSelectState π π ρ₂ α s * V.1ᴴ =
      (2 * csProjProb α s)⁻¹ • (V.1 * (∑ j : Fin 2, π j * ρ₂ * (π j)ᴴ) * V.1ᴴ) +
        (((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / (2 * csProjProb α s) : ℝ) : ℂ) •
          (V.1 * ρ₂ * V.1ᴴ) := by
  rw [csPostSelectState_proj_eq π hHerm hIdem hSum hρ hα0 hα1 s, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Appendix B bound: for any projective unital qubit channel `(π₀, π₁)` with `πᵢᴴ = πᵢ`,
`πᵢ² = πᵢ`, and `π₀ + π₁ = 1`, the flip probability satisfies `0 ≤ θ ≤ 1 / 2` (Eq. 992). -/
theorem thetaOf_proj_le_half (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (π : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : ∀ i, (π i).IsHermitian) (hIdem : ∀ i, π i * π i = π i)
    (hSum : π 0 + π 1 = 1) :
    0 ≤ thetaOf B₂ (Matrix.krausChannel π) ∧ thetaOf B₂ (Matrix.krausChannel π) ≤ 1 / 2 := by
  have hK : ∑ i : Fin 2, (π i)ᴴ * π i = 1 := by
    rw [Fin.sum_univ_two, (hHerm 0).eq, (hHerm 1).eq, hIdem 0, hIdem 1, hSum]
  refine ⟨thetaOf_nonneg B₂ (Matrix.isQuantumChannel_krausChannel hK), ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := B₂.1ᴴ * π 0 * B₂.1
  have hA_herm : A.IsHermitian := by
    simp only [A, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (hHerm 0).eq, Matrix.mul_assoc]
  have hA_idem : A * A = A := by
    calc A * A = B₂.1ᴴ * π 0 * (B₂.1 * B₂.1ᴴ) * π 0 * B₂.1 := by simp only [A, Matrix.mul_assoc]
      _ = B₂.1ᴴ * (π 0 * π 0) * B₂.1 := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hIdem 0]
  have hA1 : B₂.1ᴴ * π 1 * B₂.1 = 1 - A := by
    rw [eq_sub_of_add_eq' hSum, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      unitary_conjTranspose_mul]
  have hA00_re : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun₂ hA_herm.eq 0 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hA01 : A 0 1 = star (A 1 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun₂ hA_herm.eq 0 1).symm
  have h00_eq := congrFun₂ hA_idem 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, hA01] at h00_eq
  have hre_id : (A 0 0).re ^ 2 + ‖A 1 0‖ ^ 2 = (A 0 0).re := by
    have hmul : (star (A 1 0) * A 1 0).re = ‖A 1 0‖ ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hsq : (A 0 0 * A 0 0).re = (A 0 0).re ^ 2 := by simp [Complex.mul_re, hA00_re, sq]
    have hre := congrArg Complex.re h00_eq
    rw [Complex.add_re, hsq, hmul] at hre
    exact hre
  have hnorm_le : ‖A 1 0‖ ^ 2 ≤ 1 / 4 := by
    rw [show ‖A 1 0‖ ^ 2 = (A 0 0).re * (1 - (A 0 0).re) by linarith]
    nlinarith [sq_nonneg ((A 0 0).re - 1 / 2)]
  have h1_norm : ‖(B₂.1ᴴ * π 1 * B₂.1) 1 0‖ ^ 2 = ‖A 1 0‖ ^ 2 := by rw [hA1]; simp [norm_neg]
  rw [thetaOf_def, transProbChannel_kraus, Fin.sum_univ_two]
  change ‖A 1 0‖ ^ 2 + ‖(B₂.1ᴴ * π 1 * B₂.1) 1 0‖ ^ 2 ≤ 1 / 2
  rw [h1_norm]; linarith

/-! ### CS path distribution, measure, and characteristic function (Sec. III.C, Eqs. 711–736) -/

/-- Joint 16-path probability distribution `P(W, Q_M)_F^±` in the coherent superposition
(Eqs. 711, 720 `FKM`). -/
def csPathProb (s : Bool) (α β ν₁ δ ζ θ : ℝ) (ω : CyclePath) : ℝ :=
  (1 / (2 * csProjProb α s)) * pathProb β ν₁ δ ζ θ 1 ω +
    ((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / (2 * csProjProb α s)) *
      pathProb β ν₁ δ ζ 0 1 ω

lemma csPathProb_def (s : Bool) (α β ν₁ δ ζ θ : ℝ) (ω : CyclePath) :
    csPathProb s α β ν₁ δ ζ θ ω =
      (1 / (2 * csProjProb α s)) * pathProb β ν₁ δ ζ θ 1 ω +
        ((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / (2 * csProjProb α s)) *
          pathProb β ν₁ δ ζ 0 1 ω := by rfl

/-- Explicit four-stroke factorized form of `csPathProb` matching Eq. (711). -/
theorem csPathProb_eq_pathform (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ δ ζ θ : ℝ) (ω : CyclePath) :
    csPathProb s α β ν₁ δ ζ θ ω =
      gibbsPop β ν₁ ω.1 * (if ω.1 = ω.2.1 then 1 - δ else δ) *
        ((if ω.2.1 = ω.2.2.1 then
            1 - θ + (if s then 1 else -1) * Real.sqrt (α * (1 - α))
          else θ) / (2 * csProjProb α s)) *
        (if ω.2.2.1 = ω.2.2.2 then 1 - ζ else ζ) := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [csPathProb_def, pathProb_def, pathProb_def]
  rcases ω with ⟨n, m, k, l⟩
  fin_cases n <;> fin_cases m <;> fin_cases k <;> fin_cases l <;> simp <;> field_simp [hp]

/-- Every CS path probability is non-negative when `δ, ζ ∈ [0, 1]`, `0 ≤ θ ≤ 1 / 2`, and
`α ∈ [0, 1]`. -/
theorem csPathProb_nonneg (s : Bool) (α β ν₁ : ℝ) {δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ω : CyclePath) :
    0 ≤ csPathProb s α β ν₁ δ ζ θ ω := by
  rw [csPathProb_eq_pathform s α hα0 hα1]
  have hp : 0 < 2 * csProjProb α s := by linarith [csProjProb_pos α hα0 hα1 s]
  have ⟨h0, hle⟩ := sqrt_mul_one_sub_nonneg_le_half hα0 hα1
  refine mul_nonneg (mul_nonneg (mul_nonneg (gibbsPop_nonneg β ν₁ ω.1) ?_)
    (div_nonneg ?_ hp.le)) ?_
  · split_ifs <;> linarith
  · by_cases hmk : ω.2.1 = ω.2.2.1
    · simp only [hmk, ↓reduceIte]; cases s <;> simp <;> linarith
    · simp only [hmk, ↓reduceIte]; exact hθ0
  · split_ifs <;> linarith

/-- The CS 16-path probabilities sum to `1`. -/
theorem sum_csPathProb_eq_one (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ δ ζ θ : ℝ) :
    ∑ ω : CyclePath, csPathProb s α β ν₁ δ ζ θ ω = 1 := by
  simp_rw [csPathProb_def, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pathProb_eq_one, mul_one]
  have hden : 1 + (if s then 1 else -1) * Real.sqrt (α * (1 - α)) ≠ 0 := by
    have := csProjProb_pos α hα0 hα1 s; rw [csProjProb_def] at this; linarith
  rw [csProjProb_def]; field_simp [hden]

/-- Joint probability measure `P(W, Q_M)_F^±` on `CyclePath` induced by `csPathProb`. -/
def csPathMeasure (s : Bool) (α β ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : Measure CyclePath :=
  (PMF.ofFintype (fun ω ↦ ENNReal.ofReal (csPathProb s α β ν₁ δ ζ θ ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
      csPathProb_nonneg s α β ν₁ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1 ω),
      sum_csPathProb_eq_one s α hα0 hα1, ENNReal.ofReal_one])).toMeasure

scoped instance instIsProbabilityMeasure_csPathMeasure (s : Bool) (α β ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) := by
  rw [csPathMeasure]; infer_instance

@[simp]
lemma csPathMeasure_singleton (s : Bool) (α β ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ω : CyclePath) :
    csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1 {ω} =
      ENNReal.ofReal (csPathProb s α β ν₁ δ ζ θ ω) := by
  rw [csPathMeasure, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω),
    PMF.ofFintype_apply]

theorem integral_csPathMeasure (s : Bool) (α β ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : CyclePath → ℝ) :
    ∫ ω, f ω ∂(csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      ∑ ω : CyclePath, csPathProb s α β ν₁ δ ζ θ ω * f ω := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Measure.real, csPathMeasure_singleton,
      ENNReal.toReal_ofReal (csPathProb_nonneg s α β ν₁ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1 ω),
      smul_eq_mul]
  · exact Integrable.of_finite

theorem zero_mem_interior_integrableExpSet_csPathMeasure (s : Bool) (α β ν₁ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (X : CyclePath → ℝ) :
    (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet X
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1)) := by
  have heq : ProbabilityTheory.integrableExpSet X
      (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) = Set.univ := by
    ext t; simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]; exact Integrable.of_finite
  rw [heq, interior_univ]; trivial

/-- Pathwise CS characteristic function `χ(γ_W, γ_M)_F^±`. -/
def csCharFun (s : Bool) (α β ν₁ ν₂ δ ζ θ γW γM : ℝ) : ℂ :=
  ∑ ω : CyclePath, (csPathProb s α β ν₁ δ ζ θ ω : ℂ) *
    Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω : ℝ) : ℂ))

lemma csCharFun_def (s : Bool) (α β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    csCharFun s α β ν₁ ν₂ δ ζ θ γW γM =
      ∑ ω : CyclePath, (csPathProb s α β ν₁ δ ζ θ ω : ℂ) *
        Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω : ℝ) : ℂ)) :=
  by rfl

/-- Closed-form CS characteristic function `χ(γ_W, γ_M)_F^±` (Eqs. 728–733 `result1`). -/
def chiCS (s : Bool) (α β ν₁ ν₂ δ ζ θ γW γM : ℝ) : ℂ :=
  let Z : ℂ := (partitionFn β ν₁ : ℂ)
  let p2 : ℂ := ((2 * csProjProb α s : ℝ) : ℂ)
  let r : ℂ := (((if s then 1 else -1) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ)
  ((1 - θ : ℂ) / p2 + r / p2) *
    (1 + (2 * Complex.cos ((2 * γW + Complex.I * β) * ν₁) / Z - 1) * (δ + ζ - 2 * δ * ζ)) +
  (θ : ℂ) / p2 *
    ((1 - δ : ℂ) *
      ((ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ - Complex.I * β * ν₁) / Z) +
      (1 - ζ : ℂ) *
        (2 * Complex.cos (2 * (γW * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁) / Z)) +
    (δ : ℂ) *
      ((1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ + Complex.I * β * ν₁) / Z) +
      (ζ : ℂ) *
        (2 * Complex.cos (2 * ((ν₁ + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁) / Z)))

lemma chiCS_def (s : Bool) (α β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    chiCS s α β ν₁ ν₂ δ ζ θ γW γM =
      let Z : ℂ := (partitionFn β ν₁ : ℂ)
      let p2 : ℂ := ((2 * csProjProb α s : ℝ) : ℂ)
      let r : ℂ := (((if s then 1 else -1) * Real.sqrt (α * (1 - α)) : ℝ) : ℂ)
      ((1 - θ : ℂ) / p2 + r / p2) *
        (1 + (2 * Complex.cos ((2 * γW + Complex.I * β) * ν₁) / Z - 1) * (δ + ζ - 2 * δ * ζ)) +
      (θ : ℂ) / p2 *
        ((1 - δ : ℂ) *
          ((ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ - Complex.I * β * ν₁) / Z) +
          (1 - ζ : ℂ) *
            (2 * Complex.cos (2 * (γW * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁) / Z)) +
        (δ : ℂ) *
          ((1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ + Complex.I * β * ν₁) / Z) +
          (ζ : ℂ) *
            (2 * Complex.cos (2 * ((ν₁ + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁) / Z))) :=
  by rfl

/-- Decomposition of `chiCS` into the definite-causal-order `chiUnital(θ)` and identity
`chiUnital(0)`. -/
theorem chiCS_eq_affine_chiUnital (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    chiCS s α β ν₁ ν₂ δ ζ θ γW γM =
      (1 / (2 * csProjProb α s) : ℂ) * chiUnital β ν₁ ν₂ δ ζ θ γW γM +
        (((if s then 1 else -1) * Real.sqrt (α * (1 - α)) / (2 * csProjProb α s) : ℝ) : ℂ) *
          chiUnital β ν₁ ν₂ δ ζ 0 γW γM := by
  have hp : (2 * (csProjProb α s : ℂ)) ≠ 0 := by
    exact_mod_cast (by linarith [csProjProb_pos α hα0 hα1 s] : 2 * csProjProb α s ≠ 0)
  rw [chiCS_def, chiUnital_def, chiUnital_def]; dsimp only; push_cast; field_simp [hp]; ring

private lemma two_mul_cos_sub_I_mul_cs (A B : ℂ) :
    2 * Complex.cos (A - Complex.I * B) =
      Complex.exp B * Complex.exp (A * Complex.I) +
        Complex.exp (-B) * Complex.exp (-(A * Complex.I)) := by
  rw [Complex.cos, neg_mul, mul_div_cancel₀ _ two_ne_zero, add_comm, ← Complex.exp_add,
    ← Complex.exp_add]
  have h1 : (A - Complex.I * B) * Complex.I = B + A * Complex.I := by
    calc (A - Complex.I * B) * Complex.I
        = -(B * (Complex.I * Complex.I)) + A * Complex.I := by ring
      _ = B + A * Complex.I := by rw [Complex.I_mul_I]; ring
  rw [h1, show -(B + A * Complex.I) = -B + -(A * Complex.I) by ring, add_comm]

private lemma two_mul_cos_add_I_mul_cs (A B : ℂ) :
    2 * Complex.cos (A + Complex.I * B) =
      Complex.exp B * Complex.exp (-(A * Complex.I)) +
        Complex.exp (-B) * Complex.exp (A * Complex.I) := by
  rw [show A + Complex.I * B = A - Complex.I * (-B) by ring, two_mul_cos_sub_I_mul_cs, neg_neg,
    add_comm]

private lemma exp_I_work_heat (γW γM ν₁ ν₂ : ℝ) (n m k l : Fin 2) :
    Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ (n, m, k, l) +
      γM * pathHeatM ν₂ (n, m, k, l) : ℝ) : ℂ)) =
      Complex.exp (((levelSign n - levelSign l : ℝ) : ℂ) * (Complex.I * γW * ν₁)) *
        Complex.exp (((levelSign k - levelSign m : ℝ) : ℂ) *
          (Complex.I * γW * ν₂ + Complex.I * γM * ν₂)) := by
  rw [pathWork_def, pathHeatM_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma ottoCharFun_unital_eq_chiUnital_cs (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    ottoCharFun β ν₁ ν₂ δ ζ θ 1 γW γM = chiUnital β ν₁ ν₂ δ ζ θ γW γM := by
  have hZ_ne : (partitionFn β ν₁ : ℂ) ≠ 0 := by exact_mod_cast (partitionFn_pos β ν₁).ne'
  have hZ_sum : Complex.exp ((β : ℂ) * ν₁) + Complex.exp (-((β : ℂ) * ν₁)) =
      (partitionFn β ν₁ : ℂ) := by rw [partitionFn_def, Real.cosh_eq]; push_cast; ring
  rw [ottoCharFun_def, chiUnital_def]; dsimp only
  simp_rw [Fintype.sum_prod_type, exp_I_work_heat]
  simp only [Fin.sum_univ_two, pathProb_def, levelSign_zero, levelSign_one, gibbsPop_zero,
    gibbsPop_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, partitionFn_def, sub_self,
    sub_neg_eq_add, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  rw [show (2 * (γW : ℂ) + Complex.I * β) * ν₁ = (2 * γW * ν₁) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul_cs,
    show 2 * ((γW : ℂ) + γM) * ν₂ - Complex.I * β * ν₁ =
      (2 * γW * ν₂ + 2 * γM * ν₂) - Complex.I * (β * ν₁) by ring, two_mul_cos_sub_I_mul_cs,
    show 2 * ((γW : ℂ) * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁ =
      (2 * γW * (ν₂ - ν₁) + 2 * γM * ν₂) - Complex.I * (β * ν₁) by ring,
    two_mul_cos_sub_I_mul_cs,
    show 2 * ((γW : ℂ) + γM) * ν₂ + Complex.I * β * ν₁ =
      (2 * γW * ν₂ + 2 * γM * ν₂) + Complex.I * (β * ν₁) by ring, two_mul_cos_add_I_mul_cs,
    show 2 * (((ν₁ : ℂ) + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁ =
      (2 * γW * (ν₁ + ν₂) + 2 * γM * ν₂) + Complex.I * (β * ν₁) by ring,
    two_mul_cos_add_I_mul_cs]
  let ew1 := Complex.exp (2 * Complex.I * γW * ν₁)
  let ew1' := Complex.exp (-(2 * Complex.I * γW * ν₁))
  let ewm := Complex.exp (2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂)
  let ewm' := Complex.exp (-(2 * Complex.I * γW * ν₂ + 2 * Complex.I * γM * ν₂))
  have hl1 : Complex.exp ((1 + (1 : ℂ)) * (Complex.I * γW * ν₁)) = ew1 := by
    dsimp [ew1]; congr 1; ring
  have hl2 : Complex.exp ((-1 - (1 : ℂ)) * (Complex.I * γW * ν₁)) = ew1' := by
    dsimp [ew1']; congr 1; ring
  have hm1 : Complex.exp ((1 + (1 : ℂ)) * (Complex.I * γW * ν₂ + Complex.I * γM * ν₂)) = ewm := by
    dsimp [ewm]; congr 1; ring
  have hm2 : Complex.exp ((-1 - (1 : ℂ)) * (Complex.I * γW * ν₂ + Complex.I * γM * ν₂)) =
      ewm' := by dsimp [ewm']; congr 1; ring
  have hc1 : Complex.exp (2 * (γW : ℂ) * ν₁ * Complex.I) = ew1 := by dsimp [ew1]; congr 1; ring
  have hc2 : Complex.exp (-(2 * (γW : ℂ) * ν₁ * Complex.I)) = ew1' := by
    dsimp [ew1']; congr 1; ring
  have hc3 : Complex.exp ((2 * (γW : ℂ) * ν₂ + 2 * γM * ν₂) * Complex.I) = ewm := by
    dsimp [ewm]; congr 1; ring
  have hc4 : Complex.exp (-((2 * (γW : ℂ) * ν₂ + 2 * γM * ν₂) * Complex.I)) = ewm' := by
    dsimp [ewm']; congr 1; ring
  have hc5 : Complex.exp ((2 * (γW : ℂ) * (ν₂ - ν₁) + 2 * γM * ν₂) * Complex.I) =
      ew1' * ewm := by dsimp [ew1', ewm]; rw [← Complex.exp_add]; congr 1; ring
  have hc6 : Complex.exp (-((2 * (γW : ℂ) * (ν₂ - ν₁) + 2 * γM * ν₂) * Complex.I)) =
      ew1 * ewm' := by dsimp [ew1, ewm']; rw [← Complex.exp_add]; congr 1; ring
  have hc7 : Complex.exp ((2 * (γW : ℂ) * (ν₁ + ν₂) + 2 * γM * ν₂) * Complex.I) =
      ew1 * ewm := by dsimp [ew1, ewm]; rw [← Complex.exp_add]; congr 1; ring
  have hc8 : Complex.exp (-((2 * (γW : ℂ) * (ν₁ + ν₂) + 2 * γM * ν₂) * Complex.I)) =
      ew1' * ewm' := by dsimp [ew1', ewm']; rw [← Complex.exp_add]; congr 1; ring
  rw [hl1, hl2, hm1, hm2, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  have hZ_eq : (2 : ℂ) * Complex.cosh (↑β * ↑ν₁) = (partitionFn β ν₁ : ℂ) := by
    rw [partitionFn_def]; push_cast; rfl
  rw [← hZ_eq] at hZ_ne
  have hcosh_ne : Complex.cosh ((β : ℂ) * ν₁) ≠ 0 := right_ne_zero_of_mul hZ_ne
  have hcosh_eq : Complex.cosh ((β : ℂ) * ν₁) =
      (Complex.exp ((β : ℂ) * ν₁) + Complex.exp (-((β : ℂ) * ν₁))) / 2 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [hZ_eq, ← hZ_sum]; ring
  field_simp [hcosh_ne]; rw [hcosh_eq]; ring

/-- Pathwise CS characteristic function equals closed-form `chiCS` (Eqs. 728–733 `result1`). -/
theorem csCharFun_eq_chiCS (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    csCharFun s α β ν₁ ν₂ δ ζ θ γW γM = chiCS s α β ν₁ ν₂ δ ζ θ γW γM := by
  rw [csCharFun_def, chiCS_eq_affine_chiUnital s α hα0 hα1, ← ottoCharFun_unital_eq_chiUnital_cs,
    ← ottoCharFun_unital_eq_chiUnital_cs, ottoCharFun_def, ottoCharFun_def]
  simp_rw [csPathProb_def]; push_cast
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Normalization check `χ(0, 0)_F^± = 1` (line 736). -/
@[simp]
theorem chiCS_zero_zero (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ ν₂ δ ζ θ : ℝ) :
    chiCS s α β ν₁ ν₂ δ ζ θ 0 0 = 1 := by
  rw [← csCharFun_eq_chiCS s α hα0 hα1, csCharFun_def]
  simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_sum, sum_csPathProb_eq_one s α hα0 hα1, Complex.ofReal_one]

/-- When `α = 0`, `chiCS` reduces to the definite-causal-order `chiUnital`. -/
theorem chiCS_alpha_zero (s : Bool) (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    chiCS s 0 β ν₁ ν₂ δ ζ θ γW γM = chiUnital β ν₁ ν₂ δ ζ θ γW γM := by
  rw [chiCS_eq_affine_chiUnital s 0 (by norm_num) (by norm_num), csProjProb_def]; norm_num

/-! ### First cumulants of heat and work in CS (Sec. III.D, Eqs. 741–755) -/

/-- First cumulant of channel heat `⟨⟨Q_M⟩⟩_F^±` (Eq. 741 `QMAL`). -/
def avgQMCS (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) / (2 * csProjProb α s)

lemma avgQMCS_def (s : Bool) (α β ν₁ ν₂ δ θ : ℝ) :
    avgQMCS s α β ν₁ ν₂ δ θ =
      2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) / (2 * csProjProb α s) := by rfl

/-- First cumulant of thermal-bath heat `⟨⟨Q_T⟩⟩^±` (Eq. 744 `QTAL`). -/
def avgQTCS (s : Bool) (α β ν₁ δ ζ θ : ℝ) : ℝ :=
  -2 * (θ + ζ - 2 * θ * ζ + δ * (1 - 2 * ζ) * (1 - 2 * θ)) * ν₁ * Real.tanh (β * ν₁) /
      (2 * csProjProb α s) -
    (if s then 1 else -1) *
      (2 * Real.sqrt (α * (1 - α)) * (ζ + δ - 2 * δ * ζ) * ν₁ * Real.tanh (β * ν₁)) /
      (2 * csProjProb α s)

lemma avgQTCS_def (s : Bool) (α β ν₁ δ ζ θ : ℝ) :
    avgQTCS s α β ν₁ δ ζ θ =
      -2 * (θ + ζ - 2 * θ * ζ + δ * (1 - 2 * ζ) * (1 - 2 * θ)) * ν₁ * Real.tanh (β * ν₁) /
          (2 * csProjProb α s) -
        (if s then 1 else -1) *
          (2 * Real.sqrt (α * (1 - α)) * (ζ + δ - 2 * δ * ζ) * ν₁ * Real.tanh (β * ν₁)) /
          (2 * csProjProb α s) := by rfl

/-- Grouped expression of `⟨⟨Q_T⟩⟩^±` matching Eq. (781). -/
theorem avgQTCS_eq_grouped (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ δ ζ θ : ℝ) :
    avgQTCS s α β ν₁ δ ζ θ =
      -2 * (θ + (1 - 2 * θ + (if s then 1 else -1) * Real.sqrt (α * (1 - α))) *
        (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁) / (2 * csProjProb α s) := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgQTCS_def]; field_simp [hp]; ring

/-- First cumulant of extracted work `⟨⟨W⟩⟩_F^±` (Eq. 748). -/
def avgWCS (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  avgQMCS s α β ν₁ ν₂ δ θ + avgQTCS s α β ν₁ δ ζ θ

lemma avgWCS_def (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ) :
    avgWCS s α β ν₁ ν₂ δ ζ θ = avgQMCS s α β ν₁ ν₂ δ θ + avgQTCS s α β ν₁ δ ζ θ := by rfl

theorem avgWCS_eq_affine (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgWCS s α β ν₁ ν₂ δ ζ θ =
      (avgW β ν₁ ν₂ δ ζ θ -
        (if s then 1 else -1) * Real.sqrt (α * (1 - α)) *
          (2 * (δ + ζ - 2 * δ * ζ) * ν₁ * Real.tanh (β * ν₁))) / (2 * csProjProb α s) := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgWCS_def, avgQMCS_def, avgQTCS_def, avgW_def]; field_simp [hp]; ring

/-- First Law in CS: `⟨⟨Q_M⟩⟩_F^± + ⟨⟨Q_T⟩⟩^± = ⟨⟨W⟩⟩_F^±`. -/
theorem avgQMCS_add_avgQTCS_eq_avgWCS (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQMCS s α β ν₁ ν₂ δ θ + avgQTCS s α β ν₁ δ ζ θ = avgWCS s α β ν₁ ν₂ δ ζ θ := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgQMCS_def, avgQTCS_def, avgWCS_eq_affine s α hα0 hα1, avgW_def]; field_simp [hp]; ring

/-- Backward correspondence: `⟨⟨Q_T⟩⟩^±` is symmetric under `δ ↔ ζ` (line 755). -/
theorem avgQTCS_swap (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ δ ζ θ : ℝ) :
    avgQTCS s α β ν₁ ζ δ θ = avgQTCS s α β ν₁ δ ζ θ := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgQTCS_def, avgQTCS_def]; field_simp [hp]; ring

theorem avgQMCS_eq_div (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ θ : ℝ) :
    avgQMCS s α β ν₁ ν₂ δ θ = avgQM β ν₁ ν₂ δ θ / (2 * csProjProb α s) := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgQMCS_def, avgQM_def, div_eq_div_iff hp hp]

private lemma gibbsPop_zero_eq_tanh_cs (β ν₁ : ℝ) :
    gibbsPop β ν₁ 0 = (1 - Real.tanh (β * ν₁)) / 2 := by
  linarith [gibbsPop_zero_add_one β ν₁, gibbsPop_one_sub_zero β ν₁]

private lemma gibbsPop_one_eq_tanh_cs (β ν₁ : ℝ) :
    gibbsPop β ν₁ 1 = (1 + Real.tanh (β * ν₁)) / 2 := by
  linarith [gibbsPop_zero_add_one β ν₁, gibbsPop_one_sub_zero β ν₁]

/-- First cumulant of `Q_M` under `csPathMeasure` equals `avgQMCS`. -/
theorem cumulant_csPathHeatM_one (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathHeatM ν₂) 1
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      avgQMCS s α β ν₁ ν₂ δ θ := by
  rw [ProbabilityTheory.cumulant_one_eq_moment
    (zero_mem_interior_integrableExpSet_csPathMeasure ..), ProbabilityTheory.moment_def]
  simp only [pow_one, integral_csPathMeasure, Fintype.sum_prod_type, Fin.sum_univ_two,
    csPathProb_def, pathProb_def, pathHeatM_def, levelSign_zero, levelSign_one, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh_cs, gibbsPop_one_eq_tanh_cs, avgQMCS_def]
  ring

/-- First cumulant of `Q_T = W - Q_M` under `csPathMeasure` equals `avgQTCS`. -/
theorem cumulant_csPathHeatT_one (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (fun ω ↦ pathWork ν₁ ν₂ ω - pathHeatM ν₂ ω) 1
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      avgQTCS s α β ν₁ δ ζ θ := by
  rw [ProbabilityTheory.cumulant_one_eq_moment
    (zero_mem_interior_integrableExpSet_csPathMeasure ..), ProbabilityTheory.moment_def]
  simp only [pow_one, integral_csPathMeasure, Fintype.sum_prod_type, Fin.sum_univ_two,
    csPathProb_def, pathProb_def, pathWork_def, pathHeatM_def, levelSign_zero, levelSign_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh_cs, gibbsPop_one_eq_tanh_cs,
    avgQTCS_def]
  ring

/-- First cumulant of `W` under `csPathMeasure` equals `avgWCS`. -/
theorem cumulant_csPathWork_one (s : Bool) (α β ν₁ ν₂ δ ζ θ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ProbabilityTheory.cumulant (pathWork ν₁ ν₂) 1
        (csPathMeasure s α β ν₁ δ ζ θ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hα0 hα1) =
      avgWCS s α β ν₁ ν₂ δ ζ θ := by
  rw [ProbabilityTheory.cumulant_one_eq_moment
    (zero_mem_interior_integrableExpSet_csPathMeasure ..), ProbabilityTheory.moment_def]
  simp only [pow_one, integral_csPathMeasure, Fintype.sum_prod_type, Fin.sum_univ_two,
    csPathProb_def, pathProb_def, pathWork_def, levelSign_zero, levelSign_one, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, gibbsPop_zero_eq_tanh_cs, gibbsPop_one_eq_tanh_cs, avgWCS_def,
    avgQMCS_def, avgQTCS_def]
  ring

theorem cs_neg_beta_flip (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgQMCS s α (-β) ν₁ ν₂ δ θ = -avgQMCS s α β ν₁ ν₂ δ θ ∧
      avgQTCS s α (-β) ν₁ δ ζ θ = -avgQTCS s α β ν₁ δ ζ θ ∧
      avgWCS s α (-β) ν₁ ν₂ δ ζ θ = -avgWCS s α β ν₁ ν₂ δ ζ θ := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgWCS_def, avgWCS_def, avgQMCS_def, avgQMCS_def, avgQTCS_def, avgQTCS_def,
    neg_mul, tanh_neg_eq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hp] <;> ring

/-! ### CS efficiency, Eq. (759) erratum and repair, enhancement, and `avgQTCS ≤ 0` -/

/-- Repaired symmetric Otto efficiency `⟨η⟩^±` in a coherent superposition (Eq. 759 repaired,
with `2 * δ * (1 - δ)` in place of `2 * δ * (1 - 2 * δ)`). -/
def symEtaCS (s : Bool) (α ν₁ ν₂ δ θ : ℝ) : ℝ :=
  symEta ν₁ ν₂ δ θ -
    (if s then 1 else -1) * (ν₁ / ν₂) *
      (Real.sqrt (α * (1 - α)) * (2 * δ * (1 - δ)) / ((1 - 2 * δ) * θ))

lemma symEtaCS_def (s : Bool) (α ν₁ ν₂ δ θ : ℝ) :
    symEtaCS s α ν₁ ν₂ δ θ =
      symEta ν₁ ν₂ δ θ -
        (if s then 1 else -1) * (ν₁ / ν₂) *
          (Real.sqrt (α * (1 - α)) * (2 * δ * (1 - δ)) / ((1 - 2 * δ) * θ)) := by rfl

/-- Asymmetric combined Otto efficiency `⟨η⟩^±` in a coherent superposition (Eq. 763 `asyeta`). -/
def asyEtaCS (s : Bool) (α ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  asyEta ν₁ ν₂ δ ζ θ -
    (if s then 1 else -1) * (ν₁ / ν₂) *
      (Real.sqrt (α * (1 - α)) * (δ + ζ - 2 * δ * ζ) / ((1 - δ - ζ) * θ))

lemma asyEtaCS_def (s : Bool) (α ν₁ ν₂ δ ζ θ : ℝ) :
    asyEtaCS s α ν₁ ν₂ δ ζ θ =
      asyEta ν₁ ν₂ δ ζ θ -
        (if s then 1 else -1) * (ν₁ / ν₂) *
          (Real.sqrt (α * (1 - α)) * (δ + ζ - 2 * δ * ζ) / ((1 - δ - ζ) * θ)) := by rfl

theorem asyEtaCS_diag_eq_symEtaCS (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ν₁ ν₂ δ θ : ℝ) :
    asyEtaCS s α ν₁ ν₂ δ δ θ = symEtaCS s α ν₁ ν₂ δ θ := by
  rw [asyEtaCS_def, symEtaCS_def, asyEta_def, symEta_def]
  conv_lhs => rw [Real.sqrt_mul hα0]
  conv_rhs => rw [Real.sqrt_mul' _ (sub_nonneg.mpr hα1)]
  ring

/-- Repaired symmetric efficiency identity (Eq. 759): `⟨⟨W⟩⟩_F^± / ⟨⟨Q_M⟩⟩_F^± = symEtaCS`. -/
theorem symEtaCS_eq_repaired {s : Bool} {α β ν₁ ν₂ δ θ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQM : avgQMCS s α β ν₁ ν₂ δ θ ≠ 0) :
    avgWCS s α β ν₁ ν₂ δ δ θ / avgQMCS s α β ν₁ ν₂ δ θ = symEtaCS s α ν₁ ν₂ δ θ := by
  rw [avgQMCS_def] at hQM
  have h12δ : 1 - 2 * δ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hθ : θ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM (by simp [h])
  have ht : Real.tanh (β * ν₁) ≠ 0 := fun h ↦ hQM (by simp [h])
  have hp : csProjProb α s ≠ 0 := (csProjProb_pos α hα0 hα1 s).ne'
  rw [avgWCS_def, avgQMCS_def, avgQTCS_def, symEtaCS_def, symEta_def]
  field_simp [hp, h12δ, hθ, hν₂, ht]; ring

/-- Counterexample refuting the literal Eq. (759) (`symeta`) numerator `2 * δ * (1 - 2 * δ)` in
the strict heat-engine regime (`α = 1/2, β = 1, ν₁ = 1, ν₂ = 3, δ = 1/4, θ = 1/2`). -/
theorem erratum_eq759_counterexample :
    ∃ s : Bool, ∃ α β ν₁ ν₂ δ θ : ℝ,
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      0 < avgQMCS s α β ν₁ ν₂ δ θ ∧ avgQTCS s α β ν₁ δ δ θ < 0 ∧
      0 < avgWCS s α β ν₁ ν₂ δ δ θ ∧
      avgWCS s α β ν₁ ν₂ δ δ θ / avgQMCS s α β ν₁ ν₂ δ θ ≠
        symEta ν₁ ν₂ δ θ - (if s then 1 else -1) * (ν₁ / ν₂) *
          (Real.sqrt (α * (1 - α)) * (2 * δ * (1 - 2 * δ)) / ((1 - 2 * δ) * θ)) := by
  have ht : 0 < Real.tanh (1 * 1 : ℝ) := tanh_pos_of_pos (by norm_num)
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : 0 < 2 * csProjProb (1 / 2) false := by
    linarith [csProjProb_pos (1 / 2) (by norm_num) (by norm_num) false]
  refine ⟨false, 1 / 2, 1, 1, 3, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [avgQMCS_def, show 2 * (1 - 2 * (1 / 4 : ℝ)) * (1 / 2) * 3 * Real.tanh (1 * 1) =
        (3 / 2 : ℝ) * Real.tanh (1 * 1) by ring]; positivity
  · rw [avgQTCS_eq_grouped false (1 / 2) (by norm_num) (by norm_num)]
    simp only [Bool.false_eq_true, ↓reduceIte, hsq]
    rw [show -2 * ((1 / 2 : ℝ) + (1 - 2 * (1 / 2) + -1 * (1 / 2)) *
        (1 / 4 + 1 / 4 - 2 * (1 / 4) * (1 / 4))) * 1 * Real.tanh (1 * 1) =
        (-5 / 8 : ℝ) * Real.tanh (1 * 1) by ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ht) hp
  · rw [avgWCS_def, avgQMCS_def, avgQTCS_eq_grouped false (1 / 2) (by norm_num) (by norm_num)]
    simp only [Bool.false_eq_true, ↓reduceIte, hsq]
    rw [← add_div, show 2 * (1 - 2 * (1 / 4 : ℝ)) * (1 / 2) * 3 * Real.tanh (1 * 1) +
        -2 * ((1 / 2 : ℝ) + (1 - 2 * (1 / 2) + -1 * (1 / 2)) *
          (1 / 4 + 1 / 4 - 2 * (1 / 4) * (1 / 4))) * 1 * Real.tanh (1 * 1) =
        (7 / 8 : ℝ) * Real.tanh (1 * 1) by ring]; positivity
  · have hQM_ne : avgQMCS false (1 / 2) 1 1 3 (1 / 4) (1 / 2) ≠ 0 := by
      rw [avgQMCS_def, show 2 * (1 - 2 * (1 / 4 : ℝ)) * (1 / 2) * 3 * Real.tanh (1 * 1) =
          (3 / 2 : ℝ) * Real.tanh (1 * 1) by ring]
      exact div_ne_zero (by positivity) hp.ne'
    rw [symEtaCS_eq_repaired (by norm_num) (by norm_num) hQM_ne, symEtaCS_def, symEta_def]
    simp only [Bool.false_eq_true, ↓reduceIte, hsq]; norm_num

/-- Asymmetric combined efficiency identity in CS (Eq. 763 `asyeta`). -/
theorem asyEtaCS_eq {s : Bool} {α β ν₁ ν₂ δ ζ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQM : avgQMCS s α β ν₁ ν₂ δ θ + avgQMCS s α β ν₁ ν₂ ζ θ ≠ 0) :
    (avgWCS s α β ν₁ ν₂ δ ζ θ + avgWCS s α β ν₁ ν₂ ζ δ θ) /
        (avgQMCS s α β ν₁ ν₂ δ θ + avgQMCS s α β ν₁ ν₂ ζ θ) =
      asyEtaCS s α ν₁ ν₂ δ ζ θ := by
  have hQM' := hQM
  rw [avgQMCS_def, avgQMCS_def] at hQM'
  have hsum : 2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) / (2 * csProjProb α s) +
      2 * (1 - 2 * ζ) * θ * ν₂ * Real.tanh (β * ν₁) / (2 * csProjProb α s) =
      4 * (1 - δ - ζ) * θ * ν₂ * Real.tanh (β * ν₁) / (2 * csProjProb α s) := by ring
  rw [hsum] at hQM'
  have hu : 1 - δ - ζ ≠ 0 := fun h ↦ hQM' (by simp [h])
  have hθ : θ ≠ 0 := fun h ↦ hQM' (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM' (by simp [h])
  have hp : csProjProb α s ≠ 0 := (csProjProb_pos α hα0 hα1 s).ne'
  rw [div_eq_iff hQM, avgWCS_def, avgWCS_def, avgQMCS_def, avgQMCS_def, avgQTCS_def, avgQTCS_def,
    asyEtaCS_def, asyEta_def]
  field_simp [hp, hu, hθ, hν₂]; ring

/-- `|-⟩_c` Fourier projection enhances symmetric efficiency (`symEtaCS false ≥ symEta`). -/
theorem symEtaCS_false_ge {α ν₁ ν₂ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hθ : 0 < θ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    symEta ν₁ ν₂ δ θ ≤ symEtaCS false α ν₁ ν₂ δ θ := by
  rw [symEtaCS_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hcorr : 0 ≤ (ν₁ / ν₂) * (Real.sqrt (α * (1 - α)) * (2 * δ * (1 - δ)) /
      ((1 - 2 * δ) * θ)) :=
    mul_nonneg (div_nonneg hν₁ hν₂.le) (div_nonneg (mul_nonneg
      (sqrt_mul_one_sub_nonneg_le_half hα0 hα1).1 (mul_nonneg (by positivity) (by linarith)))
      (mul_pos (by linarith) hθ).le)
  linarith

/-- `|+⟩_c` Fourier projection degrades symmetric efficiency (`symEtaCS true ≤ symEta`). -/
theorem symEtaCS_true_le {α ν₁ ν₂ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hθ : 0 < θ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    symEtaCS true α ν₁ ν₂ δ θ ≤ symEta ν₁ ν₂ δ θ := by
  rw [symEtaCS_def]; simp only [↓reduceIte, one_mul, sub_le_self_iff]
  exact mul_nonneg (div_nonneg hν₁ hν₂.le) (div_nonneg (mul_nonneg
    (sqrt_mul_one_sub_nonneg_le_half hα0 hα1).1 (mul_nonneg (by positivity) (by linarith)))
    (mul_pos (by linarith) hθ).le)

/-- `|-⟩_c` enhances and `|+⟩_c` degrades asymmetric combined efficiency `asyEtaCS`. -/
theorem asyEtaCS_compare {α ν₁ ν₂ δ ζ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1) (hθ : 0 < θ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    asyEtaCS true α ν₁ ν₂ δ ζ θ ≤ asyEta ν₁ ν₂ δ ζ θ ∧
      asyEta ν₁ ν₂ δ ζ θ ≤ asyEtaCS false α ν₁ ν₂ δ ζ θ := by
  have hu := (one_sub_two_mul_bounds_cs hδ0 (by linarith) hζ0 (by linarith)).1
  have hcorr : 0 ≤ (ν₁ / ν₂) * (Real.sqrt (α * (1 - α)) * (δ + ζ - 2 * δ * ζ) /
      ((1 - δ - ζ) * θ)) :=
    mul_nonneg (div_nonneg hν₁ hν₂.le) (div_nonneg (mul_nonneg
      (sqrt_mul_one_sub_nonneg_le_half hα0 hα1).1 hu) (mul_pos (by linarith) hθ).le)
  rw [asyEtaCS_def, asyEtaCS_def]; constructor <;> simp <;> linarith

/-- Channel heat `avgQMCS` is enhanced by `|-⟩_c` and reduced by `|+⟩_c` when `avgQM ≥ 0`. -/
theorem avgQMCS_compare {α β ν₁ ν₂ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQM : 0 ≤ avgQM β ν₁ ν₂ δ θ) :
    avgQMCS true α β ν₁ ν₂ δ θ ≤ avgQM β ν₁ ν₂ δ θ ∧
      avgQM β ν₁ ν₂ δ θ ≤ avgQMCS false α β ν₁ ν₂ δ θ := by
  rw [avgQMCS_eq_div _ α hα0 hα1, avgQMCS_eq_div _ α hα0 hα1]
  have hb := csProjProb_bounds α hα0 hα1
  exact ⟨div_le_self hQM (by linarith [hb.2.1]),
    (le_div_iff₀ (by linarith [hb.1.1])).mpr (by nlinarith [hb.1.2])⟩

private lemma avgWCS_sym_sub_avgW (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β ν₁ ν₂ δ θ : ℝ) :
    avgWCS s α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ =
      -(if s then 1 else -1) * Real.sqrt (α * (1 - α)) *
        (2 * θ * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁)) /
        (2 * csProjProb α s) := by
  rw [avgWCS_eq_affine s α hα0 hα1, avgW_def, csProjProb_def]
  have hp : 1 + (if s then 1 else -1) * Real.sqrt (α * (1 - α)) ≠ 0 := by
    have := csProjProb_pos α hα0 hα1 s; rw [csProjProb_def] at this; linarith
  field_simp [hp]; ring

/-- Symmetric work `avgWCS` is enhanced by `|-⟩_c` and reduced by `|+⟩_c` for `0 ≤ δ ≤ 1 / 2`
and `0 ≤ ν₁ ≤ ν₂`. The unguarded ordering asserted at line 802 holds only up to `δ = 1 / 2`,
where all three branches cross (`avgWCS_sym_at_half`), and reverses for `δ > 1 / 2`
(`avgWCS_sym_compare_above_half`, `avgWCS_sym_compare_counterexample`). -/
theorem avgWCS_sym_compare {α β ν₁ ν₂ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hθ0 : 0 ≤ θ) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    avgWCS true α β ν₁ ν₂ δ δ θ ≤ avgW β ν₁ ν₂ δ δ θ ∧
      avgW β ν₁ ν₂ δ δ θ ≤ avgWCS false α β ν₁ ν₂ δ δ θ := by
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have hgap : 0 ≤ ν₂ - (1 - 2 * δ) * ν₁ := by nlinarith
  have h12δ : 0 ≤ 1 - 2 * δ := by linarith
  have hpos_fac : 0 ≤ 2 * θ * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) := by
    positivity
  have hrt : 0 ≤ Real.sqrt (α * (1 - α)) := (sqrt_mul_one_sub_nonneg_le_half hα0 hα1).1
  constructor
  · have hle : avgWCS true α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ ≤ 0 := by
      rw [avgWCS_sym_sub_avgW true α hα0 hα1]; simp only [↓reduceIte]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hrt hpos_fac])
        (by linarith [csProjProb_pos α hα0 hα1 true])
    linarith
  · have hge : 0 ≤ avgWCS false α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ := by
      rw [avgWCS_sym_sub_avgW false α hα0 hα1]; simp only [Bool.false_eq_true, ↓reduceIte, neg_neg,
        one_mul]
      exact div_nonneg (mul_nonneg hrt hpos_fac) (by linarith [csProjProb_pos α hα0 hα1 false])
    linarith

/-- Crossing at `δ = 1 / 2`: all three symmetric work branches (`|-⟩_c`, `|+⟩_c`, and `α = 0`
via `avgW`) coincide at `-ν₁ * Real.tanh (β * ν₁)`, independently of `s, α, θ, ν₂`. -/
theorem avgWCS_sym_at_half (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ θ : ℝ) :
    avgWCS s α β ν₁ ν₂ (1 / 2) (1 / 2) θ = -ν₁ * Real.tanh (β * ν₁) := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  have hsub := avgWCS_sym_sub_avgW s α hα0 hα1 β ν₁ ν₂ (1 / 2) θ
  rw [avgW_def] at hsub
  have h0 : -(if s then 1 else -1) * Real.sqrt (α * (1 - α)) *
      (2 * θ * (1 - 2 * (1 / 2)) * (ν₂ - (1 - 2 * (1 / 2)) * ν₁) * Real.tanh (β * ν₁)) /
      (2 * csProjProb α s) = 0 := by field_simp [hp]; ring
  have hw : 2 * ((1 - 2 * (1 / 2)) * θ * ν₂ -
      (θ + (1 - 2 * θ) * (1 / 2 + 1 / 2 - 2 * (1 / 2) * (1 / 2))) * ν₁) *
      Real.tanh (β * ν₁) = -ν₁ * Real.tanh (β * ν₁) := by ring
  linarith

/-- Reversal above `δ = 1 / 2` (covering the physical regime `1 / 2 < δ ≤ 1`): when
`0 ≤ θ, β, ν₁, ν₂`, `|+⟩_c` outperforms `avgW`, which outperforms `|-⟩_c`. -/
theorem avgWCS_sym_compare_above_half {α β ν₁ ν₂ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : 1 / 2 < δ) (hθ0 : 0 ≤ θ) (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) :
    avgWCS false α β ν₁ ν₂ δ δ θ ≤ avgW β ν₁ ν₂ δ δ θ ∧
      avgW β ν₁ ν₂ δ δ θ ≤ avgWCS true α β ν₁ ν₂ δ δ θ := by
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have h2δ1 : 0 < 2 * δ - 1 := by linarith
  have hgap : 0 ≤ ν₂ - (1 - 2 * δ) * ν₁ := by nlinarith
  have hneg : 2 * θ * (1 - 2 * δ) * (ν₂ - (1 - 2 * δ) * ν₁) * Real.tanh (β * ν₁) ≤ 0 := by
    nlinarith [mul_nonneg (mul_nonneg hθ0 hgap) ht]
  have hrt : 0 ≤ Real.sqrt (α * (1 - α)) := (sqrt_mul_one_sub_nonneg_le_half hα0 hα1).1
  constructor
  · have hle : avgWCS false α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ ≤ 0 := by
      rw [avgWCS_sym_sub_avgW false α hα0 hα1]; simp only [Bool.false_eq_true, ↓reduceIte, neg_neg,
        one_mul]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hrt hneg)
        (by linarith [csProjProb_pos α hα0 hα1 false])
    linarith
  · have hge : 0 ≤ avgWCS true α β ν₁ ν₂ δ δ θ - avgW β ν₁ ν₂ δ δ θ := by
      rw [avgWCS_sym_sub_avgW true α hα0 hα1]; simp only [↓reduceIte]
      exact div_nonneg (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hrt hneg])
        (by linarith [csProjProb_pos α hα0 hα1 true])
    linarith

/-- Witness in the physical regime (`α = 1 / 2, β = 1, ν₁ = 1, ν₂ = 2, δ = 3 / 4, θ = 1 / 2`)
exhibiting strict reversal `avgWCS false < avgW < avgWCS true`, refuting the unguarded global
ordering claim at line 802. -/
theorem avgWCS_sym_compare_counterexample :
    ∃ α β ν₁ ν₂ δ θ : ℝ,
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ 1 / 2 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      avgWCS false α β ν₁ ν₂ δ δ θ < avgW β ν₁ ν₂ δ δ θ ∧
      avgW β ν₁ ν₂ δ δ θ < avgWCS true α β ν₁ ν₂ δ δ θ := by
  have ht : 0 < Real.tanh (1 : ℝ) := tanh_pos_of_pos (by norm_num)
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨1 / 2, 1, 1, 2, 3 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hsub := avgWCS_sym_sub_avgW false (1 / 2) (by norm_num) (by norm_num) 1 1 2 (3 / 4) (1 / 2)
    rw [csProjProb_def] at hsub; simp only [Bool.false_eq_true, ↓reduceIte, hsq] at hsub
    ring_nf at hsub; linarith
  · have hsub := avgWCS_sym_sub_avgW true (1 / 2) (by norm_num) (by norm_num) 1 1 2 (3 / 4) (1 / 2)
    rw [csProjProb_def] at hsub; simp only [↓reduceIte, hsq] at hsub
    ring_nf at hsub; linarith

/-- Symmetric positive-work frequency threshold in CS (Eq. 773). -/
theorem avgWCS_sym_pos_iff {s : Bool} {α β ν₁ ν₂ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : δ < 1 / 2) (hθ : 0 < θ) (hβ : 0 < β) (hν₁ : 0 < ν₁) :
    0 < avgWCS s α β ν₁ ν₂ δ δ θ ↔
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (θ * (1 - 2 * δ)) +
        (if s then 1 else -1) * (2 * δ * (1 - δ) * Real.sqrt (α * (1 - α))) /
          (θ * (1 - 2 * δ))) * ν₁ < ν₂ := by
  have ht : 0 < Real.tanh (β * ν₁) := tanh_pos_of_pos (mul_pos hβ hν₁)
  have hp : 0 < csProjProb α s := csProjProb_pos α hα0 hα1 s
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hden : 0 < θ * (1 - 2 * δ) := mul_pos hθ h12δ
  have hfac : 0 < 2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁) / (2 * csProjProb α s) := by
    positivity
  have hid : avgWCS s α β ν₁ ν₂ δ δ θ =
      (ν₂ - ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (θ * (1 - 2 * δ)) +
        (if s then 1 else -1) * (2 * δ * (1 - δ) * Real.sqrt (α * (1 - α))) /
          (θ * (1 - 2 * δ))) * ν₁) *
        (2 * (θ * (1 - 2 * δ)) * Real.tanh (β * ν₁) / (2 * csProjProb α s)) := by
    rw [avgWCS_def, avgQMCS_def, avgQTCS_def]; field_simp [hp.ne', hθ.ne', h12δ.ne']; ring
  rw [hid, mul_pos_iff_of_pos_right hfac, sub_pos]

/-- `|-⟩_c` lowers and `|+⟩_c` raises the positive-work frequency threshold (line 775). -/
theorem symThresholdCS_compare {α ν₁ δ θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hθ : 0 < θ) (hν₁ : 0 ≤ ν₁) :
    ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (θ * (1 - 2 * δ)) -
        (2 * δ * (1 - δ) * Real.sqrt (α * (1 - α))) / (θ * (1 - 2 * δ))) * ν₁ ≤
      ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ ∧
    ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ))) * ν₁ ≤
      ((θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (θ * (1 - 2 * δ)) +
        (2 * δ * (1 - δ) * Real.sqrt (α * (1 - α))) / (θ * (1 - 2 * δ))) * ν₁ := by
  have h1δ : 0 ≤ 1 - δ := by linarith
  have hrt : 0 ≤ Real.sqrt (α * (1 - α)) := (sqrt_mul_one_sub_nonneg_le_half hα0 hα1).1
  have hcorr : 0 ≤ 2 * δ * (1 - δ) * Real.sqrt (α * (1 - α)) / (θ * (1 - 2 * δ)) :=
    div_nonneg (mul_nonneg (by positivity) hrt) (mul_pos hθ (by linarith)).le
  rw [show (θ + 2 * δ * (1 - δ) * (1 - 2 * θ)) / (θ * (1 - 2 * δ)) =
      (θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / (θ * (1 - 2 * δ)) by ring]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hν₁,
    mul_le_mul_of_nonneg_right (by linarith) hν₁⟩

/-- Adiabatic limit (`δ = 0, ζ = 0`): coherence scales `Q_M`, `Q_T`, `W` identically, leaving
efficiency equal to `1 - ν₁ / ν₂` (lines 768–769). -/
theorem adiabatic_cs_eq (s : Bool) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (β ν₁ ν₂ θ : ℝ) :
    avgQMCS s α β ν₁ ν₂ 0 θ =
        2 * θ * ν₂ * Real.tanh (β * ν₁) / (2 * csProjProb α s) ∧
      avgQTCS s α β ν₁ 0 0 θ =
        -2 * θ * ν₁ * Real.tanh (β * ν₁) / (2 * csProjProb α s) ∧
      avgWCS s α β ν₁ ν₂ 0 0 θ =
        2 * θ * (ν₂ - ν₁) * Real.tanh (β * ν₁) / (2 * csProjProb α s) := by
  have hp : 2 * csProjProb α s ≠ 0 := by linarith [csProjProb_pos α hα0 hα1 s]
  rw [avgWCS_def, avgQMCS_def, avgQTCS_def]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hp] <;> ring

theorem effCS_adiabatic_eq_otto {s : Bool} {α β ν₁ ν₂ θ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQM : avgQMCS s α β ν₁ ν₂ 0 θ ≠ 0) :
    avgWCS s α β ν₁ ν₂ 0 0 θ / avgQMCS s α β ν₁ ν₂ 0 θ = 1 - ν₁ / ν₂ := by
  rw [symEtaCS_eq_repaired hα0 hα1 hQM, symEtaCS_def, symEta_def]
  rw [avgQMCS_def] at hQM
  have hθ : θ ≠ 0 := fun h ↦ hQM (by simp [h])
  have hν₂ : ν₂ ≠ 0 := fun h ↦ hQM (by simp [h])
  field_simp [hθ, hν₂]; ring

/-- Symmetric CS efficiency remains bounded by Otto efficiency `1 - ν₁ / ν₂` for `0 ≤ δ < 1 / 2`,
`0 < θ ≤ 1 / 2`, and `0 ≤ α ≤ 1`. -/
theorem symEtaCS_le_otto {s : Bool} {α ν₁ ν₂ δ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    symEtaCS s α ν₁ ν₂ δ θ ≤ 1 - ν₁ / ν₂ := by
  have hden : 0 < (1 - 2 * δ) * θ := mul_pos (by linarith) hθ0
  have h1δ : 0 ≤ 1 - δ := by linarith
  have ⟨h0, hle⟩ := sqrt_mul_one_sub_nonneg_le_half hα0 hα1
  let r : ℝ := (if s then 1 else -1) * Real.sqrt (α * (1 - α))
  have hr : 0 ≤ 1 - θ + r := by dsimp [r]; cases s <;> simp <;> linarith
  have hcomb : 1 ≤ (θ + (1 - 2 * θ + r) * (2 * δ * (1 - δ))) / ((1 - 2 * δ) * θ) := by
    rw [le_div_iff₀ hden, one_mul, ← sub_nonneg,
      show θ + (1 - 2 * θ + r) * (2 * δ * (1 - δ)) - (1 - 2 * δ) * θ =
        2 * δ * (δ * θ + (1 - δ) * (1 - θ + r)) by ring]; positivity
  rw [show symEtaCS s α ν₁ ν₂ δ θ =
      1 - (ν₁ / ν₂) * ((θ + (1 - 2 * θ + r) * (2 * δ * (1 - δ))) / ((1 - 2 * δ) * θ)) by
    rw [symEtaCS_def, symEta_def]; dsimp [r]; ring]
  have hν : 0 ≤ ν₁ / ν₂ := div_nonneg hν₁ hν₂.le; nlinarith

/-- Asymmetric combined CS efficiency remains bounded by Otto efficiency `1 - ν₁ / ν₂` for
`0 ≤ δ, ζ`, `δ + ζ < 1`, `0 < θ ≤ 1 / 2`, and `0 ≤ α ≤ 1`. -/
theorem asyEtaCS_le_otto {s : Bool} {α ν₁ ν₂ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hζ0 : 0 ≤ ζ) (hδζ : δ + ζ < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 < ν₂) :
    asyEtaCS s α ν₁ ν₂ δ ζ θ ≤ 1 - ν₁ / ν₂ := by
  have hden : 0 < (1 - δ - ζ) * θ := mul_pos (by linarith) hθ0
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h1ζ : 0 ≤ 1 - ζ := by linarith
  have ⟨h0, hle⟩ := sqrt_mul_one_sub_nonneg_le_half hα0 hα1
  let r : ℝ := (if s then 1 else -1) * Real.sqrt (α * (1 - α))
  have hr : 0 ≤ 1 - θ + r := by dsimp [r]; cases s <;> simp <;> linarith
  have hcomb : 1 ≤ (θ + (1 - 2 * θ + r) * (δ + ζ - 2 * δ * ζ)) / ((1 - δ - ζ) * θ) := by
    rw [le_div_iff₀ hden, one_mul, ← sub_nonneg,
      show θ + (1 - 2 * θ + r) * (δ + ζ - 2 * δ * ζ) - (1 - δ - ζ) * θ =
        2 * δ * ζ * θ + (1 - θ + r) * (δ * (1 - ζ) + ζ * (1 - δ)) by ring]; positivity
  rw [show asyEtaCS s α ν₁ ν₂ δ ζ θ =
      1 - (ν₁ / ν₂) * ((θ + (1 - 2 * θ + r) * (δ + ζ - 2 * δ * ζ)) / ((1 - δ - ζ) * θ)) by
    rw [asyEtaCS_def, asyEta_def]; dsimp [r]; ring]
  have hν : 0 ≤ ν₁ / ν₂ := div_nonneg hν₁ hν₂.le; nlinarith

/-- Thermal-bath heat in CS remains non-positive for `β ≥ 0` (`avgQTCS ≤ 0`, Eqs. 781–793),
so no refrigerator operation is possible even with coherent superposition. -/
theorem avgQTCS_nonpos {s : Bool} {α β ν₁ δ ζ θ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) (hν₁ : 0 ≤ ν₁) :
    avgQTCS s α β ν₁ δ ζ θ ≤ 0 := by
  rw [avgQTCS_eq_grouped s α hα0 hα1]
  have ⟨hu0, hu1⟩ := one_sub_two_mul_bounds_cs hδ0 hδ1 hζ0 hζ1
  have ⟨h0, hle⟩ := sqrt_mul_one_sub_nonneg_le_half hα0 hα1
  let r : ℝ := (if s then 1 else -1) * Real.sqrt (α * (1 - α))
  have hr : 0 ≤ 1 - θ + r := by dsimp [r]; cases s <;> simp <;> linarith
  have hcoeff : 0 ≤ θ + (1 - 2 * θ + r) * (δ + ζ - 2 * δ * ζ) := by
    rw [show θ + (1 - 2 * θ + r) * (δ + ζ - 2 * δ * ζ) =
        (1 - (δ + ζ - 2 * δ * ζ)) * θ + (δ + ζ - 2 * δ * ζ) * (1 - θ + r) by ring]
    have : 0 ≤ 1 - (δ + ζ - 2 * δ * ζ) := sub_nonneg.mpr hu1
    positivity
  have ht : 0 ≤ Real.tanh (β * ν₁) := tanh_nonneg_of_nonneg (mul_nonneg hβ hν₁)
  have hp : 0 < 2 * csProjProb α s := by linarith [csProjProb_pos α hα0 hα1 s]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith [show 0 ≤ 2 * (θ + (1 - 2 * θ + r) * (δ + ζ - 2 * δ * ζ)) * ν₁ *
      Real.tanh (β * ν₁) by positivity]) hp.le

end Papers.arxiv_2305_10285
