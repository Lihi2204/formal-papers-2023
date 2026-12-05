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

public import Papers.arxiv_2312_07690.ClockSystem
public import Papers.arxiv_2312_07690.BlockEncoding
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Complexity Lower Bound for QLSP (Appendix A of arXiv:2312.07690)

End-to-end formalization of the `Ω(κ log(1 / ε))` quantum query complexity lower bound for the
quantum linear system problem (QLSP) proved in Appendix A (`app:lower`, L795–814) of Costa, An,
Babbush, and Berry, `arXiv:2312.07690`:

* **Unbounded-error quantum query lower bound for parity** (Farhi–Goldstone–Gutmann–Sipser 1998,
  Beals–Buhrman–Cleve–Mosca–de Wolf 2001): extending
  `Cslib.Quantum.measureProb_run_mem_lowDegree` and
  `Cslib.BitString.fourierCoeff_eq_zero_of_mem_lowDegree`, any `Q`-query quantum algorithm that
  distinguishes `Cslib.parity T x = true` from `false` with strictly positive bias requires
  `T ≤ 2 * Q`.
* **Single-query block encoding `hhlBlockEncoding`** (L809–812): constructs a unitary block
  encoding of `hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r` using an LCU preparation
  unitary `lcuRot r` and one controlled application of `-U(x)`.
* **1-query simulation in `Cslib.Quantum.run`** (`exists_phaseOracle_sim_of_hhlBlockEncoding`):
  simulates any `Q`-query block-encoding algorithm (`BlockEncodingQueryAlg`) with `Q` calls to
  `Cslib.Quantum.phaseOracle x`.
* **Headline `Ω(κ log(1 / ε))` lower bounds** (L813–814): `qlsp_query_lower_bound_general`,
  `qlsp_omega_kappa_log_inv_eps` (precision `ε ≤ 1/6` with `r = ε^{1/(2T)}`),
  `qlsp_query_lower_bound_literal_rpow` (literal `r = ε^{1/T}` at precision `ε / 4`), and the
  concrete non-degenerate witness `qlsp_lower_bound_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_2312_07690

open Matrix Finset Real
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Unbounded-Error Quantum Query Lower Bound for Parity -/

/-- **Unbounded-error quantum query lower bound for `PARITY_T`** (Farhi–Goldstone–Gutmann–Sipser
1998, Beals–Buhrman–Cleve–Mosca–de Wolf 2001; cited in Appendix A, L810): if a `Q`-query quantum
algorithm has strictly higher probability on `S_true` than `S_false` whenever `parity T x = true`,
and strictly higher probability on `S_false` than `S_true` whenever `parity T x = false`, then
`T ≤ 2 * Q`. -/
theorem card_le_two_mul_of_measureProb_bias_parity {T : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State T W →ₗᵢ[ℂ] Cslib.Quantum.State T W)
    (ψ₀ : Cslib.Quantum.State T W) (Q : ℕ)
    (S_true S_false : Finset (Fin T × Bool × W))
    (htrue : ∀ x, Cslib.parity T x = true →
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S_false <
        Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S_true)
    (hfalse : ∀ x, Cslib.parity T x = false →
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S_true <
        Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S_false) :
    T ≤ 2 * Q := by
  let g : (Fin T → Bool) → ℝ := fun x ↦
    Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S_true -
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S_false
  have hg_deg : g ∈ Cslib.BitString.lowDegree ℝ (Fin T) (2 * Q) :=
    Submodule.sub_mem _
      (Cslib.Quantum.measureProb_run_mem_lowDegree U ψ₀ Q S_true)
      (Cslib.Quantum.measureProb_run_mem_lowDegree U ψ₀ Q S_false)
  have hterm_neg : ∀ x : Fin T → Bool, g x * Cslib.BitString.chi ℝ Finset.univ x < 0 := by
    intro x
    rw [Cslib.BitString.chi_eq_signVal_parityOn]
    change g x * Cslib.BitString.signVal (Cslib.parity T x) < 0
    cases hp : Cslib.parity T x
    · have hg_lt : g x < 0 := sub_neg.mpr (hfalse x hp)
      simp only [Cslib.BitString.signVal, Bool.false_eq_true, ↓reduceIte, mul_one]
      exact hg_lt
    · have hg_gt : 0 < g x := sub_pos.mpr (htrue x hp)
      simp only [Cslib.BitString.signVal, ↓reduceIte, mul_neg_one, neg_lt_zero]
      exact hg_gt
  have hsum_neg : ∑ x : Fin T → Bool, g x * Cslib.BitString.chi ℝ Finset.univ x < 0 := by
    calc
      ∑ x : Fin T → Bool, g x * Cslib.BitString.chi ℝ Finset.univ x
        < ∑ _x : Fin T → Bool, (0 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ ↦ hterm_neg x)
      _ = 0 := Finset.sum_const_zero
  have hf_ne : Cslib.BitString.fourierCoeff g Finset.univ ≠ 0 := by
    rw [Cslib.BitString.fourierCoeff_eq_sum]
    exact div_ne_zero hsum_neg.ne (by positivity)
  by_contra hlt
  push Not at hlt
  have hcard : 2 * Q < #(Finset.univ : Finset (Fin T)) := by
    simpa [Finset.card_univ, Fintype.card_fin] using hlt
  exact hf_ne (Cslib.BitString.fourierCoeff_eq_zero_of_mem_lowDegree hg_deg hcard)

/-- Standard `1/2`-threshold unbounded-error quantum query lower bound for `PARITY_T`:
if `‖ψ₀‖ = 1` and measuring `S` accepts with probability `> 1/2` on odd-parity inputs and
`< 1/2` on even-parity inputs, then `T ≤ 2 * Q`. -/
theorem card_le_two_mul_of_unboundedError_parity {T : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State T W →ₗᵢ[ℂ] Cslib.Quantum.State T W)
    {ψ₀ : Cslib.Quantum.State T W} (hψ₀ : ‖ψ₀‖ = 1) (Q : ℕ)
    (S : Finset (Fin T × Bool × W))
    (htrue : ∀ x, Cslib.parity T x = true →
      (1 : ℝ) / 2 < Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S)
    (hfalse : ∀ x, Cslib.parity T x = false →
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x Q) S < (1 : ℝ) / 2) :
    T ≤ 2 * Q := by
  classical
  refine card_le_two_mul_of_measureProb_bias_parity U ψ₀ Q S Sᶜ ?_ ?_
  · intro x hx
    rw [Cslib.Quantum.measureProb_compl, Cslib.Quantum.norm_run, hψ₀]
    linarith [htrue x hx]
  · intro x hx
    rw [Cslib.Quantum.measureProb_compl, Cslib.Quantum.norm_run, hψ₀]
    linarith [hfalse x hx]

/-! ### Single-Query Block Encoding of `A_norm(x)` (Appendix A, L809–812) -/

/-- Parity-computing sequence of unitaries `u_j = X^{x_j}` on one qubit `Bool`. -/
noncomputable def parityUnitaries {T : ℕ} (x : Fin T → Bool) : Fin T → Matrix Bool Bool ℂ :=
  fun j ↦ if x j then Cslib.Quantum.pauliX else 1

/-- Each `parityUnitaries x j` is unitary. -/
theorem parityUnitaries_mem_unitaryGroup {T : ℕ} (x : Fin T → Bool) (j : Fin T) :
    parityUnitaries x j ∈ Matrix.unitaryGroup Bool ℂ := by
  unfold parityUnitaries
  split_ifs
  · exact Cslib.Quantum.pauliX_mem_unitaryGroup
  · exact one_mem _

/-- Applying `parityUnitaries x` in succession to `|0⟩` prepares `|parity T x⟩` (L809). -/
theorem prefixProd_parityUnitaries_mulVec_false {T : ℕ} (x : Fin T → Bool) :
    prefixProd (parityUnitaries x) T *ᵥ (Cslib.Quantum.ket false).ofLp =
      (Cslib.Quantum.ket (Cslib.parity T x)).ofLp := by
  have hgen : ∀ k ≤ T,
      prefixProd (parityUnitaries x) k *ᵥ (Cslib.Quantum.ket false).ofLp =
        (Cslib.Quantum.ket
          (Cslib.parityOn (Finset.univ.filter fun j : Fin T ↦ j.val < k) x)).ofLp := by
    intro k hk
    induction k with
    | zero =>
      have hempty : (Finset.univ.filter fun j : Fin T ↦ j.val < 0) = ∅ := by
        ext j; simp
      rw [hempty, Cslib.parityOn_empty, prefixProd_zero, Matrix.one_mulVec]
    | succ k ih =>
      have hklt : k < T := by omega
      rw [prefixProd_succ_of_lt _ hklt, ← Matrix.mulVec_mulVec, ih hklt.le]
      have hset : (Finset.univ.filter fun j : Fin T ↦ j.val < k + 1) =
          insert ⟨k, hklt⟩ (Finset.univ.filter fun j : Fin T ↦ j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hklt⟩ : Fin T) ∉ (Finset.univ.filter fun j : Fin T ↦ j.val < k) := by
        simp
      rw [hset, Cslib.parityOn_insert hnotmem]
      unfold parityUnitaries
      cases hxk : x ⟨k, hklt⟩
      · simp [Matrix.one_mulVec]
      · ext b
        simp only [↓reduceIte, Cslib.Quantum.pauliX_mulVec, Cslib.Quantum.ket_apply]
        cases b <;>
          cases Cslib.parityOn (Finset.univ.filter fun j : Fin T ↦ j.val < k) x <;> simp
  have hfull := hgen T le_rfl
  have huniv : (Finset.univ.filter fun j : Fin T ↦ j.val < T) = Finset.univ := by
    ext j; simp
  rw [huniv] at hfull
  exact hfull

/-- LCU preparation unitary `R_r = (1/√(1+r)) [[1, -√r], [√r, 1]]` for `r ≥ 0`. -/
noncomputable def lcuRot (r : ℝ) : Matrix Bool Bool ℂ :=
  (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) •
    Matrix.of fun a b ↦
      match a, b with
      | false, false => 1
      | false, true => -((Real.sqrt r : ℝ) : ℂ)
      | true, false => ((Real.sqrt r : ℝ) : ℂ)
      | true, true => 1

/-- `lcuRot r` is unitary for `r ≥ 0`. -/
theorem lcuRot_mem_unitaryGroup {r : ℝ} (hr0 : 0 ≤ r) :
    lcuRot r ∈ Matrix.unitaryGroup Bool ℂ := by
  have hpos : 0 < 1 + r := by linarith
  have hsq : ((Real.sqrt (1 + r))⁻¹ : ℝ) ^ 2 * (1 + r) = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hsq_c : (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) ^ 2 * (1 + (r : ℂ)) = 1 := by
    have hcast : ((((Real.sqrt (1 + r))⁻¹ : ℝ) ^ 2 * (1 + r) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) :=
      congrArg Complex.ofReal hsq
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
      using hcast
  have hsqr : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr0
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  simp only [lcuRot, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool, smul_eq_mul,
    RCLike.star_def]
  cases a <;> cases b
  · simp only [↓reduceIte, map_mul, Complex.conj_ofReal, map_neg, map_one]
    linear_combination hsq_c + (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) ^ 2 * hsqr
  · simp; ring
  · simp; ring
  · simp only [↓reduceIte, map_mul, Complex.conj_ofReal, map_one]
    linear_combination hsq_c + (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) ^ 2 * hsqr

/-- Controlled `-U(x)` select operator `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (-U(x))`. -/
noncomputable def selClockU {T : ℕ} (hT : 0 < T) (x : Fin T → Bool) :
    Matrix (Bool × Fin (3 * T) × Bool) (Bool × Fin (3 * T) × Bool) ℂ :=
  ketBraBit false false ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ) +
    ketBraBit true true ⊗ₖ (-(clockUnitary hT (parityUnitaries x)))

/-- 1-query unitary block encoding `U_A(x) = (R_r† ⊗ I) · selClockU(x) · (R_r ⊗ I)` of
`hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r` (Appendix A, L812). -/
noncomputable def hhlBlockEncoding {T : ℕ} (hT : 0 < T) (r : ℝ) (x : Fin T → Bool) :
    Matrix (Bool × Fin (3 * T) × Bool) (Bool × Fin (3 * T) × Bool) ℂ :=
  ((lcuRot r)ᴴ ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ)) *
    selClockU hT x *
    (lcuRot r ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ))

/-- `hhlBlockEncoding` is unitary for `r ≥ 0`. -/
theorem hhlBlockEncoding_mem_unitaryGroup {T : ℕ} (hT : 0 < T) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin T → Bool) :
    hhlBlockEncoding hT r x ∈ Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ := by
  have hR : lcuRot r ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ) ∈
      Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (lcuRot_mem_unitaryGroup hr0), Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hRstar : (lcuRot r)ᴴ ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ) ∈
      Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ := by
    rw [← Matrix.conjTranspose_one (n := Fin (3 * T) × Bool) (α := ℂ),
      ← Matrix.conjTranspose_kronecker]
    exact Unitary.star_mem hR
  have hU : clockUnitary hT (parityUnitaries x) ∈ Matrix.unitaryGroup (Fin (3 * T) × Bool) ℂ :=
    clockUnitary_mem_unitaryGroup hT (parityUnitaries_mem_unitaryGroup x)
  have hsel : selClockU hT x ∈ Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, selClockU]
    have hUU : clockUnitary hT (parityUnitaries x) * (clockUnitary hT (parityUnitaries x))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hU
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, ketBraBit_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_neg, add_mul, mul_add,
      ← Matrix.mul_kronecker_mul, ketBraBit_mul, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Matrix.zero_kronecker, add_zero, zero_add, Matrix.one_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, hUU, ← Matrix.add_kronecker,
      ketBraBit_add_compl, Matrix.one_kronecker_one]
  exact mul_mem (mul_mem hRstar hsel) hR

/-- **Exact block-encoding identity** (Appendix A, L812): projecting `hhlBlockEncoding hT r x`
onto ancilla `false` yields `hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r` exactly. -/
theorem blockProject_hhlBlockEncoding {T : ℕ} (hT : 0 < T) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin T → Bool) :
    blockProject (hhlBlockEncoding hT r x) false =
      hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r := by
  have hpos : 0 < 1 + r := by linarith
  have hsq : ((Real.sqrt (1 + r))⁻¹ : ℝ) * ((Real.sqrt (1 + r))⁻¹ : ℝ) = (1 + r)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hsq_c : (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) =
      (((1 + r)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hsq
  have hsqr : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr0
  have hprod :
      hhlBlockEncoding hT r x =
        ((lcuRot r)ᴴ * ketBraBit false false * lcuRot r) ⊗ₖ
          (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ) +
        ((lcuRot r)ᴴ * ketBraBit true true * lcuRot r) ⊗ₖ
          (-(clockUnitary hT (parityUnitaries x))) := by
    rw [hhlBlockEncoding, selClockU]
    simp only [mul_add, add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext p q
  rw [blockProject_apply, hprod, hhlNormMatrix_apply]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply]
  set M0 : Matrix Bool Bool ℂ := (lcuRot r)ᴴ * ketBraBit false false * lcuRot r
  set M1 : Matrix Bool Bool ℂ := (lcuRot r)ᴴ * ketBraBit true true * lcuRot r
  have h00 : M0 false false = (((1 + r)⁻¹ : ℝ) : ℂ) := by
    dsimp only [M0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lcuRot, ketBraBit_apply,
      Matrix.smul_apply, Matrix.of_apply, Fintype.sum_bool, smul_eq_mul, RCLike.star_def]
    simp only [Bool.true_eq_false, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero,
      zero_add, and_self, mul_one, map_mul, Complex.conj_ofReal]
    exact hsq_c
  have h11 : M1 false false = (((1 + r)⁻¹ : ℝ) : ℂ) * (r : ℂ) := by
    dsimp only [M1]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lcuRot, ketBraBit_apply,
      Matrix.smul_apply, Matrix.of_apply, Fintype.sum_bool, smul_eq_mul, RCLike.star_def]
    simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero,
      and_self, mul_one, map_mul, Complex.conj_ofReal]
    calc
      (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) *
          ((((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ))
        = ((((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + r))⁻¹ : ℝ) : ℂ)) *
            (((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ)) := by ring
      _ = (((1 + r)⁻¹ : ℝ) : ℂ) * (r : ℂ) := by rw [hsq_c, hsqr]
  rw [h00, h11]
  ring

/-! ### Block-Encoding Query Algorithm Model and 1-Query Simulation -/

/-- A `Q`-query quantum algorithm making oracle calls to a block encoding `U_A` (or `U_A†`) on
register `σ` paired with an arbitrary finite workspace `W`, interleaved with arbitrary unitary
gates. -/
structure BlockEncodingQueryAlg (σ W : Type*) [Fintype σ] [Fintype W] where
  /-- Number of queries to the block-encoding oracle `U_A` (or `U_A†`). -/
  queries : ℕ
  /-- Initial state on `σ × W`. -/
  init : EuclideanSpace ℂ (σ × W)
  /-- Oracle-independent linear isometries applied before/between/after queries. -/
  gates : ℕ → EuclideanSpace ℂ (σ × W) →ₗᵢ[ℂ] EuclideanSpace ℂ (σ × W)
  /-- For each query `k < queries`, `false` applies `U_A ⊗ I_W` and `true` applies `U_A† ⊗ I_W`. -/
  isAdjoint : ℕ → Bool

/-- Apply `U ⊗ I_W` to a state on `σ × W`. -/
noncomputable def applyOnLeft {σ W : Type*} [Fintype σ] [Fintype W] [DecidableEq W]
    (U : Matrix σ σ ℂ) (ψ : EuclideanSpace ℂ (σ × W)) : EuclideanSpace ℂ (σ × W) :=
  WithLp.toLp 2 ((U ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ ψ.ofLp)

/-- Execute a `BlockEncodingQueryAlg` for `k` queries using block-encoding matrix `U_A`. -/
noncomputable def BlockEncodingQueryAlg.run {σ W : Type*} [Fintype σ] [Fintype W] [DecidableEq W]
    (alg : BlockEncodingQueryAlg σ W) (U_A : Matrix σ σ ℂ) : ℕ → EuclideanSpace ℂ (σ × W)
  | 0 => alg.gates 0 alg.init
  | k + 1 =>
    alg.gates (k + 1)
      (applyOnLeft (if alg.isAdjoint k then U_Aᴴ else U_A) (alg.run U_A k))

private def routeIdx {T : ℕ} (hT : 0 < T) (t : Fin (3 * T)) : Fin T :=
  if h1 : t.val < T then ⟨t.val, h1⟩
  else if h2 : t.val < 2 * T then ⟨0, hT⟩
  else ⟨3 * T - 1 - t.val, by have := t.isLt; omega⟩

private def routeCtrl {T : ℕ} (c_anc : Bool) (t : Fin (3 * T)) (b : Bool) : Bool :=
  c_anc && (decide (t.val < T) || decide (2 * T ≤ t.val)) && b

private def routePerm {T : ℕ} (hT : 0 < T) (W : Type*) :
    Equiv.Perm (Fin T × Bool × ((Bool × Fin (3 * T) × Bool) × W)) where
  toFun p :=
    let r := p.2.2
    let target : Fin T × Bool := (routeIdx hT r.1.2.1, routeCtrl r.1.1 r.1.2.1 r.1.2.2)
    let swapped := Equiv.swap ((⟨0, hT⟩ : Fin T), false) target (p.1, p.2.1)
    (swapped.1, swapped.2, r)
  invFun p :=
    let r := p.2.2
    let target : Fin T × Bool := (routeIdx hT r.1.2.1, routeCtrl r.1.1 r.1.2.1 r.1.2.2)
    let swapped := Equiv.swap ((⟨0, hT⟩ : Fin T), false) target (p.1, p.2.1)
    (swapped.1, swapped.2, r)
  left_inv p := by simp
  right_inv p := by simp

private noncomputable def permLinearIsometry {γ : Type*} [Fintype γ] (e : Equiv.Perm γ) :
    EuclideanSpace ℂ γ →ₗᵢ[ℂ] EuclideanSpace ℂ γ where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun q ↦ ψ.ofLp (e.symm q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun q ↦ ψ.ofLp (e.symm q))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp (fun q ↦ ‖ψ.ofLp q‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def liftToSubspace {T : ℕ} (hT : 0 < T) {R : Type*} [Fintype R]
    (G : EuclideanSpace ℂ R →ₗᵢ[ℂ] EuclideanSpace ℂ R) :
    Cslib.Quantum.State T R →ₗᵢ[ℂ] Cslib.Quantum.State T R where
  toLinearMap :=
    { toFun := fun ψ ↦
        WithLp.toLp 2 fun p ↦
          if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then
            (G (WithLp.toLp 2 fun r ↦ ψ.ofLp (⟨0, hT⟩, false, r))).ofLp p.2.2
          else ψ.ofLp p
      map_add' := fun ψ φ ↦ by
        ext p
        simp only [PiLp.add_apply]
        split_ifs with h
        · have hadd : (WithLp.toLp 2 fun r ↦ ψ.ofLp (⟨0, hT⟩, false, r) +
              φ.ofLp (⟨0, hT⟩, false, r)) =
            (WithLp.toLp 2 fun r ↦ ψ.ofLp (⟨0, hT⟩, false, r)) +
              (WithLp.toLp 2 fun r ↦ φ.ofLp (⟨0, hT⟩, false, r)) := rfl
          rw [hadd, map_add, PiLp.add_apply]
        · rfl
      map_smul' := fun c ψ ↦ by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h
        · have hsmul : (WithLp.toLp 2 fun r ↦ c * ψ.ofLp (⟨0, hT⟩, false, r)) =
            c • (WithLp.toLp 2 fun r ↦ ψ.ofLp (⟨0, hT⟩, false, r)) := rfl
          rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul]
        · rfl }
  norm_map' ψ := by
    let ψ₀ : EuclideanSpace ℂ R := WithLp.toLp 2 fun r ↦ ψ.ofLp (⟨0, hT⟩, false, r)
    have hsq :
        ‖WithLp.toLp 2 (fun p : Fin T × Bool × R ↦
          if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then (G ψ₀).ofLp p.2.2 else ψ.ofLp p)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : j = ⟨0, hT⟩ ∧ c = false
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [← EuclideanSpace.norm_sq_eq (G ψ₀), ← EuclideanSpace.norm_sq_eq ψ₀]
        exact congrArg (· ^ 2) (G.norm_map ψ₀)
      · simp [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def hadamardParityMat (T : ℕ) :
    Matrix (Bool × Fin (3 * T) × Bool) (Bool × Fin (3 * T) × Bool) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ
    ((1 : Matrix (Fin (3 * T)) (Fin (3 * T)) ℂ) ⊗ₖ Cslib.Quantum.Gate.hadamardMatrix)

private noncomputable def ctrlClockShiftMat {T : ℕ} (hT : 0 < T) :
    Matrix (Bool × Fin (3 * T) × Bool) (Bool × Fin (3 * T) × Bool) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 ∧ p.2.2 = q.2.2 then
      if p.1 = false then if p.2.1 = q.2.1 then 1 else 0
      else if p.2.1 = clockNext hT q.2.1 then -1 else 0
    else 0

private lemma hadamardParityMat_mem_unitaryGroup (T : ℕ) :
    hadamardParityMat T ∈ Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ := by
  have hH : Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrixᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  rw [hadamardParityMat, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hH, Matrix.one_kronecker_one]

private lemma ctrlClockShiftMat_mem_unitaryGroup {T : ℕ} (hT : 0 < T) :
    ctrlClockShiftMat hT ∈ Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨c1, t1, b1⟩ ⟨c2, t2, b2⟩
  simp only [ctrlClockShiftMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c1]
  · rw [Finset.sum_eq_single (if c1 = false then t1 else (clockNextEquiv hT).symm t1)]
    · rw [Finset.sum_eq_single b1]
      · cases c1 <;> cases c2
        · by_cases h : t1 = t2 ∧ b1 = b2
          · rcases h with ⟨rfl, rfl⟩; simp
          · have hne : (false, t1, b1) ≠ (false, t2, b2) := fun heq ↦
              h ⟨congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩
            simp [hne]
            by_cases ht : t1 = t2
            · subst ht; have hb : b1 ≠ b2 := fun hb ↦ h ⟨rfl, hb⟩; simp [hb.symm]
            · simp [Ne.symm ht]
        · simp
        · simp
        · have hleft : clockNext hT ((clockNextEquiv hT).symm t1) = t1 := by
            rw [← clockNextEquiv_apply, (clockNextEquiv hT).apply_symm_apply]
          by_cases h : t1 = t2 ∧ b1 = b2
          · rcases h with ⟨rfl, rfl⟩; simp [hleft]
          · have hne : (true, t1, b1) ≠ (true, t2, b2) := fun heq ↦
              h ⟨congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩
            simp [hne, hleft]
            by_cases ht : t1 = t2
            · subst ht; have hb : b1 ≠ b2 := fun hb ↦ h ⟨rfl, hb⟩; simp [hb.symm]
            · simp [Ne.symm ht]
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b1) h
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      cases c1
      · simp at ht'; simp [Ne.symm ht']
      · simp only [Bool.true_eq_false, ↓reduceIte] at ht'
        have hne : t1 ≠ clockNext hT t' := fun heq ↦ by
          have h' : clockNextEquiv hT t' = t1 := by rw [clockNextEquiv_apply]; exact heq.symm
          exact ht' ((clockNextEquiv hT).eq_symm_apply.mpr h')
        simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
    simp [hc'.symm]
  · intro h; exact absurd (Finset.mem_univ c1) h

private noncomputable def phaseDiagMat {T : ℕ} (hT : 0 < T) (x : Fin T → Bool) :
    Matrix (Bool × Fin (3 * T) × Bool) (Bool × Fin (3 * T) × Bool) ℂ :=
  Matrix.diagonal fun p ↦
    if p.1 = true ∧ (p.2.1.val < T ∨ 2 * T ≤ p.2.1.val) ∧ p.2.2 = true ∧
        x (routeIdx hT p.2.1) = true
    then (-1 : ℂ) else 1

private lemma selClockU_eq_factor {T : ℕ} (hT : 0 < T) (x : Fin T → Bool) :
    selClockU hT x =
      ctrlClockShiftMat hT * hadamardParityMat T * phaseDiagMat hT x * hadamardParityMat T := by
  have hH_X_H : ∀ bit : Bool,
      Cslib.Quantum.Gate.hadamardMatrix *
        Matrix.diagonal (fun b : Bool ↦ if b = true ∧ bit = true then (-1 : ℂ) else 1) *
        Cslib.Quantum.Gate.hadamardMatrix =
      if bit then Cslib.Quantum.pauliX else 1 := by
    intro bit
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    cases bit
    · ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Cslib.Quantum.Gate.hadamardMatrix,
        Matrix.one_apply, Fintype.sum_bool, Bool.false_eq_true, and_false, ↓reduceIte]
      cases a <;> cases b <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true,
          ↓reduceIte, mul_zero, add_zero, zero_add] <;>
        ring_nf
      all_goals (simp only [h2]; ring)
    · ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Cslib.Quantum.Gate.hadamardMatrix,
        Cslib.Quantum.pauliX_apply, Fintype.sum_bool, and_true, ↓reduceIte]
      cases a <;> cases b <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.and_true, ↓reduceIte, mul_zero, add_zero, zero_add] <;>
        ring_nf
      all_goals (simp only [h2]; ring)
  have hmid :
      hadamardParityMat T * phaseDiagMat hT x * hadamardParityMat T =
      Matrix.of fun (p q : Bool × Fin (3 * T) × Bool) ↦
        if p.1 = q.1 ∧ p.2.1 = q.2.1 then
          if p.1 = false then if p.2.2 = q.2.2 then 1 else 0
          else clockStep (parityUnitaries x) p.2.1 p.2.2 q.2.2
        else 0 := by
    ext ⟨c1, t1, b1⟩ ⟨c2, t2, b2⟩
    simp only [hadamardParityMat, phaseDiagMat, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hct : c1 = c2 ∧ t1 = t2
    · rcases hct with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single c1]
      · rw [Finset.sum_eq_single t1]
        · simp only [and_self, ↓reduceIte]
          have hcollapse : ∀ d : Bool,
              (∑ c' : Bool, ∑ t' : Fin (3 * T), ∑ b' : Bool,
                ((if c1 = c' then (1 : ℂ) else 0) * ((if t1 = t' then 1 else 0) *
                  Cslib.Quantum.Gate.hadamardMatrix b1 b')) *
                (if (c', t', b') = (c1, t1, d) then
                  if c' = true ∧ (t'.val < T ∨ 2 * T ≤ t'.val) ∧ b' = true ∧
                      x (routeIdx hT t') = true
                  then (-1 : ℂ) else 1
                else 0)) =
              Cslib.Quantum.Gate.hadamardMatrix b1 d *
                (if c1 = true ∧ (t1.val < T ∨ 2 * T ≤ t1.val) ∧ d = true ∧
                    x (routeIdx hT t1) = true
                then (-1 : ℂ) else 1) := by
            intro d
            rw [Finset.sum_eq_single c1]
            · rw [Finset.sum_eq_single t1]
              · rw [Finset.sum_eq_single d]
                · simp
                · intro b' _ hb'; simp [hb']
                · intro h; exact absurd (Finset.mem_univ d) h
              · intro t' _ ht'; refine Finset.sum_eq_zero fun b' _ ↦ ?_; simp [ht'.symm]
              · intro h; exact absurd (Finset.mem_univ t1) h
            · intro c' _ hc'
              refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
              simp [hc'.symm]
            · intro h; exact absurd (Finset.mem_univ c1) h
          simp only [hcollapse, one_mul]
          cases c1
          · simp only [Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
            have hH := congrFun (congrFun (hH_X_H false) b1) b2
            simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply] using hH
          · simp only [Bool.true_eq_false, ↓reduceIte, true_and]
            by_cases h1 : t1.val < T
            · rw [clockStep_of_lt _ t1 h1]
              unfold parityUnitaries
              have hroute : routeIdx hT t1 = ⟨t1.val, h1⟩ := by simp [routeIdx, h1]
              simp only [h1, hroute, true_or, true_and]
              have hH := congrFun (congrFun (hH_X_H (x ⟨t1.val, h1⟩)) b1) b2
              simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply] using hH
            · by_cases h2 : t1.val < 2 * T
              · rw [clockStep_of_plateau _ t1 (by omega) h2]
                have hnot : ¬ (t1.val < T ∨ 2 * T ≤ t1.val) := by omega
                simp only [hnot, false_and, ↓reduceIte, mul_one]
                have hH := congrFun (congrFun (hH_X_H false) b1) b2
                simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply] using hH
              · rw [clockStep_of_ge _ t1 (by omega)]
                unfold parityUnitaries
                have h2ge : 2 * T ≤ t1.val := by omega
                have hroute : routeIdx hT t1 = ⟨3 * T - 1 - t1.val, by have := t1.isLt; omega⟩ := by
                  simp [routeIdx, h1, h2]
                simp only [h2ge, or_true, true_and, hroute]
                have hH := congrFun (congrFun (hH_X_H
                  (x ⟨3 * T - 1 - t1.val, by have := t1.isLt; omega⟩)) b1) b2
                cases hx : x ⟨3 * T - 1 - t1.val, by have := t1.isLt; omega⟩
                · simp only [hx, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_one] at hH ⊢
                  simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply] using hH
                · simp only [hx, ↓reduceIte, Cslib.Quantum.pauliX_isHermitian.eq] at hH ⊢
                  simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hH
        · intro t' _ ht'; refine Finset.sum_eq_zero fun b' _ ↦ ?_; simp [ht']
        · intro h; exact absurd (Finset.mem_univ t1) h
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c1) h
    · simp only [hct, ↓reduceIte]
      refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun t' _ ↦
        Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hright : c' = c2 ∧ t' = t2
      · rcases hright with ⟨rfl, rfl⟩
        have hzero :
            (∑ c'' : Bool, ∑ t'' : Fin (3 * T), ∑ b'' : Bool,
              ((if c1 = c'' then (1 : ℂ) else 0) * ((if t1 = t'' then 1 else 0) *
                Cslib.Quantum.Gate.hadamardMatrix b1 b'')) *
              (if (c'', t'', b'') = (c', t', d) then
                if c'' = true ∧ (t''.val < T ∨ 2 * T ≤ t''.val) ∧ b'' = true ∧
                    x (routeIdx hT t'') = true
                then (-1 : ℂ) else 1
              else 0)) = 0 := by
          refine Finset.sum_eq_zero fun c'' _ ↦ Finset.sum_eq_zero fun t'' _ ↦
            Finset.sum_eq_zero fun b'' _ ↦ ?_
          by_cases h1 : c1 = c'' ∧ t1 = t''
          · have h2 : (c'', t'', b'') ≠ (c', t', d) := fun heq ↦
              hct ⟨h1.1.trans (congrArg Prod.fst heq), h1.2.trans (congrArg (fun z ↦ z.2.1) heq)⟩
            simp [h2]
          · by_cases hc1 : c1 = c''
            · have ht1 : t1 ≠ t'' := fun ht ↦ h1 ⟨hc1, ht⟩
              simp [ht1]
            · simp [hc1]
        rw [hzero, zero_mul]
      · by_cases hc' : c' = c2
        · have ht' : t' ≠ t2 := fun ht ↦ hright ⟨hc', ht⟩
          simp [ht']
        · simp [hc']
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (hadamardParityMat T), hmid]
  ext ⟨c1, t1, b1⟩ ⟨c2, t2, b2⟩
  simp only [selClockU, ctrlClockShiftMat, clockUnitary_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, ketBraBit_apply, Matrix.one_apply, Matrix.neg_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c2]
  · rw [Finset.sum_eq_single t2]
    · rw [Finset.sum_eq_single b1]
      · cases c1 <;> cases c2
        · by_cases h : t1 = t2 ∧ b1 = b2
          · rcases h with ⟨rfl, rfl⟩; simp
          · have hne : (t1, b1) ≠ (t2, b2) := fun heq ↦
              h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
            simp [hne]
            by_cases ht : t1 = t2
            · subst ht; have hb : b1 ≠ b2 := fun hb ↦ h ⟨rfl, hb⟩; simp [hb]
            · simp [ht]
        · simp
        · simp
        · by_cases ht : t1 = clockNext hT t2 <;> simp [ht]
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b1) h
    · intro t' _ ht'; refine Finset.sum_eq_zero fun b' _ ↦ ?_; simp [ht']
    · intro h; exact absurd (Finset.mem_univ t2) h
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_; simp [hc']
  · intro h; exact absurd (Finset.mem_univ c2) h

private lemma phaseDiagMat_conjTranspose {T : ℕ} (hT : 0 < T) (x : Fin T → Bool) :
    (phaseDiagMat hT x)ᴴ = phaseDiagMat hT x := by
  ext p q
  simp only [phaseDiagMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; simp only [↓reduceIte]; split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- **1-query simulation theorem** (Appendix A, L812): any `Q`-query block-encoding algorithm
calling `hhlBlockEncoding hT r x` (and its adjoint) is simulated with `Q` calls to
`Cslib.Quantum.phaseOracle x` inside `Cslib.Quantum.run`. -/
theorem exists_phaseOracle_sim_of_hhlBlockEncoding {T : ℕ} (hT : 0 < T) {r : ℝ} (hr0 : 0 ≤ r)
    {W : Type*} [Fintype W] [DecidableEq W]
    (alg : BlockEncodingQueryAlg (Bool × Fin (3 * T) × Bool) W) :
    ∃ (V : ℕ → Cslib.Quantum.State T ((Bool × Fin (3 * T) × Bool) × W) →ₗᵢ[ℂ]
        Cslib.Quantum.State T ((Bool × Fin (3 * T) × Bool) × W))
      (ψ₀ : Cslib.Quantum.State T ((Bool × Fin (3 * T) × Bool) × W)),
      ‖ψ₀‖ = ‖alg.init‖ ∧
      ∀ (x : Fin T → Bool) (p : (Bool × Fin (3 * T) × Bool) × W),
        (Cslib.Quantum.run V ψ₀ x alg.queries).ofLp (⟨0, hT⟩, false, p) =
          (alg.run (hhlBlockEncoding hT r x) alg.queries).ofLp p := by
  let σ := Bool × Fin (3 * T) × Bool
  let Reg := σ × W
  let P_pre : Matrix σ σ ℂ :=
    hadamardParityMat T * (lcuRot r ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ))
  let P_post : Matrix σ σ ℂ :=
    ((lcuRot r)ᴴ ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ)) *
      ctrlClockShiftMat hT * hadamardParityMat T
  have hR_unit : (lcuRot r ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ)) ∈
      Matrix.unitaryGroup σ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (lcuRot_mem_unitaryGroup hr0), Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hP_pre_unit : P_pre ∈ Matrix.unitaryGroup σ ℂ :=
    mul_mem (hadamardParityMat_mem_unitaryGroup T) hR_unit
  have hP_post_unit : P_post ∈ Matrix.unitaryGroup σ ℂ := by
    have hRs : ((lcuRot r)ᴴ ⊗ₖ (1 : Matrix (Fin (3 * T) × Bool) (Fin (3 * T) × Bool) ℂ)) ∈
        Matrix.unitaryGroup σ ℂ := by
      rw [← Matrix.conjTranspose_one (n := Fin (3 * T) × Bool) (α := ℂ),
        ← Matrix.conjTranspose_kronecker]
      exact Unitary.star_mem hR_unit
    exact mul_mem (mul_mem hRs (ctrlClockShiftMat_mem_unitaryGroup hT))
      (hadamardParityMat_mem_unitaryGroup T)
  have hfac : ∀ x : Fin T → Bool, hhlBlockEncoding hT r x = P_post * phaseDiagMat hT x * P_pre := by
    intro x
    rw [hhlBlockEncoding, selClockU_eq_factor hT x]
    simp only [P_post, P_pre, Matrix.mul_assoc]
  have hfac_adj : ∀ x : Fin T → Bool,
      (hhlBlockEncoding hT r x)ᴴ = P_preᴴ * phaseDiagMat hT x * P_postᴴ := by
    intro x
    rw [hfac x, Matrix.conjTranspose_mul (P_post * phaseDiagMat hT x) P_pre,
      Matrix.conjTranspose_mul P_post (phaseDiagMat hT x), phaseDiagMat_conjTranspose hT x,
      Matrix.mul_assoc]
  let liftLeft : ∀ (M : Matrix σ σ ℂ), M ∈ Matrix.unitaryGroup σ ℂ →
      (EuclideanSpace ℂ Reg →ₗᵢ[ℂ] EuclideanSpace ℂ Reg) := fun M hM ↦
    (Cslib.Quantum.unitaryEquiv
      ⟨M ⊗ₖ (1 : Matrix W W ℂ), by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hM, Matrix.one_mul,
          Matrix.one_kronecker_one]⟩).toLinearIsometry
  let L_pre : ℕ → EuclideanSpace ℂ Reg →ₗᵢ[ℂ] EuclideanSpace ℂ Reg := fun k ↦
    if alg.isAdjoint k then liftLeft P_postᴴ (Unitary.star_mem hP_post_unit)
    else liftLeft P_pre hP_pre_unit
  let L_post : ℕ → EuclideanSpace ℂ Reg →ₗᵢ[ℂ] EuclideanSpace ℂ Reg := fun k ↦
    if alg.isAdjoint k then liftLeft P_preᴴ (Unitary.star_mem hP_pre_unit)
    else liftLeft P_post hP_post_unit
  let U_route : Cslib.Quantum.State T Reg →ₗᵢ[ℂ] Cslib.Quantum.State T Reg :=
    permLinearIsometry (routePerm hT W)
  let V : ℕ → Cslib.Quantum.State T Reg →ₗᵢ[ℂ] Cslib.Quantum.State T Reg := fun k ↦
    if k = 0 then
      if alg.queries = 0 then liftToSubspace hT (alg.gates 0)
      else U_route.comp (liftToSubspace hT ((L_pre 0).comp (alg.gates 0)))
    else if k < alg.queries then
      U_route.comp
        ((liftToSubspace hT ((L_pre k).comp ((alg.gates k).comp (L_post (k - 1))))).comp U_route)
    else if k = alg.queries then
      (liftToSubspace hT ((alg.gates alg.queries).comp (L_post (alg.queries - 1)))).comp U_route
    else LinearIsometry.id
  let ψ₀ : Cslib.Quantum.State T Reg :=
    WithLp.toLp 2 fun p ↦ if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then alg.init.ofLp p.2.2 else 0
  have hnorm_ψ₀ : ‖ψ₀‖ = ‖alg.init‖ := by
    have hsq : ‖ψ₀‖ ^ 2 = ‖alg.init‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ⟨0, hT⟩]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single false]
        · simp only [ψ₀, and_self, ↓reduceIte]
          rfl
        · intro c _ hc; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [ψ₀, hc]
        · intro h; exact absurd (Finset.mem_univ false) h
      · intro j _ hj
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        simp [ψ₀, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hroute_oracle : ∀ (x : Fin T → Bool) (φ : EuclideanSpace ℂ Reg),
      U_route (Cslib.Quantum.phaseOracle x
        (U_route (WithLp.toLp 2 fun p : Fin T × Bool × Reg ↦
          if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then φ.ofLp p.2.2 else 0))) =
      WithLp.toLp 2 fun p : Fin T × Bool × Reg ↦
        if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then
          (applyOnLeft (phaseDiagMat hT x) φ).ofLp p.2.2
        else 0 := by
    intro x φ
    ext ⟨j, c, r⟩
    simp only [U_route, permLinearIsometry, routePerm, Cslib.Quantum.phaseOracle_apply,
      LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_fn_symm_mk]
    set target : Fin T × Bool := (routeIdx hT r.1.2.1, routeCtrl r.1.1 r.1.2.1 r.1.2.2)
    have hsw_inv : Equiv.swap (⟨0, hT⟩, false) target (Equiv.swap (⟨0, hT⟩, false) target (j, c)) =
        (j, c) := Equiv.swap_apply_self _ _ _
    simp only [hsw_inv]
    by_cases hjc : j = ⟨0, hT⟩ ∧ c = false
    · rcases hjc with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Equiv.swap_apply_left]
      have hdiag : (applyOnLeft (phaseDiagMat hT x) φ).ofLp r =
          (if target.2 && x target.1 then (-1 : ℂ) else 1) * φ.ofLp r := by
        dsimp only [applyOnLeft]
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [phaseDiagMat, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single r.1]
        · rw [Finset.sum_eq_single r.2]
          · simp only [↓reduceIte, mul_one]
            congr 1
            have hcond :
                (target.2 && x target.1) = true ↔
                (r.1.1 = true ∧ (r.1.2.1.val < T ∨ 2 * T ≤ r.1.2.1.val) ∧ r.1.2.2 = true ∧
                  x (routeIdx hT r.1.2.1) = true) := by
              simp only [target, routeCtrl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨⟨⟨hc1, hor⟩, hb⟩, hx⟩; exact ⟨hc1, hor, hb, hx⟩
              · rintro ⟨hc1, hor, hb, hx⟩; exact ⟨⟨⟨hc1, hor⟩, hb⟩, hx⟩
            by_cases h : (target.2 && x target.1) = true
            · simp [h, hcond.mp h]
            · have h' : ¬ (r.1.1 = true ∧ (r.1.2.1.val < T ∨ 2 * T ≤ r.1.2.1.val) ∧
                  r.1.2.2 = true ∧ x (routeIdx hT r.1.2.1) = true) :=
                fun h'' ↦ h (hcond.mpr h'')
              simp [h, h']
          · intro w' _ hw'; simp [hw'.symm]
          · intro h; exact absurd (Finset.mem_univ r.2) h
        · intro s' _ hs'; refine Finset.sum_eq_zero fun w' _ ↦ ?_; simp [hs'.symm]
        · intro h; exact absurd (Finset.mem_univ r.1) h
      rw [hdiag]
    · simp [hjc]
  have hstep_sim : ∀ (x : Fin T → Bool) (k : ℕ) (φ : EuclideanSpace ℂ Reg),
      L_post k (applyOnLeft (phaseDiagMat hT x) (L_pre k φ)) =
        applyOnLeft (if alg.isAdjoint k then (hhlBlockEncoding hT r x)ᴴ
          else hhlBlockEncoding hT r x) φ := by
    intro x k φ
    ext p
    have hmul_app : ∀ (A B C : Matrix σ σ ℂ) (v : EuclideanSpace ℂ Reg),
        (applyOnLeft A (applyOnLeft B (applyOnLeft C v))).ofLp p =
          (applyOnLeft (A * B * C) v).ofLp p := by
      intro A B C v
      simp only [applyOnLeft, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    cases hadj : alg.isAdjoint k
    · simp only [L_post, L_pre, hadj, Bool.false_eq_true, ↓reduceIte]
      have := hmul_app P_post (phaseDiagMat hT x) P_pre φ
      rw [← hfac x] at this
      simpa [liftLeft, applyOnLeft, Cslib.Quantum.unitaryEquiv_apply] using this
    · simp only [L_post, L_pre, hadj, ↓reduceIte]
      have := hmul_app P_preᴴ (phaseDiagMat hT x) P_postᴴ φ
      rw [← hfac_adj x] at this
      simpa [liftLeft, applyOnLeft, Cslib.Quantum.unitaryEquiv_apply] using this
  have hlift_emb : ∀ (G : EuclideanSpace ℂ Reg →ₗᵢ[ℂ] EuclideanSpace ℂ Reg)
      (φ : EuclideanSpace ℂ Reg),
      liftToSubspace hT G (WithLp.toLp 2 fun p : Fin T × Bool × Reg ↦
        if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then φ.ofLp p.2.2 else 0) =
      WithLp.toLp 2 fun p : Fin T × Bool × Reg ↦
        if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then (G φ).ofLp p.2.2 else 0 := by
    intro G φ
    ext ⟨j, c, r⟩
    simp only [liftToSubspace, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : j = ⟨0, hT⟩ ∧ c = false
    · simp only [h, and_self, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  refine ⟨V, ψ₀, hnorm_ψ₀, fun x ↦ ?_⟩
  by_cases hQ0 : alg.queries = 0
  · intro p
    rw [hQ0, Cslib.Quantum.run, BlockEncodingQueryAlg.run]
    have hV0 : V 0 = liftToSubspace hT (alg.gates 0) := by simp [V, hQ0]
    rw [hV0, hlift_emb]
    simp
  · have hinv : ∀ k < alg.queries,
        Cslib.Quantum.run V ψ₀ x k =
          U_route (WithLp.toLp 2 fun p : Fin T × Bool × Reg ↦
            if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then
              (L_pre k (alg.run (hhlBlockEncoding hT r x) k)).ofLp p.2.2
            else 0) := by
      intro k hk
      induction k with
      | zero =>
        rw [Cslib.Quantum.run, BlockEncodingQueryAlg.run]
        have hV0 : V 0 = U_route.comp (liftToSubspace hT ((L_pre 0).comp (alg.gates 0))) := by
          simp [V, hQ0]
        rw [hV0]
        change U_route (liftToSubspace hT ((L_pre 0).comp (alg.gates 0)) ψ₀) = _
        rw [hlift_emb]
        rfl
      | succ k ih =>
        rw [Cslib.Quantum.run, ih (Nat.lt_of_succ_lt hk)]
        have hVk : V (k + 1) = U_route.comp
            ((liftToSubspace hT ((L_pre (k + 1)).comp ((alg.gates (k + 1)).comp (L_post k)))).comp
              U_route) := by
          simp [V, hk]
        rw [hVk]
        change U_route (liftToSubspace hT
          ((L_pre (k + 1)).comp ((alg.gates (k + 1)).comp (L_post k)))
          (U_route (Cslib.Quantum.phaseOracle x _))) = _
        rw [hroute_oracle, hlift_emb]
        congr 1
        ext ⟨j, c, q⟩
        by_cases h : j = ⟨0, hT⟩ ∧ c = false
        · simp only [h, and_self, ↓reduceIte]
          change (L_pre (k + 1) (alg.gates (k + 1)
            (L_post k (applyOnLeft (phaseDiagMat hT x)
              (L_pre k (alg.run (hhlBlockEncoding hT r x) k)))))).ofLp q = _
          rw [hstep_sim, BlockEncodingQueryAlg.run]
        · simp only [h, ↓reduceIte]
    have hfinal :
        Cslib.Quantum.run V ψ₀ x alg.queries =
          WithLp.toLp 2 fun p : Fin T × Bool × Reg ↦
            if p.1 = ⟨0, hT⟩ ∧ p.2.1 = false then
              (alg.run (hhlBlockEncoding hT r x) alg.queries).ofLp p.2.2
            else 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hQ0
      rw [hm, Cslib.Quantum.run, ← hm, hinv m (by omega)]
      have h3 : m + 1 = alg.queries := by omega
      have hVQ : V (m + 1) =
          (liftToSubspace hT ((alg.gates alg.queries).comp (L_post (alg.queries - 1)))).comp
            U_route := by
        simp only [V, h3, hQ0, lt_irrefl, ↓reduceIte]
      rw [hVQ]
      change liftToSubspace hT ((alg.gates alg.queries).comp (L_post (alg.queries - 1)))
        (U_route (Cslib.Quantum.phaseOracle x _)) = _
      rw [hroute_oracle, hlift_emb]
      have hm_eq : alg.queries - 1 = m := by omega
      rw [hm_eq]
      ext ⟨j, c, q⟩
      by_cases h : j = ⟨0, hT⟩ ∧ c = false
      · simp only [h, and_self, ↓reduceIte]
        change (alg.gates alg.queries (L_post m (applyOnLeft (phaseDiagMat hT x)
          (L_pre m (alg.run (hhlBlockEncoding hT r x) m))))).ofLp q = _
        rw [hstep_sim, hm, BlockEncodingQueryAlg.run]
      · simp only [h, ↓reduceIte]
    intro p
    rw [hfinal]
    simp

/-! ### Headline Quantum Query Lower Bound Theorems for QLSP (Appendix A, L798–814) -/

/-- Auxiliary projection-error bound: if `‖φ - ideal‖ ≤ ε`, then for any outcome subset `S`,
`|√(measureProb φ S) - √(measureProb ideal S)| ≤ ε`. -/
private lemma abs_sqrt_measureProb_sub_le {γ : Type*} [Fintype γ]
    (φ ideal : EuclideanSpace ℂ γ) (S : Finset γ) :
    |Real.sqrt (Cslib.Quantum.measureProb φ S) - Real.sqrt (Cslib.Quantum.measureProb ideal S)| ≤
      ‖φ - ideal‖ := by
  classical
  let projS : EuclideanSpace ℂ γ → EuclideanSpace ℂ γ :=
    fun v ↦ WithLp.toLp 2 fun p ↦ if p ∈ S then v.ofLp p else 0
  have hnorm_proj : ∀ v, ‖projS v‖ = Real.sqrt (Cslib.Quantum.measureProb v S) := by
    intro v
    have hsq : ‖projS v‖ ^ 2 = Cslib.Quantum.measureProb v S := by
      rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
      have hfil : S = Finset.univ.filter (fun p ↦ p ∈ S) := by ext p; simp
      rw [hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [projS]
      split_ifs <;> simp
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hproj_sub : projS φ - projS ideal = projS (φ - ideal) := by
    ext p; simp only [projS, PiLp.sub_apply]; split_ifs <;> simp
  have hproj_le : ‖projS (φ - ideal)‖ ≤ ‖φ - ideal‖ := by
    have hsq : ‖projS (φ - ideal)‖ ^ 2 ≤ ‖φ - ideal‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      simp only [projS]
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, zero_pow two_ne_zero]
        positivity
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [← hnorm_proj φ, ← hnorm_proj ideal]
  refine (abs_norm_sub_norm_le (projS φ) (projS ideal)).trans ?_
  rw [hproj_sub]
  exact hproj_le

/-- General QLSP-to-parity reduction theorem: if `2 * err < √(r^{2T} / (1 + r^{2T} + r^{4T}))`
and `alg` prepares `|0⟩_anc ⊗ |x⟩_sys ⊗ |junk_x⟩_W` within 2-norm error `err` for every
`x : Fin T → Bool`, then `T ≤ 2 * alg.queries`. -/
theorem qlsp_query_lower_bound_general {T : ℕ} (hT : 0 < T) {r err : ℝ}
    (hr0 : 0 ≤ r)
    (hgap : 2 * err < Real.sqrt (r ^ (2 * T) / (1 + r ^ (2 * T) + r ^ (4 * T))))
    {W : Type*} [Fintype W] [DecidableEq W]
    (alg : BlockEncodingQueryAlg (Bool × Fin (3 * T) × Bool) W)
    (hsolve : ∀ x : Fin T → Bool, ∃ junk : EuclideanSpace ℂ W, ‖junk‖ = 1 ∧
      ‖alg.run (hhlBlockEncoding hT r x) alg.queries -
        WithLp.toLp 2 (fun p : (Bool × Fin (3 * T) × Bool) × W ↦
          if p.1.1 = false then
            (hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)).ofLp p.1.2 *
              junk.ofLp p.2
          else 0)‖ ≤ err) :
    T ≤ 2 * alg.queries := by
  obtain ⟨V, ψ₀, _, hsim⟩ := exists_phaseOracle_sim_of_hhlBlockEncoding hT hr0 alg
  let Reg := (Bool × Fin (3 * T) × Bool) × W
  let S_bit : Bool → Finset (Fin T × Bool × Reg) := fun b ↦
    Finset.univ.filter fun p ↦
      p.1 = ⟨0, hT⟩ ∧ p.2.1 = false ∧ p.2.2.1.1 = false ∧
        T ≤ p.2.2.1.2.1.val ∧ p.2.2.1.2.1.val < 2 * T ∧ p.2.2.1.2.2 = b
  let R_bit : Bool → Finset Reg := fun b ↦
    Finset.univ.filter fun q ↦
      q.1.1 = false ∧ T ≤ q.1.2.1.val ∧ q.1.2.1.val < 2 * T ∧ q.1.2.2 = b
  have hprob_sim : ∀ (x : Fin T → Bool) (b : Bool),
      Cslib.Quantum.measureProb (Cslib.Quantum.run V ψ₀ x alg.queries) (S_bit b) =
        Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries) (R_bit b) := by
    intro x b
    rw [Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
    refine Finset.sum_nbij (fun p ↦ p.2.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_bit, R_bit, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S_bit, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.1.trans hp₂.1.symm) (Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h)
    · intro q hq
      simp only [R_bit, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨0, hT⟩, false, q), ?_, rfl⟩
      simp only [S_bit, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq
    · intro p hp
      simp only [S_bit, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp_eq : p = (⟨0, hT⟩, false, p.2.2) :=
        Prod.ext hp.1 (Prod.ext hp.2.1 rfl)
      conv_lhs => rw [hp_eq]
      rw [hsim x p.2.2]
  have hideal_prob : ∀ (x : Fin T → Bool) (junk : EuclideanSpace ℂ W), ‖junk‖ = 1 →
      ∀ b : Bool,
        Cslib.Quantum.measureProb
          (WithLp.toLp 2 (fun p : Reg ↦
            if p.1.1 = false then
              (hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)).ofLp p.1.2 *
                junk.ofLp p.2
            else 0)) (R_bit b) =
        if b = Cslib.parity T x then r ^ (2 * T) / (1 + r ^ (2 * T) + r ^ (4 * T)) else 0 := by
    intro x junk hjunk b
    set sol := hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)
    have hsol_supp : ∀ t : Fin (3 * T), T ≤ t.val → t.val < 2 * T → ∀ c : Bool,
        c ≠ Cslib.parity T x → sol.ofLp (t, c) = 0 := by
      intro t ht1 ht2 c hc
      rw [show sol.ofLp (t, c) =
        (hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)).ofLp (t, c) from rfl,
        hhlSolutionState_plateau_apply (parityUnitaries x) r (Cslib.Quantum.ket false) ht1 ht2 c,
        prefixProd_parityUnitaries_mulVec_false]
      simp [Cslib.Quantum.ket_apply, hc]
    rw [Cslib.Quantum.measureProb]
    dsimp only [R_bit]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsum_w : ∀ q : Bool × Fin (3 * T) × Bool,
        (∑ w : W, if q.1 = false ∧ T ≤ q.2.1.val ∧ q.2.1.val < 2 * T ∧ q.2.2 = b then
          ‖(if q.1 = false then sol.ofLp q.2 * junk.ofLp w else 0)‖ ^ 2 else 0) =
        if q.1 = false ∧ T ≤ q.2.1.val ∧ q.2.1.val < 2 * T ∧ q.2.2 = b then
          ‖sol.ofLp q.2‖ ^ 2
        else 0 := by
      intro q
      by_cases h : q.1 = false ∧ T ≤ q.2.1.val ∧ q.2.1.val < 2 * T ∧ q.2.2 = b
      · simp only [h, ↓reduceIte]
        have hnorm_j : ∑ w : W, ‖junk.ofLp w‖ ^ 2 = 1 := by
          have := congrArg (· ^ 2) hjunk
          rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
        calc
          ∑ w : W, ‖sol.ofLp q.2 * junk.ofLp w‖ ^ 2
            = ∑ w : W, ‖sol.ofLp q.2‖ ^ 2 * ‖junk.ofLp w‖ ^ 2 := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [norm_mul, mul_pow]
          _ = ‖sol.ofLp q.2‖ ^ 2 * ∑ w : W, ‖junk.ofLp w‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = ‖sol.ofLp q.2‖ ^ 2 := by rw [hnorm_j, mul_one]
      · simp only [h, ↓reduceIte, Finset.sum_const_zero]
    have hstep_w :
        (∑ q : Bool × Fin (3 * T) × Bool, ∑ w : W,
          if q.1 = false ∧ T ≤ q.2.1.val ∧ q.2.1.val < 2 * T ∧ q.2.2 = b then
            ‖(if q.1 = false then sol.ofLp q.2 * junk.ofLp w else 0)‖ ^ 2 else 0) =
        ∑ q : Bool × Fin (3 * T) × Bool,
          if q.1 = false ∧ T ≤ q.2.1.val ∧ q.2.1.val < 2 * T ∧ q.2.2 = b then
            ‖sol.ofLp q.2‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun q _ ↦ hsum_w q
    change (∑ q : Bool × Fin (3 * T) × Bool, ∑ w : W,
          if q.1 = false ∧ T ≤ q.2.1.val ∧ q.2.1.val < 2 * T ∧ q.2.2 = b then
            ‖(if q.1 = false then sol.ofLp q.2 * junk.ofLp w else 0)‖ ^ 2 else 0) = _
    rw [hstep_w]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single false]
    · by_cases hb : b = Cslib.parity T x
      · subst hb
        simp only [true_and, ↓reduceIte]
        have hplat := measureProb_hhlSolutionState_plateau hT
          (parityUnitaries_mem_unitaryGroup x) hr0 (Cslib.Quantum.norm_ket false)
        rw [← hplat, Cslib.Quantum.measureProb]
        have hfil : ∑ p ∈ plateauOutcomes T Bool, ‖sol.ofLp p‖ ^ 2 =
            ∑ p : Fin (3 * T) × Bool,
              if T ≤ p.1.val ∧ p.1.val < 2 * T then ‖sol.ofLp p‖ ^ 2 else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext p; simp [mem_plateauOutcomes]
        rw [hfil]
        refine Finset.sum_congr rfl fun ⟨t, c⟩ _ ↦ ?_
        by_cases hrange : T ≤ t.val ∧ t.val < 2 * T
        · by_cases hc : c = Cslib.parity T x
          · simp [hrange, hc]
          · simp [hrange, hc, hsol_supp t hrange.1 hrange.2 c hc]
        · have hneg : ¬ (T ≤ t.val ∧ t.val < 2 * T ∧ c = Cslib.parity T x) :=
            fun h ↦ hrange ⟨h.1, h.2.1⟩
          simp [hrange, hneg]
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨t, c⟩ _ ↦ ?_
        split_ifs with h
        · dsimp only at h
          rw [← h.2.2.2] at hb
          simp [hsol_supp t h.2.1 h.2.2.1 c hb]
        · rfl
    · intro c _ hc; refine Finset.sum_eq_zero fun p _ ↦ ?_; simp [hc]
    · intro h; exact absurd (Finset.mem_univ false) h
  refine card_le_two_mul_of_measureProb_bias_parity V ψ₀ alg.queries (S_bit true) (S_bit false)
    ?_ ?_
  · intro x hx
    obtain ⟨junk, hjunk, herr⟩ := hsolve x
    rw [hprob_sim x false, hprob_sim x true]
    set ideal : EuclideanSpace ℂ Reg := WithLp.toLp 2 fun p ↦
      if p.1.1 = false then
        (hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)).ofLp p.1.2 *
          junk.ofLp p.2
      else 0
    have htrue_b := abs_sqrt_measureProb_sub_le (alg.run (hhlBlockEncoding hT r x) alg.queries)
      ideal (R_bit true)
    have hfalse_b := abs_sqrt_measureProb_sub_le (alg.run (hhlBlockEncoding hT r x) alg.queries)
      ideal (R_bit false)
    rw [hideal_prob x junk hjunk true, hx] at htrue_b
    simp only [↓reduceIte] at htrue_b
    rw [hideal_prob x junk hjunk false, hx] at hfalse_b
    simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_zero, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hfalse_b
    have hlt_sqrt :
        Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
          (R_bit false)) <
        Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
          (R_bit true)) := by
      have h1 : Real.sqrt (r ^ (2 * T) / (1 + r ^ (2 * T) + r ^ (4 * T))) - err ≤
          Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
            (R_bit true)) := by
        linarith [(abs_le.mp (htrue_b.trans herr)).1]
      have h2 : Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
            (R_bit false)) ≤ err := hfalse_b.trans herr
      linarith
    exact (Real.sqrt_lt_sqrt_iff (Cslib.Quantum.measureProb_nonneg _ _)).mp hlt_sqrt
  · intro x hx
    obtain ⟨junk, hjunk, herr⟩ := hsolve x
    rw [hprob_sim x false, hprob_sim x true]
    set ideal : EuclideanSpace ℂ Reg := WithLp.toLp 2 fun p ↦
      if p.1.1 = false then
        (hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)).ofLp p.1.2 *
          junk.ofLp p.2
      else 0
    have htrue_b := abs_sqrt_measureProb_sub_le (alg.run (hhlBlockEncoding hT r x) alg.queries)
      ideal (R_bit true)
    have hfalse_b := abs_sqrt_measureProb_sub_le (alg.run (hhlBlockEncoding hT r x) alg.queries)
      ideal (R_bit false)
    rw [hideal_prob x junk hjunk false, hx] at hfalse_b
    simp only [↓reduceIte] at hfalse_b
    rw [hideal_prob x junk hjunk true, hx] at htrue_b
    simp only [Bool.true_eq_false, ↓reduceIte, Real.sqrt_zero, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] at htrue_b
    have hlt_sqrt :
        Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
          (R_bit true)) <
        Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
          (R_bit false)) := by
      have h1 : Real.sqrt (r ^ (2 * T) / (1 + r ^ (2 * T) + r ^ (4 * T))) - err ≤
          Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
            (R_bit false)) := by
        linarith [(abs_le.mp (hfalse_b.trans herr)).1]
      have h2 : Real.sqrt (Cslib.Quantum.measureProb (alg.run (hhlBlockEncoding hT r x) alg.queries)
            (R_bit true)) ≤ err := htrue_b.trans herr
      linarith
    exact (Real.sqrt_lt_sqrt_iff (Cslib.Quantum.measureProb_nonneg _ _)).mp hlt_sqrt

/-- **Headline `Ω(κ log(1 / ε))` QLSP Quantum Query Lower Bound** (Appendix A, L813–814):
for every condition number `κ ≥ 6` and target precision `0 < ε ≤ 1 / 6`, setting
`T = ⌊(κ - 2) log(1 / ε) / 4⌋₊ ≥ 1` and `r = ε^{1 / (2 T)}`, every matrix `A_x` in the parity
family has `‖A_x‖ ≤ 1` and `TauCeti.conditionNumber A_x ≤ κ`, is block-encoded by the unitary
`hhlBlockEncoding hT r x`, and any `BlockEncodingQueryAlg` preparing the normalized solution
within 2-norm error `ε` on all `x` requires at least `((κ - 2) log(1 / ε) / 4 - 1) / 2` queries. -/
theorem qlsp_omega_kappa_log_inv_eps {κ ε : ℝ} (hκ : 6 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6) :
    let T := Nat.floor ((κ - 2) * Real.log ε⁻¹ / 4)
    ∃ (hT : 0 < T),
      let r := ε ^ (1 / (2 * (T : ℝ)))
      (∀ x : Fin T → Bool,
        ‖hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r‖ ≤ 1 ∧
        TauCeti.conditionNumber (hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r) ≤ κ ∧
        hhlBlockEncoding hT r x ∈ Matrix.unitaryGroup (Bool × Fin (3 * T) × Bool) ℂ ∧
        blockProject (hhlBlockEncoding hT r x) false =
          hhlNormMatrix (clockUnitary hT (parityUnitaries x)) r) ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W]
        (alg : BlockEncodingQueryAlg (Bool × Fin (3 * T) × Bool) W),
        (∀ x : Fin T → Bool, ∃ junk : EuclideanSpace ℂ W, ‖junk‖ = 1 ∧
          ‖alg.run (hhlBlockEncoding hT r x) alg.queries -
            WithLp.toLp 2 (fun p : (Bool × Fin (3 * T) × Bool) × W ↦
              if p.1.1 = false then
                (hhlSolutionState (parityUnitaries x) r (Cslib.Quantum.ket false)).ofLp p.1.2 *
                  junk.ofLp p.2
              else 0)‖ ≤ ε) →
        ((κ - 2) * Real.log ε⁻¹ / 4 - 1) / 2 ≤ (alg.queries : ℝ) := by
  intro T
  have hlog6 : (1 : ℝ) < Real.log 6 := by
    have he : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 6 := Real.log_lt_log (Real.exp_pos 1) he
  have hlog_ge : (1 : ℝ) < Real.log ε⁻¹ := by
    have hinv_ge : (6 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε0]; simpa using hε1
    exact hlog6.trans_le (Real.log_le_log (by norm_num) hinv_ge)
  have hval_ge : (1 : ℝ) ≤ (κ - 2) * Real.log ε⁻¹ / 4 := by nlinarith
  have hT : 0 < T := Nat.floor_pos.mpr hval_ge
  have : Nonempty (Fin (3 * T) × Bool) := ⟨(⟨0, by omega⟩, false)⟩
  refine ⟨hT, ?_, ?_⟩
  · intro x
    have hr0 : 0 ≤ ε ^ (1 / (2 * (T : ℝ))) := (Real.rpow_pos_of_pos hε0 _).le
    have hU : clockUnitary hT (parityUnitaries x) ∈ Matrix.unitaryGroup (Fin (3 * T) × Bool) ℂ :=
      clockUnitary_mem_unitaryGroup hT (parityUnitaries_mem_unitaryGroup x)
    refine ⟨norm_hhlNormMatrix_le_one hU hr0, ?_, hhlBlockEncoding_mem_unitaryGroup hT hr0 x,
      blockProject_hhlBlockEncoding hT hr0 x⟩
    have hcond := conditionNumber_hhlNormMatrix_rpow_two_le hU hT hε0 (by linarith)
    have hT_le : (T : ℝ) ≤ (κ - 2) * Real.log ε⁻¹ / 4 :=
      Nat.floor_le (by linarith)
    have hdiv_le : 2 * (T : ℝ) / Real.log ε⁻¹ ≤ (κ - 2) / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log ε⁻¹)]
      linarith
    linarith
  · intro W _ _ alg hsolve
    have hr0 : 0 ≤ ε ^ (1 / (2 * (T : ℝ))) := (Real.rpow_pos_of_pos hε0 _).le
    have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    have hr2 : (ε ^ (1 / (2 * (T : ℝ)))) ^ (2 * T) = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      have hexp : 1 / (2 * (T : ℝ)) * ((2 * T : ℕ) : ℝ) = 1 := by push_cast; field_simp [hTne]
      rw [hexp, Real.rpow_one]
    have hr4 : (ε ^ (1 / (2 * (T : ℝ)))) ^ (4 * T) = ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      have hexp : 1 / (2 * (T : ℝ)) * ((4 * T : ℕ) : ℝ) = 2 := by
        push_cast; field_simp [hTne]; ring
      rw [hexp, Real.rpow_two]
    have hgap :
        2 * ε < Real.sqrt ((ε ^ (1 / (2 * (T : ℝ)))) ^ (2 * T) /
          (1 + (ε ^ (1 / (2 * (T : ℝ)))) ^ (2 * T) +
            (ε ^ (1 / (2 * (T : ℝ)))) ^ (4 * T))) := by
      rw [hr2, hr4]
      refine (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)]
      have hpoly : 1 + ε + ε ^ 2 ≤ 5 / 4 := by nlinarith
      have hmul : (2 * ε) ^ 2 * (1 + ε + ε ^ 2) ≤ 5 * ε ^ 2 := by nlinarith [sq_nonneg ε]
      nlinarith
    have hT_le_2Q : T ≤ 2 * alg.queries :=
      qlsp_query_lower_bound_general hT hr0 hgap alg hsolve
    have hT_gt : (κ - 2) * Real.log ε⁻¹ / 4 - 1 < (T : ℝ) :=
      Nat.sub_one_lt_floor ((κ - 2) * Real.log ε⁻¹ / 4)
    have hcast : (T : ℝ) ≤ 2 * (alg.queries : ℝ) := by exact_mod_cast hT_le_2Q
    linarith

/-- **Literal-`r = ε^{1/T}` QLSP query lower bound at precision `ε / 4`** (Appendix A, L801):
using the paper's literal scaling `r = ε^{1/T}` together with precision `ε / 4` (`0 < ε ≤ 1`)
yields `T ≤ 2 * alg.queries` for every `BlockEncodingQueryAlg`. -/
theorem qlsp_query_lower_bound_literal_rpow {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {W : Type*} [Fintype W] [DecidableEq W]
    (alg : BlockEncodingQueryAlg (Bool × Fin (3 * T) × Bool) W)
    (hsolve : ∀ x : Fin T → Bool, ∃ junk : EuclideanSpace ℂ W, ‖junk‖ = 1 ∧
      ‖alg.run (hhlBlockEncoding hT (ε ^ (1 / (T : ℝ))) x) alg.queries -
        WithLp.toLp 2 (fun p : (Bool × Fin (3 * T) × Bool) × W ↦
          if p.1.1 = false then
            (hhlSolutionState (parityUnitaries x) (ε ^ (1 / (T : ℝ)))
              (Cslib.Quantum.ket false)).ofLp p.1.2 * junk.ofLp p.2
          else 0)‖ ≤ ε / 4) :
    T ≤ 2 * alg.queries := by
  have hr0 : 0 ≤ ε ^ (1 / (T : ℝ)) := (Real.rpow_pos_of_pos hε0 _).le
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hr2 : (ε ^ (1 / (T : ℝ))) ^ (2 * T) = ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    have hexp : 1 / (T : ℝ) * ((2 * T : ℕ) : ℝ) = 2 := by push_cast; field_simp [hTne]
    rw [hexp, Real.rpow_two]
  have hr4 : (ε ^ (1 / (T : ℝ))) ^ (4 * T) = ε ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    have hexp : 1 / (T : ℝ) * ((4 * T : ℕ) : ℝ) = 4 := by push_cast; field_simp [hTne]
    rw [hexp]; norm_cast
  have hgap :
      2 * (ε / 4) < Real.sqrt ((ε ^ (1 / (T : ℝ))) ^ (2 * T) /
        (1 + (ε ^ (1 / (T : ℝ))) ^ (2 * T) + (ε ^ (1 / (T : ℝ))) ^ (4 * T))) := by
    rw [hr2, hr4]
    refine (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hε4 : ε ^ 4 ≤ 1 := by nlinarith
    have hpoly : 1 + ε ^ 2 + ε ^ 4 ≤ 3 := by linarith
    have hmul : (2 * (ε / 4)) ^ 2 * (1 + ε ^ 2 + ε ^ 4) ≤ (3 / 4) * ε ^ 2 := by
      nlinarith [sq_nonneg ε]
    nlinarith [sq_pos_of_pos hε0]
  exact qlsp_query_lower_bound_general hT hr0 hgap alg hsolve

/-- **Unconditional non-degenerate witness** for `qlsp_omega_kappa_log_inv_eps`: at `κ = 10` and
`ε = 1 / 6`, the hard QLSP instance family has `T ≥ 3`, `‖A_x‖ ≤ 1`, `κ(A_x) ≤ 10`, and forces
at least `2` block-encoding queries. -/
theorem qlsp_lower_bound_nondegenerate_witness :
    let κ : ℝ := 10
    let ε : ℝ := 1 / 6
    let T := Nat.floor ((κ - 2) * Real.log ε⁻¹ / 4)
    3 ≤ T ∧ ∃ hT : 0 < T,
      ∀ x : Fin T → Bool,
        ‖hhlNormMatrix (clockUnitary hT (parityUnitaries x)) (ε ^ (1 / (2 * (T : ℝ))))‖ ≤ 1 ∧
        TauCeti.conditionNumber
          (hhlNormMatrix (clockUnitary hT (parityUnitaries x)) (ε ^ (1 / (2 * (T : ℝ))))) ≤ κ := by
  intro κ ε T
  have hlog6 : (3 : ℝ) / 2 < Real.log 6 := by
    have hpow : Real.exp 3 < 36 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 ^ 2 := by
        rw [← pow_succ', ← Real.exp_nat_mul]; norm_num
      rw [h3]
      nlinarith [Real.exp_pos 1]
    have h2 : Real.exp (3 / 2) < 6 := by
      refine (sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mp ?_
      have : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]; linarith
    calc
      (3 : ℝ) / 2 = Real.log (Real.exp (3 / 2)) := (Real.log_exp _).symm
      _ < Real.log 6 := Real.log_lt_log (Real.exp_pos _) h2
  have hge3 : (3 : ℝ) ≤ (κ - 2) * Real.log ε⁻¹ / 4 := by
    have hinv : ε⁻¹ = 6 := by norm_num [ε]
    rw [hinv]; simp only [κ]; linarith
  have hT3 : 3 ≤ T := Nat.le_floor hge3
  obtain ⟨hT, hinst, _⟩ := qlsp_omega_kappa_log_inv_eps.{0} (κ := 10) (ε := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hT3, hT, fun x ↦ ⟨(hinst x).1, (hinst x).2.1⟩⟩

end Papers.arxiv_2312_07690
