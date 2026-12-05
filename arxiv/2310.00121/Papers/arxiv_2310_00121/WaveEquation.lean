module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Arseniev, Dmitry Guskov, Richik
   Sengupta, Jacob Biamonte, Igor Zacharov, "Tridiagonal matrix decomposition for Hamiltonian
   simulation on a quantum computer", arXiv:2310.00121, https://arxiv.org/abs/2310.00121, DOI:
   https://doi.org/10.1103/PhysRevA.109.052629. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00121.Simulation
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Wave Equation Example and Concrete Non-Vacuity Witnesses

This module formalizes Section 6 of `arXiv:2310.00121`, together with
concrete non-degenerate intended-domain witnesses verifying joint satisfiability of the
hypotheses of Theorems 1–2 and Corollaries 2–3.

## Main definitions

- `waveMatrix`: the `2^n × 2^n` real upper-bidiagonal matrix `B_{N × N}` encoding the
  1D variable-speed wave equation with Dirichlet boundary conditions (`main.tex:466-477`).
- `waveHamiltonian`: the `2^(n+1) × 2^(n+1)` Hermitian Hamiltonian
  `H = (1 / h) [[0, B], [B†, 0]]` (`\label{eq:hamil_wave}`, `main.tex:442-447`).
- `witnessTridiag`, `witnessSymTridiag`: concrete non-degenerate `4 × 4` (`n = 2`) real
  tridiagonal and real symmetric tridiagonal matrices witnessing joint non-vacuity.

## Main results

- `waveMatrix_isTridiagonal`, `waveHamiltonian_isHermitian`: tridiagonality of `B_{N × N}`
  and Hermiticity of `H`.
- `waveMatrix_laplacian_interior`: `-B B^T` reproduces the discretized variable-speed
  Laplacian `(c^2 u_x)_x` with Dirichlet boundary conditions (`main.tex:464`).
- `pauliCoeff_waveMatrix_zero`, `pauliCoeff_waveMatrix_selector`: exact Pauli decomposition
  coefficients `\label{eq:alpha_B_wave}` (`main.tex:480-485`).
- `waveHamiltonian_opNorm_le`: operator-norm bound `‖H‖ ≤ |2 c_max / h|` (`main.tex:490`).
- `witness_tridiag_nonvacuous`, `witness_symTridiag_nonvacuous`, `witness_wave_nonvacuous`:
  concrete non-degenerate intended-domain joint non-vacuity theorems.
-/

public section

namespace Papers.arxiv_2310_00121

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix

/-! ### Discretized 1D wave equation matrix and Hamiltonian (Section 6) -/

/-- The `2^n × 2^n` real tridiagonal (upper-bidiagonal) matrix `B_{N × N}` for the 1D wave
equation with variable speed `c_1, …, c_N` and Dirichlet boundary conditions
(`main.tex:466-477`). Interior row `k ∈ {1, …, 2^n - 2}` has diagonal entry `-c_{k+1}` and
superdiagonal entry `c_{k+2}`; boundary rows `0` and `2^n - 1` vanish. -/
def waveMatrix (n : ℕ) (c : ℕ → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun i j ↦
    if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < 2 ^ n then
      if j = i then -c ((i : ℕ) + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then c ((i : ℕ) + 2)
      else 0
    else 0

/-- The `2^(n+1) × 2^(n+1)` wave-equation Hamiltonian
`H = (1 / h) [[0, B], [B†, 0]]` (`\label{eq:hamil_wave}`, `main.tex:442-447`). -/
noncomputable def waveHamiltonian (n : ℕ) (h : ℝ) (c : ℕ → ℝ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  ((h : ℂ)⁻¹) • symmetrizedMatrix ((waveMatrix n c).map Complex.ofReal)

theorem waveMatrix_isTridiagonal (n : ℕ) (c : ℕ → ℝ) : IsTridiagonal (waveMatrix n c) := by
  rw [isTridiagonal_iff]
  intro i j hij
  simp only [waveMatrix, Matrix.of_apply]
  have h1 : j ≠ i := fun h ↦ by subst h; omega
  have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  split_ifs <;> rfl

theorem waveHamiltonian_isHermitian (n : ℕ) (h : ℝ) (c : ℕ → ℝ) :
    (waveHamiltonian n h c).IsHermitian := by
  rw [Matrix.IsHermitian, waveHamiltonian, conjTranspose_smul,
    (symmetrizedMatrix_isHermitian _).eq]
  congr 1
  simp

/-- Discretized variable-speed Laplacian identity (`main.tex:464`): on any interior row
`1 ≤ i ≤ 2^n - 2`, the matrix `-B B^T` has diagonal entry `-(c_{i+1}^2 + c_{i+2}^2)`,
superdiagonal entry `c_{i+2}^2` (when `i + 2 < 2^n`), subdiagonal entry `c_{i+1}^2`
(when `2 ≤ i`), and zero elsewhere. -/
theorem waveMatrix_laplacian_interior (n : ℕ) (c : ℕ → ℝ) {i : Fin (2 ^ n)}
    (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 1 < 2 ^ n) (j : Fin (2 ^ n)) :
    (-(waveMatrix n c * (waveMatrix n c)ᵀ)) i j =
      if j = i then -(c ((i : ℕ) + 1) ^ 2 + c ((i : ℕ) + 2) ^ 2)
      else if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) + 1 < 2 ^ n then c ((i : ℕ) + 2) ^ 2
      else if (i : ℕ) = (j : ℕ) + 1 ∧ 1 ≤ (j : ℕ) then c ((i : ℕ) + 1) ^ 2
      else 0 := by
  let i1 : Fin (2 ^ n) := ⟨(i : ℕ) + 1, hi2⟩
  have hi_ne : i ≠ i1 := fun h ↦ by
    have := congr_arg Fin.val h; dsimp [i1] at this; omega
  have hrow_supp : ∀ k : Fin (2 ^ n), k ∉ ({i, i1} : Finset (Fin (2 ^ n))) →
      waveMatrix n c i k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk1 : k ≠ i := hk.1
    have hk2 : (k : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [waveMatrix, hi1, hi2, hk1, hk2]
  have hmul : (waveMatrix n c * (waveMatrix n c)ᵀ) i j =
      waveMatrix n c i i * waveMatrix n c j i +
        waveMatrix n c i i1 * waveMatrix n c j i1 := by
    rw [Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ {i, i1}) fun k _ hk ↦ by
        rw [hrow_supp k hk, zero_mul],
      Finset.sum_pair hi_ne]
    simp [transpose_apply]
  have hBii : waveMatrix n c i i = -c ((i : ℕ) + 1) := by
    simp [waveMatrix, hi1, hi2]
  have hBii1 : waveMatrix n c i i1 = c ((i : ℕ) + 2) := by
    simp [waveMatrix, hi1, hi2, i1, hi_ne.symm]
  rw [Matrix.neg_apply, hmul, hBii, hBii1]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, hBii, hBii1]
    ring
  · rw [ite_eq_right hji]
    by_cases hsup : (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) + 1 < 2 ^ n
    · rw [ite_eq_left hsup]
      have hjeq : j = i1 := Fin.ext hsup.1
      have hBji : waveMatrix n c j i = 0 := by
        simp only [waveMatrix, Matrix.of_apply]
        have hne1 : i ≠ j := Ne.symm hji
        have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        split_ifs <;> rfl
      have hBji1 : waveMatrix n c j i1 = -c ((i : ℕ) + 2) := by
        rw [hjeq]
        simp only [waveMatrix, Matrix.of_apply, i1]
        have hcond : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 + 1 < 2 ^ n := ⟨by omega, by omega⟩
        rw [ite_eq_left hcond]
        simp
      rw [hBji, hBji1]
      ring
    · rw [ite_eq_right hsup]
      by_cases hsub : (i : ℕ) = (j : ℕ) + 1 ∧ 1 ≤ (j : ℕ)
      · rw [ite_eq_left hsub]
        have hBji : waveMatrix n c j i = c ((i : ℕ) + 1) := by
          simp only [waveMatrix, Matrix.of_apply]
          have hcond : 1 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < 2 ^ n := ⟨hsub.2, by omega⟩
          have hne1 : i ≠ j := Ne.symm hji
          rw [ite_eq_left hcond, ite_eq_right hne1, ite_eq_left hsub.1]
          congr 1; omega
        have hBji1 : waveMatrix n c j i1 = 0 := by
          simp only [waveMatrix, Matrix.of_apply, i1]
          have hne1 : (⟨(i : ℕ) + 1, hi2⟩ : Fin (2 ^ n)) ≠ j :=
            fun h ↦ by have := congr_arg Fin.val h; dsimp only at this; omega
          have hne2 : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := by omega
          split_ifs <;> rfl
        rw [hBji, hBji1]
        ring
      · rw [ite_eq_right hsub]
        have hBji : waveMatrix n c j i = 0 := by
          simp only [waveMatrix, Matrix.of_apply]
          split_ifs with hc1 hc2 hc3
          · exact (hji hc2.symm).elim
          · exact (hsub ⟨hc3, hc1.1⟩).elim
          · rfl
          · rfl
        have hBji1 : waveMatrix n c j i1 = 0 := by
          simp only [waveMatrix, Matrix.of_apply, i1]
          split_ifs with hc1 hc2 hc3
          · exact (hsup ⟨congr_arg Fin.val hc2.symm, hc1.2⟩).elim
          · exfalso
            have : (i : ℕ) + 1 = (j : ℕ) + 1 := hc3
            exact hji (Fin.ext (by omega))
          · rfl
          · rfl
        rw [hBji, hBji1]
        ring

/-! ### Exact wave-equation Pauli coefficients (`\label{eq:alpha_B_wave}`, `main.tex:480-485`) -/

/-- Exact diagonal Pauli coefficient formula for the wave matrix (`\label{eq:alpha_B_wave}`,
`main.tex:481`):
`β_{0, z}(B) = - ∑_{k=1}^{2^n - 2} (-1)^(z · BIN(k)) c_{k+1}`. -/
theorem pauliCoeff_waveMatrix_zero (n : ℕ) (c : ℕ → ℝ) (z : BitString n) :
    pauliCoeff ((waveMatrix n c).map Complex.ofReal) 0 z =
      - ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2 ^ n),
          (-1 : ℂ) ^ natDot z (binEncode n k) * (c ((k : ℕ) + 1) : ℂ) := by
  rw [pauliCoeff_diag_eq, ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.map_apply, waveMatrix, Matrix.of_apply, ite_true]
  split_ifs with hk
  · push_cast; ring
  · simp

/-- Exact off-diagonal Pauli coefficient formula for the wave matrix (`\label{eq:alpha_B_wave}`,
`main.tex:482`): for `1 ≤ m ≤ n`,
`β_{V_m^n, z}(B) = ∑_{k=1}^{2^n - 2} i^(V_m^n · z) (-1)^(z · BIN(k))`
`  * δ(BIN(k+1), BIN(k)̄^(V_m^n)) c_{k+2}`. -/
theorem pauliCoeff_waveMatrix_selector {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (c : ℕ → ℝ) (z : BitString n) :
    pauliCoeff ((waveMatrix n c).map Complex.ofReal) (selectorBits n m) z =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2 ^ n),
        if hk : (k : ℕ) + 1 < 2 ^ n then
          if binEncode n ⟨(k : ℕ) + 1, hk⟩ =
              bitStringPow (fun i ↦ !(binEncode n k i)) (selectorBits n m) then
            Complex.I ^ natDot (selectorBits n m) z *
              (-1 : ℂ) ^ natDot z (binEncode n k) * (c ((k : ℕ) + 2) : ℂ)
          else 0
        else 0 := by
  rw [pauliCoeff_eq_sum, ← Equiv.sum_comp (binEncode n), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [equivFin_binEncode]
  set q : Fin (2 ^ n) := BitString.equivFin n (binEncode n k + selectorBits n m)
  have hsel_ne0 : selectorBits n m ≠ 0 := by
    intro h0
    have hval := congr_fun h0 ⟨0, by omega⟩
    rw [selectorBits_apply] at hval
    have : 0 < m := by omega
    simp [this] at hval
  have hq_ne_k : q ≠ k := by
    intro hqk
    apply hsel_ne0
    have hbin : binEncode n k + selectorBits n m = binEncode n k := by
      have := congr_arg (binEncode n) hqk
      simpa [q, binEncode_equivFin] using this
    have := congr_arg (fun w ↦ binEncode n k + w) hbin
    simpa [← add_assoc, BitString.add_self] using this
  by_cases hint : 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2 ^ n
  · rw [ite_eq_left hint, dite_eq_left hint.2, bitStringPow_not_eq_add]
    simp only [Matrix.map_apply, waveMatrix, Matrix.of_apply, ite_eq_left hint,
      ite_eq_right hq_ne_k]
    by_cases hq1 : (q : ℕ) = (k : ℕ) + 1
    · have hqeq : q = ⟨(k : ℕ) + 1, hint.2⟩ := Fin.ext hq1
      have hbin : binEncode n ⟨(k : ℕ) + 1, hint.2⟩ = binEncode n k + selectorBits n m := by
        rw [← hqeq]; exact binEncode_equivFin _
      rw [ite_eq_left hq1, ite_eq_left hbin]
    · have hne : binEncode n ⟨(k : ℕ) + 1, hint.2⟩ ≠ binEncode n k + selectorBits n m := by
        intro heq
        apply hq1
        have hfin : (⟨(k : ℕ) + 1, hint.2⟩ : Fin (2 ^ n)) = q := by
          have := congr_arg (BitString.equivFin n) heq
          simpa [equivFin_binEncode, q] using this
        exact (congr_arg Fin.val hfin).symm
      rw [ite_eq_right hq1, ite_eq_right hne, Complex.ofReal_zero, mul_zero]
  · rw [ite_eq_right hint]
    simp only [Matrix.map_apply, waveMatrix, Matrix.of_apply, ite_eq_right hint,
      Complex.ofReal_zero, mul_zero]

/-! ### Operator-norm bound `‖H‖ ≤ |2 c_max / h|` (`main.tex:490`) -/

private theorem sum_norm_sq_waveMatrix_mulVec_le (n : ℕ) (c : ℕ → ℝ) (cmax : ℝ)
    (hc : ∀ k : ℕ, 2 ≤ k → k ≤ 2 ^ n → |c k| ≤ cmax)
    (v : Fin (2 ^ n) → ℂ) :
    ∑ i : Fin (2 ^ n), ‖(((waveMatrix n c).map Complex.ofReal) *ᵥ v) i‖ ^ 2 ≤
      (2 * cmax) ^ 2 * ∑ i : Fin (2 ^ n), ‖v i‖ ^ 2 := by
  have hrow : ∀ i : Fin (2 ^ n),
      ‖(((waveMatrix n c).map Complex.ofReal) *ᵥ v) i‖ ^ 2 ≤
        2 * cmax ^ 2 * (‖v i‖ ^ 2 +
          if h : (i : ℕ) + 1 < 2 ^ n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0) := by
    intro i
    by_cases hint : 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 < 2 ^ n
    · let i1 : Fin (2 ^ n) := ⟨(i : ℕ) + 1, hint.2⟩
      have hi_ne : i ≠ i1 := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [i1] at this; omega
      have hmv : (((waveMatrix n c).map Complex.ofReal) *ᵥ v) i =
          ((-c ((i : ℕ) + 1) : ℂ) * v i) + (c ((i : ℕ) + 2) : ℂ) * v i1 := by
        rw [Matrix.mulVec, dotProduct,
          ← Finset.sum_subset (Finset.subset_univ {i, i1}) fun k _ hk ↦ ?_,
          Finset.sum_pair hi_ne]
        · simp [waveMatrix, hint.1, hint.2, i1, hi_ne.symm]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk2 : (k : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hk.2 (Fin.ext h)
          simp [waveMatrix, hint.1, hint.2, hk.1, hk2]
      rw [hmv, dite_eq_left hint.2]
      have h1 : ‖(-c ((i : ℕ) + 1) : ℂ) * v i‖ ≤ cmax * ‖v i‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hc _ (by omega) (by omega)) (norm_nonneg _)
      have h2 : ‖(c ((i : ℕ) + 2) : ℂ) * v i1‖ ≤ cmax * ‖v i1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hc _ (by omega) (by omega)) (norm_nonneg _)
      have htri : ‖((-c ((i : ℕ) + 1) : ℂ) * v i) + (c ((i : ℕ) + 2) : ℂ) * v i1‖ ≤
          cmax * (‖v i‖ + ‖v i1‖) := by
        calc
          ‖((-c ((i : ℕ) + 1) : ℂ) * v i) + (c ((i : ℕ) + 2) : ℂ) * v i1‖
            ≤ ‖(-c ((i : ℕ) + 1) : ℂ) * v i‖ + ‖(c ((i : ℕ) + 2) : ℂ) * v i1‖ :=
              norm_add_le _ _
          _ ≤ cmax * ‖v i‖ + cmax * ‖v i1‖ := add_le_add h1 h2
          _ = cmax * (‖v i‖ + ‖v i1‖) := by ring
      have hsq :
          ‖((-c ((i : ℕ) + 1) : ℂ) * v i) + (c ((i : ℕ) + 2) : ℂ) * v i1‖ ^ 2 ≤
            (cmax * (‖v i‖ + ‖v i1‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2ab : (cmax * (‖v i‖ + ‖v i1‖)) ^ 2 ≤
          2 * cmax ^ 2 * (‖v i‖ ^ 2 + ‖v i1‖ ^ 2) := by
        have hnn : 0 ≤ cmax ^ 2 * (‖v i‖ - ‖v i1‖) ^ 2 := by positivity
        nlinarith
      exact hsq.trans h2ab
    · have hmv0 : (((waveMatrix n c).map Complex.ofReal) *ᵥ v) i = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [waveMatrix, hint]
      rw [hmv0, norm_zero, sq, zero_mul]
      have hnonneg : 0 ≤ ‖v i‖ ^ 2 +
          if h : (i : ℕ) + 1 < 2 ^ n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0 := by
        split_ifs <;> positivity
      positivity
  have hshift :
      ∑ i : Fin (2 ^ n), (if h : (i : ℕ) + 1 < 2 ^ n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0) ≤
        ∑ i : Fin (2 ^ n), ‖v i‖ ^ 2 := by
    let f : Fin (2 ^ n) → Fin (2 ^ n) := fun i ↦
      if h : (i : ℕ) + 1 < 2 ^ n then ⟨(i : ℕ) + 1, h⟩ else i
    let s : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i : Fin (2 ^ n) ↦ (i : ℕ) + 1 < 2 ^ n
    have hsum1 :
        ∑ i : Fin (2 ^ n), (if h : (i : ℕ) + 1 < 2 ^ n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0) =
          ∑ i ∈ s, ‖v (f i)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : (i : ℕ) + 1 < 2 ^ n
      · rw [dite_eq_left h, ite_eq_left h]
        simp [f, h]
      · rw [dite_eq_right h, ite_eq_right h]
    have hinj : Set.InjOn f (s : Set (Fin (2 ^ n))) := by
      intro a ha b hb hab
      have ha1 : (a : ℕ) + 1 < 2 ^ n := (Finset.mem_filter.mp ha).2
      have hb1 : (b : ℕ) + 1 < 2 ^ n := (Finset.mem_filter.mp hb).2
      simp only [f, dite_eq_left ha1, dite_eq_left hb1] at hab
      have hval := congr_arg Fin.val hab
      dsimp only at hval
      exact Fin.ext (by omega)
    rw [hsum1, ← Finset.sum_image (f := fun x ↦ ‖v x‖ ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ by positivity
  calc
    ∑ i : Fin (2 ^ n), ‖(((waveMatrix n c).map Complex.ofReal) *ᵥ v) i‖ ^ 2
      ≤ ∑ i : Fin (2 ^ n), 2 * cmax ^ 2 * (‖v i‖ ^ 2 +
          if h : (i : ℕ) + 1 < 2 ^ n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = 2 * cmax ^ 2 * ((∑ i : Fin (2 ^ n), ‖v i‖ ^ 2) +
          ∑ i : Fin (2 ^ n), if h : (i : ℕ) + 1 < 2 ^ n then ‖v ⟨(i : ℕ) + 1, h⟩‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * cmax ^ 2 * ((∑ i : Fin (2 ^ n), ‖v i‖ ^ 2) + ∑ i : Fin (2 ^ n), ‖v i‖ ^ 2) := by
        gcongr
    _ = (2 * cmax) ^ 2 * ∑ i : Fin (2 ^ n), ‖v i‖ ^ 2 := by ring

private theorem sum_norm_sq_waveMatrix_conjTranspose_mulVec_le (n : ℕ) (c : ℕ → ℝ) (cmax : ℝ)
    (hcmax : 0 ≤ cmax) (hc : ∀ k : ℕ, 2 ≤ k → k ≤ 2 ^ n → |c k| ≤ cmax)
    (v : Fin (2 ^ n) → ℂ) :
    ∑ j : Fin (2 ^ n), ‖((((waveMatrix n c).map Complex.ofReal)ᴴ) *ᵥ v) j‖ ^ 2 ≤
      (2 * cmax) ^ 2 * ∑ j : Fin (2 ^ n), ‖v j‖ ^ 2 := by
  have hrow : ∀ j : Fin (2 ^ n),
      ‖((((waveMatrix n c).map Complex.ofReal)ᴴ) *ᵥ v) j‖ ^ 2 ≤
        2 * cmax ^ 2 * (‖v j‖ ^ 2 +
          if h : 1 ≤ (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) := by
    intro j
    have hdiag_le : ‖(((waveMatrix n c).map Complex.ofReal)ᴴ) j j * v j‖ ≤ cmax * ‖v j‖ := by
      rw [conjTranspose_apply, Matrix.map_apply, waveMatrix, Matrix.of_apply]
      by_cases hc1 : 1 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < 2 ^ n
      · rw [ite_eq_left hc1, ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul_of_nonneg_right (hc _ (by omega) (by omega)) (norm_nonneg _)
      · rw [ite_eq_right hc1]
        simp only [Complex.ofReal_zero, star_zero, zero_mul, norm_zero]
        positivity
    by_cases hj1 : 1 ≤ (j : ℕ)
    · rw [dite_eq_left hj1]
      let j0 : Fin (2 ^ n) := ⟨(j : ℕ) - 1, by omega⟩
      have hj_ne : j ≠ j0 := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [j0] at this; omega
      have hmv : ((((waveMatrix n c).map Complex.ofReal)ᴴ) *ᵥ v) j =
          (((waveMatrix n c).map Complex.ofReal)ᴴ) j j * v j +
            (((waveMatrix n c).map Complex.ofReal)ᴴ) j j0 * v j0 := by
        rw [Matrix.mulVec, dotProduct,
          ← Finset.sum_subset (Finset.subset_univ {j, j0}) fun k _ hk ↦ ?_,
          Finset.sum_pair hj_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hkj : j ≠ k := Ne.symm hk.1
        have hk0 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk.2 (Fin.ext (by dsimp [j0]; omega))
        rw [conjTranspose_apply, Matrix.map_apply, waveMatrix, Matrix.of_apply]
        by_cases h1 : 1 ≤ (k : ℕ) ∧ (k : ℕ) + 1 < 2 ^ n
        · rw [ite_eq_left h1, ite_eq_right hkj, ite_eq_right hk0]
          simp
        · rw [ite_eq_right h1]
          simp
      have hsub_le : ‖(((waveMatrix n c).map Complex.ofReal)ᴴ) j j0 * v j0‖ ≤
          cmax * ‖v j0‖ := by
        rw [conjTranspose_apply, Matrix.map_apply, waveMatrix, Matrix.of_apply]
        by_cases h1 : 1 ≤ (j0 : ℕ) ∧ (j0 : ℕ) + 1 < 2 ^ n
        · have hj1eq : (j : ℕ) = (j0 : ℕ) + 1 := by dsimp [j0]; omega
          rw [ite_eq_left h1, ite_eq_right hj_ne, ite_eq_left hj1eq, Complex.star_def,
            Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hc _ (by dsimp [j0]; omega) (by dsimp [j0]; omega))
            (norm_nonneg _)
        · rw [ite_eq_right h1]
          simp only [Complex.ofReal_zero, star_zero, zero_mul, norm_zero]
          positivity
      rw [hmv]
      have htri : ‖(((waveMatrix n c).map Complex.ofReal)ᴴ) j j * v j +
          (((waveMatrix n c).map Complex.ofReal)ᴴ) j j0 * v j0‖ ≤
          cmax * (‖v j‖ + ‖v j0‖) := by
        calc
          ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ cmax * ‖v j‖ + cmax * ‖v j0‖ := add_le_add hdiag_le hsub_le
          _ = cmax * (‖v j‖ + ‖v j0‖) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2ab : (cmax * (‖v j‖ + ‖v j0‖)) ^ 2 ≤
          2 * cmax ^ 2 * (‖v j‖ ^ 2 + ‖v j0‖ ^ 2) := by
        have hnn : 0 ≤ cmax ^ 2 * (‖v j‖ - ‖v j0‖) ^ 2 := by positivity
        nlinarith
      exact hsq.trans h2ab
    · rw [dite_eq_right hj1, add_zero]
      have hmv0 : ((((waveMatrix n c).map Complex.ofReal)ᴴ) *ᵥ v) j = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [conjTranspose_apply, Matrix.map_apply, waveMatrix, Matrix.of_apply]
        split_ifs with h1 h2 h3
        · omega
        · omega
        · simp
        · simp
      rw [hmv0, norm_zero, sq, zero_mul]
      positivity
  have hshift :
      ∑ j : Fin (2 ^ n), (if h : 1 ≤ (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) ≤
        ∑ j : Fin (2 ^ n), ‖v j‖ ^ 2 := by
    let f : Fin (2 ^ n) → Fin (2 ^ n) := fun j ↦
      if h : 1 ≤ (j : ℕ) then ⟨(j : ℕ) - 1, by omega⟩ else j
    let s : Finset (Fin (2 ^ n)) := Finset.univ.filter fun j : Fin (2 ^ n) ↦ 1 ≤ (j : ℕ)
    have hsum1 :
        ∑ j : Fin (2 ^ n), (if h : 1 ≤ (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) =
          ∑ j ∈ s, ‖v (f j)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : 1 ≤ (j : ℕ)
      · rw [dite_eq_left h, ite_eq_left h]
        simp [f, h]
      · rw [dite_eq_right h, ite_eq_right h]
    have hinj : Set.InjOn f (s : Set (Fin (2 ^ n))) := by
      intro a ha b hb hab
      have ha1 : 1 ≤ (a : ℕ) := (Finset.mem_filter.mp ha).2
      have hb1 : 1 ≤ (b : ℕ) := (Finset.mem_filter.mp hb).2
      simp only [f, dite_eq_left ha1, dite_eq_left hb1] at hab
      have hval := congr_arg Fin.val hab
      dsimp only at hval
      exact Fin.ext (by omega)
    rw [hsum1, ← Finset.sum_image (f := fun x ↦ ‖v x‖ ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ by positivity
  calc
    ∑ j : Fin (2 ^ n), ‖((((waveMatrix n c).map Complex.ofReal)ᴴ) *ᵥ v) j‖ ^ 2
      ≤ ∑ j : Fin (2 ^ n), 2 * cmax ^ 2 * (‖v j‖ ^ 2 +
          if h : 1 ≤ (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun j _ ↦ hrow j
    _ = 2 * cmax ^ 2 * ((∑ j : Fin (2 ^ n), ‖v j‖ ^ 2) +
          ∑ j : Fin (2 ^ n), if h : 1 ≤ (j : ℕ) then ‖v ⟨(j : ℕ) - 1, by omega⟩‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * cmax ^ 2 * ((∑ j : Fin (2 ^ n), ‖v j‖ ^ 2) + ∑ j : Fin (2 ^ n), ‖v j‖ ^ 2) := by
        gcongr
    _ = (2 * cmax) ^ 2 * ∑ j : Fin (2 ^ n), ‖v j‖ ^ 2 := by ring

/-- **Operator-norm bound for the wave-equation Hamiltonian** (`main.tex:490`):
if `h ≠ 0`, `0 ≤ c_max`, and `|c_k| ≤ c_max` for `2 ≤ k ≤ 2^n`, then
`‖H‖ ≤ |2 c_max / h|` in the Euclidean `L²` operator norm. -/
theorem waveHamiltonian_opNorm_le (n : ℕ) {h cmax : ℝ} (hcmax : 0 ≤ cmax)
    (c : ℕ → ℝ) (hc : ∀ k : ℕ, 2 ≤ k → k ≤ 2 ^ n → |c k| ≤ cmax) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (waveHamiltonian n h c)‖ ≤ |2 * cmax / h| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  by_cases hh : h = 0
  · subst hh
    have hH0 : waveHamiltonian n 0 c = 0 := by simp [waveHamiltonian]
    simp [hH0]
  have hnorm_sq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (waveHamiltonian n h c) v‖ ^ 2 ≤
        (|2 * cmax / h| * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [sq_abs]
    let vTop : Fin (2 ^ n) → ℂ := fun i ↦ v.ofLp (symBlockEquiv n (false, i))
    let vBot : Fin (2 ^ n) → ℂ := fun i ↦ v.ofLp (symBlockEquiv n (true, i))
    let B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (waveMatrix n c).map Complex.ofReal
    have hsplit_v :
        ∑ r : Fin (2 ^ (n + 1)), ‖v.ofLp r‖ ^ 2 =
          (∑ i : Fin (2 ^ n), ‖vTop i‖ ^ 2) + ∑ i : Fin (2 ^ n), ‖vBot i‖ ^ 2 := by
      rw [← Equiv.sum_comp (symBlockEquiv n), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hmv_top : ∀ i : Fin (2 ^ n),
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (waveHamiltonian n h c) v).ofLp
            (symBlockEquiv n (false, i)) =
          ((h : ℂ)⁻¹) * (B *ᵥ vBot) i := by
      intro i
      change (waveHamiltonian n h c *ᵥ v.ofLp) (symBlockEquiv n (false, i)) = _
      rw [waveHamiltonian, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
      change (symmetrizedMatrix B *ᵥ v.ofLp) (symBlockEquiv n (false, i)) = (B *ᵥ vBot) i
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (symBlockEquiv n),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have h1 : ∀ j : Fin (2 ^ n),
          symmetrizedMatrix B (symBlockEquiv n (false, i)) (symBlockEquiv n (false, j)) = 0 := by
        intro j
        have hre := congr_fun (congr_fun (symmetrizedMatrix_reindex_eq_kronecker B) (false, i))
          (false, j)
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, matrixE12_apply,
          matrixE21_apply] using hre
      have h2 : ∀ j : Fin (2 ^ n),
          symmetrizedMatrix B (symBlockEquiv n (false, i)) (symBlockEquiv n (true, j)) =
            B i j := by
        intro j
        have hre := congr_fun (congr_fun (symmetrizedMatrix_reindex_eq_kronecker B) (false, i))
          (true, j)
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, matrixE12_apply,
          matrixE21_apply] using hre
      simp [h1, h2, Matrix.mulVec, dotProduct, vBot]
    have hmv_bot : ∀ i : Fin (2 ^ n),
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (waveHamiltonian n h c) v).ofLp
            (symBlockEquiv n (true, i)) =
          ((h : ℂ)⁻¹) * (Bᴴ *ᵥ vTop) i := by
      intro i
      change (waveHamiltonian n h c *ᵥ v.ofLp) (symBlockEquiv n (true, i)) = _
      rw [waveHamiltonian, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
      change (symmetrizedMatrix B *ᵥ v.ofLp) (symBlockEquiv n (true, i)) = (Bᴴ *ᵥ vTop) i
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (symBlockEquiv n),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have h1 : ∀ j : Fin (2 ^ n),
          symmetrizedMatrix B (symBlockEquiv n (true, i)) (symBlockEquiv n (false, j)) =
            Bᴴ i j := by
        intro j
        have hre := congr_fun (congr_fun (symmetrizedMatrix_reindex_eq_kronecker B) (true, i))
          (false, j)
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, matrixE12_apply,
          matrixE21_apply] using hre
      have h2 : ∀ j : Fin (2 ^ n),
          symmetrizedMatrix B (symBlockEquiv n (true, i)) (symBlockEquiv n (true, j)) = 0 := by
        intro j
        have hre := congr_fun (congr_fun (symmetrizedMatrix_reindex_eq_kronecker B) (true, i))
          (true, j)
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, matrixE12_apply,
          matrixE21_apply] using hre
      simp [h1, h2, Matrix.mulVec, dotProduct, vTop]
    rw [← Equiv.sum_comp (symBlockEquiv n), Fintype.sum_prod_type, Fintype.sum_bool,
      hsplit_v]
    simp_rw [hmv_top, hmv_bot, norm_mul, mul_pow, ← Finset.mul_sum]
    have hnorm_inv : ‖((h : ℂ)⁻¹)‖ ^ 2 = (h ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    rw [hnorm_inv, ← mul_add]
    have htop := sum_norm_sq_waveMatrix_mulVec_le n c cmax hc vBot
    have hbot := sum_norm_sq_waveMatrix_conjTranspose_mulVec_le n c cmax hcmax hc vTop
    have hsum_le :
        (∑ i : Fin (2 ^ n), ‖(Bᴴ *ᵥ vTop) i‖ ^ 2) + ∑ i : Fin (2 ^ n), ‖(B *ᵥ vBot) i‖ ^ 2 ≤
          (2 * cmax) ^ 2 * ((∑ i : Fin (2 ^ n), ‖vTop i‖ ^ 2) +
            ∑ i : Fin (2 ^ n), ‖vBot i‖ ^ 2) := by
      calc
        _ ≤ (2 * cmax) ^ 2 * (∑ i : Fin (2 ^ n), ‖vTop i‖ ^ 2) +
              (2 * cmax) ^ 2 * (∑ i : Fin (2 ^ n), ‖vBot i‖ ^ 2) := add_le_add hbot htop
        _ = _ := by ring
    calc
      (h ^ 2)⁻¹ * ((∑ i : Fin (2 ^ n), ‖(Bᴴ *ᵥ vTop) i‖ ^ 2) +
          ∑ i : Fin (2 ^ n), ‖(B *ᵥ vBot) i‖ ^ 2)
        ≤ (h ^ 2)⁻¹ * ((2 * cmax) ^ 2 * ((∑ i : Fin (2 ^ n), ‖vTop i‖ ^ 2) +
            ∑ i : Fin (2 ^ n), ‖vBot i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * cmax / h) ^ 2 * ((∑ i : Fin (2 ^ n), ‖vTop i‖ ^ 2) +
            ∑ i : Fin (2 ^ n), ‖vBot i‖ ^ 2) := by
          rw [div_pow, div_eq_mul_inv]
          ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (waveHamiltonian n h c) v),
    mul_nonneg (abs_nonneg (2 * cmax / h)) (norm_nonneg v)]

/-! ### Concrete non-degenerate joint non-vacuity witnesses (`n = 2`) -/

/-- Non-degenerate `4 × 4` (`n = 2`) non-symmetric real tridiagonal matrix with diagonal
`1, 2, 3, 4`, superdiagonal `1, 2, 3`, and subdiagonal `4, 5, 6`. -/
def witnessTridiag : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (i : ℕ) + 1
    else if (j : ℕ) = (i : ℕ) + 1 then (i : ℕ) + 1
    else if (i : ℕ) = (j : ℕ) + 1 then (j : ℕ) + 4
    else 0

/-- Non-degenerate `4 × 4` (`n = 2`) real symmetric tridiagonal matrix with diagonal
`1, 2, 3, 4` and off-diagonals `2, 3, 5`. -/
def witnessSymTridiag : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (i : ℕ) + 1
    else if (j : ℕ) = (i : ℕ) + 1 then (i : ℕ) + 2
    else if (i : ℕ) = (j : ℕ) + 1 then (j : ℕ) + 2
    else 0

/-- Joint non-vacuity witness for Theorems 1–2 and Corollary 3 on a concrete non-degenerate
`4 × 4` non-symmetric real tridiagonal matrix (`n = 2`). -/
theorem witness_tridiag_nonvacuous :
    IsTridiagonal witnessTridiag ∧
      ¬witnessTridiag.IsSymm ∧
      pauliCoeff (witnessTridiag.map Complex.ofReal) (selectorBits 2 0) 0 ≠ 0 ∧
      pauliCoeff (witnessTridiag.map Complex.ofReal) (selectorBits 2 1) 0 ≠ 0 ∧
      pauliCoeff (witnessTridiag.map Complex.ofReal) (selectorBits 2 2) 0 ≠ 0 ∧
      (pauliSupport (symmetrizedMatrix (witnessTridiag.map Complex.ofReal))).card =
        (pauliSupport (witnessTridiag.map Complex.ofReal)).card ∧
      (pauliSupport (symmetrizedMatrix (witnessTridiag.map Complex.ofReal))).card ≤ 12 := by
  have htri : IsTridiagonal witnessTridiag := by
    rw [isTridiagonal_iff]
    intro i j hij
    simp only [witnessTridiag, Matrix.of_apply]
    have h0 : i ≠ j := fun h ↦ by subst h; omega
    have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
    have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  have hnsymm : ¬witnessTridiag.IsSymm := by
    intro hs
    have h01 := congr_fun (congr_fun hs.eq ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [transpose_apply, witnessTridiag] at h01
  have huniv4 : (Finset.univ : Finset (Fin (2 ^ 2))) = {0, 1, 2, 3} := by decide
  have hc0 : pauliCoeff (witnessTridiag.map Complex.ofReal) (selectorBits 2 0) 0 ≠ 0 := by
    rw [selectorBits_zero, pauliCoeff_diag_eq, huniv4]
    simp [witnessTridiag]
    norm_num
  have hc1 : pauliCoeff (witnessTridiag.map Complex.ofReal) (selectorBits 2 1) 0 ≠ 0 := by
    rw [pauliCoeff_eq_sum]
    have hsum :
        (∑ p : BitString 2,
            Complex.I ^ natDot (selectorBits 2 1) 0 * (-1 : ℂ) ^ natDot 0 p *
              (witnessTridiag.map Complex.ofReal) (BitString.equivFin 2 p)
                (BitString.equivFin 2 (p + selectorBits 2 1))) = 14 := by
      rw [← Equiv.sum_comp (binEncode 2), huniv4]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
        natDot_zero_right, natDot_zero_left, pow_zero, one_mul, equivFin_binEncode,
        Matrix.map_apply, witnessTridiag, Matrix.of_apply,
        (by decide : (0 : Fin (2 ^ 2)) ≠ 1), (by decide : (0 : Fin (2 ^ 2)) ≠ 2),
        (by decide : (0 : Fin (2 ^ 2)) ≠ 3), (by decide : (1 : Fin (2 ^ 2)) ≠ 2),
        (by decide : (1 : Fin (2 ^ 2)) ≠ 3), (by decide : (2 : Fin (2 ^ 2)) ≠ 3),
        or_self, not_false_eq_true]
      have h0 : BitString.equivFin 2 (binEncode 2 0 + selectorBits 2 1) = 1 := by decide
      have h1 : BitString.equivFin 2 (binEncode 2 1 + selectorBits 2 1) = 0 := by decide
      have h2 : BitString.equivFin 2 (binEncode 2 2 + selectorBits 2 1) = 3 := by decide
      have h3 : BitString.equivFin 2 (binEncode 2 3 + selectorBits 2 1) = 2 := by decide
      rw [h0, h1, h2, h3]
      norm_num
    rw [hsum]
    norm_num
  have hc2 : pauliCoeff (witnessTridiag.map Complex.ofReal) (selectorBits 2 2) 0 ≠ 0 := by
    rw [pauliCoeff_eq_sum]
    have hsum :
        (∑ p : BitString 2,
            Complex.I ^ natDot (selectorBits 2 2) 0 * (-1 : ℂ) ^ natDot 0 p *
              (witnessTridiag.map Complex.ofReal) (BitString.equivFin 2 p)
                (BitString.equivFin 2 (p + selectorBits 2 2))) = 7 := by
      rw [← Equiv.sum_comp (binEncode 2), huniv4]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
        natDot_zero_right, natDot_zero_left, pow_zero, one_mul, equivFin_binEncode,
        Matrix.map_apply, witnessTridiag, Matrix.of_apply,
        (by decide : (0 : Fin (2 ^ 2)) ≠ 1), (by decide : (0 : Fin (2 ^ 2)) ≠ 2),
        (by decide : (0 : Fin (2 ^ 2)) ≠ 3), (by decide : (1 : Fin (2 ^ 2)) ≠ 2),
        (by decide : (1 : Fin (2 ^ 2)) ≠ 3), (by decide : (2 : Fin (2 ^ 2)) ≠ 3),
        or_self, not_false_eq_true]
      have h0 : BitString.equivFin 2 (binEncode 2 0 + selectorBits 2 2) = 3 := by decide
      have h1 : BitString.equivFin 2 (binEncode 2 1 + selectorBits 2 2) = 2 := by decide
      have h2 : BitString.equivFin 2 (binEncode 2 2 + selectorBits 2 2) = 1 := by decide
      have h3 : BitString.equivFin 2 (binEncode 2 3 + selectorBits 2 2) = 0 := by decide
      rw [h0, h1, h2, h3]
      norm_num
    rw [hsum]
    norm_num
  have hcor := corollary_symmetrized_real_tridiagonal htri
  refine ⟨htri, hnsymm, hc0, hc1, hc2, hcor.1, by simpa using hcor.2.1⟩

/-- Joint non-vacuity witness for Corollary 2 on a concrete non-degenerate `4 × 4`
real symmetric tridiagonal matrix (`n = 2`), with upper bound `(2 + 2) * 2^1 = 8`. -/
theorem witness_symTridiag_nonvacuous :
    IsTridiagonal witnessSymTridiag ∧
      witnessSymTridiag.IsSymm ∧
      pauliCoeff (witnessSymTridiag.map Complex.ofReal) (selectorBits 2 0) 0 ≠ 0 ∧
      (pauliSupport (witnessSymTridiag.map Complex.ofReal)).card ≤ 8 := by
  have htri : IsTridiagonal witnessSymTridiag := by
    rw [isTridiagonal_iff]
    intro i j hij
    simp only [witnessSymTridiag, Matrix.of_apply]
    have h0 : i ≠ j := fun h ↦ by subst h; omega
    have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
    have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  have hsymm : witnessSymTridiag.IsSymm := by
    ext i j
    simp only [transpose_apply, witnessSymTridiag, Matrix.of_apply]
    by_cases h0 : i = j
    · subst h0; simp
    · have h0' : j ≠ i := Ne.symm h0
      by_cases h1 : (i : ℕ) = (j : ℕ) + 1
      · have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
        rw [ite_eq_right h0', ite_eq_left h1, ite_eq_right h0, ite_eq_right h2, ite_eq_left h1]
      · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_right h0', ite_eq_right h1, ite_eq_left h2, ite_eq_right h0, ite_eq_left h2]
        · rw [ite_eq_right h0', ite_eq_right h1, ite_eq_right h2, ite_eq_right h0,
            ite_eq_right h2, ite_eq_right h1]
  have huniv4 : (Finset.univ : Finset (Fin (2 ^ 2))) = {0, 1, 2, 3} := by decide
  have hc0 : pauliCoeff (witnessSymTridiag.map Complex.ofReal) (selectorBits 2 0) 0 ≠ 0 := by
    rw [selectorBits_zero, pauliCoeff_diag_eq, huniv4]
    simp [witnessSymTridiag]
    norm_num
  have hcor := corollary_real_symmetric_tridiagonal (by omega : 1 ≤ 2) htri hsymm
  exact ⟨htri, hsymm, hc0, by simpa using hcor.2.2.2.2.2.2⟩

/-- Joint non-vacuity witness for the Section 6 wave equation (`n = 2`, `h = 1 / 4`,
variable speed `c_k = k`). -/
theorem witness_wave_nonvacuous :
    let c : ℕ → ℝ := fun k ↦ (k : ℝ)
    IsTridiagonal (waveMatrix 2 c) ∧
      (waveHamiltonian 2 (1 / 4) c).IsHermitian ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (waveHamiltonian 2 (1 / 4) c)‖ ≤ 32 := by
  intro c
  have hnorm := waveHamiltonian_opNorm_le 2 (h := 1 / 4) (cmax := 4) (by norm_num) c
    (fun k _ hk2 ↦ by
      simp only [c, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      exact_mod_cast hk2)
  have h32 : |2 * (4 : ℝ) / (1 / 4)| = 32 := by norm_num
  rw [h32] at hnorm
  exact ⟨waveMatrix_isTridiagonal 2 c, waveHamiltonian_isHermitian 2 (1 / 4) c, hnorm⟩

end Papers.arxiv_2310_00121
