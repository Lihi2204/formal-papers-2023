module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05718.OddCycleSum
public import Papers.arxiv_2307_05718.OddCycleWalks

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Distance Spectrum of Unbalanced Odd Conjugate Skew Gain Cycles

This module formalizes Section 5 (`Theorem 5.2`, `Corollary 5.3`, and proof-step errata) of
Shahul Hameed K, Ramakrishnan K O, and Biju K, *Distance Matrices for Conjugate Skew Gain Graphs*
(`arXiv:2307.05718v1`):

1. **Unitary Fourier diagonalization of the switched odd-cycle distance matrix**:
   - `Papers.arxiv_2307_05718.oddCycleEigenvalue` and
     `Papers.arxiv_2307_05718.oddCycleUnitEigenvalue`: closed-form eigenvalue formulas
     `2 * f(θ_j) / g(θ_j)` and the unit-gain sine specialization.
   - `Papers.arxiv_2307_05718.oddCycleFourierMatrix`: the `n × n` unitary Fourier matrix with
     `(u, j)` entry `n^{-1/2} * exp (i * oddCycleAngle n θ j) ^ u.val`, proved unitary for all
     `1 ≤ n` (`Papers.arxiv_2307_05718.oddCycleFourierMatrix_mem_unitaryGroup`).
   - Exact eigenvector relation (`Papers.arxiv_2307_05718.oddCycleSwitchedDistMatrix_mul_pow`),
     unitary diagonalization
     (`Papers.arxiv_2307_05718.oddCycleFourierMatrix_conj_oddCycleSwitchedDistMatrix`), and
     characteristic polynomial (`Papers.arxiv_2307_05718.charpoly_oddCycleSwitchedDistMatrix`).
2. **Theorem 5.2 and cycle-orientation invariance**:
   - `Papers.arxiv_2307_05718.IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd`,
     `Papers.arxiv_2307_05718.IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd`,
     `Papers.arxiv_2307_05718.IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd`: exact
     distance spectrum for any unbalanced odd cycle `(cycleGraph (2 * p + 1), φ)` of constant edge
     modulus `k` (automatically deriving `1 ≤ p`, `0 < k`, denominator nonvanishing, and distance
     compatibility from unbalancedness and the conjugate skew gain axioms).
   - `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle`,
     `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_of_isCycle`,
     `IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_of_isCycle`:
     invariance under arbitrary choice of cycle basepoint and orientation `c : Walk v v`.
3. **Corollary 5.3 (`k = 1` unit-gain cycles)**:
   - `Papers.arxiv_2307_05718.oddCycleEigenvalue_one_eq_oddCycleUnitEigenvalue`,
     `Papers.arxiv_2307_05718.IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit`,
     `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit_of_isCycle`,
     `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_unit`,
     `Papers.arxiv_2307_05718.IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_unit`.
4. **Non-vacuity witnesses (`C₃`, `C₅`) and Section 5 errata disproofs**:
   - `Papers.arxiv_2307_05718.oddCycleModelGain`: concrete unbalanced odd-cycle family for
     `1 ≤ p`, `0 < k`, `θ ∈ (-π, π]`.
   - On `C₃` with `k = 1`, `θ = π / 2`: refutes the line 345 statement that `D(C_n^φ)` is real
     symmetric (`Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_real`,
     `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_symmetric`).
   - On `C₃` with `k = 2`, `θ = π / 2`: witnesses Theorem 5.2 and refutes the line 346
     omitted-`k^r` eigenvalue formula
     (`Papers.arxiv_2307_05718.oddCycleLine346_not_eigenvector_c3_k2`,
     `Papers.arxiv_2307_05718.oddCycleLine346_eval_charpoly_ne_zero_c3_k2`).
   - On `C₅` with `k = 2`, `θ = π / 2`: concrete non-vacuity witness with `p = 2 ≥ 2` and `k ≠ 1`.

## Main declarations

* `Papers.arxiv_2307_05718.oddCycleEigenvalue`,
  `Papers.arxiv_2307_05718.oddCycleUnitEigenvalue`,
  `Papers.arxiv_2307_05718.oddCycleEigenvalue_one_eq_oddCycleUnitEigenvalue`
* `Papers.arxiv_2307_05718.oddCycleFourierMatrix`,
  `Papers.arxiv_2307_05718.oddCycleFourierMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2307_05718.oddCycleSwitchedDistMatrix_mul_pow`,
  `Papers.arxiv_2307_05718.oddCycleFourierMatrix_conj_oddCycleSwitchedDistMatrix`,
  `Papers.arxiv_2307_05718.charpoly_oddCycleSwitchedDistMatrix`
* `Papers.arxiv_2307_05718.IsConjSkewGain.oddCycleSumDen_cycleGraph_odd_ne_zero`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd`
* `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle`,
  `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_of_isCycle`,
  `IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_of_isCycle`
* `Papers.arxiv_2307_05718.IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit`,
  `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit_of_isCycle`,
  `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_unit`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_unit`
* `Papers.arxiv_2307_05718.oddCycleModelGain`,
  `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_real`,
  `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_symmetric`,
  `Papers.arxiv_2307_05718.oddCycleLine346_not_eigenvector_c3_k2`,
  `Papers.arxiv_2307_05718.oddCycleLine346_eval_charpoly_ne_zero_c3_k2`,
  `Papers.arxiv_2307_05718.c5_k2_charpoly_witness`

## Source correspondence

* `arXiv:2307.05718v1`, Section 5, Theorem 5.2 (lines 330--333):
  `oddCycleEigenvalue`, `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd`,
  `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd`,
  `IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd`,
  `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle`.
* `arXiv:2307.05718v1`, Section 5, Corollary 5.3 (lines 355--358):
  `oddCycleUnitEigenvalue`, `IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit`,
  `IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_unit`,
  `IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_unit`.

## Formalization Notes

* Line 345 (proof of Theorem 5.2): describes `D(C_n^φ)` as "a real symmetric one", whereas for
  unbalanced `θ ∉ {0, π}` the switched distance matrix is complex Hermitian (not real and not
  transpose-symmetric; `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_real`,
  `Papers.arxiv_2307_05718.csgDistMatrix_c3_unit_not_symmetric`).
* Line 346 (proof of Theorem 5.2): writes `λ = ∑_{r=1}^p r ρ^r + e^{-iθ} ∑_{r=1}^p r ρ^{n-r}`,
  omitting the edge-modulus factor `k^r` restored on line 348 (`√3 ≠ 2√3` on `C₃` with `k = 2`,
  `Papers.arxiv_2307_05718.oddCycleLine346_not_eigenvector_c3_k2`,
  `Papers.arxiv_2307_05718.oddCycleLine346_eval_charpoly_ne_zero_c3_k2`).
-/

public section

open Matrix Polynomial SimpleGraph
open scoped Finset Fin.NatCast

namespace Papers.arxiv_2307_05718

/-! ### Closed-Form Eigenvalues and Unitary Fourier Diagonalization -/

section FourierDiagonalization

/-- The `j`-th distance eigenvalue formula from Theorem 5.2:
`2 * f(θ_j) / g(θ_j)` at `θ_j = (2π * j + θ) / (2p + 1)`. -/
@[expose] noncomputable def oddCycleEigenvalue (p : ℕ) (k θ : ℝ) (j : Fin (2 * p + 1)) : ℝ :=
  2 * oddCycleSumNum p k (oddCycleAngle (2 * p + 1) θ j) /
    oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j)

/-- Definitional unfolding of `Papers.arxiv_2307_05718.oddCycleEigenvalue`. -/
lemma oddCycleEigenvalue_def (p : ℕ) (k θ : ℝ) (j : Fin (2 * p + 1)) :
    oddCycleEigenvalue p k θ j =
      2 * oddCycleSumNum p k (oddCycleAngle (2 * p + 1) θ j) /
        oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j) :=
  rfl

/-- Whenever the denominator `oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j)` is nonzero,
`oddCycleEigenvalue p k θ j` equals `2 * ∑ r ∈ Icc 1 p, r * k^r * cos (r * θ_j)`. -/
theorem oddCycleEigenvalue_eq_two_mul_sum {p : ℕ} {k θ : ℝ} {j : Fin (2 * p + 1)}
    (hden : oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j) ≠ 0) :
    oddCycleEigenvalue p k θ j =
      2 * ∑ r ∈ Finset.Icc 1 p,
        (r : ℝ) * k ^ r * Real.cos ((r : ℝ) * oddCycleAngle (2 * p + 1) θ j) := by
  rw [oddCycleEigenvalue_def, sum_mul_pow_mul_cos_eq p hden]
  ring

/-- Unit-gain odd-cycle distance eigenvalue formula from Corollary 5.3. -/
@[expose] noncomputable def oddCycleUnitEigenvalue (n : ℕ) (θ : ℝ) (j : Fin n) : ℝ :=
  oddCycleUnitNum n (oddCycleAngle n θ j) / (4 * Real.sin (oddCycleAngle n θ j / 2) ^ 3)

/-- Definitional unfolding of `Papers.arxiv_2307_05718.oddCycleUnitEigenvalue`. -/
lemma oddCycleUnitEigenvalue_def (n : ℕ) (θ : ℝ) (j : Fin n) :
    oddCycleUnitEigenvalue n θ j =
      oddCycleUnitNum n (oddCycleAngle n θ j) / (4 * Real.sin (oddCycleAngle n θ j / 2) ^ 3) :=
  rfl

/-- For `1 ≤ p` and nonvanishing half-angle sine, `oddCycleEigenvalue p 1 θ j` reduces to
`oddCycleUnitEigenvalue (2 * p + 1) θ j`. -/
theorem oddCycleEigenvalue_one_eq_oddCycleUnitEigenvalue {p : ℕ} (hp : 1 ≤ p)
    {θ : ℝ} {j : Fin (2 * p + 1)}
    (hsin : Real.sin (oddCycleAngle (2 * p + 1) θ j / 2) ≠ 0) :
    oddCycleEigenvalue p 1 θ j = oddCycleUnitEigenvalue (2 * p + 1) θ j := by
  rw [oddCycleEigenvalue_def, oddCycleUnitEigenvalue_def]
  exact two_mul_oddCycleSumNum_div_oddCycleSumDen_one hp rfl hsin

/-- Entry `(u, j)` of the `n × n` shifted Fourier unitary matrix:
`n^{-1/2} * exp ((oddCycleAngle n θ j : ℂ) * I) ^ u.val`. -/
@[expose] noncomputable def oddCycleFourierEntry (n : ℕ) (θ : ℝ) (u j : Fin n) : ℂ :=
  (1 / (Real.sqrt n : ℂ)) * (Complex.exp ((oddCycleAngle n θ j : ℂ) * Complex.I)) ^ u.val

/-- The `n × n` shifted discrete Fourier matrix diagonalizing `oddCycleSwitchedDistMatrix`. -/
@[expose] noncomputable def oddCycleFourierMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (oddCycleFourierEntry n θ)

/-- Entrywise evaluation of `oddCycleFourierMatrix`. -/
@[simp]
lemma oddCycleFourierMatrix_apply (n : ℕ) (θ : ℝ) (u j : Fin n) :
    oddCycleFourierMatrix n θ u j =
      (1 / (Real.sqrt n : ℂ)) * (Complex.exp ((oddCycleAngle n θ j : ℂ) * Complex.I)) ^ u.val :=
  rfl

/-- For `1 ≤ n`, `oddCycleFourierMatrix n θ` has orthonormal columns: `Uᴴ * U = 1`. -/
theorem conjTranspose_oddCycleFourierMatrix_mul_self {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (oddCycleFourierMatrix n θ)ᴴ * oddCycleFourierMatrix n θ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hn_pos.le
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j l
  rw [Matrix.mul_apply]
  let ρ : Fin n → ℂ := fun m ↦ Complex.exp ((oddCycleAngle n θ m : ℂ) * Complex.I)
  have hterm : ∀ u : Fin n,
      (oddCycleFourierMatrix n θ)ᴴ j u * oddCycleFourierMatrix n θ u l =
        (1 / (n : ℂ)) * (star (ρ j ^ u.val) * ρ l ^ u.val) := fun u ↦ by
    rw [Matrix.conjTranspose_apply, oddCycleFourierMatrix_apply, oddCycleFourierMatrix_apply,
      star_mul, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    calc
      star (ρ j ^ u.val) * (1 / (Real.sqrt n : ℂ)) * ((1 / (Real.sqrt n : ℂ)) * ρ l ^ u.val)
        = (1 / ((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ))) * (star (ρ j ^ u.val) * ρ l ^ u.val) := by
            ring
      _ = (1 / (n : ℂ)) * (star (ρ j ^ u.val) * ρ l ^ u.val) := by rw [hsq]
  have hsum := sum_conj_pow_mul_pow_oddCycleAngle hn θ j l
  dsimp only at hsum
  simp_rw [hterm, ← Finset.mul_sum]
  change (1 / (n : ℂ)) * ∑ u : Fin n, star (ρ j ^ u.val) * ρ l ^ u.val =
    (1 : Matrix (Fin n) (Fin n) ℂ) j l
  rw [hsum]
  by_cases hjl : j = l
  · subst hjl
    simp [Matrix.one_apply_eq, hn_ne]
  · simp [hjl, Matrix.one_apply_ne hjl]

/-- For `1 ≤ n`, `oddCycleFourierMatrix n θ` belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem oddCycleFourierMatrix_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    oddCycleFourierMatrix n θ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (conjTranspose_oddCycleFourierMatrix_mul_self hn θ)

private lemma exp_ofReal_mul_I_add_star (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) + star (Complex.exp ((t : ℂ) * Complex.I)) =
      ((2 * Real.cos t : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.add_conj]
  have hre : (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t := by
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hre]

private lemma oddCycleRoot_pow_odd {p : ℕ} (θ : ℝ) (j : Fin (2 * p + 1)) :
    (Complex.exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * Complex.I)) ^ (2 * p + 1) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, oddCycleAngle_def]
  have hn_pos : (0 : ℝ) < ((2 * p + 1 : ℕ) : ℝ) := by positivity
  have hreal : ((2 * p + 1 : ℕ) : ℝ) *
      ((2 * Real.pi * (j : ℝ) + θ) / ((2 * p + 1 : ℕ) : ℝ)) =
      (j : ℝ) * (2 * Real.pi) + θ := by
    rw [mul_div_cancel₀ _ hn_pos.ne']
    ring
  have hmul : ((2 * p + 1 : ℕ) : ℂ) *
      (((2 * Real.pi * (j : ℝ) + θ) / ((2 * p + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
      ((j : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (θ : ℂ) * Complex.I := by
    have hc := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
    push_cast at hc ⊢
    exact hc.trans (by ring)
  rw [← mul_assoc, hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma oddCycleSwitchedDistMatrix_mul_pow_fwd {p : ℕ} (k θ : ℝ)
    (u j : Fin (2 * p + 1)) {r : ℕ} (hrp : r ≤ p) :
    let ρ : ℂ := Complex.exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * Complex.I)
    let v : Fin (2 * p + 1) := u + (r : Fin (2 * p + 1))
    oddCycleSwitchedDistMatrix p k θ u v * ρ ^ v.val =
      (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * ρ ^ r := by
  intro ρ v
  have hr_lt : r < 2 * p + 1 := by omega
  have hvu : v - u = (r : Fin (2 * p + 1)) := by dsimp [v]; abel
  have hvu_val : (v - u).val = r := by
    rw [hvu, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
  rw [oddCycleSwitchedDistMatrix_def, hvu_val, ite_eq_left_iff.mpr (fun h ↦ absurd hrp h)]
  by_cases hlt : u.val + r < 2 * p + 1
  · have hv_val : v.val = u.val + r := by
      dsimp [v]
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hlt]
    have huv : u ≤ v := Nat.le.intro (hv_val.symm)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h), mul_one, hv_val, pow_add]
    ring
  · have hge : 2 * p + 1 ≤ u.val + r := by omega
    have hlt2 : u.val + r < 2 * (2 * p + 1) := by have := u.isLt; omega
    have hv_val : v.val = u.val + r - (2 * p + 1) := by
      dsimp [v]
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
      have hmod : (u.val + r) % (2 * p + 1) = (u.val + r - (2 * p + 1)) % (2 * p + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right]
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
    have huv : ¬ u ≤ v := by
      intro hle
      have hle_val : u.val ≤ v.val := hle
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), ← oddCycleRoot_pow_odd θ j]
    have hpow : ρ ^ (2 * p + 1) * ρ ^ v.val = ρ ^ u.val * ρ ^ r := by
      rw [← pow_add, hv_val, Nat.add_sub_cancel' hge, pow_add]
    calc
      (r : ℂ) * (k : ℂ) ^ r * ρ ^ (2 * p + 1) * ρ ^ v.val
        = (r : ℂ) * (k : ℂ) ^ r * (ρ ^ (2 * p + 1) * ρ ^ v.val) := by ring
      _ = (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * ρ ^ r := by rw [hpow]; ring

private lemma oddCycleSwitchedDistMatrix_mul_pow_bwd {p : ℕ} (k θ : ℝ)
    (u j : Fin (2 * p + 1)) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    let ρ : ℂ := Complex.exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * Complex.I)
    let v : Fin (2 * p + 1) := u + ((2 * p + 1 - r : ℕ) : Fin (2 * p + 1))
    oddCycleSwitchedDistMatrix p k θ u v * ρ ^ v.val =
      (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * star (ρ ^ r) := by
  intro ρ v
  have hd_gt : p < 2 * p + 1 - r := by omega
  have hd_lt : 2 * p + 1 - r < 2 * p + 1 := by omega
  have hr_lt : r < 2 * p + 1 := by omega
  have hvu_val : (v - u).val = 2 * p + 1 - r := by
    have hvu : v - u = ((2 * p + 1 - r : ℕ) : Fin (2 * p + 1)) := by dsimp [v]; abel
    rw [hvu, Fin.val_natCast, Nat.mod_eq_of_lt hd_lt]
  have huv_eq : u - v = (r : Fin (2 * p + 1)) := by
    have hsum : ((2 * p + 1 - r : ℕ) : Fin (2 * p + 1)) + (r : Fin (2 * p + 1)) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : r ≤ 2 * p + 1), Fin.natCast_self]
    calc
      u - v = -((2 * p + 1 - r : ℕ) : Fin (2 * p + 1)) := by dsimp [v]; abel
      _ = (r : Fin (2 * p + 1)) := (eq_neg_of_add_eq_zero_right hsum).symm
  have huv_val : (u - v).val = r := by
    rw [huv_eq, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
  have hnot_le : ¬ (v - u).val ≤ p := by omega
  rw [oddCycleSwitchedDistMatrix_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le), huv_val]
  have hstar_mul : ∀ m : ℕ, ρ ^ m * star (ρ ^ m) = 1 := fun m ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_pow,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one, one_pow]
  by_cases hru : r ≤ u.val
  · have hv_lt_val : u.val + (2 * p + 1 - r) < 2 * (2 * p + 1) := by have := u.isLt; omega
    have hv_ge : 2 * p + 1 ≤ u.val + (2 * p + 1 - r) := by omega
    have hv_val : v.val = u.val - r := by
      dsimp [v]
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hd_lt]
      have hmod : (u.val + (2 * p + 1 - r)) % (2 * p + 1) =
          (u.val + (2 * p + 1 - r) - (2 * p + 1)) % (2 * p + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hv_ge]
        rw [Nat.add_mod_right]
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
      omega
    have hvu_le : v ≤ u := by change v.val ≤ u.val; omega
    have hpow : ρ ^ v.val = ρ ^ u.val * star (ρ ^ r) := by
      calc
        ρ ^ v.val = ρ ^ v.val * (ρ ^ r * star (ρ ^ r)) := by rw [hstar_mul r, mul_one]
        _ = (ρ ^ v.val * ρ ^ r) * star (ρ ^ r) := by ring
        _ = ρ ^ u.val * star (ρ ^ r) := by rw [← pow_add, hv_val, Nat.sub_add_cancel hru]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvu_le h), mul_one, hpow]
    ring
  · have hlt : u.val + (2 * p + 1 - r) < 2 * p + 1 := by omega
    have hv_val : v.val = u.val + (2 * p + 1 - r) := by
      dsimp [v]
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hlt]
    have hvu_not_le : ¬ v ≤ u := by
      intro hle
      have hle_val : v.val ≤ u.val := hle
      omega
    have hexp_neg : Complex.exp (-(θ : ℂ) * Complex.I) = star (ρ ^ (2 * p + 1)) := by
      rw [oddCycleRoot_pow_odd θ j, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
    have hpow : star (ρ ^ (2 * p + 1)) * ρ ^ v.val = ρ ^ u.val * star (ρ ^ r) := by
      have hprod : ρ ^ (2 * p + 1) * ρ ^ r * (star (ρ ^ (2 * p + 1)) * ρ ^ v.val) =
          ρ ^ (2 * p + 1) * ρ ^ r * (ρ ^ u.val * star (ρ ^ r)) := by
        calc
          ρ ^ (2 * p + 1) * ρ ^ r * (star (ρ ^ (2 * p + 1)) * ρ ^ v.val)
            = (ρ ^ (2 * p + 1) * star (ρ ^ (2 * p + 1))) * (ρ ^ r * ρ ^ v.val) := by ring
          _ = ρ ^ (r + (u.val + (2 * p + 1 - r))) := by
                rw [hstar_mul (2 * p + 1), one_mul, hv_val, ← pow_add]
          _ = ρ ^ (2 * p + 1 + u.val) := by
                rw [show r + (u.val + (2 * p + 1 - r)) = 2 * p + 1 + u.val by omega]
          _ = (ρ ^ (2 * p + 1) * ρ ^ u.val) * (ρ ^ r * star (ρ ^ r)) := by
                rw [hstar_mul r, mul_one, ← pow_add]
          _ = ρ ^ (2 * p + 1) * ρ ^ r * (ρ ^ u.val * star (ρ ^ r)) := by ring
      have hne : ρ ^ (2 * p + 1) * ρ ^ r ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (Complex.exp_ne_zero _))
      exact mul_left_cancel₀ hne hprod
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu_not_le), hexp_neg]
    calc
      (r : ℂ) * (k : ℂ) ^ r * star (ρ ^ (2 * p + 1)) * ρ ^ v.val
        = (r : ℂ) * (k : ℂ) ^ r * (star (ρ ^ (2 * p + 1)) * ρ ^ v.val) := by ring
      _ = (r : ℂ) * (k : ℂ) ^ r * (ρ ^ u.val * star (ρ ^ r)) := by rw [hpow]
      _ = (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * star (ρ ^ r) := by ring

/-- Exact eigenvector relation for `oddCycleSwitchedDistMatrix` at the shifted Fourier vector
`v ↦ exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * I) ^ v.val`. -/
theorem oddCycleSwitchedDistMatrix_mul_pow (p : ℕ) (k θ : ℝ)
    {j : Fin (2 * p + 1)} (hden : oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j) ≠ 0)
    (u : Fin (2 * p + 1)) :
    ∑ v : Fin (2 * p + 1),
        oddCycleSwitchedDistMatrix p k θ u v *
          (Complex.exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * Complex.I)) ^ v.val =
      (oddCycleEigenvalue p k θ j : ℂ) *
        (Complex.exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * Complex.I)) ^ u.val := by
  let α : ℝ := oddCycleAngle (2 * p + 1) θ j
  let ρ : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let g : ℕ → ℂ := fun d ↦
    oddCycleSwitchedDistMatrix p k θ u (u + (d : Fin (2 * p + 1))) *
      ρ ^ (u + (d : Fin (2 * p + 1))).val
  have hshift :
      ∑ v : Fin (2 * p + 1), oddCycleSwitchedDistMatrix p k θ u v * ρ ^ v.val =
        ∑ d ∈ Finset.range (2 * p + 1), g d := by
    have hbij := Fintype.sum_equiv (Equiv.addLeft u)
      (fun d : Fin (2 * p + 1) ↦ oddCycleSwitchedDistMatrix p k θ u (u + d) * ρ ^ (u + d).val)
      (fun v : Fin (2 * p + 1) ↦ oddCycleSwitchedDistMatrix p k θ u v * ρ ^ v.val) (fun _ ↦ rfl)
    rw [← hbij]
    have hsum_g :
        ∑ x : Fin (2 * p + 1), oddCycleSwitchedDistMatrix p k θ u (u + x) * ρ ^ (u + x).val =
          ∑ x : Fin (2 * p + 1), g x.val := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [g]
      rw [show ((x.val : ℕ) : Fin (2 * p + 1)) = x from
        Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt x.isLt])]
    rw [hsum_g]
    exact Fin.sum_univ_eq_sum_range g (2 * p + 1)
  have hsplit :
      ∑ d ∈ Finset.range (2 * p + 1), g d =
        g 0 + ∑ d ∈ Finset.Icc 1 p, g d + ∑ d ∈ Finset.Ico (p + 1) (2 * p + 1), g d := by
    have h01 : Finset.Ico 0 1 = {0} := by decide
    have h1p : Finset.Ico 1 (p + 1) = Finset.Icc 1 p := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 1) (by omega : 1 ≤ 2 * p + 1),
      ← Finset.sum_Ico_consecutive g (by omega : 1 ≤ p + 1) (by omega : p + 1 ≤ 2 * p + 1),
      h01, Finset.sum_singleton, h1p]
    ring
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [Nat.cast_zero, add_zero, oddCycleSwitchedDistMatrix_def, sub_self, Fin.val_zero]
    simp
  have hfwd :
      ∑ r ∈ Finset.Icc 1 p, g r =
        ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * ρ ^ r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact oddCycleSwitchedDistMatrix_mul_pow_fwd k θ u j (Finset.mem_Icc.mp hr).2
  have hbwd :
      ∑ d ∈ Finset.Ico (p + 1) (2 * p + 1), g d =
        ∑ r ∈ Finset.Icc 1 p, (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * star (ρ ^ r) := by
    refine Finset.sum_bij (fun d _ ↦ 2 * p + 1 - d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_Ico] at hd
      rw [Finset.mem_Icc]
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_Ico] at hd₁ hd₂
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨2 * p + 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      rw [Finset.mem_Ico] at hd
      let r : ℕ := 2 * p + 1 - d
      have hd_eq : 2 * p + 1 - r = d := by dsimp [r]; omega
      have hterm := oddCycleSwitchedDistMatrix_mul_pow_bwd k θ u j (by omega : 1 ≤ r) (by omega)
      simpa only [hd_eq] using hterm
  have hcos_sum :
      ∑ r ∈ Finset.Icc 1 p,
          ((r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * ρ ^ r +
            (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * star (ρ ^ r)) =
        (((2 * ∑ r ∈ Finset.Icc 1 p, (r : ℝ) * k ^ r * Real.cos ((r : ℝ) * α) : ℝ) : ℂ) *
          ρ ^ u.val) := by
    have hterm : ∀ r : ℕ,
        (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * ρ ^ r +
          (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * star (ρ ^ r) =
          (((2 * ((r : ℝ) * k ^ r * Real.cos ((r : ℝ) * α)) : ℝ) : ℂ)) * ρ ^ u.val := fun r ↦ by
      have hρr : ρ ^ r = Complex.exp ((((r : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
        dsimp [ρ]
        rw [← Complex.exp_nat_mul]
        push_cast
        ring_nf
      calc
        (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * ρ ^ r +
            (r : ℂ) * (k : ℂ) ^ r * ρ ^ u.val * star (ρ ^ r)
          = (r : ℂ) * (k : ℂ) ^ r * (ρ ^ r + star (ρ ^ r)) * ρ ^ u.val := by ring
        _ = (r : ℂ) * (k : ℂ) ^ r * ((2 * Real.cos ((r : ℝ) * α) : ℝ) : ℂ) * ρ ^ u.val := by
              rw [hρr, exp_ofReal_mul_I_add_star]
        _ = (((2 * ((r : ℝ) * k ^ r * Real.cos ((r : ℝ) * α)) : ℝ) : ℂ)) * ρ ^ u.val := by
              push_cast
              ring
    simp_rw [hterm, ← Finset.sum_mul, Finset.mul_sum]
    push_cast
    rfl
  rw [hshift, hsplit, hg0, zero_add, hfwd, hbwd, ← Finset.sum_add_distrib, hcos_sum,
    oddCycleEigenvalue_eq_two_mul_sum hden]

/-- Unitary Fourier diagonalization of `oddCycleSwitchedDistMatrix p k θ`:
`Uᴴ * D * U = diagonal (fun j ↦ (oddCycleEigenvalue p k θ j : ℂ))`. -/
theorem oddCycleFourierMatrix_conj_oddCycleSwitchedDistMatrix (p : ℕ) (k θ : ℝ)
    (hden : ∀ j : Fin (2 * p + 1), oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j) ≠ 0) :
    let U := oddCycleFourierMatrix (2 * p + 1) θ
    Uᴴ * oddCycleSwitchedDistMatrix p k θ * U =
      diagonal (fun j ↦ (oddCycleEigenvalue p k θ j : ℂ)) := by
  intro U
  have hDU : ∀ u j : Fin (2 * p + 1),
      (oddCycleSwitchedDistMatrix p k θ * U) u j =
        (oddCycleEigenvalue p k θ j : ℂ) * U u j := fun u j ↦ by
    rw [Matrix.mul_apply]
    let ρj := Complex.exp ((oddCycleAngle (2 * p + 1) θ j : ℂ) * Complex.I)
    let c : ℂ := 1 / (Real.sqrt ((2 * p + 1 : ℕ) : ℝ) : ℂ)
    have hterm : ∀ v : Fin (2 * p + 1),
        oddCycleSwitchedDistMatrix p k θ u v * U v j =
          c * (oddCycleSwitchedDistMatrix p k θ u v * ρj ^ v.val) := fun v ↦ by
      dsimp only [U]
      rw [oddCycleFourierMatrix_apply]
      dsimp [c, ρj]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [oddCycleSwitchedDistMatrix_mul_pow p k θ (hden j) u]
    dsimp only [U]
    rw [oddCycleFourierMatrix_apply]
    dsimp [c, ρj]
    ring
  ext l j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hterm2 : ∀ u : Fin (2 * p + 1),
      Uᴴ l u * (oddCycleSwitchedDistMatrix p k θ * U) u j =
        (oddCycleEigenvalue p k θ j : ℂ) * (Uᴴ l u * U u j) := fun u ↦ by
    rw [hDU u j]
    ring
  simp_rw [hterm2, ← Finset.mul_sum, ← Matrix.mul_apply]
  dsimp only [U]
  rw [conjTranspose_oddCycleFourierMatrix_mul_self (by omega : 1 ≤ 2 * p + 1)]
  by_cases hlj : l = j
  · subst hlj
    simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne hlj, hlj]

/-- Characteristic polynomial of the switched odd-cycle distance matrix
`oddCycleSwitchedDistMatrix p k θ`. -/
theorem charpoly_oddCycleSwitchedDistMatrix (p : ℕ) (k θ : ℝ)
    (hden : ∀ j : Fin (2 * p + 1), oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ j) ≠ 0) :
    (oddCycleSwitchedDistMatrix p k θ).charpoly =
      ∏ j : Fin (2 * p + 1), (X - C (oddCycleEigenvalue p k θ j : ℂ)) := by
  let U := oddCycleFourierMatrix (2 * p + 1) θ
  have hU_mul : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (oddCycleFourierMatrix_mem_unitaryGroup (by omega) θ)
  calc
    (oddCycleSwitchedDistMatrix p k θ).charpoly
      = ((U * Uᴴ) * oddCycleSwitchedDistMatrix p k θ).charpoly := by rw [hU_mul, one_mul]
    _ = (U * (Uᴴ * oddCycleSwitchedDistMatrix p k θ)).charpoly := by rw [Matrix.mul_assoc]
    _ = (Uᴴ * oddCycleSwitchedDistMatrix p k θ * U).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (diagonal (fun j ↦ (oddCycleEigenvalue p k θ j : ℂ))).charpoly := by
          rw [oddCycleFourierMatrix_conj_oddCycleSwitchedDistMatrix p k θ hden]
    _ = ∏ j : Fin (2 * p + 1), (X - C (oddCycleEigenvalue p k θ j : ℂ)) :=
          Matrix.charpoly_diagonal _

end FourierDiagonalization

/-! ### Theorem 5.2, Orientation/Basepoint Invariance, and Corollary 5.3 -/

section OddCycleSpectrum

private lemma oddCycleSumNum_neg (p : ℕ) (k α : ℝ) :
    oddCycleSumNum p k (-α) = oddCycleSumNum p k α := by
  simp only [oddCycleSumNum_def, mul_neg, Real.cos_neg]

private lemma oddCycleSumDen_neg (k α : ℝ) :
    oddCycleSumDen k (-α) = oddCycleSumDen k α := by
  simp only [oddCycleSumDen_def, Real.cos_neg]

private lemma oddCycleSumNum_two_pi_sub (p : ℕ) (k α : ℝ) :
    oddCycleSumNum p k (2 * Real.pi - α) = oddCycleSumNum p k α := by
  have hcos : ∀ z : ℤ, Real.cos ((z : ℝ) * (2 * Real.pi - α)) = Real.cos ((z : ℝ) * α) := by
    intro z
    have heq : (z : ℝ) * (2 * Real.pi - α) = -(z : ℝ) * α + z * (2 * Real.pi) := by ring
    rw [heq, Real.cos_add_int_mul_two_pi, neg_mul, Real.cos_neg]
  have h1 : Real.cos (2 * Real.pi - α) = Real.cos α := by simp
  have hp2 : ((p + 2 : ℕ) : ℝ) = ((p + 2 : ℤ) : ℝ) := by push_cast; rfl
  have hp1 : ((p + 1 : ℕ) : ℝ) = ((p + 1 : ℤ) : ℝ) := by push_cast; rfl
  have hp0 : (p : ℝ) = ((p : ℤ) : ℝ) := by push_cast; rfl
  have hpm : (p : ℝ) - 1 = (((p : ℤ) - 1 : ℤ) : ℝ) := by push_cast; rfl
  rw [oddCycleSumNum_def, oddCycleSumNum_def, hpm, hp2, hp1, hp0, hcos, hcos, hcos, hcos, h1]

private lemma oddCycleSumDen_two_pi_sub (k α : ℝ) :
    oddCycleSumDen k (2 * Real.pi - α) = oddCycleSumDen k α := by
  have hcos : Real.cos (2 * Real.pi - α) = Real.cos α := by
    rw [show 2 * Real.pi - α = -α + (1 : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  simp only [oddCycleSumDen_def, hcos]

private lemma oddCycleEigenvalue_neg_theta (p : ℕ) (k θ : ℝ) (j : Fin (2 * p + 1)) :
    oddCycleEigenvalue p k (-θ) j = oddCycleEigenvalue p k θ (-j) := by
  by_cases hj : j = 0
  · subst hj
    have hang : oddCycleAngle (2 * p + 1) (-θ) 0 = -oddCycleAngle (2 * p + 1) θ 0 := by
      simp [oddCycleAngle_def, neg_div]
    rw [neg_zero, oddCycleEigenvalue_def, oddCycleEigenvalue_def, hang, oddCycleSumNum_neg,
      oddCycleSumDen_neg]
  · have hneg_val : (-j).val = (2 * p + 1) - j.val := by
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun hz ↦ hj (Fin.ext hz))
      have hsum : (-j : Fin (2 * p + 1)) + j = 0 := by abel
      have hmod := congrArg Fin.val hsum
      rw [Fin.val_add, Fin.val_zero] at hmod
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hlt1 : (-j).val < 2 * p + 1 := (-j).isLt
      have hlt2 : j.val < 2 * p + 1 := j.isLt
      have hm1 : m = 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · omega
        · have : m < 2 := by nlinarith
          omega
      subst hm1
      omega
    have hang :
        oddCycleAngle (2 * p + 1) θ (-j) = 2 * Real.pi - oddCycleAngle (2 * p + 1) (-θ) j := by
      rw [oddCycleAngle_def, oddCycleAngle_def, hneg_val, Nat.cast_sub j.isLt.le]
      have hn_ne : ((2 * p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
      ring
    rw [oddCycleEigenvalue_def, oddCycleEigenvalue_def, hang, oddCycleSumNum_two_pi_sub,
      oddCycleSumDen_two_pi_sub]

/-- When `(cycleGraph (2 * p + 1), φ)` is unbalanced and has constant edge modulus `k`, the
denominator `oddCycleSumDen k (oddCycleAngle (2 * p + 1) (walkGain φ c).arg j)` is nonzero
for every simple cycle `c` and every `j : Fin (2 * p + 1)`. -/
theorem IsConjSkewGain.oddCycleSumDen_cycleGraph_odd_ne_zero {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle)
    (j : Fin (2 * p + 1)) :
    oddCycleSumDen k (oddCycleAngle (2 * p + 1) (Complex.arg (walkGain φ c)) j) ≠ 0 := by
  obtain ⟨hp, hz⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  have hk_pos : 0 < k := IsConjSkewGain.pos_of_forall_norm_eq_cycleGraph_odd hp hφ hk
  have hz_c : walkGain φ c ≠ (‖walkGain φ c‖ : ℂ) := by
    rcases IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd hp hφ c hc with
      hgain | hgain
    · rwa [hgain]
    · intro hnorm
      apply hz
      have hstar := congrArg star hnorm
      simpa [hgain, Complex.conj_ofReal] using hstar
  exact oddCycleSumDen_oddCycleAngle_arg_ne_zero (by omega : 1 ≤ 2 * p + 1) hk_pos hz_c j

/-- **Theorem 5.2 (characteristic polynomial, arbitrary cycle orientation/basepoint)**: for any
unbalanced conjugate skew gain `φ` on an odd cycle `cycleGraph (2 * p + 1)` with constant edge
modulus `k` and any simple cycle `c : Walk v v`, the characteristic polynomial of `D(C_n^φ)`
splits over `oddCycleEigenvalue p k (Complex.arg (walkGain φ c))`. -/
theorem IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle) :
    let θ := Complex.arg (walkGain φ c)
    (csgDistMatrix (cycleGraph (2 * p + 1)) φ).charpoly =
      ∏ j : Fin (2 * p + 1), (X - C (oddCycleEigenvalue p k θ j : ℂ)) := by
  obtain ⟨hp, hz⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  have hk_pos : 0 < k := IsConjSkewGain.pos_of_forall_norm_eq_cycleGraph_odd hp hφ hk
  let θ₀ := Complex.arg (walkGain φ (oddCycleWalk p))
  have hden₀ : ∀ j : Fin (2 * p + 1), oddCycleSumDen k (oddCycleAngle (2 * p + 1) θ₀ j) ≠ 0 :=
    oddCycleSumDen_oddCycleAngle_arg_ne_zero (by omega : 1 ≤ 2 * p + 1) hk_pos hz
  have hcompat : IsDistCompat (cycleGraph (2 * p + 1)) φ := isDistCompat_cycleGraph_odd p φ
  have hconn : (cycleGraph (2 * p + 1)).Connected := connected_cycleGraph_add_one (n := 2 * p)
  have heq : csgMaxDistMatrix (cycleGraph (2 * p + 1)) φ =
      csgMinDistMatrix (cycleGraph (2 * p + 1)) φ :=
    IsConjSkewGain.csgMaxDistMatrix_eq_csgMinDistMatrix hφ hconn hcompat
  have hcanon :
      (csgDistMatrix (cycleGraph (2 * p + 1)) φ).charpoly =
        ∏ j : Fin (2 * p + 1), (X - C (oddCycleEigenvalue p k θ₀ j : ℂ)) := by
    rw [← IsConjSkewGain.charpoly_csgDistMatrix_conjSkewSwitch hφ (oddCycleSwitchPot hp hφ) heq,
      IsConjSkewGain.csgDistMatrix_conjSkewSwitch_oddCycleSwitchPot hp hφ hk,
      charpoly_oddCycleSwitchedDistMatrix p k θ₀ hden₀]
  rcases IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd hp hφ c hc with
    hgain | hgain
  · simpa [θ₀, hgain] using hcanon
  · rw [hcanon]
    simp only [hgain, Complex.star_def, Complex.arg_conj]
    split_ifs with hpi
    · simp only [θ₀, hpi]
    · refine Fintype.prod_equiv (Equiv.neg (Fin (2 * p + 1))) _ _ fun j ↦ ?_
      rw [Equiv.neg_apply, oddCycleEigenvalue_neg_theta, neg_neg]

/-- **Theorem 5.2 (characteristic polynomial, canonical orientation)**: for any unbalanced
conjugate skew gain `φ` on an odd cycle `cycleGraph (2 * p + 1)` with constant edge modulus `k`,
the characteristic polynomial of `D(C_n^φ)` equals
`∏ j, (X - C (oddCycleEigenvalue p k θ j : ℂ))` for
`θ = Complex.arg (walkGain φ (oddCycleWalk p))`. -/
theorem IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k) :
    let θ := Complex.arg (walkGain φ (oddCycleWalk p))
    (csgDistMatrix (cycleGraph (2 * p + 1)) φ).charpoly =
      ∏ j : Fin (2 * p + 1), (X - C (oddCycleEigenvalue p k θ j : ℂ)) := by
  obtain ⟨hp, _⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  exact IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle hφ hunbal hk
    (oddCycleWalk p) (oddCycleWalk_isCycle hp)

/-- **Theorem 5.2 (Hermitian eigenvalue multiset, arbitrary cycle orientation/basepoint)**: the
multiset of real Hermitian eigenvalues of `D(C_n^φ)` equals the multiset of
`oddCycleEigenvalue p k (Complex.arg (walkGain φ c))` values. -/
theorem IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_of_isCycle {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle) :
    let hH := IsConjSkewGain.isHermitian_csgDistMatrix hφ (isDistCompat_cycleGraph_odd p φ)
    let θ := Complex.arg (walkGain φ c)
    Finset.univ.val.map hH.eigenvalues = Finset.univ.val.map (oddCycleEigenvalue p k θ) := by
  intro hH θ
  have hprod_ne : (∏ j : Fin (2 * p + 1), (X - C (oddCycleEigenvalue p k θ j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots : (csgDistMatrix (cycleGraph (2 * p + 1)) φ).charpoly.roots =
      Finset.univ.val.map (fun j ↦ (oddCycleEigenvalue p k θ j : ℂ)) := by
    rw [IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle hφ hunbal hk c hc,
      Polynomial.roots_prod (fun j : Fin (2 * p + 1) ↦ X - C (oddCycleEigenvalue p k θ j : ℂ))
        Finset.univ hprod_ne]
    simp
  have hH_roots := hH.roots_charpoly_eq_eigenvalues
  rw [hroots] at hH_roots
  change Multiset.map (Complex.ofReal ∘ oddCycleEigenvalue p k θ) Finset.univ.val =
      Multiset.map (Complex.ofReal ∘ hH.eigenvalues) Finset.univ.val at hH_roots
  rw [← Multiset.map_map Complex.ofReal, ← Multiset.map_map Complex.ofReal] at hH_roots
  exact (Multiset.map_injective Complex.ofReal_injective hH_roots).symm

/-- **Theorem 5.2 (Hermitian eigenvalue multiset, canonical orientation)**. -/
theorem IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k) :
    let hH := IsConjSkewGain.isHermitian_csgDistMatrix hφ (isDistCompat_cycleGraph_odd p φ)
    let θ := Complex.arg (walkGain φ (oddCycleWalk p))
    Finset.univ.val.map hH.eigenvalues = Finset.univ.val.map (oddCycleEigenvalue p k θ) := by
  obtain ⟨hp, _⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  exact IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_of_isCycle hφ hunbal hk
    (oddCycleWalk p) (oddCycleWalk_isCycle hp)

/-- **Theorem 5.2 (real spectrum set, arbitrary cycle orientation/basepoint)**:
`spectrum ℝ (D(C_n^φ)) = Set.range (oddCycleEigenvalue p k θ)`. -/
theorem IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_of_isCycle {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle) :
    let θ := Complex.arg (walkGain φ c)
    spectrum ℝ (csgDistMatrix (cycleGraph (2 * p + 1)) φ) =
      Set.range (oddCycleEigenvalue p k θ) := by
  intro θ
  have hH := IsConjSkewGain.isHermitian_csgDistMatrix hφ (isDistCompat_cycleGraph_odd p φ)
  rw [hH.spectrum_real_eq_range_eigenvalues]
  have hms :=
    IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_of_isCycle hφ hunbal hk c hc
  ext x
  have hmem : x ∈ Finset.univ.val.map hH.eigenvalues ↔
      x ∈ Finset.univ.val.map (oddCycleEigenvalue p k θ) := by
    rw [hms]
  simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range] using hmem

/-- **Theorem 5.2 (real spectrum set, canonical orientation)**. -/
theorem IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k) :
    let θ := Complex.arg (walkGain φ (oddCycleWalk p))
    spectrum ℝ (csgDistMatrix (cycleGraph (2 * p + 1)) φ) =
      Set.range (oddCycleEigenvalue p k θ) := by
  obtain ⟨hp, _⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  exact IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_of_isCycle hφ hunbal hk
    (oddCycleWalk p) (oddCycleWalk_isCycle hp)

private lemma IsConjSkewGain.oddCycleEigenvalue_one_eq_unit_of_isCycle {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle)
    (j : Fin (2 * p + 1)) :
    oddCycleEigenvalue p 1 (Complex.arg (walkGain φ c)) j =
      oddCycleUnitEigenvalue (2 * p + 1) (Complex.arg (walkGain φ c)) j := by
  obtain ⟨hp, hz⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  have hz_c : walkGain φ c ≠ (‖walkGain φ c‖ : ℂ) := by
    rcases IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd hp hφ c hc with
      hgain | hgain
    · rwa [hgain]
    · intro hnorm
      apply hz
      have hstar := congrArg star hnorm
      simpa [hgain, Complex.conj_ofReal] using hstar
  have hsin := sin_half_oddCycleAngle_arg_ne_zero (by omega : 1 ≤ 2 * p + 1) hz_c j
  exact oddCycleEigenvalue_one_eq_oddCycleUnitEigenvalue hp hsin

/-- **Corollary 5.3 (characteristic polynomial, arbitrary cycle orientation/basepoint)**: for an
unbalanced complex unit gain odd cycle `(cycleGraph (2 * p + 1), φ)` (`∀ d, ‖φ d‖ = 1`), the
characteristic polynomial of `D(C_n^φ)` splits over `oddCycleUnitEigenvalue (2 * p + 1) θ`. -/
theorem IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit_of_isCycle {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = 1)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle) :
    let θ := Complex.arg (walkGain φ c)
    (csgDistMatrix (cycleGraph (2 * p + 1)) φ).charpoly =
      ∏ j : Fin (2 * p + 1), (X - C (oddCycleUnitEigenvalue (2 * p + 1) θ j : ℂ)) := by
  rw [IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_of_isCycle hφ hunbal hk c hc]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [IsConjSkewGain.oddCycleEigenvalue_one_eq_unit_of_isCycle hφ hunbal c hc j]

/-- **Corollary 5.3 (characteristic polynomial, canonical orientation)**. -/
theorem IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = 1) :
    let θ := Complex.arg (walkGain φ (oddCycleWalk p))
    (csgDistMatrix (cycleGraph (2 * p + 1)) φ).charpoly =
      ∏ j : Fin (2 * p + 1), (X - C (oddCycleUnitEigenvalue (2 * p + 1) θ j : ℂ)) := by
  obtain ⟨hp, _⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  exact IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd_unit_of_isCycle hφ hunbal hk
    (oddCycleWalk p) (oddCycleWalk_isCycle hp)

/-- **Corollary 5.3 (Hermitian eigenvalue multiset, canonical orientation)**. -/
theorem IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd_unit {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = 1) :
    let hH := IsConjSkewGain.isHermitian_csgDistMatrix hφ (isDistCompat_cycleGraph_odd p φ)
    let θ := Complex.arg (walkGain φ (oddCycleWalk p))
    Finset.univ.val.map hH.eigenvalues =
      Finset.univ.val.map (oddCycleUnitEigenvalue (2 * p + 1) θ) := by
  intro hH θ
  obtain ⟨hp, _⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  rw [IsConjSkewGain.multiset_eigenvalues_csgDistMatrix_cycleGraph_odd hφ hunbal hk]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  exact IsConjSkewGain.oddCycleEigenvalue_one_eq_unit_of_isCycle hφ hunbal (oddCycleWalk p)
    (oddCycleWalk_isCycle hp) j

/-- **Corollary 5.3 (real spectrum set, canonical orientation)**. -/
theorem IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd_unit {p : ℕ}
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ)
    (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = 1) :
    let θ := Complex.arg (walkGain φ (oddCycleWalk p))
    spectrum ℝ (csgDistMatrix (cycleGraph (2 * p + 1)) φ) =
      Set.range (oddCycleUnitEigenvalue (2 * p + 1) θ) := by
  obtain ⟨hp, _⟩ :=
    IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd hφ hunbal
  rw [IsConjSkewGain.spectrum_real_csgDistMatrix_cycleGraph_odd hφ hunbal hk]
  ext x
  simp only [Set.mem_range]
  constructor <;> rintro ⟨j, rfl⟩ <;> refine ⟨j, ?_⟩
  · exact (IsConjSkewGain.oddCycleEigenvalue_one_eq_unit_of_isCycle hφ hunbal (oddCycleWalk p)
      (oddCycleWalk_isCycle hp) j).symm
  · exact IsConjSkewGain.oddCycleEigenvalue_one_eq_unit_of_isCycle hφ hunbal (oddCycleWalk p)
      (oddCycleWalk_isCycle hp) j

end OddCycleSpectrum

/-! ### Non-Vacuity Witnesses (`C₃`, `C₅`) and Section 5 Proof-Step Errata -/

section WitnessesAndErrata

/-- Explicit canonical-form conjugate skew gain on `cycleGraph (2 * p + 1)` assigning
`k * exp (i * θ)` to `2p → 0`, `k * exp (-i * θ)` to `0 → 2p`, and `k` to all remaining darts. -/
noncomputable def oddCycleModelGain (p : ℕ) (k θ : ℝ)
    (d : (cycleGraph (2 * p + 1)).Dart) : ℂ :=
  if d.fst.val = 2 * p ∧ d.snd.val = 0 then (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  else if d.fst.val = 0 ∧ d.snd.val = 2 * p then (k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
  else (k : ℂ)

/-- For `k ≠ 0`, `oddCycleModelGain p k θ` is a conjugate skew gain on `cycleGraph (2 * p + 1)`. -/
theorem isConjSkewGain_oddCycleModelGain {p : ℕ} (k : ℝ) (hk : k ≠ 0) (θ : ℝ) :
    (cycleGraph (2 * p + 1)).IsConjSkewGain (oddCycleModelGain p k θ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · dsimp only [oddCycleModelGain]
    split_ifs <;> simp [hkC, Complex.exp_ne_zero]
  · dsimp only [oddCycleModelGain]
    change (if d.snd.val = 2 * p ∧ d.fst.val = 0 then
        (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      else if d.snd.val = 0 ∧ d.fst.val = 2 * p then
        (k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
      else (k : ℂ)) =
      star (if d.fst.val = 2 * p ∧ d.snd.val = 0 then
          (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        else if d.fst.val = 0 ∧ d.snd.val = 2 * p then
          (k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
        else (k : ℂ))
    by_cases h1 : d.fst.val = 2 * p ∧ d.snd.val = 0
    · have h2 : ¬ (d.snd.val = 2 * p ∧ d.fst.val = 0) := fun h ↦ by
        have hp0 : p = 0 := by omega
        exact d.adj.ne (Fin.ext (by omega))
      have h3 : d.snd.val = 0 ∧ d.fst.val = 2 * p := ⟨h1.2, h1.1⟩
      rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left h1]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_I, mul_neg]
      ring
    · by_cases h2 : d.fst.val = 0 ∧ d.snd.val = 2 * p
      · have h3 : d.snd.val = 2 * p ∧ d.fst.val = 0 := ⟨h2.2, h2.1⟩
        rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
          Complex.conj_I, neg_mul, map_neg]
        ring
      · have h3 : ¬ (d.snd.val = 2 * p ∧ d.fst.val = 0) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h4 : ¬ (d.snd.val = 0 ∧ d.fst.val = 2 * p) := fun h ↦ h1 ⟨h.2, h.1⟩
        rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h1, ite_eq_right h2]
        simp [Complex.conj_ofReal]

/-- For `0 ≤ k`, every dart of `oddCycleModelGain p k θ` has norm `k`. -/
theorem norm_oddCycleModelGain {p : ℕ} (k : ℝ) (hk : 0 ≤ k) (θ : ℝ)
    (d : (cycleGraph (2 * p + 1)).Dart) :
    ‖oddCycleModelGain p k θ d‖ = k := by
  dsimp only [oddCycleModelGain]
  have hnorm_neg : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  split_ifs <;>
    simp [Complex.norm_exp_ofReal_mul_I, hnorm_neg, Real.norm_of_nonneg hk]

/-- Fundamental cycle gain `walkGain (oddCycleModelGain p k θ) (oddCycleWalk p)` equals
`k ^ (2 * p + 1) * exp (i * θ)` for `1 ≤ p`. -/
theorem walkGain_oddCycleWalk_oddCycleModelGain {p : ℕ} (hp : 1 ≤ p) (k θ : ℝ) :
    walkGain (oddCycleModelGain p k θ) (oddCycleWalk p) =
      (k : ℂ) ^ (2 * p + 1) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [walkGain_oddCycleWalk hp]
  have hlast : ∀ i : Fin (2 * p + 1),
      oddCycleModelGain p k θ ⟨(i, i + 1),
        (cycleGraph_adj_iff_eq_add_or_sub (by omega : 3 ≤ 2 * p + 1)).mpr (Or.inl rfl)⟩ =
        if i.val = 2 * p then (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) else (k : ℂ) := by
    intro i
    dsimp only [oddCycleModelGain]
    by_cases hi : i.val = 2 * p
    · have hi1 : (i + 1).val = 0 := by
        rw [Fin.val_add, hi]
        have h1 : (1 : Fin (2 * p + 1)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
        rw [h1, Nat.mod_self]
      have hcond : i.val = 2 * p ∧ (i + 1).val = 0 := ⟨hi, hi1⟩
      rw [ite_eq_left hcond, ite_eq_left hi]
    · have h1 : ¬ (i.val = 2 * p ∧ (i + 1).val = 0) := fun h ↦ hi h.1
      have h2 : ¬ (i.val = 0 ∧ (i + 1).val = 2 * p) := by
        rintro ⟨hi0, hi2p⟩
        have h1v : (1 : Fin (2 * p + 1)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
        rw [Fin.val_add, hi0, zero_add, h1v, Nat.mod_eq_of_lt (by omega)] at hi2p
        omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hi]
  let f : Fin (2 * p + 1) → ℂ := fun i ↦
    if i.val = 2 * p then (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) else (k : ℂ)
  have hprod : (∏ i : Fin (2 * p + 1), f i) =
      (k : ℂ) ^ (2 * p + 1) * Complex.exp ((θ : ℂ) * Complex.I) := by
    let last : Fin (2 * p + 1) := ⟨2 * p, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ last)]
    have hlast_eq : f last = (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [f, last]; simp
    have hrest : (∏ i ∈ Finset.univ.erase last, f i) = (k : ℂ) ^ (2 * p) := by
      have hcongr : (∏ i ∈ Finset.univ.erase last, f i) =
          ∏ _ ∈ Finset.univ.erase last, (k : ℂ) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ last := Finset.ne_of_mem_erase hi
        have hval : i.val ≠ 2 * p := fun hv ↦ hne (Fin.ext hv)
        simp [f, hval]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ last),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hlast_eq, hrest, pow_succ']
    ring
  calc
    ∏ i : Fin (2 * p + 1), oddCycleModelGain p k θ ⟨(i, i + 1), _⟩
      = ∏ i : Fin (2 * p + 1), f i := Finset.prod_congr rfl fun i _ ↦ hlast i
    _ = (k : ℂ) ^ (2 * p + 1) * Complex.exp ((θ : ℂ) * Complex.I) := hprod

/-- For `1 ≤ p`, `0 < k`, and `θ ∈ (-π, π]`, the fundamental cycle argument of
`oddCycleModelGain p k θ` is `θ`. -/
theorem arg_walkGain_oddCycleWalk_oddCycleModelGain {p : ℕ} (hp : 1 ≤ p) (k θ : ℝ)
    (hk : 0 < k) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    Complex.arg (walkGain (oddCycleModelGain p k θ) (oddCycleWalk p)) = θ := by
  rw [walkGain_oddCycleWalk_oddCycleModelGain hp k θ, ← Complex.ofReal_pow,
    Complex.arg_real_mul _ (pow_pos hk _), Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨hθ1, hθ2⟩

/-- For `1 ≤ p`, `0 < k`, `θ ∈ (-π, π]`, and `θ ≠ 0`, `oddCycleModelGain p k θ` is unbalanced on
`cycleGraph (2 * p + 1)`. -/
theorem not_isConjSkewBalanced_oddCycleModelGain {p : ℕ} (hp : 1 ≤ p) (k θ : ℝ)
    (hk : 0 < k) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (hθ0 : θ ≠ 0) :
    ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced (oddCycleModelGain p k θ) := by
  intro hbal
  have hval := hbal 0 (oddCycleWalk p) (oddCycleWalk_isCycle hp)
  have harg : Complex.arg (walkGain (oddCycleModelGain p k θ) (oddCycleWalk p)) = 0 := by
    rw [hval, Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
  rw [arg_walkGain_oddCycleWalk_oddCycleModelGain hp k θ hk hθ1 hθ2] at harg
  exact hθ0 harg

/-- For `1 ≤ p`, `0 < k`, and `θ ∈ (-π, π]`, the distance matrix of
`(cycleGraph (2 * p + 1), oddCycleModelGain p k θ)` equals `oddCycleSwitchedDistMatrix p k θ`. -/
theorem csgDistMatrix_oddCycleModelGain {p : ℕ} (hp : 1 ≤ p) (k θ : ℝ)
    (hk : 0 < k) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    csgDistMatrix (cycleGraph (2 * p + 1)) (oddCycleModelGain p k θ) =
      oddCycleSwitchedDistMatrix p k θ := by
  have hφ := isConjSkewGain_oddCycleModelGain (p := p) k hk.ne' θ
  have hn : 3 ≤ 2 * p + 1 := by omega
  have hpot : oddCycleSwitchPot hp hφ = 1 := by
    ext u
    change (oddCycleSwitchPot hp hφ u : ℂ) = 1
    have hunit : ∀ L : ℕ, L ≤ 2 * p →
        walkGain (conjSkewUnit (oddCycleModelGain p k θ)) (cycleFwdWalk hn 0 L) = 1 := by
      intro L hL
      rw [walkGain_cycleFwdWalk_prod hn]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi_lt : i < 2 * p := (Finset.mem_range.mp hi).trans_le hL
      have h0i : (0 + (i : Fin (2 * p + 1))).val = i := by
        rw [zero_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h0i1 : ¬ ((0 + (i : Fin (2 * p + 1))).val = 2 * p ∧
          (0 + ((i + 1 : ℕ) : Fin (2 * p + 1))).val = 0) := fun h ↦ by omega
      have h0i2 : ¬ ((0 + (i : Fin (2 * p + 1))).val = 0 ∧
          (0 + ((i + 1 : ℕ) : Fin (2 * p + 1))).val = 2 * p) := by
        rintro ⟨hi0, hi2p⟩
        rw [h0i] at hi0
        subst hi0
        have h1v : (0 + ((0 + 1 : ℕ) : Fin (2 * p + 1))).val = 1 := by
          rw [zero_add, zero_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [h1v] at hi2p
        omega
      have hadj : (cycleGraph (2 * p + 1)).Adj
          (0 + (i : Fin (2 * p + 1))) (0 + ((i + 1 : ℕ) : Fin (2 * p + 1))) :=
        (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl (by push_cast; abel))
      have hd : oddCycleModelGain p k θ
          ⟨(0 + (i : Fin (2 * p + 1)), 0 + ((i + 1 : ℕ) : Fin (2 * p + 1))), hadj⟩ =
          (k : ℂ) := by
        dsimp only [oddCycleModelGain]
        rw [ite_eq_right h0i1, ite_eq_right h0i2]
      rw [conjSkewUnit_apply, hd, Complex.norm_real, Real.norm_of_nonneg hk.le]
      exact div_self (Complex.ofReal_ne_zero.mpr hk.ne')
    have hu_le : u.val ≤ 2 * p := Nat.le_of_lt_succ u.isLt
    change star (walkGain (conjSkewUnit (oddCycleModelGain p k θ))
      (Walk.copy (cycleFwdWalk hn 0 u.val) rfl ((zero_add _).trans (Fin.cast_val_eq_self u)))) = 1
    rw [walkGain_copy, hunit u.val hu_le, star_one]
  have hsw := IsConjSkewGain.csgDistMatrix_conjSkewSwitch_oddCycleSwitchPot hp hφ
    (norm_oddCycleModelGain k hk.le θ)
  rw [hpot, conjSkewSwitch_one,
    arg_walkGain_oddCycleWalk_oddCycleModelGain hp k θ hk hθ1 hθ2] at hsw
  exact hsw

/-- Disproof of the line 345 claim ("The matrix being a real symmetric one"): for the unbalanced
unit-gain 3-cycle `oddCycleModelGain 1 1 (π / 2)` (`2 → 0 : i`), `D(C₃^φ)` is Hermitian yet fails
to have real entries (`(D 0 2).im = -1 ≠ 0`). -/
theorem csgDistMatrix_c3_unit_not_real :
    let D := csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 1 (Real.pi / 2))
    D.IsHermitian ∧ (D 0 2).im ≠ 0 := by
  intro D
  have hφ := isConjSkewGain_oddCycleModelGain (p := 1) 1 one_ne_zero (Real.pi / 2)
  have hH : D.IsHermitian :=
    IsConjSkewGain.isHermitian_csgDistMatrix hφ (isDistCompat_cycleGraph_odd 1 _)
  refine ⟨hH, ?_⟩
  have hD : D = oddCycleSwitchedDistMatrix 1 1 (Real.pi / 2) :=
    csgDistMatrix_oddCycleModelGain (p := 1) le_rfl 1 (Real.pi / 2) zero_lt_one
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hD, oddCycleSwitchedDistMatrix_def]
  have hv1 : ¬ ((2 : Fin 3) - 0).val ≤ 1 := by decide
  have hv2 : ¬ ((2 : Fin 3) ≤ 0) := by decide
  rw [ite_eq_right hv1, ite_eq_right hv2]
  have huv : ((0 : Fin 3) - 2).val = 1 := by decide
  rw [huv, ← Complex.ofReal_neg, Complex.exp_mul_I]
  simp

/-- Disproof of symmetry in line 345: for `oddCycleModelGain 1 1 (π / 2)`, `D(C₃^φ)ᵀ ≠ D(C₃^φ)`. -/
theorem csgDistMatrix_c3_unit_not_symmetric :
    (csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 1 (Real.pi / 2)))ᵀ ≠
      csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 1 (Real.pi / 2)) := by
  intro hsym
  have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) hsym
  have hφ := isConjSkewGain_oddCycleModelGain (p := 1) 1 one_ne_zero (Real.pi / 2)
  have hH := IsConjSkewGain.isHermitian_csgDistMatrix hφ (isDistCompat_cycleGraph_odd 1 _)
  have h20 : csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 1 (Real.pi / 2)) 2 0 =
      star (csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 1 (Real.pi / 2)) 0 2) := by
    simpa [Matrix.conjTranspose_apply] using (hH.apply 2 0).symm
  rw [Matrix.transpose_apply, h20] at hent
  have him := congrArg Complex.im hent
  rw [Complex.star_def, Complex.conj_im] at him
  exact csgDistMatrix_c3_unit_not_real.2 (by linarith)

private lemma oddCycleAngle_c3_vals (j : Fin 3) :
    oddCycleAngle 3 (Real.pi / 2) j =
      match j with
      | 0 => Real.pi / 6
      | 1 => Real.pi - Real.pi / 6
      | 2 => Real.pi + Real.pi / 2 := by
  fin_cases j <;> simp only [oddCycleAngle_def] <;> push_cast <;> ring

/-- Disproof of the line 346 eigenvector equation on `C₃` with `k = 2`, `θ = π / 2`: the omitted
`k^r` factor yields `λ_text = √3` instead of the true eigenvalue `2√3`, so `D *ᵥ v ≠ λ_text • v`. -/
theorem oddCycleLine346_not_eigenvector_c3_k2 :
    let D := csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 2 (Real.pi / 2))
    let ρ : ℂ := Complex.exp ((oddCycleAngle 3 (Real.pi / 2) 0 : ℂ) * Complex.I)
    let v : Fin 3 → ℂ := fun u ↦ ρ ^ (u.val + 1)
    let lamText : ℂ :=
      ∑ r ∈ Finset.Icc (1 : ℕ) 1, (r : ℂ) * ρ ^ r +
        Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          ∑ r ∈ Finset.Icc (1 : ℕ) 1, (r : ℂ) * ρ ^ (3 - r)
    D *ᵥ v = ((2 * Real.sqrt 3 : ℝ) : ℂ) • v ∧ D *ᵥ v ≠ lamText • v := by
  intro D ρ v lamText
  have hD : D = oddCycleSwitchedDistMatrix 1 2 (Real.pi / 2) :=
    csgDistMatrix_oddCycleModelGain (p := 1) le_rfl 2 (Real.pi / 2) two_pos
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hφ := isConjSkewGain_oddCycleModelGain (p := 1) 2 two_ne_zero (Real.pi / 2)
  have hunbal := not_isConjSkewBalanced_oddCycleModelGain (p := 1) le_rfl 2 (Real.pi / 2) two_pos
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
  have hden := IsConjSkewGain.oddCycleSumDen_cycleGraph_odd_ne_zero hφ hunbal
    (norm_oddCycleModelGain 2 two_pos.le _) (oddCycleWalk 1) (oddCycleWalk_isCycle le_rfl) 0
  rw [arg_walkGain_oddCycleWalk_oddCycleModelGain le_rfl 2 (Real.pi / 2) two_pos
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hden
  have hlam0 : oddCycleEigenvalue 1 2 (Real.pi / 2) 0 = 2 * Real.sqrt 3 := by
    rw [oddCycleEigenvalue_eq_two_mul_sum hden, Finset.Icc_self, Finset.sum_singleton,
      oddCycleAngle_c3_vals 0]
    simp [Real.cos_pi_div_six]
    ring
  have htrue : D *ᵥ v = ((2 * Real.sqrt 3 : ℝ) : ℂ) • v := by
    ext u
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hpow1 : ∀ w : Fin 3, D u w * v w =
        (oddCycleSwitchedDistMatrix 1 2 (Real.pi / 2) u w * ρ ^ w.val) * ρ := fun w ↦ by
      change D u w * ρ ^ (w.val + 1) = _
      rw [hD, pow_succ]
      ring
    simp_rw [hpow1, ← Finset.sum_mul]
    dsimp only [ρ]
    rw [oddCycleSwitchedDistMatrix_mul_pow 1 2 (Real.pi / 2) hden u, hlam0]
    change ((2 * Real.sqrt 3 : ℝ) : ℂ) * ρ ^ u.val * ρ =
      ((2 * Real.sqrt 3 : ℝ) : ℂ) * ρ ^ (u.val + 1)
    rw [pow_succ]
    ring
  have hlamText : lamText = (Real.sqrt 3 : ℂ) := by
    dsimp only [lamText]
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, pow_one,
      Finset.sum_singleton, Nat.cast_one, one_mul]
    have hρ3 : ρ ^ 3 = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) :=
      oddCycleRoot_pow_odd (p := 1) (Real.pi / 2) 0
    have hexp_mul : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * ρ ^ 2 = star ρ := by
      have hρ_ne : ρ ≠ 0 := Complex.exp_ne_zero _
      have hstar : ρ * star ρ = 1 := by
        rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I,
          Complex.ofReal_one, one_pow]
      have hid : ρ * (Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * ρ ^ 2) =
          ρ * star ρ := by
        calc
          ρ * (Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * ρ ^ 2)
            = Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * ρ ^ 3 := by ring
          _ = Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
                ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by rw [hρ3, ← Complex.exp_add]
          _ = 1 := by simp
          _ = ρ * star ρ := hstar.symm
      exact mul_left_cancel₀ hρ_ne hid
    rw [show (3 - 1 : ℕ) = 2 by rfl, hexp_mul, exp_ofReal_mul_I_add_star, oddCycleAngle_c3_vals 0,
      Real.cos_pi_div_six]
    push_cast
    ring
  refine ⟨htrue, fun hbad ↦ ?_⟩
  have h0 := congrArg (fun f : Fin 3 → ℂ ↦ f 0) (htrue.symm.trans hbad)
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hlamText] at h0
  have hv0 : v 0 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have heq : ((2 * Real.sqrt 3 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ) := mul_right_cancel₀ hv0 h0
  have hre : 2 * Real.sqrt 3 = Real.sqrt 3 := Complex.ofReal_injective heq
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Moreover, line 346's `√3` fails to be a root of `D(C₃^φ).charpoly = X^3 - 12 X` for `k = 2`,
`θ = π / 2`. -/
theorem oddCycleLine346_eval_charpoly_ne_zero_c3_k2 :
    let D := csgDistMatrix (cycleGraph 3) (oddCycleModelGain 1 2 (Real.pi / 2))
    D.charpoly = X ^ 3 - C (12 : ℂ) * X ∧
      Polynomial.eval (Real.sqrt 3 : ℂ) D.charpoly ≠ 0 := by
  intro D
  have hφ := isConjSkewGain_oddCycleModelGain (p := 1) 2 two_ne_zero (Real.pi / 2)
  have hunbal := not_isConjSkewBalanced_oddCycleModelGain (p := 1) le_rfl 2 (Real.pi / 2) two_pos
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
  have hk := norm_oddCycleModelGain (p := 1) 2 two_pos.le (Real.pi / 2)
  have hchar := IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd hφ hunbal hk
  rw [arg_walkGain_oddCycleWalk_oddCycleModelGain le_rfl 2 (Real.pi / 2) two_pos
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hchar
  have hden := IsConjSkewGain.oddCycleSumDen_cycleGraph_odd_ne_zero hφ hunbal hk
    (oddCycleWalk 1) (oddCycleWalk_isCycle le_rfl)
  rw [arg_walkGain_oddCycleWalk_oddCycleModelGain le_rfl 2 (Real.pi / 2) two_pos
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hden
  have heig : ∀ j : Fin 3,
      oddCycleEigenvalue 1 2 (Real.pi / 2) j =
        match j with
        | 0 => 2 * Real.sqrt 3
        | 1 => -2 * Real.sqrt 3
        | 2 => 0 := fun j ↦ by
    rw [oddCycleEigenvalue_eq_two_mul_sum (hden j), Finset.Icc_self, Finset.sum_singleton,
      oddCycleAngle_c3_vals j]
    fin_cases j
    · simp [Real.cos_pi_div_six]; ring
    · simp [Real.cos_pi_sub, Real.cos_pi_div_six]; ring
    · dsimp only
      rw [Nat.cast_one, one_mul, one_mul, pow_one, add_comm Real.pi, Real.cos_add_pi,
        Real.cos_pi_div_two]
      ring
  have hchar_exact : D.charpoly = X ^ 3 - C (12 : ℂ) * X := by
    rw [hchar, Fin.prod_univ_three, heig 0, heig 1, heig 2]
    have hsq3 : (C (Real.sqrt 3 : ℂ)) ^ 2 = C (3 : ℂ) := by
      rw [← map_pow, show (Real.sqrt 3 : ℂ) ^ 2 = (3 : ℂ) by
        norm_cast; exact Real.sq_sqrt (by norm_num)]
    simp only [Complex.ofReal_zero, C_0, sub_zero, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, map_mul, map_neg, map_ofNat]
    have hexp :
        (X - 2 * C (Real.sqrt 3 : ℂ)) * (X - -2 * C (Real.sqrt 3 : ℂ)) * X =
          (X ^ 2 - 4 * C (Real.sqrt 3 : ℂ) ^ 2) * X := by
      ring
    rw [hexp, hsq3]
    rw [show (4 : ℂ[X]) * C (3 : ℂ) = (12 : ℂ[X]) by
      rw [map_ofNat (C : ℂ →+* ℂ[X]) 3]; norm_num]
    ring
  refine ⟨hchar_exact, fun hzero ↦ ?_⟩
  rw [hchar_exact, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at hzero
  have hs3 : (Real.sqrt 3 : ℂ) ^ 3 = (3 : ℂ) * (Real.sqrt 3 : ℂ) := by
    norm_cast
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [hs3] at hzero
  have h1 : (9 : ℂ) * (Real.sqrt 3 : ℂ) = 0 := by linear_combination -hzero
  have h2 : (Real.sqrt 3 : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact hs3_pos.ne' (Complex.ofReal_injective h2)

/-- Non-vacuity witness for `p = 2 ≥ 2` (`C₅`) and `k = 2 ≠ 1`: `oddCycleModelGain 2 2 (π / 2)`
jointly satisfies every hypothesis of Theorem 5.2 and matches its closed-form characteristic
polynomial. -/
theorem c5_k2_charpoly_witness :
    let φ := oddCycleModelGain 2 2 (Real.pi / 2)
    (cycleGraph 5).IsConjSkewGain φ ∧
      ¬ (cycleGraph 5).IsConjSkewBalanced φ ∧
      (∀ d : (cycleGraph 5).Dart, ‖φ d‖ = 2) ∧
      (csgDistMatrix (cycleGraph 5) φ).charpoly =
        ∏ j : Fin 5, (X - C (oddCycleEigenvalue 2 2 (Real.pi / 2) j : ℂ)) := by
  have hφ := isConjSkewGain_oddCycleModelGain (p := 2) 2 two_ne_zero (Real.pi / 2)
  have hunbal := not_isConjSkewBalanced_oddCycleModelGain (p := 2) (by decide) 2 (Real.pi / 2)
    two_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
  have hk := norm_oddCycleModelGain (p := 2) 2 two_pos.le (Real.pi / 2)
  have hchar := IsConjSkewGain.charpoly_csgDistMatrix_cycleGraph_odd hφ hunbal hk
  rw [arg_walkGain_oddCycleWalk_oddCycleModelGain (by decide) 2 (Real.pi / 2) two_pos
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hchar
  exact ⟨hφ, hunbal, hk, hchar⟩

end WitnessesAndErrata

end Papers.arxiv_2307_05718
