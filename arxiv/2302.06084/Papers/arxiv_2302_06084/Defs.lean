module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lvzhou Li, Jingquan Luo, "Concise and
   Efficient Quantum Algorithms for Distribution Closeness Testing", arXiv:2302.06084,
   https://arxiv.org/abs/2302.06084. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Order.Chebyshev

/-!
# Query-Access Models and Distribution Closeness Testing Definitions

This module formalizes Section 1.1 (Query-access models and problem statements) of
Lvzhou Li and Jingquan Luo, *Concise and Efficient Quantum Algorithms for Distribution Closeness
Testing* (`arXiv:2302.06084`).

## Main definitions

- `Papers.arxiv_2302_06084.lpDist`: the $l^\alpha$-distance $\|p - q\|_\alpha$ between two
  classical probability distributions on `Fin n`.
- `Papers.arxiv_2302_06084.iidSamplePMF`: classical i.i.d. sampling access (Definition 1,
  `main.tex:111-113`).
- `Papers.arxiv_2302_06084.PurifiedQueryOracle`: purified quantum query-access oracle
  (Definition 2, , `main.tex:117-123`).
- `Papers.arxiv_2302_06084.PairOracleCircuit`, `Papers.arxiv_2302_06084.QuantumPairTester`:
  structural quantum oracle circuits and testers with explicit oracle-call counting.
- `Papers.arxiv_2302_06084.QuantumPairTester.DecidesLpCloseness`,
  `Papers.arxiv_2302_06084.QuantumPairTester.DecidesRobustLpCloseness`: $l^\alpha$-closeness
  testing and robust $l^\alpha$-closeness testing (Definition 3, `main.tex:129-131`).

## Main results

- `Papers.arxiv_2302_06084.lpDist_one_eq_two_mul_dist`: $l^1$-distance equals twice the
  statistical distance of `Cslib.Probability.PMF`.
- `Papers.arxiv_2302_06084.lpDist_one_le_sqrt_mul_lpDist_two`: Cauchy-Schwarz inequality
  $\|p - q\|_1 \le \sqrt{n} \|p - q\|_2$.
- `Papers.arxiv_2302_06084.PurifiedQueryOracle.exists_of_pmf`: every finite probability
  distribution admits an explicit purified quantum query-access oracle.
-/

public section

namespace Papers.arxiv_2302_06084

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder

section ClassicalDistributions

variable {n : ℕ}

/-- Sum of real probabilities of a finite `PMF` equals `1`. -/
theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]

/-- Each entry of a `PMF` has real value at most `1`. -/
theorem pmf_toReal_le_one {α : Type*} (p : PMF α) (a : α) : (p a).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)

/-- The $l^\alpha$-distance $\|p - q\|_\alpha := (\sum_{i=1}^n |p_i - q_i|^\alpha)^{1/\alpha}$
between two probability distributions on `Fin n` (`main.tex:107`). -/
noncomputable def lpDist (α : ℝ) (p q : PMF (Fin n)) : ℝ :=
  (∑ i : Fin n, |(p i).toReal - (q i).toReal| ^ α) ^ (1 / α)

/-- The $l^\alpha$-distance is nonnegative. -/
theorem lpDist_nonneg (α : ℝ) (p q : PMF (Fin n)) : 0 ≤ lpDist α p q :=
  Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- The $l^\alpha$-distance is symmetric. -/
theorem lpDist_comm (α : ℝ) (p q : PMF (Fin n)) : lpDist α p q = lpDist α q p := by
  simp only [lpDist, abs_sub_comm]

/-- The $l^\alpha$-distance from a distribution to itself is `0` for `α > 0`. -/
theorem lpDist_self {α : ℝ} (hα : 0 < α) (p : PMF (Fin n)) : lpDist α p p = 0 := by
  simp [lpDist, Real.zero_rpow hα.ne', Real.zero_rpow (inv_pos.mpr hα).ne']

/-- The $l^1$-distance equals $\sum_{i} |p_i - q_i|$. -/
theorem lpDist_one_eq (p q : PMF (Fin n)) :
    lpDist 1 p q = ∑ i : Fin n, |(p i).toReal - (q i).toReal| := by
  simp [lpDist]

open scoped Cslib.Probability.PMF in
/-- The $l^1$-distance is twice the statistical distance from `Cslib.Probability.PMF`. -/
theorem lpDist_one_eq_two_mul_dist (p q : PMF (Fin n)) :
    lpDist 1 p q = 2 * dist p q := by
  rw [lpDist_one_eq, Cslib.Probability.PMF.dist_eq]
  ring

/-- The $l^2$-distance equals $\sqrt{\sum_i (p_i - q_i)^2}$. -/
theorem lpDist_two_eq (p q : PMF (Fin n)) :
    lpDist 2 p q = Real.sqrt (∑ i : Fin n, ((p i).toReal - (q i).toReal) ^ 2) := by
  rw [lpDist, Real.sqrt_eq_rpow]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- The squared $l^2$-distance equals $\sum_i (p_i - q_i)^2$. -/
theorem lpDist_two_sq (p q : PMF (Fin n)) :
    lpDist 2 p q ^ 2 = ∑ i : Fin n, ((p i).toReal - (q i).toReal) ^ 2 := by
  rw [lpDist_two_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- For `α > 0`, the $l^\alpha$-distance vanishes if and only if the distributions are equal. -/
theorem lpDist_eq_zero_iff {α : ℝ} (hα : 0 < α) (p q : PMF (Fin n)) :
    lpDist α p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, |(p i).toReal - (q i).toReal| ^ α :=
      sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsum : ∑ i : Fin n, |(p i).toReal - (q i).toReal| ^ α = 0 := by
      have hpow := congrArg (· ^ α) h
      rw [lpDist, one_div, Real.rpow_inv_rpow hsum_nonneg hα.ne',
        Real.zero_rpow hα.ne'] at hpow
      exact hpow
    ext i
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ ↦
      Real.rpow_nonneg (abs_nonneg _) α).mp hsum i (mem_univ i)
    have habs : |(p i).toReal - (q i).toReal| = 0 := by
      by_contra hne
      have hpos : 0 < |(p i).toReal - (q i).toReal| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos α).ne' hi
    have hreal : (p i).toReal = (q i).toReal := sub_eq_zero.mp (abs_eq_zero.mp habs)
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top i) (q.apply_ne_top i)).mp hreal
  · rintro rfl
    exact lpDist_self hα p

/-- The squared $l^2$-distance between two probability distributions is at most `2`. -/
theorem lpDist_two_sq_le_two (p q : PMF (Fin n)) : lpDist 2 p q ^ 2 ≤ 2 := by
  rw [lpDist_two_sq]
  calc
    ∑ i : Fin n, ((p i).toReal - (q i).toReal) ^ 2
        ≤ ∑ i : Fin n, ((p i).toReal ^ 2 + (q i).toReal ^ 2) := by
          refine sum_le_sum fun i _ ↦ ?_
          have hp := ENNReal.toReal_nonneg (a := p i)
          have hq := ENNReal.toReal_nonneg (a := q i)
          nlinarith
    _ ≤ ∑ i : Fin n, ((p i).toReal + (q i).toReal) := by
          refine sum_le_sum fun i _ ↦ ?_
          have hp0 := ENNReal.toReal_nonneg (a := p i)
          have hq0 := ENNReal.toReal_nonneg (a := q i)
          have hp1 := pmf_toReal_le_one p i
          have hq1 := pmf_toReal_le_one q i
          nlinarith
    _ = (∑ i : Fin n, (p i).toReal) + ∑ i : Fin n, (q i).toReal := sum_add_distrib
    _ = 2 := by rw [pmf_sum_toReal, pmf_sum_toReal]; norm_num

/-- Cauchy-Schwarz inequality: $\|p - q\|_1 \le \sqrt{n} \|p - q\|_2$ (`main.tex:155`). -/
theorem lpDist_one_le_sqrt_mul_lpDist_two (p q : PMF (Fin n)) :
    lpDist 1 p q ≤ Real.sqrt n * lpDist 2 p q := by
  have hsq : lpDist 1 p q ^ 2 ≤ (Real.sqrt n * lpDist 2 p q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), lpDist_one_eq, lpDist_two_sq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
      (f := fun i ↦ |(p i).toReal - (q i).toReal|)
    simpa [card_univ, Fintype.card_fin, sq_abs] using hcs
  exact (sq_le_sq₀ (lpDist_nonneg 1 p q)
    (mul_nonneg (Real.sqrt_nonneg _) (lpDist_nonneg 2 p q))).mp hsq

/-- Classical i.i.d. sampling distribution for `k` independent draws from a classical distribution
`p` on `Fin n` (Definition 1, Sampling, `main.tex:111-113`). -/
noncomputable def iidSamplePMF (p : PMF (Fin n)) (k : ℕ) : PMF (Fin k → Fin n) :=
  PMF.ofFintype (fun s ↦ ∏ j : Fin k, p (s j)) <| by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin n) ↦ p i)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    have hsum : ∑ i : Fin n, p i = 1 := by
      have h := p.tsum_coe
      rwa [tsum_fintype] at h
    exact hsum

/-- Probability of observing a tuple `s` under `k` i.i.d. classical samples from `p`. -/
theorem iidSamplePMF_apply (p : PMF (Fin n)) (k : ℕ) (s : Fin k → Fin n) :
    iidSamplePMF p k s = ∏ j : Fin k, p (s j) := by
  rfl

/-- A single classical sample from `p` yields outcome `i` with probability `p i`. -/
theorem iidSamplePMF_one_apply (p : PMF (Fin n)) (s : Fin 1 → Fin n) :
    iidSamplePMF p 1 s = p (s 0) := by
  simp [iidSamplePMF_apply]

end ClassicalDistributions

section PurifiedOracle

/-- The tensor product state `|φ⟩_A ⊗ |i⟩_B` in `EuclideanSpace ℂ (ιA × Fin n)`. -/
noncomputable def tensorKet {ιA : Type*} {n : ℕ}
    (φ : EuclideanSpace ℂ ιA) (i : Fin n) : EuclideanSpace ℂ (ιA × Fin n) :=
  WithLp.toLp 2 fun p ↦ if p.2 = i then φ.ofLp p.1 else 0

/-- Entry formula for `tensorKet`. -/
theorem tensorKet_apply {ιA : Type*} {n : ℕ}
    (φ : EuclideanSpace ℂ ιA) (i : Fin n) (a : ιA) (j : Fin n) :
    (tensorKet φ i).ofLp (a, j) = if j = i then φ.ofLp a else 0 := by
  rfl

/-- Inner product of two tensor product states `|φ⟩_A ⊗ |i⟩_B` and `|ψ⟩_A ⊗ |j⟩_B`. -/
theorem inner_tensorKet {ιA : Type*} [Fintype ιA] {n : ℕ}
    (φ ψ : EuclideanSpace ℂ ιA) (i j : Fin n) :
    inner ℂ (tensorKet φ i) (tensorKet ψ j) = if i = j then inner ℂ φ ψ else 0 := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, tensorKet_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  · simp only [hij, ↓reduceIte]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · simp [hki]

/-- Norm of `|φ⟩_A ⊗ |i⟩_B` equals `‖φ‖`. -/
theorem norm_tensorKet {ιA : Type*} [Fintype ιA] {n : ℕ}
    (φ : EuclideanSpace ℂ ιA) (i : Fin n) : ‖tensorKet φ i‖ = ‖φ‖ := by
  have hsq : ‖tensorKet φ i‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_eq_single i (fun k _ hk ↦ by simp [tensorKet_apply, hk]) (by simp)]
    simp [tensorKet_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Purified quantum query-access oracle for a classical distribution `p` on `Fin n`
(Definition 2, , `main.tex:117-123`).

A unitary `U_p` on registers `A × B` satisfies
`U_p |a₀⟩_A |0⟩_B = ∑_i √(p_i) |φ_i⟩_A |i⟩_B` with orthonormal ancillas `⟨φ_i | φ_j⟩ = δ_{ij}`. -/
@[ext]
structure PurifiedQueryOracle (ιA : Type*) [Fintype ιA] [DecidableEq ιA]
    (a₀ : ιA) {n : ℕ} [NeZero n] (p : PMF (Fin n)) where
  /-- The unitary oracle `U_p` acting on registers `A` and `B`. -/
  unitary : Matrix.unitaryGroup (ιA × Fin n) ℂ
  /-- The orthonormal ancilla states `|φ_i⟩_A` for `i : Fin n`. -/
  ancilla : Fin n → EuclideanSpace ℂ ιA
  /-- Orthonormality condition `⟨φ_i | φ_j⟩ = δ_{ij}`. -/
  orthonormal_ancilla : Orthonormal ℂ ancilla
  /-- Action of `U_p` on the initial state `|a₀⟩_A |0⟩_B`. -/
  apply_ket_zero :
    unitaryEquiv unitary (ket (a₀, (0 : Fin n))) =
      ∑ i : Fin n, ((Real.sqrt (p i).toReal : ℝ) : ℂ) • tensorKet (ancilla i) i

/-- Householder reflection unitary mapping a real-coordinate unit vector `u` to a real-coordinate
unit vector `v`. -/
private noncomputable def realHouseholder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) :
    Matrix.unitaryGroup ι ℂ := by
  classical
  by_cases huv : u = v
  · exact 1
  · let d : ι → ℝ := fun x ↦ u x - v x
    have hd_pos : 0 < ∑ x, d x ^ 2 := by
      have hne : ∃ x, d x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact huv (funext fun x ↦ sub_eq_zero.mp (hall x))
      obtain ⟨x₀, hx₀⟩ := hne
      exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    let c : ℝ := ∑ x, d x ^ 2
    let A : Matrix ι ι ℂ := Matrix.of fun x y ↦ (((2 / c) * d x * d y : ℝ) : ℂ)
    let H : Matrix ι ι ℂ := 1 - A
    refine ⟨H, ?_⟩
    have hHerm : H.IsHermitian := by
      ext x y
      simp only [H, A, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, map_sub, Complex.star_def, Complex.conj_ofReal]
      congr 1
      · by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy, Ne.symm hxy]
      · congr 1; ring
    have hsq : H * H = 1 := by
      have hAA : A * A = (2 : ℂ) • A := by
        ext x y
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        have hstep : ∀ z : ι,
            A x z * A z y = ((((2 / c) ^ 2 * d x * d y) * d z ^ 2 : ℝ) : ℂ) := fun z ↦ by
          simp only [A, Matrix.of_apply]
          push_cast; ring
        rw [sum_congr rfl fun z _ ↦ hstep z, ← Complex.ofReal_sum, ← mul_sum]
        have hc : c ≠ 0 := hd_pos.ne'
        have hval : (2 / c) ^ 2 * d x * d y * c = 2 * ((2 / c) * d x * d y) := by
          field_simp
        change (((2 / c) ^ 2 * d x * d y * c : ℝ) : ℂ) = 2 * (((2 / c) * d x * d y : ℝ) : ℂ)
        rw [hval]
        push_cast; rfl
      calc
        H * H = (1 - A) * (1 - A) := rfl
        _ = 1 - A - A + A * A := by noncomm_ring
        _ = 1 - A - A + (2 : ℂ) • A := by rw [hAA]
        _ = 1 := by rw [two_smul]; abel
    exact hHerm.mem_unitaryGroup_of_mul_self hsq

private theorem realHouseholder_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (hu : ∑ x, u x ^ 2 = 1) (hv : ∑ x, v x ^ 2 = 1) :
    (realHouseholder u v : Matrix ι ι ℂ) *ᵥ (fun x ↦ (u x : ℂ)) = fun x ↦ (v x : ℂ) := by
  classical
  unfold realHouseholder
  split_ifs with huv
  · subst huv
    simp
  · let d : ι → ℝ := fun z ↦ u z - v z
    let c : ℝ := ∑ z, d z ^ 2
    have hd_pos : 0 < c := by
      have hne : ∃ z, d z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact huv (funext fun z ↦ sub_eq_zero.mp (hall z))
      obtain ⟨z₀, hz₀⟩ := hne
      exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨z₀, mem_univ z₀, sq_pos_of_ne_zero hz₀⟩
    have hdot : ∑ z : ι, d z * u z = c / 2 := by
      have h1 : c = (∑ z, u z ^ 2) - 2 * (∑ z, u z * v z) + ∑ z, v z ^ 2 := by
        have hstep : ∀ z : ι, d z ^ 2 = u z ^ 2 - 2 * (u z * v z) + v z ^ 2 := fun z ↦ by
          simp only [d]; ring
        simp only [c, hstep, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      have hdu : ∑ z, d z * u z = (∑ z, u z ^ 2) - ∑ z, u z * v z := by
        have hstep : ∀ z : ι, d z * u z = u z ^ 2 - u z * v z := fun z ↦ by
          simp only [d]; ring
        simp only [hstep, sum_sub_distrib]
      linarith
    let A : Matrix ι ι ℂ := Matrix.of fun x y ↦ (((2 / c) * d x * d y : ℝ) : ℂ)
    change (1 - A) *ᵥ (fun z ↦ (u z : ℂ)) = fun z ↦ (v z : ℂ)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext x
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hsum :
        ∑ z : ι, A x z * (u z : ℂ) =
        ((((2 / c) * d x) * (∑ z : ι, d z * u z) : ℝ) : ℂ) := by
      have hterm : ∀ z : ι,
          A x z * (u z : ℂ) = ((((2 / c) * d x) * (d z * u z) : ℝ) : ℂ) := fun z ↦ by
        simp only [A, Matrix.of_apply]
        push_cast; ring
      simp only [hterm, ← Complex.ofReal_sum, ← mul_sum]
    rw [hsum, hdot]
    have hc : c ≠ 0 := hd_pos.ne'
    have hval : u x - (2 / c) * d x * (c / 2) = v x := by
      have : (2 / c) * d x * (c / 2) = d x := by field_simp
      rw [this]
      simp [d]
    rw [← Complex.ofReal_sub, hval]

/-- Every classical probability distribution `p` on `Fin n` admits a purified quantum
query-access oracle on ancilla register `Fin n` with `a₀ = 0` and `|φ_i⟩ = |i⟩`. -/
theorem PurifiedQueryOracle.exists_of_pmf {n : ℕ} [NeZero n] (p : PMF (Fin n)) :
    Nonempty (PurifiedQueryOracle (Fin n) 0 p) := by
  let u : Fin n × Fin n → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
  let v : Fin n × Fin n → ℝ := fun q ↦ if q.1 = q.2 then Real.sqrt (p q.2).toReal else 0
  have hu : ∑ q : Fin n × Fin n, u q ^ 2 = 1 := by
    simp [u]
  have hv : ∑ q : Fin n × Fin n, v q ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, v (i, j) ^ 2 = (p i).toReal := fun i ↦ by
      rw [sum_eq_single i (fun j _ hj ↦ by simp [v, hj.symm]) (by simp)]
      simp [v, Real.sq_sqrt ENNReal.toReal_nonneg]
    simp only [hrow, pmf_sum_toReal]
  refine ⟨⟨realHouseholder u v, fun i ↦ ket i, ?_, ?_⟩⟩
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [PiLp.inner_apply, ket_apply]
    by_cases hij : i = j
    · subst hij
      rw [sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    · simp only [hij, ↓reduceIte]
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  · ext ⟨a, b⟩
    have hket : (ket ((0 : Fin n), (0 : Fin n))).ofLp = fun q ↦ (u q : ℂ) := by
      ext q
      simp only [ket_apply, u]
      split_ifs <;> simp
    rw [unitaryEquiv_apply, hket, realHouseholder_mulVec u v hu hv,
      WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorKet_apply, ket_apply,
      mul_ite, mul_zero]
    rw [sum_eq_single b (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
    simp only [v, ↓reduceIte]
    split_ifs <;> simp

end PurifiedOracle

section QuantumTesterModel

/-- Combined inner computational basis `(A × B) × C × D` used by Algorithm 1, where `A` has basis
`ιA`, `B` and `C` each have basis `Fin n`, and `D` is a single qubit (`Bool`). -/
abbrev AlgState (ιA : Type*) (n : ℕ) := (ιA × Fin n) × Fin n × Bool

private def ctrlABOnDMatrix {ιA : Type*} [DecidableEq ιA] {n : ℕ}
    (b : Bool) (V : Matrix (ιA × Fin n) (ιA × Fin n) ℂ) :
    Matrix (AlgState ιA n) (AlgState ιA n) ℂ :=
  fun x y ↦ if x.2 = y.2 then
    (if x.2.2 = b then V x.1 y.1 else if x.1 = y.1 then 1 else 0)
  else 0

/-- A unitary `V` acting on register `A × B`, controlled on qubit `D` taking value `b`. -/
noncomputable def ctrlABOnD {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (b : Bool) (V : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    Matrix.unitaryGroup (AlgState ιA n) ℂ := by
  refine ⟨ctrlABOnDMatrix b (V : Matrix (ιA × Fin n) (ιA × Fin n) ℂ), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨ab₁, c₁, d₁⟩ ⟨ab₂, c₂, d₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hcd : (c₁, d₁) = (c₂, d₂)
  · rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
    have hinner : ∀ ab₃ : ιA × Fin n,
        ∑ cd₃ : Fin n × Bool,
          ctrlABOnDMatrix b (V : Matrix _ _ ℂ) (ab₁, c₁, d₁) (ab₃, cd₃) *
            (star (ctrlABOnDMatrix b (V : Matrix _ _ ℂ))) (ab₃, cd₃) (ab₂, c₁, d₁) =
        if d₁ = b then
          (V : Matrix _ _ ℂ) ab₁ ab₃ * (star (V : Matrix _ _ ℂ)) ab₃ ab₂
        else (if ab₁ = ab₃ then 1 else 0) * (if ab₃ = ab₂ then 1 else 0) := fun ab₃ ↦ by
      rw [sum_eq_single (c₁, d₁) (fun cd₃ _ hcd₃ ↦ by
        simp [ctrlABOnDMatrix, Ne.symm hcd₃]) (by simp)]
      rw [Matrix.star_apply, ctrlABOnDMatrix, ctrlABOnDMatrix]
      simp only [↓reduceIte]
      by_cases hd : d₁ = b
      · simp [hd, Matrix.star_apply]
      · simp only [hd, ↓reduceIte]
        by_cases h32 : ab₃ = ab₂
        · subst h32; simp
        · simp [h32, Ne.symm h32]
    simp only [hinner]
    by_cases hd : d₁ = b
    · simp only [hd, ↓reduceIte]
      have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) ab₁) ab₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using hV
    · simp only [hd, ↓reduceIte]
      rw [sum_eq_single ab₁ (fun ab₃ _ hab₃ ↦ by simp [Ne.symm hab₃]) (by simp)]
      simp
  · have hzero : ∀ ab₃ : ιA × Fin n, ∑ cd₃ : Fin n × Bool,
        ctrlABOnDMatrix b (V : Matrix _ _ ℂ) (ab₁, c₁, d₁) (ab₃, cd₃) *
          (star (ctrlABOnDMatrix b (V : Matrix _ _ ℂ))) (ab₃, cd₃) (ab₂, c₂, d₂) = 0 :=
      fun ab₃ ↦ sum_eq_zero fun cd₃ _ ↦ by
        rw [Matrix.star_apply, ctrlABOnDMatrix, ctrlABOnDMatrix]
        by_cases h1 : (c₁, d₁) = cd₃
        · subst h1
          have h2 : ¬ (c₂, d₂) = (c₁, d₁) := fun h ↦ hcd h.symm
          simp [h2]
        · simp [h1]
    have hne : ((ab₁, c₁, d₁) : AlgState ιA n) ≠ (ab₂, c₂, d₂) := fun h ↦
      hcd (congrArg Prod.snd h)
    rw [sum_eq_zero fun ab₃ _ ↦ hzero ab₃, ite_eq_right hne]

/-- Matrix entries of `ctrlABOnD`. -/
theorem ctrlABOnD_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (b : Bool) (V : Matrix.unitaryGroup (ιA × Fin n) ℂ) (x y : AlgState ιA n) :
    (ctrlABOnD b V : Matrix (AlgState ιA n) (AlgState ιA n) ℂ) x y =
      if x.2 = y.2 then
        (if x.2.2 = b then (V : Matrix (ιA × Fin n) (ιA × Fin n) ℂ) x.1 y.1
        else if x.1 = y.1 then 1 else 0)
      else 0 := by
  rfl

/-- Inverse of `ctrlABOnD b V` is `ctrlABOnD b V⁻¹`. -/
theorem ctrlABOnD_inv {ιA : Type*} [Fintype ιA] [DecidableEq ιA] {n : ℕ}
    (b : Bool) (V : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    (ctrlABOnD b V)⁻¹ = ctrlABOnD b V⁻¹ := by
  apply Subtype.ext
  ext x y
  change (star (ctrlABOnD b V : Matrix _ _ ℂ)) x y =
    (ctrlABOnD b V⁻¹ : Matrix _ _ ℂ) x y
  rw [Matrix.star_apply, ctrlABOnD_apply, ctrlABOnD_apply]
  by_cases h2 : y.2 = x.2
  · rw [ite_eq_left h2, ite_eq_left h2.symm]
    have hd : y.2.2 = x.2.2 := congrArg Prod.snd h2
    rw [hd]
    by_cases hdb : x.2.2 = b
    · rw [ite_eq_left hdb, ite_eq_left hdb]
      rfl
    · rw [ite_eq_right hdb, ite_eq_right hdb]
      by_cases h1 : y.1 = x.1
      · simp [h1]
      · simp [h1, Ne.symm h1]
  · simp [h2, Ne.symm h2]

/-- Output of a distribution closeness tester (`Algorithm 1`, `main.tex:218,228`). -/
inductive TestOutput
  /-- Distributions are close (`CLOSE`). -/
  | close
  /-- Distributions are far (`FAR`). -/
  | far
  deriving DecidableEq

/-- `TestOutput` has two elements: `close` and `far`. -/
instance instFintypeTestOutput : Fintype TestOutput :=
  ⟨{TestOutput.close, TestOutput.far}, fun x ↦ by cases x <;> simp⟩

/-- A single elementary step of a quantum oracle circuit having access to controlled versions of
two purified distribution oracles `U_p`, `U_q` and their inverses, acting on `κ × AlgState ιA n`. -/
inductive PairOracleStep (κ ιA : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (n : ℕ)
  /-- An oracle-independent unitary on the full system (cost `0`). -/
  | fixed (V : Matrix.unitaryGroup (κ × AlgState ιA n) ℂ)
  /-- One controlled call to `U_p` on registers `A × B`, controlled on `D = b` (cost `1`). -/
  | ctrlUp (b : Bool)
  /-- One controlled call to `U_p⁻¹` on registers `A × B`, controlled on `D = b` (cost `1`). -/
  | ctrlUpInv (b : Bool)
  /-- One controlled call to `U_q` on registers `A × B`, controlled on `D = b` (cost `1`). -/
  | ctrlUq (b : Bool)
  /-- One controlled call to `U_q⁻¹` on registers `A × B`, controlled on `D = b` (cost `1`). -/
  | ctrlUqInv (b : Bool)

namespace PairOracleStep

variable {κ ιA : Type*} [Fintype κ] [DecidableEq κ] [Fintype ιA] [DecidableEq ιA] {n : ℕ}

/-- Structural oracle query cost of a step (`0` for fixed unitaries, `1` for oracle calls). -/
def queryCost : PairOracleStep κ ιA n → ℕ
  | .fixed _ => 0
  | .ctrlUp _ => 1
  | .ctrlUpInv _ => 1
  | .ctrlUq _ => 1
  | .ctrlUqInv _ => 1

@[simp]
theorem queryCost_fixed (V : Matrix.unitaryGroup (κ × AlgState ιA n) ℂ) :
    (PairOracleStep.fixed V).queryCost = 0 := by
  rfl

@[simp]
theorem queryCost_ctrlUp (b : Bool) :
    (PairOracleStep.ctrlUp (κ := κ) (ιA := ιA) (n := n) b).queryCost = 1 := by
  rfl

@[simp]
theorem queryCost_ctrlUpInv (b : Bool) :
    (PairOracleStep.ctrlUpInv (κ := κ) (ιA := ιA) (n := n) b).queryCost = 1 := by
  rfl

@[simp]
theorem queryCost_ctrlUq (b : Bool) :
    (PairOracleStep.ctrlUq (κ := κ) (ιA := ιA) (n := n) b).queryCost = 1 := by
  rfl

@[simp]
theorem queryCost_ctrlUqInv (b : Bool) :
    (PairOracleStep.ctrlUqInv (κ := κ) (ιA := ιA) (n := n) b).queryCost = 1 := by
  rfl

/-- Unitary semantics of a single oracle step given concrete oracles `Up` and `Uq`. -/
noncomputable def eval (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    PairOracleStep κ ιA n → Matrix.unitaryGroup (κ × AlgState ιA n) ℂ
  | .fixed V => V
  | .ctrlUp b => onSecond (ctrlABOnD b Up)
  | .ctrlUpInv b => onSecond (ctrlABOnD b Up⁻¹)
  | .ctrlUq b => onSecond (ctrlABOnD b Uq)
  | .ctrlUqInv b => onSecond (ctrlABOnD b Uq⁻¹)

@[simp]
theorem eval_fixed (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ)
    (V : Matrix.unitaryGroup (κ × AlgState ιA n) ℂ) :
    (PairOracleStep.fixed V).eval Up Uq = V := by
  rfl

@[simp]
theorem eval_ctrlUp (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (b : Bool) :
    (PairOracleStep.ctrlUp (κ := κ) b).eval Up Uq = onSecond (ctrlABOnD b Up) := by
  rfl

@[simp]
theorem eval_ctrlUpInv (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (b : Bool) :
    (PairOracleStep.ctrlUpInv (κ := κ) b).eval Up Uq = onSecond (ctrlABOnD b Up⁻¹) := by
  rfl

@[simp]
theorem eval_ctrlUq (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (b : Bool) :
    (PairOracleStep.ctrlUq (κ := κ) b).eval Up Uq = onSecond (ctrlABOnD b Uq) := by
  rfl

@[simp]
theorem eval_ctrlUqInv (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (b : Bool) :
    (PairOracleStep.ctrlUqInv (κ := κ) b).eval Up Uq = onSecond (ctrlABOnD b Uq⁻¹) := by
  rfl

/-- Formal inverse of an oracle step. -/
noncomputable def inv : PairOracleStep κ ιA n → PairOracleStep κ ιA n
  | .fixed V => .fixed V⁻¹
  | .ctrlUp b => .ctrlUpInv b
  | .ctrlUpInv b => .ctrlUp b
  | .ctrlUq b => .ctrlUqInv b
  | .ctrlUqInv b => .ctrlUq b

/-- Inverting a step preserves its oracle query cost. -/
theorem queryCost_inv (s : PairOracleStep κ ιA n) : s.inv.queryCost = s.queryCost := by
  cases s <;> rfl

private theorem onSecond_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix.unitaryGroup β ℂ) :
    (onSecond (ι := α) U)⁻¹ = onSecond (ι := α) U⁻¹ := by
  apply Subtype.ext
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change (star (onSecond (ι := α) U : Matrix _ _ ℂ)) (a₁, b₁) (a₂, b₂) =
    (onSecond (ι := α) U⁻¹ : Matrix _ _ ℂ) (a₁, b₁) (a₂, b₂)
  rw [Matrix.star_apply, onSecond_apply, onSecond_apply, star_mul']
  by_cases ha : a₁ = a₂
  · subst ha
    simp [Matrix.star_apply]
  · simp [ha, Ne.symm ha]

/-- Evaluating the inverse step yields the inverse unitary. -/
theorem eval_inv (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (s : PairOracleStep κ ιA n) :
    s.inv.eval Up Uq = (s.eval Up Uq)⁻¹ := by
  cases s with
  | fixed V => rfl
  | ctrlUp b => simp [inv, onSecond_inv, ctrlABOnD_inv]
  | ctrlUpInv b => simp [inv, onSecond_inv, ctrlABOnD_inv]
  | ctrlUq b => simp [inv, onSecond_inv, ctrlABOnD_inv]
  | ctrlUqInv b => simp [inv, onSecond_inv, ctrlABOnD_inv]

end PairOracleStep

/-- A structural quantum oracle circuit with access to `U_p`, `U_q`, their inverses, and their
controlled versions; steps are executed in list order (first step applied first). -/
abbrev PairOracleCircuit (κ ιA : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (n : ℕ) :=
  List (PairOracleStep κ ιA n)

namespace PairOracleCircuit

variable {κ ιA : Type*} [Fintype κ] [DecidableEq κ] [Fintype ιA] [DecidableEq ιA] {n : ℕ}

/-- Structural total number of oracle calls (`U_p`, `U_p⁻¹`, `U_q`, `U_q⁻¹`, controlled) in `C`. -/
def queryCount (C : PairOracleCircuit κ ιA n) : ℕ :=
  (C.map PairOracleStep.queryCost).sum

/-- Query count of the empty circuit is `0`. -/
@[simp]
theorem queryCount_nil : queryCount ([] : PairOracleCircuit κ ιA n) = 0 := by
  rfl

/-- Query count of a cons circuit. -/
@[simp]
theorem queryCount_cons (s : PairOracleStep κ ιA n) (C : PairOracleCircuit κ ιA n) :
    queryCount (s :: C) = s.queryCost + queryCount C := by
  rfl

/-- Query count is additive under circuit composition. -/
@[simp]
theorem queryCount_append (C₁ C₂ : PairOracleCircuit κ ιA n) :
    queryCount (C₁ ++ C₂) = queryCount C₁ + queryCount C₂ := by
  simp [queryCount]

/-- Unitary matrix denoted by `C` given concrete oracles `Up` and `Uq` (first element applied
first, matching `Cslib.Quantum.Circuit.matrix`). -/
noncomputable def eval (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    PairOracleCircuit κ ιA n → Matrix.unitaryGroup (κ × AlgState ιA n) ℂ
  | [] => 1
  | s :: C => eval Up Uq C * s.eval Up Uq

/-- Evaluation of the empty circuit is the identity unitary. -/
@[simp]
theorem eval_nil (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    eval Up Uq ([] : PairOracleCircuit κ ιA n) = 1 := by
  rfl

/-- Evaluation of a cons circuit. -/
@[simp]
theorem eval_cons (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ)
    (s : PairOracleStep κ ιA n) (C : PairOracleCircuit κ ιA n) :
    eval Up Uq (s :: C) = eval Up Uq C * s.eval Up Uq := by
  rfl

/-- Evaluation of appended circuits composes their unitaries (`C₁` first, then `C₂`). -/
@[simp]
theorem eval_append (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ)
    (C₁ C₂ : PairOracleCircuit κ ιA n) :
    eval Up Uq (C₁ ++ C₂) = eval Up Uq C₂ * eval Up Uq C₁ := by
  induction C₁ with
  | nil => simp
  | cons s C₁ ih => simp [ih, mul_assoc]

/-- Formal inverse circuit obtained by reversing and inverting each step. -/
noncomputable def inv (C : PairOracleCircuit κ ιA n) : PairOracleCircuit κ ιA n :=
  (C.map PairOracleStep.inv).reverse

/-- Inverting a circuit preserves its query count. -/
@[simp]
theorem queryCount_inv (C : PairOracleCircuit κ ιA n) :
    queryCount (inv C) = queryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    simp only [inv, List.map_cons, List.reverse_cons, queryCount_append, queryCount_cons,
      queryCount_nil, add_zero, PairOracleStep.queryCost_inv]
    rw [show queryCount (C.map PairOracleStep.inv).reverse = queryCount (inv C) from rfl, ih]
    omega

/-- Evaluating the inverse circuit yields the inverse unitary. -/
@[simp]
theorem eval_inv (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ)
    (C : PairOracleCircuit κ ιA n) :
    eval Up Uq (inv C) = (eval Up Uq C)⁻¹ := by
  induction C with
  | nil => simp [inv]
  | cons s C ih =>
    simp only [inv, List.map_cons, List.reverse_cons, eval_append, eval_cons, eval_nil,
      one_mul, PairOracleStep.eval_inv, _root_.mul_inv_rev]
    rw [show eval Up Uq (C.map PairOracleStep.inv).reverse = eval Up Uq (inv C) from rfl, ih]

end PairOracleCircuit

/-- A quantum tester for pairs of distributions on `Fin n` with purified quantum query-access
oracles on ancilla register `ιA`. The circuit is oracle-independent and its output distribution is
defined by the Born rule (`Cslib.Quantum.measure`) followed by classical post-processing. -/
structure QuantumPairTester (κ ιA : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ιA] [DecidableEq ιA] (a₀ : ιA) (n : ℕ) [NeZero n] where
  /-- Initial basis state of the auxiliary register `κ`. -/
  initAux : κ
  /-- Oracle-independent structural quantum oracle circuit. -/
  circuit : PairOracleCircuit κ ιA n
  /-- Classical post-processing decision rule applied to the computational-basis outcome. -/
  decide : κ × AlgState ιA n → TestOutput

namespace QuantumPairTester

variable {κ ιA : Type*} [Fintype κ] [DecidableEq κ] [Fintype ιA] [DecidableEq ιA]
  {a₀ : ιA} {n : ℕ} [NeZero n]

/-- Structural query complexity of `T` (total calls to `U_p`, `U_q`, inverses, controlled). -/
def queryCount (T : QuantumPairTester κ ιA a₀ n) : ℕ :=
  T.circuit.queryCount

/-- Characterization of `QuantumPairTester.queryCount` as the circuit's query count. -/
theorem queryCount_eq (T : QuantumPairTester κ ιA a₀ n) :
    T.queryCount = T.circuit.queryCount := by
  rfl

/-- Final quantum state produced by running `T.circuit` on initial state
`|initAux⟩ |a₀⟩ |0⟩ |0⟩ |0⟩` with oracles `Up` and `Uq`. -/
noncomputable def finalState (T : QuantumPairTester κ ιA a₀ n)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    EuclideanSpace ℂ (κ × AlgState ιA n) :=
  unitaryEquiv (T.circuit.eval Up Uq) (ket (T.initAux, ((a₀, 0), 0, false)))

/-- Characterization of `QuantumPairTester.finalState`. -/
theorem finalState_eq (T : QuantumPairTester κ ιA a₀ n)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    T.finalState Up Uq =
      unitaryEquiv (T.circuit.eval Up Uq) (ket (T.initAux, ((a₀, 0), 0, false))) := by
  rfl

/-- The final state of a quantum tester is a unit vector. -/
theorem norm_finalState (T : QuantumPairTester κ ιA a₀ n)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) :
    ‖T.finalState Up Uq‖ = 1 := by
  rw [finalState, LinearIsometryEquiv.norm_map, norm_ket]

/-- Output distribution (`PMF TestOutput`) obtained by measuring `T.finalState Up Uq` in the
computational basis and applying `T.decide`. -/
noncomputable def outputPMF (T : QuantumPairTester κ ιA a₀ n)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) : PMF TestOutput :=
  (Cslib.Quantum.measure (T.finalState Up Uq) (T.norm_finalState Up Uq)).map T.decide

/-- Probability of outcome `o` equals `measureProb` of the preimage `{x | T.decide x = o}`. -/
theorem outputPMF_toReal_eq_measureProb (T : QuantumPairTester κ ιA a₀ n)
    (Up Uq : Matrix.unitaryGroup (ιA × Fin n) ℂ) (o : TestOutput) :
    (T.outputPMF Up Uq o).toReal =
      measureProb (T.finalState Up Uq) (univ.filter fun x ↦ T.decide x = o) := by
  classical
  rw [outputPMF, PMF.map_apply, tsum_fintype]
  trans (∑ x ∈ univ.filter fun x ↦ T.decide x = o,
      ENNReal.ofReal (‖(T.finalState Up Uq).ofLp x‖ ^ 2)).toReal
  · congr 1
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : T.decide x = o
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ by positivity)]
    rfl

/-- Robust $l^\alpha$-closeness testing correctness predicate (Definition 3, `main.tex:129-131`):
for all distributions `p`, `q` on `Fin n` and all purified query oracles `Op`, `Oq` for them,
`T` outputs `CLOSE` with probability at least `δ` whenever `‖p - q‖_α ≤ (1 - ν) ε`, and outputs
`FAR` with probability at least `δ` whenever `‖p - q‖_α ≥ ε`. -/
structure DecidesRobustLpCloseness (T : QuantumPairTester κ ιA a₀ n) (α ε ν δ : ℝ) : Prop where
  /-- Outputs `CLOSE` with probability `≥ δ` whenever `‖p - q‖_α ≤ (1 - ν) ε`. -/
  close_prob :
    ∀ (p q : PMF (Fin n)) (Op : PurifiedQueryOracle ιA a₀ p)
      (Oq : PurifiedQueryOracle ιA a₀ q),
      lpDist α p q ≤ (1 - ν) * ε → δ ≤ (T.outputPMF Op.unitary Oq.unitary .close).toReal
  /-- Outputs `FAR` with probability `≥ δ` whenever `‖p - q‖_α ≥ ε`. -/
  far_prob :
    ∀ (p q : PMF (Fin n)) (Op : PurifiedQueryOracle ιA a₀ p)
      (Oq : PurifiedQueryOracle ιA a₀ q),
      ε ≤ lpDist α p q → δ ≤ (T.outputPMF Op.unitary Oq.unitary .far).toReal

/-- Standard (non-robust) $l^\alpha$-closeness testing correctness predicate (Definition 3,
`main.tex:129-131`): `T` distinguishes `p = q` from `‖p - q‖_α ≥ ε` with probability `≥ δ`. -/
structure DecidesLpCloseness (T : QuantumPairTester κ ιA a₀ n) (α ε δ : ℝ) : Prop where
  /-- Outputs `CLOSE` with probability `≥ δ` whenever `p = q`. -/
  close_prob :
    ∀ (p q : PMF (Fin n)) (Op : PurifiedQueryOracle ιA a₀ p)
      (Oq : PurifiedQueryOracle ιA a₀ q),
      p = q → δ ≤ (T.outputPMF Op.unitary Oq.unitary .close).toReal
  /-- Outputs `FAR` with probability `≥ δ` whenever `‖p - q‖_α ≥ ε`. -/
  far_prob :
    ∀ (p q : PMF (Fin n)) (Op : PurifiedQueryOracle ιA a₀ p)
      (Oq : PurifiedQueryOracle ιA a₀ q),
      ε ≤ lpDist α p q → δ ≤ (T.outputPMF Op.unitary Oq.unitary .far).toReal

/-- For `α > 0`, robust $l^\alpha$-closeness testing with `ν = 1` is equivalent to standard
$l^\alpha$-closeness testing (`p = q` vs `‖p - q‖_α ≥ ε`). -/
theorem decidesRobustLpCloseness_one_iff (T : QuantumPairTester κ ιA a₀ n) {α : ℝ} (hα : 0 < α)
    (ε δ : ℝ) :
    T.DecidesRobustLpCloseness α ε 1 δ ↔ T.DecidesLpCloseness α ε δ := by
  have hle0 : ∀ p q : PMF (Fin n), lpDist α p q ≤ (1 - 1) * ε ↔ p = q := fun p q ↦ by
    simp only [sub_self, zero_mul]
    exact ⟨fun h ↦ (lpDist_eq_zero_iff hα p q).mp (le_antisymm h (lpDist_nonneg α p q)),
      fun h ↦ by subst h; rw [lpDist_self hα]⟩
  exact ⟨fun h ↦ ⟨fun p q Op Oq hpq ↦ h.close_prob p q Op Oq ((hle0 p q).mpr hpq), h.far_prob⟩,
    fun h ↦ ⟨fun p q Op Oq hle ↦ h.close_prob p q Op Oq ((hle0 p q).mp hle), h.far_prob⟩⟩

end QuantumPairTester

end QuantumTesterModel

end Papers.arxiv_2302_06084
