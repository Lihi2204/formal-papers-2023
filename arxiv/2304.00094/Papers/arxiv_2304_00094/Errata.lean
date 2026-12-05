module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, "Optimal
   density compensation factors for the reconstruction of the Fourier transform of bandlimited
   functions", arXiv:2304.00094, https://arxiv.org/abs/2304.00094. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00094.TrigPoly
public import Papers.arxiv_2304_00094.FourierKernel
public import Papers.arxiv_2304_00094.Bandlimited

import Mathlib.Analysis.PSeries

/-!
# Source Statement Discrepancies and Sharp Repairs

This module formalizes two mathematical discrepancies identified in the source preprint
`arXiv:2304.00094` (`doc.tex`), together with compiling
counterexamples on canonical carriers and sharp repaired theorems under standard Lean axioms:

1. **Underdetermined solvability of the doubled-grid exactness linear system**:
   In the proof of Theorem 2.1 (`doc.tex`, lines 379–380), it is stated that the linear system
   `\eqref{eq:exactness_cond_trig_poly}` (`A_{2M}ᵀ *ᵥ w = e₀`) can only admit an exact solution
   when `(2 * M) ^ d ≤ N`. In fact, because the right-hand side is the specific standard basis
   vector `e₀` rather than an arbitrary vector in `ℂ^{(2M)^d}`, exact solutions exist even
   when `N < (2 * M) ^ d`:
   - `counterexample_underdetermined_d1_M2_N3`: explicit 1D example with `M = 2`
     (`|multiIndexBox 1 4| = 4`), `N = 3 < 4`, `x j 0 = j / 3`, and `w j = 1 / 3`.
   - `counterexample_underdetermined_general`: general `d`-dimensional equispaced family for all
     `d ≥ 1` and even `M ≥ 2` with `N = (2 * M - 1) ^ d < (2 * M) ^ d` and `w j = N⁻¹`.
   - `repaired_exactness_cond_trig_poly`: exact solvability is equivalent to `e₀` lying in the
     column space `LinearMap.range (nfftMatrix d (2 * M) N x)ᵀ.mulVecLin`.
   - `card_double_le_of_surjective_transpose_mulVec`: the dimension bound
     `(multiIndexBox d (2 * M)).card ≤ N` holds when `(nfftMatrix d (2 * M) N x)ᵀ.mulVecLin` is
     surjective (solvability for all right-hand sides).

2. **Non-absolute convergence and boundary behavior in Remark 3.1**:
   In Remark 3.1 (`doc.tex`, lines 542–621), the Fourier series `\eqref{eq:fourier_series_exp}`
   for `exp (2 * π * i * ⟨t, x⟩)` on `[-M / 2, M / 2)^d` is stated to converge absolutely and
   uniformly, and the infinite matrix product `\mathcal{C} \mathcal{F}` in `\eqref{eq:operator_CF}`
   is stated to equal `\mathbf{A}` across all modes `k ∈ multiIndexBox d M`:
   - `counterexample_remark31_not_summable`: for `d = 1`, `M = 2`, `x₁ = 1 / 4`, and every
     `t : EuclideanSpace ℝ (Fin 1)`, the series terms decay like `1 / (π * (n + 1 / 2))` and
     therefore fail to be norm-summable (`Summable`).
   - `counterexample_remark31_boundary_mismatch`: under symmetric rectangular Dirichlet partial
     sums, at `d = 1`, `M = 2`, `N = 1`, `x₀ = 1 / 4`, and the boundary mode `k = -1 = -M / 2`,
     the partial sums converge to `cos(π / 2) = 0`, whereas `A_{0, k} = exp(-π * i / 2) = -i ≠ 0`.
   - `repaired_remark31_fourier_series_exp` and `repaired_remark31_operator_CF`: sharp convergence
     theorems via symmetric rectangular Dirichlet partial sums, distinguishing boundary modes
     `k_i = -M / 2` (limit `cos(π * M * x_{j,i})`) from interior modes and lattice-aligned nodes.
-/

public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2304_00094

/-! ### Discrepancy 1: Solvability of the doubled-grid exactness system -/

section UnderdeterminedSolvability

private lemma sum_exp_div_eq {K : ℕ} (hK : 0 < K) (c : ℤ) :
    (∑ a : Fin K,
      Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * ((a : ℕ) : ℂ) / (K : ℂ))) =
      if (K : ℤ) ∣ c then (K : ℂ) else 0 := by
  have hK_c : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ a : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) *
          ((a : ℕ) : ℂ) / (K : ℂ)) = 1 := fun a ↦ by
      have harg : 2 * Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) *
          ((a : ℕ) : ℂ) / (K : ℂ) =
          ((q * (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hK_c]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (q * (a : ℤ))
    simp_rw [hterm]
    simp
  · let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (K : ℂ))
    have hpow : ∀ a : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * ((a : ℕ) : ℂ) / (K : ℂ)) =
          z ^ (a : ℕ) := by
      intro a
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow, Fin.sum_univ_eq_sum_range]
    have hzK : z ^ K = 1 := by
      dsimp only [z]
      have harg : (K : ℂ) * (2 * Real.pi * Complex.I * (c : ℂ) / (K : ℂ)) =
          (c : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hK_c]
      rw [← Complex.exp_nat_mul, harg]
      exact Complex.exp_int_mul_two_pi_mul_I c
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨q, hq⟩ := hz1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hcq : (c : ℂ) = (((K : ℤ) * q : ℤ) : ℂ) := by
        have h1 : (c : ℂ) / (K : ℂ) = (q : ℂ) := by
          apply mul_left_cancel₀ h2pi
          calc
            (2 * Real.pi * Complex.I) * ((c : ℂ) / (K : ℂ))
                = 2 * Real.pi * Complex.I * (c : ℂ) / (K : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
            _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
        push_cast
        rw [mul_comm]
        exact (div_eq_iff hK_c).mp h1
      exact hdvd ⟨q, by exact_mod_cast hcq⟩
    have hgeom := geom_sum_mul z K
    rw [hzK, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hz_ne)

/-- Concrete 1D counterexample to the claim that the doubled-grid exactness system requires
`(2 * M) ^ d ≤ N`: for `d = 1`, `M = 2` (`|multiIndexBox 1 4| = 4`), and `N = 3 < 4`, the
equispaced nodes `x j 0 = j / 3` with constant weights `w j = 1 / 3` satisfy
`IsDoubleExactWeights 2 x w` and reconstruct all degree-`2` trigonometric polynomials. -/
theorem counterexample_underdetermined_d1_M2_N3 :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ WithLp.toLp 2 (fun _ ↦ (j : ℝ) / 3)
    let w : Fin 3 → ℂ := fun _ ↦ 1 / 3
    ((multiIndexBox 1 (2 * 2)).card = 4 ∧ 3 < (multiIndexBox 1 (2 * 2)).card) ∧
      IsDoubleExactWeights 2 x w ∧
      ((nfftMatrix 1 4 3 x)ᵀ *ᵥ w =
        fun k : {k : Fin 1 → ℤ // k ∈ multiIndexBox 1 4} ↦
          if k.1 = 0 then 1 else 0) ∧
      ∀ (fHat : (Fin 1 → ℤ) → ℂ) (k : Fin 1 → ℤ), k ∈ multiIndexBox 1 2 →
        fHat k = ∑ j : Fin 3, w j * trigPoly 1 2 fHat (x j) * fourierExp (-k) (x j) := by
  intro x w
  have hcard : (multiIndexBox 1 (2 * 2)).card = 4 := by
    rw [card_multiIndexBox (by decide : Even (2 * 2))]
    norm_num
  have hw : IsDoubleExactWeights 2 x w := by
    intro k hk
    have hk0 := mem_multiIndexBox_iff.mp hk 0
    have hlo : -2 ≤ k 0 := by omega
    have hhi : k 0 < 2 := by omega
    have hsum : (∑ j : Fin 3, w j * fourierExp k (x j)) =
        (1 / 3 : ℂ) * ∑ j : Fin 3,
          Complex.exp (2 * Real.pi * Complex.I * (k 0 : ℂ) * ((j : ℕ) : ℂ) / (3 : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, x, fourierExp_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Complex.ofReal_div, Complex.ofReal_natCast]
      congr 2
      norm_num
      ring
    rw [hsum, sum_exp_div_eq (by decide : 0 < 3) (k 0)]
    by_cases hk_zero : k 0 = 0
    · have hk_eq : k = 0 := funext fun i ↦ by fin_cases i; exact hk_zero
      simp [hk_eq]
    · have hk_ne : k ≠ 0 := fun h ↦ hk_zero (congrFun h 0)
      have hndvd : ¬ ((3 : ℤ) ∣ k 0) := by
        rintro ⟨q, hq⟩
        omega
      simp [hk_ne, hndvd]
  have hmat : (nfftMatrix 1 (2 * 2) 3 x)ᵀ *ᵥ w =
      fun k : {k : Fin 1 → ℤ // k ∈ multiIndexBox 1 (2 * 2)} ↦
        if k.1 = 0 then 1 else 0 :=
    (isDoubleExactWeights_iff_transpose_mulVec x w).mp hw
  refine ⟨⟨hcard, by omega⟩, hw, ?_, fun fHat k hk ↦ exact_trig_poly hw fHat k hk⟩
  simpa only [Nat.reduceMul] using hmat

/-- General multidimensional counterexample family showing that exact solutions to the doubled-grid
quadrature system exist for `N < (multiIndexBox d (2 * M)).card`: for every `d ≥ 1` and even
`M ≥ 2`, taking `N = (2 * M - 1) ^ d` equispaced nodes on `[0, 1)^d` with constant weights
`w j = N⁻¹` satisfies `IsDoubleExactWeights M x w`. -/
theorem counterexample_underdetermined_general {d M : ℕ} (hd : 1 ≤ d) (hM2 : 2 ≤ M)
    (hM_even : Even M) :
    let N := (2 * M - 1) ^ d
    N < (multiIndexBox d (2 * M)).card ∧
      ∃ (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ),
        (∀ j : Fin N, ∀ i : Fin d,
          ∃ a : Fin (2 * M - 1), x j i = (a : ℝ) / ((2 * M - 1 : ℕ) : ℝ)) ∧
        (∀ j : Fin N, w j = (N : ℂ)⁻¹) ∧
        IsDoubleExactWeights M x w ∧
        ((nfftMatrix d (2 * M) N x)ᵀ *ᵥ w =
          fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} ↦
            if k.1 = 0 then 1 else 0) ∧
        ∀ (fHat : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ), k ∈ multiIndexBox d M →
          fHat k = ∑ j : Fin N, w j * trigPoly d M fHat (x j) * fourierExp (-k) (x j) := by
  classical
  intro N
  let K : ℕ := 2 * M - 1
  have hK_pos : 0 < K := by omega
  have hK_lt : K < 2 * M := by omega
  have hM_lt_K : M < K := by omega
  have hd_ne : d ≠ 0 := by omega
  have hcard_box : (multiIndexBox d (2 * M)).card = (2 * M) ^ d :=
    card_multiIndexBox (hM_even.mul_left 2)
  have hN_lt : N < (multiIndexBox d (2 * M)).card := by
    rw [hcard_box]
    exact Nat.pow_lt_pow_left hK_lt hd_ne
  let e : Fin N ≃ (Fin d → Fin K) :=
    (Fintype.equivFinOfCardEq (by simp [N, K])).symm
  let x : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 (fun i : Fin d ↦ ((e j i : ℕ) : ℝ) / (K : ℝ))
  let w : Fin N → ℂ := fun _ ↦ (N : ℂ)⁻¹
  have hw : IsDoubleExactWeights M x w := by
    intro k hk
    have hK_c : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    have hN_c : (N : ℂ) = (K : ℂ) ^ d := by
      simp [N, K]
    have hterm_eq : ∀ j : Fin N, w j * fourierExp k (x j) =
        ∏ i : Fin d, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((e j i : ℕ) : ℂ) / (K : ℂ)) := by
      intro j
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [w]
      rw [hN_c, inv_pow]
      congr 1
      simp only [x, fourierExp_def, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Complex.ofReal_div, Complex.ofReal_natCast]
      congr 1
      ring
    simp_rw [hterm_eq]
    have hreindex : (∑ j : Fin N, ∏ i : Fin d, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((e j i : ℕ) : ℂ) / (K : ℂ))) =
        ∑ p : Fin d → Fin K, ∏ i : Fin d, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((p i : ℕ) : ℂ) / (K : ℂ)) :=
      Fintype.sum_equiv e
        (fun j ↦ ∏ i : Fin d, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((e j i : ℕ) : ℂ) / (K : ℂ)))
        (fun p ↦ ∏ i : Fin d, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((p i : ℕ) : ℂ) / (K : ℂ)))
        fun _ ↦ rfl
    rw [hreindex]
    have hprod_sum : (∑ p : Fin d → Fin K, ∏ i : Fin d, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((p i : ℕ) : ℂ) / (K : ℂ))) =
        ∏ i : Fin d, ∑ a : Fin K, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((a : ℕ) : ℂ) / (K : ℂ)) := by
      simpa using (Finset.prod_univ_sum
        (fun _ : Fin d ↦ (Finset.univ : Finset (Fin K)))
        (fun (i : Fin d) (a : Fin K) ↦ (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((a : ℕ) : ℂ) / (K : ℂ)))).symm
    rw [hprod_sum]
    have hcoord : ∀ i : Fin d,
        (∑ a : Fin K, (K : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((a : ℕ) : ℂ) / (K : ℂ))) =
          if k i = 0 then 1 else 0 := by
      intro i
      rw [← Finset.mul_sum, sum_exp_div_eq hK_pos (k i)]
      have hki := mem_multiIndexBox_iff.mp hk i
      have hdiv : (2 * M) / 2 = M := Nat.mul_div_right M two_pos
      rw [hdiv] at hki
      by_cases hki0 : k i = 0
      · simp [hki0, hK_c]
      · have hndvd : ¬ ((K : ℤ) ∣ k i) := by
          rintro ⟨q, hq⟩
          have hK_z : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK_pos
          have hq_lo : -1 < q := by nlinarith
          have hq_hi : q < 1 := by nlinarith
          have hq0 : q = 0 := by omega
          rw [hq, hq0, mul_zero] at hki0
          exact hki0 rfl
        simp [hki0, hndvd]
    simp_rw [hcoord]
    split_ifs with hk0
    · simp [hk0]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk0
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  refine ⟨hN_lt, x, w, fun j i ↦ ⟨e j i, rfl⟩, fun _ ↦ rfl, hw, ?_,
    fun fHat k hk ↦ exact_trig_poly hw fHat k hk⟩
  exact (isDoubleExactWeights_iff_transpose_mulVec x w).mp hw

/-- Sharp characterization of solvability of the doubled-grid quadrature system:
a weight vector `w` satisfies `IsDoubleExactWeights M x w` if and only if the target unit vector
`e₀` lies in the range of `(nfftMatrix d (2 * M) N x)ᵀ.mulVecLin`. -/
theorem repaired_exactness_cond_trig_poly {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∃ w : Fin N → ℂ, IsDoubleExactWeights M x w) ↔
      (fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} ↦
        if k.1 = 0 then (1 : ℂ) else 0) ∈
        LinearMap.range (nfftMatrix d (2 * M) N x)ᵀ.mulVecLin := by
  simp_rw [isDoubleExactWeights_iff_transpose_mulVec, LinearMap.mem_range,
    Matrix.mulVecLin_apply]

/-- Necessary sample-count bound when the transposed doubled-grid matrix is surjective (solvability
for all right-hand sides): `(multiIndexBox d (2 * M)).card ≤ N`. -/
theorem card_double_le_of_surjective_transpose_mulVec {d M N : ℕ} (hM : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hsurj : Function.Surjective (nfftMatrix d (2 * M) N x)ᵀ.mulVecLin) :
    (multiIndexBox d (2 * M)).card ≤ N := by
  obtain ⟨m, rfl⟩ := hM
  let T := (nfftMatrix d (2 * (m + m)) N x)ᵀ.mulVecLin
  have hle : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (Fin N → ℂ) :=
    LinearMap.finrank_range_le T
  have htop : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [htop, finrank_top] at hle
  simpa [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun] using hle

/-- Necessary sample-count bound `(2 * M) ^ d ≤ N` when `M` is even and the transposed
doubled-grid matrix is surjective. -/
theorem two_mul_pow_le_of_surjective_transpose_mulVec {d M N : ℕ} (hM : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hsurj : Function.Surjective (nfftMatrix d (2 * M) N x)ᵀ.mulVecLin) :
    (2 * M) ^ d ≤ N := by
  rw [← card_multiIndexBox (hM.mul_left 2)]
  exact card_double_le_of_surjective_transpose_mulVec hM x hsurj

end UnderdeterminedSolvability

/-! ### Discrepancy 2: Convergence and boundary values of the sinc expansion -/

section Remark31Errata

/-- Failure of absolute (unconditional) convergence of the sinc Fourier series expansion: for
`d = 1`, `M = 2`, `x₁ = 1 / 4`, and any `t : EuclideanSpace ℝ (Fin 1)`, the series terms are
neither norm-summable nor unconditionally summable over `Fin 1 → ℤ`. -/
theorem counterexample_remark31_not_summable (t : EuclideanSpace ℝ (Fin 1)) :
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    ¬ Summable (fun ℓ : Fin 1 → ℤ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid 1 2 ℓ) : ℝ)) *
        (dSinc ((2 * Real.pi) • (x₁ - equispacedGrid 1 2 ℓ)) : ℂ)‖) ∧
    ¬ Summable (fun ℓ : Fin 1 → ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid 1 2 ℓ) : ℝ)) *
        (dSinc ((2 * Real.pi) • (x₁ - equispacedGrid 1 2 ℓ)) : ℂ)) := by
  intro x₁
  have hnot_norm : ¬ Summable (fun ℓ : Fin 1 → ℤ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid 1 2 ℓ) : ℝ)) *
        (dSinc ((2 * Real.pi) • (x₁ - equispacedGrid 1 2 ℓ)) : ℂ)‖) := by
    intro hs
    let g : ℕ → (Fin 1 → ℤ) := fun n _ ↦ (n : ℤ)
    have hg_inj : Function.Injective g := fun n₁ n₂ h ↦ by
      have h0 : (n₁ : ℤ) = (n₂ : ℤ) := congrFun h 0
      exact_mod_cast h0
    have hs_nat := hs.comp_injective hg_inj
    have hlower : ∀ n : ℕ, (1 / Real.pi) * (1 / ((n : ℝ) + 1)) ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid 1 2 (g n)) : ℝ)) *
          (dSinc ((2 * Real.pi) • (x₁ - equispacedGrid 1 2 (g n))) : ℂ)‖ := by
      intro n
      have hexp_norm :
          ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid 1 2 (g n)) : ℝ))‖ =
            1 := by
        rw [show 2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid 1 2 (g n)) : ℝ) =
            ((2 * Real.pi * inner ℝ t (equispacedGrid 1 2 (g n)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : ((2 * Real.pi) • (x₁ - equispacedGrid 1 2 (g n))) 0 =
          Real.pi / 2 - (n : ℝ) * Real.pi := by
        simp only [x₁, g, PiLp.smul_apply, PiLp.sub_apply, equispacedGrid_apply, smul_eq_mul]
        push_cast
        ring
      have hsinc_eq : dSinc ((2 * Real.pi) • (x₁ - equispacedGrid 1 2 (g n))) =
          Real.sinc (Real.pi / 2 - (n : ℝ) * Real.pi) := by
        rw [dSinc_def, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, harg]
      have harg_ne : Real.pi / 2 - (n : ℝ) * Real.pi ≠ 0 := by
        intro h0
        have h1 : Real.pi * (1 / 2 - (n : ℝ)) = 0 := by linarith
        have h2 : (1 / 2 : ℝ) - (n : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_left Real.pi_ne_zero
        have h3 : (1 : ℕ) = 2 * n := by
          have h4 : (1 : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast h4
        omega
      have hsin_abs : |Real.sin (Real.pi / 2 - (n : ℝ) * Real.pi)| = 1 := by
        rw [Real.sin_pi_div_two_sub, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
      have hdenom_pos : 0 < |Real.pi / 2 - (n : ℝ) * Real.pi| := abs_pos.mpr harg_ne
      have hdenom_le : |Real.pi / 2 - (n : ℝ) * Real.pi| ≤ Real.pi * ((n : ℝ) + 1) := by
        rw [abs_le]
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        constructor <;> nlinarith [Real.pi_pos]
      rw [hsinc_eq, Real.sinc_of_ne_zero harg_ne, abs_div, hsin_abs]
      calc
        (1 / Real.pi) * (1 / ((n : ℝ) + 1)) = (Real.pi * ((n : ℝ) + 1))⁻¹ := by
          rw [one_div, one_div, mul_inv]
        _ ≤ |Real.pi / 2 - (n : ℝ) * Real.pi|⁻¹ := inv_anti₀ hdenom_pos hdenom_le
        _ = 1 / |Real.pi / 2 - (n : ℝ) * Real.pi| := (one_div _).symm
    have hsum_scaled : Summable (fun n : ℕ ↦ (1 / Real.pi) * (1 / ((n : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun n ↦ by positivity) hlower hs_nat
    have hsum_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
      simpa [Real.pi_ne_zero] using hsum_scaled.mul_left Real.pi
    have hsum_nat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum_shift)
    exact Real.not_summable_one_div_natCast hsum_nat
  exact ⟨hnot_norm, fun hs ↦ hnot_norm hs.norm⟩

/-- Failure of `\mathcal{C} \mathcal{F} = \mathbf{A}` at the boundary frequency `k = -1 = -M / 2`:
for `d = 1`, `M = 2`, `N = 1`, `x₀ = 1 / 4`, and `k = fun _ ↦ -1`, the symmetric rectangular
Dirichlet partial sums converge to `cos(π / 2) = 0`, while
`nfftMatrix 1 2 1 x 0 ⟨k, hk⟩ = -i ≠ 0`. -/
theorem counterexample_remark31_boundary_mismatch :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1 / 4)
    let k : Fin 1 → ℤ := fun _ ↦ -1
    ∃ hk : k ∈ multiIndexBox 1 2,
      Filter.Tendsto
        (fun L : Fin 1 → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
          fourierExp k (equispacedGrid 1 2 ℓ) *
            (dSinc ((2 * Real.pi) • (x 0 - equispacedGrid 1 2 ℓ)) : ℂ))
        Filter.atTop (nhds 0) ∧
      nfftMatrix 1 2 1 x 0 ⟨k, hk⟩ = -Complex.I ∧
      (-Complex.I : ℂ) ≠ 0 := by
  intro x k
  have hk : k ∈ multiIndexBox 1 2 := by
    rw [mem_multiIndexBox_iff]
    intro i
    fin_cases i
    simp [k]
  refine ⟨hk, ?_, ?_, neg_ne_zero.mpr Complex.I_ne_zero⟩
  · let kv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i ↦ (k i : ℝ))
    have hkv : kv ∈ halfOpenFreqCube 1 2 :=
      (zLatticeVec_mem_halfOpenFreqCube_iff (by decide : Even 2) k).mpr hk
    have htend := tendsto_rectSymmPartialSum_exp_Ico (by decide : 0 < 2) hkv (x 0)
    have hfun : (fun L : Fin 1 → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
          fourierExp k (equispacedGrid 1 2 ℓ) *
            (dSinc ((2 * Real.pi) • (x 0 - equispacedGrid 1 2 ℓ)) : ℂ)) =
        fun L : Fin 1 → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ kv (equispacedGrid 1 2 ℓ) : ℝ)) *
            (dSinc (((2 : ℕ) * Real.pi) • (x 0 - equispacedGrid 1 2 ℓ)) : ℂ) := by
      ext L
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only
      rw [fourierExp_eq_exp_inner]
      rfl
    have hlim : (∏ i : Fin 1, remark31BoundaryVal 2 (kv i) (x 0 i)) = 0 := by
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, remark31BoundaryVal_def]
      have hcond : kv 0 = -((2 : ℕ) : ℝ) / 2 := by
        simp [kv, k]
      rw [ite_eq_left hcond]
      have hcos : Real.cos (Real.pi * (2 : ℕ) * x 0 0) = 0 := by
        have hx0 : x 0 0 = 1 / 4 := rfl
        rw [hx0, show Real.pi * (2 : ℕ) * (1 / 4 : ℝ) = Real.pi / 2 by norm_num; ring,
          Real.cos_pi_div_two]
      rw [hcos, Complex.ofReal_zero]
    rw [hfun, ← hlim]
    exact htend
  · rw [nfftMatrix_apply, fourierExp_def]
    simp only [x, k, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg,
      Int.cast_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [show 2 * Real.pi * Complex.I * (-1 * (1 / 4 : ℂ)) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp

/-- Sharp repaired multivariate sinc expansion on `[-M / 2, M / 2)^d` via symmetric rectangular
Dirichlet partial sums: converges to the product of `remark31BoundaryVal M (t i) (x i)`
(taking `cos(π * M * x i)` on boundary faces `t i = -M / 2`), and to
`exp (2 * π * i * ⟨t, x⟩)` on the interior open cube `openFreqCube d M`. -/
theorem repaired_remark31_fourier_series_exp {d M : ℕ} (hM : 0 < M)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ halfOpenFreqCube d M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid d M ℓ) : ℝ)) *
          (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ))
      Filter.atTop (nhds (∏ i : Fin d, remark31BoundaryVal M (t i) (x i))) ∧
    (t ∈ openFreqCube d M →
      Filter.Tendsto
        (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid d M ℓ) : ℝ)) *
            (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ))
        Filter.atTop (nhds (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t x : ℝ))))) :=
  ⟨tendsto_rectSymmPartialSum_exp_Ico hM ht x,
    fun ht_int ↦ tendsto_rectSymmPartialSum_exp_interior hM ht_int x⟩

private lemma norm_remark31BoundaryVal_le_one (M : ℕ) (t x : ℝ) :
    ‖remark31BoundaryVal M t x‖ ≤ 1 := by
  rw [remark31BoundaryVal_def]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · rw [show 2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ) =
        ((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le

/-- Sharp repaired operator product identity for `\mathcal{C} \mathcal{F}` via symmetric
rectangular Dirichlet partial sums: for every `k ∈ multiIndexBox d M`, the partial sums converge to
`∏ i, remark31BoundaryVal M (k i) (x j i)`, which coincides with `nfftMatrix d M N x j ⟨k, hk⟩`
if and only if every boundary coordinate `k i = -M / 2` satisfies `(M : ℝ) * x j i ∈ ℤ`. -/
theorem repaired_remark31_operator_CF {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    {k : Fin d → ℤ} (hk : k ∈ multiIndexBox d M) :
    Filter.Tendsto
      (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        fourierExp k (equispacedGrid d M ℓ) *
          (dSinc ((M * Real.pi) • (x j - equispacedGrid d M ℓ)) : ℂ))
      Filter.atTop (nhds (∏ i : Fin d, remark31BoundaryVal M (k i) (x j i))) ∧
    ((∏ i : Fin d, remark31BoundaryVal M (k i) (x j i) = nfftMatrix d M N x j ⟨k, hk⟩ ↔
        ∀ i : Fin d, (k i : ℝ) = -(M : ℝ) / 2 → ∃ m : ℤ, (M : ℝ) * x j i = m) ∧
      (((∀ i : Fin d, -(M : ℝ) / 2 < (k i : ℝ)) ∨
          (∀ i : Fin d, ∃ m : ℤ, (M : ℝ) * x j i = m)) →
        Filter.Tendsto
          (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
            fourierExp k (equispacedGrid d M ℓ) *
              (dSinc ((M * Real.pi) • (x j - equispacedGrid d M ℓ)) : ℂ))
          Filter.atTop (nhds (nfftMatrix d M N x j ⟨k, hk⟩)))) := by
  let kv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (k i : ℝ))
  have hkv : kv ∈ halfOpenFreqCube d M := by
    rw [mem_halfOpenFreqCube_iff]
    intro i
    have hki := mem_multiIndexBox_iff.mp hk i
    have hdiv : ((2 * (M / 2) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hdiv
    have hk1 : ((-((M / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ) := Int.cast_le.mpr hki.1
    rw [Int.cast_neg, Int.cast_natCast] at hk1
    have hk2 : ((k i : ℤ) : ℝ) < ((M / 2 : ℕ) : ℝ) := Int.cast_lt.mpr hki.2
    exact ⟨by dsimp [kv]; linarith, by dsimp [kv]; linarith⟩
  have htend : Filter.Tendsto
      (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        fourierExp k (equispacedGrid d M ℓ) *
          (dSinc ((M * Real.pi) • (x j - equispacedGrid d M ℓ)) : ℂ))
      Filter.atTop (nhds (∏ i : Fin d, remark31BoundaryVal M (k i) (x j i))) := by
    simpa [kv, rectSymmPartialSum_def, fourierExp_eq_exp_inner] using
      tendsto_rectSymmPartialSum_exp_Ico hM hkv (x j)
  refine ⟨htend, ⟨?_, fun hcase ↦ tendsto_rectSymmPartialSum_CF_eq_nfftMatrix hM x j hk hcase⟩⟩
  refine ⟨fun heq i hbd ↦ ?_, fun hlatt ↦ ?_⟩
  · have hnorm_prod : (∏ r : Fin d, ‖remark31BoundaryVal M (k r) (x j r)‖) = 1 := by
      calc
        (∏ r : Fin d, ‖remark31BoundaryVal M (k r) (x j r)‖)
            = ‖∏ r : Fin d, remark31BoundaryVal M (k r) (x j r)‖ :=
          (norm_prod Finset.univ _).symm
        _ = ‖nfftMatrix d M N x j ⟨k, hk⟩‖ := by rw [heq]
        _ = 1 := by rw [nfftMatrix_apply, norm_fourierExp]
    have hnorm_i : ‖remark31BoundaryVal M (k i) (x j i)‖ = 1 := by
      have hsplit : (∏ r : Fin d, ‖remark31BoundaryVal M (k r) (x j r)‖) =
          ‖remark31BoundaryVal M (k i) (x j i)‖ *
            ∏ r ∈ Finset.univ.erase i, ‖remark31BoundaryVal M (k r) (x j r)‖ :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hrest_le :
          (∏ r ∈ Finset.univ.erase i, ‖remark31BoundaryVal M (k r) (x j r)‖) ≤ 1 := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun r _ ↦ norm_remark31BoundaryVal_le_one M (k r) (x j r)).trans_eq ?_
        simp
      have hrest_nn :
          0 ≤ ∏ r ∈ Finset.univ.erase i, ‖remark31BoundaryVal M (k r) (x j r)‖ :=
        Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hi_nn : 0 ≤ ‖remark31BoundaryVal M (k i) (x j i)‖ := norm_nonneg _
      have hi_le : ‖remark31BoundaryVal M (k i) (x j i)‖ ≤ 1 :=
        norm_remark31BoundaryVal_le_one M (k i) (x j i)
      nlinarith
    rw [remark31BoundaryVal_def, ite_eq_left hbd,
      Complex.norm_real, Real.norm_eq_abs] at hnorm_i
    have hcos_sq : Real.cos (Real.pi * (M : ℝ) * x j i) ^ 2 = 1 := by
      rw [← sq_abs, hnorm_i, one_pow]
    have hsin_sq : Real.sin (Real.pi * (M : ℝ) * x j i) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (M : ℝ) * x j i)]
    have hsin_zero : Real.sin (Real.pi * (M : ℝ) * x j i) = 0 := sq_eq_zero_iff.mp hsin_sq
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_zero
    refine ⟨m, ?_⟩
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  · rw [nfftMatrix_apply, fourierExp_def, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [remark31BoundaryVal_def]
    split_ifs with hbd
    · obtain ⟨m, hm⟩ := hlatt i hbd
      have hk_c : (k i : ℂ) = -(M : ℂ) / 2 := by exact_mod_cast hbd
      have hm_c : (M : ℂ) * (x j i : ℂ) = (m : ℂ) := by exact_mod_cast hm
      rw [show Real.pi * (M : ℝ) * x j i = (m : ℝ) * Real.pi by rw [mul_assoc, hm, mul_comm],
        show 2 * Real.pi * Complex.I * ((k i : ℂ) * (x j i : ℂ)) =
          ((-(m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
            rw [hk_c, show 2 * Real.pi * Complex.I * (-(M : ℂ) / 2 * (x j i : ℂ)) =
              -((M : ℂ) * (x j i : ℂ)) * Real.pi * Complex.I by ring, hm_c]; push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul,
        Real.cos_neg, Real.sin_neg, Real.sin_int_mul_pi m, neg_zero, Complex.ofReal_zero,
        zero_mul, add_zero]
    · simp only [Complex.ofReal_intCast]
      congr 1
      ring

end Remark31Errata

end Papers.arxiv_2304_00094
