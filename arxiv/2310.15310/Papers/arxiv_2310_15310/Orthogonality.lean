module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora,
"A direct solution to the interpolative inverse non-uniform fast Fourier transform (i-iNFFT)
problem for spectral analyses of non-equidistant time-series data" (2023; arXiv:2310.15310v3,
updated 2024-02-27), https://arxiv.org/abs/2310.15310. Original paper copyright (c) 2023-2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_15310.Transforms

/-!
# Equispaced Orthogonality and Non-Equidistant Orthogonality Failure

This module formalizes Appendices A–B (and the supporting proofs of Lemmas 2.1–2.2) of Armstrong,
Pérez-Girón, Camacho, and Zamora (`arXiv:2310.15310v3`, `main.tex`), establishing:

1. **Appendix A (equispaced Hermitian product identity, Eqs. (63)–(70))**: the Fleet–Jepson
   index-shift argument on centered integer intervals `Finset.Ico (-m0) m0`, the exact
   bidirectional orthogonality characterization
   `dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ = ((2 * m0 : ℕ) : ℂ) • 1 ↔ n0 ≤ m0` for `0 < m0`
   (pinning down the aliasing threshold `m0 < n0`), and the `m0 = 0` boundary case.
2. **Appendix B (finite geometric series and non-equidistant failure, Eqs. (71)–(75))**: the
   repaired centered finite geometric series identity over `Finset.Ico (-m0) m0`, its
   trigonometric specialization, boundary-term splitting, and the constructive proof that for
   every `0 < M` and `θ : ℝ` (and every `0 < M`, `0 < n0` for `ndftTypeIMatrix`), there exist
   strictly increasing non-equispaced nodes in `[-M / 2, M / 2)` (and `[-M / 2, M / 2 - 1)` for
   `2 ≤ M`) violating vanishing of exponential sums and matrix row orthogonality.
3. **Concrete witnesses**: `[Nontrivial]` equispaced orthogonality (`M = 4, n0 = 2`), equispaced
   aliasing (`M = 4, n0 = 3`), and odd-length non-equispaced (`M = 3, n0 = 1`) witnesses.

## Main declarations

* `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_apply`,
  `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_apply_eq_sum_Ico`: entry formulas for
  `dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ`.
* `Papers.arxiv_2310_15310.sum_Ico_centered_exp_mul_eq_self`,
  `Papers.arxiv_2310_15310.sum_Ico_centered_exp_eq_zero_of_exp_ne_one`: index-shift invariance
  `z * exp (I * θ) = z` under `exp (I * θ * (2 * m0)) = 1` and off-diagonal vanishing.
* `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_apply_eq_ite_of_le`,
  `Papers.arxiv_2310_15310.dftMatrix_zero_mul_conjTranspose_eq_zero`,
  `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_ne_smul_one_of_lt`,
  `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_iff`: Appendix A's shift-based orthogonality
  proof for `n0 ≤ m0`, `m0 = 0` edge case, `m0 < n0` aliasing counterexample, and sharp
  `↔ n0 ≤ m0` characterization for `0 < m0`.
* `Papers.arxiv_2310_15310.sum_Ico_centered_zpow`,
  `Papers.arxiv_2310_15310.sum_Ico_centered_exp_geom`,
  `Papers.arxiv_2310_15310.sum_Ico_centered_exp_eq_ite_of_exp_mul`,
  `Papers.arxiv_2310_15310.sum_Ico_centered_exp_split`,
  `Papers.arxiv_2310_15310.sum_Ico_succ_bot_centered_exp_of_exp_ne_one`: repaired centered finite
  geometric sum, trigonometric specialization, and boundary splitting.
* `Papers.arxiv_2310_15310.exists_strictMono_nonEquispaced_sum_exp_ne_zero_of_two_le`,
  `Papers.arxiv_2310_15310.exists_strictMono_nonEquispaced_sum_exp_ne_zero`: existence of
  non-equispaced strictly increasing nodes in `[-M / 2, M / 2)` (and `[-M / 2, M / 2 - 1)` for
  `2 ≤ M`) with non-vanishing exponential sum for every `θ : ℝ`.
* `Papers.arxiv_2310_15310.exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne_of_two_le`,
  `Papers.arxiv_2310_15310.exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne`:
  non-equispaced failure of `A * Aᴴ = M • 1` for `ndftTypeIMatrix n0 M x` for every `0 < M` and
  `0 < n0`.

## Source correspondence

* `main.tex` (`arXiv:2310.15310v3`), Appendix A (Eqs. (63)–(70)):
  * Eqs. (63)–(66): `dftMatrix_mul_conjTranspose_apply`,
    `dftMatrix_mul_conjTranspose_apply_eq_sum_Ico`.
  * Eqs. (67)–(70): `sum_Ico_centered_exp_mul_eq_self`,
    `sum_Ico_centered_exp_eq_zero_of_exp_ne_one`,
    `dftMatrix_mul_conjTranspose_apply_eq_ite_of_le`, `dftMatrix_mul_conjTranspose_iff`,
    `dftMatrix_zero_mul_conjTranspose_eq_zero`.
* Appendix B (`$AA^H \neq MI_N$ in the non-equidistant case`, Eqs. (71)–(75)):
  * Eqs. (71) & (73): `sum_Ico_centered_zpow`, `sum_Ico_centered_exp_geom`,
    `sum_Ico_centered_exp_eq_ite_of_exp_mul`.
  * Eqs. (72) & (74): `sum_Ico_centered_exp_split`,
    `sum_Ico_succ_bot_centered_exp_of_exp_ne_one`.
  * Eq. (75) and non-equispaced non-vanishing existence:
    `exists_strictMono_nonEquispaced_sum_exp_ne_zero`,
    `exists_strictMono_nonEquispaced_sum_exp_ne_zero_of_two_le`,
    `exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne`,
    `exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne_of_two_le`.

## Formalization notes

* In Appendix A (Eqs. (65)–(66)), the factor `1 / M` is omitted from the exponents; Eq. (69)
  prints `z e^{i \theta j} = z` instead of `z e^{i \theta} = z` (and omits the periodicity
  condition `e^{i \theta M} = 1`); and Eq. (70) (`A A^H = M I_N`) for `M = 2 m_0 > 0` holds iff
  `n_0 ≤ m_0` (`N ≤ M`), failing by aliasing when `m_0 < n_0`.
* In Appendix B, the opening prose states `z = 1` when `\theta = 0` instead of `M`; Eq. (71)
  prints lower summation index `i = n` instead of `k = 0`; Eq. (73) prints
  `(1 - e^{i \theta (M - 1)}) / (1 - e)` instead of
  `e^{-i \theta M / 2} (1 - e^{i \theta M}) / (1 - e^{i \theta})`; the remark below Eq. (74)
  assumes `e^{-i \theta M / 2} = -1` unconditionally (which fails when `k_a - k_f` is even); and
  the interval `[-M / 2, M / 2 - 1)` is empty for `M = 1` (requiring `2 ≤ M`), while
  exponential-sum non-vanishing holds for every `\theta : ℝ` (including `\theta = 0`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2310_15310

section AppendixAEquidistant

/-- Entry formula for the Hermitian matrix product `dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ`
corresponding to Appendix A, Eqs. (65)–(66) with the omitted `1 / (2 * m0)` scaling restored. -/
theorem dftMatrix_mul_conjTranspose_apply (m0 n0 : ℕ) (k₁ k₂ : Fin (2 * n0)) :
    (dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ) k₁ k₂ =
      ∑ j : Fin (2 * m0),
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℂ) *
            ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ))) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dftMatrix_apply, dftMatrix_conjTranspose_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Centered `Finset.Ico (-m0) m0` sum expression for `(dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ) k₁ k₂`
with frequency-difference angle `θ = 2π (k₂ - k₁) / (2 * m0)`. -/
theorem dftMatrix_mul_conjTranspose_apply_eq_sum_Ico (m0 n0 : ℕ) (k₁ k₂ : Fin (2 * n0)) :
    (dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ) k₁ k₂ =
      ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0,
        Complex.exp (Complex.I *
          (2 * Real.pi * ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℝ) /
            ((2 * m0 : ℕ) : ℝ)) * (j : ℂ)) := by
  rw [dftMatrix_mul_conjTranspose_apply]
  refine (Fintype.sum_equiv (centeredIdxEquivIco m0) _
    (fun j ↦ Complex.exp (Complex.I *
      (2 * Real.pi * ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℝ) /
        ((2 * m0 : ℕ) : ℝ)) * (j.1 : ℂ))) ?_).trans ?_
  · intro j
    simp only [centeredIdxEquivIco_apply]
    congr 1
    push_cast
    ring
  · exact Finset.sum_coe_sort (Finset.Ico (-(m0 : ℤ)) m0) fun j ↦
      Complex.exp (Complex.I *
        (2 * Real.pi * ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℝ) /
          ((2 * m0 : ℕ) : ℝ)) * (j : ℂ))

private lemma sum_Ico_int_succ_bot {a b : ℤ} (hab : a < b) (f : ℤ → ℂ) :
    ∑ j ∈ Finset.Ico a b, f j = f a + ∑ j ∈ Finset.Ico (a + 1) b, f j := by
  have hIco : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hmem : a ∉ Finset.Ico (a + 1) b := by simp
  rw [hIco, Finset.sum_insert hmem]

private lemma sum_Ico_int_succ_top {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℂ) :
    ∑ j ∈ Finset.Ico a (b + 1), f j = (∑ j ∈ Finset.Ico a b, f j) + f b := by
  have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hmem : b ∉ Finset.Ico a b := by simp
  rw [hIco, Finset.sum_insert hmem, add_comm]

/-- Index-shift invariance matching Fleet–Jepson / Appendix A (Eq. (68) and repaired Eq. (69)):
multiplying the centered exponential sum by `exp (I * θ)` leaves it unchanged whenever
`exp (I * θ * (2 * m0)) = 1`. -/
theorem sum_Ico_centered_exp_mul_eq_self (m0 : ℕ) (θ : ℝ)
    (hper : Complex.exp (Complex.I * θ * (2 * m0)) = 1) :
    (∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j)) *
        Complex.exp (Complex.I * θ) =
      ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j) := by
  rcases Nat.eq_zero_or_pos m0 with rfl | hm0
  · simp
  · have hbot : -(m0 : ℤ) < m0 := by omega
    have htop : -(m0 : ℤ) + 1 ≤ m0 := by omega
    have hshift :
        (∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j)) *
            Complex.exp (Complex.I * θ) =
          ∑ k ∈ Finset.Ico (-(m0 : ℤ) + 1) (m0 + 1), Complex.exp (Complex.I * θ * k) := by
      rw [Finset.sum_mul]
      calc
        ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0,
            Complex.exp (Complex.I * θ * j) * Complex.exp (Complex.I * θ)
            = ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0,
                Complex.exp (Complex.I * θ * ((j + 1 : ℤ) : ℂ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        _ = ∑ k ∈ Finset.Ico (-(m0 : ℤ) + 1) (m0 + 1), Complex.exp (Complex.I * θ * k) := by
          refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ico] at hj ⊢
            omega
          · intro j₁ _ j₂ _ h
            omega
          · intro k hk
            rw [Finset.mem_Ico] at hk
            exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _
            rfl
    have hend :
        Complex.exp (Complex.I * θ * ((m0 : ℤ) : ℂ)) =
          Complex.exp (Complex.I * θ * ((-(m0 : ℤ) : ℤ) : ℂ)) := by
      calc
        Complex.exp (Complex.I * θ * ((m0 : ℤ) : ℂ))
            = Complex.exp (Complex.I * θ * (2 * m0) + Complex.I * θ * (-(m0 : ℤ) : ℂ)) := by
          congr 1
          push_cast
          ring
        _ = Complex.exp (Complex.I * θ * (2 * m0)) *
              Complex.exp (Complex.I * θ * (-(m0 : ℤ) : ℂ)) := Complex.exp_add _ _
        _ = Complex.exp (Complex.I * θ * ((-(m0 : ℤ) : ℤ) : ℂ)) := by
          rw [hper, one_mul]
          congr 1
          push_cast
          rfl
    rw [hshift, sum_Ico_int_succ_top htop, sum_Ico_int_succ_bot hbot, hend, add_comm]

/-- Off-diagonal vanishing via Fleet–Jepson index-shift invariance: if
`exp (I * θ * (2 * m0)) = 1` and `exp (I * θ) ≠ 1`, then the centered sum vanishes. -/
theorem sum_Ico_centered_exp_eq_zero_of_exp_ne_one (m0 : ℕ) (θ : ℝ)
    (hper : Complex.exp (Complex.I * θ * (2 * m0)) = 1)
    (hne : Complex.exp (Complex.I * θ) ≠ 1) :
    ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j) = 0 := by
  have hfix := sum_Ico_centered_exp_mul_eq_self m0 θ hper
  have hmul :
      (∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j)) *
          (Complex.exp (Complex.I * θ) - 1) = 0 := by
    rw [mul_sub, mul_one, hfix, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

/-- Entrywise Appendix A orthogonality proof for `0 < m0` and `n0 ≤ m0`, derived directly from the
centered exponential sum and `sum_Ico_centered_exp_eq_zero_of_exp_ne_one`. -/
theorem dftMatrix_mul_conjTranspose_apply_eq_ite_of_le {m0 n0 : ℕ} (hm0 : 0 < m0) (hnm : n0 ≤ m0)
    (k₁ k₂ : Fin (2 * n0)) :
    (dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ) k₁ k₂ =
      if k₁ = k₂ then ((2 * m0 : ℕ) : ℂ) else 0 := by
  rw [dftMatrix_mul_conjTranspose_apply_eq_sum_Ico]
  let d : ℤ := centeredIdx n0 k₂ - centeredIdx n0 k₁
  let θ : ℝ := 2 * Real.pi * (d : ℝ) / ((2 * m0 : ℕ) : ℝ)
  have hm0C : (m0 : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have h2m0C : ((2 * m0 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m0 ≠ 0)
  split_ifs with hk
  · subst hk
    calc
      ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0,
          Complex.exp (Complex.I *
            (2 * Real.pi * ((centeredIdx n0 k₁ - centeredIdx n0 k₁ : ℤ) : ℝ) /
              ((2 * m0 : ℕ) : ℝ)) * (j : ℂ))
          = ∑ _j ∈ Finset.Ico (-(m0 : ℤ)) m0, (1 : ℂ) := by
        simp [sub_self]
      _ = ∑ _j : Fin (2 * m0), (1 : ℂ) := by
        rw [← Finset.sum_coe_sort (Finset.Ico (-(m0 : ℤ)) m0)]
        exact (Fintype.sum_equiv (centeredIdxEquivIco m0) _ _ fun _ ↦ rfl).symm
      _ = ((2 * m0 : ℕ) : ℂ) := by simp
  · have hper : Complex.exp (Complex.I * θ * (2 * m0)) = 1 := by
      have hexp : Complex.I * (θ : ℂ) * (2 * m0) = (d : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [θ]
        push_cast
        field_simp [hm0C]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have h1 := centeredIdx_mem_Ico n0 k₁
    have h2 := centeredIdx_mem_Ico n0 k₂
    rw [Finset.mem_Ico] at h1 h2
    have hd_lo : -(2 * m0 : ℤ) < d := by dsimp [d]; omega
    have hd_hi : d < 2 * m0 := by dsimp [d]; omega
    have hd_ne : d ≠ 0 := by
      intro hz
      exact hk ((centeredIdx_injective n0) (sub_eq_zero.mp hz).symm)
    have hne : Complex.exp (Complex.I * θ) ≠ 1 := by
      intro h1θ
      rw [Complex.exp_eq_one_iff] at h1θ
      rcases h1θ with ⟨n, hn⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hn' : (2 * Real.pi * Complex.I) * ((d : ℂ) / ((2 * m0 : ℕ) : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((d : ℂ) / ((2 * m0 : ℕ) : ℂ))
              = Complex.I * (θ : ℂ) := by
            dsimp only [θ]
            push_cast
            ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      have hdiv : (d : ℂ) / ((2 * m0 : ℕ) : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI hn'
      have hmul : (d : ℂ) = ((n * (2 * m0 : ℤ) : ℤ) : ℂ) := by
        rw [div_eq_iff h2m0C] at hdiv
        push_cast at hdiv ⊢
        exact hdiv
      have hd_eq : d = n * (2 * m0 : ℤ) := Int.cast_injective hmul
      rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
      · have : n * (2 * m0 : ℤ) ≤ -(2 * m0 : ℤ) := by nlinarith
        omega
      · rw [zero_mul] at hd_eq
        exact hd_ne hd_eq
      · have : (2 * m0 : ℤ) ≤ n * (2 * m0 : ℤ) := by nlinarith
        omega
    have hθ_cast : (θ : ℂ) = 2 * Real.pi * ((d : ℤ) : ℂ) / ((2 * m0 : ℕ) : ℂ) := by
      dsimp only [θ]
      push_cast
      rfl
    simpa [d, hθ_cast] using sum_Ico_centered_exp_eq_zero_of_exp_ne_one m0 θ hper hne

/-- Boundary edge case `m0 = 0`: `dftMatrix 0 n0` has zero columns, so
`dftMatrix 0 n0 * (dftMatrix 0 n0)ᴴ = 0 = ((2 * 0 : ℕ) : ℂ) • 1` for every `n0 : ℕ` (showing that
the positivity hypothesis `0 < m0` in `dftMatrix_mul_conjTranspose_iff` is sharp). -/
theorem dftMatrix_zero_mul_conjTranspose_eq_zero (n0 : ℕ) :
    dftMatrix 0 n0 * (dftMatrix 0 n0)ᴴ = 0 ∧
      dftMatrix 0 n0 * (dftMatrix 0 n0)ᴴ =
        ((2 * 0 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) := by
  have hzero : dftMatrix 0 n0 * (dftMatrix 0 n0)ᴴ = 0 := by
    ext k₁ k₂
    simp [Matrix.mul_apply]
  refine ⟨hzero, ?_⟩
  rw [hzero]
  simp

/-- Aliasing failure when `0 < m0` and `m0 < n0`: frequencies `k₁ = ⟨0, _⟩` and `k₂ = ⟨2 * m0, _⟩`
differ by `2 * m0`, giving `(A * Aᴴ) k₁ k₂ = 2 * m0 ≠ 0 = ((2 * m0 : ℂ) • 1) k₁ k₂`. -/
theorem dftMatrix_mul_conjTranspose_ne_smul_one_of_lt {m0 n0 : ℕ} (hm0 : 0 < m0) (hmn : m0 < n0) :
    dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ ≠
      ((2 * m0 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) := by
  intro hEq
  let k₁ : Fin (2 * n0) := ⟨0, by omega⟩
  let k₂ : Fin (2 * n0) := ⟨2 * m0, by omega⟩
  have hkne : k₁ ≠ k₂ := by
    intro h
    have := congrArg Fin.val h
    dsimp [k₁, k₂] at this
    omega
  have hval := congrFun (congrFun hEq k₁) k₂
  rw [Matrix.smul_apply, Matrix.one_apply_ne hkne, smul_zero,
    dftMatrix_mul_conjTranspose_apply] at hval
  have hm0C : (m0 : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have h2m0C : ((2 * m0 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m0 ≠ 0)
  have hd : centeredIdx n0 k₂ - centeredIdx n0 k₁ = (2 * m0 : ℤ) := by
    simp [k₁, k₂, centeredIdx_apply]
  have hsum :
      (∑ j : Fin (2 * m0),
          Complex.exp (2 * Real.pi * Complex.I *
            ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℂ) *
              ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) =
        ((2 * m0 : ℕ) : ℂ) := by
    have hterm : ∀ j : Fin (2 * m0),
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℂ) *
            ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ))) = 1 := by
      intro j
      rw [hd]
      have hexp :
          2 * Real.pi * Complex.I * (((2 * m0 : ℤ) : ℂ)) *
              ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)) =
            (centeredIdx m0 j : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hm0C]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I (centeredIdx m0 j)
    calc
      ∑ j : Fin (2 * m0),
          Complex.exp (2 * Real.pi * Complex.I *
            ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℂ) *
              ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))
          = ∑ _j : Fin (2 * m0), (1 : ℂ) := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ((2 * m0 : ℕ) : ℂ) := by simp
  rw [hsum] at hval
  exact h2m0C hval

/-- Exact bidirectional equispaced orthogonality characterization for `0 < m0`:
`dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ = (2 * m0 : ℂ) • 1 ↔ n0 ≤ m0`. -/
theorem dftMatrix_mul_conjTranspose_iff {m0 n0 : ℕ} (hm0 : 0 < m0) :
    dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ =
        ((2 * m0 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) ↔
      n0 ≤ m0 := by
  refine ⟨fun hEq ↦ ?_, dftMatrix_mul_conjTranspose_eq_smul_one⟩
  by_contra hnot
  have hlt : m0 < n0 := Nat.lt_of_not_ge hnot
  exact dftMatrix_mul_conjTranspose_ne_smul_one_of_lt hm0 hlt hEq

end AppendixAEquidistant

section AppendixBGeometricAndNonEquispaced

/-- Repaired finite centered geometric series identity over `Finset.Ico (-m0) m0` for any
`r : ℂ` with `r ≠ 0` and `r ≠ 1`. -/
theorem sum_Ico_centered_zpow (m0 : ℕ) {r : ℂ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, r ^ j =
      r ^ (-(m0 : ℤ)) * (1 - r ^ (2 * m0)) / (1 - r) := by
  have hsum :
      ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, r ^ j =
        ∑ j : Fin (2 * m0), r ^ (-(m0 : ℤ)) * r ^ (j : ℕ) := by
    rw [← Finset.sum_coe_sort (Finset.Ico (-(m0 : ℤ)) m0)]
    refine (Fintype.sum_equiv (centeredIdxEquivIco m0) _ _ ?_).symm
    intro j
    simp only [centeredIdxEquivIco_apply, centeredIdx_apply]
    rw [sub_eq_neg_add, zpow_add₀ hr0, zpow_natCast]
  rw [hsum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq hr1]
  have hr1' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hr1'' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  field_simp [hr1', hr1'']
  ring

/-- Trigonometric specialization of the centered finite geometric series (Appendix B, Eq. (73)
repaired): for `θ : ℝ` with `Complex.exp (Complex.I * θ) ≠ 1`. -/
theorem sum_Ico_centered_exp_geom (m0 : ℕ) (θ : ℝ)
    (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j) =
      Complex.exp (-Complex.I * θ * m0) *
        (1 - Complex.exp (Complex.I * θ * (2 * m0))) / (1 - Complex.exp (Complex.I * θ)) := by
  have hexp_zpow : ∀ j : ℤ,
      Complex.exp (Complex.I * θ * j) = (Complex.exp (Complex.I * θ)) ^ j := by
    intro j
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  simp_rw [hexp_zpow]
  rw [sum_Ico_centered_zpow m0 (Complex.exp_ne_zero _) hθ]
  have h1 : (Complex.exp (Complex.I * θ)) ^ (-(m0 : ℤ)) = Complex.exp (-Complex.I * θ * m0) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have h2 : (Complex.exp (Complex.I * θ)) ^ (2 * m0) = Complex.exp (Complex.I * θ * (2 * m0)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, h2]

/-- Closed-form evaluation of the centered exponential sum when `exp (I * θ * (2 * m0)) = 1`,
deduced from `sum_Ico_centered_exp_geom`. -/
theorem sum_Ico_centered_exp_eq_ite_of_exp_mul (m0 : ℕ) (θ : ℝ)
    (hper : Complex.exp (Complex.I * θ * (2 * m0)) = 1) :
    ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j) =
      if Complex.exp (Complex.I * θ) = 1 then (2 * m0 : ℂ) else 0 := by
  split_ifs with h1
  · have hterm : ∀ j : ℤ, Complex.exp (Complex.I * θ * j) = 1 := by
      intro j
      calc
        Complex.exp (Complex.I * θ * j) = (Complex.exp (Complex.I * θ)) ^ j := by
          rw [← Complex.exp_int_mul]
          congr 1
          ring
        _ = 1 ^ j := by rw [h1]
        _ = 1 := one_zpow j
    calc
      ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j)
          = ∑ _j ∈ Finset.Ico (-(m0 : ℤ)) m0, (1 : ℂ) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ _j : Fin (2 * m0), (1 : ℂ) := by
        rw [← Finset.sum_coe_sort (Finset.Ico (-(m0 : ℤ)) m0)]
        exact (Fintype.sum_equiv (centeredIdxEquivIco m0) _ _ fun _ ↦ rfl).symm
      _ = (2 * m0 : ℂ) := by simp [Nat.cast_mul]
  · rw [sum_Ico_centered_exp_geom m0 θ h1, hper, sub_self, mul_zero, zero_div]

/-- Boundary-splitting identity for `0 < m0` matching Appendix B, Eqs. (72) and (74). -/
theorem sum_Ico_centered_exp_split {m0 : ℕ} (hm0 : 0 < m0) (θ : ℝ) :
    ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0, Complex.exp (Complex.I * θ * j) =
      Complex.exp (-Complex.I * θ * m0) +
        ∑ j ∈ Finset.Ico (-(m0 : ℤ) + 1) m0, Complex.exp (Complex.I * θ * j) := by
  have hlt : -(m0 : ℤ) < m0 := by omega
  rw [sum_Ico_int_succ_bot hlt]
  congr 1
  congr 1
  push_cast
  ring

/-- Evaluation of the remaining interior sum `∑ j ∈ Finset.Ico (-m0 + 1) m0, exp (I * θ * j)` under
`exp (I * θ * (2 * m0)) = 1` and `exp (I * θ) ≠ 1`, repairing Appendix B's assumption that
`exp (-I * θ * m0) = -1`. -/
theorem sum_Ico_succ_bot_centered_exp_of_exp_ne_one {m0 : ℕ} (hm0 : 0 < m0) (θ : ℝ)
    (hper : Complex.exp (Complex.I * θ * (2 * m0)) = 1)
    (hne : Complex.exp (Complex.I * θ) ≠ 1) :
    ∑ j ∈ Finset.Ico (-(m0 : ℤ) + 1) m0, Complex.exp (Complex.I * θ * j) =
      -Complex.exp (-Complex.I * θ * m0) := by
  have hzero := sum_Ico_centered_exp_eq_zero_of_exp_ne_one m0 θ hper hne
  rw [sum_Ico_centered_exp_split hm0 θ] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- Non-equispaced exponential-sum non-vanishing for `2 ≤ M` (matching Appendix B's interval
`[-M / 2, M / 2 - 1)`): for every `2 ≤ M` and every `θ : ℝ`, there exists `x : Fin M → ℝ` that is
strictly increasing, lies in `Set.Ico (-M / 2) (M / 2 - 1)`, deviates from the unit grid
`-M / 2 + j` for `j > 0`, has non-uniform steps when `3 ≤ M`, and satisfies
`∑ j : Fin M, Complex.exp (Complex.I * θ * x j) ≠ 0`. -/
theorem exists_strictMono_nonEquispaced_sum_exp_ne_zero_of_two_le {M : ℕ} (hM : 2 ≤ M) (θ : ℝ) :
    ∃ x : Fin M → ℝ, StrictMono x ∧
      (∀ j, x j ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2 - 1)) ∧
      (∀ j : Fin M, 0 < (j : ℕ) → x j ≠ -(M : ℝ) / 2 + j) ∧
      (∀ h3 : 3 ≤ M,
        x ⟨1, by omega⟩ - x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ - x ⟨1, by omega⟩) ∧
      ∑ j : Fin M, Complex.exp (Complex.I * θ * x j) ≠ 0 := by
  let δ : ℝ := min (1 / 2 : ℝ) (Real.pi / (4 * (M : ℝ) * (|θ| + 1)))
  let x : Fin M → ℝ := fun j ↦ -(M : ℝ) / 2 + if (j : ℕ) = 1 then δ / 2 else (j : ℝ) * δ
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hθabs : (0 : ℝ) < |θ| + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_pi : δ ≤ Real.pi / (4 * (M : ℝ) * (|θ| + 1)) := min_le_right _ _
  have hstrict : StrictMono x := by
    intro i j hij
    dsimp [x]
    rw [add_lt_add_iff_left]
    have hijN : (i : ℕ) < (j : ℕ) := hij
    by_cases hi : (i : ℕ) = 1 <;> by_cases hj : (j : ℕ) = 1
    · omega
    · simp only [hi, hj, ↓reduceIte]
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ (j : ℕ))
      nlinarith
    · simp only [hi, hj, ↓reduceIte]
      have hi0 : (i : ℕ) = 0 := by omega
      simp only [hi0, Nat.cast_zero, zero_mul]
      linarith
    · simp only [hi, hj, ↓reduceIte]
      have hijR : (i : ℝ) < j := by exact_mod_cast hijN
      exact mul_lt_mul_of_pos_right hijR hδ_pos
  have hmem : ∀ j, x j ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2 - 1) := by
    intro j
    rw [Set.mem_Ico]
    dsimp [x]
    have hshift_nonneg : 0 ≤ if (j : ℕ) = 1 then δ / 2 else (j : ℝ) * δ := by
      split_ifs
      · linarith
      · positivity
    have hshift_le : (if (j : ℕ) = 1 then δ / 2 else (j : ℝ) * δ) ≤ ((M : ℝ) - 1) * δ := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      split_ifs
      · nlinarith
      · have hjle : (j : ℝ) ≤ (M : ℝ) - 1 := by
          have : (j : ℕ) ≤ M - 1 := Nat.le_pred_of_lt j.isLt
          have hcast : ((j : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at hcast
        exact mul_le_mul_of_nonneg_right hjle hδ_pos.le
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    refine ⟨by linarith, ?_⟩
    have hle_half : ((M : ℝ) - 1) * δ ≤ ((M : ℝ) - 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hδ_half (by linarith)
    linarith
  have hnoneq : ∀ j : Fin M, 0 < (j : ℕ) → x j ≠ -(M : ℝ) / 2 + j := by
    intro j hj
    dsimp [x]
    apply ne_of_lt
    rw [add_lt_add_iff_left]
    split_ifs with hj1
    · have hjR : (j : ℝ) = 1 := by exact_mod_cast hj1
      rw [hjR]
      linarith
    · have hjR : (0 : ℝ) < j := by exact_mod_cast hj
      nlinarith
  have hnonunif :
      ∀ h3 : 3 ≤ M,
        x ⟨1, by omega⟩ - x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ - x ⟨1, by omega⟩ := by
    intro h3
    dsimp [x]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hne : δ / 2 ≠ 2 * δ - δ / 2 := by linarith
    intro hEq
    apply hne
    linarith
  have hsum_ne : ∑ j : Fin M, Complex.exp (Complex.I * θ * x j) ≠ 0 := by
    have huniv : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hre_pos :
        0 < (Complex.exp (Complex.I * θ * ((M : ℝ) / 2)) *
          ∑ j : Fin M, Complex.exp (Complex.I * θ * x j)).re := by
      have hmul :
          Complex.exp (Complex.I * θ * ((M : ℝ) / 2)) *
              ∑ j : Fin M, Complex.exp (Complex.I * θ * x j) =
            ∑ j : Fin M, Complex.exp (((θ * (x j + (M : ℝ) / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hmul, Complex.re_sum]
      refine Finset.sum_pos (fun j _ ↦ ?_) huniv
      rw [Complex.exp_ofReal_mul_I_re]
      refine Real.cos_pos_of_mem_Ioo ?_
      have hnonneg : 0 ≤ x j + (M : ℝ) / 2 := by
        have := (hmem j).1
        linarith
      have hle_Mδ : x j + (M : ℝ) / 2 ≤ (M : ℝ) * δ := by
        dsimp [x]
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        split_ifs
        · nlinarith
        · have hjle : (j : ℝ) ≤ M := by exact_mod_cast j.isLt.le
          nlinarith
      have hbound : |θ * (x j + (M : ℝ) / 2)| ≤ Real.pi / 4 := by
        rw [abs_mul, abs_of_nonneg hnonneg]
        calc
          |θ| * (x j + (M : ℝ) / 2) ≤ (|θ| + 1) * ((M : ℝ) * δ) := by
            gcongr
            linarith
          _ ≤ (|θ| + 1) * ((M : ℝ) * (Real.pi / (4 * (M : ℝ) * (|θ| + 1)))) := by
            gcongr
          _ = Real.pi / 4 := by
            field_simp [hMR.ne', hθabs.ne']
      rw [abs_le] at hbound
      rw [Set.mem_Ioo]
      refine ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
    intro hzero
    rw [hzero, mul_zero, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  exact ⟨x, hstrict, hmem, hnoneq, hnonunif, hsum_ne⟩

/-- Non-equispaced exponential-sum non-vanishing for every `0 < M` and every `θ : ℝ`: there
exists a strictly increasing grid `x : Fin M → ℝ` in `[-M / 2, M / 2)` differing from `-M / 2 + j`
whose exponential sum is nonzero. -/
theorem exists_strictMono_nonEquispaced_sum_exp_ne_zero {M : ℕ} (hM : 0 < M) (θ : ℝ) :
    ∃ x : Fin M → ℝ, StrictMono x ∧
      (∀ j, x j ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2)) ∧
      (∃ j, x j ≠ -(M : ℝ) / 2 + j) ∧
      ∑ j : Fin M, Complex.exp (Complex.I * θ * x j) ≠ 0 := by
  rcases Nat.eq_or_lt_of_le hM with h1 | h2
  · subst h1
    refine ⟨fun _ ↦ (0 : ℝ), fun i j hij ↦ by omega, ?_, ?_, ?_⟩
    · intro j
      rw [Set.mem_Ico]
      norm_num
    · refine ⟨⟨0, by decide⟩, ?_⟩
      norm_num
    · simp
  · rcases exists_strictMono_nonEquispaced_sum_exp_ne_zero_of_two_le h2 θ with
      ⟨x, hstrict, hmem, hnoneq, _, hsum⟩
    refine ⟨x, hstrict, fun j ↦ ?_, ?_, hsum⟩
    · have hj := Set.mem_Ico.mp (hmem j)
      exact Set.mem_Ico.mpr ⟨hj.1, by linarith⟩
    · exact ⟨⟨1, h2⟩, hnoneq ⟨1, h2⟩ (by simp)⟩

private lemma ndftTypeIMatrix_mul_conjTranspose_ne_of_sum_ne_zero {M n0 : ℕ} (hn0 : 0 < n0)
    (x : Fin M → ℝ)
    (hsum : ∑ j : Fin M,
      Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * x j) ≠ 0) :
    ndftTypeIMatrix n0 (M : ℝ) x * (ndftTypeIMatrix n0 (M : ℝ) x)ᴴ ≠
      (M : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) := by
  intro hEq
  let k₁ : Fin (2 * n0) := ⟨0, by omega⟩
  let k₂ : Fin (2 * n0) := ⟨1, by omega⟩
  have hkne : k₁ ≠ k₂ := by
    intro h
    have := congrArg Fin.val h
    dsimp [k₁, k₂] at this
    omega
  have hval := congrFun (congrFun hEq k₁) k₂
  rw [Matrix.smul_apply, Matrix.one_apply_ne hkne, smul_zero, Matrix.mul_apply] at hval
  have h1 : centeredIdx n0 k₁ = -(n0 : ℤ) := by simp [k₁, centeredIdx_apply]
  have h2 : centeredIdx n0 k₂ = 1 - (n0 : ℤ) := by simp [k₂, centeredIdx_apply]
  have hmatch :
      (∑ j : Fin M, ndftTypeIMatrix n0 (M : ℝ) x k₁ j *
          (ndftTypeIMatrix n0 (M : ℝ) x)ᴴ j k₂) =
        ∑ j : Fin M,
          Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ndftTypeIMatrix_apply, ndftTypeIMatrix_conjTranspose_apply, ← Complex.exp_add, h1, h2]
    congr 1
    push_cast
    ring
  rw [hmatch] at hval
  exact hsum hval

/-- Failure of Hermitian orthogonality `A * Aᴴ = M • 1` for `ndftTypeIMatrix` when `2 ≤ M` and
`0 < n0`, with non-equispaced nodes in `[-M / 2, M / 2 - 1)`. -/
theorem exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne_of_two_le
    {M n0 : ℕ} (hM : 2 ≤ M) (hn0 : 0 < n0) :
    ∃ x : Fin M → ℝ, StrictMono x ∧
      (∀ j, x j ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2 - 1)) ∧
      (∀ j : Fin M, 0 < (j : ℕ) → x j ≠ -(M : ℝ) / 2 + j) ∧
      (∀ h3 : 3 ≤ M,
        x ⟨1, by omega⟩ - x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ - x ⟨1, by omega⟩) ∧
      ndftTypeIMatrix n0 (M : ℝ) x * (ndftTypeIMatrix n0 (M : ℝ) x)ᴴ ≠
        (M : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) := by
  rcases exists_strictMono_nonEquispaced_sum_exp_ne_zero_of_two_le hM (2 * Real.pi / (M : ℝ)) with
    ⟨x, hstrict, hmem, hnoneq, hnonunif, hsum⟩
  exact ⟨x, hstrict, hmem, hnoneq, hnonunif,
    ndftTypeIMatrix_mul_conjTranspose_ne_of_sum_ne_zero hn0 x hsum⟩

/-- Failure of Hermitian orthogonality `A * Aᴴ = M • 1` for `ndftTypeIMatrix` for every `0 < M`
and `0 < n0`, with non-equispaced strictly increasing nodes satisfying
`x j / M ∈ Set.Ico (-1 / 2) (1 / 2)`. -/
theorem exists_nonEquispaced_ndftTypeIMatrix_mul_conjTranspose_ne
    {M n0 : ℕ} (hM : 0 < M) (hn0 : 0 < n0) :
    ∃ x : Fin M → ℝ, StrictMono x ∧
      (∀ j, x j / (M : ℝ) ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) ∧
      (∃ j, x j ≠ -(M : ℝ) / 2 + j) ∧
      ndftTypeIMatrix n0 (M : ℝ) x * (ndftTypeIMatrix n0 (M : ℝ) x)ᴴ ≠
        (M : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) := by
  rcases exists_strictMono_nonEquispaced_sum_exp_ne_zero hM (2 * Real.pi / (M : ℝ)) with
    ⟨x, hstrict, hmem, hnoneq, hsum⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨x, hstrict, fun j ↦ ?_, hnoneq,
    ndftTypeIMatrix_mul_conjTranspose_ne_of_sum_ne_zero hn0 x hsum⟩
  have hj := Set.mem_Ico.mp (hmem j)
  rw [Set.mem_Ico]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hMR]
    linarith
  · rw [div_lt_iff₀ hMR]
    linarith

end AppendixBGeometricAndNonEquispaced

section SanityWitnesses

/-- Concrete `[Nontrivial]` equispaced orthogonality witness (`M = 4, n0 = 2`, i.e., `m0 = 2,
n0 = 2`): `Fin (2 * 2)` is nontrivial and `dftMatrix 2 2 * (dftMatrix 2 2)ᴴ = 4 • 1`. -/
theorem dftMatrix_two_two_mul_conjTranspose_witness :
    Nontrivial (Fin (2 * 2)) ∧
      dftMatrix 2 2 * (dftMatrix 2 2)ᴴ =
        ((2 * 2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 2)) _ ℂ) :=
  ⟨inferInstance, (dftMatrix_mul_conjTranspose_iff (by decide : 0 < 2)).mpr (by decide)⟩

/-- Concrete `[Nontrivial]` equispaced aliasing witness (`M = 4, n0 = 3`, i.e., `m0 = 2, n0 = 3`):
frequency indices `0` and `4` alias modulo `4`, yielding `(A * Aᴴ) 0 4 = 4 ≠ 0` and
`dftMatrix 2 3 * (dftMatrix 2 3)ᴴ ≠ 4 • 1`. -/
theorem dftMatrix_two_three_mul_conjTranspose_aliasing_witness :
    Nontrivial (Fin (2 * 3)) ∧
      (dftMatrix 2 3 * (dftMatrix 2 3)ᴴ) ⟨0, by decide⟩ ⟨4, by decide⟩ = 4 ∧
      dftMatrix 2 3 * (dftMatrix 2 3)ᴴ ≠
        ((2 * 2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 3)) _ ℂ) := by
  refine ⟨inferInstance, ?_,
    (dftMatrix_mul_conjTranspose_iff (by decide : 0 < 2)).not.mpr (by decide)⟩
  rw [dftMatrix_mul_conjTranspose_apply]
  have hk : centeredIdx 3 ⟨4, by decide⟩ - centeredIdx 3 ⟨0, by decide⟩ = 4 := by
    simp [centeredIdx_apply]
  have hterm : ∀ j : Fin (2 * 2),
      Complex.exp (2 * Real.pi * Complex.I *
        ((centeredIdx 3 ⟨4, by decide⟩ - centeredIdx 3 ⟨0, by decide⟩ : ℤ) : ℂ) *
          ((centeredIdx 2 j : ℂ) / ((2 * 2 : ℕ) : ℂ))) = 1 := by
    intro j
    rw [hk]
    have hexp :
        2 * Real.pi * Complex.I * ((4 : ℤ) : ℂ) *
            ((centeredIdx 2 j : ℂ) / ((2 * 2 : ℕ) : ℂ)) =
          (centeredIdx 2 j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I (centeredIdx 2 j)
  calc
    ∑ j : Fin (2 * 2),
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx 3 ⟨4, by decide⟩ - centeredIdx 3 ⟨0, by decide⟩ : ℤ) : ℂ) *
            ((centeredIdx 2 j : ℂ) / ((2 * 2 : ℕ) : ℂ)))
        = ∑ _j : Fin (2 * 2), (1 : ℂ) := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = 4 := by norm_num

/-- Concrete `[Nontrivial]` odd-length non-equispaced witness (`M = 3, n0 = 1`,
`x = ![-3 / 2, -3 / 4, -1 / 4]`): nodes are strictly increasing in `[-3 / 2, 1 / 2)` with unequal
consecutive steps, and `ndftTypeIMatrix 1 3 x * (ndftTypeIMatrix 1 3 x)ᴴ ≠ 3 • 1`. -/
theorem ndftTypeIMatrix_three_one_nonEquispaced_witness :
    let x : Fin 3 → ℝ := ![-3 / 2, -3 / 4, -1 / 4]
    Nontrivial (Fin 3) ∧ Nontrivial (Fin (2 * 1)) ∧ StrictMono x ∧
      (∀ j, x j ∈ Set.Ico (-3 / 2 : ℝ) (3 / 2 - 1)) ∧
      x 1 - x 0 ≠ x 2 - x 1 ∧
      ndftTypeIMatrix 1 3 x * (ndftTypeIMatrix 1 3 x)ᴴ ≠
        (3 : ℂ) • (1 : Matrix (Fin (2 * 1)) _ ℂ) := by
  intro x
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x] <;> norm_num
  · intro j
    fin_cases j <;> simp [x, Set.mem_Ico] <;> norm_num
  · simp [x]
    norm_num
  · intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ndftTypeIMatrix_apply,
      ndftTypeIMatrix_conjTranspose_apply, centeredIdx_apply, Matrix.smul_apply] at h01
    norm_num [x] at h01
    have him := congrArg Complex.im h01
    have he0 : -(2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = -(Real.pi * Complex.I) := by ring
    have he1 : -(2 * Real.pi * Complex.I * (1 / 4 : ℂ)) = -(Real.pi / 2 * Complex.I) := by ring
    have he2 : -(2 * Real.pi * Complex.I * (1 / 12 : ℂ)) = -(Real.pi / 6 * Complex.I) := by ring
    rw [he0, he1, he2, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I] at him
    simp only [Complex.add_im, Complex.zero_im] at him
    have him2 : (Complex.exp (-(Real.pi / 6 * Complex.I))).im = -Real.sin (Real.pi / 6) := by
      have harg : -(Real.pi / 6 * Complex.I) = ((- (Real.pi / 6) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [him2, Real.sin_pi_div_six] at him
    norm_num at him

end SanityWitnesses

end Papers.arxiv_2310_15310
