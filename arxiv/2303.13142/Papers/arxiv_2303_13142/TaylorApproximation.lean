module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import Papers.arxiv_2303_13142.HadamardFormulas

/-!
# Minimal-Modulus Polynomial Root Approximation via Taylor Hadamard Ratios

This module formalizes the quantitative geometric-progression convergence theorems and explicit
threshold error estimates for consecutive Taylor Hadamard determinant ratios and logarithmic
derivative Taylor coefficient ratios approximating products of minimal-modulus roots of a complex
polynomial, using standard Lean axioms.

## Main declarations

In `Papers.arxiv_2303_13142`:

* **Subdominant Taylor ratio coefficients and sums**:
  `taylorSubdominantTerm`, `taylorSubdominantTerm_def`,
  `taylorSubdominantSumComplex`, `taylorSubdominantSumComplex_def`,
  `taylorSubdominantNormSum`, `taylorSubdominantNormSum_def`,
  `HasDistinctRootFactorization.taylorSubdominantNormSum_pos`,
  `taylorSubdominantSumComplex_one_eq`, `taylorSubdominantSumComplex_eq_of_im_eq_zero`.
* **Minimal-modulus root-product approximation (Theorem `\ref{t-2}`)**:
  `HasDistinctRootFactorization.taylorHadamardDet_ratio_sub_lt`,
  `HasDistinctRootFactorization.exists_pos_eventually_taylorHadamardDet_ratio_sub_lt`,
  `HasDistinctRootFactorization.hasRatioTendsto_taylorHadamardDet`,
  `exists_counterexample_theorem2_unnormed_constant`.
* **Minimal-modulus single-root approximation (Corollary `\ref{l-1}`)**:
  `HasDistinctRootFactorization.hasRatioTendsto_logDerivTaylorCoeff`,
  `HasDistinctRootFactorization.logDerivTaylorCoeff_ratio_sub_lt`.

## Source correspondence

From Chernyavskij–Lebedev–Trubnikov, *Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials*,
`arXiv:2303.13142v1` (`main.tex`):

* Theorem `\ref{t-2}` (`\eqref{e-7}`, `\eqref{e-7-}`, `\eqref{e-t2-*}` at `main.tex:348-374`):
  `taylorSubdominantTerm`, `taylorSubdominantSumComplex`, `taylorSubdominantNormSum`,
  `hasRatioTendsto_taylorHadamardDet`, `taylorHadamardDet_ratio_sub_lt`,
  `exists_pos_eventually_taylorHadamardDet_ratio_sub_lt`.
* Corollary `\ref{l-1}` (`\eqref{e-7''}`, `\eqref{e-7''-}` at `main.tex:490-515`):
  `hasRatioTendsto_logDerivTaylorCoeff`, `logDerivTaylorCoeff_ratio_sub_lt`.

## Formalization notes

* **Complex moduli on subdominant summands in `\eqref{e-t2-*}` (`arXiv:2303.13142v1`,
  `main.tex:365-373, 454-473`)**:
  For complex roots with `r ≥ 2`, the un-normed complex sum `∑ d_{j_1 \dots j_r}` can take a
  strictly negative real value (`-3 / 2` on `(X - 1)(X + 1)(X - 2i)`, witnessed by
  `exists_counterexample_theorem2_unnormed_constant`), making the un-normed threshold vacuous and
  the un-normed error bound constant negative. Summing the moduli `∑ ‖d_{j_1 \dots j_r}‖`
  (`taylorSubdominantNormSum`) yields the valid threshold and error estimate, and coincides with
  the un-normed sum whenever `r = 1` (`taylorSubdominantSumComplex_one_eq`) or all roots are real
  (`taylorSubdominantSumComplex_eq_of_im_eq_zero`).
-/

public section

namespace Papers.arxiv_2303_13142

open Filter Polynomial
open scoped Topology

/-! ### 1. Private combinatorial and counterexample helpers -/

private theorem hasDistinctRootFactorization_three_ex {P : ℂ[X]} {a : ℂ}
    {z : Fin 3 → ℂ} {m : Fin 3 → ℕ} (ha : a ≠ 0) (hinj : Function.Injective z)
    (hz0 : ∀ j, z j ≠ 0) (hm : ∀ j, 0 < m j)
    (hP : P = C a * ((X - C (z 0)) ^ m 0 * (X - C (z 1)) ^ m 1 * (X - C (z 2)) ^ m 2)) :
    HasDistinctRootFactorization P z m :=
  hasDistinctRootFactorization_of_eq_C_mul_prod ha hinj hz0 hm (by rw [hP, Fin.prod_univ_three])

private theorem ne_of_im_ne {u v : ℂ} (h : u.im ≠ v.im) : u ≠ v :=
  fun heq ↦ h (congrArg Complex.im heq)

private theorem injective_fin3_of_ne {z : Fin 3 → ℂ} (h01 : z 0 ≠ z 1) (h02 : z 0 ≠ z 2)
    (h12 : z 1 ≠ z 2) : Function.Injective z := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private theorem monotone_norm_fin3 {z : Fin 3 → ℂ} (h01 : ‖z 0‖ ≤ ‖z 1‖)
    (h12 : ‖z 1‖ ≤ ‖z 2‖) : Monotone fun j : Fin 3 ↦ ‖z j‖ := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private theorem orderEmb_norm_ratio_le_bottom {p r : ℕ} {z : Fin p → ℂ} (hr0 : 0 < r) (hr : r < p)
    (hz : ∀ j : Fin p, z j ≠ 0) (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (J : Fin r ↪o Fin p) (hJ : J ≠ Fin.castLEOrderEmb hr.le) :
    ‖(∏ i : Fin r, z (Fin.castLE hr.le i)) / ∏ i : Fin r, z (J i)‖ ≤
      ‖z ⟨r - 1, by omega⟩‖ / ‖z ⟨r, hr⟩‖ := by
  let _ : NeZero r := ⟨hr0.ne'⟩
  have hle_all : ∀ i : Fin r, (i : ℕ) ≤ (J i : ℕ) := fun i ↦ by
    have h := orderEmb_add_le J (a := (0 : Fin r)) (b := i) (Fin.zero_le i)
    have h0 : ((0 : Fin r) : ℕ) = 0 := by simp
    rw [h0, tsub_zero] at h
    exact le_trans (Nat.le_add_left _ _) h
  have hex : ∃ i : Fin r, (i : ℕ) < (J i : ℕ) := by
    by_contra hnone; push Not at hnone
    exact hJ (RelEmbedding.ext fun i ↦ Fin.ext (Nat.le_antisymm (hnone i) (hle_all i)))
  obtain ⟨i₀, hi₀_lt⟩ := hex
  let last : Fin r := ⟨r - 1, by omega⟩
  have hlast_le : r ≤ (J last : ℕ) := by
    have h := orderEmb_add_le J (a := i₀) (b := last)
      (Fin.le_iff_val_le_val.mpr (by dsimp [last]; have := i₀.isLt; omega))
    have hi₀_lt_r : (i₀ : ℕ) < r := i₀.isLt
    dsimp [last] at h ⊢; omega
  have hz_pos : ∀ j : Fin p, 0 < ‖z j‖ := fun j ↦ norm_pos_iff.mpr (hz j)
  have hprod_erase_le : ∏ i ∈ Finset.univ.erase last, ‖z (Fin.castLE hr.le i)‖ / ‖z (J i)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ ↦
      (div_le_one (hz_pos (J i))).mpr (hmono (Fin.le_iff_val_le_val.mpr (hle_all i)))
  rw [norm_div, norm_prod, norm_prod, ← Finset.prod_div_distrib,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  calc
    _ ≤ (‖z (Fin.castLE hr.le last)‖ / ‖z (J last)‖) * 1 :=
          mul_le_mul_of_nonneg_left hprod_erase_le (div_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖z ⟨r - 1, by omega⟩‖ / ‖z ⟨r, hr⟩‖ := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (hz_pos ⟨r, hr⟩)
            (hmono (Fin.le_iff_val_le_val.mpr hlast_le))

private theorem fin2_sum_filter_ne_pair (J₀ : Fin 2 ↪o Fin 3)
    (a₀ a₁ b₀ b₁ c₀ c₁ : Fin 3) (ha : a₀ < a₁) (hb : b₀ < b₁)
    (hJ₀ : J₀ 0 = c₀ ∧ J₀ 1 = c₁)
    (hac : (a₀, a₁) ≠ (c₀, c₁)) (hbc : (b₀, b₁) ≠ (c₀, c₁)) (hab : (a₀, a₁) ≠ (b₀, b₁))
    (hcov : ∀ x y : Fin 3, x < y → (x = a₀ ∧ y = a₁) ∨ (x = b₀ ∧ y = b₁) ∨ (x = c₀ ∧ y = c₁))
    [DecidablePred fun J : Fin 2 ↪o Fin 3 ↦ J ≠ J₀] (f : (Fin 2 ↪o Fin 3) → ℂ) :
    ∑ J : Fin 2 ↪o Fin 3 with J ≠ J₀, f J =
      f (OrderEmbedding.ofStrictMono ![a₀, a₁]
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)) +
        f (OrderEmbedding.ofStrictMono ![b₀, b₁]
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)) := by
  classical
  let J₁ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![a₀, a₁]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  let J₂ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![b₀, b₁]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  have hJ10 : J₁ ≠ J₀ := fun heq ↦ hac (Prod.ext
    ((congrArg (fun E : Fin 2 ↪o Fin 3 ↦ E 0) heq).trans hJ₀.1)
    ((congrArg (fun E : Fin 2 ↪o Fin 3 ↦ E 1) heq).trans hJ₀.2))
  have hJ20 : J₂ ≠ J₀ := fun heq ↦ hbc (Prod.ext
    ((congrArg (fun E : Fin 2 ↪o Fin 3 ↦ E 0) heq).trans hJ₀.1)
    ((congrArg (fun E : Fin 2 ↪o Fin 3 ↦ E 1) heq).trans hJ₀.2))
  have hJ12 : J₁ ≠ J₂ := fun heq ↦ hab (Prod.ext
    (congrArg (fun E : Fin 2 ↪o Fin 3 ↦ E 0) heq)
    (congrArg (fun E : Fin 2 ↪o Fin 3 ↦ E 1) heq))
  have hsub : (Finset.univ : Finset (Fin 2 ↪o Fin 3)).filter (· ≠ J₀) = {J₁, J₂} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hJ
      rcases hcov (J 0) (J 1) (J.strictMono (by decide : (0 : Fin 2) < 1)) with h1 | h2 | h3
      · exact Or.inl (RelEmbedding.ext fun i ↦ by fin_cases i <;> [exact h1.1; exact h1.2])
      · exact Or.inr (RelEmbedding.ext fun i ↦ by fin_cases i <;> [exact h2.1; exact h2.2])
      · exact absurd (RelEmbedding.ext fun i ↦ by
          fin_cases i <;> [exact h3.1.trans hJ₀.1.symm; exact h3.2.trans hJ₀.2.symm]) hJ
    · rintro (rfl | rfl) <;> assumption
  rw [hsub, Finset.sum_pair hJ12]

private theorem neg_three_halves_bound {D_complex L : ℂ} {q ε : ℝ} {c : ℕ}
    (hD : D_complex = (-3 / 2 : ℂ)) (hL : ‖L‖ = 1) (hq_pos : 0 < q)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (s : ℕ) :
    q ^ s * D_complex.re < ε ∧ (‖L‖ * 2 * D_complex.re * (1 + 2 * ε)) * q ^ c < 0 := by
  have hD_re : D_complex.re = -3 / 2 := by rw [hD]; norm_num
  rw [hD_re, hL]
  refine ⟨lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg hq_pos.le _) (by norm_num)) hε.1, ?_⟩
  have hpos1 : 0 < 1 + 2 * ε := by linarith [hε.1]
  have hpos_pow : 0 < q ^ c := pow_pos hq_pos _
  nlinarith

/-! ### 2. Minimal-modulus root-product approximation via Taylor Hadamard ratios -/

/-- The subdominant ratio coefficient `d_J` comparing an increasing `r`-tuple `J : Fin r ↪o Fin p`
against the bottom `r`-tuple `Fin.castLEOrderEmb hr` in the Taylor Hadamard ratio expansion. -/
noncomputable def taylorSubdominantTerm {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (hr : r ≤ p)
    (J : Fin r ↪o Fin p) : ℂ :=
  ((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (Fin.castLE hr i) : ℂ))) *
    (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ Fin.castLEOrderEmb hr)) ^ 2

/-- Definitional equation for `taylorSubdominantTerm`. -/
theorem taylorSubdominantTerm_def {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (hr : r ≤ p)
    (J : Fin r ↪o Fin p) :
    taylorSubdominantTerm z m hr J =
      ((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (Fin.castLE hr i) : ℂ))) *
        (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ Fin.castLEOrderEmb hr)) ^ 2 := by rfl

/-- The un-normed complex sum `D = ∑ J ≠ castLE, d_J` of subdominant Taylor coefficients. -/
noncomputable def taylorSubdominantSumComplex {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) : ℂ := by
  classical
  exact ∑ J : Fin r ↪o Fin p with J ≠ Fin.castLEOrderEmb hr, taylorSubdominantTerm z m hr J

/-- Definitional equation for `taylorSubdominantSumComplex`. -/
theorem taylorSubdominantSumComplex_def {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) [DecidablePred fun J : Fin r ↪o Fin p ↦ J ≠ Fin.castLEOrderEmb hr] :
    taylorSubdominantSumComplex z m hr =
      ∑ J : Fin r ↪o Fin p with J ≠ Fin.castLEOrderEmb hr,
        taylorSubdominantTerm z m hr J := by
  rw [taylorSubdominantSumComplex]; congr

/-- The modulus-summed subdominant constant `∑ J ≠ castLE, ‖d_J‖` governing the Taylor Hadamard
ratio error bound. -/
noncomputable def taylorSubdominantNormSum {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) : ℝ := by
  classical
  exact ∑ J : Fin r ↪o Fin p with J ≠ Fin.castLEOrderEmb hr, ‖taylorSubdominantTerm z m hr J‖

/-- Definitional equation for `taylorSubdominantNormSum`. -/
theorem taylorSubdominantNormSum_def {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (hr : r ≤ p)
    [DecidablePred fun J : Fin r ↪o Fin p ↦ J ≠ Fin.castLEOrderEmb hr] :
    taylorSubdominantNormSum z m hr =
      ∑ J : Fin r ↪o Fin p with J ≠ Fin.castLEOrderEmb hr,
        ‖taylorSubdominantTerm z m hr J‖ := by
  rw [taylorSubdominantNormSum]; congr

/-- Positivity of `taylorSubdominantNormSum z m hr.le` whenever `0 < r < p` and `z, m` come from
a distinct nonzero root factorization. -/
theorem HasDistinctRootFactorization.taylorSubdominantNormSum_pos {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    {r : ℕ} (hr0 : 0 < r) (hr : r < p) :
    0 < taylorSubdominantNormSum z m hr.le := by
  classical
  let f : Fin r → Fin p := fun i ↦ if (i : ℕ) + 1 = r then ⟨r, hr⟩ else ⟨(i : ℕ), by omega⟩
  have hf : StrictMono f := fun a b hab ↦ by
    dsimp [f]; change (a : ℕ) < (b : ℕ) at hab
    have := a.isLt; have := b.isLt; split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
  let J₁ : Fin r ↪o Fin p := OrderEmbedding.ofStrictMono f hf
  have hJ₁_ne : J₁ ≠ Fin.castLEOrderEmb hr.le := fun heq ↦ by
    have := congrArg (fun E : Fin r ↪o Fin p ↦ (E ⟨r - 1, by omega⟩ : ℕ)) heq
    have hL : (J₁ ⟨r - 1, by omega⟩ : ℕ) = r := by simp [J₁, f, Nat.sub_add_cancel hr0]
    have hR : (Fin.castLEOrderEmb hr.le ⟨r - 1, by omega⟩ : ℕ) = r - 1 := rfl
    omega
  rw [taylorSubdominantNormSum_def]
  exact Finset.sum_pos' (fun _ _ ↦ norm_nonneg _)
    ⟨J₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₁_ne⟩,
      subdominantTerm_norm_pos_of_ne h (Fin.castLEOrderEmb hr.le) J₁⟩

/-- For `r = 1`, `taylorSubdominantSumComplex` is a positive real sum equal to
`(taylorSubdominantNormSum z m hr : ℂ)` and to `∑ j ≠ 0, m_j / m_0`. -/
theorem taylorSubdominantSumComplex_one_eq {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : 1 ≤ p) :
    taylorSubdominantSumComplex z m hr = (taylorSubdominantNormSum z m hr : ℂ) ∧
      taylorSubdominantNormSum z m hr =
        ∑ j ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hr⟩, (m j : ℝ) / (m ⟨0, hr⟩ : ℝ) := by
  classical
  have h := subdominantSum_one_eq_erase z m (Fin.castLEOrderEmb hr)
  have h0 : Fin.castLE hr 0 = ⟨0, hr⟩ := rfl
  simp only [Fin.castLEOrderEmb_apply] at h
  refine ⟨?_, ?_⟩
  · rw [taylorSubdominantSumComplex_def, taylorSubdominantNormSum_def]
    push_cast
    simpa only [taylorSubdominantTerm_def] using h.1
  · rw [taylorSubdominantNormSum_def]
    simpa only [taylorSubdominantTerm_def, h0] using h.2

/-- When all roots `z j` are real (`(z j).im = 0`), `taylorSubdominantSumComplex` equals
`(taylorSubdominantNormSum z m hr : ℂ)`. -/
theorem taylorSubdominantSumComplex_eq_of_im_eq_zero {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) (hz : ∀ j : Fin p, (z j).im = 0) :
    taylorSubdominantSumComplex z m hr = (taylorSubdominantNormSum z m hr : ℂ) := by
  classical
  rw [taylorSubdominantSumComplex_def, taylorSubdominantNormSum_def]
  push_cast
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [taylorSubdominantTerm_def]
  exact subdominantTerm_eq_norm_of_im_eq_zero z m hz (Fin.castLEOrderEmb hr) J

private theorem taylorHadamardDet_eq_dominant_mul {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    {r : ℕ} (hr : r ≤ p) (k : ℕ)
    [DecidablePred fun J : Fin r ↪o Fin p ↦ J ≠ Fin.castLEOrderEmb hr] :
    taylorHadamardDet P k r =
      ((-1 : ℂ) ^ r *
          ((∏ i : Fin r, (m (Fin.castLE hr i) : ℂ)) /
            (∏ i : Fin r, z (Fin.castLE hr i)) ^ (k + 2 * r - 1)) *
          vandermondeDet (z ∘ Fin.castLEOrderEmb hr) ^ 2) *
        (1 + ∑ J : Fin r ↪o Fin p with J ≠ Fin.castLEOrderEmb hr,
          taylorSubdominantTerm z m hr J *
            ((∏ i : Fin r, z (Fin.castLE hr i)) / ∏ i : Fin r, z (J i)) ^ (k + 2 * r - 1)) := by
  classical
  let J₀ : Fin r ↪o Fin p := Fin.castLEOrderEmb hr
  have hM₀ : (∏ i : Fin r, (m (J₀ i) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos (J₀ i)).ne'
  have hV₀ : vandermondeDet (z ∘ J₀) ≠ 0 :=
    vandermondeDet_ne_zero_iff.mpr (h.injective.comp J₀.injective)
  have hZ₀ : (∏ i : Fin r, z (J₀ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero (J₀ i)
  rw [h.taylorHadamardDet_eq_sum k r, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ J₀),
    mul_add, mul_add]
  congr 1
  · rw [← mul_assoc]; exact (mul_one _).symm
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr
      (by ext J; simp [Finset.mem_erase, Finset.mem_filter, and_comm]; rfl) fun J _ ↦ ?_
    have hZJ : (∏ i : Fin r, z (J i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero (J i)
    rw [taylorSubdominantTerm_def, div_pow, div_pow]
    change (-1 : ℂ) ^ r * ((∏ i : Fin r, (m (J i) : ℂ)) /
        (∏ i : Fin r, z (J i)) ^ (k + 2 * r - 1) * vandermondeDet (z ∘ J) ^ 2) =
      ((-1 : ℂ) ^ r * ((∏ i : Fin r, (m (J₀ i) : ℂ)) /
          (∏ i : Fin r, z (J₀ i)) ^ (k + 2 * r - 1)) * vandermondeDet (z ∘ J₀) ^ 2) *
      (((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (J₀ i) : ℂ))) *
        (vandermondeDet (z ∘ J) ^ 2 / vandermondeDet (z ∘ J₀) ^ 2) *
        ((∏ i : Fin r, z (J₀ i)) ^ (k + 2 * r - 1) / (∏ i : Fin r, z (J i)) ^ (k + 2 * r - 1)))
    field_simp [hM₀, hV₀, hZ₀, hZJ]

/-- Quantitative explicit-threshold error estimate for the Taylor Hadamard ratio
`taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r` approximating the product of the `r`
smallest-modulus roots. -/
theorem HasDistinctRootFactorization.taylorHadamardDet_ratio_sub_lt {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    {r : ℕ} (hr0 : 0 < r) (hr : r < p) (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (hgap : ‖z ⟨r - 1, by omega⟩‖ < ‖z ⟨r, hr⟩‖) (k : ℕ) {ε : ℝ}
    (hthresh : (‖z ⟨r - 1, by omega⟩‖ / ‖z ⟨r, hr⟩‖) ^ (k + 2 * r) *
        taylorSubdominantNormSum z m hr.le < ε)
    (hε : ε < 1 / 2) :
    taylorHadamardDet P (k + 1) r ≠ 0 ∧
      ‖taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r -
          ∏ i : Fin r, z (Fin.castLE hr.le i)‖ <
        (‖∏ i : Fin r, z (Fin.castLE hr.le i)‖ * 2 * taylorSubdominantNormSum z m hr.le *
            (1 + 2 * ε)) *
          (‖z ⟨r - 1, by omega⟩‖ / ‖z ⟨r, hr⟩‖) ^ (k + 2 * r - 1) := by
  classical
  let J₀ : Fin r ↪o Fin p := Fin.castLEOrderEmb hr.le
  let S : Finset (Fin r ↪o Fin p) := Finset.univ.filter (· ≠ J₀)
  let d := taylorSubdominantTerm z m hr.le
  let ρ : (Fin r ↪o Fin p) → ℂ := fun J ↦ (∏ i : Fin r, z (J₀ i)) / ∏ i : Fin r, z (J i)
  let L : ℂ := ∏ i : Fin r, z (Fin.castLE hr.le i)
  let M : ℕ := k + 2 * r - 1
  let A : ℂ := (-1 : ℂ) ^ r * ((∏ i : Fin r, (m (Fin.castLE hr.le i) : ℂ)) / L ^ M) *
    vandermondeDet (z ∘ J₀) ^ 2
  let B : ℂ := (-1 : ℂ) ^ r * ((∏ i : Fin r, (m (Fin.castLE hr.le i) : ℂ)) / L ^ (M + 1)) *
    vandermondeDet (z ∘ J₀) ^ 2
  have hu : taylorHadamardDet P k r = A * (1 + ∑ s ∈ S, d s * ρ s ^ M) :=
    taylorHadamardDet_eq_dominant_mul h hr.le k
  have hv : taylorHadamardDet P (k + 1) r = B * (1 + ∑ s ∈ S, d s * ρ s ^ (M + 1)) := by
    have hv' := taylorHadamardDet_eq_dominant_mul h hr.le (k + 1)
    rwa [show k + 1 + 2 * r - 1 = M + 1 by omega] at hv'
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero _
  have hM₀ : (∏ i : Fin r, (m (Fin.castLE hr.le i) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos _).ne'
  have hV₀ : vandermondeDet (z ∘ J₀) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (vandermondeDet_ne_zero_iff.mpr (h.injective.comp J₀.injective))
  have hB : B ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero hM₀ (pow_ne_zero _ hL))) hV₀
  have hAB : A / B = L := by
    rw [div_eq_iff hB]; dsimp only [A, B]; rw [pow_succ]
    field_simp [pow_ne_zero M hL, hL]; ring
  exact perturbed_ratio_sub_lt S d ρ hB hL hAB hu hv (Or.inl ⟨rfl, rfl⟩)
    (div_pos (h.norm_root_pos _) (h.norm_root_pos _))
    ((div_lt_one (h.norm_root_pos _)).mpr hgap)
    (fun J hJ ↦ orderEmb_norm_ratio_le_bottom hr0 hr h.root_ne_zero hmono J
      (Finset.mem_filter.mp hJ).2)
    (by simpa [S, d, taylorSubdominantNormSum_def] using h.taylorSubdominantNormSum_pos hr0 hr)
    (by simpa [M, S, d, taylorSubdominantNormSum_def, show M + 1 = k + 2 * r by omega] using
      hthresh) hε

/-- Geometric-progression convergence rate for the Taylor Hadamard ratio
`taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r` when `0 < r < p` and
`‖z (r - 1)‖ < ‖z r‖`. -/
theorem HasDistinctRootFactorization.exists_pos_eventually_taylorHadamardDet_ratio_sub_lt
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖) (hgap : ‖z ⟨r - 1, by omega⟩‖ < ‖z ⟨r, hr⟩‖) :
    let q : ℝ := ‖z ⟨r - 1, by omega⟩‖ / ‖z ⟨r, hr⟩‖
    0 < q ∧ q < 1 ∧ ∃ C > 0, ∀ᶠ k in atTop,
      taylorHadamardDet P (k + 1) r ≠ 0 ∧
        ‖taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r -
            ∏ i : Fin r, z (Fin.castLE hr.le i)‖ <
          C * q ^ (k + 2 * r - 1) := by
  let q : ℝ := ‖z ⟨r - 1, by omega⟩‖ / ‖z ⟨r, hr⟩‖
  have hq0 : 0 < q := div_pos (h.norm_root_pos _) (h.norm_root_pos _)
  have hq1 : q < 1 := (div_lt_one (h.norm_root_pos _)).mpr hgap
  have hmain := eventually_and_hasRatioTendsto_of_threshold
    (u := fun k ↦ taylorHadamardDet P k r) (v := fun k ↦ taylorHadamardDet P (k + 1) r)
    (L := ∏ i : Fin r, z (Fin.castLE hr.le i)) (q := q) (D := taylorSubdominantNormSum z m hr.le)
    (2 * r) (2 * r - 1) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero _) hq0 hq1
    (h.taylorSubdominantNormSum_pos hr0 hr) (fun k ε hk hε ↦ by
      simpa only [show k + 2 * r - 1 = k + (2 * r - 1) by omega] using
        h.taylorHadamardDet_ratio_sub_lt hr0 hr hmono hgap k hk hε)
  rcases hmain.1 with ⟨C, hC_pos, hev⟩
  refine ⟨hq0, hq1, C, hC_pos, hev.mono fun k hk ↦ ?_⟩
  rwa [show k + (2 * r - 1) = k + 2 * r - 1 by omega] at hk

/-- Guarded ratio convergence of `taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r` to the
product `∏ i : Fin r, z (Fin.castLE hr.le i)` of the `r` smallest-modulus roots. -/
theorem HasDistinctRootFactorization.hasRatioTendsto_taylorHadamardDet
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖) (hgap : ‖z ⟨r - 1, by omega⟩‖ < ‖z ⟨r, hr⟩‖) :
    HasRatioTendsto (fun k ↦ taylorHadamardDet P k r)
      (fun k ↦ taylorHadamardDet P (k + 1) r) (∏ i : Fin r, z (Fin.castLE hr.le i)) := by
  exact (eventually_and_hasRatioTendsto_of_threshold (2 * r) (2 * r - 1)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero _)
    (div_pos (h.norm_root_pos _) (h.norm_root_pos _))
    ((div_lt_one (h.norm_root_pos _)).mpr hgap)
    (h.taylorSubdominantNormSum_pos hr0 hr) fun k ε hk hε ↦ by
      simpa only [show k + 2 * r - 1 = k + (2 * r - 1) by omega] using
        h.taylorHadamardDet_ratio_sub_lt hr0 hr hmono hgap k hk hε).2

/-- Counterexample showing that for complex roots at `r = 2`, the un-normed sum
`taylorSubdominantSumComplex` can be strictly negative (`-3 / 2` on `(X - 1)(X + 1)(X - 2i)`),
making the un-normed threshold vacuous and the un-normed bound constant strictly negative for all
`k : ℕ`. -/
theorem exists_counterexample_theorem2_unnormed_constant :
    ∃ (P : ℂ[X]) (z : Fin 3 → ℂ) (m : Fin 3 → ℕ),
      HasDistinctRootFactorization P z m ∧
      Monotone (fun j ↦ ‖z j‖) ∧
      ‖z ⟨1, by decide⟩‖ < ‖z ⟨2, by decide⟩‖ ∧
      taylorSubdominantSumComplex z m (by decide : 2 ≤ 3) = (-3 / 2 : ℂ) ∧
      ∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) → ∀ k : ℕ,
        (‖z ⟨1, by decide⟩‖ / ‖z ⟨2, by decide⟩‖) ^ (k + 2 * 2) *
            (taylorSubdominantSumComplex z m (by decide : 2 ≤ 3)).re < ε ∧
          (‖z 0 * z 1‖ * 2 *
              (taylorSubdominantSumComplex z m (by decide : 2 ≤ 3)).re * (1 + 2 * ε)) *
            (‖z ⟨1, by decide⟩‖ / ‖z ⟨2, by decide⟩‖) ^ (k + 2 * 2 - 1) < 0 := by
  classical
  let P : ℂ[X] := (X - 1) * (X + 1) * (X - C (2 * Complex.I))
  let z : Fin 3 → ℂ := ![1, -1, 2 * Complex.I]
  let m : Fin 3 → ℕ := ![1, 1, 1]
  have hfac : HasDistinctRootFactorization P z m :=
    hasDistinctRootFactorization_three_ex (a := 1) one_ne_zero
      (injective_fin3_of_ne (by norm_num [z])
        (ne_of_im_ne (by norm_num [z])) (ne_of_im_ne (by norm_num [z])))
      (fun j ↦ by fin_cases j <;> simp [z, Complex.ext_iff])
      (fun j ↦ by fin_cases j <;> decide) (by simp [P, z, m, sub_neg_eq_add])
  have hn : ‖z 0‖ = 1 ∧ ‖z 1‖ = 1 ∧ ‖z 2‖ = 2 := by simp [z, Complex.norm_I]
  have hmono : Monotone fun j ↦ ‖z j‖ :=
    monotone_norm_fin3 (by rw [hn.1, hn.2.1]) (by rw [hn.2.1, hn.2.2]; norm_num)
  have hgap : ‖z ⟨1, by decide⟩‖ < ‖z ⟨2, by decide⟩‖ := by
    change ‖z 1‖ < ‖z 2‖; rw [hn.2.1, hn.2.2]; norm_num
  have hD : taylorSubdominantSumComplex z m (by decide : 2 ≤ 3) = (-3 / 2 : ℂ) := by
    rw [taylorSubdominantSumComplex_def,
      fin2_sum_filter_ne_pair (Fin.castLEOrderEmb (by decide : 2 ≤ 3)) 0 2 1 2 0 1
        (by decide) (by decide) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
        (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all)]
    simp only [taylorSubdominantTerm_def, Fin.prod_univ_two, vandermondeDet_two,
      Function.comp_apply]
    change (↑(m 0) * ↑(m 2) / (↑(m 0) * ↑(m 1))) * ((z 2 - z 0) / (z 1 - z 0)) ^ 2 +
        (↑(m 1) * ↑(m 2) / (↑(m 0) * ↑(m 1))) * ((z 2 - z 1) / (z 1 - z 0)) ^ 2 = -3 / 2
    simp [z, m]; ring_nf; rw [Complex.I_sq]; norm_num
  refine ⟨P, z, m, hfac, hmono, hgap, hD, fun ε hε k ↦
    neg_three_halves_bound hD (by simp [z])
      (by change 0 < ‖z 1‖ / ‖z 2‖; rw [hn.2.1, hn.2.2]; norm_num) hε (k + 2 * 2)⟩

/-! ### 3. Minimal-modulus single-root approximation via Taylor coefficients -/

/-- Guarded ratio convergence of `logDerivTaylorCoeff P k / logDerivTaylorCoeff P (k + 1)` to the
unique minimal-modulus root `z 0` when `2 ≤ p` and `‖z 0‖ < ‖z 1‖`. -/
theorem HasDistinctRootFactorization.hasRatioTendsto_logDerivTaylorCoeff
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (hp : 2 ≤ p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖) (hgap : ‖z ⟨0, by omega⟩‖ < ‖z ⟨1, by omega⟩‖) :
    HasRatioTendsto (logDerivTaylorCoeff P) (fun k ↦ logDerivTaylorCoeff P (k + 1))
      (z ⟨0, by omega⟩) := by
  have h1 := h.hasRatioTendsto_taylorHadamardDet (r := 1) one_pos hp hmono hgap
  have hcast : Fin.castLE (by omega : 1 ≤ p) 0 = ⟨0, by omega⟩ := rfl
  simpa only [taylorHadamardDet_one, Fin.prod_univ_one, hcast] using h1

/-- Explicit threshold error estimate for `logDerivTaylorCoeff P k / logDerivTaylorCoeff P (k + 1)`
approximating the minimal-modulus root `z 0` with constant `‖z 0‖ * 4 * (P.natDegree - 1)`. -/
theorem HasDistinctRootFactorization.logDerivTaylorCoeff_ratio_sub_lt
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (hp : 2 ≤ p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖) (hgap : ‖z ⟨0, by omega⟩‖ < ‖z ⟨1, by omega⟩‖)
    (k : ℕ)
    (hthresh : (‖z ⟨0, by omega⟩‖ / ‖z ⟨1, by omega⟩‖) ^ (k + 2) * ((P.natDegree : ℝ) - 1) <
      1 / 2) :
    logDerivTaylorCoeff P (k + 1) ≠ 0 ∧
      ‖logDerivTaylorCoeff P k / logDerivTaylorCoeff P (k + 1) - z ⟨0, by omega⟩‖ <
        (‖z ⟨0, by omega⟩‖ * 4 * ((P.natDegree : ℝ) - 1)) *
          (‖z ⟨0, by omega⟩‖ / ‖z ⟨1, by omega⟩‖) ^ (k + 1) := by
  set q : ℝ := ‖z ⟨0, by omega⟩‖ / ‖z ⟨1, by omega⟩‖
  have hq0 : 0 ≤ q := (div_pos (h.norm_root_pos _) (h.norm_root_pos _)).le
  have hD_le : taylorSubdominantNormSum z m (by omega : 1 ≤ p) ≤ (P.natDegree : ℝ) - 1 := by
    rw [(taylorSubdominantSumComplex_one_eq z m (by omega : 1 ≤ p)).2]
    exact sum_erase_mult_div_le_natDegree_sub_one h ⟨0, by omega⟩
  have hcast : Fin.castLE (by omega : 1 ≤ p) 0 = ⟨0, by omega⟩ := rfl
  refine singleRoot_ratio_sub_lt (u := fun j ↦ logDerivTaylorCoeff P (j - 1))
    (v := logDerivTaylorCoeff P) (L := z ⟨0, by omega⟩) (s := k + 2) (c := k + 1)
    hq0 (h.taylorSubdominantNormSum_pos one_pos hp).le hD_le hthresh fun ε hε_thresh hε_lt ↦ ?_
  have hthm := h.taylorHadamardDet_ratio_sub_lt (r := 1) one_pos hp hmono hgap k
    (by simpa only [show k + 2 * 1 = k + 2 by omega] using hε_thresh) hε_lt
  simpa only [taylorHadamardDet_one, Fin.prod_univ_one, hcast, Nat.add_sub_cancel,
    show k + 2 * 1 - 1 = k + 1 by omega] using hthm

end Papers.arxiv_2303_13142
