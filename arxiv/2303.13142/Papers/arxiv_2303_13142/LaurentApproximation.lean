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
public import Papers.arxiv_2303_13142.TaylorApproximation

/-!
# Maximal-Modulus Polynomial Root Approximation via Laurent Hadamard Ratios

This module formalizes the quantitative geometric-progression convergence theorems and explicit
threshold error estimates for consecutive Laurent Hadamard determinant ratios and logarithmic
derivative Laurent coefficient ratios approximating products of maximal-modulus roots of a complex
polynomial, together with a joint intended-domain witness covering both Taylor and Laurent
approximation theorems, using standard Lean axioms.

## Main declarations

In `Papers.arxiv_2303_13142`:

* **Top-order embedding and subdominant Laurent ratio coefficients and sums**:
  `topOrderEmb`, `topOrderEmb_def`, `topOrderEmb_apply`,
  `laurentSubdominantTerm`, `laurentSubdominantTerm_def`,
  `laurentSubdominantTerm_eq_comp_revPerm`,
  `laurentSubdominantSumComplex`, `laurentSubdominantSumComplex_def`,
  `laurentSubdominantNormSum`, `laurentSubdominantNormSum_def`,
  `HasDistinctRootFactorization.laurentSubdominantNormSum_pos`,
  `laurentSubdominantSumComplex_one_eq`, `laurentSubdominantSumComplex_eq_of_im_eq_zero`.
* **Maximal-modulus root-product approximation (Theorem `\ref{t-2'}`)**:
  `HasDistinctRootFactorization.laurentHadamardDet_ratio_sub_lt`,
  `HasDistinctRootFactorization.exists_pos_eventually_laurentHadamardDet_ratio_sub_lt`,
  `HasDistinctRootFactorization.hasRatioTendsto_laurentHadamardDet`,
  `exists_counterexample_theorem5_unnormed_constant`.
* **Maximal-modulus single-root approximation (Corollary following Theorem `\ref{t-2'}`)**:
  `HasDistinctRootFactorization.hasRatioTendsto_logDerivLaurentCoeff`,
  `HasDistinctRootFactorization.logDerivLaurentCoeff_ratio_sub_lt`.
* **Joint intended-domain witness**:
  `exists_joint_rootApproximation_witness`.

## Source correspondence

From Chernyavskij–Lebedev–Trubnikov, *Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials*,
`arXiv:2303.13142v1` (`main.tex`):

* Theorem `\ref{t-2'}` (`\eqref{e-7'}`, `\eqref{e-7'-}`, `\eqref{e-t2-**}` at
  `main.tex:697-724`): `topOrderEmb`, `laurentSubdominantTerm`, `laurentSubdominantSumComplex`,
  `laurentSubdominantNormSum`, `hasRatioTendsto_laurentHadamardDet`,
  `laurentHadamardDet_ratio_sub_lt`,
  `exists_pos_eventually_laurentHadamardDet_ratio_sub_lt`.
* Corollary following Theorem `\ref{t-2'}` (`\eqref{e-7'''}`, `\eqref{e-7''-}` at
  `main.tex:820-843`): `hasRatioTendsto_logDerivLaurentCoeff`,
  `logDerivLaurentCoeff_ratio_sub_lt`.

## Formalization notes

* **Complex moduli on subdominant summands in `\eqref{e-t2-**}` (`arXiv:2303.13142v1`,
  `main.tex:714-723, 795-812`)**:
  For complex roots with `r ≥ 2`, the un-normed complex sum `∑ d_{j_1 \dots j_r}`
  (`laurentSubdominantSumComplex`) can take a strictly negative real value (`-3 / 2` on
  `(X + 1)(X - (1 + i))(X - (1 - i))`, witnessed by
  `exists_counterexample_theorem5_unnormed_constant`), making the un-normed threshold vacuous and
  the un-normed error bound constant negative. Summing the moduli `∑ ‖d_{j_1 \dots j_r}‖`
  (`laurentSubdominantNormSum`) yields the valid threshold and error estimate, and coincides with
  the un-normed sum whenever `r = 1` (`laurentSubdominantSumComplex_one_eq`) or all roots are real
  (`laurentSubdominantSumComplex_eq_of_im_eq_zero`).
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

private theorem orderEmb_norm_ratio_le_top {p r : ℕ} {z : Fin p → ℂ} (hr0 : 0 < r) (hr : r < p)
    (hz : ∀ j : Fin p, z j ≠ 0) (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (J : Fin r ↪o Fin p) (hJ : J ≠ OrderEmbedding.ofStrictMono
      (fun i : Fin r ↦ ⟨p - r + (i : ℕ), by omega⟩)
      (fun _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab (p - r)))) :
    ‖(∏ i : Fin r, z (J i)) / ∏ i : Fin r, z ⟨p - r + (i : ℕ), by omega⟩‖ ≤
      ‖z ⟨p - r - 1, by omega⟩‖ / ‖z ⟨p - r, by omega⟩‖ := by
  let _ : NeZero r := ⟨hr0.ne'⟩
  let last : Fin r := ⟨r - 1, by omega⟩
  have hle_all : ∀ i : Fin r, (J i : ℕ) ≤ p - r + (i : ℕ) := fun i ↦ by
    have h1 := orderEmb_add_le J (a := i) (b := last)
      (Fin.le_iff_val_le_val.mpr (by dsimp [last]; have := i.isLt; omega))
    have h2 : (J last : ℕ) < p := (J last).isLt
    dsimp [last] at h1; omega
  have hex : ∃ i : Fin r, (J i : ℕ) < p - r + (i : ℕ) := by
    by_contra hnone; push Not at hnone
    exact hJ (RelEmbedding.ext fun i ↦ Fin.ext (Nat.le_antisymm (hle_all i) (hnone i)))
  obtain ⟨i₀, hi₀_lt⟩ := hex
  let first : Fin r := (0 : Fin r)
  have hfirst_le : (J first : ℕ) ≤ p - r - 1 := by
    have h1 := orderEmb_add_le J (a := first) (b := i₀) (Fin.zero_le i₀)
    have h0 : (first : ℕ) = 0 := by simp [first]
    rw [h0, tsub_zero] at h1; omega
  have hz_pos : ∀ j : Fin p, 0 < ‖z j‖ := fun j ↦ norm_pos_iff.mpr (hz j)
  have hprod_erase_le :
      ∏ i ∈ Finset.univ.erase first, ‖z (J i)‖ / ‖z ⟨p - r + (i : ℕ), by omega⟩‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ ↦
      (div_le_one (hz_pos _)).mpr (hmono (Fin.le_iff_val_le_val.mpr (hle_all i)))
  rw [norm_div, norm_prod, norm_prod, ← Finset.prod_div_distrib,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ first)]
  calc
    _ ≤ (‖z (J first)‖ / ‖z ⟨p - r + (first : ℕ), by omega⟩‖) * 1 :=
          mul_le_mul_of_nonneg_left hprod_erase_le (div_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖z ⟨p - r - 1, by omega⟩‖ / ‖z ⟨p - r, by omega⟩‖ := by
          have hden_eq : (⟨p - r + (first : ℕ), by omega⟩ : Fin p) = ⟨p - r, by omega⟩ := by
            ext; simp [first]
          rw [mul_one, hden_eq]
          exact div_le_div_of_nonneg_right (hmono (Fin.le_iff_val_le_val.mpr hfirst_le))
            (hz_pos ⟨p - r, by omega⟩).le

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
    (hD : D_complex = (-3 / 2 : ℂ)) (hL : ‖L‖ = 1 ∨ ‖L‖ = 2)
    (hq_pos : 0 < q) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (s : ℕ) :
    q ^ s * D_complex.re < ε ∧ (‖L‖ * 2 * D_complex.re * (1 + 2 * ε)) * q ^ c < 0 := by
  have hD_re : D_complex.re = -3 / 2 := by rw [hD]; norm_num
  rw [hD_re]
  refine ⟨lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg hq_pos.le _) (by norm_num)) hε.1, ?_⟩
  have hpos1 : 0 < 1 + 2 * ε := by linarith [hε.1]
  have hpos_pow : 0 < q ^ c := pow_pos hq_pos _
  rcases hL with hL1 | hL2 <;> [rw [hL1]; rw [hL2]] <;> nlinarith

/-! ### 2. Maximal-modulus root-product approximation via Laurent Hadamard ratios -/

/-- Order embedding `Fin r ↪o Fin p` (`r ≤ p`) selecting the top `r` indices
`i ↦ ⟨p - r + i, _⟩`. -/
def topOrderEmb (p r : ℕ) (hr : r ≤ p) : Fin r ↪o Fin p :=
  OrderEmbedding.ofStrictMono (fun i : Fin r ↦ ⟨p - r + (i : ℕ), by omega⟩)
    (fun _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab (p - r)))

/-- Definitional equation for `topOrderEmb`. -/
theorem topOrderEmb_def (p r : ℕ) (hr : r ≤ p) :
    topOrderEmb p r hr =
      OrderEmbedding.ofStrictMono (fun i : Fin r ↦ ⟨p - r + (i : ℕ), by omega⟩)
        (fun _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab (p - r))) := by rfl

/-- Pointwise evaluation of `topOrderEmb`. -/
@[simp, grind =]
theorem topOrderEmb_apply (p r : ℕ) (hr : r ≤ p) (i : Fin r) :
    topOrderEmb p r hr i = ⟨p - r + (i : ℕ), by omega⟩ := by rfl

/-- The subdominant ratio coefficient comparing an increasing `r`-tuple `J : Fin r ↪o Fin p`
against the top `r`-tuple `topOrderEmb p r hr` in the Laurent Hadamard ratio expansion. -/
noncomputable def laurentSubdominantTerm {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (hr : r ≤ p)
    (J : Fin r ↪o Fin p) : ℂ :=
  ((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (topOrderEmb p r hr i) : ℂ))) *
    (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ topOrderEmb p r hr)) ^ 2

/-- Definitional equation for `laurentSubdominantTerm`. -/
theorem laurentSubdominantTerm_def {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (hr : r ≤ p)
    (J : Fin r ↪o Fin p) :
    laurentSubdominantTerm z m hr J =
      ((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (topOrderEmb p r hr i) : ℂ))) *
        (vandermondeDet (z ∘ J) / vandermondeDet (z ∘ topOrderEmb p r hr)) ^ 2 := by rfl

/-- Reversing the node tuple order in both `J` and `topOrderEmb p r hr` (matching the decreasing
indexing `j_1 > ⋯ > j_r` and `p, p - 1, …, p - r + 1` in the source formula) leaves
`laurentSubdominantTerm` invariant. -/
theorem laurentSubdominantTerm_eq_comp_revPerm {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) (J : Fin r ↪o Fin p) :
    laurentSubdominantTerm z m hr J =
      ((∏ i : Fin r, (m (J (Fin.revPerm i)) : ℂ)) /
          (∏ i : Fin r, (m (topOrderEmb p r hr (Fin.revPerm i)) : ℂ))) *
        (vandermondeDet (z ∘ J ∘ Fin.revPerm) /
          vandermondeDet (z ∘ topOrderEmb p r hr ∘ Fin.revPerm)) ^ 2 := by
  rw [laurentSubdominantTerm_def]
  have hprod₁ : (∏ i : Fin r, (m (J (Fin.revPerm i)) : ℂ)) = ∏ i : Fin r, (m (J i) : ℂ) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hprod₂ : (∏ i : Fin r, (m (topOrderEmb p r hr (Fin.revPerm i)) : ℂ)) =
      ∏ i : Fin r, (m (topOrderEmb p r hr i) : ℂ) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hV₁ : vandermondeDet (z ∘ J ∘ Fin.revPerm) ^ 2 = vandermondeDet (z ∘ J) ^ 2 := by
    simpa only [Function.comp_assoc] using vandermondeDet_comp_revPerm_sq (z ∘ J)
  have hV₂ : vandermondeDet (z ∘ topOrderEmb p r hr ∘ Fin.revPerm) ^ 2 =
      vandermondeDet (z ∘ topOrderEmb p r hr) ^ 2 := by
    simpa only [Function.comp_assoc] using
      vandermondeDet_comp_revPerm_sq (z ∘ topOrderEmb p r hr)
  rw [hprod₁, hprod₂, div_pow, div_pow, hV₁, hV₂]

/-- The un-normed complex sum `D = ∑ J ≠ topOrderEmb, d_J` of subdominant Laurent coefficients. -/
noncomputable def laurentSubdominantSumComplex {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) : ℂ := by
  classical
  exact ∑ J : Fin r ↪o Fin p with J ≠ topOrderEmb p r hr, laurentSubdominantTerm z m hr J

/-- Definitional equation for `laurentSubdominantSumComplex`. -/
theorem laurentSubdominantSumComplex_def {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) [DecidablePred fun J : Fin r ↪o Fin p ↦ J ≠ topOrderEmb p r hr] :
    laurentSubdominantSumComplex z m hr =
      ∑ J : Fin r ↪o Fin p with J ≠ topOrderEmb p r hr,
        laurentSubdominantTerm z m hr J := by
  rw [laurentSubdominantSumComplex]; congr

/-- The modulus-summed subdominant constant `∑ J ≠ topOrderEmb, ‖d_J‖` governing the Laurent
Hadamard ratio error bound. -/
noncomputable def laurentSubdominantNormSum {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) : ℝ := by
  classical
  exact ∑ J : Fin r ↪o Fin p with J ≠ topOrderEmb p r hr, ‖laurentSubdominantTerm z m hr J‖

/-- Definitional equation for `laurentSubdominantNormSum`. -/
theorem laurentSubdominantNormSum_def {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (hr : r ≤ p)
    [DecidablePred fun J : Fin r ↪o Fin p ↦ J ≠ topOrderEmb p r hr] :
    laurentSubdominantNormSum z m hr =
      ∑ J : Fin r ↪o Fin p with J ≠ topOrderEmb p r hr,
        ‖laurentSubdominantTerm z m hr J‖ := by
  rw [laurentSubdominantNormSum]; congr

/-- Positivity of `laurentSubdominantNormSum z m hr.le` whenever `0 < r < p` and `z, m` come from
a distinct nonzero root factorization. -/
theorem HasDistinctRootFactorization.laurentSubdominantNormSum_pos {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    {r : ℕ} (hr0 : 0 < r) (hr : r < p) :
    0 < laurentSubdominantNormSum z m hr.le := by
  classical
  let f : Fin r → Fin p := fun i ↦
    if (i : ℕ) = 0 then ⟨p - r - 1, by omega⟩ else ⟨p - r + (i : ℕ), by omega⟩
  have hf : StrictMono f := fun a b hab ↦ by
    dsimp [f]; change (a : ℕ) < (b : ℕ) at hab
    have := a.isLt; have := b.isLt; split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
  let J₁ : Fin r ↪o Fin p := OrderEmbedding.ofStrictMono f hf
  have hJ₁_ne : J₁ ≠ topOrderEmb p r hr.le := fun heq ↦ by
    have := congrArg (fun E : Fin r ↪o Fin p ↦ (E ⟨0, hr0⟩ : ℕ)) heq
    have hL : (J₁ ⟨0, hr0⟩ : ℕ) = p - r - 1 := rfl
    have hR : (topOrderEmb p r hr.le ⟨0, hr0⟩ : ℕ) = p - r := by simp
    omega
  rw [laurentSubdominantNormSum_def]
  exact Finset.sum_pos' (fun _ _ ↦ norm_nonneg _)
    ⟨J₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₁_ne⟩,
      subdominantTerm_norm_pos_of_ne h (topOrderEmb p r hr.le) J₁⟩

/-- For `r = 1`, `laurentSubdominantSumComplex` is a positive real sum equal to
`(laurentSubdominantNormSum z m hr : ℂ)` and to `∑ j ≠ p - 1, m_j / m_{p - 1}`. -/
theorem laurentSubdominantSumComplex_one_eq {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : 1 ≤ p) :
    laurentSubdominantSumComplex z m hr = (laurentSubdominantNormSum z m hr : ℂ) ∧
      laurentSubdominantNormSum z m hr =
        ∑ j ∈ (Finset.univ : Finset (Fin p)).erase ⟨p - 1, by omega⟩,
          (m j : ℝ) / (m ⟨p - 1, by omega⟩ : ℝ) := by
  classical
  have h := subdominantSum_one_eq_erase z m (topOrderEmb p 1 hr)
  have htop : topOrderEmb p 1 hr 0 = ⟨p - 1, by omega⟩ := by ext; simp
  refine ⟨?_, ?_⟩
  · rw [laurentSubdominantSumComplex_def, laurentSubdominantNormSum_def]
    push_cast
    simpa only [laurentSubdominantTerm_def] using h.1
  · rw [laurentSubdominantNormSum_def]
    simpa only [laurentSubdominantTerm_def, htop] using h.2

/-- When all roots `z j` are real (`(z j).im = 0`), `laurentSubdominantSumComplex` equals
`(laurentSubdominantNormSum z m hr : ℂ)`. -/
theorem laurentSubdominantSumComplex_eq_of_im_eq_zero {p r : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ)
    (hr : r ≤ p) (hz : ∀ j : Fin p, (z j).im = 0) :
    laurentSubdominantSumComplex z m hr = (laurentSubdominantNormSum z m hr : ℂ) := by
  classical
  rw [laurentSubdominantSumComplex_def, laurentSubdominantNormSum_def]
  push_cast
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [laurentSubdominantTerm_def]
  exact subdominantTerm_eq_norm_of_im_eq_zero z m hz (topOrderEmb p r hr) J

private theorem laurentHadamardDet_eq_dominant_mul {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    {r : ℕ} (hr : r ≤ p) (k : ℕ)
    [DecidablePred fun J : Fin r ↪o Fin p ↦ J ≠ topOrderEmb p r hr] :
    laurentHadamardDet P k r =
      ((∏ i : Fin r, (m (topOrderEmb p r hr i) : ℂ)) *
          (∏ i : Fin r, z (topOrderEmb p r hr i)) ^ k *
          vandermondeDet (z ∘ topOrderEmb p r hr) ^ 2) *
        (1 + ∑ J : Fin r ↪o Fin p with J ≠ topOrderEmb p r hr,
          laurentSubdominantTerm z m hr J *
            ((∏ i : Fin r, z (J i)) / ∏ i : Fin r, z (topOrderEmb p r hr i)) ^ k) := by
  classical
  let J₀ : Fin r ↪o Fin p := topOrderEmb p r hr
  have hM₀ : (∏ i : Fin r, (m (J₀ i) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos (J₀ i)).ne'
  have hV₀ : vandermondeDet (z ∘ J₀) ≠ 0 :=
    vandermondeDet_ne_zero_iff.mpr (h.injective.comp J₀.injective)
  have hZ₀ : (∏ i : Fin r, z (J₀ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero (J₀ i)
  rw [h.laurentHadamardDet_eq_sum k r, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ J₀),
    mul_add]
  congr 1
  · exact (mul_one _).symm
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr
      (by ext J; simp [Finset.mem_erase, Finset.mem_filter, and_comm]; rfl) fun J _ ↦ ?_
    have hZJ : (∏ i : Fin r, z (J i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero (J i)
    rw [laurentSubdominantTerm_def, div_pow, div_pow]
    change (∏ i : Fin r, (m (J i) : ℂ)) * (∏ i : Fin r, z (J i)) ^ k *
        vandermondeDet (z ∘ J) ^ 2 =
      ((∏ i : Fin r, (m (J₀ i) : ℂ)) * (∏ i : Fin r, z (J₀ i)) ^ k *
          vandermondeDet (z ∘ J₀) ^ 2) *
        (((∏ i : Fin r, (m (J i) : ℂ)) / (∏ i : Fin r, (m (J₀ i) : ℂ))) *
          (vandermondeDet (z ∘ J) ^ 2 / vandermondeDet (z ∘ J₀) ^ 2) *
          ((∏ i : Fin r, z (J i)) ^ k / (∏ i : Fin r, z (J₀ i)) ^ k))
    field_simp [hM₀, hV₀, hZ₀, hZJ]

/-- Quantitative explicit-threshold error estimate for the Laurent Hadamard ratio
`laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r` approximating the product of the `r`
largest-modulus roots. -/
theorem HasDistinctRootFactorization.laurentHadamardDet_ratio_sub_lt {P : ℂ[X]} {p : ℕ}
    {z : Fin p → ℂ} {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m)
    {r : ℕ} (hr0 : 0 < r) (hr : r < p) (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (hgap : ‖z ⟨p - r - 1, by omega⟩‖ < ‖z ⟨p - r, by omega⟩‖) (k : ℕ) {ε : ℝ}
    (hthresh : (‖z ⟨p - r - 1, by omega⟩‖ / ‖z ⟨p - r, by omega⟩‖) ^ k *
        laurentSubdominantNormSum z m hr.le < ε)
    (hε : ε < 1 / 2) :
    laurentHadamardDet P k r ≠ 0 ∧
      ‖laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r -
          ∏ i : Fin r, z (topOrderEmb p r hr.le i)‖ <
        (‖∏ i : Fin r, z (topOrderEmb p r hr.le i)‖ * 2 *
            laurentSubdominantNormSum z m hr.le * (1 + 2 * ε)) *
          (‖z ⟨p - r - 1, by omega⟩‖ / ‖z ⟨p - r, by omega⟩‖) ^ k := by
  classical
  let J₀ : Fin r ↪o Fin p := topOrderEmb p r hr.le
  let S : Finset (Fin r ↪o Fin p) := Finset.univ.filter (· ≠ J₀)
  let d := laurentSubdominantTerm z m hr.le
  let ρ : (Fin r ↪o Fin p) → ℂ := fun J ↦ (∏ i : Fin r, z (J i)) / ∏ i : Fin r, z (J₀ i)
  let L : ℂ := ∏ i : Fin r, z (J₀ i)
  let A : ℂ := (∏ i : Fin r, (m (J₀ i) : ℂ)) * L ^ (k + 1) * vandermondeDet (z ∘ J₀) ^ 2
  let B : ℂ := (∏ i : Fin r, (m (J₀ i) : ℂ)) * L ^ k * vandermondeDet (z ∘ J₀) ^ 2
  have hu : laurentHadamardDet P (k + 1) r = A * (1 + ∑ s ∈ S, d s * ρ s ^ (k + 1)) :=
    laurentHadamardDet_eq_dominant_mul h hr.le (k + 1)
  have hv : laurentHadamardDet P k r = B * (1 + ∑ s ∈ S, d s * ρ s ^ k) :=
    laurentHadamardDet_eq_dominant_mul h hr.le k
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero _
  have hM₀ : (∏ i : Fin r, (m (J₀ i) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (h.mult_pos _).ne'
  have hV₀ : vandermondeDet (z ∘ J₀) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (vandermondeDet_ne_zero_iff.mpr (h.injective.comp J₀.injective))
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero hM₀ (pow_ne_zero _ hL)) hV₀
  have hAB : A / B = L := by
    rw [div_eq_iff hB]; dsimp only [A, B, L]; rw [pow_succ]; field_simp [hL]
  exact perturbed_ratio_sub_lt S d ρ hB hL hAB hu hv (Or.inr ⟨rfl, rfl⟩)
    (div_pos (h.norm_root_pos _) (h.norm_root_pos _))
    ((div_lt_one (h.norm_root_pos _)).mpr hgap)
    (fun J hJ ↦ by
      simpa only [ρ, J₀, topOrderEmb_apply] using
        orderEmb_norm_ratio_le_top hr0 hr h.root_ne_zero hmono J (Finset.mem_filter.mp hJ).2)
    (by simpa [S, d, laurentSubdominantNormSum_def] using h.laurentSubdominantNormSum_pos hr0 hr)
    (by simpa [S, d, laurentSubdominantNormSum_def] using hthresh) hε

/-- Geometric-progression convergence rate for the Laurent Hadamard ratio
`laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r` when `0 < r < p` and
`‖z (p - r - 1)‖ < ‖z (p - r)‖`. -/
theorem HasDistinctRootFactorization.exists_pos_eventually_laurentHadamardDet_ratio_sub_lt
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (hgap : ‖z ⟨p - r - 1, by omega⟩‖ < ‖z ⟨p - r, by omega⟩‖) :
    let q : ℝ := ‖z ⟨p - r - 1, by omega⟩‖ / ‖z ⟨p - r, by omega⟩‖
    0 < q ∧ q < 1 ∧ ∃ C > 0, ∀ᶠ k in atTop,
      laurentHadamardDet P k r ≠ 0 ∧
        ‖laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r -
            ∏ i : Fin r, z (topOrderEmb p r hr.le i)‖ <
          C * q ^ k := by
  let q : ℝ := ‖z ⟨p - r - 1, by omega⟩‖ / ‖z ⟨p - r, by omega⟩‖
  have hq0 : 0 < q := div_pos (h.norm_root_pos _) (h.norm_root_pos _)
  have hq1 : q < 1 := (div_lt_one (h.norm_root_pos _)).mpr hgap
  have hmain := eventually_and_hasRatioTendsto_of_threshold
    (u := fun k ↦ laurentHadamardDet P (k + 1) r) (v := fun k ↦ laurentHadamardDet P k r)
    (L := ∏ i : Fin r, z (topOrderEmb p r hr.le i)) (q := q)
    (D := laurentSubdominantNormSum z m hr.le) 0 0
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero _) hq0 hq1
    (h.laurentSubdominantNormSum_pos hr0 hr)
    (fun k ε hk hε ↦ h.laurentHadamardDet_ratio_sub_lt hr0 hr hmono hgap k (by simpa using hk) hε)
  rcases hmain.1 with ⟨C, hC_pos, hev⟩
  exact ⟨hq0, hq1, C, hC_pos, hev.mono fun k hk ↦ by simpa using hk⟩

/-- Guarded ratio convergence of `laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r` to
the product `∏ i : Fin r, z (topOrderEmb p r hr.le i)` of the `r` largest-modulus roots. -/
theorem HasDistinctRootFactorization.hasRatioTendsto_laurentHadamardDet
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) {r : ℕ} (hr0 : 0 < r) (hr : r < p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (hgap : ‖z ⟨p - r - 1, by omega⟩‖ < ‖z ⟨p - r, by omega⟩‖) :
    HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) (∏ i : Fin r, z (topOrderEmb p r hr.le i)) := by
  exact (eventually_and_hasRatioTendsto_of_threshold (u := fun k ↦ laurentHadamardDet P (k + 1) r)
    (v := fun k ↦ laurentHadamardDet P k r) 0 0
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.root_ne_zero _)
    (div_pos (h.norm_root_pos _) (h.norm_root_pos _))
    ((div_lt_one (h.norm_root_pos _)).mpr hgap)
    (h.laurentSubdominantNormSum_pos hr0 hr) fun k ε hk hε ↦
      h.laurentHadamardDet_ratio_sub_lt hr0 hr hmono hgap k (by simpa using hk) hε).2

/-- Counterexample showing that for complex roots at `r = 2`, the un-normed sum
`laurentSubdominantSumComplex` can be strictly negative (`-3 / 2` on
`(X + 1)(X - (1 + i))(X - (1 - i))`), making the un-normed threshold vacuous and the un-normed
bound constant strictly negative for all `k : ℕ`. -/
theorem exists_counterexample_theorem5_unnormed_constant :
    ∃ (P : ℂ[X]) (z : Fin 3 → ℂ) (m : Fin 3 → ℕ),
      HasDistinctRootFactorization P z m ∧
      Monotone (fun j ↦ ‖z j‖) ∧
      ‖z ⟨0, by decide⟩‖ < ‖z ⟨1, by decide⟩‖ ∧
      laurentSubdominantSumComplex z m (by decide : 2 ≤ 3) = (-3 / 2 : ℂ) ∧
      ∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) → ∀ k : ℕ,
        (‖z ⟨0, by decide⟩‖ / ‖z ⟨1, by decide⟩‖) ^ k *
            (laurentSubdominantSumComplex z m (by decide : 2 ≤ 3)).re < ε ∧
          (‖z 1 * z 2‖ * 2 *
              (laurentSubdominantSumComplex z m (by decide : 2 ≤ 3)).re * (1 + 2 * ε)) *
            (‖z ⟨0, by decide⟩‖ / ‖z ⟨1, by decide⟩‖) ^ k < 0 := by
  classical
  let P : ℂ[X] := (X + 1) * (X - C (1 + Complex.I)) * (X - C (1 - Complex.I))
  let z : Fin 3 → ℂ := ![-1, 1 + Complex.I, 1 - Complex.I]
  let m : Fin 3 → ℕ := ![1, 1, 1]
  have hfac : HasDistinctRootFactorization P z m :=
    hasDistinctRootFactorization_three_ex (a := 1) one_ne_zero
      (injective_fin3_of_ne (ne_of_im_ne (by norm_num [z]))
        (ne_of_im_ne (by norm_num [z])) (ne_of_im_ne (by norm_num [z])))
      (fun j ↦ by fin_cases j <;> simp [z, Complex.ext_iff])
      (fun j ↦ by fin_cases j <;> decide) (by simp [P, z, m, sub_neg_eq_add])
  have hnorm0 : ‖z 0‖ = 1 := by simp [z]
  have hnorm1sq : ‖z 1‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]; simp [z, Complex.normSq_apply]; norm_num
  have hnorm2sq : ‖z 2‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]; simp [z, Complex.normSq_apply]; norm_num
  have hnorm1 : ‖z 1‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg _), hnorm1sq]
  have hnorm2 : ‖z 2‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg _), hnorm2sq]
  have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hmono : Monotone fun j ↦ ‖z j‖ :=
    monotone_norm_fin3 (by rw [hnorm0, hnorm1]; exact h1lt2.le) (by rw [hnorm1, hnorm2])
  have hgap : ‖z ⟨0, by decide⟩‖ < ‖z ⟨1, by decide⟩‖ := by
    change ‖z 0‖ < ‖z 1‖; rw [hnorm0, hnorm1]; exact h1lt2
  have hD : laurentSubdominantSumComplex z m (by decide : 2 ≤ 3) = (-3 / 2 : ℂ) := by
    rw [laurentSubdominantSumComplex_def,
      fin2_sum_filter_ne_pair (topOrderEmb 3 2 (by decide : 2 ≤ 3)) 0 1 0 2 1 2
        (by decide) (by decide) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
        (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all)]
    simp only [laurentSubdominantTerm_def, Fin.prod_univ_two, vandermondeDet_two,
      Function.comp_apply]
    change (↑(m 0) * ↑(m 1) / (↑(m 1) * ↑(m 2))) * ((z 1 - z 0) / (z 2 - z 1)) ^ 2 +
        (↑(m 0) * ↑(m 2) / (↑(m 1) * ↑(m 2))) * ((z 2 - z 0) / (z 2 - z 1)) ^ 2 = -3 / 2
    simp [z, m]; ring_nf; rw [Complex.I_sq]; norm_num
  refine ⟨P, z, m, hfac, hmono, hgap, hD, fun ε hε k ↦
    neg_three_halves_bound hD
      (Or.inr (by rw [norm_mul, hnorm1, hnorm2, Real.mul_self_sqrt zero_le_two]))
      (by change 0 < ‖z 0‖ / ‖z 1‖; rw [hnorm0, hnorm1]; positivity) hε k⟩

/-! ### 3. Maximal-modulus single-root approximation via Laurent coefficients -/

/-- Guarded ratio convergence of `logDerivLaurentCoeff P (k + 1) / logDerivLaurentCoeff P k` to
the unique maximal-modulus root `z ⟨p - 1, _⟩` when `2 ≤ p` and
`‖z ⟨p - 2, _⟩‖ < ‖z ⟨p - 1, _⟩‖`. -/
theorem HasDistinctRootFactorization.hasRatioTendsto_logDerivLaurentCoeff
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (hp : 2 ≤ p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (hgap : ‖z ⟨p - 2, by omega⟩‖ < ‖z ⟨p - 1, by omega⟩‖) :
    HasRatioTendsto (fun k ↦ logDerivLaurentCoeff P (k + 1)) (logDerivLaurentCoeff P)
      (z ⟨p - 1, by omega⟩) := by
  have h1 := h.hasRatioTendsto_laurentHadamardDet (r := 1) one_pos hp hmono hgap
  have htop : topOrderEmb p 1 (by omega : 1 ≤ p) 0 = ⟨p - 1, by omega⟩ := by ext; simp
  simpa only [laurentHadamardDet_one, Fin.prod_univ_one, htop] using h1

/-- Explicit threshold error estimate for
`logDerivLaurentCoeff P (k + 1) / logDerivLaurentCoeff P k` approximating the maximal-modulus
root `z ⟨p - 1, _⟩` with constant `‖z ⟨p - 1, _⟩‖ * 4 * (P.natDegree - 1)`. -/
theorem HasDistinctRootFactorization.logDerivLaurentCoeff_ratio_sub_lt
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (hp : 2 ≤ p)
    (hmono : Monotone fun j : Fin p ↦ ‖z j‖)
    (hgap : ‖z ⟨p - 2, by omega⟩‖ < ‖z ⟨p - 1, by omega⟩‖) (k : ℕ)
    (hthresh : (‖z ⟨p - 2, by omega⟩‖ / ‖z ⟨p - 1, by omega⟩‖) ^ k * ((P.natDegree : ℝ) - 1) <
      1 / 2) :
    logDerivLaurentCoeff P k ≠ 0 ∧
      ‖logDerivLaurentCoeff P (k + 1) / logDerivLaurentCoeff P k - z ⟨p - 1, by omega⟩‖ <
        (‖z ⟨p - 1, by omega⟩‖ * 4 * ((P.natDegree : ℝ) - 1)) *
          (‖z ⟨p - 2, by omega⟩‖ / ‖z ⟨p - 1, by omega⟩‖) ^ k := by
  set q : ℝ := ‖z ⟨p - 2, by omega⟩‖ / ‖z ⟨p - 1, by omega⟩‖
  have hq0 : 0 ≤ q := (div_pos (h.norm_root_pos _) (h.norm_root_pos _)).le
  have hD_le : laurentSubdominantNormSum z m (by omega : 1 ≤ p) ≤ (P.natDegree : ℝ) - 1 := by
    rw [(laurentSubdominantSumComplex_one_eq z m (by omega : 1 ≤ p)).2]
    exact sum_erase_mult_div_le_natDegree_sub_one h ⟨p - 1, by omega⟩
  have htop : topOrderEmb p 1 (by omega : 1 ≤ p) 0 = ⟨p - 1, by omega⟩ := by ext; simp
  refine singleRoot_ratio_sub_lt (u := fun j ↦ logDerivLaurentCoeff P (j + 1))
    (v := logDerivLaurentCoeff P) (L := z ⟨p - 1, by omega⟩) (s := k) (c := k) hq0
    (h.laurentSubdominantNormSum_pos one_pos hp).le hD_le hthresh fun ε hε_thresh hε_lt ↦ ?_
  have hthm := h.laurentHadamardDet_ratio_sub_lt (r := 1) one_pos hp hmono hgap k hε_thresh hε_lt
  simpa only [laurentHadamardDet_one, Fin.prod_univ_one, htop, show p - 1 - 1 = p - 2 by omega]
    using hthm

/-! ### 4. Joint intended-domain witness with multiple and complex roots -/

/-- Non-degenerate complex polynomial witness `P = C 2 * (X - 1)^2 * (X - C (2i)) * (X + 3)^2`
(`p = 3`, `natDegree = 5`, non-monic leading coefficient `2`, multiple roots, nonreal root `2i`,
strict modulus gaps `1 < 2 < 3`) simultaneously inhabiting the Taylor and Laurent approximation
theorems (`r = 1, 2`) and both single-root corollaries. -/
theorem exists_joint_rootApproximation_witness :
    ∃ (P : ℂ[X]) (z : Fin 3 → ℂ) (m : Fin 3 → ℕ),
      HasDistinctRootFactorization P z m ∧
      P.leadingCoeff = 2 ∧
      P.natDegree = 5 ∧
      Monotone (fun j ↦ ‖z j‖) ∧
      HasRatioTendsto (fun k ↦ taylorHadamardDet P k 1)
        (fun k ↦ taylorHadamardDet P (k + 1) 1) (z 0) ∧
      HasRatioTendsto (fun k ↦ taylorHadamardDet P k 2)
        (fun k ↦ taylorHadamardDet P (k + 1) 2) (z 0 * z 1) ∧
      HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) 1)
        (fun k ↦ laurentHadamardDet P k 1) (z 2) ∧
      HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) 2)
        (fun k ↦ laurentHadamardDet P k 2) (z 1 * z 2) ∧
      HasRatioTendsto (logDerivTaylorCoeff P) (fun k ↦ logDerivTaylorCoeff P (k + 1)) (z 0) ∧
      HasRatioTendsto (fun k ↦ logDerivLaurentCoeff P (k + 1)) (logDerivLaurentCoeff P)
        (z 2) := by
  let P : ℂ[X] := C 2 * ((X - 1) ^ 2 * (X - C (2 * Complex.I)) ^ 1 * (X + 3) ^ 2)
  let z : Fin 3 → ℂ := ![1, 2 * Complex.I, -3]
  let m : Fin 3 → ℕ := ![2, 1, 2]
  have h3_eq : X + (3 : ℂ[X]) = X - C (-3 : ℂ) := by
    rw [← map_ofNat C 3, map_neg, sub_neg_eq_add]
  have hP_eq : P = C 2 * ((X - C (z 0)) ^ m 0 * (X - C (z 1)) ^ m 1 * (X - C (z 2)) ^ m 2) := by
    simp [P, z, m, h3_eq]
  have hfac : HasDistinctRootFactorization P z m :=
    hasDistinctRootFactorization_three_ex (a := 2) two_ne_zero
      (injective_fin3_of_ne (ne_of_im_ne (by norm_num [z]))
        (by norm_num [z]) (ne_of_im_ne (by norm_num [z])))
      (fun j ↦ by fin_cases j <;> simp [z, Complex.ext_iff])
      (fun j ↦ by fin_cases j <;> decide) hP_eq
  have hlead : P.leadingCoeff = 2 := by
    have hmonic : ((X - 1) ^ 2 * (X - C (2 * Complex.I)) ^ 1 * (X + 3) ^ 2).Monic := by
      rw [h3_eq]
      exact (((monic_X_sub_C 1).pow 2).mul ((monic_X_sub_C (2 * Complex.I)).pow 1)).mul
        ((monic_X_sub_C (-3 : ℂ)).pow 2)
    rw [show P = C 2 * ((X - 1) ^ 2 * (X - C (2 * Complex.I)) ^ 1 * (X + 3) ^ 2) from rfl,
      leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  have hdeg : P.natDegree = 5 := by rw [hfac.natDegree_eq_sum, Fin.sum_univ_three]; rfl
  have hn : ‖z 0‖ = 1 ∧ ‖z 1‖ = 2 ∧ ‖z 2‖ = 3 := by simp [z, Complex.norm_I]
  have hmono : Monotone fun j ↦ ‖z j‖ :=
    monotone_norm_fin3 (by rw [hn.1, hn.2.1]; norm_num) (by rw [hn.2.1, hn.2.2]; norm_num)
  have hgap01 : ‖z ⟨0, by decide⟩‖ < ‖z ⟨1, by decide⟩‖ := by
    change ‖z 0‖ < ‖z 1‖; rw [hn.1, hn.2.1]; norm_num
  have hgap12 : ‖z ⟨1, by decide⟩‖ < ‖z ⟨2, by decide⟩‖ := by
    change ‖z 1‖ < ‖z 2‖; rw [hn.2.1, hn.2.2]; norm_num
  have hT1 := hfac.hasRatioTendsto_taylorHadamardDet (r := 1) one_pos (by decide) hmono hgap01
  have hT2 := hfac.hasRatioTendsto_taylorHadamardDet (r := 2) (by decide) (by decide) hmono hgap12
  have hL1 := hfac.hasRatioTendsto_laurentHadamardDet (r := 1) one_pos (by decide) hmono hgap12
  have hL2 := hfac.hasRatioTendsto_laurentHadamardDet (r := 2) (by decide) (by decide) hmono hgap01
  have hC1 := hfac.hasRatioTendsto_logDerivTaylorCoeff (by decide) hmono hgap01
  have hC2 := hfac.hasRatioTendsto_logDerivLaurentCoeff (by decide) hmono hgap12
  have hcast0 : Fin.castLE (by decide : 1 ≤ 3) 0 = 0 := rfl
  have hcast20 : Fin.castLE (by decide : 2 ≤ 3) 0 = 0 := rfl
  have hcast21 : Fin.castLE (by decide : 2 ≤ 3) 1 = 1 := rfl
  simp only [Fin.prod_univ_one, Fin.prod_univ_two, hcast0, hcast20, hcast21,
    topOrderEmb_apply] at hT1 hT2 hL1 hL2
  exact ⟨P, z, m, hfac, hlead, hdeg, hmono, hT1, hT2, hL1, hL2, hC1, hC2⟩

end Papers.arxiv_2303_13142
