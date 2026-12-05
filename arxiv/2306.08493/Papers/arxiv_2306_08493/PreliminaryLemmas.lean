module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08493.GaussSums

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact Central Functional Equations for Primitive Dirichlet $L$-Functions over $\mathbb{F}_q[T]$

Parity-resolved exact functional equations at the central point $s = 1 / 2$ for primitive
polynomial Dirichlet $L$-functions over $\mathbb{F}_q[T]$, together with geometric decay and
summability bounds for the even-character boundary correction weights `evenAfeWeight`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08493.isOddChar_of_isPrimitiveChar_of_natDegree_eq_one`,
  `Papers.arxiv_2306_08493.two_le_natDegree_of_isPrimitiveChar_of_isEvenChar`: parity
  constraints on primitive Dirichlet characters modulo low-degree monic polynomials.
* `Papers.arxiv_2306_08493.afeSliceSum`, `Papers.arxiv_2306_08493.afeDoubleSum`,
  `Papers.arxiv_2306_08493.evenAfeWeight`: degree-slice character sums, truncated double sums,
  and even-character geometric boundary weights.
* `Papers.arxiv_2306_08493.norm_sq_dirichletL_half_of_isOddChar`,
  `Papers.arxiv_2306_08493.norm_sq_dirichletL_half_re_of_isOddChar`,
  `Papers.arxiv_2306_08493.norm_sq_dirichletL_half_of_isEvenChar`,
  `Papers.arxiv_2306_08493.norm_sq_dirichletL_half_re_of_isEvenChar`,
  `Papers.arxiv_2306_08493.norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isOddChar`,
  `Papers.arxiv_2306_08493.norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isEvenChar`:
  exact central-value formulas and truncated-double-sum remainder identities for odd and even
  primitive Dirichlet characters.
* `Papers.arxiv_2306_08493.evenAfeWeight_nonpos`,
  `Papers.arxiv_2306_08493.abs_evenAfeWeight_le`,
  `Papers.arxiv_2306_08493.sum_range_abs_evenAfeWeight_le`,
  `Papers.arxiv_2306_08493.summable_abs_evenAfeWeight`,
  `Papers.arxiv_2306_08493.tsum_abs_evenAfeWeight_le`: nonpositivity, geometric decay, and
  uniform $\ell^1$ bound $\le 13$ for `evenAfeWeight`.

## Source correspondence

* `main.tex`, Section 3:
  * Lemma 3.1 `\thlabel{AFE}` (lines 303–308): `afeSliceSum`, `afeDoubleSum`, `evenAfeWeight`,
    `norm_sq_dirichletL_half_of_isOddChar`, `norm_sq_dirichletL_half_re_of_isOddChar`,
    `norm_sq_dirichletL_half_of_isEvenChar`, `norm_sq_dirichletL_half_re_of_isEvenChar`,
    `norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isOddChar`,
    `norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isEvenChar`,
    `abs_evenAfeWeight_le`, `summable_abs_evenAfeWeight`, `tsum_abs_evenAfeWeight_le`.

## Formalization Notes

* Lemma 3.1 `\thlabel{AFE}` (`arXiv:2306.08493v1`, lines 303–308): citing
  `\cite[Lemma~2.5]{Gao2022a}`, the statement writes $|L(1/2, \chi)|^2$ for an individual
  primitive character $\chi$ modulo $R$ as $2 \sum_{\deg(AB) < \deg(R)}
  \chi(A)\overline{\chi}(B)|AB|^{-1/2} + O(|R|^{-1/2 + \varepsilon})$. For individual primitive
  characters, the boundary slice $\deg(AB) = \deg(R) - 1$ (for odd $\chi$) and geometric boundary
  weights near $\deg(R) - 2$ (for even $\chi$) have magnitude $\asymp 1$ rather than
  $O(|R|^{-1/2 + \varepsilon})$ (disproved over $\mathbb{F}_3[T]$ in
  `Papers.arxiv_2306_08493.OffDiagBounds.not_exists_afe_single_sum_o_inv_sqrt`). Exact formulas
  for both parities are proved in `norm_sq_dirichletL_half_of_isOddChar` and
  `norm_sq_dirichletL_half_of_isEvenChar`.
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Degree-Shell Duality and Exact Functional Equations at $s = 1 / 2$ -/

section FunctionalEquation

variable {Fq : Type*} [Field Fq] [Finite Fq]

omit [Finite Fq] in
/-- Every primitive Dirichlet character modulo a monic polynomial `R` of degree `1` is odd. -/
theorem isOddChar_of_isPrimitiveChar_of_natDegree_eq_one {R : Fq[X]} (hR : R.Monic)
    (hd : R.natDegree = 1) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) :
    IsOddChar χ := by
  intro hev
  have hχ1 : χ = 1 := by
    ext u
    rw [MulChar.one_apply_coe]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective u.val
    let r := f %ₘ R
    have hr_deg : r.degree < ((1 : ℕ) : WithBot ℕ) := by
      have h := Polynomial.degree_modByMonic_lt f hR
      rwa [Polynomial.degree_eq_natDegree hR.ne_zero, hd] at h
    have hf_r : Ideal.Quotient.mk (Ideal.span {R}) f = Ideal.Quotient.mk (Ideal.span {R}) r := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨f /ₘ R, by linear_combination -Polynomial.modByMonic_add_div f R⟩
    have hr0 : r ≠ 0 := by
      intro hr_eq
      rw [hr_eq, map_zero] at hf_r
      have hu0 : IsUnit (0 : Fq[X] ⧸ Ideal.span {R}) := hf_r ▸ hf ▸ u.isUnit
      have hcop0 : IsCoprime R 0 := (isUnit_mk_iff_isCoprime R 0).mp hu0
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hcop0)
      rw [hd] at hd0; exact one_ne_zero hd0
    have hr_nat : r.natDegree = 0 := by
      rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at hr_deg; omega
    have hrc := Polynomial.eq_C_of_natDegree_eq_zero hr_nat
    have hc0 : r.coeff 0 ≠ 0 := fun h0 ↦ hr0 (by rw [hrc, h0, C_0])
    rw [← hf, hf_r, hrc, ← evalChar_def]
    exact hev (r.coeff 0) hc0
  have hR1 : R ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hd; exact zero_ne_one hd
  exact not_isPrimitiveChar_one_of_ne_one hR hR1 (hχ1 ▸ hχ)

omit [Finite Fq] in
/-- Every even primitive Dirichlet character modulo a monic polynomial `R` of positive degree
has `2 ≤ R.natDegree`. -/
theorem two_le_natDegree_of_isPrimitiveChar_of_isEvenChar {R : Fq[X]} (hR : R.Monic)
    (hd : 1 ≤ R.natDegree) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ)
    (hev : IsEvenChar χ) : 2 ≤ R.natDegree := by
  by_contra hlt
  have hd1 : R.natDegree = 1 := by omega
  exact isOddChar_of_isPrimitiveChar_of_natDegree_eq_one hR hd1 hχ hev

/-- Degree-`z` slice sum of the central Dirichlet $L$-function norm square:
`∑_{A, B ∈ A^+_{< deg R}, deg A + deg B = z} χ(A) conj(χ(B)) / |AB|^(1/2)`. -/
noncomputable def afeSliceSum {R : Fq[X]} (χ : DirichletCharMod R) (z : ℕ) : ℂ :=
  ∑ p ∈ (monicPolysLt Fq R.natDegree ×ˢ monicPolysLt Fq R.natDegree).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = z),
    evalChar χ p.1 * star (evalChar χ p.2) /
      ((Polynomial.polyNorm (p.1 * p.2) : ℂ) ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `afeSliceSum`. -/
theorem afeSliceSum_def {R : Fq[X]} (χ : DirichletCharMod R) (z : ℕ) :
    afeSliceSum χ z =
      ∑ p ∈ (monicPolysLt Fq R.natDegree ×ˢ monicPolysLt Fq R.natDegree).filter
          (fun p ↦ p.1.natDegree + p.2.natDegree = z),
        evalChar χ p.1 * star (evalChar χ p.2) /
          ((Polynomial.polyNorm (p.1 * p.2) : ℂ) ^ (1 / 2 : ℂ)) := rfl

/-- Cumulative double sum `∑_{z < M} afeSliceSum χ z` up to degree `M`. -/
noncomputable def afeDoubleSum {R : Fq[X]} (χ : DirichletCharMod R) (M : ℕ) : ℂ :=
  ∑ z ∈ Finset.range M, afeSliceSum χ z

/-- Definitional unfolding of `afeDoubleSum`. -/
theorem afeDoubleSum_def {R : Fq[X]} (χ : DirichletCharMod R) (M : ℕ) :
    afeDoubleSum χ M = ∑ z ∈ Finset.range M, afeSliceSum χ z := rfl

private noncomputable def sqCard (Fq : Type*) : ℝ :=
  (Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2)

private theorem sqCard_pos : 0 < sqCard Fq :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _

omit [Field Fq] [Finite Fq] in
private theorem sqCard_sq : sqCard Fq ^ 2 = (Nat.card Fq : ℝ) := by
  dsimp only [sqCard]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- Geometric boundary correction weight in the exact functional equation for even primitive
Dirichlet characters: `-(k + 1) x^k - 2 x^(k + 1) + (k + 1) x^(k + 2)` at `x = q^(-1/2)`. -/
noncomputable def evenAfeWeight (Fq : Type*) (k : ℕ) : ℝ :=
  -((k : ℝ) + 1) * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ k -
    2 * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ (k + 1) +
    ((k : ℝ) + 1) * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ (k + 2)

omit [Field Fq] [Finite Fq] in
/-- Definitional unfolding of `evenAfeWeight`. -/
theorem evenAfeWeight_def (k : ℕ) :
    evenAfeWeight Fq k =
      -((k : ℝ) + 1) * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ k -
        2 * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ (k + 1) +
        ((k : ℝ) + 1) * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ (k + 2) := rfl

omit [Finite Fq] in
private theorem polyNorm_cpow_half {f : Fq[X]} (hf : f.Monic) :
    (Polynomial.polyNorm f : ℂ) ^ (1 / 2 : ℂ) = (sqCard Fq : ℂ) ^ f.natDegree := by
  rw [hf.polyNorm, ← Complex.ofReal_natCast, Nat.cast_pow]
  have hhalf : (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hhalf, ← Complex.ofReal_cpow (pow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_comm (f.natDegree : ℝ), Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast,
    Complex.ofReal_pow]
  rfl

private noncomputable def charShellSum {R : Fq[X]} (χ : DirichletCharMod R) (n : ℕ) : ℂ :=
  ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq n, evalChar χ f

private theorem charShellSum_zero {R : Fq[X]} (χ : DirichletCharMod R) :
    charShellSum χ 0 = 1 := by
  classical
  have h0 : Polynomial.monicPolysOfNatDegree Fq 0 = {1} := by
    ext f; rw [mem_monicPolysOfNatDegree, Finset.mem_singleton]
    refine ⟨fun ⟨hfm, hdeg⟩ ↦ ?_, fun hf ↦ hf ▸ ⟨monic_one, natDegree_one⟩⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hfm ⊢
    rw [Monic.def, leadingCoeff_C] at hfm
    rw [hfm, C_1]
  rw [charShellSum, h0, Finset.sum_singleton, evalChar_one_right]

private theorem dirichletL_half_eq_sum_charShellSum {R : Fq[X]} (hR : R.Monic)
    (hd : 1 ≤ R.natDegree) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) :
    dirichletL χ (1 / 2 : ℂ) =
      ∑ k ∈ Finset.range R.natDegree, charShellSum χ k / (sqCard Fq : ℂ) ^ k := by
  classical
  have hR1 : R ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hd; omega
  have hχ1 : χ ≠ 1 := fun h1 ↦ not_isPrimitiveChar_one_of_ne_one hR hR1 (h1 ▸ hχ)
  rw [dirichletL_eq_sum_monicPolysLt hχ1, monicPolysLt_def,
    Finset.sum_biUnion fun _ _ _ _ hij ↦ disjoint_monicPolysOfNatDegree hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ f ∈ Polynomial.monicPolysOfNatDegree Fq k,
      evalChar χ f / (Polynomial.polyNorm f : ℂ) ^ (1 / 2 : ℂ) =
        evalChar χ f / (sqCard Fq : ℂ) ^ k := fun f hf ↦ by
    obtain ⟨hfm, hdeg⟩ := (mem_monicPolysOfNatDegree k).mp hf
    rw [polyNorm_cpow_half hfm, hdeg]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, charShellSum]

private theorem afeSliceSum_eq_sum_charShellSum {R : Fq[X]} (χ : DirichletCharMod R) (z : ℕ) :
    afeSliceSum χ z =
      ∑ p ∈ (Finset.range R.natDegree ×ˢ Finset.range R.natDegree).filter
          (fun p ↦ p.1 + p.2 = z),
        (charShellSum χ p.1 / (sqCard Fq : ℂ) ^ p.1) *
          star (charShellSum χ p.2 / (sqCard Fq : ℂ) ^ p.2) := by
  classical
  let d := R.natDegree
  rw [afeSliceSum_def]
  have hpart : (monicPolysLt Fq d ×ˢ monicPolysLt Fq d).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = z) =
      ((Finset.range d ×ˢ Finset.range d).filter (fun p ↦ p.1 + p.2 = z)).biUnion
        (fun q ↦ Polynomial.monicPolysOfNatDegree Fq q.1 ×ˢ
          Polynomial.monicPolysOfNatDegree Fq q.2) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_monicPolysLt, Finset.mem_biUnion,
      Finset.mem_range, mem_monicPolysOfNatDegree, Prod.exists]
    refine ⟨fun ⟨⟨⟨hAm, hAd⟩, ⟨hBm, hBd⟩⟩, hz⟩ ↦
      ⟨A.natDegree, B.natDegree, ⟨⟨hAd, hBd⟩, hz⟩, ⟨hAm, rfl⟩, ⟨hBm, rfl⟩⟩, ?_⟩
    rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, ⟨hAm, rfl⟩, ⟨hBm, rfl⟩⟩
    exact ⟨⟨⟨hAm, hi⟩, ⟨hBm, hj⟩⟩, hij⟩
  have hdisj : Set.PairwiseDisjoint
      ↑((Finset.range d ×ˢ Finset.range d).filter (fun p ↦ p.1 + p.2 = z))
      (fun q : ℕ × ℕ ↦ Polynomial.monicPolysOfNatDegree Fq q.1 ×ˢ
        Polynomial.monicPolysOfNatDegree Fq q.2) := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨A, B⟩ h₁ h₂
    rw [Finset.mem_product, mem_monicPolysOfNatDegree, mem_monicPolysOfNatDegree] at h₁ h₂
    exact hne (Prod.ext (h₁.1.2.symm.trans h₂.1.2) (h₁.2.2.symm.trans h₂.2.2))
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  have hcongr : ∀ p ∈ Polynomial.monicPolysOfNatDegree Fq i ×ˢ
      Polynomial.monicPolysOfNatDegree Fq j,
      evalChar χ p.1 * star (evalChar χ p.2) /
          ((Polynomial.polyNorm (p.1 * p.2) : ℂ) ^ (1 / 2 : ℂ)) =
        (evalChar χ p.1 / (sqCard Fq : ℂ) ^ i) *
          star (evalChar χ p.2 / (sqCard Fq : ℂ) ^ j) := fun ⟨A, B⟩ hp ↦ by
    rw [Finset.mem_product, mem_monicPolysOfNatDegree, mem_monicPolysOfNatDegree] at hp
    have hABm : (A * B).Monic := hp.1.1.mul hp.2.1
    have hABdeg : (A * B).natDegree = i + j := by
      rw [hp.1.1.natDegree_mul hp.2.1, hp.1.2, hp.2.2]
    have hstar_sqc : star ((sqCard Fq : ℂ) ^ j) = (sqCard Fq : ℂ) ^ j := by
      rw [← Complex.ofReal_pow, RCLike.star_def, Complex.conj_ofReal]
    rw [polyNorm_cpow_half hABm, hABdeg, pow_add, star_div₀, hstar_sqc, div_mul_div_comm]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, ← Finset.sum_div, charShellSum]

variable (Fq) in
private noncomputable def unitsFinset : Finset Fqˣ :=
  (Set.univ : Set Fqˣ).toFinite.toFinset

private theorem mem_unitsFinset (a : Fqˣ) : a ∈ unitsFinset Fq := by simp [unitsFinset]

private theorem card_unitsFinset : (unitsFinset Fq).card = Nat.card Fq - 1 := by
  classical
  let _ : Fintype Fqˣ := Fintype.ofFinite Fqˣ
  have h1 : (unitsFinset Fq).card = Nat.card Fqˣ := by
    dsimp only [unitsFinset]
    rw [Set.Finite.toFinset_univ, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum : Nat.card {x : Fq // x = 0} + Nat.card {x : Fq // ¬ x = 0} = Nat.card Fq := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· = (0 : Fq)))]
  have hzero : Nat.card {x : Fq // x = 0} = 1 := Nat.card_unique
  have hunits : Nat.card Fqˣ = Nat.card {x : Fq // ¬ x = 0} := Nat.card_congr unitsEquivNeZero
  omega

private theorem sum_degLtFinset_of_map_zero (m : ℕ) {Φ : Fq[X] → ℂ} (hΦ0 : Φ 0 = 0) :
    ∑ r ∈ degLtFinset Fq m, Φ r =
      ∑ k ∈ Finset.range m, ∑ a ∈ unitsFinset Fq,
        ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq k, Φ (C (a : Fq) * f) := by
  classical
  have hfilt : ∑ r ∈ degLtFinset Fq m, Φ r =
      ∑ r ∈ (degLtFinset Fq m).filter (· ≠ 0), Φ r := by
    rw [Finset.sum_filter_of_ne]
    intro r _ hne hr0; exact hne (hr0 ▸ hΦ0)
  rw [hfilt]
  have hbij : ∑ r ∈ (degLtFinset Fq m).filter (· ≠ 0), Φ r =
      ∑ p ∈ monicPolysLt Fq m ×ˢ unitsFinset Fq, Φ (C (p.2 : Fq) * p.1) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ C (p.2 : Fq) * p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨f, a⟩ hp
      obtain ⟨⟨hfm, hfd⟩, _⟩ := (Finset.mem_product.mp hp).imp_left mem_monicPolysLt.mp
      rw [Finset.mem_filter, mem_degLtFinset]
      have hne : C (a : Fq) * f ≠ 0 := mul_ne_zero (C_ne_zero.mpr a.ne_zero) hfm.ne_zero
      refine ⟨?_, hne⟩
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_C_mul a.ne_zero, Nat.cast_lt]
      exact hfd
    · rintro ⟨f₁, a₁⟩ hp₁ ⟨f₂, a₂⟩ hp₂ heq
      have hf₁m := (mem_monicPolysLt.mp (Finset.mem_product.mp hp₁).1).1
      have hf₂m := (mem_monicPolysLt.mp (Finset.mem_product.mp hp₂).1).1
      have hlc := congrArg leadingCoeff heq
      rw [leadingCoeff_mul, leadingCoeff_C, hf₁m.leadingCoeff, mul_one,
        leadingCoeff_mul, leadingCoeff_C, hf₂m.leadingCoeff, mul_one] at hlc
      obtain rfl : a₁ = a₂ := Units.ext hlc
      exact Prod.ext (mul_left_cancel₀ (C_ne_zero.mpr a₁.ne_zero) heq) rfl
    · intro r hr
      obtain ⟨hr_deg, hr0⟩ := Finset.mem_filter.mp hr
      have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0
      let a : Fqˣ := Units.mk0 r.leadingCoeff hlc
      let f : Fq[X] := C r.leadingCoeff⁻¹ * r
      have hfm : f.Monic := (monicAssociate_spec hr0).1
      have hr_lt := mem_degLtFinset.mp hr_deg
      rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at hr_lt
      have hfd : f.natDegree < m := by
        dsimp only [f]; rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]; exact hr_lt
      refine ⟨(f, a), Finset.mem_product.mpr ⟨mem_monicPolysLt.mpr ⟨hfm, hfd⟩, mem_unitsFinset a⟩,
        ?_⟩
      dsimp only [a, f]
      rw [← mul_assoc, ← C.map_mul, Units.val_mk0, mul_inv_cancel₀ hlc, C_1, one_mul]
  rw [hbij, Finset.sum_product, monicPolysLt_def,
    Finset.sum_biUnion fun _ _ _ _ hij ↦ disjoint_monicPolysOfNatDegree hij]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private def seqSlice (v : ℕ → ℂ) (N z : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 + p.2 = z),
    v p.1 * star (v p.2)

omit [Field Fq] [Finite Fq] in
private theorem norm_sq_sum_of_symm_slice {v : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hsym : ∀ j < N, ∀ l < N, v j * star (v l) = v (N - 1 - l) * star (v (N - 1 - j))) :
    (∑ j ∈ Finset.range N, v j) * star (∑ j ∈ Finset.range N, v j) =
      2 * (∑ z ∈ Finset.range N, seqSlice v N z) - seqSlice v N (N - 1) := by
  have hexp : (∑ j ∈ Finset.range N, v j) * star (∑ j ∈ Finset.range N, v j) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, v p.1 * star (v p.2) := by
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact (Finset.sum_product (Finset.range N) (Finset.range N)
      (fun p ↦ v p.1 * star (v p.2))).symm
  have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N, p.1 + p.2 ∈ Finset.range (N + (N - 1)) := by
    rintro ⟨j, l⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact Finset.mem_range.mpr (by omega)
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to hmaps]
  change (∑ z ∈ Finset.range (N + (N - 1)), seqSlice v N z) = _
  rw [Finset.sum_range_add]
  have hreflect_slice : ∀ w < N - 1, seqSlice v N (2 * (N - 1) - w) = seqSlice v N w :=
    fun w hw ↦ by
      dsimp only [seqSlice]
      refine Finset.sum_bij (fun p _ ↦ (N - 1 - p.2, N - 1 - p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨j, l⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · rintro ⟨j₁, l₁⟩ hp₁ ⟨j₂, l₂⟩ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2; ext <;> omega
      · rintro ⟨j, l⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨(N - 1 - l, N - 1 - j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · ext <;> dsimp only <;> omega
      · rintro ⟨j, l⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact hsym j hp.1.1 l hp.1.2
  have htail : (∑ s ∈ Finset.range (N - 1), seqSlice v N (N + s)) =
      ∑ w ∈ Finset.range (N - 1), seqSlice v N w := by
    rw [← Finset.sum_range_reflect (fun w ↦ seqSlice v N w) (N - 1)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt := Finset.mem_range.mp hs
    have hidx : N + s = 2 * (N - 1) - (N - 1 - 1 - s) := by omega
    rw [hidx, hreflect_slice (N - 1 - 1 - s) (by omega)]
  rw [htail]
  have hsplit_N : (∑ z ∈ Finset.range N, seqSlice v N z) =
      (∑ z ∈ Finset.range (N - 1), seqSlice v N z) + seqSlice v N (N - 1) := by
    conv_lhs => rw [show Finset.range N = Finset.range ((N - 1) + 1) by congr 1; omega]
    exact Finset.sum_range_succ (fun z ↦ seqSlice v N z) (N - 1)
  rw [hsplit_N]
  ring

private noncomputable def tauConst {R : Fq[X]} (ψ₀ : AddChar Fq ℂ) (χ : DirichletCharMod R) : ℂ :=
  ∑ a ∈ unitsFinset Fq, evalChar χ (C (a : Fq)) * ψ₀ (a : Fq)

private theorem odd_charShellSum_duality {R : Fq[X]} (hR : R.Monic) (hd : 1 ≤ R.natDegree)
    {ψ₀ : AddChar Fq ℂ} (hψ₀ : ψ₀ ≠ 1) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ)
    (hodd : IsOddChar χ) {k : ℕ} (hk : k ≤ R.natDegree - 1) :
    star (charShellSum χ k) * polyGaussSum ψ₀ χ =
      (Nat.card Fq : ℂ) ^ k * tauConst ψ₀ χ * charShellSum χ (R.natDegree - 1 - k) := by
  classical
  let d := R.natDegree
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_of_ne_zero hR.ne_zero
  let _ : Fintype (Fq[X] ⧸ Ideal.span {R}) := Fintype.ofFinite _
  let π := Ideal.Quotient.mk (Ideal.span {R})
  have hmonic_bij : Polynomial.monicPolysOfNatDegree Fq k =
      (degLtFinset Fq k).map ⟨fun h : Fq[X] ↦ X ^ k + h, add_right_injective (X ^ k)⟩ := by
    ext g
    rw [mem_monicPolysOfNatDegree, Finset.mem_map]
    refine ⟨fun ⟨hgm, hgd⟩ ↦ ?_, ?_⟩
    · have hsub_lt : (g - X ^ k).degree < (k : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub, coeff_X_pow]
        rcases eq_or_lt_of_le hm with rfl | hgt
        · simp [← hgd, hgm.leadingCoeff]
        · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hgd ▸ hgt)]
      exact ⟨g - X ^ k, mem_degLtFinset.mpr hsub_lt, add_sub_cancel _ _⟩
    · rintro ⟨h, hh, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      have hh_lt : h.degree < (X ^ k : Fq[X]).degree := by
        rw [degree_X_pow]; exact mem_degLtFinset.mp hh
      exact ⟨(monic_X_pow k).add_of_left hh_lt, by
        rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hh_lt),
          natDegree_X_pow]⟩
  have hlhs : star (charShellSum χ k) * polyGaussSum ψ₀ χ =
      ∑ h ∈ degLtFinset Fq k,
        ∑ x : Fq[X] ⧸ Ideal.span {R}, χ x * resAddCharQuot R ψ₀ (π (X ^ k + h) * x) := by
    rw [charShellSum, hmonic_bij, Finset.sum_map, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hshift := polyGaussSum_mulShift hR ψ₀ hχ (X ^ k + h)
    rw [finsum_eq_sum_of_fintype] at hshift
    exact hshift.symm
  rw [hlhs, Finset.sum_comm, ← Equiv.sum_comp (degLtQuotEquiv hR)]
  have hterm_r : ∀ r : degLtFinset Fq d,
      (∑ h ∈ degLtFinset Fq k,
        χ (degLtQuotEquiv hR r) * resAddCharQuot R ψ₀ (π (X ^ k + h) * degLtQuotEquiv hR r)) =
      if r.1.degree < ((d - k : ℕ) : WithBot ℕ) then
        (Nat.card Fq : ℂ) ^ k * (evalChar χ r.1 * resAddChar R ψ₀ (r.1 * X ^ k))
      else 0 := fun r ↦ by
    have hr_deg : r.1.degree < R.degree := by
      rw [Polynomial.degree_eq_natDegree hR.ne_zero]; exact mem_degLtFinset.mp r.2
    have hinner : ∀ h ∈ degLtFinset Fq k,
        χ (degLtQuotEquiv hR r) * resAddCharQuot R ψ₀ (π (X ^ k + h) * degLtQuotEquiv hR r) =
          (evalChar χ r.1 * resAddChar R ψ₀ (r.1 * X ^ k)) * resAddChar R ψ₀ (r.1 * h) :=
      fun h _ ↦ by
        rw [degLtQuotEquiv_apply]
        have hmul : π (X ^ k + h) * π r.1 = π (r.1 * X ^ k + r.1 * h) := by
          rw [← map_mul]; congr 1; ring
        rw [hmul, resAddCharQuot_mk hR, resAddChar_add hR, evalChar_def, mul_assoc]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      sum_degLtFinset_resAddChar hR hd hψ₀ (by omega) hr_deg]
    split_ifs <;> ring
  simp_rw [hterm_r]
  have hcoe : (∑ r : degLtFinset Fq d,
      if r.1.degree < ((d - k : ℕ) : WithBot ℕ) then
        (Nat.card Fq : ℂ) ^ k * (evalChar χ r.1 * resAddChar R ψ₀ (r.1 * X ^ k))
      else 0) =
      ∑ r ∈ degLtFinset Fq d,
        if r.degree < ((d - k : ℕ) : WithBot ℕ) then
          (Nat.card Fq : ℂ) ^ k * (evalChar χ r * resAddChar R ψ₀ (r * X ^ k))
        else 0 :=
    Finset.sum_coe_sort (degLtFinset Fq d) fun r ↦
      if r.degree < ((d - k : ℕ) : WithBot ℕ) then
        (Nat.card Fq : ℂ) ^ k * (evalChar χ r * resAddChar R ψ₀ (r * X ^ k))
      else 0
  rw [hcoe]
  have hrestrict : (∑ r ∈ degLtFinset Fq d,
      if r.degree < ((d - k : ℕ) : WithBot ℕ) then
        (Nat.card Fq : ℂ) ^ k * (evalChar χ r * resAddChar R ψ₀ (r * X ^ k))
      else 0) =
      (Nat.card Fq : ℂ) ^ k *
        ∑ r ∈ degLtFinset Fq (d - k), evalChar χ r * resAddChar R ψ₀ (r * X ^ k) := by
    rw [Finset.mul_sum]
    have hdk_le : d - k ≤ d := Nat.sub_le d k
    have hsub : degLtFinset Fq (d - k) ⊆ degLtFinset Fq d := fun r hr ↦
      mem_degLtFinset.mpr ((mem_degLtFinset.mp hr).trans_le (WithBot.coe_le_coe.mpr hdk_le))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ ite_eq_left (mem_degLtFinset.mp hr)
    · intro r _ hrn
      exact ite_eq_right (mt mem_degLtFinset.mpr hrn)
  rw [hrestrict]
  have h0 : evalChar χ 0 * resAddChar R ψ₀ (0 * X ^ k) = 0 := by
    have hn0 : ¬ IsCoprime R 0 := fun hc ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hc); omega
    rw [(evalChar_eq_zero_iff χ 0).mpr hn0, zero_mul]
  rw [sum_degLtFinset_of_map_zero (d - k) h0]
  have hodd_sum : ∑ a ∈ unitsFinset Fq, evalChar χ (C (a : Fq)) = 0 := by
    rw [isOddChar_def, isEvenChar_def] at hodd
    push Not at hodd
    obtain ⟨c₀, hc₀, hχc₀⟩ := hodd
    let u₀ : Fqˣ := Units.mk0 c₀ hc₀
    let T := ∑ a ∈ unitsFinset Fq, evalChar χ (C (a : Fq))
    have hT : T = evalChar χ (C c₀) * T := by
      dsimp only [T]
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a _ ↦ u₀ * a) (fun a _ ↦ mem_unitsFinset _)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun a _ ↦ ⟨u₀⁻¹ * a, mem_unitsFinset _, by simp⟩) fun a _ ↦ ?_
      rw [Units.val_mul, C.map_mul, evalChar_mul]; rfl
    have hz : (evalChar χ (C c₀) - 1) * T = 0 := by linear_combination -hT
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hχc₀)
  have hdk_eq : d - k = (d - 1 - k) + 1 := by omega
  rw [hdk_eq, Finset.sum_range_succ]
  have hlow_zero : (∑ m ∈ Finset.range (d - 1 - k), ∑ a ∈ unitsFinset Fq,
      ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
        evalChar χ (C (a : Fq) * f) * resAddChar R ψ₀ (C (a : Fq) * f * X ^ k)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt := Finset.mem_range.mp hm
    have hcongr_af : ∀ a ∈ unitsFinset Fq,
        (∑ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
          evalChar χ (C (a : Fq) * f) * resAddChar R ψ₀ (C (a : Fq) * f * X ^ k)) =
        evalChar χ (C (a : Fq)) * charShellSum χ m := fun a _ ↦ by
      have hterm_f : ∀ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
          evalChar χ (C (a : Fq) * f) * resAddChar R ψ₀ (C (a : Fq) * f * X ^ k) =
            evalChar χ (C (a : Fq)) * evalChar χ f := fun f hf ↦ by
        obtain ⟨hfm, hfd⟩ := (mem_monicPolysOfNatDegree m).mp hf
        have hp0 : C (a : Fq) * f * X ^ k ≠ 0 :=
          mul_ne_zero (mul_ne_zero (C_ne_zero.mpr a.ne_zero) hfm.ne_zero) (pow_ne_zero k X_ne_zero)
        have hp_nat : (C (a : Fq) * f * X ^ k).natDegree < d - 1 := by
          rw [Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr a.ne_zero) hfm.ne_zero)
            (pow_ne_zero k X_ne_zero), Polynomial.natDegree_C_mul a.ne_zero, hfd, natDegree_X_pow]
          omega
        have hp_mod : (C (a : Fq) * f * X ^ k) %ₘ R = C (a : Fq) * f * X ^ k := by
          refine (Polynomial.modByMonic_eq_self_iff hR).mpr ?_
          rw [Polynomial.degree_eq_natDegree hR.ne_zero, Polynomial.degree_eq_natDegree hp0,
            Nat.cast_lt]
          omega
        rw [resAddChar_def, hp_mod, Polynomial.coeff_eq_zero_of_natDegree_lt hp_nat,
          AddChar.map_zero_eq_one, mul_one, evalChar_mul]
      rw [Finset.sum_congr rfl hterm_f, ← Finset.mul_sum, charShellSum]
    rw [Finset.sum_congr rfl hcongr_af, ← Finset.sum_mul, hodd_sum, zero_mul]
  rw [hlow_zero, zero_add]
  have htop : (∑ a ∈ unitsFinset Fq,
      ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq (d - 1 - k),
        evalChar χ (C (a : Fq) * f) * resAddChar R ψ₀ (C (a : Fq) * f * X ^ k)) =
      tauConst ψ₀ χ * charShellSum χ (d - 1 - k) := by
    have hcongr_a : ∀ a ∈ unitsFinset Fq,
        (∑ f ∈ Polynomial.monicPolysOfNatDegree Fq (d - 1 - k),
          evalChar χ (C (a : Fq) * f) * resAddChar R ψ₀ (C (a : Fq) * f * X ^ k)) =
        (evalChar χ (C (a : Fq)) * ψ₀ (a : Fq)) * charShellSum χ (d - 1 - k) := fun a _ ↦ by
      have hterm_f : ∀ f ∈ Polynomial.monicPolysOfNatDegree Fq (d - 1 - k),
          evalChar χ (C (a : Fq) * f) * resAddChar R ψ₀ (C (a : Fq) * f * X ^ k) =
            (evalChar χ (C (a : Fq)) * ψ₀ (a : Fq)) * evalChar χ f := fun f hf ↦ by
        obtain ⟨hfm, hfd⟩ := (mem_monicPolysOfNatDegree (d - 1 - k)).mp hf
        have hfx_m : (f * X ^ k).Monic := hfm.mul (monic_X_pow k)
        have hfx_d : (f * X ^ k).natDegree = d - 1 := by
          rw [hfm.natDegree_mul (monic_X_pow k), hfd, natDegree_X_pow]; omega
        have hp_eq : C (a : Fq) * f * X ^ k = C (a : Fq) * (f * X ^ k) := by ring
        have hp0 : C (a : Fq) * (f * X ^ k) ≠ 0 :=
          mul_ne_zero (C_ne_zero.mpr a.ne_zero) hfx_m.ne_zero
        have hp_mod : (C (a : Fq) * (f * X ^ k)) %ₘ R = C (a : Fq) * (f * X ^ k) := by
          refine (Polynomial.modByMonic_eq_self_iff hR).mpr ?_
          rw [Polynomial.degree_eq_natDegree hR.ne_zero, Polynomial.degree_eq_natDegree hp0,
            Polynomial.natDegree_C_mul a.ne_zero, hfx_d, Nat.cast_lt]
          omega
        have hp_coeff : (C (a : Fq) * (f * X ^ k)).coeff (d - 1) = (a : Fq) := by
          rw [coeff_C_mul, ← hfx_d, Polynomial.coeff_natDegree, hfx_m.leadingCoeff, mul_one]
        rw [hp_eq, resAddChar_def, hp_mod, hp_coeff, evalChar_mul]; ring
      rw [Finset.sum_congr rfl hterm_f, ← Finset.mul_sum, charShellSum]
    rw [Finset.sum_congr rfl hcongr_a, ← Finset.sum_mul, tauConst]
  rw [htop, mul_assoc]

/-- **Exact functional equation for odd primitive Dirichlet characters**: for monic `R` of degree
`1 ≤ R.natDegree` and any odd primitive character `χ` modulo `R`, `(‖dirichletL χ (1 / 2)‖ ^ 2 : ℂ)`
equals `2 * afeDoubleSum χ R.natDegree - afeSliceSum χ (R.natDegree - 1)`. -/
theorem norm_sq_dirichletL_half_of_isOddChar {R : Fq[X]} (hR : R.Monic) (hd : 1 ≤ R.natDegree)
    {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) (hodd : IsOddChar χ) :
    ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      2 * afeDoubleSum χ R.natDegree - afeSliceSum χ (R.natDegree - 1) := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one (Fq := Fq)
  let d := R.natDegree
  let G := polyGaussSum ψ₀ χ
  let τ := tauConst ψ₀ χ
  have hG_norm : G * star G = (Nat.card Fq : ℂ) ^ d := by
    dsimp only [G]
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_polyGaussSum_sq hR hd hψ₀ hχ, hR.polyNorm, Complex.ofReal_natCast, Nat.cast_pow]
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hG0 : G ≠ 0 := fun h0 ↦ pow_ne_zero d hq0 (by rw [← hG_norm, h0, zero_mul])
  have hd0 := odd_charShellSum_duality hR hd hψ₀ hχ hodd (k := 0) (by omega)
  rw [charShellSum_zero, star_one, one_mul, pow_zero, one_mul, Nat.sub_zero] at hd0
  have hτ0 : τ ≠ 0 := fun h0 ↦ hG0 <| by
    change polyGaussSum ψ₀ χ = _; rw [hd0]; change τ * _ = _; rw [h0, zero_mul]
  have hdd1 := odd_charShellSum_duality hR hd hψ₀ hχ hodd (k := d - 1) (by omega)
  rw [Nat.sub_self, charShellSum_zero, mul_one] at hdd1
  have hcd1_sq : charShellSum χ (d - 1) * star (charShellSum χ (d - 1)) =
      (Nat.card Fq : ℂ) ^ (d - 1) := by
    refine mul_left_cancel₀ hτ0 ?_
    calc τ * (charShellSum χ (d - 1) * star (charShellSum χ (d - 1)))
      _ = star (charShellSum χ (d - 1)) * (τ * charShellSum χ (d - 1)) := by ring
      _ = star (charShellSum χ (d - 1)) * G := by rw [← hd0]
      _ = τ * (Nat.card Fq : ℂ) ^ (d - 1) := by rw [hdd1]; ring
  have hτ_norm : τ * star τ = (Nat.card Fq : ℂ) := by
    refine mul_right_cancel₀ (pow_ne_zero (d - 1) hq0) ?_
    calc (τ * star τ) * (Nat.card Fq : ℂ) ^ (d - 1)
      _ = (τ * star τ) * (charShellSum χ (d - 1) * star (charShellSum χ (d - 1))) := by
            rw [← hcd1_sq]
      _ = (τ * charShellSum χ (d - 1)) * star (τ * charShellSum χ (d - 1)) := by
            rw [star_mul]; ring
      _ = G * star G := by rw [← hd0]
      _ = (Nat.card Fq : ℂ) ^ d := hG_norm
      _ = (Nat.card Fq : ℂ) * (Nat.card Fq : ℂ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  let v : ℕ → ℂ := fun j ↦ charShellSum χ j / (sqCard Fq : ℂ) ^ j
  have hsqc0 : (sqCard Fq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqCard_pos.ne'
  have hq_sqc : (Nat.card Fq : ℂ) = (sqCard Fq : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sqCard_sq, Complex.ofReal_natCast]
  have hsym : ∀ j < d, ∀ l < d, v j * star (v l) = v (d - 1 - l) * star (v (d - 1 - j)) := by
    intro j hj l hl
    have hj' := congrArg star (odd_charShellSum_duality hR hd hψ₀ hχ hodd (k := j) (by omega))
    have hl' := odd_charShellSum_duality hR hd hψ₀ hχ hodd (k := l) (by omega)
    have hsq' : star ((Nat.card Fq : ℂ) ^ j) = (Nat.card Fq : ℂ) ^ j := by
      rw [← Nat.cast_pow, RCLike.star_def, Complex.conj_natCast]
    rw [star_mul, star_star, star_mul, star_mul, hsq'] at hj'
    have hprod : charShellSum χ j * star (charShellSum χ l) * (Nat.card Fq : ℂ) ^ d =
        (Nat.card Fq : ℂ) ^ (j + l + 1) *
          (charShellSum χ (d - 1 - l) * star (charShellSum χ (d - 1 - j))) := by
      calc charShellSum χ j * star (charShellSum χ l) * (Nat.card Fq : ℂ) ^ d
        _ = (charShellSum χ j * star G) * (star (charShellSum χ l) * G) := by
              rw [← hG_norm]; ring
        _ = (star G * charShellSum χ j) * (star (charShellSum χ l) * G) := by ring
        _ = (star (charShellSum χ (d - 1 - j)) * (star τ * (Nat.card Fq : ℂ) ^ j)) *
              ((Nat.card Fq : ℂ) ^ l * τ * charShellSum χ (d - 1 - l)) := by rw [hj', hl']
        _ = (Nat.card Fq : ℂ) ^ j * (Nat.card Fq : ℂ) ^ l * (τ * star τ) *
              (charShellSum χ (d - 1 - l) * star (charShellSum χ (d - 1 - j))) := by ring
        _ = (Nat.card Fq : ℂ) ^ (j + l + 1) *
              (charShellSum χ (d - 1 - l) * star (charShellSum χ (d - 1 - j))) := by
              rw [hτ_norm, ← pow_add, ← pow_succ]
    rw [hq_sqc, ← pow_mul, ← pow_mul] at hprod
    have hprod_sqc : charShellSum χ j * star (charShellSum χ l) *
          (sqCard Fq : ℂ) ^ (2 * d - 2 - j - l) =
        charShellSum χ (d - 1 - l) * star (charShellSum χ (d - 1 - j)) *
          (sqCard Fq : ℂ) ^ (j + l) := by
      refine mul_right_cancel₀ (pow_ne_zero (j + l + 2) hsqc0) ?_
      have he1 : (2 * d - 2 - j - l) + (j + l + 2) = 2 * d := by omega
      have he2 : (j + l) + (j + l + 2) = 2 * (j + l + 1) := by omega
      calc charShellSum χ j * star (charShellSum χ l) *
            (sqCard Fq : ℂ) ^ (2 * d - 2 - j - l) * (sqCard Fq : ℂ) ^ (j + l + 2)
        _ = charShellSum χ j * star (charShellSum χ l) * (sqCard Fq : ℂ) ^ (2 * d) := by
              rw [mul_assoc, ← pow_add, he1]
        _ = (sqCard Fq : ℂ) ^ (2 * (j + l + 1)) *
              (charShellSum χ (d - 1 - l) * star (charShellSum χ (d - 1 - j))) := hprod
        _ = charShellSum χ (d - 1 - l) * star (charShellSum χ (d - 1 - j)) *
              (sqCard Fq : ℂ) ^ (j + l) * (sqCard Fq : ℂ) ^ (j + l + 2) := by
              rw [mul_assoc, ← pow_add, he2]; ring
    dsimp only [v]
    have hstar_pow : ∀ m : ℕ, star ((sqCard Fq : ℂ) ^ m) = (sqCard Fq : ℂ) ^ m := fun m ↦ by
      rw [← Complex.ofReal_pow, RCLike.star_def, Complex.conj_ofReal]
    rw [star_div₀, star_div₀, hstar_pow, hstar_pow, div_mul_div_comm, div_mul_div_comm,
      ← pow_add, ← pow_add]
    have hsub_idx : (d - 1 - l) + (d - 1 - j) = 2 * d - 2 - j - l := by omega
    rw [hsub_idx, div_eq_div_iff (pow_ne_zero _ hsqc0) (pow_ne_zero _ hsqc0)]
    exact hprod_sqc
  have hrefl := norm_sq_sum_of_symm_slice hd hsym
  have hL : ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range d, v j) * star (∑ j ∈ Finset.range d, v j) := by
    have hmul : dirichletL χ (1 / 2 : ℂ) * star (dirichletL χ (1 / 2 : ℂ)) =
        ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hmul, dirichletL_half_eq_sum_charShellSum hR hd hχ]
  have hslice_eq : ∀ z : ℕ, seqSlice v R.natDegree z = afeSliceSum χ z := fun z ↦
    (afeSliceSum_eq_sum_charShellSum χ z).symm
  have hhrefl : (∑ j ∈ Finset.range d, v j) * star (∑ j ∈ Finset.range d, v j) =
      2 * afeDoubleSum χ d - afeSliceSum χ (d - 1) := by
    rw [hrefl]; simp_rw [hslice_eq]; rw [← afeDoubleSum_def]
  exact hL.trans hhrefl

/-- Real-valued form of `norm_sq_dirichletL_half_of_isOddChar`. -/
theorem norm_sq_dirichletL_half_re_of_isOddChar {R : Fq[X]} (hR : R.Monic) (hd : 1 ≤ R.natDegree)
    {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) (hodd : IsOddChar χ) :
    ‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 =
      2 * (afeDoubleSum χ R.natDegree).re - (afeSliceSum χ (R.natDegree - 1)).re := by
  have h := congrArg Complex.re (norm_sq_dirichletL_half_of_isOddChar hR hd hχ hodd)
  rw [Complex.ofReal_re, Complex.sub_re, Complex.mul_re] at h
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  rw [h2re, h2im, zero_mul, sub_zero] at h
  exact h

private theorem even_partialShellSum_duality {R : Fq[X]} (hR : R.Monic) (hd : 1 ≤ R.natDegree)
    {ψ₀ : AddChar Fq ℂ} (hψ₀ : ψ₀ ≠ 1) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ)
    (hev : IsEvenChar χ) {k : ℕ} (hk : k ≤ R.natDegree) :
    (∑ m ∈ Finset.range k, star (charShellSum χ m)) * polyGaussSum ψ₀ χ =
      (Nat.card Fq : ℂ) ^ k * ∑ m ∈ Finset.range (R.natDegree - k), charShellSum χ m := by
  classical
  let d := R.natDegree
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_of_ne_zero hR.ne_zero
  let _ : Fintype (Fq[X] ⧸ Ideal.span {R}) := Fintype.ofFinite _
  let π := Ideal.Quotient.mk (Ideal.span {R})
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hqm1_ne : ((Nat.card Fq - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0_eval : evalChar χ 0 = 0 := by
    refine (evalChar_eq_zero_iff χ 0).mpr fun hc ↦ ?_
    have := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hc); omega
  have hlhs_sum : (∑ g ∈ degLtFinset Fq k, star (evalChar χ g) * polyGaussSum ψ₀ χ) =
      ((Nat.card Fq - 1 : ℕ) : ℂ) *
        ((∑ m ∈ Finset.range k, star (charShellSum χ m)) * polyGaussSum ψ₀ χ) := by
    rw [sum_degLtFinset_of_map_zero k (by rw [h0_eval, star_zero, zero_mul])]
    have hcongr_m : ∀ m ∈ Finset.range k,
        (∑ a ∈ unitsFinset Fq, ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
          star (evalChar χ (C (a : Fq) * f)) * polyGaussSum ψ₀ χ) =
        ((Nat.card Fq - 1 : ℕ) : ℂ) * (star (charShellSum χ m) * polyGaussSum ψ₀ χ) :=
      fun m _ ↦ by
        have hcongr_a : ∀ a ∈ unitsFinset Fq,
            (∑ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
              star (evalChar χ (C (a : Fq) * f)) * polyGaussSum ψ₀ χ) =
            star (charShellSum χ m) * polyGaussSum ψ₀ χ := fun a _ ↦ by
          have hcongr_f : ∀ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
              star (evalChar χ (C (a : Fq) * f)) * polyGaussSum ψ₀ χ =
                star (evalChar χ f) * polyGaussSum ψ₀ χ := fun f _ ↦ by
            rw [evalChar_mul, hev (a : Fq) a.ne_zero, one_mul]
          rw [Finset.sum_congr rfl hcongr_f, ← Finset.sum_mul, ← star_sum, charShellSum]
        rw [Finset.sum_congr rfl hcongr_a, Finset.sum_const, card_unitsFinset, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hcongr_m, ← Finset.mul_sum, ← Finset.sum_mul]
  have hrhs_sum : (∑ g ∈ degLtFinset Fq k,
      ∑ x : Fq[X] ⧸ Ideal.span {R}, χ x * resAddCharQuot R ψ₀ (π g * x)) =
      ((Nat.card Fq - 1 : ℕ) : ℂ) *
        ((Nat.card Fq : ℂ) ^ k * ∑ m ∈ Finset.range (d - k), charShellSum χ m) := by
    rw [Finset.sum_comm, ← Equiv.sum_comp (degLtQuotEquiv hR)]
    have hterm_r : ∀ r : degLtFinset Fq d,
        (∑ g ∈ degLtFinset Fq k, χ (degLtQuotEquiv hR r) *
          resAddCharQuot R ψ₀ (π g * degLtQuotEquiv hR r)) =
        if r.1.degree < ((d - k : ℕ) : WithBot ℕ) then
          (Nat.card Fq : ℂ) ^ k * evalChar χ r.1
        else 0 := fun r ↦ by
      have hr_deg : r.1.degree < R.degree := by
        rw [Polynomial.degree_eq_natDegree hR.ne_zero]; exact mem_degLtFinset.mp r.2
      have hinner : ∀ g ∈ degLtFinset Fq k,
          χ (degLtQuotEquiv hR r) * resAddCharQuot R ψ₀ (π g * degLtQuotEquiv hR r) =
            evalChar χ r.1 * resAddChar R ψ₀ (r.1 * g) := fun g _ ↦ by
        rw [degLtQuotEquiv_apply]
        rw [mul_comm (π g), ← map_mul, resAddCharQuot_mk hR, evalChar_def]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
        sum_degLtFinset_resAddChar hR hd hψ₀ hk hr_deg]
      split_ifs <;> ring
    simp_rw [hterm_r]
    have hcoe : (∑ r : degLtFinset Fq d,
        if r.1.degree < ((d - k : ℕ) : WithBot ℕ) then (Nat.card Fq : ℂ) ^ k * evalChar χ r.1
        else 0) =
        ∑ r ∈ degLtFinset Fq d,
          if r.degree < ((d - k : ℕ) : WithBot ℕ) then (Nat.card Fq : ℂ) ^ k * evalChar χ r
          else 0 :=
      Finset.sum_coe_sort (degLtFinset Fq d) fun r ↦
        if r.degree < ((d - k : ℕ) : WithBot ℕ) then (Nat.card Fq : ℂ) ^ k * evalChar χ r else 0
    rw [hcoe]
    have hrestrict : (∑ r ∈ degLtFinset Fq d,
        if r.degree < ((d - k : ℕ) : WithBot ℕ) then (Nat.card Fq : ℂ) ^ k * evalChar χ r else 0) =
        (Nat.card Fq : ℂ) ^ k * ∑ r ∈ degLtFinset Fq (d - k), evalChar χ r := by
      rw [Finset.mul_sum]
      have hdk_le : d - k ≤ d := Nat.sub_le d k
      have hsub : degLtFinset Fq (d - k) ⊆ degLtFinset Fq d := fun r hr ↦
        mem_degLtFinset.mpr ((mem_degLtFinset.mp hr).trans_le (WithBot.coe_le_coe.mpr hdk_le))
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left (mem_degLtFinset.mp hr)
      · intro r _ hrn; exact ite_eq_right (mt mem_degLtFinset.mpr hrn)
    rw [hrestrict, sum_degLtFinset_of_map_zero (d - k) h0_eval]
    have hcongr_m : ∀ m ∈ Finset.range (d - k),
        (∑ a ∈ unitsFinset Fq, ∑ f ∈ Polynomial.monicPolysOfNatDegree Fq m,
          evalChar χ (C (a : Fq) * f)) =
        ((Nat.card Fq - 1 : ℕ) : ℂ) * charShellSum χ m := fun m _ ↦ by
      have hcongr_a : ∀ a ∈ unitsFinset Fq,
          (∑ f ∈ Polynomial.monicPolysOfNatDegree Fq m, evalChar χ (C (a : Fq) * f)) =
          charShellSum χ m := fun a _ ↦ by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [evalChar_mul, hev (a : Fq) a.ne_zero, one_mul]
      rw [Finset.sum_congr rfl hcongr_a, Finset.sum_const, card_unitsFinset, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hcongr_m, ← Finset.mul_sum]
    ring
  have heq : ((Nat.card Fq - 1 : ℕ) : ℂ) *
        ((∑ m ∈ Finset.range k, star (charShellSum χ m)) * polyGaussSum ψ₀ χ) =
      ((Nat.card Fq - 1 : ℕ) : ℂ) *
        ((Nat.card Fq : ℂ) ^ k * ∑ m ∈ Finset.range (d - k), charShellSum χ m) := by
    rw [← hlhs_sum, ← hrhs_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have h := polyGaussSum_mulShift hR ψ₀ hχ g
    rw [finsum_eq_sum_of_fintype] at h
    exact h.symm
  exact mul_left_cancel₀ hqm1_ne heq

omit [Field Fq] [Finite Fq] in
private theorem one_sub_sq_mul_arith_geom {A : Type*} [CommRing A] (x : A) (r : ℕ) :
    (1 - x) ^ 2 * ∑ s ∈ Finset.range (r + 1), ((s : A) + 1) * x ^ s =
      1 - ((r : A) + 2) * x ^ (r + 1) + ((r : A) + 1) * x ^ (r + 2) := by
  induction r with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem even_partial_sum_split
    {R : Fq[X]} (hR : R.Monic) (hd : 2 ≤ R.natDegree) {χ : DirichletCharMod R}
    (hχ : IsPrimitiveChar χ) (hev : IsEvenChar χ) :
    let d := R.natDegree
    let xC : ℂ := ((sqCard Fq)⁻¹ : ℝ)
    let B : ℕ → ℂ := fun j ↦ ∑ m ∈ Finset.range (j + 1), charShellSum χ m
    let β : ℕ → ℂ := fun j ↦ B j / (sqCard Fq : ℂ) ^ j
    dirichletL χ (1 / 2 : ℂ) = (1 - xC) * ∑ j ∈ Finset.range (d - 1), β j := by
  intro d xC B β
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one (Fq := Fq)
  have hd1 : 1 ≤ d := by omega
  have hxC_eq : xC = (sqCard Fq : ℂ)⁻¹ := by dsimp only [xC]; push_cast; rfl
  have hB_top : B (d - 1) = 0 := by
    have h0 := even_partialShellSum_duality hR hd1 hψ₀ hχ hev (k := 0) (by omega)
    rw [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, one_mul, Nat.sub_zero] at h0
    dsimp only [B]; rw [Nat.sub_add_cancel hd1]; exact h0.symm
  rw [dirichletL_half_eq_sum_charShellSum hR hd1 hχ]
  have hterm_c : ∀ k : ℕ, charShellSum χ k / (sqCard Fq : ℂ) ^ k = charShellSum χ k * xC ^ k :=
    fun k ↦ by rw [hxC_eq, inv_pow, div_eq_mul_inv]
  have hterm_β : ∀ j : ℕ, β j = B j * xC ^ j := fun j ↦ by
    dsimp only [β]; rw [hxC_eq, inv_pow, div_eq_mul_inv]
  simp_rw [hterm_c, hterm_β]
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hadd0 : ∑ j ∈ Finset.range (d - 1), B j * xC ^ j =
      ∑ j ∈ Finset.range R.natDegree, B j * xC ^ j := by
    have hr_eq : Finset.range R.natDegree = Finset.range ((d - 1) + 1) := by congr 1; omega
    rw [hr_eq, Finset.sum_range_succ, hB_top, zero_mul, add_zero]
  rw [hadd0]
  have hd_eq : R.natDegree = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
  conv_lhs => rw [hd_eq, Finset.sum_range_succ']
  conv_rhs => arg 1; rw [hd_eq, Finset.sum_range_succ']
  have hB0 : B 0 * xC ^ 0 = charShellSum χ 0 * xC ^ 0 := by
    dsimp only [B]; rw [zero_add, Finset.range_one, Finset.sum_singleton]
  have hdiff : ∀ j : ℕ, B (j + 1) * xC ^ (j + 1) - xC * (B j * xC ^ j) =
      charShellSum χ (j + 1) * xC ^ (j + 1) := fun j ↦ by
    have hBs : B (j + 1) = B j + charShellSum χ (j + 1) := Finset.sum_range_succ _ (j + 1)
    rw [hBs, pow_succ']; ring
  have hsub_sum : (∑ j ∈ Finset.range (d - 1), B (j + 1) * xC ^ (j + 1)) + B 0 * xC ^ 0 -
      ∑ j ∈ Finset.range (d - 1), xC * (B j * xC ^ j) =
      (∑ j ∈ Finset.range (d - 1), (B (j + 1) * xC ^ (j + 1) - xC * (B j * xC ^ j))) +
        B 0 * xC ^ 0 := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub_sum, hB0]
  simp_rw [hdiff]

private theorem even_beta_slice_eq
    {R : Fq[X]} (χ : DirichletCharMod R) {w : ℕ} (hw : w < R.natDegree - 1) :
    let d := R.natDegree
    let xC : ℂ := ((sqCard Fq)⁻¹ : ℝ)
    let B : ℕ → ℂ := fun j ↦ ∑ m ∈ Finset.range (j + 1), charShellSum χ m
    let β : ℕ → ℂ := fun j ↦ B j / (sqCard Fq : ℂ) ^ j
    seqSlice β (d - 1) w =
      ∑ z ∈ Finset.range (w + 1), (((w - z : ℕ) : ℂ) + 1) * xC ^ (w - z) * afeSliceSum χ z := by
  intro d xC B β
  classical
  have hxC_eq : xC = (sqCard Fq : ℂ)⁻¹ := by dsimp only [xC]; push_cast; rfl
  let a : ℕ → ℂ := fun m ↦ charShellSum χ m / (sqCard Fq : ℂ) ^ m
  have hβ_expand : ∀ j : ℕ, β j = ∑ m ∈ Finset.range (j + 1), a m * xC ^ (j - m) := fun j ↦ by
    dsimp only [β, B, a]
    have h1 : ∀ m ∈ Finset.range (j + 1),
        charShellSum χ m / (sqCard Fq : ℂ) ^ m * xC ^ (j - m) =
          charShellSum χ m / (sqCard Fq : ℂ) ^ j := fun m hm ↦ by
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hxC_eq, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add,
        Nat.add_sub_of_le hm_le]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  dsimp only [seqSlice]
  have hstar_xC : ∀ s : ℕ, star (xC ^ s) = xC ^ s := fun s ↦ by
    dsimp only [xC]; rw [← Complex.ofReal_pow, RCLike.star_def, Complex.conj_ofReal]
  let T4 := (((Finset.range (d - 1) ×ˢ Finset.range (d - 1)).filter
    (fun p ↦ p.1 + p.2 = w)).sigma fun p ↦
      Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1))
  have hstep1 : (∑ p ∈ (Finset.range (d - 1) ×ˢ Finset.range (d - 1)).filter
      (fun p ↦ p.1 + p.2 = w), β p.1 * star (β p.2)) =
      ∑ q ∈ T4, (a q.2.1 * star (a q.2.2)) * xC ^ (w - (q.2.1 + q.2.2)) := by
    dsimp only [T4]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ⟨j, l⟩ hjl ↦ ?_
    have hjl_eq : j + l = w := (Finset.mem_filter.mp hjl).2
    rw [hβ_expand j, hβ_expand l, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hprod_sum : (∑ m ∈ Finset.range (j + 1), ∑ n ∈ Finset.range (l + 1),
        a m * xC ^ (j - m) * star (a n * xC ^ (l - n))) =
        ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (l + 1),
          a p.1 * xC ^ (j - p.1) * star (a p.2 * xC ^ (l - p.2)) :=
      (Finset.sum_product (Finset.range (j + 1)) (Finset.range (l + 1))
        (fun p ↦ a p.1 * xC ^ (j - p.1) * star (a p.2 * xC ^ (l - p.2)))).symm
    rw [hprod_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ hmn ↦ ?_
    dsimp only
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmn
    rw [star_mul, hstar_xC]
    have hexp : (j - m) + (l - n) = w - (m + n) := by omega
    calc a m * xC ^ (j - m) * (xC ^ (l - n) * star (a n))
      _ = (a m * star (a n)) * (xC ^ (j - m) * xC ^ (l - n)) := by ring
      _ = (a m * star (a n)) * xC ^ (w - (m + n)) := by rw [← pow_add, hexp]
  rw [hstep1]
  let U4 := (Finset.range (w + 1)).sigma fun z ↦
    ((Finset.range d ×ˢ Finset.range d).filter (fun r ↦ r.1 + r.2 = z)) ×ˢ
      Finset.range (w - z + 1)
  have hbij4 : (∑ q ∈ T4, (a q.2.1 * star (a q.2.2)) * xC ^ (w - (q.2.1 + q.2.2))) =
      ∑ u ∈ U4, (a u.2.1.1 * star (a u.2.1.2)) * xC ^ (w - u.1) := by
    symm
    refine Finset.sum_bij
      (fun u _ ↦ ⟨(u.2.1.1 + u.2.2, u.2.1.2 + (w - u.1 - u.2.2)), (u.2.1.1, u.2.1.2)⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨z, ⟨⟨m, n⟩, s⟩⟩ hu
      simp only [U4, T4, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        Finset.mem_range] at hu ⊢
      omega
    · rintro ⟨z₁, ⟨⟨m₁, n₁⟩, s₁⟩⟩ hu₁ ⟨z₂, ⟨⟨m₂, n₂⟩, s₂⟩⟩ hu₂ heq
      simp only [U4, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        Finset.mem_range] at hu₁ hu₂
      have h1 := congrArg (fun x ↦ x.2.1) heq
      have h2 := congrArg (fun x ↦ x.2.2) heq
      have h3 := congrArg (fun x ↦ x.1.1) heq
      dsimp only at h1 h2 h3
      obtain rfl : m₁ = m₂ := h1
      obtain rfl : n₁ = n₂ := h2
      obtain rfl : z₁ = z₂ := hu₁.2.1.2.symm.trans hu₂.2.1.2
      obtain rfl : s₁ = s₂ := by omega
      rfl
    · rintro ⟨⟨j, l⟩, ⟨m, n⟩⟩ hq
      simp only [T4, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        Finset.mem_range] at hq
      have hm_lt : m < d := by omega
      have hn_lt : n < d := by omega
      have hmn_lt : m + n < w + 1 := by omega
      have hjm_lt : j - m < w - (m + n) + 1 := by omega
      refine ⟨⟨m + n, ⟨(m, n), j - m⟩⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_product]
        exact ⟨Finset.mem_range.mpr hmn_lt,
          ⟨⟨Finset.mem_range.mpr hm_lt, Finset.mem_range.mpr hn_lt⟩, rfl⟩,
          Finset.mem_range.mpr hjm_lt⟩
      · have hln : n + (w - (m + n) - (j - m)) = l := by omega
        have hjm : m + (j - m) = j := by omega
        exact Sigma.ext (Prod.ext hjm hln) (heq_of_eq rfl)
    · rintro ⟨z, ⟨⟨m, n⟩, s⟩⟩ hu
      simp only [U4, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hu
      rw [hu.2.1.2]
  rw [hbij4]
  dsimp only [U4]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_product]
  simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hafe : afeSliceSum χ z =
      ∑ r ∈ (Finset.range d ×ˢ Finset.range d).filter (fun p ↦ p.1 + p.2 = z),
        a r.1 * star (a r.2) := afeSliceSum_eq_sum_charShellSum χ z
  rw [hafe, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Exact functional equation for even primitive Dirichlet characters**: for monic `R` of degree
`2 ≤ R.natDegree` and any even primitive character `χ` modulo `R`,
`(‖dirichletL χ (1 / 2)‖ ^ 2 : ℂ)` equals `∑ z ∈ Finset.range (R.natDegree - 1),
(2 + evenAfeWeight Fq (R.natDegree - 2 - z)) * afeSliceSum χ z`. -/
theorem norm_sq_dirichletL_half_of_isEvenChar {R : Fq[X]} (hR : R.Monic) (hd : 2 ≤ R.natDegree)
    {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) (hev : IsEvenChar χ) :
    ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ z ∈ Finset.range (R.natDegree - 1),
        (((2 + evenAfeWeight Fq (R.natDegree - 2 - z) : ℝ) : ℂ)) * afeSliceSum χ z := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one (Fq := Fq)
  let d := R.natDegree
  have hd1 : 1 ≤ d := by omega
  let G := polyGaussSum ψ₀ χ
  let xC : ℂ := ((sqCard Fq)⁻¹ : ℝ)
  have hsqc0 : (sqCard Fq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqCard_pos.ne'
  have hG_norm : G * star G = (Nat.card Fq : ℂ) ^ d := by
    dsimp only [G]
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_polyGaussSum_sq hR hd1 hψ₀ hχ, hR.polyNorm, Complex.ofReal_natCast, Nat.cast_pow]
  have hq_sqc : (Nat.card Fq : ℂ) = (sqCard Fq : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sqCard_sq, Complex.ofReal_natCast]
  let B : ℕ → ℂ := fun j ↦ ∑ m ∈ Finset.range (j + 1), charShellSum χ m
  have hB_du : ∀ j < d - 1, star (B j) * G = (Nat.card Fq : ℂ) ^ (j + 1) * B (d - 2 - j) := by
    intro j hj
    have h := even_partialShellSum_duality hR hd1 hψ₀ hχ hev (k := j + 1) (by omega)
    rw [← star_sum] at h
    have hidx : d - (j + 1) = d - 2 - j + 1 := by omega
    rw [hidx] at h; exact h
  let β : ℕ → ℂ := fun j ↦ B j / (sqCard Fq : ℂ) ^ j
  have hL_β := even_partial_sum_split hR hd hχ hev
  have hβ_sym : ∀ j < d - 1, ∀ l < d - 1,
      β j * star (β l) = β (d - 2 - l) * star (β (d - 2 - j)) := by
    intro j hj l hl
    have hj' := congrArg star (hB_du j hj)
    have hl' := hB_du l hl
    have hsq' : star ((Nat.card Fq : ℂ) ^ (j + 1)) = (Nat.card Fq : ℂ) ^ (j + 1) := by
      rw [← Nat.cast_pow, RCLike.star_def, Complex.conj_natCast]
    rw [star_mul, star_star, star_mul, hsq'] at hj'
    have hprod : B j * star (B l) * (Nat.card Fq : ℂ) ^ d =
        (Nat.card Fq : ℂ) ^ (j + l + 2) * (B (d - 2 - l) * star (B (d - 2 - j))) := by
      calc B j * star (B l) * (Nat.card Fq : ℂ) ^ d
        _ = (B j * star G) * (star (B l) * G) := by rw [← hG_norm]; ring
        _ = (star G * B j) * (star (B l) * G) := by ring
        _ = (star (B (d - 2 - j)) * (Nat.card Fq : ℂ) ^ (j + 1)) *
              ((Nat.card Fq : ℂ) ^ (l + 1) * B (d - 2 - l)) := by rw [hj', hl']
        _ = (Nat.card Fq : ℂ) ^ (j + 1) * (Nat.card Fq : ℂ) ^ (l + 1) *
              (B (d - 2 - l) * star (B (d - 2 - j))) := by ring
        _ = (Nat.card Fq : ℂ) ^ (j + l + 2) * (B (d - 2 - l) * star (B (d - 2 - j))) := by
              rw [← pow_add, show j + 1 + (l + 1) = j + l + 2 by omega]
    rw [hq_sqc, ← pow_mul, ← pow_mul] at hprod
    have hprod_sqc : B j * star (B l) * (sqCard Fq : ℂ) ^ (2 * d - 4 - j - l) =
        B (d - 2 - l) * star (B (d - 2 - j)) * (sqCard Fq : ℂ) ^ (j + l) := by
      refine mul_right_cancel₀ (pow_ne_zero (j + l + 4) hsqc0) ?_
      have he1 : (2 * d - 4 - j - l) + (j + l + 4) = 2 * d := by omega
      have he2 : (j + l) + (j + l + 4) = 2 * (j + l + 2) := by omega
      calc B j * star (B l) * (sqCard Fq : ℂ) ^ (2 * d - 4 - j - l) * (sqCard Fq : ℂ) ^ (j + l + 4)
        _ = B j * star (B l) * (sqCard Fq : ℂ) ^ (2 * d) := by rw [mul_assoc, ← pow_add, he1]
        _ = (sqCard Fq : ℂ) ^ (2 * (j + l + 2)) * (B (d - 2 - l) * star (B (d - 2 - j))) := hprod
        _ = B (d - 2 - l) * star (B (d - 2 - j)) * (sqCard Fq : ℂ) ^ (j + l) *
              (sqCard Fq : ℂ) ^ (j + l + 4) := by rw [mul_assoc, ← pow_add, he2]; ring
    dsimp only [β]
    have hstar_pow : ∀ m : ℕ, star ((sqCard Fq : ℂ) ^ m) = (sqCard Fq : ℂ) ^ m := fun m ↦ by
      rw [← Complex.ofReal_pow, RCLike.star_def, Complex.conj_ofReal]
    rw [star_div₀, star_div₀, hstar_pow, hstar_pow, div_mul_div_comm, div_mul_div_comm,
      ← pow_add, ← pow_add, show (d - 2 - l) + (d - 2 - j) = 2 * d - 4 - j - l by omega,
      div_eq_div_iff (pow_ne_zero _ hsqc0) (pow_ne_zero _ hsqc0)]
    exact hprod_sqc
  have hrefl := norm_sq_sum_of_symm_slice (N := d - 1) (by omega)
    (fun j hj l hl ↦ by
      have hsub2 : d - 1 - 1 = d - 2 := by omega
      rw [hsub2]
      exact hβ_sym j hj l hl)
  have hd_sub : d - 1 - 1 = d - 2 := by omega
  rw [hd_sub] at hrefl
  have hsplit_sum : 2 * (∑ z ∈ Finset.range (d - 1), seqSlice β (d - 1) z) -
      seqSlice β (d - 1) (d - 2) =
      (∑ w ∈ Finset.range (d - 1), seqSlice β (d - 1) w) +
        (∑ w ∈ Finset.range (d - 2), seqSlice β (d - 1) w) := by
    have hd1_eq : d - 1 = (d - 2) + 1 := by omega
    calc 2 * (∑ z ∈ Finset.range (d - 1), seqSlice β (d - 1) z) - seqSlice β (d - 1) (d - 2)
      _ = 2 * ((∑ w ∈ Finset.range (d - 2), seqSlice β (d - 1) w) + seqSlice β (d - 1) (d - 2)) -
            seqSlice β (d - 1) (d - 2) := by rw [hd1_eq, Finset.sum_range_succ]
      _ = ((∑ w ∈ Finset.range (d - 2), seqSlice β (d - 1) w) + seqSlice β (d - 1) (d - 2)) +
            (∑ w ∈ Finset.range (d - 2), seqSlice β (d - 1) w) := by ring
      _ = (∑ w ∈ Finset.range (d - 1), seqSlice β (d - 1) w) +
            (∑ w ∈ Finset.range (d - 2), seqSlice β (d - 1) w) := by
          rw [← Finset.sum_range_succ, ← hd1_eq]
  rw [hsplit_sum] at hrefl
  have htriangle : ∀ M ≤ d - 1,
      (1 - xC) ^ 2 * (∑ w ∈ Finset.range M, seqSlice β (d - 1) w) =
        ∑ z ∈ Finset.range M,
          (1 - (((M - 1 - z : ℕ) : ℂ) + 2) * xC ^ (M - 1 - z + 1) +
            (((M - 1 - z : ℕ) : ℂ) + 1) * xC ^ (M - 1 - z + 2)) * afeSliceSum χ z := by
    intro M hM
    have hcongr_w : ∀ w ∈ Finset.range M,
        seqSlice β (d - 1) w =
          ∑ z ∈ Finset.range (w + 1), (((w - z : ℕ) : ℂ) + 1) * xC ^ (w - z) * afeSliceSum χ z :=
      fun w hw ↦ even_beta_slice_eq χ (lt_of_lt_of_le (Finset.mem_range.mp hw) hM)
    rw [Finset.sum_congr rfl hcongr_w, Finset.sum_sigma']
    have hswap : (∑ p ∈ (Finset.range M).sigma (fun w ↦ Finset.range (w + 1)),
        (((p.1 - p.2 : ℕ) : ℂ) + 1) * xC ^ (p.1 - p.2) * afeSliceSum χ p.2) =
        ∑ q ∈ (Finset.range M).sigma (fun z ↦ Finset.range (M - 1 - z + 1)),
          (((q.2 : ℕ) : ℂ) + 1) * xC ^ q.2 * afeSliceSum χ q.1 := by
      symm
      refine Finset.sum_bij (fun q _ ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨z, s⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
      · rintro ⟨z₁, s₁⟩ _ ⟨z₂, s₂⟩ _ heq
        have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
        dsimp only at h1 h2
        obtain rfl : z₁ = z₂ := h2
        have hs : s₁ = s₂ := by omega
        subst hs; rfl
      · rintro ⟨w, z⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨z, w - z⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      · rintro ⟨z, s⟩ _; dsimp only; rw [Nat.add_sub_cancel_left]
    rw [hswap]
    have hsig : (∑ q ∈ (Finset.range M).sigma (fun z ↦ Finset.range (M - 1 - z + 1)),
        (((q.2 : ℕ) : ℂ) + 1) * xC ^ q.2 * afeSliceSum χ q.1) =
        ∑ z ∈ Finset.range M, ∑ s ∈ Finset.range (M - 1 - z + 1),
          (((s : ℕ) : ℂ) + 1) * xC ^ s * afeSliceSum χ z :=
      Finset.sum_sigma (Finset.range M) (fun z ↦ Finset.range (M - 1 - z + 1)) _
    rw [hsig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, one_sub_sq_mul_arith_geom]
  have hstar_1x : star (1 - xC) = 1 - xC := by
    dsimp only [xC]; rw [star_sub, star_one, RCLike.star_def, Complex.conj_ofReal]
  have hL_sq : ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (1 - xC) ^ 2 * ((∑ w ∈ Finset.range (d - 1), seqSlice β (d - 1) w) +
        (∑ w ∈ Finset.range (d - 2), seqSlice β (d - 1) w)) := by
    have hmul : dirichletL χ (1 / 2 : ℂ) * star (dirichletL χ (1 / 2 : ℂ)) =
        ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hmul, hL_β, star_mul, hstar_1x]
    calc (1 - xC) * (∑ j ∈ Finset.range (d - 1), β j) *
          (star (∑ j ∈ Finset.range (d - 1), β j) * (1 - xC))
      _ = (1 - xC) ^ 2 * ((∑ j ∈ Finset.range (d - 1), β j) *
            star (∑ j ∈ Finset.range (d - 1), β j)) := by ring
      _ = _ := by rw [hrefl]
  rw [hL_sq, mul_add, htriangle (d - 1) le_rfl, htriangle (d - 2) (by omega)]
  have hd1_eq : d - 1 = (d - 2) + 1 := by omega
  have hlhs_rw : (∑ z ∈ Finset.range (d - 1),
      (1 - (((d - 1 - 1 - z : ℕ) : ℂ) + 2) * xC ^ (d - 1 - 1 - z + 1) +
        (((d - 1 - 1 - z : ℕ) : ℂ) + 1) * xC ^ (d - 1 - 1 - z + 2)) * afeSliceSum χ z) =
      (∑ z ∈ Finset.range (d - 2),
        (1 - (((d - 1 - 1 - z : ℕ) : ℂ) + 2) * xC ^ (d - 1 - 1 - z + 1) +
          (((d - 1 - 1 - z : ℕ) : ℂ) + 1) * xC ^ (d - 1 - 1 - z + 2)) * afeSliceSum χ z) +
      (1 - (((d - 1 - 1 - (d - 2) : ℕ) : ℂ) + 2) * xC ^ (d - 1 - 1 - (d - 2) + 1) +
        (((d - 1 - 1 - (d - 2) : ℕ) : ℂ) + 1) * xC ^ (d - 1 - 1 - (d - 2) + 2)) *
        afeSliceSum χ (d - 2) := by
    rw [hd1_eq, Finset.sum_range_succ]
  have hrhs_rw : (∑ z ∈ Finset.range (d - 1),
      (((2 + evenAfeWeight Fq (d - 2 - z) : ℝ) : ℂ)) * afeSliceSum χ z) =
      (∑ z ∈ Finset.range (d - 2),
        (((2 + evenAfeWeight Fq (d - 2 - z) : ℝ) : ℂ)) * afeSliceSum χ z) +
      (((2 + evenAfeWeight Fq (d - 2 - (d - 2)) : ℝ) : ℂ)) * afeSliceSum χ (d - 2) := by
    rw [hd1_eq, Finset.sum_range_succ]
  rw [hlhs_rw, hrhs_rw]
  have hlow : ∀ z ∈ Finset.range (d - 2),
      (1 - (((d - 1 - 1 - z : ℕ) : ℂ) + 2) * xC ^ (d - 1 - 1 - z + 1) +
        (((d - 1 - 1 - z : ℕ) : ℂ) + 1) * xC ^ (d - 1 - 1 - z + 2)) * afeSliceSum χ z +
      (1 - (((d - 2 - 1 - z : ℕ) : ℂ) + 2) * xC ^ (d - 2 - 1 - z + 1) +
        (((d - 2 - 1 - z : ℕ) : ℂ) + 1) * xC ^ (d - 2 - 1 - z + 2)) * afeSliceSum χ z =
      (((2 + evenAfeWeight Fq (d - 2 - z) : ℝ) : ℂ)) * afeSliceSum χ z := by
    intro z hz
    have hz_lt := Finset.mem_range.mp hz
    let k := d - 2 - z
    have hk1 : d - 1 - 1 - z = k := by omega
    have hk2 : d - 2 - 1 - z + 1 = k := by omega
    have hk3 : d - 2 - 1 - z + 2 = k + 1 := by omega
    have hk_cast : ((d - 2 - 1 - z : ℕ) : ℂ) + 1 = (k : ℂ) := by
      have : (d - 2 - 1 - z) + 1 = k := by omega
      exact_mod_cast this
    have hk_cast2 : ((d - 2 - 1 - z : ℕ) : ℂ) + 2 = (k : ℂ) + 1 := by
      linear_combination hk_cast
    rw [hk1, hk2, hk3, hk_cast, hk_cast2, evenAfeWeight_def]
    dsimp only [xC, sqCard]
    push_cast; ring
  have htop_z : (1 - (((d - 1 - 1 - (d - 2) : ℕ) : ℂ) + 2) *
        xC ^ (d - 1 - 1 - (d - 2) + 1) +
      (((d - 1 - 1 - (d - 2) : ℕ) : ℂ) + 1) *
        xC ^ (d - 1 - 1 - (d - 2) + 2)) * afeSliceSum χ (d - 2) =
      (((2 + evenAfeWeight Fq (d - 2 - (d - 2)) : ℝ) : ℂ)) * afeSliceSum χ (d - 2) := by
    have hz0 : d - 1 - 1 - (d - 2) = 0 := by omega
    rw [hz0, Nat.sub_self, evenAfeWeight_def]
    dsimp only [xC, sqCard]
    push_cast; ring
  calc (∑ z ∈ Finset.range (d - 2), _) + _ + (∑ z ∈ Finset.range (d - 2), _)
    _ = (∑ z ∈ Finset.range (d - 2), (_ + _)) + _ := by
          rw [add_right_comm, ← Finset.sum_add_distrib]
    _ = (∑ z ∈ Finset.range (d - 2),
          (((2 + evenAfeWeight Fq (d - 2 - z) : ℝ) : ℂ)) * afeSliceSum χ z) +
          (((2 + evenAfeWeight Fq (d - 2 - (d - 2)) : ℝ) : ℂ)) * afeSliceSum χ (d - 2) := by
          rw [Finset.sum_congr rfl hlow, htop_z]

/-- Real-valued form of `norm_sq_dirichletL_half_of_isEvenChar`. -/
theorem norm_sq_dirichletL_half_re_of_isEvenChar {R : Fq[X]} (hR : R.Monic) (hd : 2 ≤ R.natDegree)
    {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ) (hev : IsEvenChar χ) :
    ‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 =
      ∑ z ∈ Finset.range (R.natDegree - 1),
        (2 + evenAfeWeight Fq (R.natDegree - 2 - z)) * (afeSliceSum χ z).re := by
  have h := congrArg Complex.re (norm_sq_dirichletL_half_of_isEvenChar hR hd hχ hev)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Difference between `‖dirichletL χ (1/2)‖^2` and `2 * afeDoubleSum χ R.natDegree` for an odd
primitive character `χ`. -/
theorem norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isOddChar {R : Fq[X]} (hR : R.Monic)
    (hd : 1 ≤ R.natDegree) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ)
    (hodd : IsOddChar χ) :
    ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) - 2 * afeDoubleSum χ R.natDegree =
      -afeSliceSum χ (R.natDegree - 1) := by
  rw [norm_sq_dirichletL_half_of_isOddChar hR hd hχ hodd]; ring

/-- Difference between `‖dirichletL χ (1/2)‖^2` and `2 * afeDoubleSum χ R.natDegree` for an even
primitive character `χ`. -/
theorem norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isEvenChar {R : Fq[X]} (hR : R.Monic)
    (hd : 2 ≤ R.natDegree) {χ : DirichletCharMod R} (hχ : IsPrimitiveChar χ)
    (hev : IsEvenChar χ) :
    ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) - 2 * afeDoubleSum χ R.natDegree =
      -2 * afeSliceSum χ (R.natDegree - 1) +
        ∑ z ∈ Finset.range (R.natDegree - 1),
          (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) * afeSliceSum χ z := by
  rw [norm_sq_dirichletL_half_of_isEvenChar hR hd hχ hev, afeDoubleSum_def]
  have hd_eq : R.natDegree = (R.natDegree - 1) + 1 := by omega
  conv_lhs => arg 2; arg 2; rw [hd_eq, Finset.sum_range_succ]
  have hsplit : (∑ z ∈ Finset.range (R.natDegree - 1),
      (((2 + evenAfeWeight Fq (R.natDegree - 2 - z) : ℝ) : ℂ)) * afeSliceSum χ z) =
      2 * (∑ z ∈ Finset.range (R.natDegree - 1), afeSliceSum χ z) +
        ∑ z ∈ Finset.range (R.natDegree - 1),
          (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) * afeSliceSum χ z := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ by push_cast; ring
  rw [hsplit]; ring

private theorem inv_sqCard_bounds :
    0 < (sqCard Fq)⁻¹ ∧ (sqCard Fq)⁻¹ ≤ 3 / 4 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := Fq))
  have hsq_ge : (4 / 3 : ℝ) ^ 2 ≤ sqCard Fq ^ 2 := by rw [sqCard_sq]; linarith
  have hsq_43 : (4 / 3 : ℝ) ≤ sqCard Fq := by
    nlinarith [sqCard_pos (Fq := Fq)]
  refine ⟨inv_pos.mpr sqCard_pos, ?_⟩
  rw [inv_le_comm₀ sqCard_pos (by positivity)]
  linarith

/-- Nonpositivity of `evenAfeWeight Fq k` for every `k : ℕ`. -/
theorem evenAfeWeight_nonpos (k : ℕ) : evenAfeWeight Fq k ≤ 0 := by
  obtain ⟨hx_pos, hx_le⟩ := inv_sqCard_bounds (Fq := Fq)
  rw [evenAfeWeight_def]
  change -((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ k - 2 * (sqCard Fq)⁻¹ ^ (k + 1) +
    ((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ (k + 2) ≤ 0
  have hfact : -((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ k - 2 * (sqCard Fq)⁻¹ ^ (k + 1) +
      ((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ (k + 2) =
      -((sqCard Fq)⁻¹ ^ k * (((k : ℝ) + 1) * (1 - (sqCard Fq)⁻¹ ^ 2) + 2 * (sqCard Fq)⁻¹)) := by
    ring
  rw [hfact, neg_nonpos]
  have hx2 : (sqCard Fq)⁻¹ ^ 2 ≤ 1 := by nlinarith
  exact mul_nonneg (pow_nonneg hx_pos.le k)
    (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))

/-- Pointwise geometric decay bound on `|evenAfeWeight Fq k|`. -/
theorem abs_evenAfeWeight_le (k : ℕ) :
    |evenAfeWeight Fq k| ≤
      2 * ((k : ℝ) + 2) * (((Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹) ^ k := by
  obtain ⟨hx_pos, hx_le⟩ := inv_sqCard_bounds (Fq := Fq)
  rw [abs_of_nonpos (evenAfeWeight_nonpos k), evenAfeWeight_def]
  change -(-((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ k - 2 * (sqCard Fq)⁻¹ ^ (k + 1) +
      ((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ (k + 2)) ≤
    2 * ((k : ℝ) + 2) * (sqCard Fq)⁻¹ ^ k
  have hdiff : 2 * ((k : ℝ) + 2) * (sqCard Fq)⁻¹ ^ k -
      (-(-((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ k - 2 * (sqCard Fq)⁻¹ ^ (k + 1) +
        ((k : ℝ) + 1) * (sqCard Fq)⁻¹ ^ (k + 2))) =
      (sqCard Fq)⁻¹ ^ k * (((k : ℝ) + 1) * (1 + (sqCard Fq)⁻¹ ^ 2) +
        2 * (1 - (sqCard Fq)⁻¹)) := by ring
  have hnn : 0 ≤ (sqCard Fq)⁻¹ ^ k * (((k : ℝ) + 1) * (1 + (sqCard Fq)⁻¹ ^ 2) +
      2 * (1 - (sqCard Fq)⁻¹)) :=
    mul_nonneg (pow_nonneg hx_pos.le k)
      (add_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith))
  linarith

/-- Uniform partial-sum bound `∑ k ∈ Finset.range N, |evenAfeWeight Fq k| ≤ 13`. -/
theorem sum_range_abs_evenAfeWeight_le (N : ℕ) :
    ∑ k ∈ Finset.range N, |evenAfeWeight Fq k| ≤ 13 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨hx_pos, hx_le⟩ := inv_sqCard_bounds (Fq := Fq)
    let x : ℝ := (sqCard Fq)⁻¹
    have hgeom : ∀ r : ℕ, (1 - x) * ∑ k ∈ Finset.range (r + 1), x ^ k = 1 - x ^ (r + 1) := by
      intro r; induction r with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hcongr : ∀ k ∈ Finset.range N,
        |evenAfeWeight Fq k| = (1 - x ^ 2) * (((k : ℝ) + 1) * x ^ k) + 2 * x * x ^ k :=
      fun k _ ↦ by
        rw [abs_of_nonpos (evenAfeWeight_nonpos k), evenAfeWeight_def]
        change -(-((k : ℝ) + 1) * x ^ k - 2 * x ^ (k + 1) + ((k : ℝ) + 1) * x ^ (k + 2)) = _
        ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
    have hm1 : (1 - x) * ((1 - x ^ 2) * ∑ k ∈ Finset.range (r + 1), ((k : ℝ) + 1) * x ^ k +
          2 * x * ∑ k ∈ Finset.range (r + 1), x ^ k) =
        (1 + x) * (1 - ((r : ℝ) + 2) * x ^ (r + 1) + ((r : ℝ) + 1) * x ^ (r + 2)) +
          2 * x * (1 - x ^ (r + 1)) := by
      have h1 := one_sub_sq_mul_arith_geom x r
      have h2 := hgeom r
      calc (1 - x) * ((1 - x ^ 2) * ∑ k ∈ Finset.range (r + 1), ((k : ℝ) + 1) * x ^ k +
              2 * x * ∑ k ∈ Finset.range (r + 1), x ^ k)
        _ = (1 + x) * ((1 - x) ^ 2 * ∑ k ∈ Finset.range (r + 1), ((k : ℝ) + 1) * x ^ k) +
              2 * x * ((1 - x) * ∑ k ∈ Finset.range (r + 1), x ^ k) := by ring
        _ = _ := by rw [h1, h2]
    have hrem1 : 1 - ((r : ℝ) + 2) * x ^ (r + 1) + ((r : ℝ) + 1) * x ^ (r + 2) ≤ 1 := by
      have hrew : 1 - ((r : ℝ) + 2) * x ^ (r + 1) + ((r : ℝ) + 1) * x ^ (r + 2) =
          1 - x ^ (r + 1) - ((r : ℝ) + 1) * x ^ (r + 1) * (1 - x) := by ring
      have hnn1 : 0 ≤ x ^ (r + 1) := pow_nonneg hx_pos.le _
      have hnn2 : 0 ≤ ((r : ℝ) + 1) * x ^ (r + 1) * (1 - x) :=
        mul_nonneg (mul_nonneg (by positivity) hnn1) (by linarith)
      linarith
    have hrem2 : 1 - x ^ (r + 1) ≤ 1 := by linarith [pow_nonneg hx_pos.le (r + 1)]
    have hm_le : (1 - x) * ((1 - x ^ 2) * ∑ k ∈ Finset.range (r + 1), ((k : ℝ) + 1) * x ^ k +
          2 * x * ∑ k ∈ Finset.range (r + 1), x ^ k) ≤ 1 + 3 * x := by
      rw [hm1]
      have h1x : 0 ≤ 1 + x := by linarith
      nlinarith
    have h13 : 1 + 3 * x ≤ 13 * (1 - x) := by linarith
    have hpos1x : 0 < 1 - x := by linarith
    nlinarith

/-- Summability of `|evenAfeWeight Fq k|` over `k : ℕ`. -/
theorem summable_abs_evenAfeWeight : Summable (fun k : ℕ ↦ |evenAfeWeight Fq k|) :=
  summable_of_sum_range_le (fun _ ↦ abs_nonneg _) sum_range_abs_evenAfeWeight_le

/-- Uniform infinite-sum bound `∑' k : ℕ, |evenAfeWeight Fq k| ≤ 13`. -/
theorem tsum_abs_evenAfeWeight_le : (∑' k : ℕ, |evenAfeWeight Fq k|) ≤ 13 :=
  summable_abs_evenAfeWeight.tsum_le_of_sum_range_le sum_range_abs_evenAfeWeight_le

end FunctionalEquation

end Papers.arxiv_2306_08493
