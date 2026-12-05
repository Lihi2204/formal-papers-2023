module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2309_05861.BinaryForms
public import Papers.arxiv_2309_05861.FiberContinuation
public import Papers.arxiv_2309_05861.HalfPlaneLBounds
public import Papers.arxiv_2309_05861.LocalZeta
public import Papers.arxiv_2309_05861.ZetaOrthogonality
public import Papers.arxiv_2309_05861.ZetaTwoVar

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Papers.arxiv_2309_05861.MeromorphicContinuation
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Partial Meromorphic Continuation on `zetaMeroDomain` and All-Degree Convergence

This module completes the positive continuation theory for the two-variable zeta functions
in Eun Hye Lee and Ramin Takloo-Bighash, *"A two variable zeta function associated to the space
of binary forms of degree $d$"* (`main.tex`, `arXiv:2309.05861v1`),
under standard Lean axioms:

1. **Meromorphic continuation to `zetaMeroDomain`**:
   Using `exists_meromorphic_fiberSeries`, `exists_meromorphic_oddSqfCoprimeSeries`, and
   `exists_meromorphic_zetaTwoVar_one_zero` from `MeromorphicContinuation`, we deduce that
   `zetaCoprimeFilter A B D`, `zetaTilde A B`, `zetaCoprime A B`, `zetaSubset A B I`, and
   `zetaTwoVar A B` (for all coprime `A, B : ℤ`) extend meromorphically from the convergence
   quadrant `{1 < s₁.re ∧ 1 < s₂.re}` to
   `zetaMeroDomain = {(1 < s₁.re ∧ 1 < s₂.re) ∨ (2 < s₁.re ∧ 0 < s₂.re) ∨
     (0 < s₁.re ∧ 2 < s₂.re)}`.
2. **All-degree binary-form series `zetaBinaryForm d`**:
   For every degree `d : ℕ`, we prove absolute convergence (`zetaBinaryForm_norm_summable`),
   summability (`zetaBinaryForm_summable`), joint complex analyticity on
   `{1 < s₁.re ∧ 1 < s₂.re}` (`analyticOnNhd_zetaBinaryForm`), and meromorphic continuation to
   `zetaMeroDomain` (`exists_meromorphic_zetaBinaryForm`), together with positivity at
   `(d, s₁, s₂) = (2, 2, 2)`.
3. **Section 2 (lines 401–405) mod-8 reduction witness**:
   `erratum_line405_mod8_counterexample` shows at `(A, B, I) = (45, 1, {5})` (with squarefull
   odd part `A₂ = 9`) that $a_{5 \cdot 1, 45, 1}(2) = 225 / 104 \ne 0 = a_{5 \cdot 17, 45, 1}(2)$
   despite $1 \equiv 17 \pmod 8$, obstructing a naïve reduction to $A = 1$ with mod-$8$ periodic
   coefficients when $A_2 > 1$.

## Main declarations

* `Papers.arxiv_2309_05861.exists_meromorphic_zetaCoprimeFilter`,
  `Papers.arxiv_2309_05861.exists_meromorphic_zetaTilde`,
  `Papers.arxiv_2309_05861.exists_meromorphic_zetaCoprime`,
  `Papers.arxiv_2309_05861.exists_meromorphic_zetaSubset`,
  `Papers.arxiv_2309_05861.exists_meromorphic_zetaTwoVar`.
* `Papers.arxiv_2309_05861.zetaBinaryForm_eq_zero_of_zero`,
  `Papers.arxiv_2309_05861.zetaBinaryForm_norm_summable`,
  `Papers.arxiv_2309_05861.zetaBinaryForm_summable`,
  `Papers.arxiv_2309_05861.analyticOnNhd_zetaBinaryForm`,
  `Papers.arxiv_2309_05861.exists_meromorphic_zetaBinaryForm`,
  `Papers.arxiv_2309_05861.zetaBinaryForm_two_two_two_re_pos`.
* `Papers.arxiv_2309_05861.erratum_line405_mod8_counterexample`.

## Source correspondence

* Proposition 2.3 (partial continuation on `zetaMeroDomain`, lines 380–382):
  `exists_meromorphic_zetaTilde`.
* Inclusion--exclusion subseries `\zeta_{A,B}^I` (lines 388–401):
  `exists_meromorphic_zetaSubset`, `exists_meromorphic_zetaCoprime`,
  `exists_meromorphic_zetaCoprimeFilter`.
* Theorem 2.4 (partial continuation on `zetaMeroDomain`, lines 407–409):
  `exists_meromorphic_zetaTwoVar`.
* Theorem 1.2 (all-degree absolute convergence & partial continuation, lines 88–90):
  `zetaBinaryForm_norm_summable`, `zetaBinaryForm_summable`, `analyticOnNhd_zetaBinaryForm`,
  `exists_meromorphic_zetaBinaryForm`.

## Mathematical notes

* Lines 401–405 (`arXiv:2309.05861v1`): after factoring out `t(I)`, the source asserts that
  `a_{n' t(I), A, B}(s₁)` can be reduced by repeating the process to `A = 1` with coefficients
  `A_n(s₁)` periodic modulo `8`. When the odd squarefull part `A₂` of `A` is nontrivial (`A₂ > 1`),
  primes `p ∣ A₂` remain in `8A / t(I)` and affect the local factors via `(-n B / p)`: for
  `A = 45 = 5 * 3^2`, `B = 1`, `I = {5}`, both `n' = 1` and `n' = 17` satisfy `n' ≡ 1 [MOD 8]` and
  `Nat.Coprime n' (2 * 45)`, yet `aCoeff (5 * 1) 45 1 2 = 225 / 104` while
  `aCoeff (5 * 17) 45 1 2 = 0` (`erratum_line405_mod8_counterexample`). The proof here avoids this
  reduction by continuing each `J ⊆ oddSqfPrimes A` fiber directly via
  `exists_meromorphic_fiberSeries`.
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset Metric Set
open scoped Topology

/-! ### 1. Local Helpers -/

private lemma ne_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  intro rfl
  norm_num at hs

private lemma isOpen_fst_re_gt (a : ℝ) : IsOpen { p : ℂ × ℂ | a < p.1.re } :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)

private lemma isConnected_fst_re_gt (a : ℝ) : IsConnected { p : ℂ × ℂ | a < p.1.re } := by
  have hne : ({ p : ℂ × ℂ | a < p.1.re }).Nonempty := ⟨(((a + 1 : ℝ) : ℂ), 0), by simp⟩
  have hconv : Convex ℝ { p : ℂ × ℂ | a < p.1.re } := by
    intro x hx y hy u v hu hv huv
    rcases lt_or_eq_of_le hu with hu' | rfl
    · change a < (u • x.1 + v • y.1).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h1 : u * a < u * x.1.re := mul_lt_mul_of_pos_left hx hu'
      have h2 : v * a ≤ v * y.1.re := mul_le_mul_of_nonneg_left hy.le hv
      linarith [show u * a + v * a = a by linear_combination a * huv]
    · have hv1 : v = 1 := by linarith
      subst hv1
      simpa using hy
  exact hconv.isConnected hne

private lemma zetaMeroDomain_subset_fst_re_pos :
    zetaMeroDomain ⊆ { p : ℂ × ℂ | 0 < p.1.re } := by
  intro p hp
  dsimp only [Set.mem_ofPred_eq]
  rcases mem_zetaMeroDomain.mp hp with h | h | h <;> linarith [h.1]

private lemma odd_of_coprime_two_mul {n k : ℕ} (h : Nat.Coprime n (2 * k)) : Odd n :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.prime_two.coprime_iff_not_dvd.mp
    (h.coprime_dvd_right (dvd_mul_right 2 k)).symm))

private lemma oddSqfPrimes_prime {A p : ℕ} (hp : p ∈ oddSqfPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma oddSqfulPrimes_prime {A p : ℕ} (hp : p ∈ oddSqfulPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma dvd_oddSqfulRad_iff {A : ℤ} {p : ℕ} (hp : p.Prime) :
    p ∣ oddSqfulRad A ↔ p ∈ oddSqfulPrimes A := by
  rw [oddSqfulRad_def]
  refine ⟨fun hdvd ↦ ?_, fun hmem ↦ Finset.dvd_prod_of_mem id hmem⟩
  obtain ⟨q, hq, hqp⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (oddSqfulPrimes_prime hq)).mp hqp]

private lemma oddSqfulRad_dvd_natAbs {A : ℤ} : oddSqfulRad A ∣ A.natAbs :=
  oddSqfulRad_def A ▸ Finset.prod_primes_dvd A.natAbs (fun _ hp ↦ (oddSqfulPrimes_prime hp).prime)
    fun _ hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma odd_prod_oddSqfPrimes {A : ℤ} {I : Finset ℕ} (hI : I ⊆ oddSqfPrimes A) :
    Odd (∏ q ∈ I, q) :=
  Finset.prod_induction _ (fun k ↦ Odd k) (fun _ _ ha hb ↦ ha.mul hb) odd_one fun _ hq ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hI hq)).1).odd_of_ne_two
      (Finset.mem_filter.mp (hI hq)).2.1

private lemma squarefree_prod_oddSqfPrimes {A : ℤ} {I : Finset ℕ} (hI : I ⊆ oddSqfPrimes A) :
    Squarefree (∏ q ∈ I, q) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hs_sub := Finset.Subset.trans (Finset.subset_insert q s) hI
    have hq_prime := oddSqfPrimes_prime (hI (Finset.mem_insert_self q s))
    rw [Finset.prod_insert hqs, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun r hrs ↦ hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ hqs <|
      (Nat.prime_dvd_prime_iff_eq hq_prime (oddSqfPrimes_prime (hs_sub hrs))).mp hd ▸ hrs,
      hq_prime.squarefree, ih hs_sub⟩

private lemma prod_oddSqfPrimes_coprime_oddSqfulRad {A : ℤ} {I : Finset ℕ}
    (hI : I ⊆ oddSqfPrimes A) : Nat.Coprime (∏ q ∈ I, q) (oddSqfulRad A) :=
  Nat.Coprime.prod_left fun q hq ↦ (oddSqfPrimes_prime (hI hq)).coprime_iff_not_dvd.mpr fun hd ↦ by
    have h1 := (Finset.mem_filter.mp (hI hq)).2.2
    have h2 := (Finset.mem_filter.mp ((dvd_oddSqfulRad_iff (oddSqfPrimes_prime (hI hq))).mp hd)).2.2
    omega

/-! ### 2. Partial Meromorphic Continuation on `zetaMeroDomain` -/

private lemma exists_meromorphic_dirichletZetaN_one {A B : ℤ} (hA : 0 < A)
    (hAB : IsCoprime A B) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = dirichletZetaN 1 A B s₁ := by
  by_cases hB : B = 0
  · subst hB
    obtain rfl := eq_one_of_pos_isCoprime_zero hA hAB
    refine ⟨fun _ ↦ 1, isMeromorphicOn_const 1 isOpen_zetaMeroDomain, fun s₁ _ _ _ ↦ ?_⟩
    exact (dirichletZetaN_one_zero 1 s₁).symm
  · let D₄ : ℤ := -4 * ((1 : ℕ) : ℤ) * B
    have h4D : D₄ ≡ 0 [ZMOD 4] ∨ D₄ ≡ 1 [ZMOD 4] :=
      Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨-B, by dsimp [D₄]; ring⟩)
    have h4D0 : D₄ ≠ 0 := by dsimp [D₄]; exact mul_ne_zero (by norm_num) hB
    let _ : NeZero D₄.natAbs := ⟨Int.natAbs_ne_zero.mpr h4D0⟩
    let χ₄ : DirichletCharacter ℂ D₄.natAbs := TauCeti.kroneckerChar ℂ D₄ h4D h4D0
    let U : Set (ℂ × ℂ) := { p : ℂ × ℂ | 0 < p.1.re }
    let F : ℂ × ℂ → ℂ := fun p ↦
      ((2 * p.1 - 1) * regL (1 : DirichletCharacter ℂ 1) p.1 * corrCoeff 1 A B p.1 *
        regL χ₄ p.1) / ((p.1 - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * p.1))
    have hU_open : IsOpen U := isOpen_fst_re_gt 0
    have hU_conn : IsConnected U := isConnected_fst_re_gt 0
    have hg1_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
        (2 * p.1 - 1) * regL (1 : DirichletCharacter ℂ 1) p.1) :=
      (((differentiable_const 2).fun_mul differentiable_fst).sub
        (differentiable_const 1)).fun_mul ((differentiable_regL _).comp differentiable_fst)
    have hg1_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
        (2 * p.1 - 1) * regL (1 : DirichletCharacter ℂ 1) p.1) U :=
      hg1_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU_open
    have hcorr_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ corrCoeff 1 A B p.1) U := fun p hp ↦
      (analyticOnNhd_corrCoeff 1 A B p.1 hp).comp (g := corrCoeff 1 A B) (f := Prod.fst)
        analyticAt_fst
    have hreg4_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦ regL χ₄ p.1) :=
      (differentiable_regL χ₄).comp differentiable_fst
    have hreg4_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ regL χ₄ p.1) U :=
      hreg4_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU_open
    have hg : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
        (2 * p.1 - 1) * regL (1 : DirichletCharacter ℂ 1) p.1 * corrCoeff 1 A B p.1 *
          regL χ₄ p.1) U :=
      ((hg1_an.mul hcorr_an).mul hreg4_an)
    have hh_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
        (p.1 - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * p.1)) :=
      ((differentiable_fst.sub (differentiable_const 1)).pow 2).fun_mul
        ((differentiable_regL _).comp ((differentiable_const 2).fun_mul differentiable_fst))
    have hh : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
        (p.1 - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * p.1)) U :=
      hh_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU_open
    have hne : ((2 : ℂ) - 1) ^ 2 * regL (1 : DirichletCharacter ℂ 1) (2 * (2 : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (by norm_num)) (regL_ne_zero_of_one_lt_re _ (by norm_num))
    have hmU : IsMeromorphicOn F U :=
      isMeromorphicOn_of_quotient hU_open hU_conn hg hh ⟨(2, 2), by simp [U], hne⟩
    refine ⟨F, hmU.mono isOpen_zetaMeroDomain zetaMeroDomain_subset_fst_re_pos,
      fun s₁ _ hs₁ _ ↦ ?_⟩
    have hs₁_ne : s₁ ≠ 1 := ne_one_of_one_lt_re hs₁
    have h2s₁_re : 1 < (2 * s₁).re := by simp; linarith
    have h2s₁_ne : 2 * s₁ ≠ 1 := ne_one_of_one_lt_re h2s₁_re
    have hζ₂_ne : riemannZeta (2 * s₁) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s₁_re
    rw [dirichletZetaN_eq_mul_LFunction hA hB hAB one_pos odd_one squarefree_one hs₁ h4D h4D0]
    dsimp only [F, χ₄]
    rw [regL_modOne_eq_of_ne_one hs₁_ne, regL_modOne_eq_of_ne_one h2s₁_ne,
      regL_eq_sub_one_mul_of_ne_one _ hs₁_ne]
    field_simp [sub_ne_zero.mpr hs₁_ne, sub_ne_zero.mpr h2s₁_ne, hζ₂_ne]
    ring

/-- Partial meromorphic continuation of `zetaCoprimeFilter A B D` to `zetaMeroDomain`
for `0 < A`, `IsCoprime A B`, and every `D : ℕ`. -/
theorem exists_meromorphic_zetaCoprimeFilter {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B)
    (D : ℕ) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaCoprimeFilter A B D s₁ s₂ := by
  classical
  rcases eq_or_ne D 0 with rfl | hD_ne
  · obtain ⟨F, hF_mero, hF_eq⟩ := exists_meromorphic_dirichletZetaN_one hA hAB
    refine ⟨F, hF_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    rw [hF_eq s₁ s₂ hs₁ hs₂, zetaCoprimeFilter_eq_tsum_dirichletZetaN hA hAB hs₁ hs₂]
    let n₁ : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n 0 } :=
      ⟨1, one_pos, odd_one, squarefree_one, (Nat.coprime_zero_right 1).mpr rfl⟩
    have huniq : ∀ n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n 0 }, n = n₁ :=
      fun n ↦ Subtype.ext ((Nat.coprime_zero_right n.1).mp n.2.2.2.2)
    rw [tsum_eq_single n₁ fun n hn ↦ absurd (huniq n) hn]
    simp [n₁]
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD_ne
    by_cases hB : B = 0
    · subst hB
      obtain rfl := eq_one_of_pos_isCoprime_zero hA hAB
      obtain ⟨F, hF_mero, hF_eq⟩ := exists_meromorphic_oddSqfCoprimeSeries hD_pos
      refine ⟨F, hF_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
      rw [hF_eq s₁ s₂ hs₁ hs₂, zetaCoprimeFilter_eq_tsum_dirichletZetaN hA hAB hs₁ hs₂,
        oddSqfCoprimeSeries_def]
      refine tsum_congr fun n ↦ ?_
      rw [dirichletZetaN_one_zero, one_div, Complex.cpow_neg]
    · let ht_pos_fn : ∀ {I : Finset ℕ}, I ⊆ oddSqfPrimes A → 0 < ∏ q ∈ I, q :=
        fun hI_sub ↦ Finset.prod_pos fun q hq ↦ (oddSqfPrimes_prime (hI_sub hq)).pos
      let ht_cop_fn : ∀ {I : Finset ℕ}, I ⊆ oddSqfPrimes A →
          ∀ n', Nat.Coprime n' (2 * A.natAbs * D) → Nat.Coprime (∏ q ∈ I, q) n' :=
        fun hI_sub n' hn' ↦ Nat.Coprime.prod_left fun q hq ↦ hn'.symm.coprime_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hI_sub hq)).1) 2) D)
      let contI : Finset ℕ → ℂ × ℂ → ℂ := fun I ↦
        if h : I ∈ (oddSqfPrimes A).powerset ∧ Nat.Coprime (∏ q ∈ I, q) D then
          let hI_sub := Finset.mem_powerset.mp h.1
          (exists_meromorphic_fiberSeries hA hB hAB hD_pos (ht_pos_fn hI_sub)
            (odd_prod_oddSqfPrimes hI_sub) (squarefree_prod_oddSqfPrimes hI_sub)
            (ht_cop_fn hI_sub)).choose
        else fun _ ↦ 0
      have hm_contI : ∀ I ∈ (oddSqfPrimes A).powerset, IsMeromorphicOn (contI I) zetaMeroDomain :=
        fun I hI ↦ by
          dsimp only [contI]
          split_ifs with h
          · let hI_sub := Finset.mem_powerset.mp h.1
            exact (exists_meromorphic_fiberSeries hA hB hAB hD_pos (ht_pos_fn hI_sub)
              (odd_prod_oddSqfPrimes hI_sub) (squarefree_prod_oddSqfPrimes hI_sub)
              (ht_cop_fn hI_sub)).choose_spec.1
          · exact isMeromorphicOn_const 0 isOpen_zetaMeroDomain
      refine ⟨fun p ↦ ∑ I ∈ (oddSqfPrimes A).powerset, contI I p,
        isMeromorphicOn_finset_sum _ isOpen_zetaMeroDomain hm_contI, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
      rw [zetaCoprimeFilter_eq_sum_subset hA hAB hs₁ hs₂]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      dsimp only [contI]
      by_cases hcop : Nat.Coprime (∏ q ∈ I, q) D
      · let hI_sub := Finset.mem_powerset.mp hI
        rw [dite_eq_left ⟨hI, hcop⟩, ite_eq_left hcop, ← fiberSeries_def]
        exact (exists_meromorphic_fiberSeries hA hB hAB hD_pos (ht_pos_fn hI_sub)
          (odd_prod_oddSqfPrimes hI_sub) (squarefree_prod_oddSqfPrimes hI_sub)
          (ht_cop_fn hI_sub)).choose_spec.2 s₁ s₂ hs₁ hs₂
      · rw [dite_eq_right (fun h ↦ hcop h.2), ite_eq_right hcop]

/-- Partial meromorphic continuation of `zetaTilde A B` to `zetaMeroDomain` for `0 < A` and
`IsCoprime A B`. -/
theorem exists_meromorphic_zetaTilde {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTilde A B s₁ s₂ := by
  obtain ⟨F, hF_mero, hF_eq⟩ := exists_meromorphic_zetaCoprimeFilter hA hAB (2 * A.natAbs)
  refine ⟨F, hF_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  rw [zetaTilde_eq_zetaCoprimeFilter, hF_eq s₁ s₂ hs₁ hs₂]

/-- Partial meromorphic continuation of `zetaCoprime A B` to `zetaMeroDomain` for `0 < A` and
`IsCoprime A B`. -/
theorem exists_meromorphic_zetaCoprime {A B : ℤ} (hA : 0 < A) (hAB : IsCoprime A B) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaCoprime A B s₁ s₂ := by
  obtain ⟨F, hF_mero, hF_eq⟩ := exists_meromorphic_zetaCoprimeFilter hA hAB 1
  refine ⟨F, hF_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  rw [zetaCoprime_eq_zetaCoprimeFilter_one, hF_eq s₁ s₂ hs₁ hs₂]

private lemma fiber_tsum_eq_dirichletZetaN_local (N : Type) {A B : ℤ} (val : N → ℕ)
    (hA : 0 < A) (hAB : IsCoprime A B) (s₁ s₂ : ℂ) (n : N) :
    (∑' p : (Prod.snd : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N → N) ⁻¹' {n},
        (countQuadCongruence A B p.1.1.1 (val p.1.2) : ℂ) /
          ((p.1.1.1 : ℂ) ^ s₁ * (val p.1.2 : ℂ) ^ s₂)) =
      dirichletZetaN (val n) A B s₁ / (val n : ℂ) ^ s₂ := by
  have hAB_nat : Nat.Coprime A.natAbs B.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd] at hAB
    exact Nat.coprime_iff_gcd_eq_one.mpr hAB
  let e : (Prod.snd : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N → N) ⁻¹' {n} ≃
      { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } :=
    { toFun := fun p ↦ p.1.1, invFun := fun m ↦ ⟨(m, n), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hy⟩ ↦ by cases hy; rfl, right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]
  change (∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
      (countQuadCongruence A B m.1 (val n) : ℂ) / ((m.1 : ℂ) ^ s₁ * (val n : ℂ) ^ s₂)) = _
  rw [tsum_congr (fun _ ↦ show (countQuadCongruence A B _ (val n) : ℂ) /
      ((_ : ℂ) ^ s₁ * (val n : ℂ) ^ s₂) =
      ((countQuadCongruence A B _ (val n) : ℂ) / (_ : ℂ) ^ s₁) / (val n : ℂ) ^ s₂ by ring),
    tsum_div_const, ← dirichletZetaN_eq_tsum_countQuadCongruence hA hAB_nat]

private lemma zetaSubset_eq_sum_fiberSeries {A B : ℤ} {I : Finset ℕ} (hA : 0 < A)
    (hAB : IsCoprime A B) (hI : I ⊆ oddSqfPrimes A) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re)
    (hs₂ : 1 < s₂.re) :
    zetaSubset A B I s₁ s₂ =
      ∑ J ∈ (oddSqfPrimes A).powerset.filter (fun J ↦ I ⊆ J),
        fiberSeries A B 1 (∏ q ∈ J, q) s₁ s₂ := by
  classical
  let N_sub := { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (oddSqfulRad A) ∧
    ∀ q ∈ I, q ∣ n }
  have hsum_dbl := summable_zetaSubset I hA hAB hs₁ hs₂
  have hf_sum : Summable fun n : N_sub ↦ dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
    (hsum_dbl.hasSum.tsum_fiberwise Prod.snd).summable.congr
      (fiber_tsum_eq_dirichletZetaN_local N_sub Subtype.val hA hAB s₁ s₂)
  let fibMap : N_sub → (oddSqfPrimes A).powerset.filter (fun J ↦ I ⊆ J) := fun n ↦
    ⟨(oddSqfPrimes A).filter (· ∣ n.1), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        fun q hq ↦ Finset.mem_filter.mpr ⟨hI hq, n.2.2.2.2.2 q hq⟩⟩⟩
  rw [zetaSubset_eq_tsum_dirichletZetaN I hA hAB hs₁ hs₂,
    ← (hf_sum.hasSum.tsum_fiberwise fibMap).tsum_eq, tsum_fintype,
    ← Finset.sum_coe_sort ((oddSqfPrimes A).powerset.filter (fun J ↦ I ⊆ J))]
  refine Finset.sum_congr rfl fun ⟨J, hJ⟩ _ ↦ ?_
  have hJ_filt := Finset.mem_filter.mp hJ
  have hJ_sub := Finset.mem_powerset.mp hJ_filt.1
  have hIJ : I ⊆ J := hJ_filt.2
  set t : ℕ := ∏ q ∈ J, q
  have ht_pos : 0 < t := Finset.prod_pos fun q hq ↦ (oddSqfPrimes_prime (hJ_sub hq)).pos
  let Fib := fibMap ⁻¹' {⟨J, hJ⟩}
  have hto_spec : ∀ n : Fib, (t ∣ n.1.1) ∧ (0 < n.1.1 / t) ∧ Squarefree (n.1.1 / t) ∧
      Nat.Coprime (n.1.1 / t) (2 * A.natAbs * 1) := fun ⟨n, hn_fib⟩ ↦ by
    have hJ_eq : (oddSqfPrimes A).filter (· ∣ n.1) = J :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp hn_fib)
    have ht_dvd : t ∣ n.1 := Finset.prod_primes_dvd n.1
      (fun q hq ↦ (oddSqfPrimes_prime (hJ_sub hq)).prime)
      fun q hq ↦ (Finset.mem_filter.mp (hJ_eq.symm ▸ hq :
        q ∈ (oddSqfPrimes A).filter (· ∣ n.1))).2
    have hn_eq : t * (n.1 / t) = n.1 := Nat.mul_div_cancel' ht_dvd
    refine ⟨ht_dvd, Nat.div_pos (Nat.le_of_dvd n.2.1 ht_dvd) ht_pos,
      (Nat.squarefree_mul_iff.mp (hn_eq.symm ▸ n.2.2.2.1)).2.2,
      Nat.coprime_of_dvd fun p hp hp_n' hp_2A1 ↦ ?_⟩
    have hp_2A : p ∣ 2 * A.natAbs := by simpa using hp_2A1
    have hp_n : p ∣ n.1 := hp_n'.trans (Nat.div_dvd_of_dvd ht_dvd)
    rcases hp.dvd_mul.mp hp_2A with hp2 | hpA
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2] at hp_n
      exact absurd (even_iff_two_dvd.mpr hp_n) (Nat.not_even_iff_odd.mpr n.2.2.1)
    · by_cases hp2 : p = 2
      · subst hp2; exact absurd (even_iff_two_dvd.mpr hp_n) (Nat.not_even_iff_odd.mpr n.2.2.1)
      · have hp_mem := Nat.mem_primeFactors.mpr ⟨hp, hpA, Int.natAbs_ne_zero.mpr hA.ne'⟩
        have hfac_pos := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hA.ne') hpA
        by_cases h1 : A.natAbs.factorization p = 1
        · exact hp.not_dvd_one (Nat.dvd_one.mpr (Nat.isUnit_iff.mp (n.2.2.2.1 p
            (by simpa [sq] using (hn_eq ▸ sq p ▸ Nat.mul_dvd_mul (Finset.dvd_prod_of_mem id
              (hJ_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, hp2, h1⟩,
                hp_n⟩)) hp_n' : p ^ 2 ∣ n.1)))))
        · exact hp.not_dvd_one (n.2.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hp_n
            ((dvd_oddSqfulRad_iff hp).mpr (Finset.mem_filter.mpr ⟨hp_mem, hp2, by omega⟩)))
  have hinv_spec : ∀ n' : FiberIdx A 1, 0 < t * n'.1 ∧ Odd (t * n'.1) ∧ Squarefree (t * n'.1) ∧
      Nat.Coprime (t * n'.1) (oddSqfulRad A) ∧ (∀ q ∈ I, q ∣ t * n'.1) ∧
      (oddSqfPrimes A).filter (· ∣ t * n'.1) = J := fun n' ↦ by
    have hn'_cop2A : Nat.Coprime n'.1 (2 * A.natAbs) := by simpa using n'.2.2.2
    refine ⟨Nat.mul_pos ht_pos n'.2.1,
      (odd_prod_oddSqfPrimes hJ_sub).mul (odd_of_coprime_two_mul hn'_cop2A),
      Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.prod_left fun q hq ↦
        hn'_cop2A.symm.coprime_dvd_left (dvd_mul_of_dvd_right
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hJ_sub hq)).1) 2),
        squarefree_prod_oddSqfPrimes hJ_sub, n'.2.2.1⟩,
      (prod_oddSqfPrimes_coprime_oddSqfulRad hJ_sub).mul_left (hn'_cop2A.coprime_dvd_right
        (oddSqfulRad_dvd_natAbs.trans (dvd_mul_left A.natAbs 2))),
      fun q hqI ↦ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id (hIJ hqI)) n'.1,
      Finset.ext fun q ↦ ⟨fun h ↦ ?_, fun hqJ ↦ Finset.mem_filter.mpr
        ⟨hJ_sub hqJ, dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hqJ) n'.1⟩⟩⟩
    rcases Finset.mem_filter.mp h with ⟨hq_sqf, hq_dvd⟩
    have hq_prime := oddSqfPrimes_prime hq_sqf
    rcases hq_prime.dvd_mul.mp hq_dvd with hq_t | hq_n'
    · obtain ⟨r, hrJ, hqr⟩ := hq_prime.prime.dvd_finsetProd_iff id |>.mp hq_t
      rwa [(Nat.prime_dvd_prime_iff_eq hq_prime (oddSqfPrimes_prime (hJ_sub hrJ))).mp hqr]
    · exact False.elim (hq_prime.not_dvd_one (hn'_cop2A.gcd_eq_one ▸ Nat.dvd_gcd hq_n'
        (dvd_mul_of_dvd_right
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq_sqf).1) 2)))
  let e : Fib ≃ FiberIdx A 1 :=
    { toFun := fun n ↦ ⟨n.1.1 / t, (hto_spec n).2.1, (hto_spec n).2.2.1, (hto_spec n).2.2.2⟩
      invFun := fun n' ↦ let hs := hinv_spec n'
        ⟨⟨t * n'.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩,
          Set.mem_singleton_iff.mpr (Subtype.ext hs.2.2.2.2.2)⟩
      left_inv := fun n ↦ Subtype.ext (Subtype.ext (Nat.mul_div_cancel' (hto_spec n).1))
      right_inv := fun n' ↦ Subtype.ext (Nat.mul_div_cancel_left n'.1 ht_pos) }
  rw [← e.symm.tsum_eq, fiberSeries_def]
  rfl

/-- Partial meromorphic continuation of the inclusion--exclusion subseries `zetaSubset A B I`
to `zetaMeroDomain` for `0 < A`, `IsCoprime A B`, and `I ⊆ oddSqfPrimes A`. -/
theorem exists_meromorphic_zetaSubset {A B : ℤ} {I : Finset ℕ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hI : I ⊆ oddSqfPrimes A) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaSubset A B I s₁ s₂ := by
  classical
  by_cases hB : B = 0
  · subst hB
    obtain rfl := eq_one_of_pos_isCoprime_zero hA hAB
    have hI_empty : I = ∅ := by
      have hsq : oddSqfPrimes 1 = ∅ := by rw [oddSqfPrimes_def]; simp
      rw [hsq] at hI
      exact Finset.subset_empty.mp hI
    subst hI_empty
    obtain ⟨F, hF_mero, hF_eq⟩ := exists_meromorphic_zetaCoprime (B := 0) one_pos isCoprime_one_left
    refine ⟨F, hF_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    rw [hF_eq s₁ s₂ hs₁ hs₂, zetaCoprime_def, zetaSubset_def]
    have hrad1 : oddSqfulRad 1 = 1 := by
      rw [oddSqfulRad_def, oddSqfulPrimes_def]
      simp
    let e : ({ m : ℕ // 0 < m ∧ Nat.Coprime m (0 : ℤ).natAbs } ×
          { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n }) ≃
        ({ m : ℕ // 0 < m ∧ Nat.Coprime m (0 : ℤ).natAbs } ×
          { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧
            Nat.Coprime n (oddSqfulRad 1) ∧ ∀ q ∈ (∅ : Finset ℕ), q ∣ n }) :=
      Equiv.prodCongr (Equiv.refl _)
        { toFun := fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2, by rw [hrad1]; simp,
            fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
          invFun := fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    exact e.tsum_eq fun p ↦
      (countQuadCongruence 1 0 p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)
  · let ht_pos_fn : ∀ {J : Finset ℕ}, J ⊆ oddSqfPrimes A → 0 < ∏ q ∈ J, q :=
      fun hJ_sub ↦ Finset.prod_pos fun q hq ↦ (oddSqfPrimes_prime (hJ_sub hq)).pos
    let ht_cop_fn : ∀ {J : Finset ℕ}, J ⊆ oddSqfPrimes A →
        ∀ n', Nat.Coprime n' (2 * A.natAbs * 1) → Nat.Coprime (∏ q ∈ J, q) n' :=
      fun hJ_sub n' hn' ↦ Nat.Coprime.prod_left fun q hq ↦ hn'.symm.coprime_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hJ_sub hq)).1) 2) 1)
    let contJ : Finset ℕ → ℂ × ℂ → ℂ := fun J ↦
      if h : J ∈ (oddSqfPrimes A).powerset.filter (fun J ↦ I ⊆ J) then
        let hJ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
        (exists_meromorphic_fiberSeries hA hB hAB one_pos (ht_pos_fn hJ_sub)
          (odd_prod_oddSqfPrimes hJ_sub) (squarefree_prod_oddSqfPrimes hJ_sub)
          (ht_cop_fn hJ_sub)).choose
      else fun _ ↦ 0
    have hm_contJ : ∀ J ∈ (oddSqfPrimes A).powerset.filter (fun J ↦ I ⊆ J),
        IsMeromorphicOn (contJ J) zetaMeroDomain := fun J hJ ↦ by
      dsimp only [contJ]
      rw [dite_eq_left hJ]
      let hJ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
      exact (exists_meromorphic_fiberSeries hA hB hAB one_pos (ht_pos_fn hJ_sub)
        (odd_prod_oddSqfPrimes hJ_sub) (squarefree_prod_oddSqfPrimes hJ_sub)
        (ht_cop_fn hJ_sub)).choose_spec.1
    refine ⟨fun p ↦ ∑ J ∈ (oddSqfPrimes A).powerset.filter (fun J ↦ I ⊆ J), contJ J p,
      isMeromorphicOn_finset_sum _ isOpen_zetaMeroDomain hm_contJ, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    rw [zetaSubset_eq_sum_fiberSeries hA hAB hI hs₁ hs₂]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    dsimp only [contJ]
    rw [dite_eq_left hJ]
    let hJ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    exact (exists_meromorphic_fiberSeries hA hB hAB one_pos (ht_pos_fn hJ_sub)
      (odd_prod_oddSqfPrimes hJ_sub) (squarefree_prod_oddSqfPrimes hJ_sub)
      (ht_cop_fn hJ_sub)).choose_spec.2 s₁ s₂ hs₁ hs₂

private lemma isCoprime_div_of_dvd {A B : ℤ} {δ : ℕ} (hAB : IsCoprime A B) (hδ : δ ∣ B.natAbs) :
    IsCoprime A (B / (δ : ℤ)) := by
  have hδ_int : (δ : ℤ) ∣ B := Int.natCast_dvd.mpr hδ
  have hB_eq : (δ : ℤ) * (B / (δ : ℤ)) = B := Int.mul_ediv_cancel' hδ_int
  obtain ⟨u, v, huv⟩ := hAB
  exact ⟨u, v * (δ : ℤ), by linear_combination huv + v * hB_eq⟩

/-- Partial meromorphic continuation of `zetaTwoVar A B` to `zetaMeroDomain` for all coprime
`A, B : ℤ`. -/
theorem exists_meromorphic_zetaTwoVar {A B : ℤ} (hAB : IsCoprime A B) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTwoVar A B s₁ s₂ := by
  classical
  by_cases hA : 0 < A
  · by_cases hB : B = 0
    · subst hB
      obtain rfl := eq_one_of_pos_isCoprime_zero hA hAB
      exact exists_meromorphic_zetaTwoVar_one_zero
    · let termδ : ℕ → ℂ × ℂ → ℂ := fun δ p ↦
        if h : δ ∈ B.natAbs.divisors ∧ Odd δ ∧ Squarefree δ then
          (δ : ℂ) ^ (1 - p.1 - p.2) *
            (exists_meromorphic_zetaCoprimeFilter hA
              (isCoprime_div_of_dvd hAB (Nat.mem_divisors.mp h.1).1) δ).choose p
        else 0
      have hm_termδ : ∀ δ ∈ B.natAbs.divisors, IsMeromorphicOn (termδ δ) zetaMeroDomain :=
        fun δ hδ ↦ by
          dsimp only [termδ]
          split_ifs with h
          · have hδ_ne : (δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hδ).ne'
            have hpow_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦ (δ : ℂ) ^ (1 - p.1 - p.2)) :=
              (((differentiable_const 1).sub differentiable_fst).sub differentiable_snd).const_cpow
                (Or.inl hδ_ne)
            have hpow_mero : IsMeromorphicOn (fun p : ℂ × ℂ ↦ (δ : ℂ) ^ (1 - p.1 - p.2))
                zetaMeroDomain :=
              isMeromorphicOn_of_analyticOnNhd isOpen_zetaMeroDomain
                (hpow_diff.differentiableOn.analyticOnNhd_of_finiteDimensional
                  isOpen_zetaMeroDomain)
            exact isMeromorphicOn_mul hpow_mero
              (exists_meromorphic_zetaCoprimeFilter hA
                (isCoprime_div_of_dvd hAB (Nat.mem_divisors.mp h.1).1) δ).choose_spec.1
          · exact isMeromorphicOn_const 0 isOpen_zetaMeroDomain
      refine ⟨fun p ↦ ∑ δ ∈ B.natAbs.divisors, termδ δ p,
        isMeromorphicOn_finset_sum _ isOpen_zetaMeroDomain hm_termδ, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
      rw [zetaTwoVar_eq_sum_divisors_zetaCoprimeFilter hA hB hAB hs₁ hs₂]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      dsimp only [termδ]
      by_cases hos : Odd δ ∧ Squarefree δ
      · rw [dite_eq_left ⟨hδ, hos⟩, ite_eq_left hos]
        congr 1
        exact (exists_meromorphic_zetaCoprimeFilter hA
          (isCoprime_div_of_dvd hAB (Nat.mem_divisors.mp hδ).1) δ).choose_spec.2
          s₁ s₂ hs₁ hs₂
      · rw [dite_eq_right (fun h ↦ hos h.2), ite_eq_right hos]
  · refine ⟨fun _ ↦ 0, isMeromorphicOn_const 0 isOpen_zetaMeroDomain, fun s₁ s₂ _ _ ↦ ?_⟩
    exact (zetaTwoVar_eq_zero_of_nonpos (not_lt.mp hA) B s₁ s₂).symm

/-! ### 3. All-Degree Convergence, Holomorphy, and Partial Continuation for `zetaBinaryForm` -/

/-- For degree `d = 0`, the condition `0 ≤ b < 0 * a` is empty, so `zetaBinaryForm 0` vanishes
identically. -/
theorem zetaBinaryForm_eq_zero_of_zero (s₁ s₂ : ℂ) :
    zetaBinaryForm 0 s₁ s₂ = 0 := by
  let _ : IsEmpty { t : ℤ × ℤ × ℤ //
      0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((0 : ℕ) : ℤ) * t.1 ∧
      0 < 2 * ((0 : ℕ) : ℤ) * t.1 * t.2.2 - (((0 : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
      Odd (2 * ((0 : ℕ) : ℤ) * t.1 * t.2.2 - (((0 : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
      Squarefree (2 * ((0 : ℕ) : ℤ) * t.1 * t.2.2 - (((0 : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs } :=
    ⟨fun ⟨(_, b, _), _, hb0, hb_lt, _, _, _⟩ ↦ by
      simp only [Nat.cast_zero, zero_mul] at hb_lt
      omega⟩
  rw [zetaBinaryForm_def]
  exact tsum_empty

private lemma even_binaryFormQuad_eq (k : ℕ) (a b c : ℤ) :
    2 * ((2 * k : ℕ) : ℤ) * a * c - (((2 * k : ℕ) : ℤ) - 1) * b ^ 2 =
      (4 * (k : ℤ)) * a * c - (2 * (k : ℤ) - 1) * b ^ 2 := by
  push_cast
  ring

/-- Absolute summability of the defining series of `zetaBinaryForm d s₁ s₂` on
`{ 1 < s₁.re ∧ 1 < s₂.re }` for every degree `d : ℕ`. -/
theorem zetaBinaryForm_norm_summable (d : ℕ) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (d : ℤ) * t.1 ∧
        0 < 2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2 ∧
        Odd (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2) ∧
        Squarefree (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2).natAbs } ↦
      ‖((t.1.1 : ℂ) ^ s₁ *
        ((2 * (d : ℤ) * t.1.1 * t.1.2.2 - ((d : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹‖ := by
  rcases Nat.even_or_odd d with ⟨k, hk_eq⟩ | hd_odd
  · obtain rfl : d = 2 * k := by omega
    rcases eq_or_ne k 0 with rfl | hk_ne
    · simp only [mul_zero]
      let _ : IsEmpty { t : ℤ × ℤ × ℤ //
          0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((0 : ℕ) : ℤ) * t.1 ∧
          0 < 2 * ((0 : ℕ) : ℤ) * t.1 * t.2.2 - (((0 : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
          Odd (2 * ((0 : ℕ) : ℤ) * t.1 * t.2.2 - (((0 : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
          Squarefree (2 * ((0 : ℕ) : ℤ) * t.1 * t.2.2 - (((0 : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs } :=
        ⟨fun ⟨(_, _, _), _, _, hb_lt, _, _, _⟩ ↦ by simp at hb_lt; omega⟩
      exact Summable.of_finite
    · have hk : 0 < k := Nat.pos_of_ne_zero hk_ne
      have hsum := zetaTwoVar_norm_summable (A := 4 * (k : ℤ)) (B := 2 * (k : ℤ) - 1)
        (by positivity) (isCoprime_four_mul_two_mul_sub_one k) hs₁ hs₂
      let inj : { t : ℤ × ℤ × ℤ //
            0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((2 * k : ℕ) : ℤ) * t.1 ∧
            0 < 2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
            Odd (2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
            Squarefree
              (2 * ((2 * k : ℕ) : ℤ) * t.1 * t.2.2 - (((2 * k : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs } →
          { t : ℤ × ℤ × ℤ //
            0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (4 * (k : ℤ)) * t.1 ∧
            0 < (4 * (k : ℤ)) * t.1 * t.2.2 - (2 * (k : ℤ) - 1) * t.2.1 ^ 2 ∧
            Odd ((4 * (k : ℤ)) * t.1 * t.2.2 - (2 * (k : ℤ) - 1) * t.2.1 ^ 2) ∧
            Squarefree ((4 * (k : ℤ)) * t.1 * t.2.2 - (2 * (k : ℤ) - 1) * t.2.1 ^ 2).natAbs } :=
        fun t ↦ ⟨t.1, t.2.1, t.2.2.1, by
          have hlt : t.1.2.1 < ((2 * k : ℕ) : ℤ) * t.1.1 := t.2.2.2.1
          have hmul : ((2 * k : ℕ) : ℤ) * t.1.1 < (4 * (k : ℤ)) * t.1.1 := by
            push_cast
            nlinarith [t.2.1, show (0 : ℤ) < (k : ℤ) from Int.natCast_pos.mpr hk]
          linarith,
          by rw [← even_binaryFormQuad_eq]; exact t.2.2.2.2.1,
          by rw [← even_binaryFormQuad_eq]; exact t.2.2.2.2.2.1,
          by rw [← even_binaryFormQuad_eq]; exact t.2.2.2.2.2.2⟩
      have hinj : Function.Injective inj := fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
      refine (hsum.comp_injective hinj).congr fun t ↦ ?_
      dsimp only [Function.comp_def, inj]
      rw [← even_binaryFormQuad_eq]
  · let _ : IsEmpty { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (d : ℤ) * t.1 ∧
        0 < 2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2 ∧
        Odd (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2) ∧
        Squarefree (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2).natAbs } := by
      refine ⟨fun ⟨(a, b, c), _, _, _, _, hodd, _⟩ ↦ ?_⟩
      rcases hd_odd with ⟨m, rfl⟩
      have heven :
          Even (2 * ((2 * m + 1 : ℕ) : ℤ) * a * c - (((2 * m + 1 : ℕ) : ℤ) - 1) * b ^ 2) := by
        refine ⟨((2 * m + 1 : ℕ) : ℤ) * a * c - (m : ℤ) * b ^ 2, ?_⟩
        push_cast
        ring
      exact (Int.not_odd_iff_even.mpr heven) hodd
    exact Summable.of_finite

/-- Summability of the defining series of `zetaBinaryForm d s₁ s₂` on
`{ 1 < s₁.re ∧ 1 < s₂.re }` for every degree `d : ℕ`. -/
theorem zetaBinaryForm_summable (d : ℕ) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < (d : ℤ) * t.1 ∧
        0 < 2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2 ∧
        Odd (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2) ∧
        Squarefree (2 * (d : ℤ) * t.1 * t.2.2 - ((d : ℤ) - 1) * t.2.1 ^ 2).natAbs } ↦
      ((t.1.1 : ℂ) ^ s₁ *
        ((2 * (d : ℤ) * t.1.1 * t.1.2.2 - ((d : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ s₂)⁻¹ :=
  (zetaBinaryForm_norm_summable d hs₁ hs₂).of_norm

/-- Joint complex analyticity of `(s₁, s₂) ↦ Z_d(s₁, s₂)` on `{ 1 < s₁.re ∧ 1 < s₂.re }` for
every degree `d : ℕ`. -/
theorem analyticOnNhd_zetaBinaryForm (d : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ zetaBinaryForm d p.1 p.2)
      { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } := by
  rcases Nat.even_or_odd d with ⟨k, hk_eq⟩ | hd_odd
  · obtain rfl : d = 2 * k := by omega
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have heq : (fun p : ℂ × ℂ ↦ zetaBinaryForm (2 * 0) p.1 p.2) = fun _ ↦ 0 := by
        ext p
        exact zetaBinaryForm_eq_zero_of_zero p.1 p.2
      rw [heq]
      exact analyticOnNhd_const
    · exact analyticOnNhd_zetaBinaryForm_even (Nat.pos_of_ne_zero hk_ne)
  · have heq : (fun p : ℂ × ℂ ↦ zetaBinaryForm d p.1 p.2) = fun _ ↦ 0 := by
      ext p
      exact zetaBinaryForm_eq_zero_of_odd hd_odd p.1 p.2
    rw [heq]
    exact analyticOnNhd_const

/-- Partial meromorphic continuation of `zetaBinaryForm d` to `zetaMeroDomain` for every
degree `d : ℕ`. -/
theorem exists_meromorphic_zetaBinaryForm (d : ℕ) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaBinaryForm d s₁ s₂ := by
  rcases Nat.even_or_odd d with ⟨k, hk_eq⟩ | hd_odd
  · obtain rfl : d = 2 * k := by omega
    obtain ⟨F, hF_mero, hF_eq⟩ :=
      exists_meromorphic_zetaTwoVar (isCoprime_four_mul_two_mul_sub_one k)
    refine ⟨fun p ↦ (1 / 2 : ℂ) * F p,
      isMeromorphicOn_mul (isMeromorphicOn_const (1 / 2 : ℂ) isOpen_zetaMeroDomain) hF_mero,
      fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    dsimp only
    rw [hF_eq s₁ s₂ hs₁ hs₂, ← zetaBinaryForm_even_eq k s₁ s₂]
  · refine ⟨fun _ ↦ 0, isMeromorphicOn_const 0 isOpen_zetaMeroDomain, fun s₁ s₂ _ _ ↦ ?_⟩
    exact (zetaBinaryForm_eq_zero_of_odd hd_odd s₁ s₂).symm

/-- Non-vacuity sanity check for `zetaBinaryForm 2`: `0 < (zetaBinaryForm 2 2 2).re`, since every
summand at real `(2, 2)` is non-negative and `(a, b, c) = (1, 1, 1)` contributes strictly. -/
theorem zetaBinaryForm_two_two_two_re_pos : 0 < (zetaBinaryForm 2 2 2).re := by
  have hsum := zetaBinaryForm_summable 2 (s₁ := 2) (s₂ := 2) (by norm_num) (by norm_num)
  rw [zetaBinaryForm_def, Complex.re_tsum hsum]
  have hterm_eq : ∀ t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((2 : ℕ) : ℤ) * t.1 ∧
        0 < 2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
        Odd (2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
        Squarefree
          (2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs },
      (((t.1.1 : ℂ) ^ (2 : ℂ) *
        ((2 * ((2 : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
          (((2 : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ (2 : ℂ))⁻¹).re =
        ((t.1.1 : ℝ) ^ 2 *
          ((2 * ((2 : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
            (((2 : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℝ) ^ 2)⁻¹ := by
    intro t
    have hval : ((t.1.1 : ℂ) ^ (2 : ℂ) *
        ((2 * ((2 : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
          (((2 : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ (2 : ℂ))⁻¹ =
        ((((t.1.1 : ℝ) ^ 2 *
          ((2 * ((2 : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
            (((2 : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [Complex.cpow_two, Complex.cpow_two]
    rw [hval, Complex.ofReal_re]
  have hsum_re : Summable fun t : { t : ℤ × ℤ × ℤ //
        0 < t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 < ((2 : ℕ) : ℤ) * t.1 ∧
        0 < 2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2 ∧
        Odd (2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2) ∧
        Squarefree
          (2 * ((2 : ℕ) : ℤ) * t.1 * t.2.2 - (((2 : ℕ) : ℤ) - 1) * t.2.1 ^ 2).natAbs } ↦
      (((t.1.1 : ℂ) ^ (2 : ℂ) *
        ((2 * ((2 : ℕ) : ℤ) * t.1.1 * t.1.2.2 -
          (((2 : ℕ) : ℤ) - 1) * t.1.2.1 ^ 2 : ℤ) : ℂ) ^ (2 : ℂ))⁻¹).re :=
    Complex.reCLM.summable hsum
  let t₀ := Classical.choice nonempty_zetaBinaryForm_index_two
  refine hsum_re.tsum_pos (fun t ↦ ?_) t₀ ?_
  · rw [hterm_eq t]
    positivity
  · rw [hterm_eq t₀]
    have h1 : (0 : ℝ) < (t₀.1.1 : ℝ) := by exact_mod_cast t₀.2.1
    have h2 : (0 : ℝ) <
        ((2 * ((2 : ℕ) : ℤ) * t₀.1.1 * t₀.1.2.2 -
          (((2 : ℕ) : ℤ) - 1) * t₀.1.2.1 ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast t₀.2.2.2.2.1
    positivity

/-! ### 4. Section 2 (Lines 401–405) Mod-8 Reduction Counterexample -/

/-- Counterexample refuting the mod-8 reduction claim in Section 2 (`main.tex` lines 401–405)
when the odd squarefull part `A₂` of `A` is nontrivial: for `A = 45 = 5 * 3^2`, `B = 1`, and the
nonempty subset `I = {5} ⊆ oddSqfPrimes 45` (`t(I) = 5`), both `n' = 1` and `n' = 17` are positive
odd square-free integers coprime to `2 * 45 = 90` with `1 ≡ 17 [MOD 8]` and
`5 * 1 ≡ 5 * 17 [MOD 8]`, yet `aCoeff (5 * 1) 45 1 2 = 225 / 104` while
`aCoeff (5 * 17) 45 1 2 = 0`. -/
theorem erratum_line405_mod8_counterexample :
    (5 : ℕ) ∈ oddSqfPrimes 45 ∧
      Odd (5 * 1) ∧ Squarefree (5 * 1) ∧ Nat.Coprime 1 (2 * (45 : ℤ).natAbs) ∧
      Odd (5 * 17) ∧ Squarefree (5 * 17) ∧ Nat.Coprime 17 (2 * (45 : ℤ).natAbs) ∧
      Nat.Coprime (5 * 1) (oddSqfulRad 45) ∧ Nat.Coprime (5 * 17) (oddSqfulRad 45) ∧
      (1 : ℕ) ≡ (17 : ℕ) [MOD 8] ∧ (5 * 1 : ℕ) ≡ (5 * 17 : ℕ) [MOD 8] ∧
      aCoeff (5 * 1) 45 1 2 = 225 / 104 ∧ aCoeff (5 * 17) 45 1 2 = 0 ∧
      aCoeff (5 * 1) 45 1 2 ≠ aCoeff (5 * 17) 45 1 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have h45_pf : (45 : ℕ).primeFactors = {3, 5} := by
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 3 (by decide), Nat.prime_three.primeFactors, hp5.primeFactors]
    ext p
    simp
  have h90_pf : (2 * (45 : ℤ).natAbs).primeFactors = {2, 3, 5} := by
    rw [show 2 * (45 : ℤ).natAbs = 2 * 45 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_two.primeFactors, h45_pf]
    ext p
    simp
    tauto
  have h45_f3 : (45 : ℕ).factorization 3 = 2 := by
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      hp5.factorization, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5)]
    rfl
  have h45_f5 : (45 : ℕ).factorization 5 = 1 := by
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3), hp5.factorization_self]
  have hrad45 : oddSqfulRad 45 = 3 := by
    rw [oddSqfulRad_def, oddSqfulPrimes_def]
    have hfilt : (45 : ℤ).natAbs.primeFactors.filter
        (fun p ↦ p ≠ 2 ∧ 2 ≤ (45 : ℤ).natAbs.factorization p) = {3} := by
      change (45 : ℕ).primeFactors.filter (fun p ↦ p ≠ 2 ∧ 2 ≤ (45 : ℕ).factorization p) = {3}
      rw [h45_pf, Finset.filter_insert, ite_eq_left ⟨by decide, by rw [h45_f3]⟩,
        Finset.filter_singleton, ite_eq_right (fun h ↦ by rw [h45_f5] at h; omega)]
      rfl
    rw [hfilt, Finset.prod_singleton]
  have h5_mem : (5 : ℕ) ∈ oddSqfPrimes 45 := by
    rw [oddSqfPrimes_def, Finset.mem_filter]
    refine ⟨?_, by decide, ?_⟩
    · change 5 ∈ (45 : ℕ).primeFactors; rw [h45_pf]; decide
    · change (45 : ℕ).factorization 5 = 1; exact h45_f5
  have hsq5 : Squarefree (5 * 1) := by
    rw [mul_one]
    exact hp5.squarefree
  have hsq85 : Squarefree (5 * 17) := Nat.squarefree_mul_iff.mpr
    ⟨by decide, hp5.squarefree, (by decide : Nat.Prime 17).squarefree⟩
  have ha1 : aCoeff (5 * 1) 45 1 2 = 225 / 104 := by
    rw [aCoeff_def, h90_pf, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    have h2 : gammaFactor (5 * 1) 45 1 2 ((2 : ℂ) ^ (-(2 : ℂ))) = 5 / 4 := by
      have hx2 : ((2 : ℂ) ^ (-(2 : ℂ))) = 1 / 4 := by
        rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num
      have hα2 : (45 : ℤ).natAbs.factorization 2 = 0 := by
        change (45 : ℕ).factorization 2 = 0
        exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      have hk2 : TauCeti.kroneckerSym (-(((5 * 1 : ℕ) : ℤ) * 1)) 2 = -1 := by
        rw [TauCeti.kroneckerSym_two_right]; decide
      rw [hx2, gammaFactor_def,
        ite_eq_right (by decide : ¬ (¬ Nat.Prime 2 ∨ ¬ 2 ∣ 2 * (45 : ℤ).natAbs)),
        ite_eq_left rfl]
      dsimp only
      rw [hα2, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), hk2]
      norm_num
    have h3 : gammaFactor (5 * 1) 45 1 3 ((3 : ℂ) ^ (-(2 : ℂ))) = 9 / 5 := by
      have hx3 : ((3 : ℂ) ^ (-(2 : ℂ))) = 1 / 9 := by
        rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num
      have hk3 : TauCeti.kroneckerSym (-(((5 * 1 : ℕ) : ℤ) * 1)) ((3 : ℕ) : ℤ) = 1 := by
        rw [@TauCeti.kroneckerSym_eq_legendreSym _ 3 ⟨by decide⟩ (by decide)]
        decide
      rw [hx3, gammaFactor_def,
        ite_eq_right (by decide : ¬ (¬ Nat.Prime 3 ∨ ¬ 3 ∣ 2 * (45 : ℤ).natAbs)),
        ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_eq_right (by decide : ¬ 3 ∣ 5 * 1)]
      dsimp only
      rw [hk3, ite_eq_left rfl]
      norm_num
    have h5 : gammaFactor (5 * 1) 45 1 5 ((5 : ℂ) ^ (-(2 : ℂ))) = 25 / 26 := by
      have hx5 : ((5 : ℂ) ^ (-(2 : ℂ))) = 1 / 25 := by
        rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num
      rw [hx5, gammaFactor_def,
        ite_eq_right (by decide : ¬ (¬ Nat.Prime 5 ∨ ¬ 5 ∣ 2 * (45 : ℤ).natAbs)),
        ite_eq_right (by decide : (5 : ℕ) ≠ 2), ite_eq_left (by decide : 5 ∣ 5 * 1),
        ite_eq_left (show (45 : ℤ).natAbs.factorization 5 = 1 from h45_f5)]
      norm_num
    simp only [Nat.cast_ofNat]
    rw [h2, h3, h5]
    norm_num
  have ha17 : aCoeff (5 * 17) 45 1 2 = 0 := by
    rw [aCoeff_def, h90_pf, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    have h3 : gammaFactor (5 * 17) 45 1 3 ((3 : ℂ) ^ (-(2 : ℂ))) = 0 := by
      have hk3 : TauCeti.kroneckerSym (-(((5 * 17 : ℕ) : ℤ) * 1)) ((3 : ℕ) : ℤ) = -1 := by
        rw [@TauCeti.kroneckerSym_eq_legendreSym _ 3 ⟨by decide⟩ (by decide)]
        decide
      rw [gammaFactor_def,
        ite_eq_right (by decide : ¬ (¬ Nat.Prime 3 ∨ ¬ 3 ∣ 2 * (45 : ℤ).natAbs)),
        ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_eq_right (by decide : ¬ 3 ∣ 5 * 17)]
      dsimp only
      rw [hk3, ite_eq_right (by norm_num), ite_eq_left rfl]
    simp only [Nat.cast_ofNat]
    rw [h3, zero_mul, mul_zero]
  refine ⟨h5_mem, by decide, hsq5, by decide, by decide, hsq85, by decide,
    by rw [hrad45]; decide, by rw [hrad45]; decide, by decide, by decide, ha1, ha17, ?_⟩
  rw [ha1, ha17]
  norm_num

end Papers.arxiv_2309_05861
