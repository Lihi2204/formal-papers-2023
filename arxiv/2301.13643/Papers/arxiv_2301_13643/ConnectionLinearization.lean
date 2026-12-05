module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chaggara, A. Gahami, and N. Ben
   Romdhane, "Some Expansion Formulas for Brenke Polynomial Sets", arXiv:2301.13643,
   https://arxiv.org/abs/2301.13643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2301_13643.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connection and Linearization Formulas for Brenke Polynomial Sets

Formalization of Section 3 of Chaggara, Gahami, and Ben Romdhane, *Some Expansion Formulas for
Brenke Polynomial Sets* (`arXiv:2301.13643`):

* **Section 3.1 (Connection Problem)**:
  * Generating function for connection coefficients between two Brenke polynomial sets via the
    transfer operator $\theta$ (`brenke_connCoeff_genSeries`, Theorem 3.1, Eq. 3.1).
  * Explicit formula for Brenke connection coefficients (`connCoeff_brenke`, Eq. 3.2) and the
    explicit expansion and inversion formulas (`brenkePoly_eq_sum_monomial`,
    `monomial_eq_sum_brenkePoly`, Eq. 3.3).
  * Simplified generating function for two $D_b$-Appell polynomial sets
    (`appell_connCoeff_genSeries`, `coeff_appell_connCoeff`, Eq. 3.4).
  * Generalized translation operator $T_y^b = B(y D_b)$ (`genTransOp`), generalized addition
    formula (`genTransOp_brenkePoly`), convolution-type relation
    (`appellSeriesOp_genTransOp_brenkePoly`), and duplication formula
    (`brenkePoly_comp_C_mul_X`, `connCoeff_brenke_comp_C_mul_X`, Eq. 3.5).
* **Section 3.2 (Linearization Problem)**:
  * Monomial-to-Brenke transfer operators (`brenkeMonomialTransfer`, `brenkeMonomialTransferInv`,
    Eq. 3.11) and bivariate generating function for linearization coefficients of three Brenke
    polynomial sets (`brenke_linCoeff_genSeries`, Theorem 3.2, Eq. 3.10).
  * Carlitz's generating function for three Appell polynomial sets (`appell_linCoeff_genSeries`,
    Eq. 3.12), physicist Hermite polynomials (`hermitePoly`, Eq. 3.13), and Feldheim's
    linearization formula (`hermitePoly_mul_eq_sum`, Eq. 3.14).
  * Explicit triple-sum expression for Brenke linearization coefficients (`linCoeff_brenke`,
    Eq. 3.15).

## Main declarations

* `brenke_connCoeff_genSeries`, `connCoeff_brenke`: generating series and explicit formula for
  connection coefficients between Brenke polynomial sets.
* `brenkePoly_eq_sum_monomial`, `monomial_eq_sum_brenkePoly`: explicit expansion and inversion
  relations between Brenke polynomials and monomials.
* `appell_connCoeff_genSeries`, `genTransOp`, `genTransOp_brenkePoly`,
  `appellSeriesOp_genTransOp_brenkePoly`, `brenkePoly_comp_C_mul_X`: $D_b$-Appell connection,
  generalized addition, convolution, and duplication formulas.
* `brenkeMonomialTransfer`, `brenkeMonomialTransferInv`, `bivariateMk`, `embed₀`, `embed₁`,
  `embedAdd`, `brenke_linCoeff_genSeries`, `appell_linCoeff_genSeries`, `hermitePoly`,
  `hermitePoly_mul_eq_sum`, `linCoeff_brenke`: bivariate linearization generating function, Carlitz
  and Feldheim formulas, and explicit linearization coefficients.

## Source correspondence

`BrenkeExpansion.tex`:
* Theorem 3.1 (`\label{thm gener c.c}`), Eq. (3.1) (`\label{generatrice cc}`):
  `brenke_connCoeff_genSeries`.
* Eq. (3.2) (`\label{ex explicit c.c}`): `connCoeff_brenke`.
* Eq. (3.3) (`\label{explicit-inversion Brenke}`): `brenkePoly_eq_sum_monomial`,
  `monomial_eq_sum_brenkePoly`.
* Eq. (3.4) (`\label{c.c two equivalent}`): `appell_connCoeff_genSeries`, `coeff_appell_connCoeff`.
* Unnumbered displays (`\label{generalizd trans}`, `\label{generalizd convol}`): `genTransOp`,
  `genTransOp_brenkePoly`, `appellSeriesOp_genTransOp_brenkePoly`.
* Eq. (3.5) (`\label{dupli formulae}`): `brenkePoly_comp_C_mul_X`, `connCoeff_brenke_comp_C_mul_X`.
* Theorem 3.2 (`\label{theo linearization}`), Eqs. (3.6)–(3.7) (`\label{3 brenke}`,
  `\label{generalized linear}`): `brenkeMonomialTransfer`, `brenkeMonomialTransferInv`,
  `brenke_linCoeff_genSeries`.
* Eq. (3.9) (`\label{linear appel poly}`): `appell_linCoeff_genSeries`.
* Eqs. (3.10)–(3.11) (`\label{defn}`, `\label{feldheim}`): `hermitePoly`, `hermitePoly_mul_eq_sum`.
* Eq. (3.12) (`\label{explicit linear}`): `linCoeff_brenke`.
-/

public section

noncomputable section

open Finset Nat Polynomial PowerSeries

namespace Papers.arxiv_2301_13643

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

private lemma powerSeries_mul_inv_eq_one {K : Type*} [Field K] {A : PowerSeries K}
    (hA : PowerSeries.coeff 0 A ≠ 0) : A * A⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel A (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff])

private lemma powerSeries_inv_mul_eq_one {K : Type*} [Field K] {A : PowerSeries K}
    (hA : PowerSeries.coeff 0 A ≠ 0) : A⁻¹ * A = 1 := by
  rw [mul_comm]; exact powerSeries_mul_inv_eq_one hA

private lemma coeff_monomial_mul_series {R : Type*} [Semiring R] (m n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.monomial m (1 : R) * f) =
      if m ≤ n then PowerSeries.coeff (n - m) f else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  split_ifs with hmn
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      rw [PowerSeries.coeff_monomial,
        ite_eq_right_iff.mpr (fun h : (k, n - k).1 = m ↦ absurd h hkm), zero_mul]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm
  · refine Finset.sum_eq_zero fun k hk ↦ ?_; simp only [Finset.mem_range] at hk
    rw [PowerSeries.coeff_monomial,
      ite_eq_right_iff.mpr (fun h : (k, n - k).1 = m ↦ by dsimp at h; omega), zero_mul]

private lemma coeff_exp_eq_inv_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp K) = ((n ! : K)⁻¹) := by
  rw [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, one_div]

private lemma loweringOp_sum {K ι : Type*} [Field K] (b : ℕ → K) (s : Finset ι) (f : ι → K[X]) :
    loweringOp b (∑ i ∈ s, f i) = ∑ i ∈ s, loweringOp b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma iterate_loweringOp_zero {K : Type*} [Field K] (b : ℕ → K) (m : ℕ) :
    ((loweringOp b)^[m]) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_loweringOp_add {K : Type*} [Field K] (b : ℕ → K) (m : ℕ) (u v : K[X]) :
    ((loweringOp b)^[m]) (u + v) = ((loweringOp b)^[m]) u + ((loweringOp b)^[m]) v := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]

private lemma iterate_loweringOp_smul {K : Type*} [Field K] (b : ℕ → K) (m : ℕ) (a : K)
    (u : K[X]) : ((loweringOp b)^[m]) (a • u) = a • ((loweringOp b)^[m]) u := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, LinearMap.map_smul]

private lemma iterate_loweringOp_sum {K ι : Type*} [Field K] (b : ℕ → K) (m : ℕ)
    (s : Finset ι) (f : ι → K[X]) :
    ((loweringOp b)^[m]) (∑ i ∈ s, f i) = ∑ i ∈ s, ((loweringOp b)^[m]) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, iterate_loweringOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_loweringOp_add, ih]

private lemma sum_range_smul_brenkePoly_coeff {K : Type*} [CommSemiring K]
    (A B : PowerSeries K) (c : ℕ → K) (n r : ℕ) :
    (∑ m ∈ Finset.range (n + 1), (c m • brenkePoly A B m).coeff r) =
      if r ≤ n then
        ∑ m ∈ Finset.Ico r (n + 1),
          c m * ((m ! : K) * PowerSeries.coeff r B * PowerSeries.coeff (m - r) A)
      else 0 := by
  split_ifs with hrn
  · rw [← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + 1)]
    have hzero : ∑ m ∈ Finset.range r, (c m • brenkePoly A B m).coeff r = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
      simp [coeff_brenkePoly, show ¬ (r ≤ m) by omega]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; simp only [Finset.mem_Ico] at hm
    simp [smul_eq_mul, coeff_brenkePoly, hm.1]
  · refine Finset.sum_eq_zero fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
    simp [coeff_brenkePoly, show ¬ (r ≤ m) by omega]

private lemma sum_Ico_shift_eq_range {M : Type*} [AddCommMonoid M]
    {r n : ℕ} (hrn : r ≤ n) (g : ℕ → M) :
    ∑ m ∈ Finset.Ico r (n + 1), g m = ∑ d ∈ Finset.range (n - r + 1), g (d + r) := by
  refine Finset.sum_nbij (fun m ↦ m - r) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
  · intro m₁ hm₁ m₂ hm₂ h_eq; simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
    dsimp only at h_eq; omega
  · intro d hd; simp only [Finset.mem_coe, Finset.mem_range] at hd
    refine ⟨d + r, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
    dsimp only; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm; rw [Nat.sub_add_cancel hm.1]

/-! ### Section 3.1: Connection Problem for Brenke Polynomial Sets -/

section ConnectionProblem

/-- **Theorem 3.1** (Eq. 3.1): Generating function for the connection coefficients $C_m(n)$
between two Brenke polynomial sets $P_n$ (generated by $A_1(t) B_1(x t)$) and $Q_n$ (generated
by $A_2(t) B_2(x t)$):
$$A_2(t) \theta\left(\frac{t^m}{A_1(t)}\right) = \sum_{n=m}^\infty \frac{m!}{n!} C_m(n) t^n.$$ -/
theorem brenke_connCoeff_genSeries {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hB₁ : ∀ k : ℕ, PowerSeries.coeff k B₁ ≠ 0)
    (hB₂ : ∀ k : ℕ, PowerSeries.coeff k B₂ ≠ 0) (m : ℕ) :
    A₂ * transferSeries (fun k ↦ PowerSeries.coeff k B₁)
        (fun k ↦ PowerSeries.coeff k B₂) (PowerSeries.monomial m 1 * A₁⁻¹) =
      PowerSeries.mk fun n ↦
        if m ≤ n then (m ! : K) / (n ! : K) *
          connCoeff (brenkePoly A₁ B₁) (brenkePoly A₂ B₂) m n else 0 := by
  have _ := hA₂; have _ := hB₂
  set P := brenkePoly A₁ B₁; set Q := brenkePoly A₂ B₂
  set b₁ : ℕ → K := fun k ↦ PowerSeries.coeff k B₁
  set b₂ : ℕ → K := fun k ↦ PowerSeries.coeff k B₂
  set θ := transferSeries b₁ b₂
  ext n; rw [PowerSeries.coeff_mk]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h)]
    have hpoly : Q n = ∑ j ∈ Finset.range (n + 1),
        (((n ! : K) / (j ! : K)) *
          PowerSeries.coeff n (A₂ * θ (PowerSeries.monomial j 1 * A₁⁻¹))) • P j := by
      ext r; rw [coeff_finset_sum_poly, sum_range_smul_brenkePoly_coeff]
      by_cases hrn : r ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrn h)]
        simp only [Q, coeff_brenkePoly, hrn, ↓reduceIte]
        have hsum_r :
            ∑ j ∈ Finset.Ico r (n + 1), ((n ! : K) / (j ! : K)) *
              PowerSeries.coeff n (A₂ * θ (PowerSeries.monomial j 1 * A₁⁻¹)) *
              ((j ! : K) * b₁ r * PowerSeries.coeff (j - r) A₁) =
            ∑ j ∈ Finset.Ico r (n + 1), (n ! : K) * b₁ r *
              PowerSeries.coeff n (A₂ * θ (PowerSeries.monomial j 1 * A₁⁻¹)) *
              PowerSeries.coeff (j - r) A₁ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjfac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
          field_simp [hjfac]
        rw [hsum_r]
        have hexpand :
            ∑ j ∈ Finset.Ico r (n + 1), (n ! : K) * b₁ r *
              PowerSeries.coeff n (A₂ * θ (PowerSeries.monomial j 1 * A₁⁻¹)) *
              PowerSeries.coeff (j - r) A₁ =
            ∑ k ∈ Finset.range (n - r + 1),
              (n ! : K) * b₁ r * PowerSeries.coeff k A₂ * (b₂ (n - k) / b₁ (n - k)) *
                ∑ j ∈ Finset.Ico r (n - k + 1),
                  PowerSeries.coeff (n - k - j) A₁⁻¹ * PowerSeries.coeff (j - r) A₁ := by
          have hterm : ∀ j ∈ Finset.Ico r (n + 1),
              (n ! : K) * b₁ r *
                PowerSeries.coeff n (A₂ * θ (PowerSeries.monomial j 1 * A₁⁻¹)) *
                PowerSeries.coeff (j - r) A₁ =
              ∑ k ∈ Finset.range (n - r + 1),
                if j ≤ n - k then
                  (n ! : K) * b₁ r * PowerSeries.coeff k A₂ * (b₂ (n - k) / b₁ (n - k)) *
                    (PowerSeries.coeff (n - k - j) A₁⁻¹ * PowerSeries.coeff (j - r) A₁)
                else 0 := by
            intro j hj; simp only [Finset.mem_Ico] at hj
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            simp only [θ, coeff_transferSeries, coeff_monomial_mul_series]
            rw [← Finset.sum_range_add_sum_Ico _ (by omega : n - r + 1 ≤ n + 1)]
            have hzero :
                (∑ k ∈ Finset.Ico (n - r + 1) (n + 1),
                  PowerSeries.coeff k A₂ * (b₂ (n - k) / b₁ (n - k) *
                    if j ≤ n - k then PowerSeries.coeff (n - k - j) A₁⁻¹ else 0)) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              simp only [Finset.mem_Ico] at hk; simp [show ¬ (j ≤ n - k) by omega]
            rw [hzero, add_zero, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [Finset.mem_range] at hk
          rw [Finset.mul_sum,
            ← Finset.sum_subset (Finset.Ico_subset_Ico_right (show n - k + 1 ≤ n + 1 by omega))]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_Ico] at hj; simp only [show j ≤ n - k by omega, ↓reduceIte]
          · intro j hj hnot; simp only [Finset.mem_Ico] at hj hnot
            simp only [show ¬ (j ≤ n - k) by omega, ↓reduceIte]
        rw [hexpand]
        have hinner : ∀ k ∈ Finset.range (n - r + 1),
            ∑ j ∈ Finset.Ico r (n - k + 1),
              PowerSeries.coeff (n - k - j) A₁⁻¹ * PowerSeries.coeff (j - r) A₁ =
            if k = n - r then 1 else 0 := by
          intro k hk; simp only [Finset.mem_range] at hk
          have hshift :
              ∑ j ∈ Finset.Ico r (n - k + 1),
                PowerSeries.coeff (n - k - j) A₁⁻¹ * PowerSeries.coeff (j - r) A₁ =
              ∑ d ∈ Finset.range (n - r - k + 1),
                PowerSeries.coeff d A₁⁻¹ * PowerSeries.coeff (n - r - k - d) A₁ := by
            refine Finset.sum_nbij (fun j ↦ n - k - j) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
            · intro j₁ hj₁ j₂ hj₂ h_eq; simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
              dsimp only at h_eq; omega
            · intro d hd; simp only [Finset.mem_coe, Finset.mem_range] at hd
              refine ⟨n - k - d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
              dsimp only; omega
            · intro j hj; simp only [Finset.mem_Ico] at hj
              rw [show j - r = n - r - k - (n - k - j) by omega]
          rw [hshift, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y ↦ PowerSeries.coeff x A₁⁻¹ * PowerSeries.coeff y A₁),
            ← PowerSeries.coeff_mul, powerSeries_inv_mul_eq_one hA₁, PowerSeries.coeff_one]
          by_cases hknr : k = n - r
          · subst hknr; simp
          · simp [show n - r - k ≠ 0 by omega, hknr]
        rw [Finset.sum_eq_single (n - r)]
        · rw [hinner (n - r) (Finset.mem_range.mpr (by omega))]
          simp only [↓reduceIte, mul_one, Nat.sub_sub_self hrn]
          have hb₁r : b₁ r ≠ 0 := hB₁ r
          change (n ! : K) * b₂ r * PowerSeries.coeff (n - r) A₂ =
            (n ! : K) * b₁ r * PowerSeries.coeff (n - r) A₂ * (b₂ r / b₁ r)
          field_simp [hb₁r]
        · intro k hk hne; rw [hinner k hk, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrn)]; simp [Q, coeff_brenkePoly, hrn]
    have huniq := connCoeff_unique (isPolynomialSet_brenkePoly hA₁ hB₁) hpoly m hmn
    have hmfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← huniq]; field_simp [hmfac, hnfac]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun k hk ↦ ?_; simp only [Finset.mem_range] at hk
    simp [θ, coeff_transferSeries, coeff_monomial_mul_series, show ¬ (m ≤ n - k) by omega]

/-- **Eq. 3.2**: Explicit expression for the connection coefficients between two Brenke
polynomial sets for `m ≤ n`:
$$C_m(n) = \frac{n!}{m!} \sum_{k=0}^{n-m} \frac{b_{n-k}^{(2)}}{b_{n-k}^{(1)}}
a_k^{(2)} \widehat{a}_{n-m-k}^{(1)}.$$ -/
theorem connCoeff_brenke {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hB₁ : ∀ k : ℕ, PowerSeries.coeff k B₁ ≠ 0)
    (hB₂ : ∀ k : ℕ, PowerSeries.coeff k B₂ ≠ 0)
    {m n : ℕ} (hmn : m ≤ n) :
    connCoeff (brenkePoly A₁ B₁) (brenkePoly A₂ B₂) m n =
      ((n ! : K) / (m ! : K)) * ∑ k ∈ Finset.range (n - m + 1),
        (PowerSeries.coeff (n - k) B₂ / PowerSeries.coeff (n - k) B₁) *
          PowerSeries.coeff k A₂ * PowerSeries.coeff (n - m - k) A₁⁻¹ := by
  have hgen := congr_arg (PowerSeries.coeff n) (brenke_connCoeff_genSeries hA₁ hA₂ hB₁ hB₂ m)
  rw [PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hgen
  simp only [coeff_transferSeries, coeff_monomial_mul_series] at hgen
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : n - m + 1 ≤ n + 1)] at hgen
  have hzero :
      (∑ k ∈ Finset.Ico (n - m + 1) (n + 1),
        PowerSeries.coeff k A₂ * ((PowerSeries.coeff (n - k) B₂ / PowerSeries.coeff (n - k) B₁) *
          if m ≤ n - k then PowerSeries.coeff (n - k - m) A₁⁻¹ else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_; simp only [Finset.mem_Ico] at hk
    simp [show ¬ (m ≤ n - k) by omega]
  rw [hzero, add_zero] at hgen
  have hclean :
      ∑ k ∈ Finset.range (n - m + 1),
        PowerSeries.coeff k A₂ * ((PowerSeries.coeff (n - k) B₂ / PowerSeries.coeff (n - k) B₁) *
          if m ≤ n - k then PowerSeries.coeff (n - k - m) A₁⁻¹ else 0) =
      ∑ k ∈ Finset.range (n - m + 1),
        (PowerSeries.coeff (n - k) B₂ / PowerSeries.coeff (n - k) B₁) *
          PowerSeries.coeff k A₂ * PowerSeries.coeff (n - m - k) A₁⁻¹ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; simp only [Finset.mem_range] at hk
    simp only [show m ≤ n - k by omega, ↓reduceIte]; rw [show n - k - m = n - m - k by omega]; ring
  rw [hclean] at hgen
  have hmfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hgen]; field_simp [hmfac, hnfac]

/-- **Eq. 3.3 (first identity)**: Explicit expansion of a Brenke polynomial in the monomial
basis: $\frac{P_n(x)}{n!} = \sum_{m=0}^n b_m a_{n-m} x^m$. -/
theorem brenkePoly_eq_sum_monomial {K : Type*} [Field K] [CharZero K]
    (A B : PowerSeries K) (n : ℕ) :
    ((n ! : K)⁻¹) • brenkePoly A B n =
      ∑ m ∈ Finset.range (n + 1),
        (PowerSeries.coeff m B * PowerSeries.coeff (n - m) A) • (Polynomial.X : K[X]) ^ m := by
  ext k
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_brenkePoly, coeff_finset_sum_poly]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
      have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hnfac]
    · intro m _ hmk; simp [Ne.symm hmk]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), mul_zero]; symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
    simp [show k ≠ m by omega]

/-- **Eq. 3.3 (second identity)**: Explicit inversion formula expanding monomials in a Brenke
polynomial set: $b_n x^n = \sum_{m=0}^n \widehat{a}_{n-m} \frac{P_m(x)}{m!}$. -/
theorem monomial_eq_sum_brenkePoly {K : Type*} [Field K] [CharZero K]
    {A B : PowerSeries K} (hA : PowerSeries.coeff 0 A ≠ 0)
    (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (n : ℕ) :
    PowerSeries.coeff n B • (Polynomial.X : K[X]) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - m) A⁻¹ • (((m ! : K)⁻¹) • brenkePoly A B m) := by
  have hexp0 : PowerSeries.coeff 0 (PowerSeries.exp K) ≠ 0 := by
    rw [coeff_exp_eq_inv_factorial, Nat.factorial_zero, Nat.cast_one, inv_one]; exact one_ne_zero
  have hexp : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.exp K) ≠ 0 := fun k ↦ by
    rw [coeff_exp_eq_inv_factorial]; exact inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have hQ : brenkePoly (1 : PowerSeries K) (PowerSeries.exp K) n = (Polynomial.X : K[X]) ^ n := by
    ext k; rw [coeff_brenkePoly, Polynomial.coeff_X_pow]
    split_ifs with hkn hkn2 hkn2
    · rw [hkn2, Nat.sub_self, PowerSeries.coeff_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_exp_eq_inv_factorial]
      have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hnfac]
    · simp [PowerSeries.coeff_one, show n - k ≠ 0 by omega]
    · omega
    · rfl
  have hexpansion := eq_sum_connCoeff (isPolynomialSet_brenkePoly hA hB)
    (natDegree_brenkePoly_le (1 : PowerSeries K) (PowerSeries.exp K) n)
  rw [hQ] at hexpansion; rw [hexpansion, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
  rw [connCoeff_brenke (A₂ := 1) (B₂ := PowerSeries.exp K) hA (by simp) hB hexp (by omega),
    Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, PowerSeries.coeff_one, ↓reduceIte, coeff_exp_eq_inv_factorial,
      smul_smul]; congr 1
    have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hmfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hBn : PowerSeries.coeff n B ≠ 0 := hB n
    field_simp [hnfac, hmfac, hBn]
  · intro k _ hk0; simp [PowerSeries.coeff_one, hk0]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- **Eq. 3.4 (coefficient form)**: Connection coefficients between two $D_b$-Appell polynomial
sets ($B_1 = B_2 = B$):
$$\left[t^{n-m}\right]\left(\frac{A_2(t)}{A_1(t)}\right) = \frac{m!}{n!} C_m(n).$$ -/
theorem coeff_appell_connCoeff {K : Type*} [Field K] [CharZero K]
    {A₁ A₂ B : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0)
    {m n : ℕ} (hmn : m ≤ n) :
    PowerSeries.coeff (n - m) (A₂ * A₁⁻¹) =
      ((m ! : K) / (n ! : K)) * connCoeff (brenkePoly A₁ B) (brenkePoly A₂ B) m n := by
  have hgen := congr_arg (PowerSeries.coeff n) (brenke_connCoeff_genSeries hA₁ hA₂ hB hB m)
  have htransfer :
      transferSeries (fun k ↦ PowerSeries.coeff k B) (fun k ↦ PowerSeries.coeff k B)
          (PowerSeries.monomial m 1 * A₁⁻¹) =
        PowerSeries.monomial m 1 * A₁⁻¹ := by
    ext k; rw [coeff_transferSeries, div_self (hB k), one_mul]
  rw [htransfer, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd hmn h),
    mul_comm (PowerSeries.monomial m 1) A₁⁻¹, ← mul_assoc, mul_comm (A₂ * A₁⁻¹),
    coeff_monomial_mul_series, ite_eq_left_iff.mpr (fun h ↦ absurd hmn h)] at hgen
  exact hgen

/-- **Eq. 3.4 (generating series form)**: Generating function for connection coefficients
between two $D_b$-Appell polynomial sets ($B_1 = B_2 = B$):
$$\frac{A_2(t)}{A_1(t)} = \sum_{d=0}^\infty \frac{m!}{(m+d)!} C_m(m+d) t^d.$$ -/
theorem appell_connCoeff_genSeries {K : Type*} [Field K] [CharZero K]
    {A₁ A₂ B : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (m : ℕ) :
    A₂ * A₁⁻¹ = PowerSeries.mk fun d ↦
      ((m ! : K) / ((m + d)! : K)) *
        connCoeff (brenkePoly A₁ B) (brenkePoly A₂ B) m (m + d) := by
  ext d; rw [PowerSeries.coeff_mk]
  have h := coeff_appell_connCoeff hA₁ hA₂ hB (Nat.le_add_right m d)
  rwa [Nat.add_sub_cancel_left] at h

private lemma appellSeriesOp_eq_of_natDegree_le {K : Type*} [Field K]
    (A : PowerSeries K) (b : ℕ → K) {p : K[X]} {N : ℕ} (hdeg : p.natDegree ≤ N) :
    (∑ k ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff k A • (((loweringOp b)^[k]) p)) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k A • (((loweringOp b)^[k]) p) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : p.natDegree + 1 ≤ N + 1)]
  have hzero :
      (∑ k ∈ Finset.Ico (p.natDegree + 1) (N + 1),
        PowerSeries.coeff k A • (((loweringOp b)^[k]) p)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    rw [iterate_loweringOp_eq_zero_of_natDegree_lt b (by omega), smul_zero]
  rw [hzero, add_zero]

/-- Formal evaluation $A(D_b) : K[X] \to_K K[X]$ of a power series
$A(t) = \sum_{k=0}^\infty a_k t^k$ at the lowering operator $D_b$ on polynomials (Eq. 3.6). -/
@[expose] def appellSeriesOp {K : Type*} [Field K] (A : PowerSeries K) (b : ℕ → K) :
    K[X] →ₗ[K] K[X] where
  toFun p := ∑ k ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff k A • (((loweringOp b)^[k]) p)
  map_add' u v := by
    set N := max (u + v).natDegree (max u.natDegree v.natDegree)
    rw [appellSeriesOp_eq_of_natDegree_le A b (le_max_left _ _),
      appellSeriesOp_eq_of_natDegree_le A b ((le_max_left _ _).trans (le_max_right _ _)),
      appellSeriesOp_eq_of_natDegree_le A b ((le_max_right _ _).trans (le_max_right _ _)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [iterate_loweringOp_add, smul_add]
  map_smul' c u := by
    rw [RingHom.id_apply]; set N := max (c • u).natDegree u.natDegree
    rw [appellSeriesOp_eq_of_natDegree_le A b (le_max_left _ _),
      appellSeriesOp_eq_of_natDegree_le A b (le_max_right _ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [iterate_loweringOp_smul, smul_comm]

@[simp] theorem appellSeriesOp_apply {K : Type*} [Field K] (A : PowerSeries K) (b : ℕ → K)
    (p : K[X]) : appellSeriesOp A b p =
      ∑ k ∈ Finset.range (p.natDegree + 1), PowerSeries.coeff k A • (((loweringOp b)^[k]) p) :=
  rfl

/-- Agreement of `appellSeriesOp` with `evalPowerSeriesOp` on the monomial basis $b_n x^n$. -/
theorem appellSeriesOp_monomial {K : Type*} [Field K] [CharZero K]
    (A B : PowerSeries K) (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (n : ℕ) :
    appellSeriesOp A (fun k ↦ PowerSeries.coeff k B)
        (Polynomial.C (PowerSeries.coeff n B) * Polynomial.X ^ n) =
      ((n ! : K)⁻¹) • brenkePoly A B n := by
  have hdeg : (Polynomial.C (PowerSeries.coeff n B) * Polynomial.X ^ n).natDegree = n :=
    Polynomial.natDegree_C_mul_X_pow n _ (hB n)
  rw [appellSeriesOp_apply, hdeg, ← Finset.sum_flip, brenkePoly_eq_sum_monomial]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
  rw [← Polynomial.smul_eq_C_mul, iterate_loweringOp_smul,
    iterate_loweringOp_X_pow (fun k _ ↦ hB k) (n - m) (by omega),
    Nat.sub_sub_self (by omega), ← Polynomial.smul_eq_C_mul, smul_smul, smul_smul,
    mul_assoc (PowerSeries.coeff (n - m) A), mul_div_cancel₀ _ (hB n)]
  congr 1; have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfac]

/-- The generalized translation operator $T_y^b = B(y D_b) : K[X] \to_K K[X]$ associated with
$B(t)$ and $y \in K$ (Section 3.1.3). -/
@[expose] def genTransOp {K : Type*} [Field K] (B : PowerSeries K) (y : K) : K[X] →ₗ[K] K[X] :=
  appellSeriesOp (PowerSeries.rescale y B) (fun k ↦ PowerSeries.coeff k B)

@[simp] theorem genTransOp_apply {K : Type*} [Field K] (B : PowerSeries K) (y : K) (p : K[X]) :
    genTransOp B y p = appellSeriesOp (PowerSeries.rescale y B) (fun k ↦ PowerSeries.coeff k B) p :=
  rfl

private lemma iterate_loweringOp_brenkePoly {K : Type*} [Field K] [CharZero K]
    (A B : PowerSeries K) (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (n : ℕ) :
    ∀ k ≤ n, ((loweringOp (fun j ↦ PowerSeries.coeff j B))^[k]) (brenkePoly A B n) =
      ((n ! : K) / ((n - k)! : K)) • brenkePoly A B (n - k)
  | 0, _ => by
      have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      simp [div_self hnfac]
  | k + 1, hk => by
      rw [Function.iterate_succ_apply', iterate_loweringOp_brenkePoly A B hB n k (by omega),
        LinearMap.map_smul, show n - k = (n - (k + 1)) + 1 by omega,
        loweringOp_brenkePoly_succ A B hB, smul_smul]; congr 1
      have hsub : (((n - (k + 1))! : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (n - (k + 1)).factorial_ne_zero
      have hsub1 : ((n - (k + 1) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n - (k + 1))
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; field_simp [hsub, hsub1]

/-- **Eq. 3.5 (generalized addition formula)**:
$$T_y^b P_n(x) = \sum_{m=0}^n \frac{n!}{m!} b_{n-m} y^{n-m} P_m(x).$$ -/
theorem genTransOp_brenkePoly {K : Type*} [Field K] [CharZero K]
    (A B : PowerSeries K) (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (y : K) (n : ℕ) :
    genTransOp B y (brenkePoly A B n) =
      ∑ m ∈ Finset.range (n + 1),
        (((n ! : K) / (m ! : K)) * PowerSeries.coeff (n - m) B * y ^ (n - m)) •
          brenkePoly A B m := by
  rw [genTransOp_apply, appellSeriesOp_apply,
    appellSeriesOp_eq_of_natDegree_le _ _ (natDegree_brenkePoly_le A B n), ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
  rw [iterate_loweringOp_brenkePoly A B hB n (n - m) (by omega),
    Nat.sub_sub_self (by omega), PowerSeries.coeff_rescale, smul_smul]; congr 1; ring

private lemma appellSeriesOp_comp {K : Type*} [Field K]
    (A₁ A₂ : PowerSeries K) (b : ℕ → K) (p : K[X]) :
    appellSeriesOp A₁ b (appellSeriesOp A₂ b p) = appellSeriesOp (A₁ * A₂) b p := by
  set N := p.natDegree
  have hlin : ∀ (k : ℕ) (q : K[X]),
      appellSeriesOp A₁ b (((loweringOp b)^[k]) q) =
        ((loweringOp b)^[k]) (appellSeriesOp A₁ b q) := by
    intro k q; induction k generalizing q with
    | zero => rfl
    | succ k ih =>
        have hstep : ∀ u : K[X],
            appellSeriesOp A₁ b (loweringOp b u) =
              loweringOp b (appellSeriesOp A₁ b u) := fun u ↦ by
          have hdeg : (loweringOp b u).natDegree ≤ u.natDegree := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
            rw [coeff_loweringOp, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          rw [appellSeriesOp_apply, appellSeriesOp_eq_of_natDegree_le A₁ b hdeg,
            appellSeriesOp_apply, loweringOp_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [LinearMap.map_smul, ← Function.iterate_succ_apply' (loweringOp b) j u]
          exact rfl
        rw [Function.iterate_succ_apply', hstep, ih, Function.iterate_succ_apply']
  rw [appellSeriesOp_apply (A₂), map_sum]; simp_rw [map_smul, hlin]; rw [appellSeriesOp_apply]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      PowerSeries.coeff k A₂ • ((loweringOp b)^[k]) (appellSeriesOp A₁ b p) =
      ∑ r ∈ Finset.range (N + 1),
        if k ≤ r then
          (PowerSeries.coeff (r - k) A₁ * PowerSeries.coeff k A₂) • (((loweringOp b)^[r]) p)
        else 0 := by
    intro k hk; simp only [Finset.mem_range] at hk
    have hcomm : ((loweringOp b)^[k]) (appellSeriesOp A₁ b p) =
        ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j A₁ • (((loweringOp b)^[k + j]) p) := by
      rw [appellSeriesOp_apply, iterate_loweringOp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iterate_loweringOp_smul, ← Function.iterate_add_apply]
    rw [hcomm, Finset.smul_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : N - k + 1 ≤ N + 1)]
    have hzero :
        (∑ j ∈ Finset.Ico (N - k + 1) (N + 1),
          PowerSeries.coeff k A₂ •
            (PowerSeries.coeff j A₁ • (((loweringOp b)^[k + j]) p))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_; simp only [Finset.mem_Ico] at hj
      rw [iterate_loweringOp_eq_zero_of_natDegree_lt b (by omega : N < k + j), smul_zero, smul_zero]
    rw [hzero, add_zero]; symm; rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ N + 1)]
    have hzero2 :
        (∑ r ∈ Finset.range k,
          if k ≤ r then
            (PowerSeries.coeff (r - k) A₁ * PowerSeries.coeff k A₂) • (((loweringOp b)^[r]) p)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_; simp only [Finset.mem_range] at hr
      simp [show ¬ (k ≤ r) by omega]
    rw [hzero2, zero_add, sum_Ico_shift_eq_range (by omega : k ≤ N)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k ≤ j + k) h), Nat.add_sub_cancel_right,
      smul_smul, mul_comm, Nat.add_comm j k]
  change ∑ k ∈ Finset.range (N + 1),
      PowerSeries.coeff k A₂ • ((loweringOp b)^[k]) (appellSeriesOp A₁ b p) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; simp only [Finset.mem_range] at hr
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ N + 1)]
  have hzero :
      (∑ k ∈ Finset.Ico (r + 1) (N + 1),
        if k ≤ r then
          (PowerSeries.coeff (r - k) A₁ * PowerSeries.coeff k A₂) • (((loweringOp b)^[r]) p)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_; simp only [Finset.mem_Ico] at hk
    simp [show ¬ (k ≤ r) by omega]
  rw [hzero, add_zero, ← Finset.sum_flip]
  have hclean :
      (∑ j ∈ Finset.range (r + 1),
        if r - j ≤ r then
          (PowerSeries.coeff (r - (r - j)) A₁ * PowerSeries.coeff (r - j) A₂) •
            (((loweringOp b)^[r]) p)
        else 0) =
      (∑ j ∈ Finset.range (r + 1),
        PowerSeries.coeff j A₁ * PowerSeries.coeff (r - j) A₂) • (((loweringOp b)^[r]) p) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [Finset.mem_range] at hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r - j ≤ r) h),
      Nat.sub_sub_self (by omega : j ≤ r)]
  rw [hclean, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma appellSeriesOp_brenkePoly {K : Type*} [Field K] [CharZero K]
    (A₁ A₂ B : PowerSeries K) (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (m : ℕ) :
    appellSeriesOp A₁ (fun k ↦ PowerSeries.coeff k B) (brenkePoly A₂ B m) =
      brenkePoly (A₁ * A₂) B m := by
  have hmfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hP : brenkePoly A₂ B m =
      (m ! : K) • appellSeriesOp A₂ (fun k ↦ PowerSeries.coeff k B)
        (Polynomial.C (PowerSeries.coeff m B) * Polynomial.X ^ m) := by
    rw [appellSeriesOp_monomial A₂ B hB m, smul_smul, mul_inv_cancel₀ hmfac, one_smul]
  rw [hP, map_smul, appellSeriesOp_comp, appellSeriesOp_monomial (A₁ * A₂) B hB m,
    smul_smul, mul_inv_cancel₀ hmfac, one_smul]

/-- **Eq. 3.6 (convolution-type relation)**:
$$A(D_b) T_y^b P_n(x) = \sum_{m=0}^n \binom{n}{m} P_{n-m}(y) P_m(x).$$ -/
theorem appellSeriesOp_genTransOp_brenkePoly {K : Type*} [Field K] [CharZero K]
    (A B : PowerSeries K) (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (y : K) (n : ℕ) :
    appellSeriesOp A (fun k ↦ PowerSeries.coeff k B) (genTransOp B y (brenkePoly A B n)) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : K) • (Polynomial.C ((brenkePoly A B (n - m)).eval y) * brenkePoly A B m) := by
  ext r; rw [genTransOp_brenkePoly A B hB y n, map_sum]
  simp_rw [map_smul, appellSeriesOp_brenkePoly A A B hB, ← Polynomial.smul_eq_C_mul, smul_smul]
  rw [coeff_finset_sum_poly, coeff_finset_sum_poly,
    sum_range_smul_brenkePoly_coeff, sum_range_smul_brenkePoly_coeff]
  set b : ℕ → K := fun k ↦ PowerSeries.coeff k B
  by_cases hrn : r ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrn h), ite_eq_left_iff.mpr (fun h ↦ absurd hrn h),
      sum_Ico_shift_eq_range hrn, sum_Ico_shift_eq_range hrn]
    have hleft :
        ∑ d ∈ Finset.range (n - r + 1),
          ((n ! : K) / ((d + r)! : K) * PowerSeries.coeff (n - (d + r)) B * y ^ (n - (d + r))) *
            (((d + r)! : K) * PowerSeries.coeff r B * PowerSeries.coeff (d + r - r) (A * A)) =
        (n ! : K) * PowerSeries.coeff r B *
          PowerSeries.coeff (n - r) ((A * A) * PowerSeries.rescale y B) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [PowerSeries.coeff_rescale, Nat.add_sub_cancel]
      rw [show n - (d + r) = n - r - d by omega]
      have hdfac : (((d + r)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (d + r).factorial_ne_zero
      change ((n ! : K) / ((d + r)! : K) * b (n - r - d) * y ^ (n - r - d)) *
          (((d + r)! : K) * b r * PowerSeries.coeff d (A * A)) =
        (n ! : K) * b r * (PowerSeries.coeff d (A * A) * (y ^ (n - r - d) * b (n - r - d)))
      field_simp [hdfac]
    have hright :
        ∑ d ∈ Finset.range (n - r + 1),
          ((n.choose (d + r) : K) * (brenkePoly A B (n - (d + r))).eval y) *
            (((d + r)! : K) * PowerSeries.coeff r B * PowerSeries.coeff (d + r - r) A) =
        (n ! : K) * PowerSeries.coeff r B *
          PowerSeries.coeff (n - r) (A * (A * PowerSeries.rescale y B)) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp only [Finset.mem_range] at hd
      rw [Nat.add_sub_cancel, show n - (d + r) = n - r - d by omega]
      have heval : (brenkePoly A B (n - r - d)).eval y =
          ((n - r - d)! : K) * PowerSeries.coeff (n - r - d) (A * PowerSeries.rescale y B) := by
        have h1 := congr_arg (PowerSeries.coeff (n - r - d)) (map_eval_brenkeGenSeries A B y)
        rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_brenkeGenSeries,
          Polynomial.eval_smul, smul_eq_mul] at h1
        have hfac : (((n - r - d)! : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (n - r - d).factorial_ne_zero
        rw [← h1]; field_simp [hfac]
      rw [heval, ← Nat.choose_mul_factorial_mul_factorial (by omega : d + r ≤ n),
        Nat.cast_mul, Nat.cast_mul, show n - (d + r) = n - r - d by omega]; ring
    rw [hleft, hright, mul_assoc A A (PowerSeries.rescale y B)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrn), ite_eq_right_iff.mpr (fun h ↦ absurd h hrn)]

/-- **Eq. 3.7 (duplication formula)**: For any scalar $a \in K$ and Brenke polynomial set
generated by $A(t) B(x t)$ with $a_0 \neq 0$,
$$P_n(a x) = \sum_{m=0}^n \frac{n!}{m!} a^m \beta_{n-m} P_m(x), \qquad
\sum_{k=0}^\infty \beta_k t^k = \frac{A(t)}{A(a t)}.$$ -/
theorem brenkePoly_comp_C_mul_X {K : Type*} [Field K] [CharZero K]
    {A B : PowerSeries K} (hA : PowerSeries.coeff 0 A ≠ 0) (a : K) (n : ℕ) :
    (brenkePoly A B n).comp (Polynomial.C a * Polynomial.X) =
      ∑ m ∈ Finset.range (n + 1),
        (((n ! : K) / (m ! : K)) * a ^ m *
          PowerSeries.coeff (n - m) (A * (PowerSeries.rescale a A)⁻¹)) • brenkePoly A B m := by
  have hresc0 : PowerSeries.coeff 0 (PowerSeries.rescale a A) ≠ 0 := by
    simpa [PowerSeries.coeff_rescale] using hA
  ext k
  have hcomp :
      ((brenkePoly A B n).comp (Polynomial.C a * Polynomial.X)).coeff k =
        a ^ k * (brenkePoly A B n).coeff k := by
    induction brenkePoly A B n using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial m c =>
        rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        split_ifs <;> simp_all [mul_comm]
  rw [hcomp, coeff_finset_sum_poly, sum_range_smul_brenkePoly_coeff]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), coeff_brenkePoly,
      ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), sum_Ico_shift_eq_range hkn]
    have hconv :
        ∑ d ∈ Finset.range (n - k + 1),
          ((n ! : K) / ((d + k)! : K) * a ^ (d + k) *
            PowerSeries.coeff (n - (d + k)) (A * (PowerSeries.rescale a A)⁻¹)) *
            (((d + k)! : K) * PowerSeries.coeff k B * PowerSeries.coeff (d + k - k) A) =
        (n ! : K) * PowerSeries.coeff k B * a ^ k *
          PowerSeries.coeff (n - k)
            (PowerSeries.rescale a A * (A * (PowerSeries.rescale a A)⁻¹)) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [PowerSeries.coeff_rescale, Nat.add_sub_cancel, pow_add]
      rw [show n - (d + k) = n - k - d by omega]
      have hdfac : (((d + k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (d + k).factorial_ne_zero
      field_simp [hdfac]
    have hcancel : PowerSeries.rescale a A * (A * (PowerSeries.rescale a A)⁻¹) = A := by
      rw [← mul_assoc, mul_comm (PowerSeries.rescale a A) A, mul_assoc,
        powerSeries_mul_inv_eq_one hresc0, mul_one]
    rw [hconv, hcancel]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), coeff_brenkePoly,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), mul_zero]

/-- **Eq. 3.7 (connection-coefficient corollary)**: The connection coefficients expanding
$P_n(a x)$ in $\{P_m(x)\}$ are $C_m(n) = \frac{n!}{m!} a^m [t^{n-m}](A(t)/A(a t))$. -/
theorem connCoeff_brenke_comp_C_mul_X {K : Type*} [Field K] [CharZero K]
    {A B : PowerSeries K} (hA : PowerSeries.coeff 0 A ≠ 0)
    (hB : ∀ k : ℕ, PowerSeries.coeff k B ≠ 0) (a : K) {m n : ℕ} (hmn : m ≤ n) :
    connCoeff (brenkePoly A B)
        (fun k ↦ (brenkePoly A B k).comp (Polynomial.C a * Polynomial.X)) m n =
      ((n ! : K) / (m ! : K)) * a ^ m *
        PowerSeries.coeff (n - m) (A * (PowerSeries.rescale a A)⁻¹) :=
  (connCoeff_unique
    (Q := fun k ↦ (brenkePoly A B k).comp (Polynomial.C a * Polynomial.X))
    (isPolynomialSet_brenkePoly hA hB) (brenkePoly_comp_C_mul_X hA a n) m hmn).symm

end ConnectionProblem

/-! ### Section 3.2: Linearization Problems for Brenke Polynomial Sets -/

section LinearizationProblem

/-- The transfer operator $\theta^{(i)}$ sending $t^n \mapsto n! b_n^{(i)} t^n$ (Eq. 3.11). -/
def brenkeMonomialTransfer {K : Type*} [Field K] (B : PowerSeries K) :
    PowerSeries K →ₗ[K] PowerSeries K :=
  transferSeries (fun _ ↦ (1 : K)) (fun n ↦ (n ! : K) * PowerSeries.coeff n B)

/-- The inverse transfer operator $(\theta^{(i)})^{-1}$ sending
$t^n \mapsto \frac{1}{n! b_n^{(i)}} t^n$ (Eq. 3.11). -/
def brenkeMonomialTransferInv {K : Type*} [Field K] (B : PowerSeries K) :
    PowerSeries K →ₗ[K] PowerSeries K :=
  transferSeries (fun n ↦ (n ! : K) * PowerSeries.coeff n B) (fun _ ↦ (1 : K))

@[simp] theorem coeff_brenkeMonomialTransfer {K : Type*} [Field K] (B f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (brenkeMonomialTransfer B f) =
      (n ! : K) * PowerSeries.coeff n B * PowerSeries.coeff n f := by
  simp [brenkeMonomialTransfer]

@[simp] theorem coeff_brenkeMonomialTransferInv {K : Type*} [Field K] (B f : PowerSeries K)
    (n : ℕ) : PowerSeries.coeff n (brenkeMonomialTransferInv B f) =
      ((n ! : K) * PowerSeries.coeff n B)⁻¹ * PowerSeries.coeff n f := by
  simp [brenkeMonomialTransferInv]

/-- Construct a multivariate formal power series from its coefficient function. -/
@[expose] def bivariateMk {σ R : Type*} (f : (σ →₀ ℕ) → R) : MvPowerSeries σ R := f

@[simp] theorem coeff_bivariateMk {σ R : Type*} [Semiring R] (f : (σ →₀ ℕ) → R) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (bivariateMk f) = f α := rfl

private def pairFinsupp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private lemma pairFinsupp_apply_zero (a b : ℕ) : pairFinsupp a b 0 = a := by
  simp [pairFinsupp]

@[simp] private lemma pairFinsupp_apply_one (a b : ℕ) : pairFinsupp a b 1 = b := by
  simp [pairFinsupp]

private lemma pairFinsupp_eq_iff (a b c d : ℕ) :
    (pairFinsupp a b = pairFinsupp c d) ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨by simpa using congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 0) h,
    by simpa using congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 1) h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma sum_antidiagonal_pairFinsupp {M : Type*} [AddCommMonoid M]
    (i j : ℕ) (f : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → M) :
    ∑ p ∈ Finset.antidiagonal (pairFinsupp i j), f p.1 p.2 =
      ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (j + 1),
        f (pairFinsupp (i - n) (j - m)) (pairFinsupp n m) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p ↦ (p.2 0, p.2 1))
    (fun nm ↦ (pairFinsupp (i - nm.1) (j - nm.2), pairFinsupp nm.1 nm.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = i := by simpa using congr_arg (fun α : Fin 2 →₀ ℕ ↦ α 0) hp
    have h1 : p.1 1 + p.2 1 = j := by simpa using congr_arg (fun α : Fin 2 →₀ ℕ ↦ α 1) hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro nm hnm; simp only [Finset.mem_product, Finset.mem_range] at hnm
    rw [Finset.mem_antidiagonal]; ext idx; fin_cases idx <;> simp <;> omega
  · intro p hp; rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = i := by simpa using congr_arg (fun α : Fin 2 →₀ ℕ ↦ α 0) hp
    have h1 : p.1 1 + p.2 1 = j := by simpa using congr_arg (fun α : Fin 2 →₀ ℕ ↦ α 1) hp
    ext idx <;> fin_cases idx <;> simp <;> omega
  · intro nm _; simp
  · intro p hp; rw [Finset.mem_antidiagonal] at hp
    have h0 : p.1 0 + p.2 0 = i := by simpa using congr_arg (fun α : Fin 2 →₀ ℕ ↦ α 0) hp
    have h1 : p.1 1 + p.2 1 = j := by simpa using congr_arg (fun α : Fin 2 →₀ ℕ ↦ α 1) hp
    have hp1 : p.1 = pairFinsupp (i - p.2 0) (j - p.2 1) := by
      ext idx; fin_cases idx <;> simp <;> omega
    have hp2 : p.2 = pairFinsupp (p.2 0) (p.2 1) := by ext idx; fin_cases idx <;> simp
    rw [← hp1, ← hp2]

/-- Substitution $f(s)$ of a univariate formal power series into the first variable $s = X_0$ of
$R\llbracket s, t \rrbracket$. -/
def embed₀ {R : Type*} [CommRing R] : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X (0 : Fin 2))).toRingHom

theorem embed₀_apply {R : Type*} [CommRing R] (f : PowerSeries R) :
    embed₀ f = PowerSeries.subst (MvPowerSeries.X 0) f :=
  congr_fun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X (0 : Fin 2))) f

@[simp] theorem coeff_embed₀ {R : Type*} [CommRing R] (f : PowerSeries R) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (embed₀ f) = if α 1 = 0 then PowerSeries.coeff (α 0) f else 0 := by
  rw [embed₀_apply, PowerSeries.coeff_subst_single]
  by_cases h1 : α 1 = 0
  · have heq : α = Finsupp.single 0 (α 0) := by ext idx; fin_cases idx <;> simp [h1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  · have hne : α ≠ Finsupp.single 0 (α 0) := fun heq ↦ by
      have hval := congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 1) heq
      simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hval; exact h1 hval
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Substitution $f(t)$ of a univariate formal power series into the second variable $t = X_1$ of
$R\llbracket s, t \rrbracket$. -/
def embed₁ {R : Type*} [CommRing R] : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X (1 : Fin 2))).toRingHom

theorem embed₁_apply {R : Type*} [CommRing R] (f : PowerSeries R) :
    embed₁ f = PowerSeries.subst (MvPowerSeries.X 1) f :=
  congr_fun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X (1 : Fin 2))) f

@[simp] theorem coeff_embed₁ {R : Type*} [CommRing R] (f : PowerSeries R) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (embed₁ f) = if α 0 = 0 then PowerSeries.coeff (α 1) f else 0 := by
  rw [embed₁_apply, PowerSeries.coeff_subst_single]
  by_cases h0 : α 0 = 0
  · have heq : α = Finsupp.single 1 (α 1) := by ext idx; fin_cases idx <;> simp [h0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  · have hne : α ≠ Finsupp.single 1 (α 1) := fun heq ↦ by
      have hval := congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 0) heq
      simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hval; exact h0 hval
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Substitution $f(s + t)$ of a univariate formal power series into $s + t = X_0 + X_1$ in
$R\llbracket s, t \rrbracket$. -/
def embedAdd {R : Type*} [CommRing R] : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  (PowerSeries.substAlgHom
    ((PowerSeries.HasSubst.X (0 : Fin 2)).add (PowerSeries.HasSubst.X (1 : Fin 2)))).toRingHom

theorem embedAdd_apply {R : Type*} [CommRing R] (f : PowerSeries R) :
    embedAdd f = PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) f :=
  congr_fun (PowerSeries.coe_substAlgHom
    ((PowerSeries.HasSubst.X (0 : Fin 2)).add (PowerSeries.HasSubst.X (1 : Fin 2)))) f

@[simp] theorem coeff_embedAdd {R : Type*} [CommRing R] (f : PowerSeries R) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (embedAdd f) =
      ((α 0 + α 1).choose (α 0) : R) * PowerSeries.coeff (α 0 + α 1) f := by
  rw [embedAdd_apply]; exact PowerSeries.coeff_subst_X_zero_add_X_one f α

private lemma coeff_mvMul_pairFinsupp {R : Type*} [CommSemiring R]
    (u v : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    MvPowerSeries.coeff (pairFinsupp a b) (u * v) =
      ∑ n ∈ Finset.range (a + 1), ∑ m ∈ Finset.range (b + 1),
        MvPowerSeries.coeff (pairFinsupp (a - n) (b - m)) u *
          MvPowerSeries.coeff (pairFinsupp n m) v := by
  rw [MvPowerSeries.coeff_mul]
  convert sum_antidiagonal_pairFinsupp a b
    (fun x y ↦ MvPowerSeries.coeff x u * MvPowerSeries.coeff y v)

private lemma coeff_embed₀_mul_embed₁ {R : Type*} [CommRing R]
    (f g : PowerSeries R) (a b : ℕ) :
    MvPowerSeries.coeff (pairFinsupp a b) (embed₀ f * embed₁ g) =
      PowerSeries.coeff a f * PowerSeries.coeff b g := by
  rw [coeff_mvMul_pairFinsupp]
  simp only [coeff_embed₀, coeff_embed₁, pairFinsupp_apply_zero, pairFinsupp_apply_one]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, ↓reduceIte]; rw [Finset.sum_eq_single b]
    · simp
    · intro m hm hmb; simp only [Finset.mem_range] at hm; simp [show b - m ≠ 0 by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · intro n _ hn0; refine Finset.sum_eq_zero fun m _ ↦ ?_; simp [hn0]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma coeff_bivariate_linSeries {K : Type*} [Field K] [CharZero K]
    (A₁ B₁ A₂ B₂ A₃ B₃ : PowerSeries K) (i j k : ℕ) :
    ((k ! : K)⁻¹) *
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (embed₀ A₂ * embed₁ A₃ *
          bivariateMk fun α : Fin 2 →₀ ℕ ↦
            (((α 0)! : K) * PowerSeries.coeff (α 0) B₂) *
              (((α 1)! : K) * PowerSeries.coeff (α 1) B₃) *
              MvPowerSeries.coeff α
                (embedAdd (brenkeMonomialTransferInv B₁ (PowerSeries.monomial k 1 * A₁⁻¹)))) =
      ((k ! : K)⁻¹) *
        ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (j + 1),
          if k ≤ n + m then
            (PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
              PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
              PowerSeries.coeff (n + m - k) A₁⁻¹
          else 0 := by
  change ((k ! : K)⁻¹) * MvPowerSeries.coeff (pairFinsupp i j) (embed₀ A₂ * embed₁ A₃ * _) = _
  rw [coeff_mvMul_pairFinsupp]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_embed₀_mul_embed₁, coeff_bivariateMk]
  simp only [pairFinsupp_apply_zero, pairFinsupp_apply_one, coeff_embedAdd,
    coeff_brenkeMonomialTransferInv, coeff_monomial_mul_series]
  have hchoose : ((n ! : K) * (m ! : K)) * ((n + m).choose n : K) = ((n + m)! : K) := by
    have hnat : n ! * m ! * (n + m).choose n = (n + m)! := by
      rw [← Nat.choose_symm (Nat.le_add_right n m), Nat.add_sub_cancel_left]
      exact (by ring : n ! * m ! * (n + m).choose m = (n + m).choose m * n ! * m !).trans
        (Nat.add_choose_mul_factorial_mul_factorial n m)
    exact_mod_cast hnat
  have hnmfac : (((n + m)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n + m).factorial_ne_zero
  split_ifs with hknm
  · by_cases hB₁nm : PowerSeries.coeff (n + m) B₁ = 0
    · simp [hB₁nm]
    · calc
        PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
            ((n ! : K) * PowerSeries.coeff n B₂ * ((m ! : K) * PowerSeries.coeff m B₃) *
              (((n + m).choose n : K) *
                ((((n + m)! : K) * PowerSeries.coeff (n + m) B₁)⁻¹ *
                  PowerSeries.coeff (n + m - k) A₁⁻¹)))
          = (((n ! : K) * (m ! : K)) * ((n + m).choose n : K)) *
              (((n + m)! : K) * PowerSeries.coeff (n + m) B₁)⁻¹ *
              (PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ *
                PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
                PowerSeries.coeff (n + m - k) A₁⁻¹) := by ring
        _ = (PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
              PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
              PowerSeries.coeff (n + m - k) A₁⁻¹ := by
            rw [hchoose]; field_simp [hnmfac, hB₁nm]
  · ring

private lemma linCoeff_brenke_eq_sum {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ A₃ B₃ : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hB₁ : ∀ k : ℕ, PowerSeries.coeff k B₁ ≠ 0)
    {i j k : ℕ} (hk : k ≤ i + j) :
    linCoeff (brenkePoly A₁ B₁) (brenkePoly A₂ B₂) (brenkePoly A₃ B₃) i j k =
      ((i ! : K) * (j ! : K) / (k ! : K)) *
        ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (j + 1),
          if k ≤ n + m then
            (PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
              PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
              PowerSeries.coeff (n + m - k) A₁⁻¹
          else 0 := by
  set P := brenkePoly A₁ B₁; set R := brenkePoly A₂ B₂; set S := brenkePoly A₃ B₃
  have hprod :
      R i * S j = ∑ r ∈ Finset.range (i + j + 1),
        (((i ! : K) * (j ! : K) / (r ! : K)) *
          ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (j + 1),
            if r ≤ n + m then
              (PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
                PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
                PowerSeries.coeff (n + m - r) A₁⁻¹
            else 0) • P r := by
    have hRi : R i = ∑ n ∈ Finset.range (i + 1),
        ((i ! : K) * PowerSeries.coeff n B₂ * PowerSeries.coeff (i - n) A₂) •
          (Polynomial.X : K[X]) ^ n := by
      have hifac : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      rw [show R i = (i ! : K) • (((i ! : K)⁻¹) • R i) by
          rw [smul_smul, mul_inv_cancel₀ hifac, one_smul],
        brenkePoly_eq_sum_monomial, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [smul_smul]; ring_nf
    have hSj : S j = ∑ m ∈ Finset.range (j + 1),
        ((j ! : K) * PowerSeries.coeff m B₃ * PowerSeries.coeff (j - m) A₃) •
          (Polynomial.X : K[X]) ^ m := by
      have hjfac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      rw [show S j = (j ! : K) • (((j ! : K)⁻¹) • S j) by
          rw [smul_smul, mul_inv_cancel₀ hjfac, one_smul],
        brenkePoly_eq_sum_monomial, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [smul_smul]; ring_nf
    rw [hRi, hSj, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
    have hX : ∀ n ∈ Finset.range (i + 1), ∀ m ∈ Finset.range (j + 1),
        (((i ! : K) * PowerSeries.coeff n B₂ * PowerSeries.coeff (i - n) A₂) *
          ((j ! : K) * PowerSeries.coeff m B₃ * PowerSeries.coeff (j - m) A₃)) •
            (Polynomial.X : K[X]) ^ (n + m) =
        ∑ r ∈ Finset.range (i + j + 1),
          if r ≤ n + m then
            (((i ! : K) * (j ! : K) / (r ! : K)) *
              ((PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
                PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
                PowerSeries.coeff (n + m - r) A₁⁻¹)) • P r
          else (0 : K[X]) := by
      intro n hn m hm; simp only [Finset.mem_range] at hn hm
      have hb1 : PowerSeries.coeff (n + m) B₁ ≠ 0 := hB₁ (n + m)
      have hXnm : (Polynomial.X : K[X]) ^ (n + m) =
          (PowerSeries.coeff (n + m) B₁)⁻¹ • ∑ r ∈ Finset.range (n + m + 1),
            PowerSeries.coeff (n + m - r) A₁⁻¹ • (((r ! : K)⁻¹) • P r) := by
        rw [← monomial_eq_sum_brenkePoly hA₁ hB₁ (n + m), smul_smul, inv_mul_cancel₀ hb1, one_smul]
      rw [hXnm, smul_smul, Finset.smul_sum,
        ← Finset.sum_range_add_sum_Ico _ (by omega : n + m + 1 ≤ i + j + 1)]
      have hzero :
          (∑ r ∈ Finset.Ico (n + m + 1) (i + j + 1),
            if r ≤ n + m then
              (((i ! : K) * (j ! : K) / (r ! : K)) *
                ((PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
                  PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
                  PowerSeries.coeff (n + m - r) A₁⁻¹)) • P r
            else (0 : K[X])) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_; simp only [Finset.mem_Ico] at hr
        simp [show ¬ (r ≤ n + m) by omega]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_; simp only [Finset.mem_range] at hr
      simp only [show r ≤ n + m by omega, ↓reduceIte, smul_smul]; congr 1
      have hrfac : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      field_simp [hb1, hrfac]
    rw [Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ hX n hn m hm,
      Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← zero_smul K (P r), ← ite_smul, ← Finset.sum_smul]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  exact (linCoeff_unique (isPolynomialSet_brenkePoly hA₁ hB₁) hprod k hk).symm

/-- **Theorem 3.2** (Eq. 3.10): Bivariate generating function for the linearization coefficients
$L_{ij}(k)$ of three Brenke polynomial sets $P_n, R_n, S_n$:
$$\frac{A_2(s) A_3(t)}{k!} \theta_s^{(2)} \theta_t^{(3)} (\theta_{s+t}^{(1)})^{-1}
\left(\frac{(s+t)^k}{A_1(s+t)}\right) = \sum_{i, j \ge 0} \frac{L_{ij}(k)}{i! j!} s^i t^j.$$ -/
theorem brenke_linCoeff_genSeries {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ A₃ B₃ : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hA₃ : PowerSeries.coeff 0 A₃ ≠ 0) (hB₁ : ∀ k : ℕ, PowerSeries.coeff k B₁ ≠ 0)
    (hB₂ : ∀ k : ℕ, PowerSeries.coeff k B₂ ≠ 0) (hB₃ : ∀ k : ℕ, PowerSeries.coeff k B₃ ≠ 0)
    (i j k : ℕ) :
    ((k ! : K)⁻¹) *
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (embed₀ A₂ * embed₁ A₃ *
          bivariateMk fun α : Fin 2 →₀ ℕ ↦
            (((α 0)! : K) * PowerSeries.coeff (α 0) B₂) *
              (((α 1)! : K) * PowerSeries.coeff (α 1) B₃) *
              MvPowerSeries.coeff α
                (embedAdd (brenkeMonomialTransferInv B₁ (PowerSeries.monomial k 1 * A₁⁻¹)))) =
      linCoeff (brenkePoly A₁ B₁) (brenkePoly A₂ B₂) (brenkePoly A₃ B₃) i j k /
        ((i ! : K) * (j ! : K)) := by
  have _ := hA₂; have _ := hA₃; have _ := hB₂; have _ := hB₃
  rw [coeff_bivariate_linSeries]
  by_cases hk : k ≤ i + j
  · rw [linCoeff_brenke_eq_sum hA₁ hB₁ hk]
    have hifac : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hjfac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hkfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hifac, hjfac, hkfac]
  · rw [linCoeff_eq_zero_of_lt (natDegree_brenkePoly_le A₂ B₂ i)
      (natDegree_brenkePoly_le A₃ B₃ j) (by omega), zero_div, _root_.mul_eq_zero]
    right; refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_range] at hn hm; simp [show ¬ (k ≤ n + m) by omega]

/-- **Eq. 3.12 (Carlitz formula)**: Bivariate generating function for the linearization
coefficients of three Appell polynomial sets ($B_1 = B_2 = B_3 = \exp$):
$$\frac{A_2(s) A_3(t)}{A_1(s+t)} \frac{(s+t)^k}{k!} =
\sum_{i, j = 0}^\infty \frac{L_{ij}(k)}{i! j!} s^i t^j.$$ -/
theorem appell_linCoeff_genSeries {K : Type*} [Field K] [CharZero K]
    {A₁ A₂ A₃ : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hA₃ : PowerSeries.coeff 0 A₃ ≠ 0) (i j k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (embed₀ A₂ * embed₁ A₃ *
          embedAdd (PowerSeries.monomial k ((k ! : K)⁻¹) * A₁⁻¹)) =
      linCoeff (brenkePoly A₁ (PowerSeries.exp K))
          (brenkePoly A₂ (PowerSeries.exp K))
          (brenkePoly A₃ (PowerSeries.exp K)) i j k /
        ((i ! : K) * (j ! : K)) := by
  have hexp : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.exp K) ≠ 0 := fun n ↦ by
    rw [coeff_exp_eq_inv_factorial]; exact inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have h := brenke_linCoeff_genSeries hA₁ hA₂ hA₃ hexp hexp hexp i j k
  have hinv_exp :
      brenkeMonomialTransferInv (PowerSeries.exp K) (PowerSeries.monomial k 1 * A₁⁻¹) =
        PowerSeries.monomial k 1 * A₁⁻¹ := by
    ext n; rw [coeff_brenkeMonomialTransferInv, coeff_exp_eq_inv_factorial,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), inv_one, one_mul]
  have hmk_one :
      (bivariateMk fun α : Fin 2 →₀ ℕ ↦
        (((α 0)! : K) * PowerSeries.coeff (α 0) (PowerSeries.exp K)) *
          (((α 1)! : K) * PowerSeries.coeff (α 1) (PowerSeries.exp K)) *
          MvPowerSeries.coeff α (embedAdd (PowerSeries.monomial k 1 * A₁⁻¹))) =
      embedAdd (PowerSeries.monomial k 1 * A₁⁻¹) := by
    refine MvPowerSeries.ext fun α ↦ ?_
    rw [coeff_bivariateMk, coeff_exp_eq_inv_factorial, coeff_exp_eq_inv_factorial,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (α 0).factorial_ne_zero),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (α 1).factorial_ne_zero), one_mul, one_mul]
  rw [hinv_exp, hmk_one] at h
  have hsmul :
      ((k ! : K)⁻¹) * MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
          (embed₀ A₂ * embed₁ A₃ * embedAdd (PowerSeries.monomial k 1 * A₁⁻¹)) =
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (embed₀ A₂ * embed₁ A₃ * embedAdd (PowerSeries.monomial k ((k ! : K)⁻¹) * A₁⁻¹)) := by
    have hmon : PowerSeries.monomial k ((k ! : K)⁻¹) =
        PowerSeries.C ((k ! : K)⁻¹) * PowerSeries.monomial k (1 : K) := by
      ext n; simp [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul]
    have hC : embedAdd (PowerSeries.C ((k ! : K)⁻¹)) = MvPowerSeries.C ((k ! : K)⁻¹) := by
      refine MvPowerSeries.ext fun α ↦ ?_
      rw [coeff_embedAdd, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
      by_cases hα0 : α = 0
      · subst hα0; simp
      · have hne : α 0 + α 1 ≠ 0 := fun hsum ↦ hα0 (by ext idx; fin_cases idx <;> simp <;> omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hα0), mul_zero]
    rw [hmon, mul_assoc (PowerSeries.C _), map_mul embedAdd (PowerSeries.C _), hC, ← mul_assoc,
      mul_comm (embed₀ A₂ * embed₁ A₃) (MvPowerSeries.C _),
      mul_assoc (MvPowerSeries.C ((k ! : K)⁻¹)), MvPowerSeries.coeff_C_mul]
  rwa [hsmul] at h

/-- The $n$-th physicist Hermite polynomial $H_n(x)$ generated by
$e^{-t^2} e^{2 x t} = \sum_{n=0}^\infty H_n(x) \frac{t^n}{n!}$ (Eq. 3.13). -/
def hermitePoly {K : Type*} [Field K] [CharZero K] (n : ℕ) : K[X] :=
  brenkePoly
    (PowerSeries.expand 2 (by decide : 2 ≠ 0) (PowerSeries.rescale (-1 : K) (PowerSeries.exp K)))
    (PowerSeries.rescale (2 : K) (PowerSeries.exp K)) n

@[simp] theorem coeff_hermitePoly {K : Type*} [Field K] [CharZero K] (n m : ℕ) :
    (hermitePoly (K := K) n).coeff m =
      if m ≤ n then
        (n ! : K) * PowerSeries.coeff m (PowerSeries.rescale (2 : K) (PowerSeries.exp K)) *
          PowerSeries.coeff (n - m)
            (PowerSeries.expand 2 (by decide : 2 ≠ 0)
              (PowerSeries.rescale (-1 : K) (PowerSeries.exp K)))
      else 0 := by
  simp [hermitePoly]

private lemma subst_exp_add {K : Type*} [Field K] [CharZero K]
    {u v : MvPowerSeries (Fin 2) K}
    (hu0 : MvPowerSeries.constantCoeff u = 0) (hv0 : MvPowerSeries.constantCoeff v = 0) :
    PowerSeries.subst (u + v) (PowerSeries.exp K) =
      PowerSeries.subst u (PowerSeries.exp K) * PowerSeries.subst v (PowerSeries.exp K) := by
  have hbase :
      PowerSeries.subst
          ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X (1 : Fin 2))
          (PowerSeries.exp K) =
        PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K)
            (PowerSeries.exp K) *
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K)
            (PowerSeries.exp K) := by
    refine MvPowerSeries.ext fun e ↦ ?_
    rw [PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_subst_X_zero_subst_mul_X_one,
      coeff_exp_eq_inv_factorial, coeff_exp_eq_inv_factorial, coeff_exp_eq_inv_factorial,
      ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1)),
      Nat.add_sub_cancel_left, Nat.cast_mul, Nat.cast_mul]
    have h0 : ((e 0)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (e 0).factorial_ne_zero
    have h1 : ((e 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (e 1).factorial_ne_zero
    have hch : (((e 0 + e 1).choose (e 0) : K)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (e 0) (e 1))).ne'
    field_simp [h0, h1, hch]
  let w : Fin 2 → MvPowerSeries (Fin 2) K := ![u, v]
  have hw : MvPowerSeries.HasSubst w :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun idx ↦ by fin_cases idx <;> simp [w, hu0, hv0]
  let _ : UniformSpace K := ⊥
  have _ : DiscreteUniformity K := ⟨rfl⟩
  have happly := congr_arg (MvPowerSeries.substAlgHom hw) hbase
  rw [map_mul] at happly
  have h0 : MvPowerSeries.substAlgHom hw
      (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K)
        (PowerSeries.exp K)) = PowerSeries.subst u (PowerSeries.exp K) := by
    rw [MvPowerSeries.coe_substAlgHom hw, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin 2)).const hw,
      MvPowerSeries.subst_X hw 0]
    rfl
  have h1 : MvPowerSeries.substAlgHom hw
      (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K)
        (PowerSeries.exp K)) = PowerSeries.subst v (PowerSeries.exp K) := by
    rw [MvPowerSeries.coe_substAlgHom hw, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (1 : Fin 2)).const hw,
      MvPowerSeries.subst_X hw 1]
    rfl
  have h01 : MvPowerSeries.substAlgHom hw
      (PowerSeries.subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X (1 : Fin 2))
        (PowerSeries.exp K)) = PowerSeries.subst (u + v) (PowerSeries.exp K) := by
    rw [MvPowerSeries.coe_substAlgHom hw, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply
        ((PowerSeries.HasSubst.X (0 : Fin 2)).add (PowerSeries.HasSubst.X (1 : Fin 2))).const hw,
      MvPowerSeries.subst_add hw, MvPowerSeries.subst_X hw 0, MvPowerSeries.subst_X hw 1]
    rfl
  rw [h0, h1, h01] at happly; exact happly

private lemma hermite_gauss_identity {K : Type*} [Field K] [CharZero K] :
    let A : PowerSeries K :=
      PowerSeries.expand 2 (by decide : 2 ≠ 0) (PowerSeries.rescale (-1 : K) (PowerSeries.exp K))
    embed₀ A * embed₁ A * embedAdd A⁻¹ =
      bivariateMk fun α : Fin 2 →₀ ℕ ↦
        if α 0 = α 1 then (2 : K) ^ (α 0) * (((α 0)! : K)⁻¹) else 0 := by
  intro A
  let s : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0
  let t : MvPowerSeries (Fin 2) K := MvPowerSeries.X 1
  have h2st : PowerSeries.HasSubst (MvPowerSeries.C (2 : K) * (s * t)) := ⟨1, by simp [s, t]⟩
  have hA_subst : ∀ {u : MvPowerSeries (Fin 2) K} (hu0 : MvPowerSeries.constantCoeff u = 0),
      PowerSeries.subst u A = PowerSeries.subst (- u ^ 2) (PowerSeries.exp K) := by
    intro u hu0
    have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
    have hX2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : K⟦X⟧) :=
      PowerSeries.HasSubst.X_pow (by decide)
    have hsm : PowerSeries.HasSubst ((-1 : K) • PowerSeries.X : K⟦X⟧) :=
      PowerSeries.HasSubst.smul_X' (-1 : K)
    have hresc : A = PowerSeries.subst (PowerSeries.X ^ 2 : K⟦X⟧)
        (PowerSeries.subst ((-1 : K) • PowerSeries.X : K⟦X⟧) (PowerSeries.exp K)) := by
      ext n
      rw [PowerSeries.coeff_expand, PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
        Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with h2n
      · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst' hsm, finsum_eq_single _ (n / 2)]
        · simp only [smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_self, smul_eq_mul,
            mul_comm, one_mul]
        · intro d hd
          rw [smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd), smul_zero, smul_zero]
      · rfl
    have hu_sq : PowerSeries.subst u (PowerSeries.X ^ 2 : K⟦X⟧) = u ^ 2 := by
      rw [PowerSeries.subst_pow hu, PowerSeries.subst_X hu]
    have hu2 : PowerSeries.HasSubst (u ^ 2) := by
      simpa [hu_sq, PowerSeries.coe_substAlgHom] using hX2.comp hu
    rw [hresc, PowerSeries.subst_comp_subst_apply hX2 hu, hu_sq,
      PowerSeries.subst_comp_subst_apply hsm hu2,
      PowerSeries.subst_smul hu2 (-1 : K) PowerSeries.X, PowerSeries.subst_X hu2, neg_one_smul]
  have h0 : embed₀ A = PowerSeries.subst (- s ^ 2) (PowerSeries.exp K) := by
    rw [embed₀_apply]; exact hA_subst (by simp)
  have h1 : embed₁ A = PowerSeries.subst (- t ^ 2) (PowerSeries.exp K) := by
    rw [embed₁_apply]; exact hA_subst (by simp)
  have h01 : embedAdd A = PowerSeries.subst (- (s + t) ^ 2) (PowerSeries.exp K) := by
    rw [embedAdd_apply]; exact hA_subst (by simp)
  have hA0 : PowerSeries.coeff 0 A ≠ 0 := by
    simp [A, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]
  have hs0 : MvPowerSeries.constantCoeff (- s ^ 2) = 0 := by simp [s]
  have ht0 : MvPowerSeries.constantCoeff (- t ^ 2) = 0 := by simp [t]
  have hst0 : MvPowerSeries.constantCoeff (- (s + t) ^ 2) = 0 := by simp [s, t]
  have h20 : MvPowerSeries.constantCoeff (MvPowerSeries.C (2 : K) * (s * t)) = 0 := by simp [s, t]
  have hmul :
      embed₀ A * embed₁ A =
        embedAdd A * PowerSeries.subst (MvPowerSeries.C (2 : K) * (s * t)) (PowerSeries.exp K) := by
    rw [h0, h1, h01, ← subst_exp_add hs0 ht0, ← subst_exp_add hst0 h20]
    congr 1; simp only [map_ofNat]; ring
  rw [hmul, mul_assoc, mul_comm (PowerSeries.subst _ _), ← mul_assoc, ← map_mul embedAdd,
    powerSeries_mul_inv_eq_one hA0, map_one, one_mul]
  refine MvPowerSeries.ext fun α ↦ ?_
  rw [coeff_bivariateMk, PowerSeries.coeff_subst h2st]
  have hpow : ∀ d : ℕ,
      (MvPowerSeries.C (2 : K) * (s * t)) ^ d =
        MvPowerSeries.monomial (pairFinsupp d d) ((2 : K) ^ d) := by
    have hterm :
        (MvPowerSeries.C (2 : K) * (s * t)) = MvPowerSeries.monomial (pairFinsupp 1 1) (2 : K) := by
      have hp11 : pairFinsupp 1 1 = Finsupp.single 0 1 + Finsupp.single 1 1 := rfl
      rw [hp11, ← MvPowerSeries.monomial_zero_eq_C_apply]
      change MvPowerSeries.monomial 0 (2 : K) * (MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
      rw [MvPowerSeries.X_def 0, MvPowerSeries.X_def 1, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.monomial_mul_monomial]
      simp
    intro d
    induction d with
    | zero => simp [pairFinsupp]
    | succ d ih =>
        rw [pow_succ, ih, hterm, MvPowerSeries.monomial_mul_monomial, pow_succ]
        refine congr_arg (fun e ↦ MvPowerSeries.monomial e ((2 : K) ^ d * 2)) ?_
        ext idx; fin_cases idx <;> simp [pairFinsupp]
  simp_rw [hpow, MvPowerSeries.coeff_monomial, coeff_exp_eq_inv_factorial, smul_eq_mul]
  by_cases hα : α 0 = α 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), finsum_eq_single _ (α 0)]
    · have heq : α = pairFinsupp (α 0) (α 0) := by ext idx; fin_cases idx <;> simp [hα]
      rw [heq]; simp [mul_comm]
    · intro d hd
      have hne : α ≠ pairFinsupp d d := fun heq ↦ by
        have h0 := congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 0) heq
        simp only [pairFinsupp_apply_zero] at h0; exact hd h0.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    have hne : α ≠ pairFinsupp d d := fun heq ↦ by
      have h0 := congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 0) heq
      have h1 := congr_arg (fun β : Fin 2 →₀ ℕ ↦ β 1) heq
      simp only [pairFinsupp_apply_zero, pairFinsupp_apply_one] at h0 h1
      exact hα (h0.trans h1.symm)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- **Eq. 3.14 (Feldheim formula)**: Linearization formula for physicist Hermite polynomials:
$$H_i(x) H_j(x) = \sum_{k=0}^{\min(i, j)} \binom{i}{k} \binom{j}{k} 2^k k!
\, H_{i + j - 2k}(x).$$ -/
theorem hermitePoly_mul_eq_sum {K : Type*} [Field K] [CharZero K] (i j : ℕ) :
    hermitePoly (K := K) i * hermitePoly j =
      ∑ k ∈ Finset.range (min i j + 1),
        ((i.choose k : K) * (j.choose k : K) * (2 : K) ^ k * (k ! : K)) •
          hermitePoly (i + j - 2 * k) := by
  let A : PowerSeries K :=
    PowerSeries.expand 2 (by decide : 2 ≠ 0) (PowerSeries.rescale (-1 : K) (PowerSeries.exp K))
  let B : PowerSeries K := PowerSeries.rescale (2 : K) (PowerSeries.exp K)
  have hA0 : PowerSeries.coeff 0 A ≠ 0 := by
    simp [A, PowerSeries.coeff_expand, PowerSeries.coeff_rescale]
  have hB : ∀ n : ℕ, PowerSeries.coeff n B ≠ 0 := fun n ↦ by
    rw [PowerSeries.coeff_rescale, coeff_exp_eq_inv_factorial]
    exact mul_ne_zero (pow_ne_zero n two_ne_zero)
      (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  have hexp := mul_eq_sum_linCoeff (isPolynomialSet_brenkePoly hA0 hB)
    (natDegree_brenkePoly_le A B i) (natDegree_brenkePoly_le A B j)
  change brenkePoly A B i * brenkePoly A B j =
    ∑ k ∈ Finset.range (min i j + 1),
      ((i.choose k : K) * (j.choose k : K) * (2 : K) ^ k * (k ! : K)) •
        brenkePoly A B (i + j - 2 * k)
  rw [hexp]
  have hlin : ∀ r : ℕ,
      linCoeff (brenkePoly A B) (brenkePoly A B) (brenkePoly A B) i j r =
        if ∃ k ≤ min i j, i + j - 2 * k = r then
          (i.choose ((i + j - r) / 2) : K) * (j.choose ((i + j - r) / 2) : K) *
            (2 : K) ^ ((i + j - r) / 2) * (((i + j - r) / 2)! : K)
        else 0 := by
    intro r
    have hgen := brenke_linCoeff_genSeries hA0 hA0 hA0 hB hB hB i j r
    have hfacB : ∀ n : ℕ, (n ! : K) * PowerSeries.coeff n B = (2 : K) ^ n := fun n ↦ by
      rw [PowerSeries.coeff_rescale, coeff_exp_eq_inv_factorial]
      have hnfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hnfac]
    have hsub :
        (bivariateMk fun α : Fin 2 →₀ ℕ ↦
          (((α 0)! : K) * PowerSeries.coeff (α 0) B) *
            (((α 1)! : K) * PowerSeries.coeff (α 1) B) *
            MvPowerSeries.coeff α
              (embedAdd (brenkeMonomialTransferInv B (PowerSeries.monomial r 1 * A⁻¹)))) =
        embedAdd (PowerSeries.monomial r 1 * A⁻¹) := by
      refine MvPowerSeries.ext fun α ↦ ?_
      rw [coeff_bivariateMk, coeff_embedAdd, coeff_embedAdd,
        coeff_brenkeMonomialTransferInv, hfacB (α 0), hfacB (α 1), hfacB (α 0 + α 1), pow_add]
      have h2 : (2 : K) ^ (α 0) * (2 : K) ^ (α 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
      field_simp [h2]
    have hprod_embed :
        ((r ! : K)⁻¹) * MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
            (embed₀ A * embed₁ A * embedAdd (PowerSeries.monomial r 1 * A⁻¹)) =
        MvPowerSeries.coeff (pairFinsupp i j) ((embed₀ A * embed₁ A * embedAdd A⁻¹) *
            (MvPowerSeries.C ((r ! : K)⁻¹) * embedAdd (PowerSeries.monomial r 1))) := by
      rw [mul_comm (PowerSeries.monomial r 1) A⁻¹, map_mul embedAdd, ← mul_assoc,
        mul_comm (MvPowerSeries.C ((r ! : K)⁻¹)), ← mul_assoc, MvPowerSeries.coeff_mul_C,
        mul_comm]; rfl
    rw [hsub, hprod_embed, hermite_gauss_identity, coeff_mvMul_pairFinsupp] at hgen
    simp only [coeff_bivariateMk, MvPowerSeries.coeff_C_mul, coeff_embedAdd, pairFinsupp_apply_zero,
      pairFinsupp_apply_one, PowerSeries.coeff_monomial] at hgen
    have hsum :
        ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (j + 1),
          (if i - n = j - m then (2 : K) ^ (i - n) * (((i - n)! : K)⁻¹) else 0) *
            (((r ! : K)⁻¹) * (((n + m).choose n : K) * if n + m = r then 1 else 0)) =
        if ∃ k ≤ min i j, i + j - 2 * k = r then
          ((2 : K) ^ ((i + j - r) / 2) * ((((i + j - r) / 2)! : K)⁻¹)) * (((r ! : K)⁻¹) *
            ((i + j - ((i + j - r) / 2) * 2).choose (i - (i + j - r) / 2) : K))
        else 0 := by
      by_cases hex : ∃ k ≤ min i j, i + j - 2 * k = r
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
        rcases hex with ⟨k, hkmin, hkr⟩
        have hk_eq : (i + j - r) / 2 = k := by omega
        rw [hk_eq, Finset.sum_eq_single (i - k)]
        · rw [Finset.sum_eq_single (j - k)]
          · simp only [show i - (i - k) = k by omega, show j - (j - k) = k by omega,
              show i - k + (j - k) = r by omega, ↓reduceIte, show i + j - k * 2 = r by omega,
              mul_one]
          · intro m hm hmj; simp only [Finset.mem_range] at hm
            by_cases hcond : i - (i - k) = j - m
            · exact absurd (by omega : m = j - k) hmj
            · simp [hcond]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · intro n hn hni; simp only [Finset.mem_range] at hn
          refine Finset.sum_eq_zero fun m hm ↦ ?_; simp only [Finset.mem_range] at hm
          by_cases h1 : i - n = j - m
          · by_cases h2 : n + m = r
            · exact absurd (by omega : n = i - k) hni
            · simp [h1, h2]
          · simp [h1]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
        refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [Finset.mem_range] at hn hm
        by_cases h1 : i - n = j - m
        · by_cases h2 : n + m = r
          · exact absurd ⟨i - n, Nat.le_min.mpr ⟨by omega, by omega⟩, by omega⟩ hex
          · simp [h1, h2]
        · simp [h1]
    rw [hsum] at hgen
    have hifac : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hjfac : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    by_cases hex : ∃ k ≤ min i j, i + j - 2 * k = r
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)] at hgen ⊢
      rcases hex with ⟨k, hkmin, hkr⟩
      have hk_eq : (i + j - r) / 2 = k := by omega
      rw [hk_eq] at hgen ⊢
      have hki : k ≤ i := le_trans hkmin (Nat.min_le_left i j)
      have hkj : k ≤ j := le_trans hkmin (Nat.min_le_right i j)
      have hchoose_r :
          ((i + j - k * 2).choose (i - k) : K) * (((i - k)! : K) * ((j - k)! : K)) = (r ! : K) := by
        rw [show i + j - k * 2 = r by omega, show j - k = r - (i - k) by omega,
          ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc,
          Nat.choose_mul_factorial_mul_factorial (by omega)]
      have hchoose_i : (i.choose k : K) * ((k ! : K) * ((i - k)! : K)) = (i ! : K) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hki]
      have hchoose_j : (j.choose k : K) * ((k ! : K) * ((j - k)! : K)) = (j ! : K) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]
      have hrfac : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hkfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hikfac : (((i - k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (i - k).factorial_ne_zero
      have hjkfac : (((j - k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (j - k).factorial_ne_zero
      have hL : linCoeff (brenkePoly A B) (brenkePoly A B) (brenkePoly A B) i j r =
          ((i ! : K) * (j ! : K)) * ((2 : K) ^ k * ((k ! : K)⁻¹) *
            (((r ! : K)⁻¹) * ((i + j - k * 2).choose (i - k) : K))) := by
        rw [hgen]; field_simp [hifac, hjfac]
      rw [hL, ← hchoose_i, ← hchoose_j]
      have hcr : ((i + j - k * 2).choose (i - k) : K) =
          (r ! : K) / (((i - k)! : K) * ((j - k)! : K)) := by
        rw [eq_div_iff (mul_ne_zero hikfac hjkfac)]; exact hchoose_r
      rw [hcr]; field_simp [hkfac, hikfac, hjkfac, hrfac]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)] at hgen ⊢
      rw [eq_comm, div_eq_zero_iff] at hgen
      exact hgen.resolve_right (mul_ne_zero hifac hjfac)
  simp_rw [hlin, ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun r ↦ (i + j - r) / 2) (fun k ↦ i + j - 2 * k) ?_ ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨k, hkmin, hkr⟩; exact Finset.mem_range.mpr (by omega)
  · intro k hk; simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
    exact ⟨by omega, ⟨k, by omega, rfl⟩⟩
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨k, _, hkr⟩; omega
  · intro k hk; simp only [Finset.mem_range] at hk; omega
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨k, hkmin, hkr⟩
    rw [show (i + j - r) / 2 = k by omega, show i + j - 2 * k = r by omega]

/-- **Eq. 3.15**: Explicit triple-sum expression for the linearization coefficients of three
Brenke polynomial sets for `k ≤ i + j`:
$$L_{ij}(k) = \frac{i! j!}{k!} \sum_{n=0}^i \sum_{m=0}^j
\frac{b_n^{(2)} b_m^{(3)}}{b_{n+m}^{(1)}} a_{i-n}^{(2)} a_{j-m}^{(3)}
\widehat{a}_{n+m-k}^{(1)}.$$ -/
theorem linCoeff_brenke {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ A₃ B₃ : PowerSeries K}
    (hA₁ : PowerSeries.coeff 0 A₁ ≠ 0) (hA₂ : PowerSeries.coeff 0 A₂ ≠ 0)
    (hA₃ : PowerSeries.coeff 0 A₃ ≠ 0) (hB₁ : ∀ k : ℕ, PowerSeries.coeff k B₁ ≠ 0)
    (hB₂ : ∀ k : ℕ, PowerSeries.coeff k B₂ ≠ 0) (hB₃ : ∀ k : ℕ, PowerSeries.coeff k B₃ ≠ 0)
    {i j k : ℕ} (hk : k ≤ i + j) :
    linCoeff (brenkePoly A₁ B₁) (brenkePoly A₂ B₂) (brenkePoly A₃ B₃) i j k =
      ((i ! : K) * (j ! : K) / (k ! : K)) *
        ∑ n ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (j + 1),
          if k ≤ n + m then
            (PowerSeries.coeff n B₂ * PowerSeries.coeff m B₃ / PowerSeries.coeff (n + m) B₁) *
              PowerSeries.coeff (i - n) A₂ * PowerSeries.coeff (j - m) A₃ *
              PowerSeries.coeff (n + m - k) A₁⁻¹
          else 0 := by
  have _ := hA₂; have _ := hA₃; have _ := hB₂; have _ := hB₃
  exact linCoeff_brenke_eq_sum hA₁ hB₁ hk

end LinearizationProblem

end Papers.arxiv_2301_13643
