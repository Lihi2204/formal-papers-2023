module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Avitabile, Sandro Mattarei, "The
   Artin-Hasse series and Laguerre polynomials modulo a prime", arXiv:2308.14736,
   https://arxiv.org/abs/2308.14736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14736.LaguerreSeries
import Papers.arxiv_2308_14736.StirlingHelpers
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Explicit Coefficient Formula for `E_p(X)` Below Degree `p^2`

Formalization (under standard Lean axioms) of the truncated Laguerre polynomial
`L_{p-1}^{(-X^p)}(X)`, the congruence `S(X) ≡ L_{p-1}^{(-X^p)}(X) (mod X^{p^2})`, the
coefficients of `laguerreFactorF p` below degree `p`, Proposition `\label{le:a_rp+k}` expressing
`a_{rp+k}` (`0 ≤ r, k < p`) explicitly in terms of unsigned Stirling numbers of the first kind and
the coefficients `a_{jp}` (`0 ≤ j ≤ r`), and the concluding Remark on the mod-`p` recursive
formula `\eqref{eq:FR}` away from multiples of `p`, for Marina Avitabile and Sandro Mattarei,
*The Artin-Hasse series and Laguerre polynomials modulo a prime*, `arXiv:2308.14736`.

## Main declarations

* **Truncated Laguerre polynomial `L_{p-1}^{(-X^p)}(X)`**: `laguerreNegXPowPoly`,
  `laguerreNegXPowPoly_def`, `laguerreNegXPowPoly_eq_sum_ascPochhammer`,
  `laguerreNegXPowPoly_eq_sum_stirlingFirst`, `coeff_laguerreNegXPowPoly`.
* **Mod-`X^{p^2}` congruence for `S(X)`**: `X_pow_sq_dvd_frobeniusTail_sub_X_pow`,
  `X_pow_sq_dvd_laguerreSeries_sub_laguerreNegXPowPoly`, `coeff_laguerreSeries_of_lt_sq`.
* **Coefficients of `F(X)` and `\label{le:a_rp+k}`**: `laguerreCSeq`, `laguerreCSeq_def`,
  `laguerreCSeq_of_ne`, `laguerreCSeq_of_lt`, `laguerreCSeq_pred`,
  `artinHasseModCoeff_mul_add_eq_sum_factorF`, `coeff_laguerreFactorF_of_lt`,
  `artinHasseModCoeff_mul_add`, `artinHasseModCoeff_mul_add_eq`,
  `artinHasseModCoeff_mul_add_of_lt_pred`.
* **Concluding remark (`\eqref{eq:FR}` away from `p`-multiples)**: `not_dvd_mul_add_prime`,
  `artinHasseModCoeff_mul_add_recurrence`, `artinHasseModCoeff_mul_add_eq_of_eq_mul`,
  `artinHasseModCoeff_pred_mul_add`, `coeff_j0_mul_add_ne_zero`,
  `counterexample_concluding_remark_k_zero`, `counterexample_concluding_remark_index_bound`.

## Source correspondence

* `G_x_.tex` (`arXiv:2308.14736`):
  - Section 1 (Proposition 4, lines 250–262): statement of the explicit formula for `a_{rp+k}`
    (`0 ≤ r, k < p`).
  - Section 3 (lines 504–534): expansion of `L_{p-1}^{(-X^p)}(X)` via unsigned Stirling numbers of
    the first kind and proof of Proposition 4.
  - Concluding Remark (Remark 8, lines 536–543): mod-`p` recursive computation from Equation (6)
    for `n = rp + k` with `0 < k < p`.

## Formalization notes

Proposition 4 holds as stated. In the Concluding Remark (Remark 8, Section 3, lines 536–543), the
prose writes `0 ≤ k < p` and `i < r`; both bounds require sharpening to `0 < k < p` (at `k = 0`,
`p ∣ r * p` so `(r * p : ZMod p) = 0`) and `i ≤ r` (both Equation (6) at `n = r * p + 1` and the
`j = 0` term of Proposition 4 depend nontrivially on `a_{rp}`; witnessed in
`counterexample_concluding_remark_k_zero`, `coeff_j0_mul_add_ne_zero`, and
`counterexample_concluding_remark_index_bound`; see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Nat Polynomial

namespace Papers.arxiv_2308_14736

/-! ### Truncated Laguerre Polynomial `L_{p-1}^{(-X^p)}(X)` -/

/-- The univariate mod-`p` Laguerre polynomial
$L_{p-1}^{(-X^p)}(X) \in (\mathbb{Z}/p\mathbb{Z})[X]$ obtained by specializing the parameter
$\alpha$ of `laguerreModPoly p` to $-X^p$ and evaluating at $X$. -/
noncomputable def laguerreNegXPowPoly (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  (laguerreModPoly p (-(Polynomial.X ^ p : (ZMod p)[X]))).eval Polynomial.X

/-- Definitional unfolding of `laguerreNegXPowPoly`. -/
theorem laguerreNegXPowPoly_def (p : ℕ) [Fact p.Prime] :
    laguerreNegXPowPoly p =
      (laguerreModPoly p (-(Polynomial.X ^ p : (ZMod p)[X]))).eval Polynomial.X := by
  rfl

/-- Rising-Pochhammer expansion of `laguerreNegXPowPoly p`:
$L_{p-1}^{(-X^p)}(X) = \sum_{k=0}^{p-1} (-1)^{k+1} (X^p + 1)^{\overline{p-1-k}} X^k$. -/
theorem laguerreNegXPowPoly_eq_sum_ascPochhammer (p : ℕ) [Fact p.Prime] :
    laguerreNegXPowPoly p =
      ∑ k ∈ Finset.range p,
        (-1 : (ZMod p)[X]) ^ (k + 1) *
          (ascPochhammer (ZMod p) (p - 1 - k)).comp (Polynomial.X ^ p + 1) *
          Polynomial.X ^ k := by
  rw [laguerreNegXPowPoly_def, laguerreModPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < p := Finset.mem_range.mp hk
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.algebraMap_eq]
  have hdesc : (descPochhammer (ZMod p)[X] (p - 1 - k)).eval (-Polynomial.X ^ p - 1) =
      (descPochhammer (ZMod p) (p - 1 - k)).comp (-Polynomial.X ^ p - 1) := by
    rw [← descPochhammer_map (Polynomial.C : ZMod p →+* (ZMod p)[X]), Polynomial.eval_map,
      Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.algebraMap_eq]
  rw [hdesc, C_inv_factorial_mul_descPochhammer_comp_neg_sub_one p (Polynomial.X ^ p) hk']

/-- Explicit monomial expansion of `laguerreNegXPowPoly p` via unsigned Stirling numbers of the
first kind:
$L_{p-1}^{(-X^p)}(X) = \sum_{k=0}^{p-1} \sum_{j=0}^{p-1-k} (-1)^{k+1}
\genfrac{[}{]}{0pt}{}{p-k}{j+1} X^{pj + k}$. -/
theorem laguerreNegXPowPoly_eq_sum_stirlingFirst (p : ℕ) [Fact p.Prime] :
    laguerreNegXPowPoly p =
      ∑ k ∈ Finset.range p,
        ∑ j ∈ Finset.range (p - k),
          Polynomial.C
              ((-1 : ZMod p) ^ (k + 1) * (Nat.stirlingFirst (p - k) (j + 1) : ZMod p)) *
            Polynomial.X ^ (p * j + k) := by
  rw [laguerreNegXPowPoly_eq_sum_ascPochhammer]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < p := Finset.mem_range.mp hk
  have hp_sub : p - 1 - k + 1 = p - k := by omega
  rw [ascPochhammer_comp_X_pow_add_one (p - 1 - k) p, hp_sub, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (-1 : (ZMod p)[X]) ^ (k + 1) = Polynomial.C ((-1 : ZMod p) ^ (k + 1)) := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  rw [hneg, show Polynomial.C ((-1 : ZMod p) ^ (k + 1)) *
        (Polynomial.C (Nat.stirlingFirst (p - k) (j + 1) : ZMod p) *
          Polynomial.X ^ (p * j)) * Polynomial.X ^ k =
      (Polynomial.C ((-1 : ZMod p) ^ (k + 1)) *
        Polynomial.C (Nat.stirlingFirst (p - k) (j + 1) : ZMod p)) *
        (Polynomial.X ^ (p * j) * Polynomial.X ^ k) by ring,
    ← Polynomial.C_mul, ← pow_add]

/-- Exact `(r * p + k)`-th coefficient of `laguerreNegXPowPoly p` for all `r : ℕ` and `k < p`:
`[X^{rp+k}] L_{p-1}^{(-X^p)}(X) = (-1)^{k+1} * stirlingFirst (p - k) (r + 1)` in `ZMod p`. -/
theorem coeff_laguerreNegXPowPoly (p : ℕ) [Fact p.Prime] (r : ℕ) {k : ℕ} (hk : k < p) :
    (laguerreNegXPowPoly p).coeff (r * p + k) =
      (-1 : ZMod p) ^ (k + 1) * (Nat.stirlingFirst (p - k) (r + 1) : ZMod p) := by
  rw [laguerreNegXPowPoly_eq_sum_stirlingFirst, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r < p - k
    · rw [Finset.sum_eq_single r]
      · simp [mul_comm p r]
      · intro j _ hjr
        have hne : p * j + k ≠ r * p + k := fun heq ↦ hjr (by nlinarith)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot
    · have hzero :
          ∑ j ∈ Finset.range (p - k),
            (if r * p + k = p * j + k then
              (-1 : ZMod p) ^ (k + 1) * (Nat.stirlingFirst (p - k) (j + 1) : ZMod p)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjp : j < p - k := Finset.mem_range.mp hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by nlinarith)
      rw [hzero, Nat.stirlingFirst_eq_zero_of_lt (by omega : p - k < r + 1), Nat.cast_zero,
        mul_zero]
  · intro k' hk' hkk'
    have hk'p : k' < p := Finset.mem_range.mp hk'
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    intro heq
    have hmod := congrArg (· % p) heq
    rw [mul_comm r p, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'p] at hmod
    exact (hkk' hmod.symm).elim
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot

/-! ### Congruence `S(X) ≡ L_{p-1}^{(-X^p)}(X) (mod X^{p^2})` -/

/-- `X ^ (p ^ 2)` divides `T(X) - X ^ p` in `(ZMod p)⟦X⟧`. -/
theorem X_pow_sq_dvd_frobeniusTail_sub_X_pow (p : ℕ) [hp : Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2) ∣
      frobeniusTail p (ZMod p) - PowerSeries.X ^ p := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_frobeniusTail, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h3
  · exact sub_self 1
  · rcases h1 with ⟨i, hi, rfl⟩
    rcases eq_or_lt_of_le hi with rfl | hi2
    · exact absurd (pow_one p) h2
    · exact absurd hm (not_lt_of_ge (Nat.pow_le_pow_right hp.out.pos hi2))
  · exact absurd ⟨1, le_rfl, by simp [h3]⟩ h1
  · exact sub_self 0

private lemma coe_laguerreNegXPowPoly_eq_sum (p : ℕ) [Fact p.Prime] :
    (laguerreNegXPowPoly p : PowerSeries (ZMod p)) =
      ∑ k ∈ Finset.range p,
        (-∏ m ∈ Finset.Ico (k + 1) p,
            (-(PowerSeries.X : PowerSeries (ZMod p)) ^ p + (m : PowerSeries (ZMod p)))) *
          PowerSeries.X ^ k := by
  have hpoly : laguerreNegXPowPoly p =
      ∑ k ∈ Finset.range p,
        (-∏ m ∈ Finset.Ico (k + 1) p,
            (-(Polynomial.X : (ZMod p)[X]) ^ p + (m : (ZMod p)[X]))) *
          Polynomial.X ^ k := by
    rw [laguerreNegXPowPoly_def, laguerreModPoly_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < p := Finset.mem_range.mp hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← coeff_laguerreModPoly_eq_neg_prod p (-(Polynomial.X ^ p : (ZMod p)[X])) hk',
      coeff_laguerreModPoly, ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
  have hX_coe :
      Polynomial.coeToPowerSeries.ringHom (Polynomial.X : (ZMod p)[X]) =
        (PowerSeries.X : PowerSeries (ZMod p)) := by
    ext n
    change ((Polynomial.X : (ZMod p)[X]) : PowerSeries (ZMod p)).coeff n = _
    rw [Polynomial.coeff_coe, Polynomial.coeff_X, PowerSeries.coeff_X]
    by_cases hn : n = 1 <;> simp [hn, Ne.symm]
  change Polynomial.coeToPowerSeries.ringHom (laguerreNegXPowPoly p) = _
  rw [hpoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_neg, map_prod, map_add, map_pow, map_natCast, hX_coe]

/-- **Mod-`X^{p^2}` congruence for `S(X)`**:
`X ^ (p ^ 2)` divides `laguerreSeries p - laguerreNegXPowPoly p` in `(ZMod p)⟦X⟧`. -/
theorem X_pow_sq_dvd_laguerreSeries_sub_laguerreNegXPowPoly (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2) ∣
      laguerreSeries p - (laguerreNegXPowPoly p : PowerSeries (ZMod p)) := by
  let I : Ideal (PowerSeries (ZMod p)) :=
    Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ (p ^ 2)}
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have hT_eq : Ideal.Quotient.mk I (frobeniusTail p (ZMod p)) =
      Ideal.Quotient.mk I (PowerSeries.X ^ p) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact X_pow_sq_dvd_frobeniusTail_sub_X_pow p
  have hS_sum : laguerreSeries p =
      ∑ k ∈ Finset.range p,
        (-∏ m ∈ Finset.Ico (k + 1) p,
            (-frobeniusTail p (ZMod p) + (m : PowerSeries (ZMod p)))) *
          PowerSeries.X ^ k := by
    rw [laguerreSeries_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coeff_laguerreModPoly_eq_neg_prod p (-frobeniusTail p (ZMod p)) (Finset.mem_range.mp hk)]
  change Ideal.Quotient.mk I (laguerreSeries p) =
    Ideal.Quotient.mk I (laguerreNegXPowPoly p : PowerSeries (ZMod p))
  rw [hS_sum, coe_laguerreNegXPowPoly_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_neg, map_prod, map_add, map_natCast, hT_eq]

/-- Below degree `p ^ 2`, `(laguerreSeries p).coeff m = (laguerreNegXPowPoly p).coeff m`. -/
theorem coeff_laguerreSeries_of_lt_sq {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m < p ^ 2) :
    (laguerreSeries p).coeff m = (laguerreNegXPowPoly p).coeff m := by
  have h := PowerSeries.X_pow_dvd_iff.mp
    (X_pow_sq_dvd_laguerreSeries_sub_laguerreNegXPowPoly p) m hm
  rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at h
  exact h

/-! ### Coefficients of `laguerreFactorF` and Proposition `\label{le:a_rp+k}` -/

/-- The shifted multiple-of-`p` sequence $c_{jp} \in \mathbb{Z}/p\mathbb{Z}$ from
`\label{le:a_rp+k}`: $c_{jp} = a_{jp}$ for $j \ne p - 1$ and $c_{(p-1)p} = a_{(p-1)p} + 1$. -/
noncomputable def laguerreCSeq (p : ℕ) [Fact p.Prime] (j : ℕ) : ZMod p :=
  if j = p - 1 then artinHasseModCoeff p (j * p) + 1 else artinHasseModCoeff p (j * p)

/-- Definitional unfolding of `laguerreCSeq`. -/
theorem laguerreCSeq_def (p : ℕ) [Fact p.Prime] (j : ℕ) :
    laguerreCSeq p j =
      if j = p - 1 then artinHasseModCoeff p (j * p) + 1 else artinHasseModCoeff p (j * p) := by
  rfl

/-- For `j ≠ p - 1`, `laguerreCSeq p j = artinHasseModCoeff p (j * p)`. -/
theorem laguerreCSeq_of_ne (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : j ≠ p - 1) :
    laguerreCSeq p j = artinHasseModCoeff p (j * p) := by
  rw [laguerreCSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- For `j < p - 1`, `laguerreCSeq p j = artinHasseModCoeff p (j * p)`. -/
theorem laguerreCSeq_of_lt (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : j < p - 1) :
    laguerreCSeq p j = artinHasseModCoeff p (j * p) :=
  laguerreCSeq_of_ne p hj.ne

/-- At `j = p - 1`, `laguerreCSeq p (p - 1) = artinHasseModCoeff p ((p - 1) * p) + 1`. -/
@[simp]
theorem laguerreCSeq_pred (p : ℕ) [Fact p.Prime] :
    laguerreCSeq p (p - 1) = artinHasseModCoeff p ((p - 1) * p) + 1 := by
  rw [laguerreCSeq_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Convolution formula from `S(X) F(X^p) = E_p(X)` for `r < p` and `k < p`:
$a_{rp+k} = (-1)^{k+1} \sum_{j=0}^{r} \genfrac{[}{]}{0pt}{}{p-k}{j+1} [X^{r-j}] F(X)$. -/
theorem artinHasseModCoeff_mul_add_eq_sum_factorF (p : ℕ) [hp : Fact p.Prime] {r k : ℕ}
    (hr : r < p) (hk : k < p) :
    artinHasseModCoeff p (r * p + k) =
      (-1 : ZMod p) ^ (k + 1) *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.stirlingFirst (p - k) (j + 1) : ZMod p) *
            (laguerreFactorF p).coeff (r - j) := by
  have hppos : 0 < p := hp.out.pos
  rw [artinHasseModCoeff_def, ← laguerreSeries_mul_expand_eq_artinHasseMod p,
    PowerSeries.coeff_mul]
  have hsub :
      ∑ x ∈ Finset.antidiagonal (r * p + k),
          (laguerreSeries p).coeff x.1 *
            (PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p)).coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (r * p + k)).filter (fun x ↦ p ∣ x.2),
          (laguerreSeries p).coeff x.1 *
            (PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p)).coeff x.2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
    have hndvd : ¬ p ∣ x.2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero (laguerreFactorF p) hndvd, mul_zero]
  have hdecomp : ∀ x ∈ (Finset.antidiagonal (r * p + k)).filter (fun x ↦ p ∣ x.2),
      ∃ m ≤ r, x.2 = p * m ∧ x.1 = (r - m) * p + k ∧ x.1 / p = r - m := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨hsum, m, hm⟩
    have hmr : m ≤ r := by
      by_contra! hmgt
      have h1 : r * p + p ≤ p * m := by nlinarith
      omega
    have hx1 : x.1 = (r - m) * p + k := by
      have hmul : (r - m) * p + m * p = r * p := by
        rw [← add_mul, Nat.sub_add_cancel hmr]
      nlinarith
    have hdiv : x.1 / p = r - m := by
      rw [hx1, mul_comm (r - m) p, Nat.mul_add_div hppos, Nat.div_eq_of_lt hk, add_zero]
    exact ⟨m, hmr, hm, hx1, hdiv⟩
  have hbij :
      ∑ x ∈ (Finset.antidiagonal (r * p + k)).filter (fun x ↦ p ∣ x.2),
          (laguerreSeries p).coeff x.1 *
            (PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p)).coeff x.2 =
        ∑ j ∈ Finset.range (r + 1),
          (laguerreSeries p).coeff (j * p + k) *
            (PowerSeries.expand p hp.out.ne_zero (laguerreFactorF p)).coeff ((r - j) * p) := by
    refine (Finset.sum_nbij' (fun j ↦ (j * p + k, (r - j) * p)) (fun x ↦ x.1 / p)
      (fun j hj ↦ ?_) (fun x hx ↦ ?_) (fun j _ ↦ ?_) (fun x hx ↦ ?_)
      fun _ _ ↦ rfl).symm
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, dvd_mul_left p (r - j)⟩
      calc
        j * p + k + (r - j) * p = (j + (r - j)) * p + k := by ring
        _ = r * p + k := by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hj)]
    · rcases hdecomp x hx with ⟨m, _, _, _, hdiv⟩
      rw [Finset.mem_range, hdiv]
      omega
    · rw [mul_comm j p, Nat.mul_add_div hppos, Nat.div_eq_of_lt hk, add_zero]
    · rcases hdecomp x hx with ⟨m, _, hm, hx1, hdiv⟩
      ext
      · exact hdiv.symm ▸ hx1.symm
      · dsimp only
        rw [hdiv, show r - (r - m) = m by omega, hm, mul_comm]
  rw [hsub, hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlt_sq : j * p + k < p ^ 2 := by
    have h1 : (j + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    nlinarith [sq p]
  rw [coeff_laguerreSeries_of_lt_sq hlt_sq, coeff_laguerreNegXPowPoly p j hk,
    mul_comm (r - j) p, PowerSeries.coeff_expand_mul, mul_assoc]

/-- For `j < p`, `[X^j] F(X) = laguerreCSeq p j`. -/
theorem coeff_laguerreFactorF_of_lt (p : ℕ) [hp : Fact p.Prime] {j : ℕ} (hj : j < p) :
    (laguerreFactorF p).coeff j = laguerreCSeq p j := by
  have h := artinHasseModCoeff_mul_add_eq_sum_factorF p hj hp.out.pos
  simp only [add_zero, Nat.sub_zero, zero_add, pow_one, neg_one_mul] at h
  rw [neg_sum_range_stirlingFirst_prime_mul p (fun m ↦ (laguerreFactorF p).coeff m) hj,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_laguerreFactorF] at h
  rw [laguerreCSeq_def]
  split_ifs with hjp
  · subst hjp
    simp only [↓reduceIte] at h
    linear_combination -h
  · simp only [hjp, ↓reduceIte] at h
    exact h.symm

/-- **Proposition `\label{le:a_rp+k}` (`G_x_.tex`, lines 255–262)**:
for all primes `p` (including `p = 2`) and `r < p`, `k < p`,
$$a_{rp+k} = (-1)^{k+1} \sum_{j=0}^{r} \genfrac{[}{]}{0pt}{}{p - k}{j + 1} c_{(r - j) p}.$$ -/
theorem artinHasseModCoeff_mul_add (p : ℕ) [Fact p.Prime] {r k : ℕ} (hr : r < p) (hk : k < p) :
    artinHasseModCoeff p (r * p + k) =
      (-1 : ZMod p) ^ (k + 1) *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.stirlingFirst (p - k) (j + 1) : ZMod p) * laguerreCSeq p (r - j) := by
  rw [artinHasseModCoeff_mul_add_eq_sum_factorF p hr hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_laguerreFactorF_of_lt p (by omega)]

/-- Expanded `if`-form of Proposition `\label{le:a_rp+k}` without unfolding `laguerreCSeq`. -/
theorem artinHasseModCoeff_mul_add_eq (p : ℕ) [Fact p.Prime] {r k : ℕ} (hr : r < p)
    (hk : k < p) :
    artinHasseModCoeff p (r * p + k) =
      (-1 : ZMod p) ^ (k + 1) *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.stirlingFirst (p - k) (j + 1) : ZMod p) *
            (if r - j = p - 1 then artinHasseModCoeff p ((r - j) * p) + 1
             else artinHasseModCoeff p ((r - j) * p)) :=
  artinHasseModCoeff_mul_add p hr hk

/-- Simplified form of Proposition `\label{le:a_rp+k}` for `r < p - 1`, where no `+ 1`
boundary shift occurs in `c_{(r-j)p}`. -/
theorem artinHasseModCoeff_mul_add_of_lt_pred (p : ℕ) [Fact p.Prime] {r k : ℕ} (hr : r < p - 1)
    (hk : k < p) :
    artinHasseModCoeff p (r * p + k) =
      (-1 : ZMod p) ^ (k + 1) *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.stirlingFirst (p - k) (j + 1) : ZMod p) *
            artinHasseModCoeff p ((r - j) * p) := by
  rw [artinHasseModCoeff_mul_add p (by omega) hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laguerreCSeq_of_lt p (by omega)]

/-! ### Concluding Remark: Mod-`p` Recurrence Away from Multiples of `p` -/

/-- If `0 < k < p`, then `p` does not divide `r * p + k`. -/
theorem not_dvd_mul_add_prime {p r k : ℕ} (hk0 : 0 < k) (hk : k < p) :
    ¬ p ∣ r * p + k := by
  intro hdvd
  have hk_dvd : p ∣ k := (Nat.dvd_add_right (dvd_mul_left p r)).mp hdvd
  exact Nat.not_dvd_of_pos_of_lt hk0 hk hk_dvd

/-- **Concluding Remark (`G_x_.tex`, lines 536–543)**: when `0 < k < p`, the
Kanesaka–Sekiguchi recurrence `\eqref{eq:FR}` may be read directly modulo `p` to compute
`a_{rp+k}` recursively. Note that for `0 < k < p` and `r < p`, this process and the `j = 0`
term of `\label{le:a_rp+k}` involve `a_{ip}` for `i ≤ r` (including `i = r`, shifted by `+1`
when `r = p - 1`). -/
theorem artinHasseModCoeff_mul_add_recurrence {p : ℕ} [Fact p.Prime] (r : ℕ) {k : ℕ}
    (hk0 : 0 < k) (hk : k < p) :
    artinHasseModCoeff p (r * p + k) =
      ((r * p + k : ℕ) : ZMod p)⁻¹ *
        ∑ i ∈ Finset.range (r * p + k + 1),
          if p ^ i ≤ r * p + k then artinHasseModCoeff p (r * p + k - p ^ i) else 0 :=
  artinHasseModCoeff_eq_inv_mul_sum_of_not_dvd (not_dvd_mul_add_prime hk0 hk)

/-- Explicit determination of `a_{rp+k}` (`r, k < p`) from any sequence `f : ℕ → ZMod p`
agreeing with `artinHasseModCoeff p (i * p)` for `0 ≤ i ≤ r`. -/
theorem artinHasseModCoeff_mul_add_eq_of_eq_mul (p : ℕ) [Fact p.Prime] {f : ℕ → ZMod p}
    {r k : ℕ} (hr : r < p) (hk : k < p)
    (hf : ∀ i ≤ r, f i = artinHasseModCoeff p (i * p)) :
    artinHasseModCoeff p (r * p + k) =
      (-1 : ZMod p) ^ (k + 1) *
        ∑ j ∈ Finset.range (r + 1),
          (Nat.stirlingFirst (p - k) (j + 1) : ZMod p) *
            (if r - j = p - 1 then f (p - 1) + 1 else f (r - j)) := by
  rw [artinHasseModCoeff_mul_add_eq p hr hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hf (r - j) (Nat.sub_le r j)]
  split_ifs with h
  · rw [h]
  · rfl

/-- Boundary case `r = p - 1` of `\label{le:a_rp+k}`, isolating the `j = 0` term
`(-1)^{k+1} (p - k - 1)! * (a_{(p-1)p} + 1)`. -/
theorem artinHasseModCoeff_pred_mul_add (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : k < p) :
    artinHasseModCoeff p ((p - 1) * p + k) =
      (-1 : ZMod p) ^ (k + 1) *
        (((p - k - 1)! : ZMod p) * (artinHasseModCoeff p ((p - 1) * p) + 1) +
          ∑ j ∈ Finset.range (p - 1),
            (Nat.stirlingFirst (p - k) (j + 2) : ZMod p) *
              artinHasseModCoeff p ((p - 1 - (j + 1)) * p)) := by
  have hppos : 0 < p := hp.out.pos
  rw [artinHasseModCoeff_mul_add_eq p (Nat.sub_lt hppos zero_lt_one) hk]
  congr 1
  rw [Finset.sum_range_succ', add_comm]
  have hst : Nat.stirlingFirst (p - k) 1 = (p - k - 1)! := by
    have h1 := Nat.stirlingFirst_one_right (p - k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p - k)] at h1
  congr 1
  · simp only [Nat.sub_zero, zero_add, hst, ↓reduceIte]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < p - 1 := Finset.mem_range.mp hj
    have hne : p - 1 - (j + 1) ≠ p - 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Nonvanishing of the `j = 0` coefficient `(-1)^{k+1} [p - k, 1]` in `\label{le:a_rp+k}`
for all primes `p` and `k < p`, showing `a_{rp}` enters `\label{le:a_rp+k}` nontrivially. -/
theorem coeff_j0_mul_add_ne_zero (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (-1 : ZMod p) ^ (k + 1) * (Nat.stirlingFirst (p - k) 1 : ZMod p) ≠ 0 := by
  have hst : Nat.stirlingFirst (p - k) 1 = (p - k - 1)! := by
    have h1 := Nat.stirlingFirst_one_right (p - k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p - k)] at h1
  rw [hst]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (factorial_ne_zero_zmod (by omega))

/-- Disproof of the `k = 0` endpoint of the Concluding Remark (`G_x_.tex`, Section 3, line 540):
for every prime `p` and `r : ℕ`, `((r * p : ℕ) : ZMod p) = 0`, every `x : ZMod p` solves the
cleared-denominator mod-`p` recurrence at `n = r * p`, and concretely at `p = 3, r = 1` we have
`a_3 = 2 ≠ 0` while `((1 * 3 : ℕ) : ZMod 3)⁻¹ * ∑ ... = 0`. -/
theorem counterexample_concluding_remark_k_zero :
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (x : ZMod p),
      ((r * p : ℕ) : ZMod p) * x =
        ∑ i ∈ Finset.range (r * p + 1),
          if p ^ i ≤ r * p then artinHasseModCoeff p (r * p - p ^ i) else 0) ∧
      ((1 * 3 + 0 : ℕ) : ZMod 3) = 0 ∧
      artinHasseModCoeff 3 (1 * 3 + 0) = 2 ∧
      artinHasseModCoeff 3 (1 * 3 + 0) ≠
        ((1 * 3 + 0 : ℕ) : ZMod 3)⁻¹ *
          ∑ i ∈ Finset.range (1 * 3 + 0 + 1),
            if 3 ^ i ≤ 1 * 3 + 0 then artinHasseModCoeff 3 (1 * 3 + 0 - 3 ^ i) else 0 := by
  have hrec : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (x : ZMod p),
      ((r * p : ℕ) : ZMod p) * x =
        ∑ i ∈ Finset.range (r * p + 1),
          if p ^ i ≤ r * p then artinHasseModCoeff p (r * p - p ^ i) else 0 := by
    intro p _ r x
    have h0 : ((r * p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (r * p) p).mpr (by simp)
    have hsum := mul_artinHasseModCoeff_eq_sum p (r * p)
    rw [h0, zero_mul] at hsum ⊢
    exact hsum
  have hinv2 : ((2 : ℕ) : ZMod 3)⁻¹ = 2 :=
    inv_eq_of_mul_eq_one_right (by decide : ((2 : ℕ) : ZMod 3) * 2 = 1)
  have ha3 : artinHasseModCoeff 3 (1 * 3 + 0) = 2 := by
    have hu2 : Dwork.artinHasseCoeff 3 2 = 1 / 2 := by
      rw [artinHasseCoeff_of_lt (by decide) (by decide : 2 < 3)]; norm_num
    have hu3 : Dwork.artinHasseCoeff 3 3 = 1 / 2 := by
      rw [artinHasseCoeff_eq_one_div_mul_sum (p := 3) (by decide) (by decide : 1 ≤ 3)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [hu2, Dwork.artinHasseCoeff_zero]
    rw [show 1 * 3 + 0 = 3 by rfl, artinHasseModCoeff_eq_ratMod, hu3,
      show (1 / 2 : ℚ).num = 1 by norm_num, show (1 / 2 : ℚ).den = 2 by norm_num, Int.cast_one,
      one_mul, hinv2]
  have h0_3 : ((1 * 3 + 0 : ℕ) : ZMod 3) = 0 := by decide
  refine ⟨hrec, h0_3, ha3, ?_⟩
  rw [h0_3, inv_zero, zero_mul, ha3]
  decide

private def remarkCounterSeqA : ℕ → ZMod 3
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | _ => 0

private def remarkCounterSeqB : ℕ → ZMod 3
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | _ => 0

/-- Counterexample showing why `i < r` in the Concluding Remark (`G_x_.tex`, lines 540–541)
cannot omit `i = r`: two sequences `ℕ → ZMod 3` satisfying `f 0 = 1` and the mod-`3`
Kanesaka–Sekiguchi recurrence `\eqref{eq:FR}` away from multiples of `3` for all `n ≤ 4` agree
for all `i < 1`, yet disagree at `n = 1 * 3 + 1 = 4` because they differ at `3 = 1 * 3`. -/
theorem counterexample_concluding_remark_index_bound :
    ∃ f g : ℕ → ZMod 3,
      f 0 = 1 ∧ g 0 = 1 ∧
        (∀ n ≤ 4, ¬ 3 ∣ n → f n = (n : ZMod 3)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), if 3 ^ i ≤ n then f (n - 3 ^ i) else 0) ∧
        (∀ n ≤ 4, ¬ 3 ∣ n → g n = (n : ZMod 3)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), if 3 ^ i ≤ n then g (n - 3 ^ i) else 0) ∧
        (∀ i < 1, f (i * 3) = g (i * 3)) ∧
        f (1 * 3 + 1) ≠ g (1 * 3 + 1) := by
  have hinv2' : (2 : ZMod 3)⁻¹ = 2 :=
    inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 3) * 2 = 1)
  have hinv4' : (4 : ZMod 3)⁻¹ = 1 := by
    rw [show (4 : ZMod 3) = 1 by decide, inv_one]
  refine ⟨remarkCounterSeqA, remarkCounterSeqB, rfl, rfl, ?_, ?_, ?_, by decide⟩
  · intro n hn hnd
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide : 3 ∣ 0) hnd
    · simp [Finset.sum_range_succ, remarkCounterSeqA]
    · simp [Finset.sum_range_succ, remarkCounterSeqA, hinv2']
    · exact absurd (by decide : 3 ∣ 3) hnd
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [remarkCounterSeqA, hinv4']; decide
  · intro n hn hnd
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide : 3 ∣ 0) hnd
    · simp [Finset.sum_range_succ, remarkCounterSeqB]
    · simp [Finset.sum_range_succ, remarkCounterSeqB, hinv2']
    · exact absurd (by decide : 3 ∣ 3) hnd
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [remarkCounterSeqB, hinv4']
  · intro i hi
    obtain rfl : i = 0 := by omega
    decide

end Papers.arxiv_2308_14736
