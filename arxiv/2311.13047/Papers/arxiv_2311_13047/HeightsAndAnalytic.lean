module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2311_13047.Irreducibility
public import TauCeti.NumberTheory.Height.Absolute

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-!
# Logarithmic Heights, Non-Integrality of $f_k(\alpha)$, and Analytic Prime Bounds

Conjugate bounds, non-integrality of $f_k(\alpha(k))$, absolute logarithmic Weil height formulas
and estimates, the Guzman–Sanchez–Luca analytic inversion lemma, and explicit Rosser–Schoenfeld
prime bounds for Batte and Luca (`arXiv:2311.13047`), in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2311_13047.norm_two_add_mul_sub_two_gt`,
  `Papers.arxiv_2311_13047.norm_binetCoeff_lt_one_of_root_charPoly`,
  `Papers.arxiv_2311_13047.not_isIntegral_binetCoeff_dominantRoot`: conjugate bounds and
  non-integrality of $f_k(\alpha(k))$.
- `Papers.arxiv_2311_13047.absLogHeight₁_eq_primitiveMinpoly_formula`,
  `Papers.arxiv_2311_13047.absLogHeight₁_rat_div_eq_log_max`,
  `Papers.arxiv_2311_13047.absLogHeight₁_zpow`,
  `Papers.arxiv_2311_13047.mul_absLogHeight₁_aeval_dominantRoot_eq`,
  `Papers.arxiv_2311_13047.mul_absLogHeight₁_aeval_dominantRoot_le`,
  `Papers.arxiv_2311_13047.absLogHeight₁_dominantRoot`,
  `Papers.arxiv_2311_13047.absLogHeight₁_dominantRoot_lt`,
  `Papers.arxiv_2311_13047.absLogHeight₁_binetCoeff_dominantRoot_lt`,
  `Papers.arxiv_2311_13047.mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt`,
  `Papers.arxiv_2311_13047.three_div_four_lt_absLogHeight₁_two_mul_dominantRoot_sub_one`:
  Mahler-measure formula, conjugate height formulas, explicit bounds, and $k = 4$ counterexample.
- `Papers.arxiv_2311_13047.lt_two_rpow_mul_mul_log_rpow_of_div_log_rpow_lt`,
  `Papers.arxiv_2311_13047.lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt`,
  `Papers.arxiv_2311_13047.nth_prime_sub_one_lt_sq`,
  `Papers.arxiv_2311_13047.mul_log_lt_nth_prime_sub_one`: analytic inversion and prime bounds.

## Source correspondence

- Section 2.1, `\label{lem2.1}` (`main.tex`, lines 115–121, 309): `norm_two_add_mul_sub_two_gt`,
  `norm_binetCoeff_lt_one_of_root_charPoly`, `not_isIntegral_binetCoeff_dominantRoot`.
- Section 2.2, `\label{def2.1}`, `\eqref{eq2.9}` (`main.tex`, lines 158–173, 323):
  `absLogHeight₁_eq_primitiveMinpoly_formula`, `absLogHeight₁_rat_div_eq_log_max`,
  `absLogHeight₁_zpow`, `mul_absLogHeight₁_aeval_dominantRoot_eq`,
  `mul_absLogHeight₁_aeval_dominantRoot_le`, `absLogHeight₁_dominantRoot`,
  `absLogHeight₁_dominantRoot_lt`, `absLogHeight₁_binetCoeff_dominantRoot_lt`,
  `mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt`.
- Section 2.3, `\label{Guz}` (`main.tex`, lines 267–269) & Section 3.1 (lines 343, 376):
  `lt_two_rpow_mul_mul_log_rpow_of_div_log_rpow_lt`,
  `lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt`, `nth_prime_sub_one_lt_sq`,
  `mul_log_lt_nth_prime_sub_one`.

## Formalization notes

- Line 323 of `main.tex` (`arXiv:2311.13047v1`) states $h(2\alpha - 1) < 3 / k$ for $k \ge 2$. At
  $k = 4$, $2\alpha(4) - 1$ has norm $-29$ over $\mathbb{Q}$, giving $h(2\alpha(4) - 1) > 3 / 4$
  (`three_div_four_lt_absLogHeight₁_two_mul_dominantRoot_sub_one`); bounding
  $(2\alpha - 1) f_k(\alpha)$ directly (`mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt`)
  preserves the main bound.
-/

@[expose] public section

open Polynomial Finset Complex IntermediateField NumberField Height

namespace Papers.arxiv_2311_13047

/-! ### 1. Conjugate Bounds and Non-Integrality of $f_k(\alpha(k))$ -/

/-- For $k \ge 2$ and every complex root $z \ne \alpha(k)$ of $\Psi_k(X)$,
$\|2 + (k + 1)(z - 2)\| > k - 1$. -/
theorem norm_two_add_mul_sub_two_gt {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0)
    (hne : z ≠ (dominantRoot k : ℂ)) :
    (k : ℝ) - 1 < ‖2 + ((k : ℂ) + 1) * (z - 2)‖ := by
  have hz_lt : ‖z‖ < 1 := norm_lt_one_of_root_charPoly hk hz hne
  have hid : (2 : ℂ) * k = ((k : ℂ) + 1) * z - (2 + ((k : ℂ) + 1) * (z - 2)) := by ring
  have htri : ‖(2 : ℂ) * k‖ ≤ ‖((k : ℂ) + 1) * z‖ + ‖2 + ((k : ℂ) + 1) * (z - 2)‖ := by
    calc ‖(2 : ℂ) * k‖
        = ‖((k : ℂ) + 1) * z + -(2 + ((k : ℂ) + 1) * (z - 2))‖ := by rw [hid, sub_eq_add_neg]
      _ ≤ ‖((k : ℂ) + 1) * z‖ + ‖-(2 + ((k : ℂ) + 1) * (z - 2))‖ := norm_add_le _ _
      _ = ‖((k : ℂ) + 1) * z‖ + ‖2 + ((k : ℂ) + 1) * (z - 2)‖ := by rw [norm_neg]
  have h2k : ‖(2 : ℂ) * k‖ = 2 * (k : ℝ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hk1_lt : ‖((k : ℂ) + 1) * z‖ < (k : ℝ) + 1 := by
    rw [norm_mul, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    exact mul_lt_of_lt_one_right (by positivity) hz_lt
  linarith

/-- For $k \ge 2$ and every complex root $z \ne \alpha(k)$ of $\Psi_k(X)$, the Binet coefficient
satisfies $\|f_k(z)\| < 1$. -/
theorem norm_binetCoeff_lt_one_of_root_charPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0)
    (hne : z ≠ (dominantRoot k : ℂ)) :
    ‖binetCoeff k z‖ < 1 := by
  have hz_lt : ‖z‖ < 1 := norm_lt_one_of_root_charPoly hk hz hne
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [binetCoeff_eq_pow_div_derivative (by decide : 2 ≤ 2) hz, show 2 - 1 = 1 by rfl, pow_one,
      norm_div]
    have hP2 : (charPoly 2).map (Int.castRingHom ℂ) = X ^ 2 - (1 + X) := by
      rw [charPoly_def, sum_range_succ, sum_range_one]; simp [pow_one]
    have hderiv : (derivative ((charPoly 2).map (Int.castRingHom ℂ))).eval z = 2 * z - 1 := by
      rw [hP2, derivative_sub, derivative_X_pow, derivative_add, derivative_one, derivative_X]
      simp
    have hz_sq : z ^ 2 = 1 + z := by
      rwa [hP2, eval_sub, eval_pow, eval_add, eval_one, eval_X, sub_eq_zero] at hz
    have hnorm_sq : ‖2 * z - 1‖ ^ 2 = 5 := by
      rw [← norm_pow, show (2 * z - 1) ^ 2 = 5 by linear_combination 4 * hz_sq]; norm_num
    have hden_gt1 : 1 < ‖2 * z - 1‖ := by nlinarith [norm_nonneg (2 * z - 1)]
    rw [hderiv, div_lt_one (zero_lt_one.trans hden_gt1)]
    exact hz_lt.trans hden_gt1
  · rw [binetCoeff_def, norm_div]
    have hden : (k : ℝ) - 1 < ‖2 + ((k : ℂ) + 1) * (z - 2)‖ :=
      norm_two_add_mul_sub_two_gt hk hz hne
    have hk_ge3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hnum : ‖z - 1‖ < 2 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ < 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hden_pos : 0 < ‖2 + (k + 1 : ℂ) * (z - 2)‖ := by linarith
    rw [div_lt_one hden_pos]; linarith

private lemma minpoly_gen_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (AdjoinSimple.gen ℚ (dominantRoot k)) = (charPoly k).map (Int.castRingHom ℚ) := by
  let K := ℚ⟮dominantRoot k⟯
  rw [← minpoly.algHom_eq (IntermediateField.val K) (IntermediateField.val K).injective
    (AdjoinSimple.gen ℚ (dominantRoot k)), IntermediateField.coe_val, AdjoinSimple.coe_gen,
    minpoly_rat_dominantRoot hk]

private lemma map_minpoly_gen_complex {k : ℕ} (hk : 2 ≤ k) :
    (minpoly ℚ (AdjoinSimple.gen ℚ (dominantRoot k))).map (algebraMap ℚ ℂ) =
      (charPoly k).map (Int.castRingHom ℂ) := by
  rw [minpoly_gen_dominantRoot hk, Polynomial.map_map,
    Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]

/-- For every $k \ge 2$, the Binet coefficient $f_k(\alpha(k))$ is not an algebraic integer. -/
theorem not_isIntegral_binetCoeff_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsIntegral ℤ (binetCoeff k (dominantRoot k)) := by
  intro hint
  set β : ℝ := binetCoeff k (dominantRoot k)
  let K := ℚ⟮dominantRoot k⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (isIntegral_dominantRoot hk).tower_top
  have : NumberField K := {}
  set a : K := AdjoinSimple.gen ℚ (dominantRoot k)
  set b : K := binetCoeff k a
  have hb_coe : (algebraMap K ℝ) b = β := by
    simp only [b, β, binetCoeff_def, map_div₀, map_add, map_sub, map_mul, map_one, map_ofNat,
      map_natCast]; rfl
  have hmin_b : minpoly ℚ b = minpoly ℚ β := by
    rw [← hb_coe, minpoly.algebraMap_eq (algebraMap K ℝ).injective]
  have hw_lt : ∀ w ∈ (minpoly ℚ β).aroots ℂ, ‖w‖ < 1 := by
    intro w hw
    rw [aroots_def, ← hmin_b, NumberField.mem_roots_map_minpoly_iff] at hw
    obtain ⟨φ, rfl⟩ := hw
    have hφb : φ b = binetCoeff k (φ a) := by simp [b, binetCoeff_def, map_ofNat]
    rw [hφb]
    have hmem : φ a ∈ ((charPoly k).map (Int.castRingHom ℂ)).roots := by
      rw [← map_minpoly_gen_complex hk, NumberField.mem_roots_map_minpoly_iff]
      exact ⟨φ, rfl⟩
    have hz_eval : ((charPoly k).map (Int.castRingHom ℂ)).eval (φ a) = 0 :=
      (mem_roots ((monic_charPoly k).map _).ne_zero).mp hmem
    rcases eq_or_ne (φ a) (dominantRoot k : ℂ) with hza | hza
    · rw [hza, show binetCoeff k (dominantRoot k : ℂ) = (β : ℂ) by simp [β, binetCoeff_def],
        Complex.norm_real, Real.norm_of_nonneg (binetCoeff_pos hk).le]
      exact (binetCoeff_bounds hk).2.trans (by norm_num)
    · exact norm_binetCoeff_lt_one_of_root_charPoly hk hz_eval hza
  have hlc : (TauCeti.primitiveMinpoly β).leadingCoeff = 1 := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hint]; exact (minpoly.monic hint).leadingCoeff
  have hprod : (((minpoly ℚ β).aroots ℂ).map fun z ↦ max 1 ‖z‖).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact max_eq_left (hw_lt w hw).le
  have hm : TauCeti.mahlerMeasure β = 1 := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlc, Int.cast_one, one_mul, hprod]
  rcases (TauCeti.mahlerMeasure_eq_one_iff hint.tower_top.isAlgebraic).mp hm with h0 | ⟨n, hn, hpow⟩
  · linarith [binetCoeff_pos hk]
  · have hlt1 : β ^ n < 1 :=
      pow_lt_one₀ (binetCoeff_pos hk).le ((binetCoeff_bounds hk).2.trans (by norm_num)) hn.ne'
    linarith

/-! ### 2. Logarithmic Weil Height API and Explicit Bounds -/

private lemma log_multiset_prod_max_one_norm (s : Multiset ℂ) :
    Real.log ((s.map fun z ↦ max 1 ‖z‖).prod) = (s.map fun z ↦ Real.log (max 1 ‖z‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : (0 : ℝ) < max 1 ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ht : (0 : ℝ) < (t.map fun z ↦ max 1 ‖z‖).prod := Multiset.prod_pos fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Real.log_mul ha.ne' ht.ne', ih]

/-- For every algebraic element $x$ over $\mathbb{Q}$ in a characteristic-zero field, its absolute
logarithmic Weil height equals $\frac{1}{d}(\log a_0 + \sum_{i=1}^d \log \max(1, \|x^{(i)}\|))$,
where $a_0 > 0$ is the leading coefficient of the primitive minimal polynomial of $x$ over
$\mathbb{Z}$ and $x^{(i)} \in \mathbb{C}$ are the complex roots of $\mathrm{minpoly}_{\mathbb{Q}} x$
counted with multiplicity. -/
theorem absLogHeight₁_eq_primitiveMinpoly_formula {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) :
    NumberField.absLogHeight₁ x =
      (Real.log (TauCeti.primitiveMinpoly x).leadingCoeff +
        (((minpoly ℚ x).aroots ℂ).map fun z ↦ Real.log (max 1 ‖z‖)).sum) /
        (minpoly ℚ x).natDegree := by
  have hd : ((minpoly ℚ x).natDegree : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (minpoly.natDegree_pos hx.isIntegral).ne'
  have hlc_pos : (0 : ℝ) < (TauCeti.primitiveMinpoly x).leadingCoeff := by
    exact_mod_cast TauCeti.leadingCoeff_primitiveMinpoly_pos x
  have hprod_pos : (0 : ℝ) < (((minpoly ℚ x).aroots ℂ).map fun z ↦ max 1 ‖z‖).prod :=
    Multiset.prod_pos fun y hy ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ x
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, Real.log_mul hlc_pos.ne' hprod_pos.ne',
    log_multiset_prod_max_one_norm] at hlog
  exact eq_div_of_mul_eq hd (by linarith)

/-- For coprime integers $p \in \mathbb{Z}$ and $q \ge 1$, the absolute logarithmic Weil height of
$p / q \in \mathbb{R}$ is $\log \max(|p|, q)$. -/
theorem absLogHeight₁_rat_div_eq_log_max {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime p (q : ℤ)) :
    NumberField.absLogHeight₁ ((p : ℝ) / (q : ℝ)) = Real.log (max |(p : ℝ)| (q : ℝ)) := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgcd : (Finset.univ : Finset (Fin 2)).gcd ![p, (q : ℤ)] = 1 := by
    simpa [Finset.univ_fin2, Int.normalize_natCast, ← Int.coe_gcd p q] using
      Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hsmul : (q : ℚ) • ![r, 1] = (((↑) : ℤ → ℚ) ∘ ![p, (q : ℤ)]) := by
    ext i; fin_cases i <;> simp [r, mul_div_cancel₀ _ hq0]
  have hsup : (⨆ i : Fin 2, |![p, (q : ℤ)] i|) = max |p| (q : ℤ) := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · exact Finite.le_ciSup_of_le 0 (by simp)
    · exact Finite.le_ciSup_of_le 1 (by simp)
  have hmh : Height.mulHeight₁ r = max |(p : ℝ)| (q : ℝ) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hq0, hsmul,
      Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd, hsup]; push_cast; rfl
  rw [show ((p : ℝ) / (q : ℝ)) = ((r : ℚ) : ℝ) by simp [r], NumberField.absLogHeight₁_ratCast,
    Height.logHeight₁_eq_log_mulHeight₁, hmh]

/-- For every element $x$ of a characteristic-zero field and every integer $s \in \mathbb{Z}$,
$h(x^s) = |s| \cdot h(x)$. -/
theorem absLogHeight₁_zpow {F : Type*} [Field F] [CharZero F] (x : F) (s : ℤ) :
    NumberField.absLogHeight₁ (x ^ s) = |(s : ℝ)| * NumberField.absLogHeight₁ x := by
  cases s with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
      NumberField.absLogHeight₁_pow]
  | negSucc n =>
    rw [zpow_negSucc, NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_pow,
      Int.cast_negSucc, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]

/-- For every $k \ge 2$ and every integer polynomial $g \in \mathbb{Z}[X]$, $k$ times the absolute
logarithmic Weil height of $g(\alpha(k))$ equals $\sum_{r} \log \max(1, \|g(r)\|)$ summed over the
$k$ distinct complex roots $r$ of $\Psi_k(X)$. -/
theorem mul_absLogHeight₁_aeval_dominantRoot_eq {k : ℕ} (hk : 2 ≤ k) (g : ℤ[X]) :
    (k : ℝ) * NumberField.absLogHeight₁ (aeval (dominantRoot k) g) =
      ∑ r ∈ ((charPoly k).aroots ℂ).toFinset, Real.log (max 1 ‖aeval r g‖) := by
  classical
  let K := ℚ⟮dominantRoot k⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (isIntegral_dominantRoot hk).tower_top
  have : NumberField K := {}
  set a : K := AdjoinSimple.gen ℚ (dominantRoot k)
  set y : K := aeval a g
  have hy_coe : (algebraMap K ℝ) y = aeval (dominantRoot k) g := by
    simpa [y, a] using (aeval_algebraMap_apply ℝ a g).symm
  have ha_int : IsIntegral ℤ a := ⟨charPoly k, monic_charPoly k, (algebraMap K ℝ).injective <| by
    rw [map_zero, ← aeval_def]
    exact (aeval_algebraMap_apply ℝ a (charPoly k)).symm.trans (aeval_dominantRoot hk)⟩
  have hy_int : IsIntegral ℤ y := by
    have hsum : ∀ s : Finset ℕ, IsIntegral ℤ (∑ i ∈ s, (g.coeff i : K) * a ^ i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using isIntegral_zero
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ((isIntegral_intCast (g.coeff i)).mul (ha_int.pow i)).add ih
    have heq : y = ∑ i ∈ g.support, (g.coeff i : K) * a ^ i := by
      change g.eval₂ (algebraMap ℤ K) a = _
      rw [eval₂_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eq_intCast]
    rw [heq]
    exact hsum g.support
  have hfin : ∏ᶠ w : FinitePlace K, max (w y) 1 = 1 :=
    finprod_eq_one_of_forall_eq_one fun w ↦ max_eq_right <| by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K w.maximalIdeal ⟨y, hy_int⟩
  have harch : ∏ v : InfinitePlace K, max (v y) 1 ^ v.mult = ∏ φ : K →+* ℂ, max 1 ‖φ y‖ := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ ↦ max 1 ‖φ y‖)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = v),
        max 1 ‖φ y‖ = max (v y) 1 := by
      intro φ hφ; rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply, max_comm]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hy_coe, NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_eq_div,
    finrank_adjoin_dominantRoot hk, mul_div_cancel₀ _ hk_ne, Height.logHeight₁_eq_log_mulHeight₁,
    NumberField.mulHeight₁_eq, hfin, mul_one, harch,
    Real.log_prod (fun φ _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖φ y‖)).ne')]
  refine Finset.sum_bij (fun (φ : K →+* ℂ) _ ↦ φ a) ?_ ?_ ?_ ?_
  · intro φ _
    have hmem : φ a ∈ ((charPoly k).map (Int.castRingHom ℂ)).roots := by
      rw [← map_minpoly_gen_complex hk, NumberField.mem_roots_map_minpoly_iff]; exact ⟨φ, rfl⟩
    rwa [Multiset.mem_toFinset, aroots_def, algebraMap_int_eq]
  · intro φ₁ _ φ₂ _ h12
    have haQ : IsIntegral ℚ (dominantRoot k) := (isIntegral_dominantRoot hk).tower_top
    let hpb := adjoin.powerBasis haQ
    have halg : φ₁.toRatAlgHom = φ₂.toRatAlgHom := by
      refine hpb.algHom_ext ?_
      change φ₁ hpb.gen = φ₂ hpb.gen
      dsimp [hpb]
      rw [adjoin.powerBasis_gen haQ]
      exact h12
    exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
  · intro r hr
    rw [Multiset.mem_toFinset, aroots_def, algebraMap_int_eq, ← map_minpoly_gen_complex hk,
      NumberField.mem_roots_map_minpoly_iff] at hr
    obtain ⟨φ, hφ⟩ := hr; exact ⟨φ, Finset.mem_univ φ, hφ⟩
  · intro φ _; simp [y, aeval_def]

/-- For $k \ge 2$ and $g \in \mathbb{Z}[X]$, $k \cdot h(g(\alpha(k)))$ is at most
$\sum_{r} \log \max(1, \|g(r)\|)$ over the complex roots $r$ of $\Psi_k(X)$. -/
theorem mul_absLogHeight₁_aeval_dominantRoot_le {k : ℕ} (hk : 2 ≤ k) (g : ℤ[X]) :
    (k : ℝ) * NumberField.absLogHeight₁ (aeval (dominantRoot k) g) ≤
      ∑ r ∈ ((charPoly k).aroots ℂ).toFinset, Real.log (max 1 ‖aeval r g‖) :=
  (mul_absLogHeight₁_aeval_dominantRoot_eq hk g).le

private lemma dominantRoot_mem_aroots_charPoly {k : ℕ} (hk : 2 ≤ k) :
    (dominantRoot k : ℂ) ∈ ((charPoly k).aroots ℂ).toFinset := by
  rw [Multiset.mem_toFinset, mem_aroots]
  refine ⟨charPoly_ne_zero k, ?_⟩
  simpa using (aeval_algebraMap_apply ℂ (dominantRoot k) (charPoly k)).trans
    (by simp [aeval_dominantRoot hk])

private lemma card_aroots_toFinset_charPoly {k : ℕ} (hk : 2 ≤ k) :
    ((charPoly k).aroots ℂ).toFinset.card = k := by
  have hsep : ((charPoly k).map (Int.castRingHom ℚ)).Separable :=
    (irreducible_charPoly_rat hk).separable
  have hmap_eq : ((charPoly k).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      (charPoly k).map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map, Subsingleton.elim
      ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hnd : ((charPoly k).aroots ℂ).Nodup := by
    rw [aroots_def, algebraMap_int_eq, ← hmap_eq]; exact nodup_roots hsep.map
  rw [Multiset.toFinset_card_of_nodup hnd, aroots_def, algebraMap_int_eq,
    ← (IsAlgClosed.splits ((charPoly k).map (Int.castRingHom ℂ))).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_charPoly]

private lemma eval_charPoly_of_mem_aroots_erase {k : ℕ} (hk : 2 ≤ k) {r : ℂ}
    (hr : r ∈ ((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ)) :
    ((charPoly k).map (Int.castRingHom ℂ)).eval r = 0 ∧ r ≠ (dominantRoot k : ℂ) ∧ ‖r‖ < 1 := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
  rw [Multiset.mem_toFinset, mem_aroots] at hmem
  have heval : ((charPoly k).map (Int.castRingHom ℂ)).eval r = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map] using hmem.2
  exact ⟨heval, hne, norm_lt_one_of_root_charPoly hk heval hne⟩

/-- For every $k \ge 2$, the absolute logarithmic Weil height of the dominant root $\alpha(k)$ is
$(\log \alpha(k)) / k$. -/
theorem absLogHeight₁_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (dominantRoot k) = Real.log (dominantRoot k) / k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := mul_absLogHeight₁_aeval_dominantRoot_eq hk X
  rw [aeval_X, ← Finset.add_sum_erase _ _ (dominantRoot_mem_aroots_charPoly hk)] at hsum
  have hdom : Real.log (max 1 ‖(dominantRoot k : ℂ)‖) = Real.log (dominantRoot k) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (dominantRoot_pos hk).le,
      max_eq_right (one_lt_dominantRoot hk).le]
  have hrest : ∑ r ∈ ((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ),
      Real.log (max 1 ‖aeval r (X : ℤ[X])‖) = 0 := Finset.sum_eq_zero fun r hr ↦ by
    rw [aeval_X, max_eq_left (eval_charPoly_of_mem_aroots_erase hk hr).2.2.le, Real.log_one]
  rw [aeval_X, hdom, hrest, add_zero] at hsum
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- For every $k \ge 2$, the absolute logarithmic Weil height of $\alpha(k)$ satisfies
$h(\alpha(k)) < \frac{7}{10 k}$. -/
theorem absLogHeight₁_dominantRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (dominantRoot k) < (7 / 10 : ℝ) / k := by
  rw [absLogHeight₁_dominantRoot hk]
  refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr (by omega))
  exact (Real.log_lt_log (dominantRoot_pos hk) (dominantRoot_lt_two hk)).trans
    (by linarith [Real.log_two_lt_d9])

private lemma sum_aroots_log_max_le {k : ℕ} (hk : 2 ≤ k) (g : ℤ[X]) {M₁ M₂ : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hdom : ‖aeval (dominantRoot k : ℂ) g‖ ≤ M₁)
    (hconj : ∀ r : ℂ, ‖r‖ < 1 → ‖aeval r g‖ ≤ M₂) :
    (k : ℝ) * NumberField.absLogHeight₁ (aeval (dominantRoot k) g) ≤
      Real.log M₁ + ((k : ℝ) - 1) * Real.log M₂ := by
  rw [mul_absLogHeight₁_aeval_dominantRoot_eq hk g,
    ← Finset.add_sum_erase _ _ (dominantRoot_mem_aroots_charPoly hk)]
  have h1 : Real.log (max 1 ‖aeval (dominantRoot k : ℂ) g‖) ≤ Real.log M₁ :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le hM₁ hdom)
  have hcard : (((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (dominantRoot_mem_aroots_charPoly hk),
      card_aroots_toFinset_charPoly hk]
  have h2 : ∑ r ∈ ((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ),
      Real.log (max 1 ‖aeval r g‖) ≤ ((k : ℝ) - 1) * Real.log M₂ := by
    calc _ ≤ ∑ _r ∈ ((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ), Real.log M₂ :=
          Finset.sum_le_sum fun r hr ↦ Real.log_le_log
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le hM₂ (hconj r (eval_charPoly_of_mem_aroots_erase hk hr).2.2))
      _ = ((k : ℝ) - 1) * Real.log M₂ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  linarith

private lemma mul_absLogHeight₁_denom_lt {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * NumberField.absLogHeight₁ (2 + (k + 1 : ℝ) * (dominantRoot k - 2)) <
      Real.log 2 + ((k : ℝ) - 1) * Real.log (3 * (k : ℝ) + 1) := by
  set g : ℤ[X] := 2 + ((k : ℤ[X]) + 1) * (X - 2)
  have hgevR : ∀ x : ℝ, aeval x g = 2 + ((k : ℝ) + 1) * (x - 2) := fun x ↦ by
    simp [g, map_ofNat]
  have hgevC : ∀ x : ℂ, aeval x g = 2 + ((k : ℂ) + 1) * (x - 2) := fun x ↦ by
    simp [g, map_ofNat]
  have hdom_eq : 2 + (k + 1 : ℝ) * (dominantRoot k - 2) = aeval (dominantRoot k) g :=
    (hgevR (dominantRoot k)).symm
  rw [hdom_eq, mul_absLogHeight₁_aeval_dominantRoot_eq hk g,
    ← Finset.add_sum_erase _ _ (dominantRoot_mem_aroots_charPoly hk)]
  have hdom_pos := two_add_mul_dominantRoot_sub_two_pos hk
  have hdom_lt2 : 2 + (k + 1 : ℝ) * (dominantRoot k - 2) < 2 := by
    linarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < k + 1)
      (sub_neg.mpr (dominantRoot_lt_two hk))]
  have h1 : Real.log (max 1 ‖aeval (dominantRoot k : ℂ) g‖) < Real.log 2 := by
    rw [hgevC, show (2 : ℂ) + ((k : ℂ) + 1) * ((dominantRoot k : ℂ) - 2) =
      ((2 + (k + 1 : ℝ) * (dominantRoot k - 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hdom_pos.le]
    exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_lt one_lt_two hdom_lt2)
  have hcard : (((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (dominantRoot_mem_aroots_charPoly hk),
      card_aroots_toFinset_charPoly hk]
  have h2 : ∑ r ∈ ((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ),
      Real.log (max 1 ‖aeval r g‖) ≤ ((k : ℝ) - 1) * Real.log (3 * (k : ℝ) + 1) := by
    calc _ ≤ ∑ _r ∈ ((charPoly k).aroots ℂ).toFinset.erase (dominantRoot k : ℂ),
            Real.log (3 * (k : ℝ) + 1) := by
          refine Finset.sum_le_sum fun r hr ↦ Real.log_le_log
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le (by linarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk]) ?_)
          have hr1 := (eval_charPoly_of_mem_aroots_erase hk hr).2.2
          rw [hgevC, show (2 : ℂ) + ((k : ℂ) + 1) * (r - 2) = (k + 1 : ℂ) * r - (2 * k : ℕ) by
            push_cast; ring]
          calc ‖(k + 1 : ℂ) * r - (2 * k : ℕ)‖
              ≤ ‖(k + 1 : ℂ) * r‖ + ‖((2 * k : ℕ) : ℂ)‖ := norm_sub_le _ _
            _ ≤ ((k : ℝ) + 1) * 1 + 2 * (k : ℝ) := by
                rw [norm_mul, ← Nat.cast_add_one, Complex.norm_natCast, Complex.norm_natCast]
                have hr1_le : ‖r‖ ≤ 1 := hr1.le
                push_cast; gcongr
            _ = 3 * (k : ℝ) + 1 := by ring
      _ = ((k : ℝ) - 1) * Real.log (3 * (k : ℝ) + 1) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  linarith

private lemma absLogHeight₁_mul_le_local {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem hx hy
  rw [show (a : ℝ) * (b : ℝ) = algebraMap K ℝ (a * b) from rfl,
    show (a : ℝ) = algebraMap K ℝ a from rfl, show (b : ℝ) = algebraMap K ℝ b from rfl,
    absLogHeight₁_map, absLogHeight₁_map, absLogHeight₁_map,
    absLogHeight₁_eq_div, absLogHeight₁_eq_div, absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)

private lemma isAlgebraic_denom {k : ℕ} (hk : 2 ≤ k) :
    IsAlgebraic ℚ (2 + (k + 1 : ℝ) * (dominantRoot k - 2)) := by
  have ha : IsAlgebraic ℚ (dominantRoot k) := (isIntegral_dominantRoot hk).tower_top.isAlgebraic
  have h2 : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_natCast 2 : IsAlgebraic ℚ ((2 : ℕ) : ℝ))
  exact h2.add (((isAlgebraic_natCast k).add isAlgebraic_one).mul (ha.sub h2))

/-- For every $k \ge 2$, the absolute logarithmic Weil height of $f_k(\alpha(k))$ satisfies
$h(f_k(\alpha(k))) < 3 \log k$. -/
theorem absLogHeight₁_binetCoeff_dominantRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (binetCoeff k (dominantRoot k)) < 3 * Real.log k := by
  have ha_alg : IsAlgebraic ℚ (dominantRoot k) := (isIntegral_dominantRoot hk).tower_top.isAlgebraic
  have hsub : NumberField.absLogHeight₁ (binetCoeff k (dominantRoot k)) ≤
      NumberField.absLogHeight₁ (dominantRoot k - 1) +
        NumberField.absLogHeight₁ (2 + (k + 1 : ℝ) * (dominantRoot k - 2)) := by
    rw [binetCoeff_def, div_eq_mul_inv,
      ← NumberField.absLogHeight₁_inv (2 + (k + 1 : ℝ) * (dominantRoot k - 2))]
    exact absLogHeight₁_mul_le_local (ha_alg.sub isAlgebraic_one) (isAlgebraic_denom hk).inv
  have hnum_le : (k : ℝ) * NumberField.absLogHeight₁ (dominantRoot k - 1) ≤
      ((k : ℝ) - 1) * Real.log 2 := by
    have hdom_le : ‖aeval (dominantRoot k : ℂ) (X - 1 : ℤ[X])‖ ≤ 1 := by
      simp only [map_sub, aeval_X, map_one]
      rw [show (dominantRoot k : ℂ) - 1 = ((dominantRoot k - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (one_lt_dominantRoot hk).le)]
      linarith [dominantRoot_lt_two hk]
    have hconj_le : ∀ r : ℂ, ‖r‖ < 1 → ‖aeval r (X - 1 : ℤ[X])‖ ≤ 2 := fun r hr ↦ by
      simp only [map_sub, aeval_X, map_one]
      calc ‖r - 1‖ ≤ ‖r‖ + ‖(1 : ℂ)‖ := norm_sub_le r 1
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hsum :=
      sum_aroots_log_max_le hk (X - 1) le_rfl (by norm_num : (1 : ℝ) ≤ 2) hdom_le hconj_le
    simpa [Real.log_one] using hsum
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum_lt : (k : ℝ) * NumberField.absLogHeight₁ (binetCoeff k (dominantRoot k)) <
      Real.log 2 + ((k : ℝ) - 1) * Real.log (6 * (k : ℝ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsub hk_pos.le; rw [mul_add] at hmul
    have hcomb : ((k : ℝ) - 1) * Real.log 2 + ((k : ℝ) - 1) * Real.log (3 * (k : ℝ) + 1) =
        ((k : ℝ) - 1) * Real.log (6 * (k : ℝ) + 2) := by
      rw [← mul_add, ← Real.log_mul two_ne_zero (by positivity)]; congr 2; ring
    linarith [mul_absLogHeight₁_denom_lt hk]
  have hrhs_le : Real.log 2 + ((k : ℝ) - 1) * Real.log (6 * (k : ℝ) + 2) ≤
      (k : ℝ) * (3 * Real.log k) := by
    have h1 : Real.log 2 + ((k : ℝ) - 1) * Real.log (6 * (k : ℝ) + 2) =
        Real.log (2 * (6 * (k : ℝ) + 2) ^ (k - 1)) := by
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow,
        Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (k : ℝ) * (3 * Real.log k) = Real.log (((k : ℝ) ^ 3) ^ k) := by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring
    rw [h1, h2]; refine Real.log_le_log (by positivity) ?_
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num
    · have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have h6k : 6 * (k : ℝ) + 2 ≤ (k : ℝ) ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) - 3)]
      calc 2 * (6 * (k : ℝ) + 2) ^ (k - 1)
          ≤ (k : ℝ) ^ 3 * ((k : ℝ) ^ 3) ^ (k - 1) :=
            mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) h6k (k - 1))
              (by positivity) (by positivity)
        _ = ((k : ℝ) ^ 3) ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (mul_lt_mul_iff_right₀ hk_pos).mp (hsum_lt.trans_le hrhs_le)

/-- For every $k \ge 2$, the combined algebraic coefficient $(2\alpha(k) - 1) f_k(\alpha(k))$
satisfies $k \cdot h((2\alpha(k) - 1) f_k(\alpha(k))) < \log 6 + (k - 1) \log(18 k + 6)$. -/
theorem mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * NumberField.absLogHeight₁
        ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) <
      Real.log 6 + ((k : ℝ) - 1) * Real.log (18 * (k : ℝ) + 6) := by
  set num : ℝ := (2 * dominantRoot k - 1) * (dominantRoot k - 1)
  set den : ℝ := 2 + (k + 1 : ℝ) * (dominantRoot k - 2)
  have ha_alg : IsAlgebraic ℚ (dominantRoot k) := (isIntegral_dominantRoot hk).tower_top.isAlgebraic
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_natCast 2 : IsAlgebraic ℚ ((2 : ℕ) : ℝ))
  have hsub : NumberField.absLogHeight₁ ((2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k)) ≤
      NumberField.absLogHeight₁ num + NumberField.absLogHeight₁ den := by
    rw [show (2 * dominantRoot k - 1) * binetCoeff k (dominantRoot k) = num * den⁻¹ by
      rw [binetCoeff_def]; ring, ← NumberField.absLogHeight₁_inv den]
    exact absLogHeight₁_mul_le_local
      (((h2_alg.mul ha_alg).sub isAlgebraic_one).mul (ha_alg.sub isAlgebraic_one))
      (isAlgebraic_denom hk).inv
  have hnum_le : (k : ℝ) * NumberField.absLogHeight₁ num ≤
      Real.log 3 + ((k : ℝ) - 1) * Real.log 6 := by
    set p : ℤ[X] := (2 * X - 1) * (X - 1)
    rw [show num = aeval (dominantRoot k) p by simp [num, p, map_ofNat]]
    refine sum_aroots_log_max_le hk p (by norm_num) (by norm_num) ?_ ?_
    · simp only [p, map_mul, map_sub, map_ofNat, aeval_X, map_one]
      have h1 := one_lt_dominantRoot hk; have h2 := dominantRoot_lt_two hk
      rw [show (2 * (dominantRoot k : ℂ) - 1) * ((dominantRoot k : ℂ) - 1) = (num : ℂ) by
        simp [num], Complex.norm_real, Real.norm_of_nonneg (by dsimp [num]; nlinarith)]
      dsimp [num]; nlinarith
    · intro r hr; simp only [p, map_mul, map_sub, map_ofNat, aeval_X, map_one, norm_mul]
      have hr1 : ‖2 * r - 1‖ ≤ 3 := (norm_sub_le _ _).trans
        (by rw [norm_mul, Complex.norm_ofNat, norm_one]; linarith)
      have hr2 : ‖r - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      nlinarith [norm_nonneg (2 * r - 1), norm_nonneg (r - 1)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left hsub hk_pos.le; rw [mul_add] at hmul
  have hl6 : Real.log 3 + Real.log 2 = Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hcomb : ((k : ℝ) - 1) * Real.log 6 + ((k : ℝ) - 1) * Real.log (3 * (k : ℝ) + 1) =
      ((k : ℝ) - 1) * Real.log (18 * (k : ℝ) + 6) := by
    rw [← mul_add, ← Real.log_mul (by norm_num) (by positivity)]; congr 2; ring
  linarith [mul_absLogHeight₁_denom_lt hk]

/-- At $k = 4$, the absolute logarithmic Weil height of $2\alpha(4) - 1$ satisfies
$h(2\alpha(4) - 1) > 3 / 4$, showing that the bound $h(2\alpha(k) - 1) < 3 / k$ does not hold at
$k = 4$. -/
theorem three_div_four_lt_absLogHeight₁_two_mul_dominantRoot_sub_one :
    (3 : ℝ) / 4 < NumberField.absLogHeight₁ (2 * dominantRoot 4 - 1) := by
  have hk4 : 2 ≤ 4 := by decide
  set S : Finset ℂ := ((charPoly 4).aroots ℂ).toFinset
  have hsum := mul_absLogHeight₁_aeval_dominantRoot_eq hk4 (2 * X - 1)
  simp only [map_sub, map_mul, map_ofNat, aeval_X, map_one, Nat.cast_ofNat] at hsum
  set P : ℂ[X] := (charPoly 4).map (Int.castRingHom ℂ)
  have hmap_eq : ((charPoly 4).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = P := by
    rw [Polynomial.map_map, Subsingleton.elim
      ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hP_prod : P = ∏ r ∈ S, (X - C r) := by
    have hnd : P.roots.Nodup := hmap_eq ▸ nodup_roots (irreducible_charPoly_rat hk4).separable.map
    rw [show S = P.roots.toFinset by simp [S, P, aroots_def, algebraMap_int_eq],
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    exact (IsAlgClosed.splits P).eq_prod_roots_of_monic ((monic_charPoly 4).map _)
  have heval_half : P.eval (1 / 2 : ℂ) = -29 / 16 := by
    simp only [P, charPoly_def, sum_range_succ, sum_range_zero]; norm_num
  have hprod_val : ∏ r ∈ S, (1 - 2 * r) = (-29 : ℂ) := by
    have hev := congrArg (eval (1 / 2 : ℂ)) hP_prod
    rw [heval_half, eval_prod] at hev; simp only [eval_sub, eval_X, eval_C] at hev
    calc ∏ r ∈ S, (1 - 2 * r)
        = (2 : ℂ) ^ S.card * ∏ r ∈ S, ((1 / 2 : ℂ) - r) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun r _ ↦ by ring
      _ = (2 : ℂ) ^ 4 * (-29 / 16 : ℂ) := by rw [card_aroots_toFinset_charPoly hk4, ← hev]
      _ = (-29 : ℂ) := by norm_num
  have hprod_norm : (29 : ℝ) ≤ ∏ r ∈ S, max 1 ‖2 * r - 1‖ := by
    calc (29 : ℝ) = ‖(-29 : ℂ)‖ := by norm_num
      _ = ∏ r ∈ S, ‖1 - 2 * r‖ := by rw [← hprod_val, norm_prod]
      _ ≤ ∏ r ∈ S, max 1 ‖2 * r - 1‖ := by
          gcongr with r _; rw [norm_sub_rev]; exact le_max_right 1 ‖2 * r - 1‖
  have hexp3 : Real.exp 3 < 29 := by
    have h1 : Real.exp 3 ≤ (272 / 100 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
    linarith [show (272 / 100 : ℝ) ^ 3 < 29 by norm_num]
  have hlog29_le : Real.log 29 ≤ 4 * NumberField.absLogHeight₁ (2 * dominantRoot 4 - 1) := by
    rw [hsum, ← Real.log_prod fun r _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne']
    exact Real.log_le_log (by norm_num) hprod_norm
  linarith [(Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3]

/-! ### 3. Guzman–Sanchez & Luca Analytic Inversion Lemma -/

/-- Analytic inversion inequality: if $m \ge 1$, $T > (4 m^2)^m$, $x > 1$, and
$x / (\log x)^m < T$, then $x < 2^m T (\log T)^m$. -/
theorem lt_two_rpow_mul_mul_log_rpow_of_div_log_rpow_lt {m T x : ℝ} (hm : 1 ≤ m)
    (hT : (4 * m ^ 2) ^ m < T) (hx : 1 < x) (h : x / Real.log x ^ m < T) :
    x < (2 : ℝ) ^ m * T * Real.log T ^ m := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have h4m2_ge4 : 4 ≤ 4 * m ^ 2 := by nlinarith
  have hexpm_lt : Real.exp m < (4 * m ^ 2) ^ m := by
    rw [show Real.exp m = Real.exp 1 ^ m by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]]
    exact Real.rpow_lt_rpow (Real.exp_pos 1).le
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans_le h4m2_ge4) hm_pos
  have hT_gt_expm : Real.exp m < T := hexpm_lt.trans hT
  have hT_pos : 0 < T := (Real.exp_pos m).trans hT_gt_expm
  have hlogT_gt_m : m < Real.log T := (Real.lt_log_iff_exp_lt hT_pos).mpr hT_gt_expm
  have hlogT_pos : 0 < Real.log T := hm_pos.trans hlogT_gt_m
  set x₀ : ℝ := (2 : ℝ) ^ m * T * Real.log T ^ m
  have h2m_ge1 : 1 ≤ (2 : ℝ) ^ m := Real.one_le_rpow (by norm_num) hm_pos.le
  have hlogTm_ge1 : 1 ≤ Real.log T ^ m := Real.one_le_rpow (hm.trans_lt hlogT_gt_m).le hm_pos.le
  have hT_le_x0 : T ≤ x₀ := by
    dsimp [x₀]; calc T = 1 * T * 1 := by ring
      _ ≤ (2 : ℝ) ^ m * T * Real.log T ^ m := by gcongr
  rcases le_or_gt x (Real.exp m) with hx_le | hx_gt
  · exact (hx_le.trans_lt hT_gt_expm).trans_le hT_le_x0
  · set u : ℝ := Real.log T / m; set u₀ : ℝ := Real.log (4 * m ^ 2)
    have hu₀_lt_u : u₀ < u := by
      have hlog_lt := Real.log_lt_log (by positivity) hT
      rw [Real.log_rpow (by positivity), mul_comm] at hlog_lt
      exact (lt_div_iff₀ hm_pos).mpr hlog_lt
    set d : ℝ := u - u₀
    have hd_pos : 0 < d := sub_pos.mpr hu₀_lt_u
    have hu₀_lt_2m : u₀ < 2 * m := by
      have hu₀_eq : u₀ = 2 * (Real.log 2 + Real.log m) := by
        dsimp [u₀]; rw [show 4 * m ^ 2 = (2 * m) ^ (2 : ℕ) by ring, Real.log_pow,
          Real.log_mul two_ne_zero hm_pos.ne']; norm_num
      linarith [Real.log_le_sub_one_of_pos hm_pos, Real.log_two_lt_d9]
    have h2mu_lt : 2 * Real.log T < Real.exp u := by
      have hmu : Real.log T = m * u := (mul_div_cancel₀ _ hm_pos.ne').symm
      have hud : u = u₀ + d := by simp [d]
      have h2mu_eq : 2 * Real.log T = 2 * m * u₀ + 2 * m * d := by rw [hmu, hud]; ring
      have h1 : 2 * m * u₀ < 4 * m ^ 2 := by nlinarith
      have h2 : 2 * m * d ≤ 4 * m ^ 2 * d := by nlinarith [sq_nonneg (m - 1)]
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (by positivity : 0 ≤ 4 * m ^ 2)
      have hexp_u : Real.exp u = 4 * m ^ 2 * Real.exp d := by
        rw [hud, Real.exp_add, Real.exp_log (by positivity)]
      linarith
    have hlog2logT : m * Real.log (2 * Real.log T) < Real.log T := by
      have hl := Real.log_lt_log (by positivity) h2mu_lt
      rwa [Real.log_exp, lt_div_iff₀ hm_pos, mul_comm] at hl
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hT_pos hT_le_x0
    have hlogx₀_lt : Real.log x₀ < 2 * Real.log T := by
      have hl : Real.log x₀ = Real.log T + m * Real.log (2 * Real.log T) := by
        dsimp [x₀]
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hT_pos.ne',
          Real.log_rpow zero_lt_two, Real.log_rpow hlogT_pos,
          Real.log_mul two_ne_zero hlogT_pos.ne']; ring
      linarith
    have hlogx₀_gt_m : m < Real.log x₀ :=
      lt_of_lt_of_le hlogT_gt_m (Real.log_le_log hT_pos hT_le_x0)
    have hlogx₀_pos : 0 < Real.log x₀ := hm_pos.trans hlogx₀_gt_m
    have hT_lt_fx₀ : T < x₀ / Real.log x₀ ^ m := by
      have hrp := Real.rpow_lt_rpow hlogx₀_pos.le hlogx₀_lt hm_pos
      have hx₀_eq : x₀ = T * (2 * Real.log T) ^ m := by
        rw [Real.mul_rpow zero_le_two hlogT_pos.le]; dsimp [x₀]; ring
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hlogx₀_pos m)]
      exact (mul_lt_mul_of_pos_left hrp hT_pos).trans_le hx₀_eq.symm.le
    by_contra hx_ge; push Not at hx_ge
    set s₁ : ℝ := Real.log x₀; set s₂ : ℝ := Real.log x
    have hs_le : s₁ ≤ s₂ := Real.log_le_log hx₀_pos hx_ge
    have hs₂_pos : 0 < s₂ := hlogx₀_pos.trans_le hs_le
    have hlog_diff : m * (Real.log s₂ - Real.log s₁) ≤ s₂ - s₁ := by
      have hdiv := Real.log_le_sub_one_of_pos (div_pos hs₂_pos hlogx₀_pos)
      rw [Real.log_div hs₂_pos.ne' hlogx₀_pos.ne',
        show s₂ / s₁ - 1 = (s₂ - s₁) / s₁ by field_simp [hlogx₀_pos.ne']] at hdiv
      exact (le_div_iff₀' hm_pos).mp (hdiv.trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hs_le) hm_pos hlogx₀_gt_m.le))
    have hexp_eq : ∀ {t : ℝ}, 1 < t → Real.exp (Real.log t - m * Real.log (Real.log t)) =
        t / Real.log t ^ m := fun {t} ht ↦ by
      rw [Real.exp_sub, Real.exp_log (zero_lt_one.trans ht),
        Real.rpow_def_of_pos (Real.log_pos ht), mul_comm]
    have hx₀_gt1 : 1 < x₀ := (Real.one_lt_exp_iff.mpr hm_pos).trans (hT_gt_expm.trans_le hT_le_x0)
    have hfx_mono : x₀ / s₁ ^ m ≤ x / s₂ ^ m := by
      change x₀ / Real.log x₀ ^ m ≤ x / Real.log x ^ m
      rw [← hexp_eq hx₀_gt1, ← hexp_eq hx]
      exact Real.exp_le_exp.mpr (by change s₁ - m * Real.log s₁ ≤ s₂ - m * Real.log s₂; linarith)
    linarith

/-- Natural-exponent specialization of `lt_two_rpow_mul_mul_log_rpow_of_div_log_rpow_lt`: for
$m \in \mathbb{N}$ with $m \ge 1$, if $T > (4 m^2)^m$, $x > 1$, and $x / (\log x)^m < T$, then
$x < 2^m T (\log T)^m$. -/
theorem lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt {m : ℕ} {T x : ℝ} (hm : 1 ≤ m)
    (hT : (4 * (m : ℝ) ^ 2) ^ m < T) (hx : 1 < x) (h : x / Real.log x ^ m < T) :
    x < (2 : ℝ) ^ m * T * Real.log T ^ m := by
  have hout := lt_two_rpow_mul_mul_log_rpow_of_div_log_rpow_lt (Nat.one_le_cast.mpr hm)
    (by rwa [Real.rpow_natCast]) hx (by rwa [Real.rpow_natCast])
  rwa [Real.rpow_natCast, Real.rpow_natCast] at hout

/-! ### 4. Explicit Rosser–Schoenfeld Prime Bounds -/

/-- For every integer $m \ge 2$, the $m$-th prime $p_m = \mathrm{nth}\,\mathrm{Prime}\,(m - 1)$
satisfies $p_m < m^2$. -/
theorem nth_prime_sub_one_lt_sq {m : ℕ} (hm : 2 ≤ m) :
    Nat.nth Nat.Prime (m - 1) < m ^ 2 := by
  by_cases hm6 : m < 6
  · interval_cases m
    · rw [show 2 - 1 = 1 by rfl, Nat.nth_prime_one_eq_three]; decide
    · rw [show 3 - 1 = 2 by rfl, Nat.nth_prime_two_eq_five]; decide
    · rw [show 4 - 1 = 3 by rfl, Nat.nth_prime_three_eq_seven]; decide
    · have h5 : Nat.nth Nat.Prime 4 = 11 := by
        rw [← show Nat.count Nat.Prime 11 = 4 by decide]
        exact Nat.nth_count (by decide : Nat.Prime 11)
      rw [show 5 - 1 = 4 by rfl, h5]; decide
  · push Not at hm6
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h_ineq : 2 * (m : ℝ) * Real.log m ≤ ((m : ℝ) ^ 2 - 1) * Real.log 2 := by
      rcases eq_or_lt_of_le hm6 with rfl | hm7
      · norm_num
        have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        rw [Real.log_div (by norm_num) two_ne_zero] at h; linarith [Real.log_two_gt_d9]
      · have hm7R : (7 : ℝ) ≤ m := by exact_mod_cast hm7
        have h := Real.log_le_sub_one_of_pos (div_pos hm_pos (by norm_num : (0 : ℝ) < 4))
        rw [Real.log_div hm_pos.ne' (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
        nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have hm2_ge : 36 ≤ m ^ 2 := by nlinarith
    have hpi_lb := Chebyshev.pi_ge_of_four_le (n := m ^ 2 - 1) (by omega)
    have hm2_sub1 : ((m ^ 2 - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hm6R : (6 : ℝ) ≤ m := by exact_mod_cast hm6
    have hlog_sub_le : Real.log ((m ^ 2 - 1 : ℕ) : ℝ) ≤ 2 * Real.log m := by
      rw [hm2_sub1, show (2 : ℝ) * Real.log m = Real.log ((m : ℝ) ^ (2 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by nlinarith) (by linarith)
    have hlog_pos : 0 < Real.log ((m ^ 2 - 1 : ℕ) : ℝ) :=
      Real.log_pos (by rw [hm2_sub1]; nlinarith)
    have hm_le_pi : (m : ℝ) ≤ ((m ^ 2 - 1).primeCounting : ℝ) := by
      refine le_trans ?_ hpi_lb; rw [le_div_iff₀ hlog_pos]
      calc (m : ℝ) * Real.log ((m ^ 2 - 1 : ℕ) : ℝ)
          ≤ 2 * (m : ℝ) * Real.log m := by nlinarith
        _ ≤ ((m : ℝ) ^ 2 - 1) * Real.log 2 := h_ineq
        _ = ((m ^ 2 - 1 : ℕ) : ℝ) * Real.log 2 := by rw [hm2_sub1]
    have hm_pi_nat : m ≤ (m ^ 2 - 1).primeCounting := by exact_mod_cast hm_le_pi
    have hlt_cnt : m - 1 < Nat.count Nat.Prime ((m ^ 2 - 1) + 1) := by
      rw [← Nat.primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]; omega
    exact lt_of_lt_of_le (Nat.nth_lt_of_lt_count hlt_cnt) (by omega)

/-- For every integer $s \ge 1$, the $s$-th prime $p_s = \mathrm{nth}\,\mathrm{Prime}\,(s - 1)$
satisfies the strict Rosser lower bound $s \log s < p_s$. -/
theorem mul_log_lt_nth_prime_sub_one {s : ℕ} (hs : 1 ≤ s) :
    (s : ℝ) * Real.log s < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp [Nat.nth_prime_zero_eq_two]
  · have hle : (s : ℝ) * Real.log s ≤ (Nat.nth Nat.Prime (s - 1) : ℝ) := by
      have hr := Nat.rosser_nth_prime_lower_bound (s - 1)
      rwa [← Nat.cast_add_one, Nat.sub_add_cancel hs] at hr
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    set p : ℕ := Nat.nth Nat.Prime (s - 1)
    have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)
    have hexp_real : Real.exp (p : ℝ) = ((s ^ s : ℕ) : ℝ) := by
      rw [← heq, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (by omega)), Nat.cast_pow]
    have hexp_complex : Complex.exp (p : ℂ) = ((s ^ s : ℕ) : ℂ) := by
      simpa [Complex.ofReal_exp] using congrArg Complex.ofReal hexp_real
    let u : Fin 2 → integralClosure ℚ ℂ := ![0, (p : integralClosure ℚ ℂ)]
    have hu_inj : Function.Injective u := fun i j hij ↦ by
      have hp0 : (p : integralClosure ℚ ℂ) ≠ 0 := by
        intro h0; exact hp_prime.ne_zero (Nat.cast_eq_zero.mp (congrArg Subtype.val h0))
      fin_cases i <;> fin_cases j <;> simp [u, hp0, hp0.symm] at hij ⊢
    have hli := Fintype.linearIndependent_iff.mp (TauCeti.linearIndependent_exp u hu_inj)
    let g : Fin 2 → integralClosure ℚ ℂ := ![-(s ^ s : integralClosure ℚ ℂ), 1]
    have hsum0 : ∑ i : Fin 2, g i • Complex.exp (u i) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [u, g, Matrix.cons_val_zero, Matrix.cons_val_one, Subalgebra.coe_zero,
        Complex.exp_zero, Subalgebra.smul_def, Subalgebra.coe_neg, Subalgebra.coe_pow,
        Subalgebra.coe_one]
      push_cast; rw [hexp_complex]; push_cast; ring
    exact one_ne_zero (hli g hsum0 1)

end Papers.arxiv_2311_13047
