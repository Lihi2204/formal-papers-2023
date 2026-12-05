module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shraddha Rajkhowa, Nipen Saikia, "Some
   Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight, and
   Vanishing Coefficients", arXiv:2305.14988, https://arxiv.org/abs/2305.14988. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2305_14988.AndrewsBressoud
public import Papers.arxiv_2305_14988.ThetaDefs

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Vanishing Coefficients for Order-14 and Order-28 $q$-Continued Fractions

This module formalizes Section 3 (Theorem 3.3 and its proof) of Shraddha Rajkhowa and Nipen
Saikia, *"Some Identities of Ramanujan's q-Continued Fractions of Order Fourteen and Twenty-Eight,
and Vanishing Coefficients"* (`arXiv:2305.14988`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_14988.qPochhammerPairSeries`, `qPochhammerPairRatioSeries`: formal power
  series in $\mathbb{Z}\llbracket X \rrbracket$ for $(q^r, q^{t-r}; q^t)_\infty$ and their ratios.
* `Papers.arxiv_2305_14988.invS1StarSeries`, `S2StarSeries`, `invS3StarSeries`,
  `V1StarSeries`, `V2StarSeries`, `V3StarSeries` and `alphaCoeff`, `betaCoeff`, `gammaCoeff`,
  `alphaPrimeCoeff`, `betaPrimeCoeff`, `gammaPrimeCoeff`: the six series of Theorem 3.3.
* `Papers.arxiv_2305_14988.hasSum_invS1StarSeries`..`hasSum_V3StarSeries` and
  `div_S1Root_eq_tsum_alphaCoeff`..`V3_div_eq_tsum_gammaPrimeCoeff`: analytic bridges on
  $\lVert q \rVert < 1$ over $\mathbb{C}$ and relations to `S1Root`..`S3Root`, `V1`..`V3`.
* `Papers.arxiv_2305_14988.eq_p1_dissection`, `eq_diss_repaired`, `printedDissRHS`,
  `printedDissRHS_ne_tsum_alphaCoeff_of_real_pos`, `printedDissRHS_half_ne_tsum_alphaCoeff`:
  equation `\eqref{p1}`, the repaired 7-dissection `\eqref{diss}`, and a counterexample to the
  printed $j = 6$ term typo in `\eqref{diss}`.
* `Papers.arxiv_2305_14988.alphaCoeff_seven_mul_add_one`, `betaCoeff_seven_mul_add_six`,
  `gammaCoeff_seven_mul_add_six`, `alphaPrimeCoeff_fourteen_mul_add_seven`,
  `betaPrimeCoeff_fourteen_mul_add_four`, `gammaPrimeCoeff_fourteen_mul_add_eleven`: parts
  `(i)`--`(vi)` of Theorem 3.3.
* Benchmark coefficients: `alphaCoeff_zero`, `alphaCoeff_three`, `alphaCoeff_four`,
  `betaCoeff_two`, `gammaCoeff_one`, `alphaPrimeCoeff_one`, `betaPrimeCoeff_three`,
  `gammaPrimeCoeff_five`.

## Source correspondence

* `main.tex` (`arXiv:2305.14988`), Section 3 (lines 358--382):
  Theorem 3.3, equation `(3.11)` (`\eqref{p1}`), and repaired equation `(3.12)`
  (`\eqref{diss}`).

## Formalization Notes

In `main.tex` (line 380, `\eqref{diss}`), the sixth term (from
$j = 6$ of `\eqref{p1}`) is printed with $+q^4$, omits
$(q^7, q^{21}, q^{77}, q^{91}; q^{98})_\infty$ in the numerator, and repeats $q^{84}$ in place of
$q^{28}$ in the squared denominator. See `eq_diss_repaired`,
`printedDissRHS_ne_tsum_alphaCoeff_of_real_pos`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_14988

open scoped BigOperators Topology PowerSeries PowerSeries.WithPiTopology

/-! ### Part 1: Formal Power Series Definitions and Coefficient Sequences -/

section FormalDefs

/-- Formal power series $(q^r, q^{t-r}; q^t)_\infty \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def qPochhammerPairSeries (r t : ℕ) : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + r))) *
    (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + (t - r))))

/-- Defining infinite product of `qPochhammerPairSeries`. -/
theorem qPochhammerPairSeries_def (r t : ℕ) :
    qPochhammerPairSeries r t =
      (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + r))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + (t - r)))) := by rfl

private lemma tprod_one_sub_X_pow_arith_eq (r t : ℕ) :
    (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + r))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ r * ((PowerSeries.X : ℤ⟦X⟧) ^ t) ^ n) :=
  congrArg tprod (funext fun n ↦ by rw [pow_add, pow_mul, mul_comm])

private lemma constantCoeff_tprod_one_sub_X_pow_arith {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    PowerSeries.constantCoeff (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + r))) = 1 := by
  rw [tprod_one_sub_X_pow_arith_eq, PowerSeries.constantCoeff_tprod_one_sub_mul_pow] <;>
    simp [hr.ne', ht.ne']

private lemma isUnit_tprod_one_sub_X_pow_arith {r t : ℕ} (hr : 0 < r) (ht : 0 < t) :
    IsUnit (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * n + r))) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_tprod_one_sub_X_pow_arith hr ht]
  exact isUnit_one

/-- Constant coefficient of `qPochhammerPairSeries r t` is `1` whenever `0 < r < t`. -/
@[simp]
theorem constantCoeff_qPochhammerPairSeries {r t : ℕ} (hr0 : 0 < r) (hrt : r < t) :
    PowerSeries.constantCoeff (qPochhammerPairSeries r t) = 1 := by
  have ht0 : 0 < t := hr0.trans hrt
  rw [qPochhammerPairSeries_def, map_mul, constantCoeff_tprod_one_sub_X_pow_arith hr0 ht0,
    constantCoeff_tprod_one_sub_X_pow_arith (Nat.sub_pos_of_lt hrt) ht0, mul_one]

/-- `qPochhammerPairSeries r t` is a unit in `ℤ⟦X⟧` whenever `0 < r < t`. -/
theorem isUnit_qPochhammerPairSeries {r t : ℕ} (hr0 : 0 < r) (hrt : r < t) :
    IsUnit (qPochhammerPairSeries r t) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammerPairSeries hr0 hrt]
  exact isUnit_one

/-- Formal power series quotient $(q^a, q^{t-a}; q^t)_\infty / (q^b, q^{t-b}; q^t)_\infty$
in $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def qPochhammerPairRatioSeries (a b t : ℕ) : ℤ⟦X⟧ :=
  qPochhammerPairSeries a t * Ring.inverse (qPochhammerPairSeries b t)

/-- Defining quotient formula of `qPochhammerPairRatioSeries`. -/
theorem qPochhammerPairRatioSeries_def (a b t : ℕ) :
    qPochhammerPairRatioSeries a b t =
      qPochhammerPairSeries a t * Ring.inverse (qPochhammerPairSeries b t) := by rfl

/-- Clearing the denominator of `qPochhammerPairRatioSeries a b t`. -/
theorem qPochhammerPairRatioSeries_mul_denom {a b t : ℕ} (hb0 : 0 < b) (hbt : b < t) :
    qPochhammerPairRatioSeries a b t * qPochhammerPairSeries b t = qPochhammerPairSeries a t := by
  rw [qPochhammerPairRatioSeries_def, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_qPochhammerPairSeries hb0 hbt), mul_one]

/-- Series $1/S_1^*(q) = (q^4, q^{10}; q^{14})_\infty / (q^3, q^{11}; q^{14})_\infty$. -/
noncomputable def invS1StarSeries : ℤ⟦X⟧ := qPochhammerPairRatioSeries 4 3 14
/-- Series $S_2^*(q) = (q^2, q^{12}; q^{14})_\infty / (q^5, q^9; q^{14})_\infty$. -/
noncomputable def S2StarSeries : ℤ⟦X⟧ := qPochhammerPairRatioSeries 2 5 14
/-- Series $1/S_3^*(q) = (q^6, q^8; q^{14})_\infty / (q, q^{13}; q^{14})_\infty$. -/
noncomputable def invS3StarSeries : ℤ⟦X⟧ := qPochhammerPairRatioSeries 6 1 14
/-- Series $V_1^*(q) = (q, q^{27}; q^{28})_\infty / (q^{13}, q^{15}; q^{28})_\infty$. -/
noncomputable def V1StarSeries : ℤ⟦X⟧ := qPochhammerPairRatioSeries 1 13 28
/-- Series $V_2^*(q) = (q^3, q^{25}; q^{28})_\infty / (q^{11}, q^{17}; q^{28})_\infty$. -/
noncomputable def V2StarSeries : ℤ⟦X⟧ := qPochhammerPairRatioSeries 3 11 28
/-- Series $V_3^*(q) = (q^5, q^{23}; q^{28})_\infty / (q^9, q^{19}; q^{28})_\infty$. -/
noncomputable def V3StarSeries : ℤ⟦X⟧ := qPochhammerPairRatioSeries 5 9 28

/-- Defining identity of `invS1StarSeries`. -/
theorem invS1StarSeries_def : invS1StarSeries = qPochhammerPairRatioSeries 4 3 14 := by rfl
/-- Defining identity of `S2StarSeries`. -/
theorem S2StarSeries_def : S2StarSeries = qPochhammerPairRatioSeries 2 5 14 := by rfl
/-- Defining identity of `invS3StarSeries`. -/
theorem invS3StarSeries_def : invS3StarSeries = qPochhammerPairRatioSeries 6 1 14 := by rfl
/-- Defining identity of `V1StarSeries`. -/
theorem V1StarSeries_def : V1StarSeries = qPochhammerPairRatioSeries 1 13 28 := by rfl
/-- Defining identity of `V2StarSeries`. -/
theorem V2StarSeries_def : V2StarSeries = qPochhammerPairRatioSeries 3 11 28 := by rfl
/-- Defining identity of `V3StarSeries`. -/
theorem V3StarSeries_def : V3StarSeries = qPochhammerPairRatioSeries 5 9 28 := by rfl

/-- Coefficient sequence $\alpha_n$ of $1/S_1^*(q) = \sum_{n=0}^\infty \alpha_n q^n$. -/
noncomputable def alphaCoeff (n : ℕ) : ℤ := PowerSeries.coeff n invS1StarSeries
/-- Coefficient sequence $\beta_n$ of $S_2^*(q) = \sum_{n=0}^\infty \beta_n q^n$. -/
noncomputable def betaCoeff (n : ℕ) : ℤ := PowerSeries.coeff n S2StarSeries
/-- Coefficient sequence $\gamma_n$ of $1/S_3^*(q) = \sum_{n=0}^\infty \gamma_n q^n$. -/
noncomputable def gammaCoeff (n : ℕ) : ℤ := PowerSeries.coeff n invS3StarSeries
/-- Coefficient sequence $\alpha'_n$ of $V_1^*(q) = \sum_{n=0}^\infty \alpha'_n q^n$. -/
noncomputable def alphaPrimeCoeff (n : ℕ) : ℤ := PowerSeries.coeff n V1StarSeries
/-- Coefficient sequence $\beta'_n$ of $V_2^*(q) = \sum_{n=0}^\infty \beta'_n q^n$. -/
noncomputable def betaPrimeCoeff (n : ℕ) : ℤ := PowerSeries.coeff n V2StarSeries
/-- Coefficient sequence $\gamma'_n$ of $V_3^*(q) = \sum_{n=0}^\infty \gamma'_n q^n$. -/
noncomputable def gammaPrimeCoeff (n : ℕ) : ℤ := PowerSeries.coeff n V3StarSeries

/-- Defining coefficient extraction for `alphaCoeff`. -/
theorem alphaCoeff_def (n : ℕ) : alphaCoeff n = PowerSeries.coeff n invS1StarSeries := by rfl
/-- Defining coefficient extraction for `betaCoeff`. -/
theorem betaCoeff_def (n : ℕ) : betaCoeff n = PowerSeries.coeff n S2StarSeries := by rfl
/-- Defining coefficient extraction for `gammaCoeff`. -/
theorem gammaCoeff_def (n : ℕ) : gammaCoeff n = PowerSeries.coeff n invS3StarSeries := by rfl
/-- Defining coefficient extraction for `alphaPrimeCoeff`. -/
theorem alphaPrimeCoeff_def (n : ℕ) :
    alphaPrimeCoeff n = PowerSeries.coeff n V1StarSeries := by rfl
/-- Defining coefficient extraction for `betaPrimeCoeff`. -/
theorem betaPrimeCoeff_def (n : ℕ) : betaPrimeCoeff n = PowerSeries.coeff n V2StarSeries := by rfl
/-- Defining coefficient extraction for `gammaPrimeCoeff`. -/
theorem gammaPrimeCoeff_def (n : ℕ) :
    gammaPrimeCoeff n = PowerSeries.coeff n V3StarSeries := by rfl

end FormalDefs

/-! ### Part 2: Analytic Evaluation Bridges on $\lVert q \rVert < 1$ -/

section AnalyticBridges

private noncomputable def arithPoly {R : Type*} [CommSemiring R] (c : R) (r t N : ℕ) :
    Polynomial R :=
  ∏ k ∈ Finset.range N, (1 + Polynomial.C c * Polynomial.X ^ (t * k + r))

private lemma arithPoly_succ {R : Type*} [CommSemiring R] (c : R) (r t N : ℕ) :
    arithPoly c r t (N + 1) =
      arithPoly c r t N * (1 + Polynomial.C c * Polynomial.X ^ (t * N + r)) :=
  Finset.prod_range_succ _ N

private lemma arithPoly_neg_one_coe (r t N : ℕ) :
    (arithPoly (-1 : ℤ) r t N : ℤ⟦X⟧) =
      ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r)) := by
  induction N with
  | zero => simp [arithPoly]
  | succ N ih =>
    rw [arithPoly_succ, Polynomial.coe_mul, ih, Finset.prod_range_succ]
    simp [sub_eq_add_neg]

private lemma norm_pow_lt_one_of_pos' {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma coeff_arithPoly_eq_of_lt {R : Type*} [CommSemiring R] (c : R) {r t n N : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hN : n < N) :
    (arithPoly c r t (n + 1)).coeff n = (arithPoly c r t N).coeff n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = n + 1 + m := ⟨N - (n + 1), by omega⟩
  clear hN
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, arithPoly_succ c r t (n + 1 + m), mul_add, mul_one, Polynomial.coeff_add,
      ← mul_assoc, Polynomial.coeff_mul_X_pow', ite_eq_right (not_le.mpr (by nlinarith)), add_zero]
    exact ih

private lemma coeff_tprod_sub_eq_arithPoly {r t n N : ℕ} (hr : 0 < r) (ht : 0 < t) (hN : n < N) :
    PowerSeries.coeff n (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) =
      (arithPoly (-1 : ℤ) r t N).coeff n := by
  rw [tprod_one_sub_X_pow_arith_eq,
    (PowerSeries.hasProd_one_sub_mul_pow ((PowerSeries.X : ℤ⟦X⟧) ^ r)
      (show PowerSeries.constantCoeff ((PowerSeries.X : ℤ⟦X⟧) ^ t) = 0 by simp [ht.ne'])).tprod_eq,
    PowerSeries.coeff_mk, ← coeff_arithPoly_eq_of_lt (-1 : ℤ) hr ht hN, ← Polynomial.coeff_coe,
    arithPoly_neg_one_coe]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_add, pow_mul, mul_comm]

private lemma coeff_arithPoly_one_mono {r t n N M : ℕ} (hNM : N ≤ M) :
    (arithPoly (1 : ℕ) r t N).coeff n ≤ (arithPoly (1 : ℕ) r t M).coeff n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = N + d := ⟨M - N, by omega⟩
  clear hNM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, arithPoly_succ (1 : ℕ) r t (N + d), mul_add, mul_one, Polynomial.coeff_add]
    exact ih.trans (Nat.le_add_right _ _)

private lemma natAbs_coeff_arithPoly_le (r t N : ℕ) :
    ∀ n : ℕ, ((arithPoly (-1 : ℤ) r t N).coeff n).natAbs ≤ (arithPoly (1 : ℕ) r t N).coeff n := by
  induction N with
  | zero =>
    intro n; rw [arithPoly, arithPoly, Finset.prod_range_zero, Finset.prod_range_zero,
      Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ N ih =>
    intro n
    rw [arithPoly_succ, arithPoly_succ, mul_add, mul_add, mul_one, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_add, ← mul_assoc, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_X_pow']
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih n) ?_)
    split_ifs with h
    · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, mul_one, mul_neg_one, Int.natAbs_neg]
      exact ih (n - (t * N + r))
    · simp

private lemma tsum_coeff_poly {R : Type*} [NormedField R] (p : Polynomial R) (x : R) :
    (∑' n : ℕ, p.coeff n * x ^ n) = Polynomial.eval x p := by
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun n hn ↦ by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hn; omega), zero_mul],
    Polynomial.eval_eq_sum_range]

private lemma sum_coeff_arithPoly_one_le_exp {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N M : ℕ) :
    (∑ n ∈ Finset.range M, ((arithPoly (1 : ℕ) r t N).coeff n : ℝ) * x ^ n) ≤
      Real.exp (1 / (1 - x)) := by
  set p := arithPoly (1 : ℕ) r t N
  have hmap : Polynomial.map (Nat.castRingHom ℝ) p = arithPoly (1 : ℝ) r t N := by
    simp [p, arithPoly, Polynomial.map_prod]
  have hle1 : (∑ n ∈ Finset.range M, ((p.coeff n : ℕ) : ℝ) * x ^ n) ≤
      Polynomial.eval x (Polynomial.map (Nat.castRingHom ℝ) p) := by
    rw [Polynomial.eval_eq_sum_range' (n := max M ((Polynomial.map (Nat.castRingHom ℝ) p).natDegree
      + 1)) (by omega)]
    exact (Finset.sum_le_sum fun n _ ↦ by rw [Polynomial.coeff_map]; rfl).trans_eq rfl |>.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) fun n _ _ ↦ by
        rw [Polynomial.coeff_map]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
  refine hle1.trans ?_
  rw [hmap, arithPoly, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_mul]
  calc ∏ k ∈ Finset.range N, (1 + x ^ (t * k + r))
      ≤ ∏ k ∈ Finset.range N, Real.exp (x ^ (t * k + r)) := by
        gcongr with k _; linarith [Real.add_one_le_exp (x ^ (t * k + r))]
    _ = Real.exp (∑ k ∈ Finset.range N, x ^ (t * k + r)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (1 / (1 - x)) := by
        gcongr
        calc ∑ k ∈ Finset.range N, x ^ (t * k + r)
            ≤ ∑ k ∈ Finset.range N, x ^ k :=
              Finset.sum_le_sum fun k _ ↦ pow_le_pow_of_le_one hx0 hx1.le (by nlinarith)
          _ ≤ ∑' k : ℕ, x ^ k :=
              (summable_geometric_of_lt_one hx0 hx1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hx0 _
          _ = 1 / (1 - x) := by rw [tsum_geometric_of_lt_one hx0 hx1, one_div]

private lemma hasSum_and_summable_norm_tprod_one_sub {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) : ℤ) : ℂ) *
          q ^ n‖) ∧
      HasSum (fun n : ℕ ↦
          ((PowerSeries.coeff n (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) : ℤ) : ℂ) *
            q ^ n)
        (TauCeti.qPochhammerInf (q ^ r) (q ^ t)) := by
  let bnd : ℕ → ℝ := fun n ↦ ((arithPoly (1 : ℕ) r t (n + 1)).coeff n : ℝ) * ‖q‖ ^ n
  have hbnd_sum : Summable bnd :=
    summable_of_sum_range_le (c := Real.exp (1 / (1 - ‖q‖)))
      (fun _ ↦ by dsimp only [bnd]; positivity) fun M ↦ by
        have hcongr : ∑ n ∈ Finset.range M, bnd n =
            ∑ n ∈ Finset.range M, ((arithPoly (1 : ℕ) r t M).coeff n : ℝ) * ‖q‖ ^ n :=
          Finset.sum_congr rfl fun n hn ↦ by
            dsimp only [bnd]; rw [coeff_arithPoly_eq_of_lt (1 : ℕ) hr ht (Finset.mem_range.mp hn)]
        rw [hcongr]; exact sum_coeff_arithPoly_one_le_exp hr ht (norm_nonneg q) hq M M
  have hnorm_le : ∀ N n : ℕ,
      ‖(((arithPoly (-1 : ℤ) r t N).coeff n : ℤ) : ℂ) * q ^ n‖ ≤ bnd n := fun N n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
    have h1 : ((arithPoly (-1 : ℤ) r t N).coeff n).natAbs ≤
        (arithPoly (1 : ℕ) r t (n + 1)).coeff n :=
      (natAbs_coeff_arithPoly_le r t N n).trans (by
        rcases le_or_gt N (n + 1) with h | h
        · exact coeff_arithPoly_one_mono h
        · rw [coeff_arithPoly_eq_of_lt (1 : ℕ) hr ht (by omega : n < N)])
    dsimp only [bnd]; gcongr
  have hlim_sum : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) : ℤ) : ℂ) *
        q ^ n‖ :=
    hbnd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [coeff_tprod_sub_eq_arithPoly hr ht (Nat.lt_succ_self n)]; exact hnorm_le (n + 1) n
  refine ⟨hlim_sum, ?_⟩
  have htend_tsum : Filter.Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (((arithPoly (-1 : ℤ) r t N).coeff n : ℤ) : ℂ) * q ^ n)
      Filter.atTop (nhds (∑' n : ℕ, ((PowerSeries.coeff n
        (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) : ℤ) : ℂ) * q ^ n)) :=
    tendsto_tsum_of_dominated_convergence hbnd_sum (fun n ↦ tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop n] with N hN
      rw [coeff_tprod_sub_eq_arithPoly hr ht hN])) (Filter.Eventually.of_forall hnorm_le)
  have htend_prod : Filter.Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (((arithPoly (-1 : ℤ) r t N).coeff n : ℤ) : ℂ) * q ^ n)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ r) (q ^ t))) := by
    have heq : ∀ N : ℕ,
        (∑' n : ℕ, (((arithPoly (-1 : ℤ) r t N).coeff n : ℤ) : ℂ) * q ^ n) =
          TauCeti.qPochhammer (q ^ r) (q ^ t) N := fun N ↦ by
      have hmap : Polynomial.map (Int.castRingHom ℂ) (arithPoly (-1 : ℤ) r t N) =
          arithPoly (-1 : ℂ) r t N := by simp [arithPoly, Polynomial.map_prod]
      have hcast : ∀ n : ℕ, (((arithPoly (-1 : ℤ) r t N).coeff n : ℤ) : ℂ) =
          (arithPoly (-1 : ℂ) r t N).coeff n := fun n ↦ by rw [← hmap, Polynomial.coeff_map]; rfl
      simp_rw [hcast]
      rw [tsum_coeff_poly, arithPoly, Polynomial.eval_prod, TauCeti.qPochhammer_def]
      exact Finset.prod_congr rfl fun k _ ↦ by
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [pow_add, pow_mul, mul_comm (q ^ r)]; ring
    simp_rw [heq]; exact TauCeti.tendsto_qPochhammer (norm_pow_lt_one_of_pos' hq ht) (q ^ r)
  rw [← tendsto_nhds_unique htend_tsum htend_prod]; exact hlim_sum.of_norm.hasSum

private def arithWeight (r t : ℕ) (m : ℕ) : ℕ := if m % t = r then 1 else 0

private lemma hasPolyWeightGrowth_arithWeight (r t : ℕ) :
    Combinatorics.HasPolyWeightGrowth (arithWeight r t) :=
  (Combinatorics.hasPolyWeightGrowth_iff _).mpr
    ⟨1, 0, fun m _ ↦ by dsimp only [arithWeight]; split_ifs <;> simp⟩

private lemma prod_range_mul_arith_eq {M : Type*} [CommMonoid M] {r t : ℕ}
    (hr0 : 0 < r) (hrt : r < t) (N : ℕ) (f : ℕ → M) :
    (∏ m ∈ Finset.range (t * N), f (m + 1) ^ arithWeight r t (m + 1)) =
      ∏ k ∈ Finset.range N, f (t * k + r) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (t * N)) (fun m ↦ (m + 1) % t = r),
    Finset.prod_eq_one (s := (Finset.range (t * N)).filter (fun m ↦ ¬ (m + 1) % t = r))
      fun m hm ↦ by simp [arithWeight, (Finset.mem_filter.mp hm).2], mul_one]
  refine Finset.prod_bij (fun m _ ↦ (m + 1) / t) ?_ ?_ ?_ ?_
  · intro m hm; obtain ⟨hmr, hmod⟩ := Finset.mem_filter.mp hm; rw [Finset.mem_range] at hmr ⊢
    have hdiv := Nat.div_add_mod (m + 1) t; rw [hmod] at hdiv; nlinarith
  · intro m₁ hm₁ m₂ hm₂ heq
    have hsum : m₁ + 1 = m₂ + 1 := by
      rw [← Nat.div_add_mod (m₁ + 1) t, ← Nat.div_add_mod (m₂ + 1) t, heq,
        (Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2]
    omega
  · intro k hk; rw [Finset.mem_range] at hk
    have hle : t * k + r ≤ t * N := by have : k + 1 ≤ N := hk; nlinarith
    refine ⟨t * k + r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [show t * k + r - 1 + 1 = r + t * k by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hrt]
    · rw [show t * k + r - 1 + 1 = r + t * k by omega, Nat.add_mul_div_left _ _ (hr0.trans hrt),
        Nat.div_eq_of_lt hrt, zero_add]
  · intro m hm; have hmod := (Finset.mem_filter.mp hm).2
    have hd : t * ((m + 1) / t) + r = m + 1 := by
      have := Nat.div_add_mod (m + 1) t; rwa [hmod] at this
    simp [arithWeight, hmod, hd]

private lemma weightedPartitionSeries_arithWeight_eq_inverse {r t : ℕ}
    (hr0 : 0 < r) (hrt : r < t) :
    PowerSeries.weightedPartitionSeries ℤ (arithWeight r t) =
      Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) := by
  have ht0 : 0 < t := hr0.trans hrt
  have hmul : PowerSeries.weightedPartitionSeries ℤ (arithWeight r t) *
      (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) = 1 := by
    ext n
    have hle : n ≤ t * (n + 1) := by nlinarith
    let u : ℕ → ℤ⟦X⟧ := fun m ↦
      if hm : m = 0 then 1 else (((PowerSeries.oneSubXPowUnit ℤ m hm)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
    set WN : ℤ⟦X⟧ := ∏ k ∈ Finset.range (n + 1), u (t * k + r)
    have hW_eq : ∀ j ≤ n,
        PowerSeries.coeff j (PowerSeries.weightedPartitionSeries ℤ (arithWeight r t)) =
          PowerSeries.coeff j WN := fun j hj ↦ by
      rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ) (arithWeight r t)
        (N := t * (n + 1)) (by omega)]
      congr 1
      have hterm : ∀ m ∈ Finset.range (t * (n + 1)),
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
              arithWeight r t (m + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
            u (m + 1) ^ arithWeight r t (m + 1) := fun m _ ↦ by simp [u]
      rw [Finset.prod_congr rfl hterm, prod_range_mul_arith_eq hr0 hrt (n + 1) u]
    have hmul_eq : PowerSeries.coeff n
          (PowerSeries.weightedPartitionSeries ℤ (arithWeight r t) *
            ∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) =
        PowerSeries.coeff n (WN * (arithPoly (-1 : ℤ) r t (n + 1) : ℤ⟦X⟧)) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      rw [hW_eq ij.1 (by omega), coeff_tprod_sub_eq_arithPoly hr0 ht0 (N := n + 1) (by omega),
        Polynomial.coeff_coe]
    have hWNPN : WN * (arithPoly (-1 : ℤ) r t (n + 1) : ℤ⟦X⟧) = 1 := by
      rw [arithPoly_neg_one_coe]; dsimp only [WN]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hne : t * k + r ≠ 0 := by omega
      simp only [u, dite_eq_right hne]
      rw [← PowerSeries.val_oneSubXPowUnit (R := ℤ) (t * k + r) hne, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
    rw [hmul_eq, hWNPN]
  calc PowerSeries.weightedPartitionSeries ℤ (arithWeight r t)
      = PowerSeries.weightedPartitionSeries ℤ (arithWeight r t) *
          ((∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) *
            Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r)))) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_tprod_one_sub_X_pow_arith hr0 ht0), mul_one]
    _ = Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) := by
        rw [← mul_assoc, hmul, one_mul]

private lemma hasSum_and_summable_norm_inverse_tprod_one_sub {r t : ℕ}
    (hr0 : 0 < r) (hrt : r < t) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n
            (Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r)))) : ℤ) : ℂ) *
          q ^ n‖) ∧
      HasSum (fun n : ℕ ↦
          ((PowerSeries.coeff n
              (Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r)))) : ℤ) : ℂ) *
            q ^ n)
        (TauCeti.qPochhammerInf (q ^ r) (q ^ t))⁻¹ := by
  have ht0 : 0 < t := hr0.trans hrt
  rw [← weightedPartitionSeries_arithWeight_eq_inverse hr0 hrt]
  have hpoly := hasPolyWeightGrowth_arithWeight r t
  have hcoeff : ∀ n : ℕ,
      ((PowerSeries.coeff n (PowerSeries.weightedPartitionSeries ℤ (arithWeight r t)) : ℤ) : ℂ) =
        (Combinatorics.weightedPartitionCount (arithWeight r t) n : ℂ) := fun n ↦ by
    rw [PowerSeries.coeff_weightedPartitionSeries, Int.cast_natCast]
  simp_rw [hcoeff]
  have hnorm_sum := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow hpoly hq
  refine ⟨hnorm_sum, ?_⟩
  have htend1 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range (t * N),
        ((1 - q ^ (m + 1)) ^ arithWeight r t (m + 1))⁻¹)
      Filter.atTop
      (nhds (∑' n : ℕ, (Combinatorics.weightedPartitionCount (arithWeight r t) n : ℂ) * q ^ n)) :=
    (Combinatorics.hasProd_complex_weightedPartitionCount hpoly hq).tendsto_prod_nat.comp
      (Filter.tendsto_id.const_mul_atTop' (by exact_mod_cast ht0))
  have hrew : ∀ N : ℕ,
      (∏ m ∈ Finset.range (t * N), ((1 - q ^ (m + 1)) ^ arithWeight r t (m + 1))⁻¹) =
        (TauCeti.qPochhammer (q ^ r) (q ^ t) N)⁻¹ := fun N ↦ by
    have h1 : (∏ m ∈ Finset.range (t * N), ((1 - q ^ (m + 1)) ^ arithWeight r t (m + 1))⁻¹) =
        ∏ m ∈ Finset.range (t * N), (1 - q ^ (m + 1))⁻¹ ^ arithWeight r t (m + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ by rw [inv_pow]
    rw [h1, prod_range_mul_arith_eq hr0 hrt N (fun m ↦ (1 - q ^ m)⁻¹), Finset.prod_inv_distrib,
      TauCeti.qPochhammer_def]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_add, pow_mul, mul_comm]
  simp_rw [hrew] at htend1
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_pow_lt_one_of_pos' hq ht0) (norm_pow_lt_one_of_pos' hq hr0)
  rw [← tendsto_nhds_unique htend1
    ((TauCeti.tendsto_qPochhammer (norm_pow_lt_one_of_pos' hq ht0) (q ^ r)).inv₀ hne)]
  exact hnorm_sum.of_norm.hasSum

private lemma hasSum_and_summable_norm_mul {f g : ℤ⟦X⟧} {q F G : ℂ}
    (hf_norm : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℂ) * q ^ n‖)
    (hf : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n f : ℤ) : ℂ) * q ^ n) F)
    (hg_norm : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℂ) * q ^ n‖)
    (hg : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n g : ℤ) : ℂ) * q ^ n) G) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * q ^ n) (F * G) := by
  let a : ℕ → ℂ := fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℂ) * q ^ n
  let b : ℕ → ℂ := fun n ↦ ((PowerSeries.coeff n g : ℤ) : ℂ) * q ^ n
  have hterm : ∀ n : ℕ, ((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n ↦ by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by
      dsimp only [a, b]; rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  have hfg_norm : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * q ^ n‖ := by
    simp_rw [hterm]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm
  refine ⟨hfg_norm, ?_⟩
  have htsum : (∑' n : ℕ, ((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * q ^ n) = F * G := by
    rw [← hf.tsum_eq, ← hg.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm]
    exact tsum_congr hterm
  rw [← htsum]; exact hfg_norm.of_norm.hasSum

private lemma ring_inverse_mul_comm {R : Type*} [CommRing R] {x y : R}
    (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x * y) = Ring.inverse x * Ring.inverse y := by
  calc Ring.inverse (x * y)
      = Ring.inverse (x * y) * ((x * y) * (Ring.inverse x * Ring.inverse y)) := by
        rw [show (x * y) * (Ring.inverse x * Ring.inverse y) =
            (x * Ring.inverse x) * (y * Ring.inverse y) by ring,
          Ring.mul_inverse_cancel _ hx, Ring.mul_inverse_cancel _ hy, one_mul, mul_one]
    _ = Ring.inverse x * Ring.inverse y := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (hx.mul hy), one_mul]

private lemma hasSum_and_summable_norm_qPochhammerPairRatioSeries {a b t : ℕ}
    (ha0 : 0 < a) (hat : a < t) (hb0 : 0 < b) (hbt : b < t) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n (qPochhammerPairRatioSeries a b t) : ℤ) : ℂ) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦
          ((PowerSeries.coeff n (qPochhammerPairRatioSeries a b t) : ℤ) : ℂ) * q ^ n)
        ((TauCeti.qPochhammerInf (q ^ a) (q ^ t) * TauCeti.qPochhammerInf (q ^ (t - a)) (q ^ t)) /
          (TauCeti.qPochhammerInf (q ^ b) (q ^ t) *
            TauCeti.qPochhammerInf (q ^ (t - b)) (q ^ t))) := by
  have ht0 : 0 < t := ha0.trans hat
  obtain ⟨ha1_n, ha1⟩ := hasSum_and_summable_norm_tprod_one_sub ha0 ht0 hq
  obtain ⟨ha2_n, ha2⟩ := hasSum_and_summable_norm_tprod_one_sub (Nat.sub_pos_of_lt hat) ht0 hq
  obtain ⟨hnum_n, hnum⟩ := hasSum_and_summable_norm_mul ha1_n ha1 ha2_n ha2
  obtain ⟨hb1_n, hb1⟩ := hasSum_and_summable_norm_inverse_tprod_one_sub hb0 hbt hq
  obtain ⟨hb2_n, hb2⟩ := hasSum_and_summable_norm_inverse_tprod_one_sub
    (Nat.sub_pos_of_lt hbt) (Nat.sub_lt ht0 hb0) hq
  obtain ⟨hden_n, hden⟩ := hasSum_and_summable_norm_mul hb1_n hb1 hb2_n hb2
  have hinv_eq : Ring.inverse (qPochhammerPairSeries b t) =
      Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + b))) *
        Ring.inverse (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + (t - b)))) := by
    rw [qPochhammerPairSeries_def]
    exact ring_inverse_mul_comm (isUnit_tprod_one_sub_X_pow_arith hb0 ht0)
      (isUnit_tprod_one_sub_X_pow_arith (Nat.sub_pos_of_lt hbt) ht0)
  rw [qPochhammerPairRatioSeries_def, qPochhammerPairSeries_def, hinv_eq]
  obtain ⟨hsn, hs⟩ := hasSum_and_summable_norm_mul hnum_n hnum hden_n hden
  exact ⟨hsn, by simpa only [div_eq_mul_inv, mul_inv] using hs⟩

/-- General analytic evaluation bridge: for `0 < a < t`, `0 < b < t`, and `q : ℂ` with `‖q‖ < 1`,
`qPochhammerPairRatioSeries a b t` converges absolutely to
$(q^a, q^{t-a}; q^t)_\infty / (q^b, q^{t-b}; q^t)_\infty$. -/
theorem hasSum_qPochhammerPairRatioSeries {a b t : ℕ}
    (ha0 : 0 < a) (hat : a < t) (hb0 : 0 < b) (hbt : b < t) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (qPochhammerPairRatioSeries a b t) : ℤ) : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ a) (q ^ t) * TauCeti.qPochhammerInf (q ^ (t - a)) (q ^ t)) /
        (TauCeti.qPochhammerInf (q ^ b) (q ^ t) * TauCeti.qPochhammerInf (q ^ (t - b)) (q ^ t))) :=
  (hasSum_and_summable_norm_qPochhammerPairRatioSeries ha0 hat hb0 hbt hq).2

/-- Absolute summability of `qPochhammerPairRatioSeries a b t` evaluated at `q : ℂ` (`‖q‖ < 1`). -/
theorem summable_norm_qPochhammerPairRatioSeries {a b t : ℕ}
    (ha0 : 0 < a) (hat : a < t) (hb0 : 0 < b) (hbt : b < t) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (qPochhammerPairRatioSeries a b t) : ℤ) : ℂ) * q ^ n‖ :=
  (hasSum_and_summable_norm_qPochhammerPairRatioSeries ha0 hat hb0 hbt hq).1

/-- Analytic evaluation bridge for $1/S_1^*(q) = \sum_{n=0}^\infty \alpha_n q^n$. -/
theorem hasSum_invS1StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (alphaCoeff n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 14)) /
        (TauCeti.qPochhammerInf (q ^ 3) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 14))) := by
  simp only [alphaCoeff_def, invS1StarSeries_def]
  exact hasSum_qPochhammerPairRatioSeries (a := 4) (b := 3) (t := 14)
    (by decide) (by decide) (by decide) (by decide) hq

/-- `tsum` form of the analytic bridge for $1/S_1^*(q)$. -/
theorem tsum_invS1StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (alphaCoeff n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 14)) /
        (TauCeti.qPochhammerInf (q ^ 3) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 14)) :=
  (hasSum_invS1StarSeries hq).tsum_eq

/-- Analytic evaluation bridge for $S_2^*(q) = \sum_{n=0}^\infty \beta_n q^n$. -/
theorem hasSum_S2StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (betaCoeff n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 12) (q ^ 14)) /
        (TauCeti.qPochhammerInf (q ^ 5) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 14))) := by
  simp only [betaCoeff_def, S2StarSeries_def]
  exact hasSum_qPochhammerPairRatioSeries (a := 2) (b := 5) (t := 14)
    (by decide) (by decide) (by decide) (by decide) hq

/-- `tsum` form of the analytic bridge for $S_2^*(q)$. -/
theorem tsum_S2StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (betaCoeff n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 12) (q ^ 14)) /
        (TauCeti.qPochhammerInf (q ^ 5) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 9) (q ^ 14)) :=
  (hasSum_S2StarSeries hq).tsum_eq

/-- Analytic evaluation bridge for $1/S_3^*(q) = \sum_{n=0}^\infty \gamma_n q^n$. -/
theorem hasSum_invS3StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (gammaCoeff n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 6) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 14)) /
        (TauCeti.qPochhammerInf q (q ^ 14) * TauCeti.qPochhammerInf (q ^ 13) (q ^ 14))) := by
  simp only [gammaCoeff_def, invS3StarSeries_def]
  simpa only [pow_one] using hasSum_qPochhammerPairRatioSeries (a := 6) (b := 1) (t := 14)
    (by decide) (by decide) (by decide) (by decide) hq

/-- `tsum` form of the analytic bridge for $1/S_3^*(q)$. -/
theorem tsum_invS3StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gammaCoeff n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 6) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 14)) /
        (TauCeti.qPochhammerInf q (q ^ 14) * TauCeti.qPochhammerInf (q ^ 13) (q ^ 14)) :=
  (hasSum_invS3StarSeries hq).tsum_eq

/-- Analytic evaluation bridge for $V_1^*(q) = \sum_{n=0}^\infty \alpha'_n q^n$. -/
theorem hasSum_V1StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (alphaPrimeCoeff n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf q (q ^ 28) * TauCeti.qPochhammerInf (q ^ 27) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 13) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 28))) := by
  simp only [alphaPrimeCoeff_def, V1StarSeries_def]
  simpa only [pow_one] using hasSum_qPochhammerPairRatioSeries (a := 1) (b := 13) (t := 28)
    (by decide) (by decide) (by decide) (by decide) hq

/-- `tsum` form of the analytic bridge for $V_1^*(q)$. -/
theorem tsum_V1StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (alphaPrimeCoeff n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf q (q ^ 28) * TauCeti.qPochhammerInf (q ^ 27) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 13) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 15) (q ^ 28)) :=
  (hasSum_V1StarSeries hq).tsum_eq

/-- Analytic evaluation bridge for $V_2^*(q) = \sum_{n=0}^\infty \beta'_n q^n$. -/
theorem hasSum_V2StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (betaPrimeCoeff n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 3) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 25) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 11) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 17) (q ^ 28))) := by
  simp only [betaPrimeCoeff_def, V2StarSeries_def]
  exact hasSum_qPochhammerPairRatioSeries (a := 3) (b := 11) (t := 28)
    (by decide) (by decide) (by decide) (by decide) hq

/-- `tsum` form of the analytic bridge for $V_2^*(q)$. -/
theorem tsum_V2StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (betaPrimeCoeff n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 3) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 25) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 11) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 17) (q ^ 28)) :=
  (hasSum_V2StarSeries hq).tsum_eq

/-- Analytic evaluation bridge for $V_3^*(q) = \sum_{n=0}^\infty \gamma'_n q^n$. -/
theorem hasSum_V3StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (gammaPrimeCoeff n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 5) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 23) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 9) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 19) (q ^ 28))) := by
  simp only [gammaPrimeCoeff_def, V3StarSeries_def]
  exact hasSum_qPochhammerPairRatioSeries (a := 5) (b := 9) (t := 28)
    (by decide) (by decide) (by decide) (by decide) hq

/-- `tsum` form of the analytic bridge for $V_3^*(q)$. -/
theorem tsum_V3StarSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gammaPrimeCoeff n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 5) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 23) (q ^ 28)) /
        (TauCeti.qPochhammerInf (q ^ 9) (q ^ 28) * TauCeti.qPochhammerInf (q ^ 19) (q ^ 28)) :=
  (hasSum_V3StarSeries hq).tsum_eq

private lemma qPochhammerInf_pow56_ne_zero {r : ℂ} (hr1 : ‖r‖ < 1) {k : ℕ} (hk : 0 < k) :
    TauCeti.qPochhammerInf (r ^ k) (r ^ 56) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_pow_lt_one_of_pos' hr1 (by decide)) (norm_pow_lt_one_of_pos' hr1 hk)

/-- Relation $r / S_1(r^4) = \sum_{n=0}^\infty \alpha_n (r^4)^n$ for $r \ne 0$,
$\lVert r \rVert < 1$. -/
theorem div_S1Root_eq_tsum_alphaCoeff {r : ℂ} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    r / S1Root r = ∑' n : ℕ, (alphaCoeff n : ℂ) * (r ^ 4) ^ n := by
  rw [tsum_invS1StarSeries (norm_pow_lt_one_of_pos' hr1 (by decide)), S1Root_def]
  simp only [show ∀ k : ℕ, (r ^ 4) ^ k = r ^ (4 * k) from fun k ↦ by rw [← pow_mul]]
  field_simp [hr0, qPochhammerInf_pow56_ne_zero hr1 (k := 12) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 44) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 16) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 40) (by decide)]

/-- Relation $S_2(r^4) / r^3 = \sum_{n=0}^\infty \beta_n (r^4)^n$ for $r \ne 0$,
$\lVert r \rVert < 1$. -/
theorem S2Root_div_eq_tsum_betaCoeff {r : ℂ} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    S2Root r / r ^ 3 = ∑' n : ℕ, (betaCoeff n : ℂ) * (r ^ 4) ^ n := by
  rw [tsum_S2StarSeries (norm_pow_lt_one_of_pos' hr1 (by decide)), S2Root_def]
  simp only [show ∀ k : ℕ, (r ^ 4) ^ k = r ^ (4 * k) from fun k ↦ by rw [← pow_mul]]
  field_simp [pow_ne_zero 3 hr0, qPochhammerInf_pow56_ne_zero hr1 (k := 20) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 36) (by decide)]

/-- Relation $r^5 / S_3(r^4) = \sum_{n=0}^\infty \gamma_n (r^4)^n$ for $r \ne 0$,
$\lVert r \rVert < 1$. -/
theorem div_S3Root_eq_tsum_gammaCoeff {r : ℂ} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) :
    r ^ 5 / S3Root r = ∑' n : ℕ, (gammaCoeff n : ℂ) * (r ^ 4) ^ n := by
  rw [tsum_invS3StarSeries (norm_pow_lt_one_of_pos' hr1 (by decide)), S3Root_def]
  simp only [show ∀ k : ℕ, (r ^ 4) ^ k = r ^ (4 * k) from fun k ↦ by rw [← pow_mul]]
  field_simp [pow_ne_zero 5 hr0, qPochhammerInf_pow56_ne_zero hr1 (k := 4) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 52) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 24) (by decide),
    qPochhammerInf_pow56_ne_zero hr1 (k := 32) (by decide)]

/-- Relation $V_1(q) / q^3 = \sum_{n=0}^\infty \alpha'_n q^n$ for $q \ne 0$,
$\lVert q \rVert < 1$. -/
theorem V1_div_eq_tsum_alphaPrimeCoeff {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    V1 q / q ^ 3 = ∑' n : ℕ, (alphaPrimeCoeff n : ℂ) * q ^ n := by
  rw [tsum_V1StarSeries hq1, V1_def, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 hq0)]

/-- Relation $V_2(q) / q^2 = \sum_{n=0}^\infty \beta'_n q^n$ for $q \ne 0$,
$\lVert q \rVert < 1$. -/
theorem V2_div_eq_tsum_betaPrimeCoeff {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    V2 q / q ^ 2 = ∑' n : ℕ, (betaPrimeCoeff n : ℂ) * q ^ n := by
  rw [tsum_V2StarSeries hq1, V2_def, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq0)]

/-- Relation $V_3(q) / q = \sum_{n=0}^\infty \gamma'_n q^n$ for $q \ne 0$,
$\lVert q \rVert < 1$. -/
theorem V3_div_eq_tsum_gammaPrimeCoeff {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    V3 q / q = ∑' n : ℕ, (gammaPrimeCoeff n : ℂ) * q ^ n := by
  rw [tsum_V3StarSeries hq1, V3_def, mul_div_assoc, mul_div_cancel_left₀ _ hq0]

end AnalyticBridges

/-! ### Part 3: Equations `\eqref{p1}`, Repaired `\eqref{diss}`, and Counterexample -/

section DissectionOrder14

private lemma tendsto_finset_prod_complex {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {l : ι → ℂ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ s, f i n) Filter.atTop (nhds (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma qPochhammerInf_eq_prod_range {a q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    TauCeti.qPochhammerInf a q =
      ∏ r ∈ Finset.range m, TauCeti.qPochhammerInf (a * q ^ r) (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one_of_pos' hq hm
  have htend1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer a q (m * N))
      Filter.atTop (nhds (TauCeti.qPochhammerInf a q)) :=
    (TauCeti.tendsto_qPochhammer hq a).comp
      (Filter.tendsto_id.const_mul_atTop' (by exact_mod_cast hm))
  have htend2 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) N)
      Filter.atTop (nhds (∏ r ∈ Finset.range m, TauCeti.qPochhammerInf (a * q ^ r) (q ^ m))) :=
    tendsto_finset_prod_complex _ fun r _ ↦ TauCeti.tendsto_qPochhammer hqm (a * q ^ r)
  have hfin : ∀ N : ℕ, TauCeti.qPochhammer a q (m * N) =
      ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) N := fun N ↦ by
    simp only [TauCeti.qPochhammer_def]; rw [Finset.prod_comm, ← Finset.prod_product']
    refine Finset.prod_bij (fun k _ ↦ (k / m, k % m)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hk),
        Finset.mem_range.mpr (Nat.mod_lt k hm)⟩
    · intro k₁ _ k₂ _ heq
      have hf : k₁ / m = k₂ / m := congrArg Prod.fst heq
      have hs : k₁ % m = k₂ % m := congrArg Prod.snd heq
      rw [← Nat.div_add_mod k₁ m, ← Nat.div_add_mod k₂ m, hf, hs]
    · intro p hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨m * p.1 + p.2, Finset.mem_range.mpr (by nlinarith), ?_⟩
      ext <;> dsimp only
      · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hp.2, add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
    · intro k _; dsimp only; rw [mul_assoc, ← pow_mul, ← pow_add, add_comm (k % m), Nat.div_add_mod]
  simp_rw [hfin] at htend1; exact tendsto_nhds_unique htend1 htend2

/-- The 7-dissection obtained by setting $t = 14$, $r = 3$, $s = 7$, $p = 7$ in the
Andrews--Bressoud $p$-dissection identity for $0 < \lVert q \rVert < 1$. -/
theorem eq_p1_dissection {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let P : ℕ → ℂ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
    (TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 2 * TauCeti.qPochhammerInf (q ^ 10) (q ^ 14) *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 14)) /
      (TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 14)) =
      (P 98 ^ 2 * P 28 * P 70) / (P 7 * P 91 * P 21 * P 77) +
      q ^ 3 * ((P 98 ^ 2 * P 42 * P 56) / (P 21 * P 77 * P 21 * P 77)) +
      q ^ 6 * ((P 98 ^ 2 * P 56 * P 42) / (P 35 * P 63 * P 21 * P 77)) +
      q ^ 9 * ((P 98 ^ 2 * P 70 * P 28) / (P 49 * P 49 * P 21 * P 77)) +
      q ^ 12 * ((P 98 ^ 2 * P 84 * P 14) / (P 63 * P 35 * P 21 * P 77)) +
      q ^ 15 * ((P 98 ^ 2 * P 98 * TauCeti.qPochhammerInf (q ^ (0 : ℤ)) (q ^ 98)) /
        (P 77 * P 21 * P 21 * P 77)) +
      q ^ 18 * ((P 98 ^ 2 * P 112 * TauCeti.qPochhammerInf (q ^ (-14 : ℤ)) (q ^ 98)) /
        (P 91 * P 7 * P 21 * P 77)) := by
  intro P
  have h := tsum_andrewsBressoud_dissection hq0 hq1 (p := 7) (t := 14) (r := 3) (s := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0 : TauCeti.qPochhammerInf (q ^ (0 : ℤ)) (q ^ 98) = 0 := by
    rw [zpow_zero, TauCeti.qPochhammerInf_one_left]
  have hm14 : q ^ (-14 : ℤ) = (q ^ 14)⁻¹ := by
    rw [zpow_neg, show (14 : ℤ) = ((14 : ℕ) : ℤ) by rfl, zpow_natCast]
  rw [h0, mul_zero, zero_div, mul_zero, add_zero, hm14]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h; exact h

/-- First five terms ($j = 0, 1, 2, 3, 4$) in the simplified 7-dissection of
$\sum_{n=0}^\infty \alpha_n q^n$. -/
noncomputable def alphaDissectionMainTerms (q : ℂ) : ℂ :=
  let P : ℕ → ℂ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
  (P 7 * P 21 * P 77 * P 91 * (P 35 * P 49 * P 63) ^ 2) /
    (P 28 * P 70 * (P 14 * P 42 * P 56 * P 84) ^ 2) +
  q ^ 3 * ((P 7 * P 35 * P 49 * P 63 * P 91) ^ 2 /
    (P 42 * P 56 * (P 14 * P 28 * P 70 * P 84) ^ 2)) +
  q ^ 6 * ((P 21 * P 35 * P 63 * P 77 * (P 7 * P 49 * P 91) ^ 2) /
    (P 42 * P 56 * (P 14 * P 28 * P 70 * P 84) ^ 2)) +
  q ^ 9 * ((P 21 * P 77 * (P 7 * P 35 * P 63 * P 91) ^ 2) /
    (P 28 * P 70 * (P 14 * P 42 * P 56 * P 84) ^ 2)) +
  q ^ 12 * ((P 21 * P 35 * P 63 * P 77 * (P 7 * P 49 * P 91) ^ 2) /
    (P 14 * P 84 * (P 28 * P 42 * P 56 * P 70) ^ 2))

/-- Defining expansion of `alphaDissectionMainTerms`. -/
theorem alphaDissectionMainTerms_def (q : ℂ) :
    alphaDissectionMainTerms q =
      let P : ℕ → ℂ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
      (P 7 * P 21 * P 77 * P 91 * (P 35 * P 49 * P 63) ^ 2) /
        (P 28 * P 70 * (P 14 * P 42 * P 56 * P 84) ^ 2) +
      q ^ 3 * ((P 7 * P 35 * P 49 * P 63 * P 91) ^ 2 /
        (P 42 * P 56 * (P 14 * P 28 * P 70 * P 84) ^ 2)) +
      q ^ 6 * ((P 21 * P 35 * P 63 * P 77 * (P 7 * P 49 * P 91) ^ 2) /
        (P 42 * P 56 * (P 14 * P 28 * P 70 * P 84) ^ 2)) +
      q ^ 9 * ((P 21 * P 77 * (P 7 * P 35 * P 63 * P 91) ^ 2) /
        (P 28 * P 70 * (P 14 * P 42 * P 56 * P 84) ^ 2)) +
      q ^ 12 * ((P 21 * P 35 * P 63 * P 77 * (P 7 * P 49 * P 91) ^ 2) /
        (P 14 * P 84 * (P 28 * P 42 * P 56 * P 70) ^ 2)) := by
  rfl

/-- Simplified 7-dissection of $\sum_{n=0}^\infty \alpha_n q^n$ for $0 < \lVert q \rVert < 1$,
with the $j = 5$ term vanishing and the $j = 6$ term carrying the negative sign $-q^4$ and exact
modulo-98 $q$-Pochhammer factors. -/
theorem eq_diss_repaired {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    let P : ℕ → ℂ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
    (∑' n : ℕ, (alphaCoeff n : ℂ) * q ^ n) =
      alphaDissectionMainTerms q -
      q ^ 4 * ((P 7 * P 21 * P 77 * P 91 * (P 35 * P 49 * P 63) ^ 2) /
        (P 14 * P 84 * (P 28 * P 42 * P 56 * P 70) ^ 2)) := by
  intro P
  have hqne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hq14 : ‖q ^ 14‖ < 1 := norm_pow_lt_one_of_pos' hq1 (by decide)
  have hq98 : ‖q ^ 98‖ < 1 := norm_pow_lt_one_of_pos' hq1 (by decide)
  have hne : ∀ k : ℕ, 0 < k → P k ≠ 0 := fun k hk ↦
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq98 (norm_pow_lt_one_of_pos' hq1 hk)
  have hne14k : ∀ k : ℕ, 0 < k → TauCeti.qPochhammerInf (q ^ k) (q ^ 14) ≠ 0 := fun k hk ↦
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq14 (norm_pow_lt_one_of_pos' hq1 hk)
  have hsplit7 : TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) =
      P 7 * P 21 * P 35 * P 49 * P 63 * P 77 * P 91 := by
    have h := qPochhammerInf_eq_prod_range (a := q ^ 7) hq14 (m := 7) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
    simpa only [P, ← pow_mul, ← pow_add] using h
  have hsplit14 : TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) =
      P 14 * P 28 * P 42 * P 56 * P 70 * P 84 * P 98 := by
    have h := qPochhammerInf_eq_prod_range (a := q ^ 14) hq14 (m := 7) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
    simpa only [P, ← pow_mul, ← pow_add] using h
  have h1m14_ne : 1 - q ^ 14 ≠ 0 := fun h0 ↦
    absurd (by rw [← sub_eq_zero.mp h0, norm_one] : ‖q ^ 14‖ = 1) hq14.ne
  have h112 : P 112 = P 14 / (1 - q ^ 14) := eq_div_of_mul_eq h1m14_ne (by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq98 (q ^ 14)
    rw [← pow_add] at h; rw [mul_comm, ← h])
  have hm14 : TauCeti.qPochhammerInf (q ^ (-14 : ℤ)) (q ^ 98) = (1 - q ^ (-14 : ℤ)) * P 84 := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq98 (q ^ (-14 : ℤ))
    rwa [show q ^ (-14 : ℤ) * q ^ 98 = q ^ 84 by
      rw [← zpow_natCast q 98, ← zpow_add₀ hqne0]; norm_num] at h
  have hprod_j6 : q ^ 18 * (P 112 * TauCeti.qPochhammerInf (q ^ (-14 : ℤ)) (q ^ 98)) =
      -(q ^ 4 * (P 14 * P 84)) := by
    rw [h112, hm14, show 1 - q ^ (-14 : ℤ) = -(q ^ 14)⁻¹ * (1 - q ^ 14) by
      rw [zpow_neg, show (14 : ℤ) = ((14 : ℕ) : ℤ) by rfl, zpow_natCast]
      field_simp [pow_ne_zero 14 hqne0]; ring]
    field_simp [h1m14_ne, pow_ne_zero 14 hqne0]
  set M : ℂ := TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) ^ 2 /
    TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 2
  have hM : M = (P 7 * P 21 * P 35 * P 49 * P 63 * P 77 * P 91) ^ 2 /
      (P 14 * P 28 * P 42 * P 56 * P 70 * P 84 * P 98) ^ 2 := by
    dsimp only [M]; rw [hsplit7, hsplit14]
  have hmul := congrArg (M * ·) (eq_p1_dissection hq0 hq1)
  have hlhs : M * ((TauCeti.qPochhammerInf (q ^ 14) (q ^ 14) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 14)) /
      (TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 14) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 14) * TauCeti.qPochhammerInf (q ^ 11) (q ^ 14))) =
      ∑' n : ℕ, (alphaCoeff n : ℂ) * q ^ n := by
    rw [tsum_invS1StarSeries hq1]; dsimp only [M]
    field_simp [hne14k 14 (by decide), hne14k 7 (by decide),
      hne14k 3 (by decide), hne14k 11 (by decide)]
  rw [← hlhs, hmul, zpow_zero, TauCeti.qPochhammerInf_one_left, mul_zero, zero_div, mul_zero,
    add_zero, alphaDissectionMainTerms_def, sub_eq_add_neg]
  dsimp only; simp only [mul_add]
  have h7 := hne 7 (by decide); have h14 := hne 14 (by decide); have h21 := hne 21 (by decide)
  have h28 := hne 28 (by decide); have h35 := hne 35 (by decide); have h42 := hne 42 (by decide)
  have h49 := hne 49 (by decide); have h56 := hne 56 (by decide); have h63 := hne 63 (by decide)
  have h70 := hne 70 (by decide); have h77 := hne 77 (by decide); have h84 := hne 84 (by decide)
  have h91 := hne 91 (by decide); have h98 := hne 98 (by decide)
  have h6 : M * (q ^ 18 * ((P 98 ^ 2 * P 112 * TauCeti.qPochhammerInf (q ^ (-14 : ℤ)) (q ^ 98)) /
        (P 91 * P 7 * P 21 * P 77))) =
      -(q ^ 4 * ((P 7 * P 21 * P 77 * P 91 * (P 35 * P 49 * P 63) ^ 2) /
        (P 14 * P 84 * (P 28 * P 42 * P 56 * P 70) ^ 2))) := by
    rw [show q ^ 18 * ((P 98 ^ 2 * P 112 * TauCeti.qPochhammerInf (q ^ (-14 : ℤ)) (q ^ 98)) /
        (P 91 * P 7 * P 21 * P 77)) =
      (P 98 ^ 2 * (q ^ 18 * (P 112 * TauCeti.qPochhammerInf (q ^ (-14 : ℤ)) (q ^ 98)))) /
        (P 91 * P 7 * P 21 * P 77) by ring, hprod_j6, hM]
    field_simp [h7, h14, h21, h28, h35, h42, h49, h56, h63, h70, h77, h84, h91, h98]
  rw [h6]; congr 1; rw [hM]
  have hfold : ∀ k : ℕ, TauCeti.qPochhammerInf (q ^ k) (q ^ 98) = P k := fun _ ↦ rfl
  rw [hfold 7, hfold 14, hfold 21, hfold 28, hfold 35, hfold 42, hfold 49, hfold 56, hfold 63,
    hfold 70, hfold 77, hfold 84, hfold 91, hfold 98]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · field_simp [h7, h14, h21, h28, h42, h56, h70, h77, h84, h91, h98]
  · field_simp [h14, h21, h28, h42, h56, h70, h77, h84, h98]
  · field_simp [h14, h21, h28, h35, h42, h56, h63, h70, h77, h84, h98]
  · field_simp [h14, h21, h28, h42, h49, h56, h70, h77, h84, h98]
  · field_simp [h14, h21, h28, h35, h42, h56, h63, h70, h77, h84, h98]

/-- Alternative 7-dissection expression whose sixth term has positive sign $+q^4$, omits
$(q^7, q^{21}, q^{77}, q^{91}; q^{98})_\infty$, and repeats $q^{84}$ in place of $q^{28}$. -/
noncomputable def printedDissRHS (q : ℂ) : ℂ :=
  let P : ℕ → ℂ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
  alphaDissectionMainTerms q +
    q ^ 4 * ((P 35 * P 49 * P 63) ^ 2 / (P 14 * P 84 * (P 42 * P 56 * P 70 * P 84) ^ 2))

/-- Defining formula of `printedDissRHS`. -/
theorem printedDissRHS_def (q : ℂ) :
    printedDissRHS q =
      let P : ℕ → ℂ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
      alphaDissectionMainTerms q + q ^ 4 *
        ((P 35 * P 49 * P 63) ^ 2 / (P 14 * P 84 * (P 42 * P 56 * P 70 * P 84) ^ 2)) := by rfl

private lemma qPochhammerInf_real_pos {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have han : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0]
  exact lt_of_le_of_ne (ge_of_tendsto' (TauCeti.tendsto_qPochhammer hqn a) fun m ↦
    (TauCeti.qPochhammer_pos ha1 hq0 hq1.le m).le)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn han).symm

private lemma qPochhammerInf_ofReal (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1 := TauCeti.tendsto_qPochhammer (by simpa [Complex.norm_real] using hqn : ‖(q : ℂ)‖ < 1) a
  have hfin : TauCeti.qPochhammer (a : ℂ) (q : ℂ) =
      (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) := funext fun m ↦
    (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  rw [hfin] at h1
  exact tendsto_nhds_unique h1 ((Complex.continuous_ofReal.tendsto _).comp
    (TauCeti.tendsto_qPochhammer hqn a))

/-- Counterexample family showing that `printedDissRHS q` differs from
$\sum_{n=0}^\infty \alpha_n q^n$ for every real $0 < q < 1$. -/
theorem printedDissRHS_ne_tsum_alphaCoeff_of_real_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, (alphaCoeff n : ℂ) * (q : ℂ) ^ n) ≠ printedDissRHS (q : ℂ) := by
  have hqc0 : 0 < ‖(q : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq0
  have hqc1 : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  intro heq
  have hdiff : printedDissRHS (q : ℂ) - ∑' n : ℕ, (alphaCoeff n : ℂ) * (q : ℂ) ^ n = 0 :=
    sub_eq_zero.mpr heq.symm
  rw [printedDissRHS_def, eq_diss_repaired hqc0 hqc1] at hdiff; dsimp only at hdiff
  rw [show ∀ x y z : ℂ, (x + y) - (x - z) = y + z from fun _ _ _ ↦ by ring] at hdiff
  have hq98_0 : 0 ≤ q ^ 98 := pow_nonneg hq0.le 98
  have hq98_1 : q ^ 98 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  set P : ℕ → ℝ := fun k ↦ TauCeti.qPochhammerInf (q ^ k) (q ^ 98)
  have hcast : ∀ k : ℕ, TauCeti.qPochhammerInf ((q : ℂ) ^ k) ((q : ℂ) ^ 98) = (P k : ℂ) :=
    fun k ↦ by
      dsimp only [P]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, qPochhammerInf_ofReal _ _ hq98_0 hq98_1]
  have hpos : ∀ k : ℕ, 0 < k → 0 < P k := fun k hk ↦
    qPochhammerInf_real_pos (pow_nonneg hq0.le k) (pow_lt_one₀ hq0.le hq1 hk.ne') hq98_0 hq98_1
  simp only [hcast] at hdiff
  have hre := congrArg Complex.re hdiff
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_add, Complex.ofReal_re, Complex.zero_re] at hre
  have h14 := hpos 14 (by decide); have h28 := hpos 28 (by decide); have h35 := hpos 35 (by decide)
  have h42 := hpos 42 (by decide); have h49 := hpos 49 (by decide); have h56 := hpos 56 (by decide)
  have h63 := hpos 63 (by decide); have h70 := hpos 70 (by decide); have h84 := hpos 84 (by decide)
  have hp1 : 0 < q ^ 4 * ((P 35 * P 49 * P 63) ^ 2 /
      (P 14 * P 84 * (P 42 * P 56 * P 70 * P 84) ^ 2)) := by positivity
  have h7 := hpos 7 (by decide); have h21 := hpos 21 (by decide)
  have h77 := hpos 77 (by decide); have h91 := hpos 91 (by decide)
  have hp2 : 0 < q ^ 4 * ((P 7 * P 21 * P 77 * P 91 * (P 35 * P 49 * P 63) ^ 2) /
      (P 14 * P 84 * (P 28 * P 42 * P 56 * P 70) ^ 2)) := by positivity
  linarith

/-- Explicit counterexample at $q = 1/2$ showing that `printedDissRHS (1 / 2)` differs from
$\sum_{n=0}^\infty \alpha_n (1 / 2)^n$. -/
theorem printedDissRHS_half_ne_tsum_alphaCoeff :
    (∑' n : ℕ, (alphaCoeff n : ℂ) * (1 / 2 : ℂ) ^ n) ≠ printedDissRHS (1 / 2 : ℂ) := by
  simpa using printedDissRHS_ne_tsum_alphaCoeff_of_real_pos (q := 1 / 2) (by norm_num) (by norm_num)

end DissectionOrder14

/-! ### Part 4: Theorem 3.3 — All Six Vanishing-Coefficient Results -/

section VanishingTheorems

private lemma powerSeries_coeff_eq_zero_of_hasSum_zero {a : ℕ → ℂ}
    (hnorm : Summable fun n : ℕ ↦ ‖a n‖ * (1 / 2 : ℝ) ^ n)
    (hzero : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) 0) :
    ∀ n : ℕ, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    by_contra hN_ne
    have hN_pos : 0 < ‖a N‖ := norm_pos_iff.mpr hN_ne
    have hshift_norm : Summable fun m : ℕ ↦ ‖a (m + N + 1)‖ * (1 / 2 : ℝ) ^ (m + 1) := by
      refine (((summable_nat_add_iff (N + 1)).mpr hnorm).mul_left ((2 : ℝ) ^ N)).congr fun m ↦ ?_
      rw [show m + (N + 1) = N + (m + 1) by omega, pow_add]
      calc (2 : ℝ) ^ N * (‖a (N + (m + 1))‖ * ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (m + 1)))
          = ‖a (N + (m + 1))‖ * (((2 : ℝ) * (1 / 2 : ℝ)) ^ N * (1 / 2 : ℝ) ^ (m + 1)) := by
            rw [mul_pow]; ring
        _ = ‖a (m + N + 1)‖ * (1 / 2 : ℝ) ^ (m + 1) := by
            rw [show N + (m + 1) = m + N + 1 by omega]; norm_num
    set C : ℝ := ∑' m : ℕ, ‖a (m + N + 1)‖ * (1 / 2 : ℝ) ^ (m + 1)
    have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
    set r : ℝ := min (1 / 2) (‖a N‖ / (4 * (C + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hsum0 := hzero (r : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_pos)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith)
    have htsum_eq := hsum0.tsum_eq
    rw [← hsum0.summable.sum_add_tsum_nat_add N,
      Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add,
      ← ((summable_nat_add_iff N).mpr hsum0.summable).sum_add_tsum_nat_add 1,
      Finset.sum_range_one, zero_add] at htsum_eq
    have htail_eq : ∑' m : ℕ, a (m + 1 + N) * (r : ℂ) ^ (m + 1 + N) =
        (r : ℂ) ^ N * ∑' m : ℕ, a (m + N + 1) * (r : ℂ) ^ (m + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by
        rw [show m + 1 + N = m + N + 1 by omega, show m + N + 1 = N + (m + 1) by omega, pow_add]
        ring
    rw [htail_eq, ← mul_comm ((r : ℂ) ^ N) (a N), ← mul_add] at htsum_eq
    have haN_eq : a N = -∑' m : ℕ, a (m + N + 1) * (r : ℂ) ^ (m + 1) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp htsum_eq).resolve_left
        (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hr_pos.ne')))
    have htail_norm : Summable fun m : ℕ ↦ ‖a (m + N + 1) * (r : ℂ) ^ (m + 1)‖ :=
      hshift_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; gcongr
    have hnorm_le : ‖a N‖ ≤ 2 * r * C := by
      rw [haN_eq, norm_neg]
      refine (norm_tsum_le_tsum_norm htail_norm).trans (by
        rw [← tsum_mul_left]
        refine htail_norm.tsum_le_tsum (fun m ↦ ?_) (hshift_norm.mul_left (2 * r))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          pow_succ', pow_succ' (1 / 2 : ℝ) m]
        have hrm := pow_le_pow_left₀ hr_pos.le hr_half m
        calc ‖a (m + N + 1)‖ * (r * r ^ m) ≤ ‖a (m + N + 1)‖ * (r * (1 / 2 : ℝ) ^ m) := by gcongr
          _ = 2 * r * (‖a (m + N + 1)‖ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) := by ring)
    have h1 : 2 * r * C ≤ 2 * (‖a N‖ / (4 * (C + 1))) * C := by
      have := min_le_right (1 / 2) (‖a N‖ / (4 * (C + 1))); gcongr
    have h2 : 2 * (‖a N‖ / (4 * (C + 1))) * C = ‖a N‖ * (C / (2 * (C + 1))) := by
      field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]; ring
    have h3 : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith [mul_lt_mul_of_pos_left h3 hN_pos]

private lemma rootOfUnity_char_sum {p : ℕ} (hp : 0 < p) (n r₀ : ℕ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    (∑ k ∈ Finset.range p, ζ⁻¹ ^ (k * r₀) * (ζ ^ k) ^ n) =
      if n % p = r₀ % p then (p : ℂ) else 0 := by
  intro ζ
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hterm : ∀ k : ℕ, ζ⁻¹ ^ (k * r₀) * (ζ ^ k) ^ n =
      (Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - (r₀ : ℤ)) / p)) ^ k := fun k ↦ by
    dsimp only [ζ]; rw [← pow_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - (r₀ : ℤ)) / p)
  have hz_eq_one_iff : z = 1 ↔ n % p = r₀ % p := by
    dsimp only [z]; rw [Complex.exp_eq_one_iff]; constructor
    · rintro ⟨m, hm⟩
      have h1 : (((n : ℤ) - (r₀ : ℤ) : ℤ) : ℂ) = ((m * (p : ℤ) : ℤ) : ℂ) := by
        have hm' := congrArg (· * (p : ℂ)) hm; field_simp [hp_ne] at hm'
        push_cast; linear_combination hm'
      have hmod : ((n : ℤ) % (p : ℤ)) = ((r₀ : ℤ) % (p : ℤ)) := by
        rw [show (n : ℤ) = (r₀ : ℤ) + (p : ℤ) * m by linarith [Int.cast_injective h1],
          Int.add_mul_emod_self_left]
      exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmod)
    · intro hmod
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ ((n : ℤ) - (r₀ : ℤ)) := Int.dvd_iff_emod_eq_zero.mpr (by
        rw [Int.sub_emod, show ((n : ℤ) % (p : ℤ)) = ((r₀ : ℤ) % (p : ℤ)) by
          simpa [Int.natCast_emod] using congrArg Int.ofNat hmod, sub_self, Int.zero_emod])
      refine ⟨m, ?_⟩
      have hmc : (((n : ℤ) - (r₀ : ℤ)) : ℂ) = (p : ℂ) * (m : ℂ) := by exact_mod_cast hm
      rw [hmc]; field_simp [hp_ne]
  split_ifs with hmod
  · rw [hz_eq_one_iff.mpr hmod]; simp
  · rw [geom_sum_eq (mt hz_eq_one_iff.mp hmod)]
    have hzp : z ^ p = 1 := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]
      rw [show (p : ℂ) * (2 * Real.pi * Complex.I * ((n : ℤ) - (r₀ : ℤ)) / p) =
          (((n : ℤ) - (r₀ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hp_ne], Complex.exp_eq_one_iff]
      exact ⟨(n : ℤ) - (r₀ : ℤ), rfl⟩
    rw [hzp, sub_self, zero_div]

private theorem coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud
    {p r : ℕ} (hp : 0 < p) (hr0 : 0 < r) (hrp : r < p) (hodd : r % 2 = 1)
    (hcop : Nat.Coprime r p) :
    let j₀ := p - (r + 1) / 2
    let r₀ := (j₀ * r) % p
    ∀ n : ℕ, PowerSeries.coeff (p * n + r₀) (qPochhammerPairRatioSeries (p - r) r (2 * p)) = 0 := by
  intro j₀ r₀
  have hpr0 : 0 < p - r := Nat.sub_pos_of_lt hrp
  have hpr2p : p - r < 2 * p := by omega
  have hr2p : r < 2 * p := by omega
  have hj₀_lt : j₀ < p := by dsimp only [j₀]; omega
  have hr₀_lt : r₀ < p := Nat.mod_lt _ hp
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [show 2 * Real.pi * Complex.I / (p : ℂ) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hζ_pow_p : ζ ^ p = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = (1 : ℤ) * (2 * Real.pi * Complex.I) by
      field_simp [Nat.cast_ne_zero.mpr hp.ne']; simp, Complex.exp_eq_one_iff]
    exact ⟨1, rfl⟩
  let F : ℂ → ℂ := fun q ↦
    (TauCeti.qPochhammerInf (q ^ (p - r)) (q ^ (2 * p)) *
        TauCeti.qPochhammerInf (q ^ (2 * p - (p - r))) (q ^ (2 * p))) /
      (TauCeti.qPochhammerInf (q ^ r) (q ^ (2 * p)) *
        TauCeti.qPochhammerInf (q ^ (2 * p - r)) (q ^ (2 * p)))
  let H : ℕ → ℂ → ℂ := fun j w ↦
    (TauCeti.qPochhammerInf w (w ^ 2) ^ 2 / TauCeti.qPochhammerInf (w ^ 2) (w ^ 2) ^ 2) *
      ((TauCeti.qPochhammerInf (w ^ (2 * p)) (w ^ (2 * p)) ^ 2 *
          TauCeti.qPochhammerInf (w ^ ((r + 1 + 2 * j : ℕ) : ℤ)) (w ^ (2 * p)) *
          TauCeti.qPochhammerInf (w ^ ((2 * (p : ℤ) - 2 * j - r - 1 : ℤ))) (w ^ (2 * p))) /
        (TauCeti.qPochhammerInf (w ^ (2 * j + 1)) (w ^ (2 * p)) *
          TauCeti.qPochhammerInf (w ^ (2 * (p - j) - 1)) (w ^ (2 * p)) *
          TauCeti.qPochhammerInf (w ^ r) (w ^ (2 * p)) *
          TauCeti.qPochhammerInf (w ^ (2 * p - r)) (w ^ (2 * p))))
  have hF_dissect : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      F q = ∑ j ∈ Finset.range p, q ^ (j * r) * H j (q ^ p) := by
    intro q hq0 hq1
    have hAB := tsum_andrewsBressoud_dissection hq0 hq1 (p := p) (t := 2 * p) (r := r) (s := p)
      hp hr0 hr2p hp (by omega)
    have hq2p : ‖q ^ (2 * p)‖ < 1 := norm_pow_lt_one_of_pos' hq1 (by omega)
    have hne : ∀ k : ℕ, 0 < k → TauCeti.qPochhammerInf (q ^ k) (q ^ (2 * p)) ≠ 0 := fun _ hk ↦
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2p (norm_pow_lt_one_of_pos' hq1 hk)
    have hmul := congrArg (fun x ↦ (TauCeti.qPochhammerInf (q ^ p) (q ^ (2 * p)) ^ 2 /
      TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2) * x) hAB
    have hlhs : (TauCeti.qPochhammerInf (q ^ p) (q ^ (2 * p)) ^ 2 /
          TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2) *
        ((TauCeti.qPochhammerInf (q ^ (2 * p)) (q ^ (2 * p)) ^ 2 *
            TauCeti.qPochhammerInf (q ^ ((r : ℤ) + p)) (q ^ (2 * p)) *
            TauCeti.qPochhammerInf (q ^ ((2 * p : ℕ) - (r : ℤ) - p)) (q ^ (2 * p))) /
          (TauCeti.qPochhammerInf (q ^ p) (q ^ (2 * p)) *
            TauCeti.qPochhammerInf (q ^ (2 * p - p)) (q ^ (2 * p)) *
            TauCeti.qPochhammerInf (q ^ r) (q ^ (2 * p)) *
            TauCeti.qPochhammerInf (q ^ (2 * p - r)) (q ^ (2 * p)))) = F q := by
      rw [show q ^ ((r : ℤ) + p) = q ^ (2 * p - (p - r)) by
          rw [show ((r : ℤ) + p : ℤ) = ((2 * p - (p - r) : ℕ) : ℤ) by omega, zpow_natCast],
        show q ^ (((2 * p : ℕ) : ℤ) - (r : ℤ) - p) = q ^ (p - r) by
          rw [show (((2 * p : ℕ) : ℤ) - (r : ℤ) - p) = ((p - r : ℕ) : ℤ) by omega, zpow_natCast],
        show 2 * p - p = p by omega]; dsimp only [F]
      field_simp [hne p hp, hne (2 * p) (by omega), hne r hr0, hne (2 * p - r) (by omega)]
    rw [← hlhs, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    dsimp only [H]; rw [mul_left_comm]; congr 1
    rw [show (q ^ p) ^ 2 = q ^ (2 * p) by rw [← pow_mul, mul_comm],
      show (q ^ p) ^ (2 * p) = q ^ (p * (2 * p)) by rw [← pow_mul],
      show (q ^ p) ^ ((r + 1 + 2 * j : ℕ) : ℤ) = q ^ ((p * r + p + j * (2 * p) : ℕ) : ℤ) by
        rw [zpow_natCast, zpow_natCast, ← pow_mul]; congr 1; ring,
      show (q ^ p) ^ (2 * (p : ℤ) - 2 * j - r - 1) =
        q ^ (((p : ℤ) - j) * (2 * p : ℕ) - p * r - p) by
        rw [← zpow_natCast q p, ← zpow_mul]; congr 1; push_cast; ring,
      show (q ^ p) ^ (2 * j + 1) = q ^ (j * (2 * p) + p) by rw [← pow_mul]; congr 1; ring,
      show (q ^ p) ^ (2 * (p - j) - 1) = q ^ ((p - j) * (2 * p) - p) by
        rw [← pow_mul]; congr 1
        rw [Nat.mul_sub_left_distrib, mul_one,
          show p * (2 * (p - j)) = (p - j) * (2 * p) by ring],
      show (q ^ p) ^ r = q ^ (p * r) by rw [← pow_mul],
      show (q ^ p) ^ (2 * p - r) = q ^ ((2 * p - r) * p) by rw [← pow_mul, mul_comm]]
  have hHj₀ : ∀ w : ℂ, H j₀ w = 0 := fun w ↦ by
    dsimp only [H]
    rw [show (2 * (p : ℤ) - 2 * (j₀ : ℤ) - r - 1) = 0 by dsimp only [j₀]; omega,
      zpow_zero, TauCeti.qPochhammerInf_one_left, mul_zero, zero_div, mul_zero]
  have hmulti_zero : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      (∑ k ∈ Finset.range p, ζ⁻¹ ^ (k * r₀) * F (ζ ^ k * q)) = 0 := by
    intro q hq0 hq1
    have hrew : ∀ k ∈ Finset.range p, ζ⁻¹ ^ (k * r₀) * F (ζ ^ k * q) =
        ∑ j ∈ Finset.range p,
          q ^ (j * r) * H j (q ^ p) * (ζ⁻¹ ^ (k * r₀) * (ζ ^ k) ^ (j * r)) := fun k _ ↦ by
      have hnorm_k : ‖ζ ^ k * q‖ = ‖q‖ := by rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
      have hpow_k : (ζ ^ k * q) ^ p = q ^ p := by
        rw [mul_pow, ← pow_mul, mul_comm k p, pow_mul, hζ_pow_p, one_pow, one_mul]
      rw [hF_dissect (ζ ^ k * q) (by rwa [hnorm_k]) (by rwa [hnorm_k]), hpow_k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Finset.mul_sum, rootOfUnity_char_sum hp (j * r) r₀]
    by_cases hjj₀ : j = j₀
    · subst hjj₀; rw [hHj₀, mul_zero, zero_mul]
    · have hne_mod : (j * r) % p ≠ r₀ % p := fun heq ↦ hjj₀ <| by
        have hcong2 := Nat.ModEq.cancel_right_of_coprime hcop.symm
          (show j * r ≡ j₀ * r [MOD p] by simpa only [Nat.ModEq, r₀, Nat.mod_mod] using heq)
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), Nat.mod_eq_of_lt hj₀_lt]
          at hcong2
      rw [ite_eq_right hne_mod, mul_zero]
  let a : ℕ → ℂ := fun n ↦ if n % p = r₀ then
    (p : ℂ) * ((PowerSeries.coeff n (qPochhammerPairRatioSeries (p - r) r (2 * p)) : ℤ) : ℂ)
    else 0
  have ha_zero : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) 0 := by
    intro q hq0 hq1
    have hsum_all := hasSum_sum (s := Finset.range p) fun k _ ↦ by
      have hk1 : ‖ζ ^ k * q‖ < 1 := by
        rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hq1
      exact (hasSum_qPochhammerPairRatioSeries hpr0 hpr2p hr0 hr2p hk1).mul_left (ζ⁻¹ ^ (k * r₀))
    rw [hmulti_zero q hq0 hq1] at hsum_all
    refine hsum_all.congr_fun fun n ↦ ?_
    have h1 : (∑ k ∈ Finset.range p, ζ⁻¹ ^ (k * r₀) *
        (((PowerSeries.coeff n (qPochhammerPairRatioSeries (p - r) r (2 * p)) : ℤ) : ℂ) *
          (ζ ^ k * q) ^ n)) = (∑ k ∈ Finset.range p, ζ⁻¹ ^ (k * r₀) * (ζ ^ k) ^ n) *
        (((PowerSeries.coeff n (qPochhammerPairRatioSeries (p - r) r (2 * p)) : ℤ) : ℂ) *
          q ^ n) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    rw [h1, rootOfUnity_char_sum hp n r₀, Nat.mod_eq_of_lt hr₀_lt]
    dsimp only [a]; split_ifs <;> ring
  have ha_norm : Summable fun n : ℕ ↦ ‖a n‖ * (1 / 2 : ℝ) ^ n := by
    have hhalf := summable_norm_qPochhammerPairRatioSeries hpr0 hpr2p hr0 hr2p
      (q := (1 / 2 : ℂ)) (by norm_num)
    refine (hhalf.mul_left (p : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [a]; split_ifs
    · rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; linarith
    · rw [norm_zero, zero_mul]; positivity
  intro n
  have h := powerSeries_coeff_eq_zero_of_hasSum_zero ha_norm ha_zero (p * n + r₀)
  dsimp only [a] at h
  rw [ite_eq_left (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt])] at h
  exact Int.cast_injective (α := ℂ) (by
    simpa using (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp.ne'))

/-- Vanishing of $\alpha_{7n+1}$ in the expansion of $1 / S_1^*(q)$ for every $n \in \mathbb{N}$. -/
theorem alphaCoeff_seven_mul_add_one (n : ℕ) : alphaCoeff (7 * n + 1) = 0 := by
  rw [alphaCoeff_def, invS1StarSeries_def]
  exact coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud (p := 7) (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) n
/-- Vanishing of $\beta_{7n+6}$ in the expansion of $S_2^*(q)$ for every $n \in \mathbb{N}$. -/
theorem betaCoeff_seven_mul_add_six (n : ℕ) : betaCoeff (7 * n + 6) = 0 := by
  rw [betaCoeff_def, S2StarSeries_def]
  exact coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud (p := 7) (r := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) n
/-- Vanishing of $\gamma_{7n+6}$ in the expansion of $1 / S_3^*(q)$ for every $n \in \mathbb{N}$. -/
theorem gammaCoeff_seven_mul_add_six (n : ℕ) : gammaCoeff (7 * n + 6) = 0 := by
  rw [gammaCoeff_def, invS3StarSeries_def]
  exact coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud (p := 7) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) n
/-- Vanishing of $\alpha'_{14n+7}$ in the expansion of $V_1^*(q)$ for every $n \in \mathbb{N}$. -/
theorem alphaPrimeCoeff_fourteen_mul_add_seven (n : ℕ) : alphaPrimeCoeff (14 * n + 7) = 0 := by
  rw [alphaPrimeCoeff_def, V1StarSeries_def]
  exact coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud (p := 14) (r := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide) n
/-- Vanishing of $\beta'_{14n+4}$ in the expansion of $V_2^*(q)$ for every $n \in \mathbb{N}$. -/
theorem betaPrimeCoeff_fourteen_mul_add_four (n : ℕ) : betaPrimeCoeff (14 * n + 4) = 0 := by
  rw [betaPrimeCoeff_def, V2StarSeries_def]
  exact coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud (p := 14) (r := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) n
/-- Vanishing of $\gamma'_{14n+11}$ in the expansion of $V_3^*(q)$ for every $n \in \mathbb{N}$. -/
theorem gammaPrimeCoeff_fourteen_mul_add_eleven (n : ℕ) : gammaPrimeCoeff (14 * n + 11) = 0 := by
  rw [gammaPrimeCoeff_def, V3StarSeries_def]
  exact coeff_qPochhammerPairRatioSeries_eq_zero_of_andrewsBressoud (p := 14) (r := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) n

end VanishingTheorems

/-! ### Part 5: Non-Vanishing Benchmark Coefficients -/

section Benchmarks

private lemma coeff_tprod_one_sub_X_pow_arith_of_lt {r t n : ℕ} (hr : 0 < r) (hrt : r < t)
    (hn : n < t) :
    PowerSeries.coeff n (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t * k + r))) =
      PowerSeries.coeff n (1 - (PowerSeries.X : ℤ⟦X⟧) ^ r) := by
  rw [coeff_tprod_sub_eq_arithPoly hr (hr.trans hrt) (Nat.lt_succ_self n)]
  have h1 : ∀ m : ℕ, (arithPoly (-1 : ℤ) r t (1 + m)).coeff n =
      PowerSeries.coeff n (1 - (PowerSeries.X : ℤ⟦X⟧) ^ r) := fun m ↦ by
    induction m with
    | zero => rw [add_zero, ← Polynomial.coeff_coe, arithPoly_neg_one_coe]; simp
    | succ m ih =>
      rw [← add_assoc, arithPoly_succ (-1 : ℤ) r t (1 + m), mul_add, mul_one,
        Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_pow',
        ite_eq_right (not_le.mpr (by nlinarith)), add_zero]
      exact ih
  simpa only [add_comm 1 n] using h1 n

private lemma coeff_qPochhammerPairSeries_of_lt {r t n : ℕ} (hr : 0 < r) (hrt : r < t)
    (hn : n < t) :
    PowerSeries.coeff n (qPochhammerPairSeries r t) =
      (if n = 0 then 1 else 0) - (if n = r then 1 else 0) - (if n = t - r then 1 else 0) := by
  have hpair : PowerSeries.coeff n (qPochhammerPairSeries r t) =
      PowerSeries.coeff n
        ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t - r))) := by
    rw [qPochhammerPairSeries_def, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rw [coeff_tprod_one_sub_X_pow_arith_of_lt hr hrt (by omega),
      coeff_tprod_one_sub_X_pow_arith_of_lt (Nat.sub_pos_of_lt hrt) (Nat.sub_lt (hr.trans hrt) hr)
        (by omega)]
  have h1 : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ r) * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (t - r)) =
      1 - (PowerSeries.X : ℤ⟦X⟧) ^ r - (PowerSeries.X : ℤ⟦X⟧) ^ (t - r) +
        (PowerSeries.X : ℤ⟦X⟧) ^ t := by
    rw [show (PowerSeries.X : ℤ⟦X⟧) ^ t =
      (PowerSeries.X : ℤ⟦X⟧) ^ r * (PowerSeries.X : ℤ⟦X⟧) ^ (t - r) by
        rw [← pow_add, Nat.add_sub_of_le hrt.le]]; ring
  rw [hpair, h1, map_add, map_sub, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    show (if n = t then (1 : ℤ) else 0) = 0 from ite_eq_right hn.ne, add_zero]

private lemma coeff_qPochhammerPairRatioSeries_zero {a b t : ℕ}
    (ha0 : 0 < a) (hat : a < t) (hb0 : 0 < b) (hbt : b < t) :
    PowerSeries.coeff 0 (qPochhammerPairRatioSeries a b t) = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (qPochhammerPairRatioSeries_mul_denom (a := a) hb0 hbt)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, constantCoeff_qPochhammerPairSeries hb0 hbt, mul_one,
    constantCoeff_qPochhammerPairSeries ha0 hat] at h
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma coeff_qPochhammerPairRatioSeries_of_lt_sub {a b t n : ℕ}
    (ha0 : 0 < a) (hat : a < t) (hb0 : 0 < b) (hbt : b < t)
    (hn0 : 0 < n) (hntb : n < t - b) (hnt : n < t) :
    PowerSeries.coeff n (qPochhammerPairRatioSeries a b t) =
      (if b ≤ n then PowerSeries.coeff (n - b) (qPochhammerPairRatioSeries a b t) else 0) -
        (if n = a then 1 else 0) - (if n = t - a then 1 else 0) := by
  have h := congrArg (PowerSeries.coeff n) (qPochhammerPairRatioSeries_mul_denom (a := a) hb0 hbt)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hden : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - k) (qPochhammerPairSeries b t) =
        (if k = n then 1 else 0) - (if b ≤ n ∧ k = n - b then 1 else 0) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_qPochhammerPairSeries_of_lt hb0 hbt (by omega)]; split_ifs <;> omega
  have hsum : ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (qPochhammerPairRatioSeries a b t) *
        PowerSeries.coeff (n - k) (qPochhammerPairSeries b t) =
      PowerSeries.coeff n (qPochhammerPairRatioSeries a b t) -
        if b ≤ n then PowerSeries.coeff (n - b) (qPochhammerPairRatioSeries a b t) else 0 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hden k hk, mul_sub], Finset.sum_sub_distrib]
    by_cases hbn : b ≤ n <;> simp [hbn, mul_ite, Nat.lt_succ_of_le (Nat.sub_le n b)]
  rw [hsum, coeff_qPochhammerPairSeries_of_lt ha0 hat hnt, ite_eq_right hn0.ne'] at h; omega

/-- Benchmark coefficient $\alpha_0 = 1$. -/
theorem alphaCoeff_zero : alphaCoeff 0 = 1 :=
  coeff_qPochhammerPairRatioSeries_zero (a := 4) (b := 3) (t := 14)
    (by decide) (by decide) (by decide) (by decide)
/-- Benchmark coefficient $\alpha_3 = 1$. -/
theorem alphaCoeff_three : alphaCoeff 3 = 1 := by
  rw [alphaCoeff_def, invS1StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 4) (b := 3) (t := 14) (n := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [← invS1StarSeries_def, ← alphaCoeff_def, alphaCoeff_zero]
/-- Benchmark coefficient $\alpha_4 = -1$ in the expansion of $1 / S_1^*(q)$. -/
theorem alphaCoeff_four : alphaCoeff 4 = -1 := by
  rw [alphaCoeff_def, invS1StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 4) (b := 3) (t := 14) (n := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [← invS1StarSeries_def, ← alphaCoeff_def, alphaCoeff_seven_mul_add_one 0]
/-- Benchmark coefficient $\beta_2 = -1$. -/
theorem betaCoeff_two : betaCoeff 2 = -1 := by
  rw [betaCoeff_def, S2StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 2) (b := 5) (t := 14) (n := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide
/-- Benchmark coefficient $\gamma_1 = 1$. -/
theorem gammaCoeff_one : gammaCoeff 1 = 1 := by
  have h0 : gammaCoeff 0 = 1 := coeff_qPochhammerPairRatioSeries_zero
    (a := 6) (b := 1) (t := 14) (by decide) (by decide) (by decide) (by decide)
  rw [gammaCoeff_def, invS3StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 6) (b := 1) (t := 14) (n := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [← invS3StarSeries_def, ← gammaCoeff_def, h0]
/-- Benchmark coefficient $\alpha'_1 = -1$. -/
theorem alphaPrimeCoeff_one : alphaPrimeCoeff 1 = -1 := by
  rw [alphaPrimeCoeff_def, V1StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 1) (b := 13) (t := 28) (n := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide
/-- Benchmark coefficient $\beta'_3 = -1$. -/
theorem betaPrimeCoeff_three : betaPrimeCoeff 3 = -1 := by
  rw [betaPrimeCoeff_def, V2StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 3) (b := 11) (t := 28) (n := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide
/-- Benchmark coefficient $\gamma'_5 = -1$. -/
theorem gammaPrimeCoeff_five : gammaPrimeCoeff 5 = -1 := by
  rw [gammaPrimeCoeff_def, V3StarSeries_def,
    coeff_qPochhammerPairRatioSeries_of_lt_sub (a := 5) (b := 9) (t := 28) (n := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

end Benchmarks

end Papers.arxiv_2305_14988
