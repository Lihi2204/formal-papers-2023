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

public import Papers.arxiv_2305_14988.Entry12

/-!
# Terminating Case of Ramanujan's Entry 12 and Prose-Condition Counterexample

This module proves the terminating branch ($a = b q^{2m + 1}$, $m \in \mathbb{Z}$) of Ramanujan's
Entry 12 general $q$-continued fraction (`(1.9)` in `main.tex`,
`arXiv:2305.14988v1`) over arbitrary complete normed fields without extraneous denominator
hypotheses, together with the counterexample to the misprinted prose condition $a = b^{2m + 1}$.

## Main declarations

* `Papers.arxiv_2305_14988.entry12_terminating_cfDen_div_cfNum`,
  `entry12_terminating_cfDen_div_cfNum_int`: terminating Entry 12 identity when $a = b q^{2m + 1}$
  ($m \in \mathbb{N}$ and $m \in \mathbb{Z}$), proved by polynomial continuation in $b^2$ from the
  analytic convergent limit `entry12_tendsto_cfDen_div_cfNum`.
* `Papers.arxiv_2305_14988.entry12_prose_typo_counterexample`: counterexample showing that the
  printed prose condition $a = b^{2m + 1}$ (omitting $q$) yields identically zero partial
  denominators at $m = 0, a = 1, b = 1, q = 1/2$ while the infinite-product quotient is positive.

## Source correspondence

* `main.tex` (`arXiv:2305.14988v1`), Section 1 (lines 165--169):
  * Equation `(1.9)` (`\eqref{gc}`), terminating branch: `entry12_terminating_cfDen_div_cfNum`,
    `entry12_terminating_cfDen_div_cfNum_int`.
  * Line 166 prose condition $a = b^{2m + 1}$: `entry12_prose_typo_counterexample`.

## Formalization Notes

* In `arXiv:2305.14988v1`, Section 1, line 166, the prose before `(1.9)` writes $a = b^{2m + 1}$
  omitting the base factor $q$ from Berndt, *Ramanujan's Notebooks, Part III*, p. 24, Entry 12
  ($a = b q^{2m + 1}$). At $m = 0$, $a = 1$, $b = 1$, $q = 1/2$, we have $a = b^{2m + 1}$ and
  $|q| < 1$ while every partial denominator vanishes and the product quotient is strictly positive;
  see `entry12_prose_typo_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_14988

section Entry12Terminating

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_pos' {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

private lemma cf_shift_of_num_eq_zero {R : Type*} [CommRing R] (d n : ℕ → R) {m : ℕ}
    (hnm : n m = 0) (j : ℕ) :
    PowerSeries.cfNum d n (m + 1 + j) =
        PowerSeries.cfNum (fun r ↦ d (m + 1 + r)) (fun r ↦ n (m + 1 + r)) j *
          PowerSeries.cfNum d n m ∧
      PowerSeries.cfDen d n (m + 1 + j) =
        PowerSeries.cfNum (fun r ↦ d (m + 1 + r)) (fun r ↦ n (m + 1 + r)) j *
          PowerSeries.cfDen d n m := by
  induction j using Nat.twoStepInduction with
  | zero =>
    cases m with
    | zero =>
      simp [PowerSeries.cfNum_one, PowerSeries.cfNum_zero, PowerSeries.cfDen_one,
        PowerSeries.cfDen_zero, hnm, mul_comm]
    | succ m =>
      simp [PowerSeries.cfNum_succ_succ, PowerSeries.cfDen_succ_succ,
        PowerSeries.cfNum_zero, hnm]
  | one =>
    have h0 : PowerSeries.cfNum d n (m + 1) = d (m + 1) * PowerSeries.cfNum d n m ∧
        PowerSeries.cfDen d n (m + 1) = d (m + 1) * PowerSeries.cfDen d n m := by
      cases m with
      | zero =>
        simp [PowerSeries.cfNum_one, PowerSeries.cfNum_zero, PowerSeries.cfDen_one,
          PowerSeries.cfDen_zero, hnm, mul_comm]
      | succ m =>
        simp [PowerSeries.cfNum_succ_succ, PowerSeries.cfDen_succ_succ, hnm]
    have hm2 : m + 1 + 1 = m + 2 := by omega
    rw [hm2, PowerSeries.cfNum_succ_succ, PowerSeries.cfDen_succ_succ, h0.1, h0.2,
      PowerSeries.cfNum_one]
    constructor <;> ring
  | more j ih0 ih1 =>
    have h1 : m + 1 + (j + 2) = (m + 1 + j) + 2 := by omega
    have h2 : m + 1 + (j + 1) = (m + 1 + j) + 1 := by omega
    rw [h1, PowerSeries.cfNum_succ_succ, PowerSeries.cfDen_succ_succ, ← h2, ih1.1, ih1.2,
      ih0.1, ih0.2, PowerSeries.cfNum_succ_succ]
    constructor <;> ring

private lemma entry12_terminating_of_norm_lt_one {a b q : 𝕜} {m : ℕ}
    (ha : a = b * q ^ (2 * m + 1)) (hab : ‖a * b‖ < 1) (hq : ‖q‖ < 1)
    (hnum : TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) ≠ 0)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) m ≠ 0 ∧
      PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) m /
          PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) m =
        (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
            TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
          (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
            TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
  let L : 𝕜 := (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
    (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4))
  have hL_ne : L ≠ 0 := div_ne_zero hnum hden
  have hnm : entry12Num a b q m = 0 := by simp [entry12Num_def, ha]
  have htend : Filter.Tendsto
      (fun j ↦ PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) (m + 1 + j) /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) (m + 1 + j))
      Filter.atTop (nhds L) :=
    (entry12_tendsto_cfDen_div_cfNum hab hq hden).comp
      ((Filter.tendsto_add_atTop_nat (m + 1)).congr fun j ↦ add_comm j (m + 1))
  have hev_ne : ∀ᶠ j in Filter.atTop,
      PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) (m + 1 + j) /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) (m + 1 + j) ≠ 0 :=
    htend.eventually (isOpen_ne.mem_nhds hL_ne)
  obtain ⟨j₀, hj₀⟩ := hev_ne.exists
  have hN_ne : PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) m ≠ 0 := by
    intro h0
    have hshift := (cf_shift_of_num_eq_zero (entry12Den a b q) (entry12Num a b q) hnm j₀).1
    rw [hshift, h0, mul_zero, div_zero] at hj₀
    exact hj₀ rfl
  refine ⟨hN_ne, ?_⟩
  have hev_eq : ∀ᶠ j in Filter.atTop,
      PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) (m + 1 + j) /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) (m + 1 + j) =
      PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) m /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) m := by
    filter_upwards [hev_ne] with j hj
    have hs := cf_shift_of_num_eq_zero (entry12Den a b q) (entry12Num a b q) hnm j
    rw [hs.1, hs.2] at hj ⊢
    have hK_ne : PowerSeries.cfNum (fun r ↦ entry12Den a b q (m + 1 + r))
        (fun r ↦ entry12Num a b q (m + 1 + r)) j ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_div] at hj; exact hj rfl
    exact mul_div_mul_left _ _ hK_ne
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)) htend

private lemma entry12_terminating_rhs_eq {a b q : 𝕜} {m : ℕ}
    (ha : a = b * q ^ (2 * m + 1)) (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    TauCeti.qPochhammer (b ^ 2 * q) (q ^ 4) (m + 1) ≠ 0 ∧
      (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) =
        TauCeti.qPochhammer (b ^ 2 * q ^ 3) (q ^ 4) m /
          TauCeti.qPochhammer (b ^ 2 * q) (q ^ 4) (m + 1) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_pos' hq (by positivity)
  have h1 : TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) =
      TauCeti.qPochhammer (b ^ 2 * q) (q ^ 4) (m + 1) *
        TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (b ^ 2 * q) (m + 1)]; congr 2; rw [ha]; ring
  have h2 : TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4) =
      TauCeti.qPochhammer (b ^ 2 * q ^ 3) (q ^ 4) m *
        TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (b ^ 2 * q ^ 3) m]; congr 2; rw [ha]; ring
  have hP_ne := left_ne_zero_of_mul (h1 ▸ right_ne_zero_of_mul hden)
  have haq3_ne := right_ne_zero_of_mul (h1 ▸ right_ne_zero_of_mul hden)
  exact ⟨hP_ne, by rw [h2, h1]; field_simp [left_ne_zero_of_mul hden, haq3_ne, hP_ne]⟩

/-- **Ramanujan's Entry 12 (terminating case, natural index)**: when $a = b q^{2m + 1}$
($m \in \mathbb{N}$), $\lVert q \rVert < 1$, and $(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty \ne 0$,
the $m$-th continuant convergent $D_m / N_m$ equals the infinite-product quotient. -/
theorem entry12_terminating_cfDen_div_cfNum {a b q : 𝕜} {m : ℕ}
    (ha : a = b * q ^ (2 * m + 1)) (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) m /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) m =
      (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have ha0 : a = 0 := by rw [ha, zero_pow (by omega), mul_zero]
    subst ha0
    have hcf : ∀ k, PowerSeries.cfNum (entry12Den (0 : 𝕜) b 0) (entry12Num 0 b 0) k = 1 ∧
        PowerSeries.cfDen (entry12Den (0 : 𝕜) b 0) (entry12Num 0 b 0) k = 1 := fun k ↦ by
      induction k using Nat.twoStepInduction with
      | zero => simp [PowerSeries.cfNum_zero, PowerSeries.cfDen_zero]
      | one => simp [PowerSeries.cfNum_one, PowerSeries.cfDen_one, entry12Num_def]
      | more k ih0 ih1 =>
        simp [PowerSeries.cfNum_succ_succ, PowerSeries.cfDen_succ_succ, entry12Num_def,
          ih0.1, ih0.2, ih1.1, ih1.2]
    rw [(hcf m).1, (hcf m).2, div_one]
    simp
  · have hqn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hpow_inj : ∀ i j : ℕ, q ^ i = q ^ j → i = j := fun i j h ↦
      (pow_right_strictAnti₀ hqn_pos hq).injective (by simpa only [norm_pow] using congrArg norm h)
    let denP : ℕ → Polynomial 𝕜 := fun k ↦ match k with
      | 0 => 1 - Polynomial.C (q ^ (2 * m + 1)) * Polynomial.X
      | j + 1 => (1 - Polynomial.C (q ^ (2 * m + 1)) * Polynomial.X) *
          Polynomial.C (q ^ (2 * (j + 1)) + 1)
    let numP : ℕ → Polynomial 𝕜 := fun k ↦
      Polynomial.C ((q ^ (2 * m + 1) - q ^ (2 * k + 1)) *
        (1 - q ^ (2 * m + 1) * q ^ (2 * k + 1))) * Polynomial.X
    have heval_den : ∀ (x : 𝕜) k, (denP k).eval (x ^ 2) =
        entry12Den (x * q ^ (2 * m + 1)) x q k := fun x k ↦ by
      cases k with
      | zero =>
        simp only [denP, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, entry12Den_zero]; ring
      | succ j =>
        simp only [denP, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_X, entry12Den_succ]; ring
    have heval_num : ∀ (x : 𝕜) k, (numP k).eval (x ^ 2) =
        entry12Num (x * q ^ (2 * m + 1)) x q k := fun x k ↦ by
      simp only [numP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, entry12Num_def]
      ring
    have heval_cf : ∀ (x : 𝕜) k,
        (PowerSeries.cfNum denP numP k).eval (x ^ 2) =
          PowerSeries.cfNum (entry12Den (x * q ^ (2 * m + 1)) x q)
            (entry12Num (x * q ^ (2 * m + 1)) x q) k ∧
        (PowerSeries.cfDen denP numP k).eval (x ^ 2) =
          PowerSeries.cfDen (entry12Den (x * q ^ (2 * m + 1)) x q)
            (entry12Num (x * q ^ (2 * m + 1)) x q) k := fun x k ↦ by
      induction k using Nat.twoStepInduction with
      | zero => simp [PowerSeries.cfNum_zero, PowerSeries.cfDen_zero, heval_den]
      | one => simp [PowerSeries.cfNum_one, PowerSeries.cfDen_one, heval_den, heval_num]
      | more k ih0 ih1 =>
        simp [PowerSeries.cfNum_succ_succ, PowerSeries.cfDen_succ_succ,
          heval_den, heval_num, ih0.1, ih0.2, ih1.1, ih1.2]
    have hdeg_lin : ∀ c : 𝕜, (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := fun c ↦
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hdeg_den : ∀ k, (denP k).natDegree ≤ 1 := fun k ↦ by
      have h1 : (1 - Polynomial.C (q ^ (2 * m + 1)) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hdeg_lin _))
      cases k with
      | zero => exact h1
      | succ j => exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
    have hdeg_num : ∀ k, (numP k).natDegree ≤ 1 := fun k ↦ hdeg_lin _
    have hdeg_cfN : ∀ k, (PowerSeries.cfNum denP numP k).natDegree ≤ k + 1 := fun k ↦ by
      induction k using Nat.twoStepInduction with
      | zero => simpa [PowerSeries.cfNum_zero] using hdeg_den 0
      | one =>
        rw [PowerSeries.cfNum_one]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_mul_le).trans (by have := hdeg_den 1; have := hdeg_den 0; omega))
          ((hdeg_num 0).trans (by omega)))
      | more k ih0 ih1 =>
        rw [PowerSeries.cfNum_succ_succ]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_mul_le).trans (by have := hdeg_den (k + 2); omega))
          ((Polynomial.natDegree_mul_le).trans (by have := hdeg_num (k + 1); omega)))
    have hcfN_zero : ∀ k, (PowerSeries.cfNum denP numP k).eval 0 =
        ∏ j ∈ Finset.range k, (q ^ (2 * (j + 1)) + 1) := fun k ↦ by
      induction k using Nat.twoStepInduction with
      | zero => simp [PowerSeries.cfNum_zero, denP]
      | one => simp [PowerSeries.cfNum_one, denP, numP]
      | more k _ ih1 =>
        have hnum0 : (numP (k + 1)).eval 0 = 0 := by simp [numP]
        have hden0 : (denP (k + 2)).eval 0 = q ^ (2 * (k + 2)) + 1 := by simp [denP]
        rw [PowerSeries.cfNum_succ_succ, Polynomial.eval_add, Polynomial.eval_mul, hden0,
          Polynomial.eval_mul, hnum0, zero_mul, add_zero, ih1, mul_comm, ← Finset.prod_range_succ]
    let PN : Polynomial 𝕜 := PowerSeries.cfNum denP numP m
    let PD : Polynomial 𝕜 := PowerSeries.cfDen denP numP m
    let QD : Polynomial 𝕜 :=
      ∏ j ∈ Finset.range (m + 1), (1 - Polynomial.C (q ^ (4 * j + 1)) * Polynomial.X)
    let QN : Polynomial 𝕜 :=
      ∏ j ∈ Finset.range m, (1 - Polynomial.C (q ^ (4 * j + 3)) * Polynomial.X)
    have heval_QD : ∀ x : 𝕜, QD.eval (x ^ 2) = TauCeti.qPochhammer (x ^ 2 * q) (q ^ 4) (m + 1) :=
      fun x ↦ by
        simp only [QD, Polynomial.eval_prod, TauCeti.qPochhammer_def]
        exact Finset.prod_congr rfl fun j _ ↦ by simp; ring
    have heval_QN : ∀ x : 𝕜, QN.eval (x ^ 2) = TauCeti.qPochhammer (x ^ 2 * q ^ 3) (q ^ 4) m :=
      fun x ↦ by
        simp only [QN, Polynomial.eval_prod, TauCeti.qPochhammer_def]
        exact Finset.prod_congr rfl fun j _ ↦ by simp; ring
    have hpoly_eq : PD * QD = QN * PN := by
      refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
      have hinj : Function.Injective (fun n : ℕ ↦ (q ^ n) ^ 2) := fun i j hij ↦ by
        have := hpow_inj (2 * i) (2 * j) (by simpa only [← pow_mul, mul_comm _ 2] using hij)
        omega
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
        sub_eq_zero]
      let x : 𝕜 := q ^ n; let y : 𝕜 := x * q ^ (2 * m + 1)
      have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_pos' hq (by positivity)
      have hab_lt : ‖y * x‖ < 1 := by
        rw [show y * x = q ^ (2 * n + 2 * m + 1) by simp only [y, x]; ring]
        exact norm_pow_lt_one_pos' hq (by omega)
      have hnum_x : TauCeti.qPochhammerInf (y ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (x ^ 2 * q ^ 3) (q ^ 4) ≠ 0 :=
        mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 <| by
            rw [show y ^ 2 * q ^ 3 = q ^ (2 * n + 4 * m + 5) by simp only [y, x]; ring]
            exact norm_pow_lt_one_pos' hq (by omega))
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 <| by
            rw [show x ^ 2 * q ^ 3 = q ^ (2 * n + 3) by simp only [x]; ring]
            exact norm_pow_lt_one_pos' hq (by omega))
      have hden_x : TauCeti.qPochhammerInf (y ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (x ^ 2 * q) (q ^ 4) ≠ 0 :=
        mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 <| by
            rw [show y ^ 2 * q = q ^ (2 * n + 4 * m + 3) by simp only [y, x]; ring]
            exact norm_pow_lt_one_pos' hq (by omega))
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 <| by
            rw [show x ^ 2 * q = q ^ (2 * n + 1) by simp only [x]; ring]
            exact norm_pow_lt_one_pos' hq (by omega))
      obtain ⟨hNx_ne, hdiv_x⟩ :=
        entry12_terminating_of_norm_lt_one (rfl : y = x * q ^ (2 * m + 1)) hab_lt hq hnum_x hden_x
      obtain ⟨hQDx_ne, hrhs_x⟩ :=
        entry12_terminating_rhs_eq (rfl : y = x * q ^ (2 * m + 1)) hq hden_x
      rw [(heval_cf x m).1, (heval_cf x m).2, heval_QD x, heval_QN x]
      exact (div_eq_div_iff hNx_ne hQDx_ne).mp (hdiv_x.trans hrhs_x)
    let r : ℕ → 𝕜 := fun j ↦ (q ^ (4 * j + 1))⁻¹
    have hc_ne : (∏ j ∈ Finset.range (m + 1), -(q ^ (4 * j + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (pow_ne_zero _ hq0)
    have hQD_prod : QD = Polynomial.C (∏ j ∈ Finset.range (m + 1), -(q ^ (4 * j + 1))) *
        ∏ j ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (r j)) := by
      have hfac : ∀ j, (1 : Polynomial 𝕜) - Polynomial.C (q ^ (4 * j + 1)) * Polynomial.X =
          Polynomial.C (-(q ^ (4 * j + 1))) * (Polynomial.X - Polynomial.C (r j)) := fun j ↦ by
        rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
        simp only [map_neg, map_one]; ring
      simp only [QD, hfac, Finset.prod_mul_distrib, map_prod]
    have hQD_dvd_PN : QD ∣ PN := by
      have hlin_dvd : ∏ j ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (r j)) ∣ PN := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro i _ j _ hij
          refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr fun h ↦ ?_))
          exact hij (by have := hpow_inj _ _ (inv_injective h); omega)
        · intro j hj
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          have hQD_r : QD.eval (r j) = 0 := by
            rw [hQD_prod, Polynomial.eval_mul, Polynomial.eval_prod]
            exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hj (by simp))
          have hQN_r : QN.eval (r j) ≠ 0 := by
            rw [Polynomial.eval_prod]
            refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
            simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at h0
            have hqeq : q ^ (4 * j + 1) = q ^ (4 * i + 3) := by
              have hmul := congrArg (· * q ^ (4 * j + 1)) h0
              rwa [one_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0), mul_one] at hmul
            have := hpow_inj _ _ hqeq; omega
          have hmul0 : QN.eval (r j) * PN.eval (r j) = 0 := by
            have := congrArg (Polynomial.eval (r j)) hpoly_eq
            simp only [Polynomial.eval_mul, hQD_r, mul_zero] at this
            exact this.symm
          exact (mul_eq_zero.mp hmul0).resolve_left hQN_r
      rw [hQD_prod]
      exact ((Ne.isUnit hc_ne).map Polynomial.C).mul_left_dvd.mpr hlin_dvd
    obtain ⟨R, hPN_eq⟩ := hQD_dvd_PN
    have hPN0_ne : PN.eval 0 ≠ 0 := by
      rw [hcfN_zero]
      refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦
        (norm_pow_lt_one_pos' hq (show 0 < 2 * (j + 1) by omega)).ne
          (by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one])
    have hPN_ne : PN ≠ 0 := fun h ↦ hPN0_ne (by simp [h])
    have hQD_ne : QD ≠ 0 := left_ne_zero_of_mul (hPN_eq ▸ hPN_ne)
    have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hPN_eq ▸ hPN_ne)
    have hQD_deg : QD.natDegree = m + 1 := by
      rw [hQD_prod, Polynomial.natDegree_C_mul hc_ne,
        Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hR_deg : R.natDegree = 0 := by
      have h1 := hdeg_cfN m
      rw [show PowerSeries.cfNum denP numP m = PN from rfl, hPN_eq,
        Polynomial.natDegree_mul hQD_ne hR_ne, hQD_deg] at h1
      omega
    have hR_const : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
    have hRc_ne : R.coeff 0 ≠ 0 := fun h ↦ hR_ne (by rw [hR_const, h, map_zero])
    obtain ⟨hQDb_ne, hrhs⟩ := entry12_terminating_rhs_eq ha hq hden
    have hPNb_ne : PN.eval (b ^ 2) ≠ 0 := by
      rw [hPN_eq, hR_const, Polynomial.eval_mul, Polynomial.eval_C, heval_QD]
      exact mul_ne_zero hQDb_ne hRc_ne
    rw [hrhs, ha, ← (heval_cf b m).1, ← (heval_cf b m).2, ← heval_QD b, ← heval_QN b,
      div_eq_div_iff hPNb_ne (by rwa [heval_QD])]
    simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval (b ^ 2)) hpoly_eq

/-- **Ramanujan's Entry 12 (terminating case, integer index)**: when $a = b q^{2m + 1}$ for any
$m \in \mathbb{Z}$ (with $q \ne 0$ when $m < 0$), $\lVert q \rVert < 1$, and
$(a^2 q; q^4)_\infty (b^2 q; q^4)_\infty \ne 0$, the $k$-th continuant convergent $D_k / N_k$ at
$k = m$ (if $m \ge 0$) or $k = -m - 1$ (if $m < 0$) equals the infinite-product quotient. -/
theorem entry12_terminating_cfDen_div_cfNum_int {a b q : 𝕜} {m : ℤ}
    (ha : a = b * q ^ (2 * m + 1)) (hq0 : m < 0 → q ≠ 0) (hq : ‖q‖ < 1)
    (hden : TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
      TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4) ≠ 0) :
    let k : ℕ := if 0 ≤ m then m.toNat else (-m - 1).toNat
    PowerSeries.cfDen (entry12Den a b q) (entry12Num a b q) k /
        PowerSeries.cfNum (entry12Den a b q) (entry12Num a b q) k =
      (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) := by
  intro k
  by_cases hm : 0 ≤ m
  · have hk : k = m.toNat := by simp [k, hm]
    rw [hk]
    have hexp : ((2 * m.toNat + 1 : ℕ) : ℤ) = 2 * m + 1 := by omega
    have ha' : a = b * q ^ (2 * m.toNat + 1) := by rw [ha, ← hexp, zpow_natCast]
    exact entry12_terminating_cfDen_div_cfNum ha' hq hden
  · have hm_lt : m < 0 := not_le.mp hm
    have hqne : q ≠ 0 := hq0 hm_lt
    have hk : k = (-m - 1).toNat := by simp [k, hm]
    rw [hk]
    have hb : b = a * q ^ (2 * (-m - 1).toNat + 1) := by
      have hexp : (2 * m + 1) + ((2 * (-m - 1).toNat + 1 : ℕ) : ℤ) = 0 := by omega
      rw [ha, mul_assoc, ← zpow_natCast, ← zpow_add₀ hqne, hexp, zpow_zero, mul_one]
    have hres := entry12_terminating_cfDen_div_cfNum hb hq (by rwa [mul_comm])
    have hd : entry12Den b a q = entry12Den a b q := funext fun j ↦ entry12Den_comm b a q j
    have hn : entry12Num b a q = entry12Num a b q := funext fun j ↦ entry12Num_comm b a q j
    rwa [hd, hn, mul_comm (TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)),
      mul_comm (TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4))] at hres

/-- **Counterexample to the condition $a = b^{2m + 1}$**: omitting the base factor $q$ from the
terminating condition $a = b q^{2m + 1}$ allows $m = 0$, $a = 1$, $b = 1$, and
$q = 1 / 2 \in \mathbb{R}$ with $\lVert q \rVert < 1$, where the infinite-product quotient is
strictly positive yet every partial denominator `entry12Den 1 1 (1/2) k` vanishes identically. -/
theorem entry12_prose_typo_counterexample :
    let m : ℕ := 0; let a : ℝ := 1; let b : ℝ := 1; let q : ℝ := 1 / 2
    a = b ^ (2 * m + 1) ∧ ‖q‖ < 1 ∧
      0 < (TauCeti.qPochhammerInf (a ^ 2 * q ^ 3) (q ^ 4) *
            TauCeti.qPochhammerInf (b ^ 2 * q ^ 3) (q ^ 4)) /
          (TauCeti.qPochhammerInf (a ^ 2 * q) (q ^ 4) *
            TauCeti.qPochhammerInf (b ^ 2 * q) (q ^ 4)) ∧
      ∀ k : ℕ, entry12Den a b q k = 0 := by
  refine ⟨by norm_num, by norm_num, ?_, fun k ↦ by cases k <;> simp⟩
  have hq4 : ‖((1 / 2 : ℝ) ^ 4)‖ < 1 := by norm_num
  have hpos : ∀ w : ℝ, 0 ≤ w → w < 1 → 0 < TauCeti.qPochhammerInf w ((1 / 2 : ℝ) ^ 4) := by
    intro w hw0 hw1
    exact lt_of_le_of_ne
      (ge_of_tendsto (TauCeti.tendsto_qPochhammer hq4 w) <| Filter.Eventually.of_forall fun n ↦
        (TauCeti.qPochhammer_pos hw1 (by norm_num) (by norm_num) n).le)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by rwa [Real.norm_of_nonneg hw0])).symm
  exact div_pos (mul_pos (hpos _ (by norm_num) (by norm_num)) (hpos _ (by norm_num) (by norm_num)))
    (mul_pos (hpos _ (by norm_num) (by norm_num)) (hpos _ (by norm_num) (by norm_num)))

end Entry12Terminating

end Papers.arxiv_2305_14988
