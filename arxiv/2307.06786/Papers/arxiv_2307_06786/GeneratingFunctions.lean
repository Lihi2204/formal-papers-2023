module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen O'Hara, Dennis Stanton, "Notes for
   Neighborly Partitions", arXiv:2307.06786v1, https://arxiv.org/abs/2307.06786v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06786.Defs
public import Papers.arxiv_2307_06786.Signature
public import Papers.arxiv_2307_06786.Recurrence
public import PaperLib.NumberTheory.QSeries.AndrewsBivariate

/-!
# Generating Functions and $q$-Difference Recurrences (`arXiv:2307.06786`, §§1, 3, 4)

This module formalizes the bivariate generating function $H(x, q)$ on the right-hand side of
Theorem 4.3 (`\label{ourmainthm}`), Ramanujan's functional equation (`main.tex:403`), the three-term
and four-term $q$-difference recurrences (`\label{RRrecur}`, Equation (4.1) and Proposition 4.2
`\label{ourgnrecur}`), recurrence uniqueness in `R⟦X⟧`, and the $x = 1$ specializations to the
infinite triple product, bilateral series, and unilateral series of Proposition 3.4
(`\label{MMRR14}`) and Theorem 1.1 (`\label{MMthm}`).
-/

public section

namespace Papers.arxiv_2307_06786

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ## §4.1 Right-Hand Side Series $H(x, q)$ of Theorem 4.3 (`\label{ourmainthm}`) -/

private lemma two_mul_pent_sub (k : ℕ) : 2 * ((5 * k ^ 2 - k) / 2) = 5 * k ^ 2 - k := by
  refine Nat.mul_div_cancel' ?_
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · refine ⟨10 * m ^ 2 - m, ?_⟩
    have h1 : 2 * m ≤ 5 * (2 * m) ^ 2 := by nlinarith
    have h2 : m ≤ 10 * m ^ 2 := by nlinarith
    zify [h1, h2]; ring
  · refine ⟨10 * m ^ 2 + 9 * m + 2, ?_⟩
    have h1 : 2 * m + 1 ≤ 5 * (2 * m + 1) ^ 2 := by nlinarith
    zify [h1]; ring

private lemma two_mul_pent_add (n : ℕ) : 2 * ((5 * n ^ 2 + n) / 2) = 5 * n ^ 2 + n := by
  refine Nat.mul_div_cancel' ?_
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · exact ⟨10 * m ^ 2 + m, by ring⟩
  · exact ⟨10 * m ^ 2 + 11 * m + 3, by ring⟩

private lemma andrewsH_two_two_exp (n : ℕ) :
    (2 * 2 + 1) * n * (n + 1) / 2 - 2 * n = (5 * n ^ 2 + n) / 2 := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  have htri : 2 * ((2 * 2 + 1) * n * (n + 1) / 2) = 5 * n ^ 2 + 5 * n := by
    rw [show (2 * 2 + 1) * n * (n + 1) = 5 * (n * (n + 1)) by ring]
    exact (Nat.mul_div_cancel' (dvd_mul_of_dvd_right
      (even_iff_two_dvd.mp (Nat.even_mul_succ_self n)) 5)).trans (by ring)
  rw [Nat.mul_sub_left_distrib, htri, two_mul_pent_add]; omega

private lemma pent_sub_succ (n : ℕ) :
    (5 * (n + 1) ^ 2 - (n + 1)) / 2 = (5 * n ^ 2 + n) / 2 + (4 * n + 2) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_pent_sub (n + 1), Nat.mul_add, two_mul_pent_add n]
  have hle : n + 1 ≤ 5 * (n + 1) ^ 2 := by nlinarith
  zify [hle]; ring

private lemma pent_add_succ (n : ℕ) :
    (5 * (n + 1) ^ 2 + (n + 1)) / 2 = (5 * (n + 1) ^ 2 - (n + 1)) / 2 + (n + 1) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_pent_add (n + 1), Nat.mul_add, two_mul_pent_sub (n + 1)]
  have hle : n + 1 ≤ 5 * (n + 1) ^ 2 := by nlinarith
  zify [hle]; ring

private lemma le_pent_sub (k : ℕ) : k ≤ (5 * k ^ 2 - k) / 2 := by
  have h := two_mul_pent_sub k
  rcases k with _ | m
  · simp
  · have hle : m + 1 ≤ 5 * (m + 1) ^ 2 := by nlinarith
    zify [hle] at h ⊢; nlinarith

private lemma constantCoeff_qPochhammer_X (S : Type*) [CommRing S] (k : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer (PowerSeries.X : S⟦X⟧) PowerSeries.X k) =
      1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, f k) = ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

/-- The `k`-th summand (`k ≥ 1`) of the right-hand side series $H(x, q)$ of Theorem 4.3
(`\label{ourmainthm}`, `main.tex:395-397`) in `(Polynomial R)⟦X⟧`, where `X` represents $q$ and
`C Polynomial.X` represents $x$:
$$T_k(x, q) = \frac{(-1)^k x^{2k}}{(q; q)_k} q^{(5k^2 - k)/2} (x q; q)_{k - 1} (1 - x q^{2k}).$$ -/
noncomputable def mainRhsTerm (R : Type*) [CommRing R] (k : ℕ) : (Polynomial R)⟦X⟧ :=
  (-1 : (Polynomial R)⟦X⟧) ^ k * (PowerSeries.C (Polynomial.X : Polynomial R)) ^ (2 * k) *
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) 1 *
    (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * k ^ 2 - k) / 2) *
    QAnalogue.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X) PowerSeries.X (k - 1) *
    (1 - PowerSeries.C Polynomial.X * (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * k))

/-- Definitional formula for `mainRhsTerm`. -/
theorem mainRhsTerm_def (R : Type*) [CommRing R] (k : ℕ) :
    mainRhsTerm R k =
      (-1 : (Polynomial R)⟦X⟧) ^ k * (PowerSeries.C (Polynomial.X : Polynomial R)) ^ (2 * k) *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) 1 *
        (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * k ^ 2 - k) / 2) *
        QAnalogue.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X) PowerSeries.X (k - 1) *
        (1 - PowerSeries.C Polynomial.X * (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * k)) := by rfl

private lemma X_pow_dvd_mainRhsTerm (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.X : (Polynomial R)⟦X⟧) ^ k ∣ mainRhsTerm R k := by
  rw [mainRhsTerm_def]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (le_pent_sub k)) _) _) _

/-- The right-hand side formal power series $H(x, q)$ of Theorem 4.3
(`\label{ourmainthm}`, `main.tex:395-397`) in `(Polynomial R)⟦X⟧`:
$$H(x, q) = 1 + \sum_{k=1}^\infty \frac{(-1)^k x^{2k}}{(q; q)_k} q^{(5k^2 - k)/2}
  (x q; q)_{k - 1} (1 - x q^{2k}).$$ -/
noncomputable def mainRhsSeries (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff m (1 + ∑ k ∈ Finset.Icc 1 m, mainRhsTerm R k)

/-- Definitional formula for `mainRhsSeries`. -/
theorem mainRhsSeries_def (R : Type*) [CommRing R] :
    mainRhsSeries R = PowerSeries.mk fun m ↦
      PowerSeries.coeff m (1 + ∑ k ∈ Finset.Icc 1 m, mainRhsTerm R k) := by rfl

/-- Coefficient extraction for `mainRhsSeries`. -/
@[simp] theorem coeff_mainRhsSeries (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (mainRhsSeries R) =
      PowerSeries.coeff m (1 + ∑ k ∈ Finset.Icc 1 m, mainRhsTerm R k) :=
  PowerSeries.coeff_mk m _

/-- The constant coefficient of `mainRhsSeries R` is `1`. -/
@[simp] theorem constantCoeff_mainRhsSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (mainRhsSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mainRhsSeries]; simp

/-- Coefficientwise convergence of the series $\sum_{k=0}^\infty T_{k+1}(x, q)$ to
`mainRhsSeries R - 1`. -/
theorem hasSum_mainRhsTerm (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)] :
    HasSum (fun k : ℕ ↦ mainRhsTerm R (k + 1)) (mainRhsSeries R - 1) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m
  rw [map_sub, coeff_mainRhsSeries, map_add, add_sub_cancel_left,
    sum_Icc_one_eq_sum_range (mainRhsTerm R) m, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    PowerSeries.X_pow_dvd_iff.mp
      ((pow_dvd_pow PowerSeries.X (by rw [Finset.mem_range, not_lt] at hk; omega)).trans
        (X_pow_dvd_mainRhsTerm R (k + 1))) m (Nat.lt_succ_self m)

/-- `tsum` representation of `mainRhsSeries R` over a Hausdorff polynomial ring. -/
theorem mainRhsSeries_eq_one_add_tsum (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)]
    [T2Space (Polynomial R)] :
    mainRhsSeries R = 1 + ∑' k : ℕ, mainRhsTerm R (k + 1) := by
  rw [(hasSum_mainRhsTerm R).tsum_eq, add_sub_cancel]

/-- **Algebraic equivalence of `mainRhsSeries R` and Andrews's $H_{2, 2}(x, q)$
(`main.tex:395-397`)**:
Telescoping the partial sums of `mainRhsSeries R` shows that `mainRhsSeries R` coincides with
`PowerSeries.andrewsH R 2 2`. -/
theorem mainRhsSeries_eq_andrewsH (R : Type*) [CommRing R] :
    mainRhsSeries R = PowerSeries.andrewsH R 2 2 := by
  let x : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X
  let P : ℕ → (Polynomial R)⟦X⟧ := QAnalogue.qPochhammer (x * PowerSeries.X) PowerSeries.X
  let Q : ℕ → (Polynomial R)⟦X⟧ :=
    QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X
  let QI : ℕ → (Polynomial R)⟦X⟧ := fun n ↦ PowerSeries.invOfUnit (Q n) 1
  let U : ℕ → (Polynomial R)⟦X⟧ := fun n ↦
    (-1 : (Polynomial R)⟦X⟧) ^ n * P n * QI n * x ^ (2 * n) *
      (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * n ^ 2 + n) / 2)
  let V : ℕ → (Polynomial R)⟦X⟧ := fun n ↦
    U n * x ^ 2 * (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (4 * n + 2)
  have hQI_step : ∀ n : ℕ, QI (n + 1) * (1 - PowerSeries.X ^ (n + 1)) = QI n := fun n ↦ by
    dsimp only [QI, Q]
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (constantCoeff_qPochhammer_X (Polynomial R) n ▸ isUnit_one)).mul_left_cancel ?_
    rw [PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X (Polynomial R) n),
      show QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X n *
          (PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X (n + 1)) 1 *
            (1 - PowerSeries.X ^ (n + 1))) =
        (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X n *
          (1 - PowerSeries.X * PowerSeries.X ^ n)) *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X (n + 1)) 1 by
        rw [← pow_succ']; ring,
      ← QAnalogue.qPochhammer_succ_right,
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X (Polynomial R) (n + 1))]
  have hH_term : ∀ n : ℕ, PowerSeries.andrewsHTerm R 2 2 n = U n - V n := fun n ↦ by
    rw [PowerSeries.andrewsHTerm_def, andrewsH_two_two_exp n]; dsimp only [U, V, P, QI, Q, x]
    rw [show (2 * n + 1) * 2 = 4 * n + 2 by ring]; ring
  have hT_term : ∀ n : ℕ, mainRhsTerm R (n + 1) = U (n + 1) - V n := fun n ↦ by
    have hU : U (n + 1) =
        (-1 : (Polynomial R)⟦X⟧) ^ (n + 1) * P n * (1 - x * PowerSeries.X ^ (n + 1)) *
          QI (n + 1) * x ^ (2 * (n + 1)) *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * (n + 1) ^ 2 - (n + 1)) / 2) *
          PowerSeries.X ^ (n + 1) := by
      dsimp only [U]
      have hP : P (n + 1) = P n * (1 - x * PowerSeries.X ^ (n + 1)) := by
        dsimp only [P]; rw [QAnalogue.qPochhammer_succ_right, mul_assoc, ← pow_succ']
      rw [hP, pent_add_succ n, pow_add]; ring
    have hV : V n =
        (-1 : (Polynomial R)⟦X⟧) ^ n * P n * QI (n + 1) * (1 - PowerSeries.X ^ (n + 1)) *
          x ^ (2 * (n + 1)) *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * (n + 1) ^ 2 - (n + 1)) / 2) := by
      dsimp only [V, U]
      rw [← hQI_step n, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add x (2 * n) 2,
        pent_sub_succ n, pow_add (PowerSeries.X : (Polynomial R)⟦X⟧)]; ring
    have hM : mainRhsTerm R (n + 1) =
        (-1 : (Polynomial R)⟦X⟧) ^ (n + 1) * x ^ (2 * (n + 1)) * QI (n + 1) *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * (n + 1) ^ 2 - (n + 1)) / 2) * P n *
          (1 - x * (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * (n + 1))) := by
      rw [mainRhsTerm_def, Nat.add_sub_cancel]
    rw [hM, hU, hV, pow_succ (-1 : (Polynomial R)⟦X⟧) n,
      show 2 * (n + 1) = (n + 1) + (n + 1) by ring,
      pow_add (PowerSeries.X : (Polynomial R)⟦X⟧) (n + 1) (n + 1)]; ring
  have htel : ∀ m : ℕ, 1 + (∑ n ∈ Finset.range m, mainRhsTerm R (n + 1)) =
      (∑ n ∈ Finset.range (m + 1), PowerSeries.andrewsHTerm R 2 2 n) + V m := fun m ↦ by
    induction m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, add_zero, Finset.range_one,
        Finset.sum_singleton, hH_term 0]
      have hU0 : U 0 = 1 := by
        dsimp only [U, P, QI, Q]
        have hinv1 : PowerSeries.invOfUnit (1 : (Polynomial R)⟦X⟧) 1 = 1 := by
          simpa using PowerSeries.mul_invOfUnit (1 : (Polynomial R)⟦X⟧) 1 (map_one _)
        simp [hinv1]
      rw [hU0]; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih,
        Finset.sum_range_succ _ (m + 1), hT_term m, hH_term (m + 1)]; ring
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_mainRhsSeries, PowerSeries.coeff_andrewsH,
    sum_Icc_one_eq_sum_range (mainRhsTerm R) m, htel m, map_add]
  have hVm : PowerSeries.coeff m (V m) = 0 := by
    refine PowerSeries.X_pow_dvd_iff.mp ?_ m (Nat.lt_succ_self m)
    dsimp only [V]; exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _
  rw [hVm, add_zero]

/-! ## §4.2 Ramanujan's Functional Equation and Recurrences (4.1) & Proposition 4.2 -/

/-- **Ramanujan's functional equation (`main.tex:403`)** for
$J_{2, 2}(x, q) = H(x, q) / (x q; q)_\infty$:
$$J_{2, 2}(x, q) - J_{2, 2}(x q, q) = x q \, J_{2, 2}(x q^2, q).$$ -/
theorem ramanujan_functional_eq_andrewsJ (R : Type*) [CommRing R] :
    PowerSeries.andrewsJ R 2 2 - PowerSeries.shiftXQ R (PowerSeries.andrewsJ R 2 2) =
      (PowerSeries.C Polynomial.X * PowerSeries.X) *
        PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (PowerSeries.andrewsJ R 2 2)) := by
  have h2 := PowerSeries.andrewsJ_sub_pred R (r := 2) (i := 2) (by omega) (by omega)
  have h1 := PowerSeries.andrewsJ_sub_pred R (r := 2) (i := 1) (by omega) (by omega)
  rw [show 2 - 1 = 1 from rfl, show 2 - 2 + 1 = 1 from rfl, pow_one] at h2
  rw [show 1 - 1 = 0 from rfl, show 2 - 1 + 1 = 2 from rfl, PowerSeries.andrewsJ_zero,
    sub_zero, pow_zero, one_mul] at h1
  rwa [h1] at h2

/-- **Functional equation for $H(x, q)$ (`main.tex:403`, cleared-denominator form)**:
$$H(x, q) - (1 - x q) H(x q, q) = x q (1 - x q) (1 - x q^2) H(x q^2, q).$$ -/
theorem mainRhsSeries_functional_eq (R : Type*) [CommRing R] :
    mainRhsSeries R -
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X) *
        PowerSeries.shiftXQ R (mainRhsSeries R) =
    (PowerSeries.C Polynomial.X * PowerSeries.X) *
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X) *
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) *
      PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (mainRhsSeries R)) := by
  rw [mainRhsSeries_eq_andrewsH R]
  have h2 := PowerSeries.andrewsH_sub_pred R (r := 2) (i := 2) (by omega) (by omega)
  have h1 := PowerSeries.andrewsH_sub_pred R (r := 2) (i := 1) (by omega) (by omega)
  rw [show 2 - 1 = 1 from rfl, show 2 - 2 + 1 = 1 from rfl, pow_one] at h2
  rw [show 1 - 1 = 0 from rfl, show 2 - 1 + 1 = 2 from rfl, PowerSeries.andrewsH_zero,
    sub_zero, pow_zero, one_mul] at h1
  rw [h1, map_mul, map_sub, map_one, map_mul, PowerSeries.shiftXQ_C_X,
    PowerSeries.shiftXQ_X] at h2
  linear_combination h2

/-- The coefficient $H_n(q) \in R\llbracket X \rrbracket$ of $x^n$ in $H(x, q)$
(`main.tex:405`). -/
noncomputable def mainRhsCoeff (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ (PowerSeries.coeff N (mainRhsSeries R)).coeff n

/-- Definitional formula for `mainRhsCoeff`. -/
theorem mainRhsCoeff_def (R : Type*) [CommRing R] (n : ℕ) :
    mainRhsCoeff R n = PowerSeries.mk fun N ↦ (PowerSeries.coeff N (mainRhsSeries R)).coeff n := by
  rfl

/-- Coefficient extraction for `mainRhsCoeff`. -/
@[simp] theorem coeff_mainRhsCoeff (R : Type*) [CommRing R] (n N : ℕ) :
    PowerSeries.coeff N (mainRhsCoeff R n) = (PowerSeries.coeff N (mainRhsSeries R)).coeff n :=
  PowerSeries.coeff_mk N _

private noncomputable def xCoeff {R : Type*} [CommRing R] (f : (Polynomial R)⟦X⟧) (n : ℕ) :
    R⟦X⟧ := PowerSeries.mk fun N ↦ (PowerSeries.coeff N f).coeff n

private lemma coeff_xCoeff {R : Type*} [CommRing R] (f : (Polynomial R)⟦X⟧) (n N : ℕ) :
    PowerSeries.coeff N (xCoeff f n) = (PowerSeries.coeff N f).coeff n :=
  PowerSeries.coeff_mk N _

private lemma xCoeff_add {R : Type*} [CommRing R] (f g : (Polynomial R)⟦X⟧) (n : ℕ) :
    xCoeff (f + g) n = xCoeff f n + xCoeff g n := PowerSeries.ext fun N ↦ by simp [coeff_xCoeff]

private lemma xCoeff_sub {R : Type*} [CommRing R] (f g : (Polynomial R)⟦X⟧) (n : ℕ) :
    xCoeff (f - g) n = xCoeff f n - xCoeff g n := PowerSeries.ext fun N ↦ by simp [coeff_xCoeff]

private lemma xCoeff_X_pow_mul {R : Type*} [CommRing R] (d : ℕ) (f : (Polynomial R)⟦X⟧) (n : ℕ) :
    xCoeff ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ d * f) n =
      (PowerSeries.X : R⟦X⟧) ^ d * xCoeff f n :=
  PowerSeries.ext fun N ↦ by
    rw [coeff_xCoeff, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [coeff_xCoeff]

private lemma xCoeff_X_mul {R : Type*} [CommRing R] (f : (Polynomial R)⟦X⟧) (n : ℕ) :
    xCoeff ((PowerSeries.X : (Polynomial R)⟦X⟧) * f) n = (PowerSeries.X : R⟦X⟧) * xCoeff f n := by
  simpa using xCoeff_X_pow_mul 1 f n

private lemma xCoeff_C_X_mul_succ {R : Type*} [CommRing R] (f : (Polynomial R)⟦X⟧) (n : ℕ) :
    xCoeff (PowerSeries.C (Polynomial.X : Polynomial R) * f) (n + 1) = xCoeff f n :=
  PowerSeries.ext fun N ↦ by
    rw [coeff_xCoeff, coeff_xCoeff, PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul]

private lemma xCoeff_C_X_mul_zero {R : Type*} [CommRing R] (f : (Polynomial R)⟦X⟧) :
    xCoeff (PowerSeries.C (Polynomial.X : Polynomial R) * f) 0 = 0 :=
  PowerSeries.ext fun N ↦ by
    rw [coeff_xCoeff, PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul_zero, map_zero]

private lemma xCoeff_shiftXQ {R : Type*} [CommRing R] (f : (Polynomial R)⟦X⟧) (n : ℕ) :
    xCoeff (PowerSeries.shiftXQ R f) n = (PowerSeries.X : R⟦X⟧) ^ n * xCoeff f n :=
  PowerSeries.ext fun N ↦ by
    rw [coeff_xCoeff, PowerSeries.coeff_coeff_shiftXQ, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [coeff_xCoeff]

private lemma isUnit_one_sub_X_pow (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (1 - (PowerSeries.X : R⟦X⟧) ^ n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  exact isUnit_one

private lemma coeff_mainRhsTerm_lt (R : Type*) [CommRing R] {k j N : ℕ}
    (hj : j < 2 * k) : (PowerSeries.coeff N (mainRhsTerm R k)).coeff j = 0 := by
  have hterm : mainRhsTerm R k =
      PowerSeries.C ((Polynomial.X : Polynomial R) ^ (2 * k)) *
        ((-1 : (Polynomial R)⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) 1 *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ ((5 * k ^ 2 - k) / 2) *
          QAnalogue.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X) PowerSeries.X
            (k - 1) *
          (1 - PowerSeries.C Polynomial.X * (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * k))) := by
    rw [mainRhsTerm_def, map_pow]; ring
  rw [hterm, PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp [show ¬ 2 * k ≤ j by omega]

/-- Base value $H_0(q) = 1$ (`main.tex:395, 408`). -/
@[simp] theorem mainRhsCoeff_zero (R : Type*) [CommRing R] :
    mainRhsCoeff R 0 = 1 := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_mainRhsCoeff, coeff_mainRhsSeries, map_add, map_sum, Polynomial.coeff_add,
    coeff_sum, PowerSeries.coeff_one,
    Finset.sum_eq_zero fun k hk ↦
      coeff_mainRhsTerm_lt R (by have := (Finset.mem_Icc.mp hk).1; omega),
    add_zero, PowerSeries.coeff_one]
  by_cases hN : N = 0 <;> simp [hN]

/-- Base value $H_1(q) = 0$ (`main.tex:395, 408`). -/
@[simp] theorem mainRhsCoeff_one (R : Type*) [CommRing R] :
    mainRhsCoeff R 1 = 0 := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_mainRhsCoeff, coeff_mainRhsSeries, map_add, map_sum, Polynomial.coeff_add,
    coeff_sum, PowerSeries.coeff_one, map_zero,
    Finset.sum_eq_zero fun k hk ↦
      coeff_mainRhsTerm_lt R (by have := (Finset.mem_Icc.mp hk).1; omega),
    add_zero]
  by_cases hN : N = 0 <;> simp [hN, Polynomial.coeff_one]

private lemma mainRhsSeries_expanded_functional_eq (R : Type*) [CommRing R] :
    mainRhsSeries R - PowerSeries.shiftXQ R (mainRhsSeries R) +
        PowerSeries.C Polynomial.X * (PowerSeries.X * PowerSeries.shiftXQ R (mainRhsSeries R)) =
      PowerSeries.C Polynomial.X *
          (PowerSeries.X * PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (mainRhsSeries R))) -
        PowerSeries.C Polynomial.X * (PowerSeries.C Polynomial.X *
          (PowerSeries.X ^ 2 *
              PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (mainRhsSeries R)) +
            PowerSeries.X ^ 3 *
              PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (mainRhsSeries R)))) +
        PowerSeries.C Polynomial.X * (PowerSeries.C Polynomial.X * (PowerSeries.C Polynomial.X *
          (PowerSeries.X ^ 4 *
            PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (mainRhsSeries R))))) := by
  linear_combination mainRhsSeries_functional_eq R

/-- Base recurrence value $(1 - q^2) H_2(q) = -(q^2 + q^3)$ (`main.tex:395, 408`). -/
theorem one_sub_X_sq_mul_mainRhsCoeff_two (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * mainRhsCoeff R 2 =
      -((PowerSeries.X : R⟦X⟧) ^ 2 + (PowerSeries.X : R⟦X⟧) ^ 3) := by
  have h := congrArg (fun f ↦ xCoeff f 2) (mainRhsSeries_expanded_functional_eq R)
  simp only [xCoeff_add, xCoeff_sub, xCoeff_C_X_mul_succ, xCoeff_C_X_mul_zero, xCoeff_X_mul,
    xCoeff_X_pow_mul, xCoeff_shiftXQ] at h
  change mainRhsCoeff R 2 - PowerSeries.X ^ 2 * mainRhsCoeff R 2 +
      PowerSeries.X * (PowerSeries.X ^ 1 * mainRhsCoeff R 1) =
    PowerSeries.X * (PowerSeries.X ^ 1 * (PowerSeries.X ^ 1 * mainRhsCoeff R 1)) -
      (PowerSeries.X ^ 2 * (PowerSeries.X ^ 0 * (PowerSeries.X ^ 0 * mainRhsCoeff R 0)) +
        PowerSeries.X ^ 3 * (PowerSeries.X ^ 0 * (PowerSeries.X ^ 0 * mainRhsCoeff R 0))) +
      0 at h
  rw [mainRhsCoeff_zero, mainRhsCoeff_one] at h
  linear_combination h

/-- **Equation (4.1) (`\label{RRrecur}`, `main.tex:408`)**: For all $n \ge 3$, the coefficient
$H_n(q) = \mathrm{mainRhsCoeff}\ R\ n$ satisfies the three-term recurrence
$$(1 - q^n) H_n = -q^n (1 - q^{n-1}) H_{n-1} - (q^{2n-2} + q^{2n-1}) H_{n-2} + q^{2n-2} H_{n-3}.$$
-/
theorem mainRhsCoeff_rrrecur (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ n) * mainRhsCoeff R n =
      -(PowerSeries.X : R⟦X⟧) ^ n * (1 - (PowerSeries.X : R⟦X⟧) ^ (n - 1)) *
        mainRhsCoeff R (n - 1) -
      ((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (2 * n - 1)) *
        mainRhsCoeff R (n - 2) +
      (PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) * mainRhsCoeff R (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := congrArg (fun f ↦ xCoeff f (m + 3)) (mainRhsSeries_expanded_functional_eq R)
  simp only [xCoeff_add, xCoeff_sub, xCoeff_C_X_mul_succ, xCoeff_X_mul, xCoeff_X_pow_mul,
    xCoeff_shiftXQ] at h
  change mainRhsCoeff R (m + 3) - PowerSeries.X ^ (m + 3) * mainRhsCoeff R (m + 3) +
      PowerSeries.X * (PowerSeries.X ^ (m + 2) * mainRhsCoeff R (m + 2)) =
    PowerSeries.X * (PowerSeries.X ^ (m + 2) * (PowerSeries.X ^ (m + 2) * mainRhsCoeff R (m + 2))) -
      (PowerSeries.X ^ 2 * (PowerSeries.X ^ (m + 1) *
          (PowerSeries.X ^ (m + 1) * mainRhsCoeff R (m + 1))) +
        PowerSeries.X ^ 3 * (PowerSeries.X ^ (m + 1) *
          (PowerSeries.X ^ (m + 1) * mainRhsCoeff R (m + 1)))) +
      PowerSeries.X ^ 4 * (PowerSeries.X ^ m * (PowerSeries.X ^ m * mainRhsCoeff R m)) at h
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, show 2 * (m + 3) - 2 = 2 + (m + 1) + (m + 1) by omega,
    show 2 * (m + 3) - 1 = 3 + (m + 1) + (m + 1) by omega]
  have hp1 : (PowerSeries.X : R⟦X⟧) * (PowerSeries.X ^ (m + 2) * mainRhsCoeff R (m + 2)) =
      PowerSeries.X ^ (m + 3) * mainRhsCoeff R (m + 2) := by rw [← mul_assoc, ← pow_succ']
  have hp2 : (PowerSeries.X : R⟦X⟧) *
      (PowerSeries.X ^ (m + 2) * (PowerSeries.X ^ (m + 2) * mainRhsCoeff R (m + 2))) =
      PowerSeries.X ^ (m + 3) * PowerSeries.X ^ (m + 2) * mainRhsCoeff R (m + 2) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  have hp3 : (PowerSeries.X : R⟦X⟧) ^ (2 + (m + 1) + (m + 1)) =
      PowerSeries.X ^ 2 * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ (m + 1) := by
    rw [pow_add, pow_add]
  have hp4 : (PowerSeries.X : R⟦X⟧) ^ (3 + (m + 1) + (m + 1)) =
      PowerSeries.X ^ 3 * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ (m + 1) := by
    rw [pow_add, pow_add]
  have hp5 : (PowerSeries.X : R⟦X⟧) ^ 4 *
      (PowerSeries.X ^ m * (PowerSeries.X ^ m * mainRhsCoeff R m)) =
      PowerSeries.X ^ (2 + (m + 1) + (m + 1)) * mainRhsCoeff R m := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show 4 + m + m = 2 + (m + 1) + (m + 1) by omega]
  rw [hp1, hp2, hp5] at h; rw [hp3, hp4]; linear_combination h

/-- Base recurrence value $(1 - q^3) H_3(q) = q^4 + q^5 + q^6$ (`main.tex:395, 408`). -/
theorem one_sub_X_cube_mul_mainRhsCoeff_three (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 3) * mainRhsCoeff R 3 =
      (PowerSeries.X : R⟦X⟧) ^ 4 + (PowerSeries.X : R⟦X⟧) ^ 5 + (PowerSeries.X : R⟦X⟧) ^ 6 := by
  have h := mainRhsCoeff_rrrecur R (n := 3) (by omega)
  simp only [Nat.reduceSub, Nat.reduceMul, mainRhsCoeff_one, mainRhsCoeff_zero, mul_zero,
    sub_zero, mul_one] at h
  have h2 := one_sub_X_sq_mul_mainRhsCoeff_two R
  calc (1 - (PowerSeries.X : R⟦X⟧) ^ 3) * mainRhsCoeff R 3
      = -(PowerSeries.X : R⟦X⟧) ^ 3 * ((1 - PowerSeries.X ^ 2) * mainRhsCoeff R 2) +
          PowerSeries.X ^ 4 := by linear_combination h
    _ = (PowerSeries.X : R⟦X⟧) ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by rw [h2]; ring

/-- **Iterated Four-Term Recurrence (`main.tex:410`, Proposition 4.2 `\label{ourgnrecur}`)**:
For all $n \ge 4$, iterating Equation (4.1) on $(1 - q^{n-1}) H_{n-1}$ shows that
$H_n(q) = \mathrm{mainRhsCoeff}\ R\ n$ satisfies Proposition 4.2's recurrence:
$$(1 - q^n) H_n = -(q^{2n-2} + q^{3n-3}) H_{n-2}
  + (q^{2n-2} + q^{3n-4} + q^{3n-3}) H_{n-3} - q^{3n-4} H_{n-4}.$$ -/
theorem mainRhsCoeff_ourgnrecur (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ n) * mainRhsCoeff R n =
      -((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * n - 3)) *
        mainRhsCoeff R (n - 2) +
      ((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * n - 4) +
        (PowerSeries.X : R⟦X⟧) ^ (3 * n - 3)) * mainRhsCoeff R (n - 3) -
      (PowerSeries.X : R⟦X⟧) ^ (3 * n - 4) * mainRhsCoeff R (n - 4) := by
  have h1 := mainRhsCoeff_rrrecur R (n := n) (by omega)
  have h2 := mainRhsCoeff_rrrecur R (n := n - 1) (by omega)
  simp only [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega, show 2 * (n - 1) - 2 = 2 * n - 4 by omega,
    show 2 * (n - 1) - 1 = 2 * n - 3 by omega] at h2
  have hsub : -(PowerSeries.X : R⟦X⟧) ^ n * (1 - PowerSeries.X ^ (n - 1)) *
        mainRhsCoeff R (n - 1) =
      -(PowerSeries.X : R⟦X⟧) ^ n * ((1 - PowerSeries.X ^ (n - 1)) * mainRhsCoeff R (n - 1)) := by
    ring
  rw [hsub, h2] at h1
  have hp1 : (PowerSeries.X : R⟦X⟧) ^ n * PowerSeries.X ^ (n - 1) =
      PowerSeries.X ^ (2 * n - 1) := by rw [← pow_add, show n + (n - 1) = 2 * n - 1 by omega]
  have hp2 : (PowerSeries.X : R⟦X⟧) ^ (2 * n - 1) * PowerSeries.X ^ (n - 2) =
      PowerSeries.X ^ (3 * n - 3) := by
    rw [← pow_add, show 2 * n - 1 + (n - 2) = 3 * n - 3 by omega]
  have hp3 : (PowerSeries.X : R⟦X⟧) ^ n * PowerSeries.X ^ (2 * n - 4) =
      PowerSeries.X ^ (3 * n - 4) := by rw [← pow_add, show n + (2 * n - 4) = 3 * n - 4 by omega]
  have hp4 : (PowerSeries.X : R⟦X⟧) ^ n * PowerSeries.X ^ (2 * n - 3) =
      PowerSeries.X ^ (3 * n - 3) := by rw [← pow_add, show n + (2 * n - 3) = 3 * n - 3 by omega]
  calc (1 - (PowerSeries.X : R⟦X⟧) ^ n) * mainRhsCoeff R n
      = ((PowerSeries.X : R⟦X⟧) ^ n * PowerSeries.X ^ (n - 1) * (1 - PowerSeries.X ^ (n - 2)) -
          (PowerSeries.X ^ (2 * n - 2) + PowerSeries.X ^ (2 * n - 1))) * mainRhsCoeff R (n - 2) +
        (PowerSeries.X ^ (2 * n - 2) + PowerSeries.X ^ n * PowerSeries.X ^ (2 * n - 4) +
          PowerSeries.X ^ n * PowerSeries.X ^ (2 * n - 3)) * mainRhsCoeff R (n - 3) -
        (PowerSeries.X ^ n * PowerSeries.X ^ (2 * n - 4)) * mainRhsCoeff R (n - 4) := by
        linear_combination h1
    _ = _ := by rw [hp1, mul_sub, mul_one, hp2, hp3, hp4]; ring

/-- **Recurrence Uniqueness Theorem (`main.tex:410-411`)**:
Any sequence $F : \mathbb{N} \to R\llbracket X \rrbracket$ satisfying the base cases
$F_0 = 1$, $F_1 = 0$, $(1 - q^2) F_2 = -(q^2 + q^3)$, $(1 - q^3) F_3 = q^4 + q^5 + q^6$ and
Proposition 4.2's four-term recurrence for all $n \ge 4$ satisfies
$F_n = \mathrm{mainRhsCoeff}\ R\ n$ for all $n \in \mathbb{N}$. -/
theorem eq_mainRhsCoeff_of_ourgnrecur (R : Type*) [CommRing R] (F : ℕ → R⟦X⟧)
    (h0 : F 0 = 1) (h1 : F 1 = 0)
    (h2 : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * F 2 =
      -((PowerSeries.X : R⟦X⟧) ^ 2 + (PowerSeries.X : R⟦X⟧) ^ 3))
    (h3 : (1 - (PowerSeries.X : R⟦X⟧) ^ 3) * F 3 =
      (PowerSeries.X : R⟦X⟧) ^ 4 + (PowerSeries.X : R⟦X⟧) ^ 5 + (PowerSeries.X : R⟦X⟧) ^ 6)
    (hrec : ∀ n : ℕ, 4 ≤ n →
      (1 - (PowerSeries.X : R⟦X⟧) ^ n) * F n =
        -((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * n - 3)) *
          F (n - 2) +
        ((PowerSeries.X : R⟦X⟧) ^ (2 * n - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * n - 4) +
          (PowerSeries.X : R⟦X⟧) ^ (3 * n - 3)) * F (n - 3) -
        (PowerSeries.X : R⟦X⟧) ^ (3 * n - 4) * F (n - 4))
    (n : ℕ) : F n = mainRhsCoeff R n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · rw [h0, mainRhsCoeff_zero]
    · rw [h1, mainRhsCoeff_one]
    · exact (isUnit_one_sub_X_pow R (n := 2) (by omega)).mul_left_cancel
        (h2.trans (one_sub_X_sq_mul_mainRhsCoeff_two R).symm)
    · exact (isUnit_one_sub_X_pow R (n := 3) (by omega)).mul_left_cancel
        (h3.trans (one_sub_X_cube_mul_mainRhsCoeff_three R).symm)
    · refine (isUnit_one_sub_X_pow R (n := m + 4) (by omega)).mul_left_cancel ?_
      rw [hrec (m + 4) (by omega), mainRhsCoeff_ourgnrecur R (n := m + 4) (by omega),
        ih (m + 4 - 2) (by omega), ih (m + 4 - 3) (by omega), ih (m + 4 - 4) (by omega)]

private lemma coeff_mainRhsCoeff_eq_zero_of_lt (R : Type*) [CommRing R] (n k : ℕ)
    (hk : k < n) : PowerSeries.coeff k (mainRhsCoeff R n) = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · rw [mainRhsCoeff_one, map_zero]
    · have h2 := congrArg (PowerSeries.coeff k) (one_sub_X_sq_mul_mainRhsCoeff_two R)
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', map_neg, map_add,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow] at h2
      simpa [show ¬ 2 ≤ k by omega, show k ≠ 2 by omega, show k ≠ 3 by omega] using h2
    · have hrec := congrArg (PowerSeries.coeff k)
        (mainRhsCoeff_rrrecur R (n := m + 3) (by omega))
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul'] at hrec
      have hnot_le : ¬ m + 3 ≤ k := by omega
      simp only [hnot_le, ↓reduceIte, sub_zero] at hrec
      have h_rhs1 : PowerSeries.coeff k
          (-(PowerSeries.X : R⟦X⟧) ^ (m + 3) * (1 - PowerSeries.X ^ (m + 2)) *
            mainRhsCoeff R (m + 2)) = 0 := by
        rw [show -(PowerSeries.X : R⟦X⟧) ^ (m + 3) * (1 - PowerSeries.X ^ (m + 2)) *
              mainRhsCoeff R (m + 2) =
            -((PowerSeries.X : R⟦X⟧) ^ (m + 3) *
              ((1 - PowerSeries.X ^ (m + 2)) * mainRhsCoeff R (m + 2))) by ring,
          map_neg, PowerSeries.coeff_X_pow_mul']
        simp [hnot_le]
      have h_rhs2 : PowerSeries.coeff k
          (((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 3) - 2) +
            PowerSeries.X ^ (2 * (m + 3) - 1)) * mainRhsCoeff R (m + 1)) = 0 := by
        rw [add_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        simp [show ¬ 2 * (m + 3) - 2 ≤ k by omega, show ¬ 2 * (m + 3) - 1 ≤ k by omega]
      have h_rhs3 : PowerSeries.coeff k
          ((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 3) - 2) * mainRhsCoeff R m) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · exact ih m (by omega) (k - (2 * (m + 3) - 2)) (by omega)
        · rfl
      rw [map_add, map_sub, show m + 3 - 1 = m + 2 by omega,
        show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega,
        h_rhs1, h_rhs2, h_rhs3, sub_zero, add_zero] at hrec
      exact hrec

/-- Reconstruction of `mainRhsSeries R` from its $x^n$-coefficient series `mainRhsCoeff R n`. -/
theorem mainRhsSeries_eq_mk_mainRhsCoeff (R : Type*) [CommRing R] :
    mainRhsSeries R = PowerSeries.mk fun N ↦
      ∑ n ∈ Finset.range (N + 1),
        Polynomial.monomial n (PowerSeries.coeff N (mainRhsCoeff R n)) := by
  refine PowerSeries.ext fun N ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_sum]
  simp_rw [Polynomial.coeff_monomial, coeff_mainRhsCoeff]
  by_cases hnN : n ≤ N
  · rw [Finset.sum_eq_single n (fun j _ hjn ↦ by simp [hjn])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show j ≠ n by omega], ← coeff_mainRhsCoeff]
    exact coeff_mainRhsCoeff_eq_zero_of_lt R n N (by omega)

/-- If `∀ n, gfParts R n = mainRhsCoeff R n`, then `gfBivariate R = mainRhsSeries R`. -/
theorem gfBivariate_eq_mainRhsSeries_of_gfParts_eq (R : Type*) [CommRing R]
    (h : ∀ n : ℕ, gfParts R n = mainRhsCoeff R n) :
    gfBivariate R = mainRhsSeries R := by
  rw [gfBivariate_def, mainRhsSeries_eq_mk_mainRhsCoeff]; simp_rw [h]

/-- Evaluating the bivariate generating function `gfBivariate R` at $x = 1$ yields the univariate
generating function `gfAdmissible R` for all signed admissible neighborly partitions. -/
theorem gfAdmissible_eq_map_eval_one_gfBivariate (R : Type*) [CommRing R] :
    gfAdmissible R =
      PowerSeries.map (Polynomial.evalRingHom (1 : R)) (gfBivariate R) := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_gfAdmissible, PowerSeries.coeff_map, coeff_gfBivariate, map_sum]
  simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one, coeff_gfParts]
  have hpart : admNeighborlyOfWeight N =
      (Finset.range (N + 1)).biUnion fun n ↦ admNeighborlyWithParts n N := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_admNeighborlyWithParts,
      mem_admNeighborlyOfWeight]
    refine ⟨fun ⟨hw, hadm⟩ ↦ ⟨p.numParts, ?_, rfl, hw, hadm⟩,
      fun ⟨_, _, _, hw, hadm⟩ ↦ ⟨hw, hadm⟩⟩
    have h1 : p.mu1.card ≤ ∑ x ∈ p.mu1, x := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ p.pos_mu1 x hx
    have h2 : p.mu2.card ≤ ∑ x ∈ p.mu2, x := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ p.pos_mu2 hx
    rw [NeighborlyPair.numParts_def]; rw [NeighborlyPair.weight_def] at hw; omega
  conv_lhs => rw [hpart]
  refine Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
  rw [mem_admNeighborlyWithParts] at hpi hpj; exact hij (hpi.1.symm.trans hpj.1)

/-! ## §3 & §1 Specializations at $x = 1$: Proposition 3.4 (`\label{MMRR14}`) & Theorem 1.1 -/

/-- **Proposition 3.4 / Theorem 1.1 (`main.tex:78, 345`)**: Evaluating `mainRhsSeries R` at $x = 1$
recovers the first Rogers-Ramanujan numerator infinite product `PowerSeries.gordonProduct R 2 2`. -/
theorem map_eval_one_mainRhsSeries_eq_gordonProduct (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsSeries R) =
      PowerSeries.gordonProduct R 2 2 := by
  rw [mainRhsSeries_eq_andrewsH R,
    PowerSeries.map_eval_one_andrewsH R (r := 2) (i := 2) (by omega) (by omega)]

/-- **Proposition 3.4 infinite triple product (`\label{MMRR14}`, `main.tex:345`)**:
Evaluating `mainRhsSeries R` at $x = 1$ equals the infinite product
$\prod_{k=0}^\infty (1 - q^{5k+2})(1 - q^{5k+3})(1 - q^{5k+5})$. -/
theorem map_eval_one_mainRhsSeries_eq_tprod_triple (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsSeries R) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 2)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 3)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 5)) := by
  rw [map_eval_one_mainRhsSeries_eq_gordonProduct R,
    PowerSeries.gordonProduct_eq_tprod_triple R (r := 2) (i := 2) (by omega) (by omega)]
  refine tprod_congr fun k ↦ ?_
  rw [show (2 * 2 + 1) * (k + 1) = 5 * k + 5 by ring,
    show (2 * 2 + 1) * k + 2 = 5 * k + 2 by ring,
    show 5 * k + 5 - 2 = 5 * k + 3 by omega]; ring

private lemma gordonExp_two_two (k : ℤ) :
    (2 * ((2 : ℕ) : ℤ) + 1) * k * (k + 1) / 2 - ((2 : ℕ) : ℤ) * k = k * (5 * k + 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
  have h1 : (2 * ((2 : ℕ) : ℤ) + 1) * k * (k + 1) = 2 * (5 * m) := by
    push_cast; linear_combination 5 * hm
  have h2 : k * (5 * k + 1) = 2 * (5 * m - 2 * k) := by linear_combination 5 * hm
  rw [h1, h2, Int.mul_ediv_cancel_left _ (by norm_num),
    Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring

/-- **Proposition 3.4 bilateral series (`\label{MMRR14}`, `main.tex:346`)**:
Evaluating `mainRhsSeries R` at $x = 1$ equals the bilateral series
$\sum_{k=-\infty}^\infty (-1)^k q^{k(5k+1)/2}$. -/
theorem map_eval_one_mainRhsSeries_eq_tsum_bilateral (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsSeries R) =
      ∑' k : ℤ, (-1 : R⟦X⟧) ^ k.natAbs *
        (PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 1) / 2).toNat := by
  rw [map_eval_one_mainRhsSeries_eq_gordonProduct R,
    PowerSeries.gordonProduct_eq_tsum_bilateral R (r := 2) (i := 2) (by omega) (by omega)]
  exact tsum_congr fun k ↦ by rw [gordonExp_two_two k]

/-- Evaluating the $k$-th summand `mainRhsTerm R k` ($k \ge 1$) at $x = 1$ yields the unilateral
summand $(-1)^k q^{(5k^2 - k)/2} (1 + q^k)$ of Theorem 1.1 (`main.tex:78`). -/
theorem map_eval_one_mainRhsTerm (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsTerm R k) =
      (-1 : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ ((5 * k ^ 2 - k) / 2) *
        (1 + (PowerSeries.X : R⟦X⟧) ^ k) := by
  let ev := Polynomial.evalRingHom (1 : R)
  have hmap_inv : PowerSeries.map ev
      (PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) 1) =
      PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 := by
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (constantCoeff_qPochhammer_X R k ▸ isUnit_one)).mul_left_cancel ?_
    rw [PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X R k),
      show QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k =
        PowerSeries.map ev
          (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) by
        simp [QAnalogue.map_qPochhammer],
      ← map_mul,
      PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X (Polynomial R) k), map_one]
  have hcancel : PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 *
      QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k)) =
      1 + (PowerSeries.X : R⟦X⟧) ^ k := by
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (constantCoeff_qPochhammer_X R k ▸ isUnit_one)).mul_left_cancel ?_
    have hP : QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ k) =
        QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, QAnalogue.qPochhammer_succ_right, ← pow_succ',
        Nat.sub_add_cancel hk]
    calc QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
          (PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 *
            QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1) *
            (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k)))
        = (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
            PowerSeries.invOfUnit
              (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1) *
          (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1) *
            (1 - (PowerSeries.X : R⟦X⟧) ^ k)) *
          (1 + (PowerSeries.X : R⟦X⟧) ^ k) := by rw [show 2 * k = k + k by ring, pow_add]; ring
      _ = QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k *
            (1 + (PowerSeries.X : R⟦X⟧) ^ k) := by
          rw [PowerSeries.mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X R k), one_mul, hP]
  change PowerSeries.map ev (mainRhsTerm R k) = _
  simp only [mainRhsTerm_def, map_mul, map_sub, map_pow, map_neg, map_one, PowerSeries.map_C,
    PowerSeries.map_X, QAnalogue.map_qPochhammer, hmap_inv,
    show ev Polynomial.X = 1 by simp [ev], one_mul, one_pow, mul_one]
  calc (-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 *
        (PowerSeries.X : R⟦X⟧) ^ ((5 * k ^ 2 - k) / 2) *
        QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k))
      = (-1 : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ ((5 * k ^ 2 - k) / 2) *
          (PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1 *
            QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k - 1) *
            (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k))) := by ring
    _ = _ := by rw [hcancel]

/-- **Theorem 1.1 unilateral series (`\label{MMthm}`, `main.tex:78`)**:
Evaluating `mainRhsSeries R` at $x = 1$ equals
$1 + \sum_{k=1}^\infty (-1)^k q^{(5k^2 - k)/2} (1 + q^k)$. -/
theorem map_eval_one_mainRhsSeries_eq_one_add_tsum_unilateral (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsSeries R) =
      1 + ∑' k : ℕ, (-1 : R⟦X⟧) ^ (k + 1) *
        (PowerSeries.X : R⟦X⟧) ^ ((5 * (k + 1) ^ 2 - (k + 1)) / 2) *
        (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) := by
  have hsum : HasSum (fun k : ℕ ↦ (-1 : R⟦X⟧) ^ (k + 1) *
      (PowerSeries.X : R⟦X⟧) ^ ((5 * (k + 1) ^ 2 - (k + 1)) / 2) *
      (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)))
      (PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsSeries R) - 1) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m
    rw [map_sub, PowerSeries.coeff_map, coeff_mainRhsSeries, ← PowerSeries.coeff_map, map_add,
      map_one, map_add, add_sub_cancel_left, map_sum,
      sum_Icc_one_eq_sum_range
        (fun k ↦ PowerSeries.map (Polynomial.evalRingHom (1 : R)) (mainRhsTerm R k)) m,
      Finset.sum_congr rfl fun k _ ↦ map_eval_one_mainRhsTerm R (by omega), map_sum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hle : m + 1 ≤ (5 * (k + 1) ^ 2 - (k + 1)) / 2 := by
      rw [Finset.mem_range, not_lt] at hk
      exact (by omega : m + 1 ≤ k + 1).trans (le_pent_sub (k + 1))
    exact PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hle) _) _)
      m (Nat.lt_succ_self m)
  rw [hsum.tsum_eq, add_sub_cancel]

/-! ## §4.3 End-to-End Combinatorial Identifications: Theorem 4.3, Proposition 3.4, & Theorem 1.1 -/

/-- **Unconditional equality $GF_n(q) = H_n(q)$ (`main.tex:410-411`)**:
For every $n \in \mathbb{N}$, the combinatorial generating function `gfParts R n` for signed
admissible neighborly partitions with $n$ parts equals the $x^n$-coefficient `mainRhsCoeff R n` of
$H(x, q)$. -/
theorem gfParts_eq_mainRhsCoeff (R : Type*) [CommRing R] (n : ℕ) :
    gfParts R n = mainRhsCoeff R n :=
  eq_mainRhsCoeff_of_ourgnrecur R (gfParts R) (gfParts_zero R) (gfParts_one R)
    (gfParts_two R) (gfParts_three R) (fun _ hm ↦ gfParts_ourgnrecur R hm) n

/-- **Theorem 4.3 (`\label{ourmainthm}`, `main.tex:391-398`)**:
The bivariate generating function $GF(x, q) = \sum_{n=0}^\infty GF_n(q) x^n$ for all signed
admissible neighborly partitions equals
$$1 + \sum_{k=1}^\infty \frac{(-1)^k x^{2k}}{(q; q)_k} q^{(5k^2 - k)/2} (x q; q)_{k-1}
  (1 - x q^{2k}).$$ -/
theorem ourmainthm (R : Type*) [CommRing R] :
    gfBivariate R = mainRhsSeries R :=
  gfBivariate_eq_mainRhsSeries_of_gfParts_eq R (gfParts_eq_mainRhsCoeff R)

/-- **Theorem 4.3 infinite-sum expansion (`\label{ourmainthm}`, `main.tex:395-396`)**:
Topological `tsum` formulation of Theorem 4.3 in `(Polynomial R)⟦X⟧`. -/
theorem ourmainthm_eq_one_add_tsum (R : Type*) [CommRing R]
    [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)] :
    gfBivariate R = 1 + ∑' k : ℕ, mainRhsTerm R (k + 1) :=
  (ourmainthm R).trans (mainRhsSeries_eq_one_add_tsum R)

/-- **Proposition 3.4 Gordon product identity (`\label{MMRR14}`, `main.tex:345`)**:
The univariate generating function `gfAdmissible R` for all signed admissible neighborly partitions
equals `PowerSeries.gordonProduct R 2 2`. -/
theorem gfAdmissible_eq_gordonProduct (R : Type*) [CommRing R] :
    gfAdmissible R = PowerSeries.gordonProduct R 2 2 := by
  rw [gfAdmissible_eq_map_eval_one_gfBivariate R, ourmainthm R,
    map_eval_one_mainRhsSeries_eq_gordonProduct R]

/-- **Proposition 3.4 infinite triple product (`\label{MMRR14}`, `main.tex:345`)**:
$$\sum_{\lambda \in \mathrm{AdmNeighborly}} \mathrm{sign}(\lambda) q^{|\lambda|}
  = \prod_{k=0}^\infty (1 - q^{5k+2})(1 - q^{5k+3})(1 - q^{5k+5}).$$ -/
theorem mmrr14_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    gfAdmissible R =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 2)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 3)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 5)) := by
  rw [gfAdmissible_eq_map_eval_one_gfBivariate R, ourmainthm R,
    map_eval_one_mainRhsSeries_eq_tprod_triple R]

/-- **Proposition 3.4 bilateral series (`\label{MMRR14}`, `main.tex:346`)**:
$$\sum_{\lambda \in \mathrm{AdmNeighborly}} \mathrm{sign}(\lambda) q^{|\lambda|}
  = \sum_{k=-\infty}^\infty (-1)^k q^{k(5k+1)/2}.$$ -/
theorem mmrr14_tsum_bilateral (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    gfAdmissible R =
      ∑' k : ℤ, (-1 : R⟦X⟧) ^ k.natAbs *
        (PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 1) / 2).toNat := by
  rw [gfAdmissible_eq_map_eval_one_gfBivariate R, ourmainthm R,
    map_eval_one_mainRhsSeries_eq_tsum_bilateral R]

/-- **Mohsen–Mourtada generating function (`Theorem 1.1, main.tex:77`)**:
The formal power series $\sum_{\lambda \in \mathrm{Neighborly}} q^{|\lambda|}
\mathrm{signature}(G_\lambda)$ in `R⟦X⟧`. -/
def gfNeighborlySignature (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ p ∈ neighborlyOfWeight N, (p.signature : R)

/-- Definitional formula for `gfNeighborlySignature`. -/
theorem gfNeighborlySignature_def (R : Type*) [CommRing R] :
    gfNeighborlySignature R =
      PowerSeries.mk fun N ↦ ∑ p ∈ neighborlyOfWeight N, (p.signature : R) := by rfl

/-- Coefficient extraction for `gfNeighborlySignature`. -/
@[simp] theorem coeff_gfNeighborlySignature (R : Type*) [CommRing R] (N : ℕ) :
    PowerSeries.coeff N (gfNeighborlySignature R) =
      ∑ p ∈ neighborlyOfWeight N, (p.signature : R) :=
  PowerSeries.coeff_mk N _

/-- **Introduction Goal (2) (`main.tex:86-87, 314-317, 340`)**:
The Mohsen–Mourtada double sum over all neighborly partitions and vertex-spanning forests simplifies
to the single sum over signed admissible neighborly partitions:
`gfNeighborlySignature R = gfAdmissible R`. -/
theorem gfNeighborlySignature_eq_gfAdmissible (R : Type*) [CommRing R] :
    gfNeighborlySignature R = gfAdmissible R := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_gfNeighborlySignature, coeff_gfAdmissible, ← Int.cast_sum, ← Int.cast_sum,
    sum_signature_neighborlyOfWeight N]

/-- **Theorem 1.1 infinite product (`\label{MMthm}`, `main.tex:77-78`)**:
Unconditional proof (without assuming the first Rogers-Ramanujan identity, accomplishing Goal (1)
of the Introduction) that
$$\sum_{\lambda \in \mathrm{Neighborly}} q^{|\lambda|} \mathrm{signature}(G_\lambda)
  = (q^2, q^3, q^5; q^5)_\infty.$$ -/
theorem mmthm_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    gfNeighborlySignature R =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 2)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 3)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 5)) := by
  rw [gfNeighborlySignature_eq_gfAdmissible R, mmrr14_tprod R]

/-- **Theorem 1.1 unilateral series (`\label{MMthm}`, `main.tex:77-78`)**:
Unconditional proof that
$$\sum_{\lambda \in \mathrm{Neighborly}} q^{|\lambda|} \mathrm{signature}(G_\lambda)
  = 1 + \sum_{k=1}^\infty (-1)^k q^{(5k^2 - k)/2} (1 + q^k).$$ -/
theorem mmthm_tsum_unilateral (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    gfNeighborlySignature R =
      1 + ∑' k : ℕ, (-1 : R⟦X⟧) ^ (k + 1) *
        (PowerSeries.X : R⟦X⟧) ^ ((5 * (k + 1) ^ 2 - (k + 1)) / 2) *
        (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) := by
  rw [gfNeighborlySignature_eq_gfAdmissible R, gfAdmissible_eq_map_eval_one_gfBivariate R,
    ourmainthm R, map_eval_one_mainRhsSeries_eq_one_add_tsum_unilateral R]

end Papers.arxiv_2307_06786

end
