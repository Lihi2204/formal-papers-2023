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

public import Papers.arxiv_2307_06786.GeneratingFunctions

/-!
# Section 6 Remarks: Second Rogers-Ramanujan Identity, Edge-Vertex Formula, and Equation (6.1)

This module formalizes Section 6 ("Remarks") of Kathleen O'Hara and Dennis Stanton,
*Notes for Neighborly Partitions* (`arXiv:2307.06786`):
1. **Proposition 6.1 (`\label{MMRR23}`, `main.tex:531-540`)**: `gfAdmissibleNoOne R`, the $x = q$
   specialization `evalXEqQ R (mainRhsSeries R)`, `(1 - X) * evalXEqQ R (mainRhsSeries R) =
   PowerSeries.gordonProduct R 2 1`, the triple product, and the unilateral series.
2. **Equation (6.1) (`main.tex:563-569`)**: Ramanujan's bivariate series
   `rogersRamanujanBivariate R`, its functional equation, and
   `PowerSeries.qPochXQInf R * rogersRamanujanBivariate R = mainRhsSeries R`.
3. **Proposition 6.2 (`\label{edgevertex}`, `main.tex:545-559`)**: closed-form $q$-series by vertex
   and edge counts of $G'_\lambda$ (`edgevertexEvenFormula`, `edgevertexOddLiteralFormula`,
   `edgevertexOddFormula`, `edgevertexClosedForm`), `edgevertex_odd_literal_sign_counterexample`,
   and the two-variable $(V, E)$ recurrence `edgevertexClosedForm_recurrence`.
-/

public section

namespace Papers.arxiv_2307_06786

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ## §6.1 Proposition 6.1 (`\label{MMRR23}`): Admissible Partitions Without a Part of Size `1` -/

/-- **Proposition 6.1 generating function (`\label{MMRR23}`, `main.tex:533-536`)**:
Signed generating function in `R⟦X⟧` for admissible neighborly partitions without a part `1`. -/
def gfAdmissibleNoOne (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ p ∈ (admNeighborlyOfWeight N).filter (fun p ↦ 1 ∉ p.mu1), (p.sign : R)

/-- Definitional formula for `gfAdmissibleNoOne`. -/
theorem gfAdmissibleNoOne_def (R : Type*) [CommRing R] :
    gfAdmissibleNoOne R = PowerSeries.mk fun N ↦
      ∑ p ∈ (admNeighborlyOfWeight N).filter (fun p ↦ 1 ∉ p.mu1), (p.sign : R) := by rfl

/-- Coefficient extraction for `gfAdmissibleNoOne`. -/
@[simp] theorem coeff_gfAdmissibleNoOne (R : Type*) [CommRing R] (N : ℕ) :
    PowerSeries.coeff N (gfAdmissibleNoOne R) =
      ∑ p ∈ (admNeighborlyOfWeight N).filter (fun p ↦ 1 ∉ p.mu1), (p.sign : R) :=
  PowerSeries.coeff_mk N _

/-- Specialization of a bivariate power series $f(x, q) \in (\mathrm{Polynomial}\ R)\llbracket X
\rrbracket$ at $x = q$, defined by `PowerSeries.shiftXQ R` ($x \mapsto x q$) followed by $x = 1$. -/
noncomputable def evalXEqQ (R : Type*) [CommRing R] (f : (Polynomial R)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom (1 : R)) (PowerSeries.shiftXQ R f)

/-- Definitional formula for `evalXEqQ`. -/
theorem evalXEqQ_def (R : Type*) [CommRing R] (f : (Polynomial R)⟦X⟧) :
    evalXEqQ R f =
      PowerSeries.map (Polynomial.evalRingHom (1 : R)) (PowerSeries.shiftXQ R f) := by rfl

private lemma isUnit_one_sub_X_pow (S : Type*) [CommRing S] {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (1 - (PowerSeries.X : S⟦X⟧) ^ n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]; exact isUnit_one

private lemma isUnit_one_sub_X (S : Type*) [CommRing S] : IsUnit (1 - (PowerSeries.X : S⟦X⟧)) := by
  simpa using isUnit_one_sub_X_pow S le_rfl

private lemma invOfUnit_one (S : Type*) [CommRing S] : PowerSeries.invOfUnit (1 : S⟦X⟧) 1 = 1 := by
  simpa using PowerSeries.mul_invOfUnit (1 : S⟦X⟧) 1 (map_one _)

private lemma constantCoeff_qPochhammer_X_pow (S : Type*) [CommRing S] {d : ℕ} (hd : 1 ≤ d)
    (k : ℕ) : PowerSeries.constantCoeff
      (QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [zero_pow (by omega : d ≠ 0)]

private lemma invOfUnit_qPochhammer_X_pow_step (S : Type*) [CommRing S] {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) : PowerSeries.invOfUnit
      (QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) m) 1 =
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) (m + 1)) 1 *
      (1 - (PowerSeries.X : S⟦X⟧) ^ (d * m + d)) := by
  have hc := constantCoeff_qPochhammer_X_pow S hd
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hc m ▸ isUnit_one)).mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 (hc m),
    show QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) m *
        (PowerSeries.invOfUnit
          (QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) (m + 1)) 1 *
          (1 - (PowerSeries.X : S⟦X⟧) ^ (d * m + d))) =
      (QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) m *
        (1 - (PowerSeries.X : S⟦X⟧) ^ d * ((PowerSeries.X : S⟦X⟧) ^ d) ^ m)) *
      PowerSeries.invOfUnit
        (QAnalogue.qPochhammer ((PowerSeries.X : S⟦X⟧) ^ d) (PowerSeries.X ^ d) (m + 1)) 1 by
      rw [← pow_mul, ← pow_add, show d + d * m = d * m + d by ring]; ring,
    ← QAnalogue.qPochhammer_succ_right, PowerSeries.mul_invOfUnit _ 1 (hc (m + 1))]

private lemma map_invOfUnit_qPochhammer_X {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (k : ℕ) : PowerSeries.map φ
      (PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : S⟦X⟧) PowerSeries.X k) 1) =
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : T⟦X⟧) PowerSeries.X k) 1 := by
  have hcS := by simpa using constantCoeff_qPochhammer_X_pow S le_rfl k
  have hcT := by simpa using constantCoeff_qPochhammer_X_pow T le_rfl k
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hcT ▸ isUnit_one)).mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 hcT,
    show QAnalogue.qPochhammer (PowerSeries.X : T⟦X⟧) PowerSeries.X k =
      PowerSeries.map φ (QAnalogue.qPochhammer (PowerSeries.X : S⟦X⟧) PowerSeries.X k) by
      simp [QAnalogue.map_qPochhammer],
    ← map_mul, PowerSeries.mul_invOfUnit _ 1 hcS, map_one]

private lemma X_pow_dvd_sub_sum_range {S : Type*} [CommRing S] {term : ℕ → S⟦X⟧}
    (hdvd : ∀ k, (PowerSeries.X : S⟦X⟧) ^ k ∣ term k) {m N : ℕ} (hN : m ≤ N) :
    (PowerSeries.X : S⟦X⟧) ^ (m + 1) ∣
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∑ k ∈ Finset.range (n + 1), term k)) -
        ∑ k ∈ Finset.range (N + 1), term k := by
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd
  rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk, map_sum, map_sum]
  exact Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) fun k _ hnot ↦
    PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X
      (by rw [Finset.mem_range, not_lt] at hnot; exact hnot)).trans (hdvd k))
      d (Nat.lt_succ_self d)

private lemma hasSum_of_X_pow_dvd {S : Type*} [CommRing S] [TopologicalSpace S] {term : ℕ → S⟦X⟧}
    (hdvd : ∀ k, (PowerSeries.X : S⟦X⟧) ^ k ∣ term k) :
    HasSum term
      (PowerSeries.mk fun m ↦ PowerSeries.coeff m (∑ k ∈ Finset.range (m + 1), term k)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m
  rw [PowerSeries.coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ PowerSeries.X_pow_dvd_iff.mp
    ((pow_dvd_pow PowerSeries.X (by rw [Finset.mem_range, not_lt] at hk; exact hk)).trans
      (hdvd k)) m (Nat.lt_succ_self m)

/-- **Proposition 6.1 Gordon-product relation (`\label{MMRR23}`, `main.tex:535-538`)**:
Multiplying `evalXEqQ R (mainRhsSeries R)` by `1 - X` yields `PowerSeries.gordonProduct R 2 1`. -/
theorem one_sub_X_mul_evalXEqQ_mainRhsSeries (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧)) * evalXEqQ R (mainRhsSeries R) =
      PowerSeries.gordonProduct R 2 1 := by
  have h1 := PowerSeries.andrewsH_sub_pred R (r := 2) (i := 1) (by omega) (by omega)
  rw [show 1 - 1 = 0 from rfl, show 2 - 1 + 1 = 2 from rfl, PowerSeries.andrewsH_zero,
    sub_zero, pow_zero, one_mul, ← mainRhsSeries_eq_andrewsH R] at h1
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : R))) h1
  rw [PowerSeries.map_eval_one_andrewsH R (r := 2) (i := 1) (by omega) (by omega),
    map_mul, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, one_mul] at hmap
  exact hmap.symm

private lemma dvd_triple_sub_one (R : Type*) [CommRing R] {n a b c : ℕ}
    (ha : n < a) (hb : n < b) (hc : n < c) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (1 - (PowerSeries.X : R⟦X⟧) ^ a) * (1 - (PowerSeries.X : R⟦X⟧) ^ b) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ c) - 1 := by
  rw [show (1 - (PowerSeries.X : R⟦X⟧) ^ a) * (1 - PowerSeries.X ^ b) *
      (1 - PowerSeries.X ^ c) - 1 =
    -(PowerSeries.X ^ a * ((1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ c))) -
      PowerSeries.X ^ b * (1 - PowerSeries.X ^ c) - PowerSeries.X ^ c by ring]
  exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ ha) _))
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hb) _)) (pow_dvd_pow _ hc)

private lemma X_pow_dvd_mk_prod_sub (R : Type*) [CommRing R] {H : ℕ → R⟦X⟧}
    (hH : ∀ n k, k ∉ Finset.range n → (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ H k - 1)
    {n N : ℕ} (hN : n ≤ N) :
    (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (PowerSeries.mk fun m ↦ PowerSeries.coeff m (∏ k ∈ Finset.range m, H k)) -
        ∏ k ∈ Finset.range N, H k := by
  rw [PowerSeries.X_pow_dvd_iff]; intro m hm; rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk]
  exact (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : m ≤ N)) fun k hk ↦ hH m k (Finset.mem_sdiff.mp hk).2).symm

/-- **Proposition 6.1 infinite triple product (`\label{MMRR23}`, `main.tex:536`)**:
`evalXEqQ R (mainRhsSeries R)` equals
$\prod_{k=0}^\infty (1 - q^{5k+4})(1 - q^{5k+5})(1 - q^{5k+6})$. -/
theorem evalXEqQ_mainRhsSeries_eq_tprod_triple (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    evalXEqQ R (mainRhsSeries R) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 4)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 5)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 6)) := by
  let F : ℕ → R⟦X⟧ := fun k ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 4)) *
    (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 5)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 6))
  let G : ℕ → R⟦X⟧ := fun k ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ ((2 * 2 + 1) * (k + 1))) *
    (1 - (PowerSeries.X : R⟦X⟧) ^ ((2 * 2 + 1) * k + 1)) *
    (1 - (PowerSeries.X : R⟦X⟧) ^ ((2 * 2 + 1) * (k + 1) - 1))
  have hF_dvd : ∀ n k : ℕ, k ∉ Finset.range n → (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ F k - 1 :=
    fun n k hk ↦ by
      rw [Finset.mem_range] at hk; exact dvd_triple_sub_one R (by omega) (by omega) (by omega)
  have hG_dvd : ∀ n k : ℕ, k ∉ Finset.range n → (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ G k - 1 :=
    fun n k hk ↦ by
      rw [Finset.mem_range] at hk; exact dvd_triple_sub_one R (by omega) (by omega) (by omega)
  have hF_prod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range hF_dvd
  have hG_prod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range hG_dvd
  set P := PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ k ∈ Finset.range n, F k)
  set Q := PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ k ∈ Finset.range n, G k)
  have hQ_eq : Q = PowerSeries.gordonProduct R 2 1 := by
    rw [PowerSeries.gordonProduct_eq_tprod_triple R (r := 2) (i := 1) (by omega) (by omega)]
    exact hG_prod.tprod_eq.symm
  have hrel : ∀ N : ℕ, (1 - (PowerSeries.X : R⟦X⟧)) * (∏ k ∈ Finset.range N, F k) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * N + 4)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * N + 5)) =
      ∏ k ∈ Finset.range (N + 1), G k := fun N ↦ by
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.prod_empty, mul_one, Finset.range_one, Finset.prod_singleton]
      dsimp only [F, G]; rw [show (2 * 2 + 1) * (0 + 1) - 1 = 5 * 0 + 4 from rfl,
        show (2 * 2 + 1) * (0 + 1) = 5 * 0 + 5 from rfl,
        show (2 * 2 + 1) * 0 + 1 = 1 from rfl, pow_one]; ring
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ G (N + 1), ← ih]; dsimp only [F, G]
      rw [show (2 * 2 + 1) * (N + 1 + 1) - 1 = 5 * (N + 1) + 4 by omega,
        show (2 * 2 + 1) * (N + 1 + 1) = 5 * (N + 1) + 5 by ring,
        show (2 * 2 + 1) * (N + 1) + 1 = 5 * N + 6 by ring]; ring
  have hPQ : (1 - (PowerSeries.X : R⟦X⟧)) * P = Q := PowerSeries.ext fun n ↦ by
    have htail : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
        (1 - (PowerSeries.X : R⟦X⟧)) * (∏ k ∈ Finset.range n, F k) -
          ∏ k ∈ Finset.range (n + 1), G k := by
      rw [← hrel n]; set A := (1 - (PowerSeries.X : R⟦X⟧)) * (∏ k ∈ Finset.range n, F k)
      rw [show A - A * (1 - PowerSeries.X ^ (5 * n + 4)) * (1 - PowerSeries.X ^ (5 * n + 5)) =
        A * (PowerSeries.X ^ (5 * n + 4) * (1 - PowerSeries.X ^ (5 * n + 5)) +
          PowerSeries.X ^ (5 * n + 5)) by ring]
      exact dvd_mul_of_dvd_right (dvd_add
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) (pow_dvd_pow _ (by omega))) _
    have htot : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ (1 - (PowerSeries.X : R⟦X⟧)) * P - Q := by
      rw [show (1 - (PowerSeries.X : R⟦X⟧)) * P - Q =
        (1 - (PowerSeries.X : R⟦X⟧)) * (P - ∏ k ∈ Finset.range n, F k) +
          ((1 - (PowerSeries.X : R⟦X⟧)) * (∏ k ∈ Finset.range n, F k) -
            ∏ k ∈ Finset.range (n + 1), G k) - (Q - ∏ k ∈ Finset.range (n + 1), G k) by ring]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (X_pow_dvd_mk_prod_sub R hF_dvd le_rfl) _) htail)
        (X_pow_dvd_mk_prod_sub R hG_dvd (Nat.le_succ n))
    have h0 := PowerSeries.X_pow_dvd_iff.mp htot n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  rw [(isUnit_one_sub_X R).mul_left_cancel
    ((one_sub_X_mul_evalXEqQ_mainRhsSeries R).trans (hQ_eq.symm.trans hPQ.symm)),
    ← hF_prod.tprod_eq]

private lemma two_mul_pent_three (k : ℕ) : 2 * (k * (5 * k + 3) / 2) = k * (5 * k + 3) := by
  refine Nat.mul_div_cancel' ?_; obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · exact ⟨m * (10 * m + 3), by ring⟩
  · exact ⟨(2 * m + 1) * (5 * m + 4), by ring⟩

private lemma andrewsH_two_one_exp (k : ℕ) :
    (2 * 2 + 1) * k * (k + 1) / 2 - 1 * k = k * (5 * k + 3) / 2 := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  have htri : 2 * ((2 * 2 + 1) * k * (k + 1) / 2) = 5 * k ^ 2 + 5 * k := by
    rw [show (2 * 2 + 1) * k * (k + 1) = 5 * (k * (k + 1)) by ring]
    exact (Nat.mul_div_cancel' (dvd_mul_of_dvd_right
      (even_iff_two_dvd.mp (Nat.even_mul_succ_self k)) 5)).trans (by ring)
  rw [Nat.mul_sub_left_distrib, htri, two_mul_pent_three,
    show k * (5 * k + 3) = 5 * k ^ 2 + 3 * k by ring]; omega

private lemma one_sub_X_mul_geom_sum (R : Type*) [CommRing R] (M : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧)) * (∑ j ∈ Finset.range M, (PowerSeries.X : R⟦X⟧) ^ j) =
      1 - (PowerSeries.X : R⟦X⟧) ^ M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

/-- **Proposition 6.1 unilateral series (`\label{MMRR23}`, `main.tex:537`)**:
`evalXEqQ R (mainRhsSeries R)` equals
$\sum_{k=0}^\infty (-1)^k q^{k(5k+3)/2} (1 + q + \dots + q^{2k})$. -/
theorem evalXEqQ_mainRhsSeries_eq_tsum_unilateral (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    evalXEqQ R (mainRhsSeries R) =
      ∑' k : ℕ, (-1 : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 3) / 2) *
        (∑ j ∈ Finset.range (2 * k + 1), (PowerSeries.X : R⟦X⟧) ^ j) := by
  let S : ℕ → R⟦X⟧ := fun k ↦ (-1 : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 3) / 2) *
    (∑ j ∈ Finset.range (2 * k + 1), (PowerSeries.X : R⟦X⟧) ^ j)
  let ev := Polynomial.evalRingHom (1 : R)
  have hc1 := fun (k : ℕ) ↦ by simpa using constantCoeff_qPochhammer_X_pow R le_rfl k
  have hS_term : ∀ k : ℕ, (1 - (PowerSeries.X : R⟦X⟧)) * S k =
      PowerSeries.map ev (PowerSeries.andrewsHTerm R 2 1 k) := fun k ↦ by
    rw [PowerSeries.andrewsHTerm_def, andrewsH_two_one_exp k]
    simp only [map_mul, map_sub, map_pow, map_neg, map_one, PowerSeries.map_C,
      PowerSeries.map_X, QAnalogue.map_qPochhammer, map_invOfUnit_qPochhammer_X ev k,
      show ev Polynomial.X = 1 by simp [ev], one_mul, one_pow, mul_one,
      mul_assoc ((-1 : R⟦X⟧) ^ k), PowerSeries.mul_invOfUnit _ 1 (hc1 k)]
    dsimp only [S]
    rw [show (1 - (PowerSeries.X : R⟦X⟧)) *
        ((-1 : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 3) / 2) *
          (∑ j ∈ Finset.range (2 * k + 1), (PowerSeries.X : R⟦X⟧) ^ j)) =
      (-1 : R⟦X⟧) ^ k * ((PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 3) / 2) *
        ((1 - (PowerSeries.X : R⟦X⟧)) *
          (∑ j ∈ Finset.range (2 * k + 1), (PowerSeries.X : R⟦X⟧) ^ j))) by ring,
      one_sub_X_mul_geom_sum]
  have hS_dvd : ∀ k : ℕ, (PowerSeries.X : R⟦X⟧) ^ k ∣ S k := fun k ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow PowerSeries.X (by have := two_mul_pent_three k; nlinarith)) _) _
  set S_inf : R⟦X⟧ := PowerSeries.mk fun m ↦ PowerSeries.coeff m (∑ k ∈ Finset.range (m + 1), S k)
  have hS_mul : (1 - (PowerSeries.X : R⟦X⟧)) * S_inf = PowerSeries.gordonProduct R 2 1 := by
    rw [← PowerSeries.map_eval_one_andrewsH R (r := 2) (i := 1) (by omega) (by omega)]
    refine PowerSeries.ext fun m ↦ ?_
    have h0 := PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_right (X_pow_dvd_sub_sum_range hS_dvd le_rfl) (1 - (PowerSeries.X : R⟦X⟧)))
      m (Nat.lt_succ_self m)
    rw [mul_sub, map_sub, sub_eq_zero] at h0; rw [h0, Finset.mul_sum]; simp_rw [hS_term]
    rw [← map_sum, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_andrewsH]
  exact ((isUnit_one_sub_X R).mul_left_cancel
    ((one_sub_X_mul_evalXEqQ_mainRhsSeries R).trans hS_mul.symm)).trans
    (hasSum_of_X_pow_dvd hS_dvd).tsum_eq.symm

/-! ## §6.2 Equation (6.1) (`main.tex:563-569`): Bivariate Rogers-Ramanujan Identity -/

/-- The $k$-th summand $\frac{q^{k^2}}{(q; q)_k} x^k$ of Ramanujan's bivariate Rogers-Ramanujan
series in `(Polynomial R)⟦X⟧` (`Equation (6.1), main.tex:565`). -/
noncomputable def rogersRamanujanBivariateTerm (R : Type*) [CommRing R] (k : ℕ) :
    (Polynomial R)⟦X⟧ :=
  (PowerSeries.C (Polynomial.X : Polynomial R)) ^ k *
    (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (k ^ 2) *
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) 1

/-- Definitional formula for `rogersRamanujanBivariateTerm`. -/
theorem rogersRamanujanBivariateTerm_def (R : Type*) [CommRing R] (k : ℕ) :
    rogersRamanujanBivariateTerm R k = (PowerSeries.C (Polynomial.X : Polynomial R)) ^ k *
      (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (k ^ 2) * PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧) PowerSeries.X k) 1 := by rfl

/-- Ramanujan's bivariate Rogers-Ramanujan series
$\sum_{k=0}^\infty \frac{q^{k^2}}{(q; q)_k} x^k \in (\mathrm{Polynomial}\ R)\llbracket X \rrbracket$
(`Equation (6.1), main.tex:565`). -/
noncomputable def rogersRamanujanBivariate (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun m ↦
    PowerSeries.coeff m (∑ k ∈ Finset.range (m + 1), rogersRamanujanBivariateTerm R k)

/-- Definitional formula for `rogersRamanujanBivariate`. -/
theorem rogersRamanujanBivariate_def (R : Type*) [CommRing R] :
    rogersRamanujanBivariate R = PowerSeries.mk fun m ↦
      PowerSeries.coeff m (∑ k ∈ Finset.range (m + 1), rogersRamanujanBivariateTerm R k) := by rfl

/-- Coefficient extraction for `rogersRamanujanBivariate`. -/
@[simp] theorem coeff_rogersRamanujanBivariate (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (rogersRamanujanBivariate R) =
      PowerSeries.coeff m (∑ k ∈ Finset.range (m + 1), rogersRamanujanBivariateTerm R k) :=
  PowerSeries.coeff_mk m _

private lemma X_pow_dvd_rogersRamanujanBivariateTerm (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.X : (Polynomial R)⟦X⟧) ^ k ∣ rogersRamanujanBivariateTerm R k := by
  rw [rogersRamanujanBivariateTerm_def]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by nlinarith : k ≤ k ^ 2)) _) _

/-- Coefficientwise convergence of `rogersRamanujanBivariateTerm R` to
`rogersRamanujanBivariate R`. -/
theorem hasSum_rogersRamanujanBivariate (R : Type*) [CommRing R]
    [TopologicalSpace (Polynomial R)] :
    HasSum (rogersRamanujanBivariateTerm R) (rogersRamanujanBivariate R) :=
  hasSum_of_X_pow_dvd (X_pow_dvd_rogersRamanujanBivariateTerm R)

/-- Algebraic identity equating Ramanujan's bivariate Rogers-Ramanujan series
`rogersRamanujanBivariate R` with Andrews's $J_{2, 2}(x, q)$ (`main.tex:565`). -/
theorem rogersRamanujanBivariate_eq_andrewsJ (R : Type*) [CommRing R] :
    rogersRamanujanBivariate R = PowerSeries.andrewsJ R 2 2 := by
  let xC : (Polynomial R)⟦X⟧ → ℕ → R⟦X⟧ := fun f n ↦
    PowerSeries.mk fun N ↦ (PowerSeries.coeff N f).coeff n
  let rrX : ℕ → R⟦X⟧ := fun k ↦ (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X k) 1
  have hxC_RR : ∀ n : ℕ, xC (rogersRamanujanBivariate R) n = rrX n := fun n ↦
    PowerSeries.ext fun N ↦ by
      have hterm : ∀ k : ℕ, rogersRamanujanBivariateTerm R k =
          PowerSeries.C ((Polynomial.X : Polynomial R) ^ k) *
            PowerSeries.map Polynomial.C (rrX k) := fun k ↦ by
        rw [rogersRamanujanBivariateTerm_def, map_pow, mul_assoc]
        simp [rrX, map_invOfUnit_qPochhammer_X Polynomial.C k]
      rw [PowerSeries.coeff_mk, coeff_rogersRamanujanBivariate, map_sum,
        ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
        Polynomial.coeff_X_pow_mul']
      by_cases hn : n ≤ N
      · rw [Finset.sum_eq_single n (fun k _ hkn ↦ by
            split_ifs with hle
            · simp [Polynomial.coeff_C, show n - k ≠ 0 by omega]
            · rfl)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
        simp [Polynomial.coeff_C]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
            have : k < n := by rw [Finset.mem_range] at hk; omega
            split_ifs
            · simp [Polynomial.coeff_C, show n - k ≠ 0 by omega]
            · rfl]
        exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
          (pow_dvd_pow PowerSeries.X (by nlinarith : n ≤ n ^ 2)) _) N (by omega)).symm
  have hxC_shift : ∀ (f : (Polynomial R)⟦X⟧) (n : ℕ),
      xC (PowerSeries.shiftXQ R f) n = (PowerSeries.X : R⟦X⟧) ^ n * xC f n := fun f n ↦
    PowerSeries.ext fun N ↦ by simp [xC, PowerSeries.coeff_X_pow_mul']
  have hxC_CX : ∀ (f : (Polynomial R)⟦X⟧) (n : ℕ),
      xC ((PowerSeries.C Polynomial.X * PowerSeries.X) * f) (n + 1) =
        (PowerSeries.X : R⟦X⟧) * xC f n := fun f n ↦ PowerSeries.ext fun N ↦ by
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, Polynomial.coeff_X_mul,
      ← pow_one (PowerSeries.X : (Polynomial R)⟦X⟧), ← pow_one (PowerSeries.X : R⟦X⟧),
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [xC]
  have hxC_rec_J : ∀ n : ℕ,
      (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * xC (PowerSeries.andrewsJ R 2 2) (n + 1) =
        (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1) * xC (PowerSeries.andrewsJ R 2 2) n := fun n ↦ by
    have h := congrArg (fun f ↦ xC f (n + 1)) (ramanujan_functional_eq_andrewsJ R)
    have hsub : xC (PowerSeries.andrewsJ R 2 2 -
        PowerSeries.shiftXQ R (PowerSeries.andrewsJ R 2 2)) (n + 1) =
        (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * xC (PowerSeries.andrewsJ R 2 2) (n + 1) := by
      have hs := hxC_shift (PowerSeries.andrewsJ R 2 2) (n + 1)
      ext N; simp [xC, sub_mul, ← hs]
    rw [hsub, hxC_CX, hxC_shift, hxC_shift] at h
    exact h.trans (by rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add,
      show n + 1 + n = 2 * n + 1 by ring])
  have hxC_zero_J : xC (PowerSeries.andrewsJ R 2 2) 0 = 1 := by
    have hxC0 : ∀ f : (Polynomial R)⟦X⟧,
        xC f 0 = PowerSeries.map Polynomial.constantCoeff f := fun f ↦
      PowerSeries.ext fun N ↦ by simp [xC]
    rw [hxC0, PowerSeries.andrewsJ_def, map_mul]
    have hH : PowerSeries.map Polynomial.constantCoeff (PowerSeries.andrewsH R 2 2) = 1 := by
      rw [← mainRhsSeries_eq_andrewsH R, ← hxC0]; dsimp only [xC]
      rw [← mainRhsCoeff_def R 0]; exact mainRhsCoeff_zero R
    have hP : PowerSeries.map Polynomial.constantCoeff (PowerSeries.qPochXQInf R) = 1 :=
      PowerSeries.ext fun N ↦ by
        rw [PowerSeries.coeff_map, PowerSeries.qPochXQInf_def, PowerSeries.coeff_mk,
          ← PowerSeries.coeff_map, map_prod, Finset.prod_eq_one fun m _ ↦ by simp]
    have hm := congrArg (PowerSeries.map Polynomial.constantCoeff)
      (PowerSeries.mul_invOfUnit (PowerSeries.qPochXQInf R) 1
        (PowerSeries.constantCoeff_qPochXQInf R))
    rw [map_mul, hP, one_mul, map_one] at hm; rw [hH, hm, mul_one]
  have hxC_eq : ∀ n : ℕ,
      xC (rogersRamanujanBivariate R) n = xC (PowerSeries.andrewsJ R 2 2) n := fun n ↦ by
    induction n with
    | zero => rw [hxC_RR 0, hxC_zero_J]; simp [rrX, invOfUnit_one]
    | succ n ih =>
      refine (isUnit_one_sub_X_pow R (Nat.le_add_left 1 n)).mul_left_cancel ?_
      rw [hxC_rec_J n, ← ih, hxC_RR (n + 1), hxC_RR n]
      have hstep := invOfUnit_qPochhammer_X_pow_step R le_rfl n
      simp only [pow_one, one_mul] at hstep; dsimp only [rrX]
      rw [show (n + 1) ^ 2 = (2 * n + 1) + n ^ 2 by ring, pow_add, hstep]; ring
  exact PowerSeries.ext fun N ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
    simpa [xC] using congrArg (PowerSeries.coeff N) (hxC_eq n)

/-- **Functional equation for `rogersRamanujanBivariate R` (`main.tex:403, 565`)**:
$R(x, q) - R(x q, q) = x q \, R(x q^2, q)$. -/
theorem rogersRamanujanBivariate_functional_eq (R : Type*) [CommRing R] :
    rogersRamanujanBivariate R - PowerSeries.shiftXQ R (rogersRamanujanBivariate R) =
      (PowerSeries.C Polynomial.X * PowerSeries.X) *
        PowerSeries.shiftXQ R (PowerSeries.shiftXQ R (rogersRamanujanBivariate R)) := by
  rw [rogersRamanujanBivariate_eq_andrewsJ R]; exact ramanujan_functional_eq_andrewsJ R

/-- **Equation (6.1) (`main.tex:565`)**:
$(x q; q)_\infty \sum_{k=0}^\infty \frac{q^{k^2}}{(q; q)_k} x^k = \mathrm{mainRhsSeries}\ R$. -/
theorem qPochXQInf_mul_rogersRamanujanBivariate_eq_mainRhsSeries (R : Type*) [CommRing R] :
    PowerSeries.qPochXQInf R * rogersRamanujanBivariate R = mainRhsSeries R := by
  rw [rogersRamanujanBivariate_eq_andrewsJ R, PowerSeries.andrewsJ_def,
    ← mul_assoc, mul_comm (PowerSeries.qPochXQInf R),
    mul_assoc, PowerSeries.mul_invOfUnit _ 1 (PowerSeries.constantCoeff_qPochXQInf R),
    mul_one, mainRhsSeries_eq_andrewsH R]

/-! ## §6.3 Proposition 6.2 (`\label{edgevertex}`): Edge-Vertex Closed Form & Recurrence -/

/-- **Proposition 6.2(1) (`\label{edgevertex}`, `main.tex:550-553`)**:
Closed-form $q$-series in `R⟦X⟧` for signed admissible neighborly partitions $\lambda$ such that
$G'_\lambda$ has $2n$ vertices and $n + j$ edges. -/
noncomputable def edgevertexEvenFormula (R : Type*) [CommRing R] (n j : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ (n + j) * QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) (n - j) *
    (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j - r) - 1))) *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (2 * j)).invOfUnit 1 *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (n - 2 * j)).invOfUnit 1 *
    (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j) ^ 2 + 4 * j ^ 2 + 2 * j)

/-- Definitional formula for `edgevertexEvenFormula`. -/
theorem edgevertexEvenFormula_def (R : Type*) [CommRing R] (n j : ℕ) :
    edgevertexEvenFormula R n j = (-1 : R⟦X⟧) ^ (n + j) *
      QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) (n - j) *
      (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j - r) - 1))) *
      (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (2 * j)).invOfUnit 1 *
      (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (n - 2 * j)).invOfUnit 1 *
      (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j) ^ 2 + 4 * j ^ 2 + 2 * j) := by rfl

/-- **Literal Proposition 6.2(2) formula (`\label{edgevertex}`, `main.tex:554-557`)**:
The literal printed formula in `main.tex:556` for $2n + 1$ vertices and $n + j + 1$ edges, which
uses prefactor $(-1)^{n + j}$ instead of $(-1)^{n + j + 1}$. -/
noncomputable def edgevertexOddLiteralFormula (R : Type*) [CommRing R] (n j : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ (n + j) * QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) (n - j) *
    (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j - r) - 1))) *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (2 * j + 1)).invOfUnit 1 *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (n - 2 * j - 1)).invOfUnit 1 *
    (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j) ^ 2 + 4 * j ^ 2 + 6 * j + 2)

/-- Definitional formula for `edgevertexOddLiteralFormula`. -/
theorem edgevertexOddLiteralFormula_def (R : Type*) [CommRing R] (n j : ℕ) :
    edgevertexOddLiteralFormula R n j = (-1 : R⟦X⟧) ^ (n + j) *
      QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) (n - j) *
      (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j - r) - 1))) *
      (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (2 * j + 1)).invOfUnit 1 *
      (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (n - 2 * j - 1)).invOfUnit 1 *
      (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j) ^ 2 + 4 * j ^ 2 + 6 * j + 2) := by rfl

/-- **Repaired Proposition 6.2(2) formula (`\label{edgevertex}`, `main.tex:554-557`)**:
Closed-form $q$-series in `R⟦X⟧` for signed admissible neighborly partitions $\lambda$ such that
$G'_\lambda$ has $2n + 1$ vertices and $n + j + 1$ edges, with prefactor $(-1)^{n + j + 1}$. -/
noncomputable def edgevertexOddFormula (R : Type*) [CommRing R] (n j : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ (n + j + 1) * QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) (n - j) *
    (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j - r) - 1))) *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (2 * j + 1)).invOfUnit 1 *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (n - 2 * j - 1)).invOfUnit 1 *
    (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j) ^ 2 + 4 * j ^ 2 + 6 * j + 2)

/-- Definitional formula for `edgevertexOddFormula`. -/
theorem edgevertexOddFormula_def (R : Type*) [CommRing R] (n j : ℕ) :
    edgevertexOddFormula R n j = (-1 : R⟦X⟧) ^ (n + j + 1) *
      QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) (n - j) *
      (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j - r) - 1))) *
      (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (2 * j + 1)).invOfUnit 1 *
      (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (n - 2 * j - 1)).invOfUnit 1 *
      (PowerSeries.X : R⟦X⟧) ^ (2 * (n - j) ^ 2 + 4 * j ^ 2 + 6 * j + 2) := by rfl

/-- `edgevertexOddFormula R n j` is the negation of `edgevertexOddLiteralFormula R n j`. -/
theorem edgevertexOddFormula_eq_neg_literal (R : Type*) [CommRing R] (n j : ℕ) :
    edgevertexOddFormula R n j = -edgevertexOddLiteralFormula R n j := by
  rw [edgevertexOddFormula_def, edgevertexOddLiteralFormula_def, pow_succ]; ring

/-- **Sign-Prefactor Counterexample to Literal Proposition 6.2(2) (`main.tex:556`)**:
At $n = 1, j = 0$ ($3$ vertices, $2$ edges) and weight $N = 4$, the unique admissible neighborly
partition with $3$ parts of weight $4$ has $\mathrm{sign}(\lambda) = +1$, matching
`coeff 4 (edgevertexOddFormula ℤ 1 0) = 1`, whereas
`coeff 4 (edgevertexOddLiteralFormula ℤ 1 0) = -1`. -/
theorem edgevertex_odd_literal_sign_counterexample :
    (∑ p ∈ admNeighborlyWithParts 3 4, p.sign) = 1 ∧
    PowerSeries.coeff 4 (edgevertexOddFormula ℤ 1 0) = 1 ∧
    PowerSeries.coeff 4 (edgevertexOddLiteralFormula ℤ 1 0) = -1 ∧
    PowerSeries.coeff 4 (edgevertexOddLiteralFormula ℤ 1 0) ≠
      ∑ p ∈ admNeighborlyWithParts 3 4, p.sign := by
  have hsum : (∑ p ∈ admNeighborlyWithParts 3 4, p.sign) = 1 := by decide
  have hlit : PowerSeries.coeff 4 (edgevertexOddLiteralFormula ℤ 1 0) = -1 := by
    rw [edgevertexOddLiteralFormula_def]
    simp only [Nat.add_zero, pow_one, Nat.sub_zero, Finset.range_zero, Finset.prod_empty,
      mul_one, Nat.mul_zero, zero_add, Nat.sub_self, QAnalogue.qPochhammer_zero,
      QAnalogue.qPochhammer_one, sub_neg_eq_add, invOfUnit_one,
      show 2 * 1 ^ 2 + 4 * 0 ^ 2 + 6 * 0 + 2 = 4 from rfl]
    rw [mul_comm _ ((PowerSeries.X : ℤ⟦X⟧) ^ 4), PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hrep : PowerSeries.coeff 4 (edgevertexOddFormula ℤ 1 0) = 1 := by
    rw [edgevertexOddFormula_eq_neg_literal, map_neg, hlit, neg_neg]
  exact ⟨hsum, hrep, hlit, by omega⟩

/-- Combined closed-form generating function family $F(V, E) \in R\llbracket X \rrbracket$ of
Proposition 6.2 (`\label{edgevertex}`, `main.tex:545-559`) indexed by vertex count $V$ and
edge count $E$ of $G'_\lambda$. -/
noncomputable def edgevertexClosedForm (R : Type*) [CommRing R] (V E : ℕ) : R⟦X⟧ :=
  if V % 2 = 0 then
    if V / 2 ≤ E ∧ 2 * (E - V / 2) ≤ V / 2 then edgevertexEvenFormula R (V / 2) (E - V / 2) else 0
  else
    if (V - 1) / 2 + 1 ≤ E ∧ 2 * (E - (V - 1) / 2 - 1) + 1 ≤ (V - 1) / 2 then
      edgevertexOddFormula R ((V - 1) / 2) (E - (V - 1) / 2 - 1)
    else 0

/-- Base value `edgevertexClosedForm R 0 0 = 1`. -/
@[simp] theorem edgevertexClosedForm_zero_zero (R : Type*) [CommRing R] :
    edgevertexClosedForm R 0 0 = 1 := by
  simp [edgevertexClosedForm, edgevertexEvenFormula_def, invOfUnit_one]

/-- For even $V = 2n$ and $E = n + j$ with $2j \le n$, `edgevertexClosedForm R (2 * n) (n + j)`
equals `edgevertexEvenFormula R n j`. -/
theorem edgevertexClosedForm_even (R : Type*) [CommRing R] {n j : ℕ} (hj : 2 * j ≤ n) :
    edgevertexClosedForm R (2 * n) (n + j) = edgevertexEvenFormula R n j := by
  simp [edgevertexClosedForm, Nat.mul_div_right n two_pos, hj]

/-- For odd $V = 2n + 1$ and $E = n + j + 1$ with $2j + 1 \le n$,
`edgevertexClosedForm R (2 * n + 1) (n + j + 1)` equals `edgevertexOddFormula R n j`. -/
theorem edgevertexClosedForm_odd (R : Type*) [CommRing R] {n j : ℕ} (hj : 2 * j + 1 ≤ n) :
    edgevertexClosedForm R (2 * n + 1) (n + j + 1) = edgevertexOddFormula R n j := by
  unfold edgevertexClosedForm
  simp only [show (2 * n + 1) % 2 ≠ 0 by omega, show (2 * n + 1 - 1) / 2 = n by omega,
    show n + j + 1 - n - 1 = j by omega, hj, ↓reduceIte, and_true]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h

private lemma edgevertexClosedForm_eq_zero_of_out (R : Type*) [CommRing R] {V E : ℕ}
    (h : ¬ (V ≤ 2 * E ∧ 4 * E ≤ 3 * V)) : edgevertexClosedForm R V E = 0 := by
  unfold edgevertexClosedForm; split_ifs <;> first | rfl | exact False.elim (h ⟨by omega, by omega⟩)
private noncomputable def oddAscProd (R : Type*) [CommRing R] (a j : ℕ) : R⟦X⟧ :=
  ∏ s ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (a + 2 * s))
private lemma oddAscProd_zero (R : Type*) [CommRing R] (a : ℕ) : oddAscProd R a 0 = 1 := by
  simp [oddAscProd]
private lemma oddAscProd_succ_right (R : Type*) [CommRing R] (a j : ℕ) :
    oddAscProd R a (j + 1) = oddAscProd R a j * (1 - (PowerSeries.X : R⟦X⟧) ^ (a + 2 * j)) :=
  Finset.prod_range_succ _ j
private lemma oddAscProd_succ_left (R : Type*) [CommRing R] (a j : ℕ) :
    oddAscProd R a (j + 1) = (1 - (PowerSeries.X : R⟦X⟧) ^ a) * oddAscProd R (a + 2) j := by
  rw [oddAscProd, Finset.prod_range_succ', mul_zero, add_zero, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun s _ ↦ by rw [show a + 2 * (s + 1) = a + 2 + 2 * s by ring]
private lemma oddDescProd_eq_oddAscProd (R : Type*) [CommRing R] {m j : ℕ} (hj : j ≤ m) :
    (∏ r ∈ Finset.range j, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (m - r) - 1))) =
      oddAscProd R (2 * (m - j) + 1) j := by
  rw [← Finset.prod_range_reflect (fun r ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (m - r) - 1)) j,
    oddAscProd]
  refine Finset.prod_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
  rw [show 2 * (m - (j - 1 - s)) - 1 = 2 * (m - j) + 1 + 2 * s by omega]
private noncomputable def evTerm (R : Type*) [CommRing R] (s p a o qj qk m : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ s * QAnalogue.qPochhammer (-PowerSeries.X) (PowerSeries.X ^ 2) p *
    oddAscProd R a o *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) qj).invOfUnit 1 *
    (QAnalogue.qPochhammer (PowerSeries.X ^ 2) (PowerSeries.X ^ 2) qk).invOfUnit 1 *
    (PowerSeries.X : R⟦X⟧) ^ m
private lemma edgevertexEvenFormula_param (R : Type*) [CommRing R] (j k : ℕ) :
    edgevertexEvenFormula R (2 * j + k) j = evTerm R (3 * j + k) (j + k) (2 * k + 1) j (2 * j) k
      (2 * (j + k) ^ 2 + 4 * j ^ 2 + 2 * j) := by
  rw [edgevertexEvenFormula_def, evTerm, show 2 * j + k + j = 3 * j + k by ring,
    show 2 * j + k - j = j + k by omega, show 2 * j + k - 2 * j = k by omega,
    oddDescProd_eq_oddAscProd R (m := j + k) (j := j) (by omega),
    show 2 * (j + k - j) + 1 = 2 * k + 1 by omega]
private lemma edgevertexOddFormula_param (R : Type*) [CommRing R] (j k : ℕ) :
    edgevertexOddFormula R (2 * j + k + 1) j =
      evTerm R (3 * j + k + 2) (j + k + 1) (2 * k + 3) j (2 * j + 1) k
        (2 * (j + k + 1) ^ 2 + 4 * j ^ 2 + 6 * j + 2) := by
  rw [edgevertexOddFormula_def, evTerm, show 2 * j + k + 1 + j + 1 = 3 * j + k + 2 by ring,
    show 2 * j + k + 1 - j = j + k + 1 by omega, show 2 * j + k + 1 - 2 * j - 1 = k by omega,
    oddDescProd_eq_oddAscProd R (m := j + k + 1) (j := j) (by omega),
    show 2 * (j + k + 1 - j) + 1 = 2 * k + 3 by omega]
private lemma qPochhammer_neg_X_succ (R : Type*) [CommRing R] (m : ℕ) :
    QAnalogue.qPochhammer (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) (m + 1) =
      QAnalogue.qPochhammer (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) m *
        (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * m + 1)) := by
  rw [QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ',
    show 2 * m + 1 = 1 + 2 * m by ring]
private lemma edgevertexEven_poly_step {S : Type*} [CommRing S] (q : S) (j k : ℕ)
    (hjk : 1 ≤ j + k) :
    let V := 4 * j + 2 * k
    (1 - q ^ V) * (1 + q ^ (2 * (j + k - 1) + 1)) *
        (if 1 ≤ j then 1 - q ^ (2 * (j + k - 1) + 1) else 1) =
      (1 + q ^ (V - 1)) * (1 - q ^ (2 * k)) *
          (if 1 ≤ j then 1 - q ^ (2 * k - 1) else 1) * q ^ (4 * j) +
        (1 + q ^ (V - 2) + q ^ (V - 1)) * (1 - q ^ (4 * j)) * (1 - q ^ (2 * k)) +
        (1 - q ^ (4 * j)) * (1 - q ^ (4 * j - 2)) * q ^ (2 * k) := by
  intro V; rcases j with _ | j' <;> rcases k with _ | k'
  · omega
  · rw [show V - 1 = 2 * k' + 1 by dsimp [V]; omega, show V - 2 = 2 * k' by dsimp [V]; omega,
      show V = 2 * k' + 2 by dsimp [V]; omega,
      show 2 * (0 + (k' + 1) - 1) + 1 = 2 * k' + 1 by omega, show 2 * (k' + 1) = 2 * k' + 2 by ring]
    simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte, pow_add]; ring
  · rw [show 4 * (j' + 1) - 2 = 4 * j' + 2 by omega, show V = 4 * j' + 4 by dsimp [V]; omega,
      show 2 * (j' + 1 + 0 - 1) + 1 = 2 * j' + 1 by omega, show 4 * (j' + 1) = 4 * j' + 4 by ring]
    simp only [show 1 ≤ j' + 1 by omega, ↓reduceIte, pow_zero, sub_self, mul_zero, zero_mul,
      pow_add, pow_mul']; ring
  · rw [show V - 1 = 4 * j' + 2 * k' + 5 by dsimp [V]; omega,
      show V - 2 = 4 * j' + 2 * k' + 4 by dsimp [V]; omega,
      show V = 4 * j' + 2 * k' + 6 by dsimp [V]; omega,
      show 2 * (j' + 1 + (k' + 1) - 1) + 1 = 2 * j' + 2 * k' + 3 by omega,
      show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega, show 2 * (k' + 1) = 2 * k' + 2 by ring,
      show 4 * (j' + 1) - 2 = 4 * j' + 2 by omega, show 4 * (j' + 1) = 4 * j' + 4 by ring]
    simp only [show 1 ≤ j' + 1 by omega, ↓reduceIte, pow_add, pow_mul']; ring
private lemma edgevertexOdd_poly_step {S : Type*} [CommRing S] (q : S) (j k : ℕ) :
    let V := 4 * j + 2 * k + 3
    (1 - q ^ V) * (1 + q ^ (2 * j + 2 * k + 1)) *
        (if 1 ≤ j then 1 - q ^ (2 * j + 2 * k + 1) else 1) =
      (1 + q ^ (4 * j + 2 * k + 2)) * (1 - q ^ (2 * k)) *
          (if 1 ≤ j then 1 - q ^ (2 * k + 1) else 1) * q ^ (4 * j + 2) +
        (1 + q ^ (4 * j + 2 * k + 1) + q ^ (4 * j + 2 * k + 2)) *
          (1 - q ^ (4 * j + 2)) * (if 1 ≤ j then 1 - q ^ (2 * k + 1) else 1) +
        (1 - q ^ (4 * j + 2)) * (1 - q ^ (4 * j)) * q ^ (2 * k + 1) := by
  intro V; rcases j with _ | j'
  · rw [show V = 2 * k + 3 by dsimp [V]; ring]
    simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte, pow_add]; ring
  · rw [show V = 4 * j' + 2 * k + 7 by dsimp [V]; ring, show 4 * (j' + 1) = 4 * j' + 4 by ring,
      show 2 * (j' + 1) = 2 * j' + 2 by ring]
    simp only [show 1 ≤ j' + 1 by omega, ↓reduceIte, pow_add, pow_mul']; ring
private lemma neg_one_pow_succ {S : Type*} [CommRing S] (n : ℕ) :
    (-1 : S) ^ n = -((-1 : S) ^ (n + 1)) := by rw [pow_succ]; ring
private lemma neg_one_pow_add_two {S : Type*} [CommRing S] (n : ℕ) :
    (-1 : S) ^ n = (-1 : S) ^ (n + 2) := by rw [pow_succ, pow_succ]; ring
private lemma neg_one_pow_add_three {S : Type*} [CommRing S] (n : ℕ) :
    (-1 : S) ^ n = -((-1 : S) ^ (n + 3)) := by rw [pow_succ, pow_succ, pow_succ]; ring
private lemma factor_hL {S : Type*} [CommRing S] (XV S0 P0 X1 O0 I1 QJ0 QK0 XM0 : S) :
    (1 - XV) * (S0 * (P0 * X1) * (O0 * I1) * QJ0 * QK0 * XM0) =
      (S0 * P0 * O0 * QJ0 * QK0 * XM0) * ((1 - XV) * X1 * I1) := by ring
private lemma factor_hR1 {S : Type*} [CommRing S] (A1 X2V S0 P0 J1 O0 QJ0 QK0 K1 XE1 XM0 X4j : S)
    (hE : X2V * XE1 = XM0 * X4j) :
    -(A1 * X2V) * (-S0 * P0 * (J1 * O0) * QJ0 * (QK0 * K1) * XE1) =
      (S0 * P0 * O0 * QJ0 * QK0 * XM0) * (A1 * K1 * J1 * X4j) := by
  linear_combination S0 * P0 * O0 * QJ0 * QK0 * A1 * K1 * J1 * hE
private lemma factor_hR2a {S : Type*} [CommRing S] (A2 X2V S0 P0 O0 QJ0 J1 QK0 K1 XE2 XM0 : S)
    (hE : X2V * XE2 = XM0) :
    (A2 * X2V) * (S0 * P0 * O0 * (QJ0 * J1) * (QK0 * K1) * XE2) =
      (S0 * P0 * O0 * QJ0 * QK0 * XM0) * (A2 * J1 * K1) := by
  linear_combination S0 * P0 * O0 * QJ0 * QK0 * A2 * J1 * K1 * hE
private lemma factor_hR2b {S : Type*} [CommRing S] (A2 X2V S0 P0 J2 O0 QJ0 J1 QK0 XE2 XM0 : S)
    (hE : X2V * XE2 = XM0) :
    (A2 * X2V) * (S0 * P0 * (J2 * O0) * (QJ0 * J1) * QK0 * XE2) =
      (S0 * P0 * O0 * QJ0 * QK0 * XM0) * (A2 * J1 * J2) := by
  linear_combination S0 * P0 * O0 * QJ0 * QK0 * A2 * J1 * J2 * hE
private lemma factor_hR3 {S : Type*} [CommRing S] (X3V S0 P0 O0 QJ0 J1 J2 QK0 XE3 XM0 X2k : S)
    (hE : X3V * XE3 = XM0 * X2k) :
    X3V * (-S0 * P0 * O0 * (QJ0 * J1 * J2) * QK0 * XE3) =
      -((S0 * P0 * O0 * QJ0 * QK0 * XM0) * (J1 * J2 * X2k)) := by
  linear_combination -S0 * P0 * O0 * QJ0 * QK0 * J1 * J2 * hE
private lemma combine_recurrence {S : Type*} [CommRing S] (C : S) {L B1 B2 B3 LHS R1 R2 R3 : S}
    (hpoly : L = B1 + B2 + B3)
    (hL : LHS = C * L) (hR1 : R1 = C * B1) (hR2 : R2 = C * B2) (hR3 : R3 = -(C * B3)) :
    LHS = R1 + R2 - R3 := by rw [hL, hR1, hR2, hR3, hpoly]; ring
private lemma oddAscProd_split_left (R : Type*) [CommRing R] {a1 j e1 a0 : ℕ}
    (ha : a0 = a1 + 2) (he1 : a1 = e1) :
    oddAscProd R a1 j =
      (if 1 ≤ j then 1 - (PowerSeries.X : R⟦X⟧) ^ e1 else 1) * oddAscProd R a0 (j - 1) := by
  rcases j with _ | j' <;> simp [oddAscProd_zero, oddAscProd_succ_left, ha, he1]
private lemma invQ_step (R : Type*) [CommRing R] {m1 m e : ℕ} (hm : m = m1 + 1) (he : 2 * m = e) :
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 2) m1) 1 =
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 2) m) 1 *
      (1 - (PowerSeries.X : R⟦X⟧) ^ e) := by
  rw [hm, invOfUnit_qPochhammer_X_pow_step R (by omega : 1 ≤ 2), show 2 * m1 + 2 = e by omega]
private lemma evTerm_lhs (R : Type*) [CommRing R] (XV : R⟦X⟧)
    {s0 p1 p0 a0 j qj0 k m0 ep1 e1 : ℕ}
    (hidx : p1 = p0 + 1 ∧ 2 * p0 + 1 = ep1 ∧ (1 ≤ j → a0 + 2 * (j - 1) = e1)) :
    (1 - XV) * evTerm R s0 p1 a0 j qj0 k m0 = evTerm R s0 p0 a0 (j - 1) qj0 k m0 *
      ((1 - XV) * (1 + (PowerSeries.X : R⟦X⟧) ^ ep1) *
        (if 1 ≤ j then 1 - (PowerSeries.X : R⟦X⟧) ^ e1 else 1)) := by
  have hO : oddAscProd R a0 j =
      oddAscProd R a0 (j - 1) * (if 1 ≤ j then 1 - (PowerSeries.X : R⟦X⟧) ^ e1 else 1) := by
    rcases j with _ | j'
    · simp
    · have he := hidx.2.2 (by omega)
      rw [Nat.add_sub_cancel] at he; simp [oddAscProd_succ_right, he]
  unfold evTerm; rw [hidx.1, qPochhammer_neg_X_succ, hidx.2.1, hO]
  exact factor_hL _ _ _ _ _ _ _ _ _
private lemma evTerm_r1_ite (R : Type*) [CommRing R]
    {V e1 s1 p1 a1 j qj0 k1 m1 s0 p0 a0 k m0 ea1 epost : ℕ}
    (hidx : e1 + (2 * V - 2) = 3 * V - 3 ∧
      (1 ≤ k → s0 = s1 + 1 ∧ p1 = p0 ∧ a0 = a1 + 2 ∧ k = k1 + 1 ∧ a1 = ea1))
    (hm : 1 ≤ k → (2 * V - 2) + m1 = m0 + epost) :
    -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
      (if 1 ≤ k then evTerm R s1 p1 a1 j qj0 k1 m1 else 0) =
    evTerm R s0 p0 a0 (j - 1) qj0 k m0 *
      ((1 + (PowerSeries.X : R⟦X⟧) ^ e1) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k)) *
        (if 1 ≤ j then 1 - (PowerSeries.X : R⟦X⟧) ^ ea1 else 1) *
        (PowerSeries.X : R⟦X⟧) ^ epost) := by
  by_cases hk1 : 1 ≤ k
  · rcases hidx.2 hk1 with ⟨hs, hp, ha, hk, he1⟩; simp only [hk1, ↓reduceIte]
    rw [show (PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + PowerSeries.X ^ (3 * V - 3) =
      (1 + PowerSeries.X ^ e1) * PowerSeries.X ^ (2 * V - 2) by
        rw [add_mul, one_mul, ← pow_add, hidx.1]]
    unfold evTerm
    rw [neg_one_pow_succ s1, ← hs, hp, oddAscProd_split_left R ha he1, invQ_step R hk rfl]
    exact factor_hR1 _ _ _ _ _ _ _ _ _ _ _ _ (by rw [← pow_add, ← pow_add, hm hk1])
  · simp [hk1, show 2 * k = 0 by omega]
private lemma evTerm_r2_even_ite (R : Type*) [CommRing R]
    {V e2 e1 s2 p2 a2 j qj2 k2 m2 s0 p0 a0 qj0 k m0 eqj : ℕ}
    (hidx : e2 + (2 * V - 2) = 3 * V - 4 ∧ e1 + (2 * V - 2) = 3 * V - 3 ∧ 2 * qj0 = eqj ∧
      (¬1 ≤ j → eqj = 0) ∧
      (1 ≤ j → 1 ≤ k → s0 = s2 + 2 ∧ p2 = p0 ∧ a2 = a0 ∧ qj0 = qj2 + 1 ∧ k = k2 + 1))
    (hm : 1 ≤ j → 1 ≤ k → (2 * V - 2) + m2 = m0) :
    ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
      (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
      (if 1 ≤ j ∧ 1 ≤ k then evTerm R s2 p2 a2 (j - 1) qj2 k2 m2 else 0) =
    evTerm R s0 p0 a0 (j - 1) qj0 k m0 *
      ((1 + (PowerSeries.X : R⟦X⟧) ^ e2 + (PowerSeries.X : R⟦X⟧) ^ e1) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ eqj) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k))) := by
  by_cases hjk : 1 ≤ j ∧ 1 ≤ k
  · rcases hjk with ⟨hj, hk1⟩; rcases hidx.2.2.2.2 hj hk1 with ⟨hs, hp, ha, hqj, hk⟩
    simp only [hj, hk1, and_self, ↓reduceIte]
    rw [show (PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + PowerSeries.X ^ (3 * V - 4) +
        PowerSeries.X ^ (3 * V - 3) =
      (1 + PowerSeries.X ^ e2 + PowerSeries.X ^ e1) * PowerSeries.X ^ (2 * V - 2) by
        rw [add_mul, add_mul, one_mul, ← pow_add, ← pow_add, hidx.1, hidx.2.1]]
    unfold evTerm
    rw [neg_one_pow_add_two s2, ← hs, hp, ha, invQ_step R hqj hidx.2.2.1, invQ_step R hk rfl]
    exact factor_hR2a _ _ _ _ _ _ _ _ _ _ _ (by rw [← pow_add, hm hj hk1])
  · rcases not_and_or.mp hjk with hj | hk1
    · simp [hjk, hidx.2.2.2.1 hj]
    · simp [hjk, show 2 * k = 0 by omega]
private lemma evTerm_r2_odd (R : Type*) [CommRing R]
    {V e2 e1 s2 p0 a2 j qj2 k m2 s0 a0 qj0 m0 eqj : ℕ}
    (hidx : e2 + (2 * V - 2) = 3 * V - 4 ∧ e1 + (2 * V - 2) = 3 * V - 3 ∧
      s0 = s2 + 2 ∧ a0 = a2 + 2 ∧ qj0 = qj2 + 1 ∧ 2 * qj0 = eqj)
    (hm : (2 * V - 2) + m2 = m0) :
    ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
      (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) * evTerm R s2 p0 a2 j qj2 k m2 =
    evTerm R s0 p0 a0 (j - 1) qj0 k m0 *
      ((1 + (PowerSeries.X : R⟦X⟧) ^ e2 + (PowerSeries.X : R⟦X⟧) ^ e1) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ eqj) *
        (if 1 ≤ j then 1 - (PowerSeries.X : R⟦X⟧) ^ a2 else 1)) := by
  rcases hidx with ⟨hV2, hV1, hs, ha, hqj, heqj⟩
  rw [show (PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + PowerSeries.X ^ (3 * V - 4) +
      PowerSeries.X ^ (3 * V - 3) =
    (1 + PowerSeries.X ^ e2 + PowerSeries.X ^ e1) * PowerSeries.X ^ (2 * V - 2) by
      rw [add_mul, add_mul, one_mul, ← pow_add, ← pow_add, hV2, hV1]]
  unfold evTerm
  rw [neg_one_pow_add_two s2, ← hs, oddAscProd_split_left R ha rfl, invQ_step R hqj heqj]
  exact factor_hR2b _ _ _ _ _ _ _ _ _ _ _ (by rw [← pow_add, hm])
private lemma evTerm_r3_ite (R : Type*) [CommRing R]
    {epre s3 p3 a0 j qj3 k m3 s0 p0 qj0 m0 eqj1 eqj2 epost : ℕ}
    (hidx : 2 * qj0 = eqj1 ∧ (¬1 ≤ j → eqj2 = 0) ∧
      (1 ≤ j → s0 = s3 + 3 ∧ p3 = p0 ∧ qj0 = qj3 + 2 ∧ 2 * qj3 + 2 = eqj2))
    (hm : 1 ≤ j → epre + m3 = m0 + epost) :
    (PowerSeries.X : R⟦X⟧) ^ epre *
      (if 1 ≤ j then evTerm R s3 p3 a0 (j - 1) qj3 k m3 else 0) =
    -(evTerm R s0 p0 a0 (j - 1) qj0 k m0 * ((1 - (PowerSeries.X : R⟦X⟧) ^ eqj1) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ eqj2) * (PowerSeries.X : R⟦X⟧) ^ epost)) := by
  by_cases hj : 1 ≤ j
  · rcases hidx.2.2 hj with ⟨hs, hp, hqj, heqj2⟩; simp only [hj, ↓reduceIte]; unfold evTerm
    rw [neg_one_pow_add_three s3, ← hs, hp,
      invQ_step R (m := qj3 + 1) rfl heqj2, invQ_step R (m := qj0) (by omega) hidx.1]
    exact factor_hR3 _ _ _ _ _ _ _ _ _ _ _ (by rw [← pow_add, ← pow_add, hm hj])
  · simp [hj, hidx.2.1 hj]
private lemma ite_closedForm_eq (R : Type*) [CommRing R] {P Q : Prop} [Decidable P] [Decidable Q]
    {V' E' : ℕ} {F : R⟦X⟧} (hPQ : Q → P) (hF : Q → edgevertexClosedForm R V' E' = F)
    (hout : ¬Q → P → ¬(V' ≤ 2 * E' ∧ 4 * E' ≤ 3 * V')) :
    (if P then edgevertexClosedForm R V' E' else 0) = if Q then F else 0 := by
  by_cases hQ : Q
  · simp [hQ, hPQ hQ, hF hQ]
  · simp only [hQ, ↓reduceIte]; split_ifs with hP
    · exact edgevertexClosedForm_eq_zero_of_out R (hout hQ hP)
    · rfl
private lemma ite_closedForm_even (R : Type*) [CommRing R] {P Q : Prop} [Decidable P]
    [Decidable Q] {V' E' j k : ℕ}
    (hidx : (Q → P ∧ V' = 2 * (2 * j + k) ∧ E' = (2 * j + k) + j) ∧
      (¬Q → P → ¬(V' ≤ 2 * E' ∧ 4 * E' ≤ 3 * V'))) :
    (if P then edgevertexClosedForm R V' E' else 0) =
      if Q then evTerm R (3 * j + k) (j + k) (2 * k + 1) j (2 * j) k
        (2 * (j + k) ^ 2 + 4 * j ^ 2 + 2 * j) else 0 :=
  ite_closedForm_eq R (fun hQ ↦ (hidx.1 hQ).1) (fun hQ ↦ by
    rw [(hidx.1 hQ).2.1, (hidx.1 hQ).2.2, edgevertexClosedForm_even R (by omega),
      edgevertexEvenFormula_param]) hidx.2
private lemma ite_closedForm_odd (R : Type*) [CommRing R] {P Q : Prop} [Decidable P]
    [Decidable Q] {V' E' j k : ℕ}
    (hidx : (Q → P ∧ V' = 2 * (2 * j + k + 1) + 1 ∧ E' = (2 * j + k + 1) + j + 1) ∧
      (¬Q → P → ¬(V' ≤ 2 * E' ∧ 4 * E' ≤ 3 * V'))) :
    (if P then edgevertexClosedForm R V' E' else 0) =
      if Q then evTerm R (3 * j + k + 2) (j + k + 1) (2 * k + 3) j (2 * j + 1) k
        (2 * (j + k + 1) ^ 2 + 4 * j ^ 2 + 6 * j + 2) else 0 :=
  ite_closedForm_eq R (fun hQ ↦ (hidx.1 hQ).1) (fun hQ ↦ by
    rw [(hidx.1 hQ).2.1, (hidx.1 hQ).2.2, edgevertexClosedForm_odd R (by omega),
      edgevertexOddFormula_param]) hidx.2
private lemma edgevertexEven_recurrence_param (R : Type*) [CommRing R] (j k : ℕ)
    (hjk : 1 ≤ j + k) :
    let V := 4 * j + 2 * k; let E := 3 * j + k
    (1 - (PowerSeries.X : R⟦X⟧) ^ V) * edgevertexClosedForm R V E =
      -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        (if 2 ≤ V ∧ 1 ≤ E then edgevertexClosedForm R (V - 2) (E - 1) else 0) +
      ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        (if 3 ≤ V ∧ 2 ≤ E then edgevertexClosedForm R (V - 3) (E - 2) else 0) -
      (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) *
        (if 4 ≤ V ∧ 3 ≤ E then edgevertexClosedForm R (V - 4) (E - 3) else 0) := by
  intro V E
  have hLHS : edgevertexClosedForm R V E = evTerm R (3 * j + k) (j + k) (2 * k + 1) j (2 * j) k
      (2 * (j + k) ^ 2 + 4 * j ^ 2 + 2 * j) := by
    rw [show V = 2 * (2 * j + k) by dsimp [V]; ring,
      show E = (2 * j + k) + j by dsimp [E]; ring, edgevertexClosedForm_even R (by omega),
      edgevertexEvenFormula_param]
  rw [hLHS,
    ite_closedForm_even R (Q := 1 ≤ k) (j := j) (k := k - 1) (by dsimp [V, E]; omega),
    ite_closedForm_odd R (Q := 1 ≤ j ∧ 1 ≤ k) (j := j - 1) (k := k - 1) (by dsimp [V, E]; omega),
    ite_closedForm_even R (Q := 1 ≤ j) (j := j - 1) (k := k) (by dsimp [V, E]; omega)]
  exact combine_recurrence
    (evTerm R (3 * j + k) (j + k - 1) (2 * k + 1) (j - 1) (2 * j) k
      (2 * (j + k) ^ 2 + 4 * j ^ 2 + 2 * j))
    (edgevertexEven_poly_step (PowerSeries.X : R⟦X⟧) j k hjk) (evTerm_lhs R _ (by omega))
    (evTerm_r1_ite R (by dsimp [V]; omega) fun hk ↦ by
      rw [show 2 * V - 2 = 8 * j + 4 * (k - 1) + 2 by dsimp [V]; omega]
      conv_rhs => rw [← Nat.sub_add_cancel hk]
      ring)
    (evTerm_r2_even_ite R (by dsimp [V]; omega) fun hj hk ↦ by
      rw [show 2 * V - 2 = 8 * (j - 1) + 4 * (k - 1) + 10 by dsimp [V]; omega]
      conv_rhs => rw [← Nat.sub_add_cancel hj, ← Nat.sub_add_cancel hk]
      ring)
    (evTerm_r3_ite R (by omega) fun hj ↦ by
      rw [show 3 * V - 4 = 12 * (j - 1) + 6 * k + 8 by dsimp [V]; omega]
      conv_rhs => rw [← Nat.sub_add_cancel hj]
      ring)
private lemma edgevertexOdd_recurrence_param (R : Type*) [CommRing R] (j k : ℕ) :
    let V := 4 * j + 2 * k + 3; let E := 3 * j + k + 2
    (1 - (PowerSeries.X : R⟦X⟧) ^ V) * edgevertexClosedForm R V E =
      -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        (if 2 ≤ V ∧ 1 ≤ E then edgevertexClosedForm R (V - 2) (E - 1) else 0) +
      ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        (if 3 ≤ V ∧ 2 ≤ E then edgevertexClosedForm R (V - 3) (E - 2) else 0) -
      (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) *
        (if 4 ≤ V ∧ 3 ≤ E then edgevertexClosedForm R (V - 4) (E - 3) else 0) := by
  intro V E
  have hLHS : edgevertexClosedForm R V E =
      evTerm R (3 * j + k + 2) (j + k + 1) (2 * k + 3) j (2 * j + 1) k
        (2 * (j + k + 1) ^ 2 + 4 * j ^ 2 + 6 * j + 2) := by
    rw [show V = 2 * (2 * j + k + 1) + 1 by dsimp [V]; ring,
      show E = (2 * j + k + 1) + j + 1 by dsimp [E]; ring, edgevertexClosedForm_odd R (by omega),
      edgevertexOddFormula_param]
  have hTerm2 : (if 3 ≤ V ∧ 2 ≤ E then edgevertexClosedForm R (V - 3) (E - 2) else 0) =
      evTerm R (3 * j + k) (j + k) (2 * k + 1) j (2 * j) k
        (2 * (j + k) ^ 2 + 4 * j ^ 2 + 2 * j) := by
    simp only [show 3 ≤ V ∧ 2 ≤ E by dsimp [V, E]; omega, and_self, ↓reduceIte]
    rw [show V - 3 = 2 * (2 * j + k) by dsimp [V]; omega,
      show E - 2 = (2 * j + k) + j by dsimp [E]; omega, edgevertexClosedForm_even R (by omega),
      edgevertexEvenFormula_param]
  rw [hLHS,
    ite_closedForm_odd R (Q := 1 ≤ k) (j := j) (k := k - 1) (by dsimp [V, E]; omega),
    hTerm2,
    ite_closedForm_odd R (Q := 1 ≤ j) (j := j - 1) (k := k) (by dsimp [V, E]; omega)]
  exact combine_recurrence
    (evTerm R (3 * j + k + 2) (j + k) (2 * k + 3) (j - 1) (2 * j + 1) k
      (2 * (j + k + 1) ^ 2 + 4 * j ^ 2 + 6 * j + 2))
    (edgevertexOdd_poly_step (PowerSeries.X : R⟦X⟧) j k) (evTerm_lhs R _ (by omega))
    (evTerm_r1_ite R (by dsimp [V]; omega) fun hk ↦ by
      rw [show 2 * V - 2 = 8 * j + 4 * k + 4 by dsimp [V]; omega,
        show j + (k - 1) + 1 = j + k by omega]; ring)
    (evTerm_r2_odd R (by dsimp [V]; omega)
      (by rw [show 2 * V - 2 = 8 * j + 4 * k + 4 by dsimp [V]; omega]; ring))
    (evTerm_r3_ite R (by omega) fun hj ↦ by
      rw [show 3 * V - 4 = 12 * (j - 1) + 6 * k + 17 by dsimp [V]; omega]
      conv_rhs => rw [← Nat.sub_add_cancel hj]
      ring)

/-- **Proposition 6.2 Two-Variable Recurrence (`\label{edgevertex}`, `main.tex:542-559`)**:
For all $V \ge 1$ and $E \ge 0$, `edgevertexClosedForm R V E` satisfies the exact two-variable
$(V, E)$ refinement of Proposition 4.2's recurrence. -/
theorem edgevertexClosedForm_recurrence (R : Type*) [CommRing R] {V E : ℕ} (hV : 1 ≤ V) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ V) * edgevertexClosedForm R V E =
      -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        (if 2 ≤ V ∧ 1 ≤ E then edgevertexClosedForm R (V - 2) (E - 1) else 0) +
      ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        (if 3 ≤ V ∧ 2 ≤ E then edgevertexClosedForm R (V - 3) (E - 2) else 0) -
      (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) *
        (if 4 ≤ V ∧ 3 ≤ E then edgevertexClosedForm R (V - 4) (E - 3) else 0) := by
  by_cases hvalid : V ≤ 2 * E ∧ 4 * E ≤ 3 * V
  · rcases Nat.even_or_odd' V with ⟨n, rfl | rfl⟩
    · set j := E - n; set k := n - 2 * j
      have h := edgevertexEven_recurrence_param R j k (by omega); dsimp only at h
      rwa [← show 2 * n = 4 * j + 2 * k by omega, ← show E = 3 * j + k by omega] at h
    · set j := E - n - 1; set k := n - 2 * j - 1
      have h := edgevertexOdd_recurrence_param R j k; dsimp only at h
      rwa [← show 2 * n + 1 = 4 * j + 2 * k + 3 by omega, ← show E = 3 * j + k + 2 by omega] at h
  · have hout : ∀ {V' E' : ℕ} (P : Prop) [Decidable P],
        (P → ¬(V' ≤ 2 * E' ∧ 4 * E' ≤ 3 * V')) →
        (if P then edgevertexClosedForm R V' E' else 0) = 0 := fun P _ hP ↦ by
      by_cases h : P
      · simp [h, edgevertexClosedForm_eq_zero_of_out R (hP h)]
      · simp [h]
    rw [edgevertexClosedForm_eq_zero_of_out R hvalid,
      hout (2 ≤ V ∧ 1 ≤ E) (by omega), hout (3 ≤ V ∧ 2 ≤ E) (by omega),
      hout (4 ≤ V ∧ 3 ≤ E) (by omega), mul_zero, mul_zero, mul_zero, mul_zero, add_zero, sub_zero]

/-- Unguarded form of `edgevertexClosedForm_recurrence` for all $V \ge 4$ and $E \ge 3$. -/
theorem edgevertexClosedForm_recurrence_of_ge (R : Type*) [CommRing R] {V E : ℕ}
    (hV : 4 ≤ V) (hE : 3 ≤ E) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ V) * edgevertexClosedForm R V E =
      -((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        edgevertexClosedForm R (V - 2) (E - 1) +
      ((PowerSeries.X : R⟦X⟧) ^ (2 * V - 2) + (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) +
        (PowerSeries.X : R⟦X⟧) ^ (3 * V - 3)) *
        edgevertexClosedForm R (V - 3) (E - 2) -
      (PowerSeries.X : R⟦X⟧) ^ (3 * V - 4) *
        edgevertexClosedForm R (V - 4) (E - 3) := by
  have h := edgevertexClosedForm_recurrence R (V := V) (E := E) (by omega)
  simpa [show 2 ≤ V ∧ 1 ≤ E by omega, show 3 ≤ V ∧ 2 ≤ E by omega,
    show 4 ≤ V ∧ 3 ≤ E by omega] using h

/-! ## §6.4 End-to-End Combinatorial Identifications: Propositions 6.1 & 6.2 and Equation (6.1) -/

/-- Evaluating `gfBivariate R` at $x = q$ (`evalXEqQ R (gfBivariate R)`) yields the combinatorial
generating function `gfAdmissibleNoOne R` for signed admissible neighborly partitions without a
part of size `1` (`main.tex:503, 533-536`). -/
theorem gfAdmissibleNoOne_eq_evalXEqQ_gfBivariate (R : Type*) [CommRing R] :
    gfAdmissibleNoOne R = evalXEqQ R (gfBivariate R) := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_gfAdmissibleNoOne, evalXEqQ_def, PowerSeries.coeff_map, PowerSeries.shiftXQ_def,
    PowerSeries.coeff_mk, map_sum]
  simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  have hpart : (admNeighborlyOfWeight N).filter (fun p ↦ 1 ∉ p.mu1) =
      (Finset.range (N + 1)).biUnion fun n ↦
        (admNeighborlyWithParts n N).filter (fun p ↦ 1 ∉ p.mu1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      mem_admNeighborlyWithParts, mem_admNeighborlyOfWeight]
    refine ⟨fun ⟨⟨hw, hadm⟩, hnot1⟩ ↦ ⟨p.numParts, ?_, ⟨rfl, hw, hadm⟩, hnot1⟩,
      fun ⟨_, _, ⟨_, hw, hadm⟩, hnot1⟩ ↦ ⟨⟨hw, hadm⟩, hnot1⟩⟩
    have h1 : p.mu1.card ≤ ∑ x ∈ p.mu1, x := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ p.pos_mu1 x hx
    have h2 : p.mu2.card ≤ ∑ x ∈ p.mu2, x := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ p.pos_mu2 hx
    rw [NeighborlyPair.numParts_def]; rw [NeighborlyPair.weight_def] at hw; omega
  rw [hpart, Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ by
    simp only [Finset.mem_filter, mem_admNeighborlyWithParts] at hpi hpj
    exact hij (hpi.1.1.symm.trans hpj.1.1)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [coeff_gfBivariate, show (∑ j ∈ Finset.range (N - n + 1),
      Polynomial.monomial j (PowerSeries.coeff (N - n) (gfParts R j))).coeff n =
      ∑ j ∈ Finset.range (N - n + 1),
        (Polynomial.monomial j (PowerSeries.coeff (N - n) (gfParts R j))).coeff n from
      map_sum (Polynomial.lcoeff R n) _ _]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [filter_no_one_admParts n N, ite_eq_left_iff.mpr fun h ↦ absurd hnN h,
    Finset.sum_image fun _ _ _ _ h ↦ shiftPair_injective 1 h]
  by_cases hle : n ≤ N - n
  · rw [Finset.sum_eq_single n (fun j _ hjn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hjn)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_gfParts]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [shiftPair_sign]
  · rw [Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hj; omega]
    refine Finset.sum_eq_zero fun q hq ↦ False.elim ?_
    obtain ⟨hnum, hw, _⟩ := mem_admNeighborlyWithParts.mp hq
    have h1 : q.mu1.card ≤ ∑ x ∈ q.mu1, x := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ q.pos_mu1 x hx
    have h2 : q.mu2.card ≤ ∑ x ∈ q.mu2, x := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx ↦ q.pos_mu2 hx
    rw [NeighborlyPair.numParts_def] at hnum
    rw [NeighborlyPair.weight_def] at hw
    omega

/-- `gfAdmissibleNoOne R` equals `evalXEqQ R (mainRhsSeries R)`. -/
theorem gfAdmissibleNoOne_eq_evalXEqQ_mainRhsSeries (R : Type*) [CommRing R] :
    gfAdmissibleNoOne R = evalXEqQ R (mainRhsSeries R) := by
  rw [gfAdmissibleNoOne_eq_evalXEqQ_gfBivariate R, ourmainthm R]

/-- **Proposition 6.1 infinite triple product (`\label{MMRR23}`, `main.tex:531-536`)**:
The signed generating function for all admissible neighborly partitions $\gamma$ without a part of
size `1` equals
$$\prod_{k=0}^\infty (1 - q^{5k+4})(1 - q^{5k+5})(1 - q^{5k+6}).$$ -/
theorem mmrr23_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    gfAdmissibleNoOne R =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 4)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 5)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * k + 6)) := by
  rw [gfAdmissibleNoOne_eq_evalXEqQ_mainRhsSeries R,
    evalXEqQ_mainRhsSeries_eq_tprod_triple R]

/-- **Proposition 6.1 unilateral series (`\label{MMRR23}`, `main.tex:531-538`)**:
The signed generating function for all admissible neighborly partitions $\gamma$ without a part of
size `1` equals
$$\sum_{k=0}^\infty (-1)^k q^{k(5k+3)/2} (1 + q + \cdots + q^{2k}).$$ -/
theorem mmrr23_tsum_unilateral (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    gfAdmissibleNoOne R =
      ∑' k : ℕ, (-1 : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ (k * (5 * k + 3) / 2) *
        ∑ j ∈ Finset.range (2 * k + 1), (PowerSeries.X : R⟦X⟧) ^ j := by
  rw [gfAdmissibleNoOne_eq_evalXEqQ_mainRhsSeries R,
    evalXEqQ_mainRhsSeries_eq_tsum_unilateral R]

/-- **Equation (6.1) (`main.tex:565-568`)**:
$$GF(x, q) = (x q; q)_\infty \sum_{k=0}^\infty \frac{q^{k^2}}{(q; q)_k} x^k
  = 1 + \sum_{k=1}^\infty \frac{(-1)^k x^{2k}}{(q; q)_k} q^{(5k^2 - k)/2}
    (x q; q)_{k-1}(1 - x q^{2k}).$$ -/
theorem gfBivariate_eq_qPochXQInf_mul_rogersRamanujanBivariate (R : Type*) [CommRing R] :
    gfBivariate R = PowerSeries.qPochXQInf R * rogersRamanujanBivariate R := by
  rw [ourmainthm R, qPochXQInf_mul_rogersRamanujanBivariate_eq_mainRhsSeries R]

/-- **Proposition 6.2 Unconditional Identification (`\label{edgevertex}`, `main.tex:545-559`)**:
For every vertex count $V$ and edge count $E$, the combinatorial generating function
`gfVertexEdge R V E` for signed admissible neighborly partitions $\lambda$ such that $G'_\lambda$
has $V$ vertices and $E$ edges equals `edgevertexClosedForm R V E`. -/
theorem gfVertexEdge_eq_edgevertexClosedForm (R : Type*) [CommRing R] (V E : ℕ) :
    gfVertexEdge R V E = edgevertexClosedForm R V E := by
  induction V using Nat.strong_induction_on generalizing E with
  | ind V ih =>
    rcases V with _ | m
    · rw [gfVertexEdge_zero]
      rcases E with _ | E'
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
          edgevertexClosedForm_eq_zero_of_out R (V := 0) (E := E' + 1) (by omega)]
    · refine (isUnit_one_sub_X_pow R (n := m + 1) (by omega)).mul_left_cancel ?_
      rw [gfVertexEdge_recurrence R (m + 1) E (by omega),
        edgevertexClosedForm_recurrence R (V := m + 1) (E := E) (by omega)]
      have h1 : (if 2 ≤ m + 1 ∧ 1 ≤ E then
          -((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) - 2) +
            (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 3)) *
            gfVertexEdge R (m + 1 - 2) (E - 1) else 0) =
          -((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) - 2) +
            (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 3)) *
          (if 2 ≤ m + 1 ∧ 1 ≤ E then edgevertexClosedForm R (m + 1 - 2) (E - 1) else 0) := by
        split_ifs with h
        · rw [ih (m + 1 - 2) (by omega)]
        · simp
      have h2 : (if 3 ≤ m + 1 ∧ 2 ≤ E then
          ((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) - 2) +
            (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 4) +
            (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 3)) *
            gfVertexEdge R (m + 1 - 3) (E - 2) else 0) =
          ((PowerSeries.X : R⟦X⟧) ^ (2 * (m + 1) - 2) +
            (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 4) +
            (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 3)) *
          (if 3 ≤ m + 1 ∧ 2 ≤ E then edgevertexClosedForm R (m + 1 - 3) (E - 2) else 0) := by
        split_ifs with h
        · rw [ih (m + 1 - 3) (by omega)]
        · simp
      have h3 : (if 4 ≤ m + 1 ∧ 3 ≤ E then
          (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 4) *
            gfVertexEdge R (m + 1 - 4) (E - 3) else 0) =
          (PowerSeries.X : R⟦X⟧) ^ (3 * (m + 1) - 4) *
          (if 4 ≤ m + 1 ∧ 3 ≤ E then edgevertexClosedForm R (m + 1 - 4) (E - 3) else 0) := by
        split_ifs with h
        · rw [ih (m + 1 - 4) (by omega)]
        · simp
      rw [h1, h2, h3]

/-- **Proposition 6.2(1) (`\label{edgevertex}`, `main.tex:550-553`)**:
For $2n$ vertices and $n + j$ edges ($2j \le n$), the generating function `gfVertexEdge R (2 * n)
(n + j)` equals
$$(-1)^{n+j} \frac{(-q; q^2)_{n-j} (q^{2n-2j-1}; q^{-2})_j}{(q^2; q^2)_{2j} (q^2; q^2)_{n-2j}}
  q^{2(n-j)^2 + 4j^2 + 2j}.$$ -/
theorem edgevertex_even (R : Type*) [CommRing R] {n j : ℕ} (hj : 2 * j ≤ n) :
    gfVertexEdge R (2 * n) (n + j) = edgevertexEvenFormula R n j := by
  rw [gfVertexEdge_eq_edgevertexClosedForm R, edgevertexClosedForm_even R hj]

/-- **Proposition 6.2(2) (`\label{edgevertex}`, `main.tex:554-557`, repaired sign)**:
For $2n + 1$ vertices and $n + j + 1$ edges ($2j + 1 \le n$), the generating function
`gfVertexEdge R (2 * n + 1) (n + j + 1)` equals
$$(-1)^{n+j+1} \frac{(-q; q^2)_{n-j} (q^{2n-2j-1}; q^{-2})_j}{(q^2; q^2)_{2j+1}
  (q^2; q^2)_{n-2j-1}} q^{2(n-j)^2 + 4j^2 + 6j + 2}.$$ -/
theorem edgevertex_odd (R : Type*) [CommRing R] {n j : ℕ} (hj : 2 * j + 1 ≤ n) :
    gfVertexEdge R (2 * n + 1) (n + j + 1) = edgevertexOddFormula R n j := by
  rw [gfVertexEdge_eq_edgevertexClosedForm R, edgevertexClosedForm_odd R hj]

/-- **Direct Counterexample to Literal Proposition 6.2(2) Sign on `gfVertexEdge` (`main.tex:556`)**:
At $n = 1, j = 0$ ($2n + 1 = 3$ vertices and $n + j + 1 = 2$ edges), `gfVertexEdge ℤ 3 2` has $q^4$
coefficient $+1$, whereas `edgevertexOddLiteralFormula ℤ 1 0` has $q^4$ coefficient $-1$, so
`gfVertexEdge ℤ 3 2 ≠ edgevertexOddLiteralFormula ℤ 1 0`. -/
theorem gfVertexEdge_odd_literal_sign_counterexample :
    PowerSeries.coeff 4 (gfVertexEdge ℤ 3 2) = 1 ∧
    PowerSeries.coeff 4 (edgevertexOddLiteralFormula ℤ 1 0) = -1 ∧
    gfVertexEdge ℤ 3 2 ≠ edgevertexOddLiteralFormula ℤ 1 0 := by
  have h1 : PowerSeries.coeff 4 (gfVertexEdge ℤ 3 2) = 1 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, show (2 : ℕ) = 1 + 0 + 1 from rfl,
      edgevertex_odd ℤ (n := 1) (j := 0) (by omega)]
    exact edgevertex_odd_literal_sign_counterexample.2.1
  have h2 : PowerSeries.coeff 4 (edgevertexOddLiteralFormula ℤ 1 0) = -1 :=
    edgevertex_odd_literal_sign_counterexample.2.2.1
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hc := congrArg (PowerSeries.coeff 4) heq
  rw [h1, h2] at hc; omega

end Papers.arxiv_2307_06786
end
