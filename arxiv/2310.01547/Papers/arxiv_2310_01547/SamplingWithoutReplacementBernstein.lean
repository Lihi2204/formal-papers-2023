module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.SamplingWithoutReplacement

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Card

/-!
# Bardenet–Maillard Bernstein–Serfling Inequality (arXiv:2310.01547, Appendix F)

Proves the Bardenet–Maillard (2015, Corollary 3.6) Bernstein–Serfling maximal concentration
inequality for uniform sampling without replacement (`fact:wor-bernstein`, `newMain.tex:1684–1694`)
under standard Lean axioms, via:
- an elementary finite Bernstein MGF bound;
- a finite reverse supermartingale on `Equiv.Perm (Fin M)` using prefix-swap bijections and
  discrete Ville optional stopping;
- deterministic variance control for the squared-deviation sequence `y_i = (x_i - μ)²` together
  with the half-sample (`n ≥ M / 2`) algebraic combination matching `worBernsteinHalfWidth`.

## Source correspondence

* `fact:wor-bernstein` (`newMain.tex:1684–1694`): `fact_wor_bernstein_upper`,
  `fact_wor_bernstein_lower`, `fact_wor_bernstein_two_sided`, `fact_wor_bernstein_two_sided_half`,
  `fact_wor_bernstein_ci`, `fact_wor_bernstein_ci_half`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 1. Elementary Bernstein MGF and quadratic optimization bounds -/

private lemma factorial_ge_two_mul_three_pow (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ]
    calc 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 2 + 1) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih

private lemma exp_le_one_add_add_sq_div {u r : ℝ} (hu : |u| ≤ r) (hr : r < 3) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - r / 3)) := by
  have hr0 : 0 ≤ r := (abs_nonneg u).trans hu
  have h1r3 : 0 < 1 - r / 3 := by linarith
  have htail : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp u - (1 + u)) := by
    simpa only [show ∑ i ∈ Finset.range 2, u ^ i / (i.factorial : ℝ) = 1 + u by
      simp [Finset.sum_range_succ]] using
        (hasSum_nat_add_iff' (f := fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) 2).mpr
          (congrFun Real.exp_eq_exp_ℝ u ▸ NormedSpace.expSeries_div_hasSum_exp u)
  have hgeom : HasSum (fun k : ℕ ↦ (u ^ 2 / 2) * (r / 3) ^ k) (u ^ 2 / (2 * (1 - r / 3))) :=
    (show u ^ 2 / 2 * (1 - r / 3)⁻¹ = u ^ 2 / (2 * (1 - r / 3)) by field_simp [h1r3.ne']) ▸
      (hasSum_geometric_of_lt_one (by positivity) (by linarith : r / 3 < 1)).mul_left (u ^ 2 / 2)
  have hle : Real.exp u - (1 + u) ≤ u ^ 2 / (2 * (1 - r / 3)) := by
    refine hasSum_le (fun k ↦ ?_) htail hgeom
    have hfp : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfg : (2 : ℝ) * (3 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast factorial_ge_two_mul_three_pow k
    have habs : |u| ^ (k + 2) ≤ u ^ 2 * r ^ k := by
      rw [add_comm, pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu k) (sq_nonneg u)
    calc u ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ |u| ^ (k + 2) / ((k + 2).factorial : ℝ) := by
          rw [← abs_pow]; exact div_le_div_of_nonneg_right (le_abs_self _) hfp.le
      _ ≤ (u ^ 2 * r ^ k) / ((2 : ℝ) * (3 : ℝ) ^ k) :=
          (div_le_div_of_nonneg_right habs hfp.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hfg)
      _ = (u ^ 2 / 2) * (r / 3) ^ k := by rw [div_pow]; ring
  linarith

private lemma finite_bernstein_mgf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {y : ι → ℝ}
    (hsum : ∑ i ∈ s, y i = 0) {c : ℝ} (hbound : ∀ i ∈ s, |y i| ≤ c)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamc : lam * c < 3) :
    (∑ i ∈ s, Real.exp (lam * y i)) / (s.card : ℝ) ≤
      Real.exp ((lam ^ 2 / (2 * (1 - lam * c / 3))) * ((∑ i ∈ s, (y i) ^ 2) / (s.card : ℝ))) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  set ψ := lam ^ 2 / (2 * (1 - lam * c / 3))
  have hpt_i : ∀ i ∈ s, Real.exp (lam * y i) ≤ 1 + lam * y i + ψ * (y i) ^ 2 := fun i hi ↦
    (exp_le_one_add_add_sq_div (u := lam * y i) (by
      rw [abs_mul, abs_of_nonneg hlam0]; exact mul_le_mul_of_nonneg_left (hbound i hi) hlam0)
      hlamc).trans_eq (by dsimp only [ψ]; ring)
  have hpt : ∑ i ∈ s, Real.exp (lam * y i) ≤ (s.card : ℝ) + ψ * ∑ i ∈ s, (y i) ^ 2 := by
    calc ∑ i ∈ s, Real.exp (lam * y i)
        ≤ ∑ i ∈ s, (1 + lam * y i + ψ * (y i) ^ 2) := Finset.sum_le_sum hpt_i
      _ = (s.card : ℝ) + ψ * ∑ i ∈ s, (y i) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum, hsum, mul_zero, add_zero, ← Finset.mul_sum]
  have hdiv : (∑ i ∈ s, Real.exp (lam * y i)) / (s.card : ℝ) ≤
      1 + ψ * ((∑ i ∈ s, (y i) ^ 2) / (s.card : ℝ)) :=
    (div_le_div_of_nonneg_right hpt hcard.le).trans_eq (by field_simp [hcard.ne'])
  linarith [Real.add_one_le_exp (ψ * ((∑ i ∈ s, (y i) ^ 2) / (s.card : ℝ)))]

private lemma bernstein_opt_params {v c L : ℝ} (hv : 0 < v) (hc : 0 < c) (hL : 0 < L) :
    let eps := c * L / 3 + Real.sqrt (2 * v * L + (c * L / 3) ^ 2)
    let lam := eps / (v + c * eps / 3)
    0 ≤ lam ∧ lam * c < 3 ∧ lam * eps - (lam ^ 2 / (2 * (1 - lam * c / 3))) * v = L := by
  intro eps lam
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have hden : 0 < v + c * eps / 3 := by positivity
  have h1m : 1 - lam * c / 3 = v / (v + c * eps / 3) := by
    dsimp only [lam]; field_simp [hden.ne']; ring
  have h1m_pos : 0 < 1 - lam * c / 3 := by rw [h1m]; positivity
  have heps_sq : eps ^ 2 = 2 * L * (v + c * eps / 3) := by
    have : (eps - c * L / 3) ^ 2 = 2 * v * L + (c * L / 3) ^ 2 := by
      dsimp only [eps]; rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    nlinarith
  refine ⟨div_nonneg heps_pos.le hden.le, by linarith, ?_⟩
  rw [h1m]; dsimp only [lam]; field_simp [hden.ne', hv.ne', (div_pos hv hden).ne']; linarith

/-! ### 2. Uniform permutation probability and finite reverse supermartingale -/

private noncomputable def permProb {M : ℕ} (Q : Equiv.Perm (Fin M) → Prop) : ℝ :=
  (({p : Equiv.Perm (Fin M) | Q p}).ncard : ℝ) / (Fintype.card (Equiv.Perm (Fin M)) : ℝ)

private lemma permProb_eq_filter {M : ℕ} (Q : Equiv.Perm (Fin M) → Prop) [DecidablePred Q] :
    permProb Q = (((Finset.univ : Finset (Equiv.Perm (Fin M))).filter Q).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
  rw [permProb, Set.ncard_eq_toFinset_card' {p | Q p}]; congr 3; ext p; simp

private lemma permProb_mono {M : ℕ} {P Q : Equiv.Perm (Fin M) → Prop} (h : ∀ p, P p → Q p) :
    permProb P ≤ permProb Q :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard (fun p hp ↦ h p hp) (Set.toFinite _))) (Nat.cast_nonneg _)

private lemma permProb_or_le {M : ℕ} (P Q : Equiv.Perm (Fin M) → Prop) :
    permProb (fun p ↦ P p ∨ Q p) ≤ permProb P + permProb Q := by
  rw [permProb, permProb, permProb, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Set.ncard_le_ncard (fun _ h ↦ h) (Set.toFinite _)).trans
    (Set.ncard_union_le {p : Equiv.Perm (Fin M) | P p} {p | Q p})

private lemma permProb_eq_zero_of_false {M : ℕ} {Q : Equiv.Perm (Fin M) → Prop}
    (h : ∀ p, ¬ Q p) : permProb Q = 0 := by
  rw [permProb, show ({p : Equiv.Perm (Fin M) | Q p}) = ∅ by ext p; simp [h p],
    Set.ncard_empty, Nat.cast_zero, zero_div]

private lemma measureReal_good_ge_of_permProb_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    (Q : Equiv.Perm (Fin M) → Prop) {δ : ℝ} (hbad : permProb (fun p ↦ ¬ Q p) ≤ δ) :
    P.real {ω | Q (π ω)} ≥ 1 - δ := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [ge_iff_le, show {ω | Q (π ω)} = π ⁻¹' ((Finset.univ.filter Q :
    Finset (Equiv.Perm (Fin M))) : Set (Equiv.Perm (Fin M))) by ext ω; simp,
    hπ.measureReal_preimage_finset]
  have hsum_r : ((Finset.univ.filter Q).card : ℝ) +
      ((Finset.univ.filter (fun p ↦ ¬ Q p)).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin M)))) Q).trans Finset.card_univ
  rw [permProb_eq_filter] at hbad; field_simp [hcard.ne'] at hbad ⊢; linarith

private def finSwap {M : ℕ} (i j : ℕ) (hi : i < M) (hj : j < M) : Equiv.Perm (Fin M) :=
  Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
private noncomputable def permMean {M : ℕ} (a : Fin M → ℝ) (t : ℕ) (p : Equiv.Perm (Fin M)) : ℝ :=
  (∑ i ∈ Finset.range t, if h : i < M then a (p ⟨i, h⟩) else 0) / (t : ℝ)
private noncomputable def permVar {M : ℕ} (a : Fin M → ℝ) (t : ℕ) (p : Equiv.Perm (Fin M)) : ℝ :=
  (∑ i ∈ Finset.range t, ((if h : i < M then a (p ⟨i, h⟩) else 0) - permMean a t p) ^ 2) / (t : ℝ)
private noncomputable def revDev {M : ℕ} (a : Fin M → ℝ) (k : ℕ) (p : Equiv.Perm (Fin M)) : ℝ :=
  permMean a (M - k) p - worPopMean a
private noncomputable def revInc {M : ℕ} (a : Fin M → ℝ) (k : ℕ) (p : Equiv.Perm (Fin M)) : ℝ :=
  revDev a k p - revDev a (k - 1) p
private noncomputable def revCondVar {M : ℕ} (a : Fin M → ℝ) (k : ℕ) (p : Equiv.Perm (Fin M)) : ℝ :=
  permVar a (M - k + 1) p / ((M - k : ℕ) : ℝ) ^ 2
private noncomputable def revCumVar {M : ℕ} (a : Fin M → ℝ) (k : ℕ) (p : Equiv.Perm (Fin M)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, revCondVar a j p

private lemma permMean_eq_sampleMeanPrefix {Ω : Type*} {M : ℕ} (a : Fin M → ℝ)
    (π : Ω → Equiv.Perm (Fin M)) (t : ℕ) (ω : Ω) :
    permMean a t (π ω) = sampleMeanPrefix (worObs a π) t ω := by
  rw [permMean, sampleMeanPrefix_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (worObs_def a π i ω).symm

private lemma permMean_full {M : ℕ} (a : Fin M → ℝ) (p : Equiv.Perm (Fin M)) :
    permMean a M p = worPopMean a := by
  rw [permMean, worPopMean_def]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < M then a (p ⟨i, h⟩) else 0)]
  exact (Finset.sum_congr rfl fun i _ ↦ by simp [i.2]).trans (Equiv.sum_comp p a)

private lemma permMean_mem_Icc {M : ℕ} {a : Fin M → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M) (p : Equiv.Perm (Fin M)) :
    permMean a t p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [permMean]; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  refine ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ by
      simp only [(Finset.mem_range.mp hi).trans_le htM, ↓reduceDIte]; exact (ha _).1) ht_pos.le,
    (div_le_one ht_pos).mpr ((Finset.sum_le_sum fun i hi ↦ by
      simp only [(Finset.mem_range.mp hi).trans_le htM, ↓reduceDIte]; exact (ha _).2).trans_eq
      (by simp))⟩

private lemma revCondVar_nonneg {M : ℕ} (a : Fin M → ℝ) (k : ℕ) (p : Equiv.Perm (Fin M)) :
    0 ≤ revCondVar a k p :=
  div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    (sq_nonneg _)

private lemma revCumVar_succ {M : ℕ} (a : Fin M → ℝ) (k : ℕ) (p : Equiv.Perm (Fin M)) :
    revCumVar a (k + 1) p = revCumVar a k p + revCondVar a (k + 1) p := by
  rw [revCumVar, revCumVar, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
    add_comm]

private lemma revCumVar_mono {M : ℕ} (a : Fin M → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (p : Equiv.Perm (Fin M)) : revCumVar a k₁ p ≤ revCumVar a k₂ p :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans hk⟩)
    (fun j _ _ ↦ revCondVar_nonneg a j p)

private lemma revInc_eq {M : ℕ} (a : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M)
    (p : Equiv.Perm (Fin M)) :
    revInc a k p = (permMean a (M - k + 1) p - a (p ⟨M - k, by omega⟩)) / ((M - k : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [revInc, revDev, revDev, show M - (k - 1) = M - k + 1 by omega, sub_sub_sub_cancel_right,
    permMean, permMean, Finset.sum_range_succ,
    show ((M - k + 1 : ℕ) : ℝ) = ((M - k : ℕ) : ℝ) + 1 by push_cast; ring]
  simp only [show M - k < M by omega, ↓reduceDIte]
  field_simp [hm_pos.ne', (by linarith : ((M - k : ℕ) : ℝ) + 1 ≠ 0)]; ring

private lemma sum_range_comp_finSwap {M t i j : ℕ} (hi : i < t) (hj : j < t) (htM : t ≤ M)
    (f : Fin M → ℝ) (p : Equiv.Perm (Fin M)) :
    ∑ u ∈ Finset.range t, (if h : u < M then
      f ((p * finSwap i j (hi.trans_le htM) (hj.trans_le htM)) ⟨u, h⟩) else 0) =
    ∑ u ∈ Finset.range t, (if h : u < M then f (p ⟨u, h⟩) else 0) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  set τM := finSwap i j (hi.trans_le htM) (hj.trans_le htM)
  set τt : Equiv.Perm (Fin t) := Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
  have hcomm : ∀ u : Fin t,
      τM ⟨u.1, u.2.trans_le htM⟩ = ⟨(τt u).1, (τt u).2.trans_le htM⟩ := fun u ↦ by
    by_cases hui : u.1 = i
    · have : u = ⟨i, hi⟩ := Fin.ext hui; simp [τM, τt, finSwap, this]
    · by_cases huj : u.1 = j
      · have : u = ⟨j, hj⟩ := Fin.ext huj; simp [τM, τt, finSwap, this]
      · dsimp only [τM, τt, finSwap]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hui (congrArg Fin.val h))
            (fun h ↦ huj (congrArg Fin.val h)),
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hui (congrArg Fin.val h))
            (fun h ↦ huj (congrArg Fin.val h))]
  calc ∑ u : Fin t, (if h : (u : ℕ) < M then f ((p * τM) ⟨u, h⟩) else 0)
      = ∑ u : Fin t, f (p ⟨(τt u).1, (τt u).2.trans_le htM⟩) := Finset.sum_congr rfl fun u _ ↦ by
          simp only [u.2.trans_le htM, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply,
            hcomm u]
    _ = ∑ u : Fin t, f (p ⟨u.1, u.2.trans_le htM⟩) :=
        Equiv.sum_comp τt (fun u : Fin t ↦ f (p ⟨u.1, u.2.trans_le htM⟩))
    _ = ∑ u : Fin t, (if h : (u : ℕ) < M then f (p ⟨u, h⟩) else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by simp only [u.2.trans_le htM, ↓reduceDIte]

private lemma permMean_mul_finSwap {M r t i j : ℕ} (hi : i < r) (hj : j < r) (hrt : r ≤ t)
    (htM : t ≤ M) (a : Fin M → ℝ) (p : Equiv.Perm (Fin M)) :
    permMean a t (p * finSwap i j ((hi.trans_le hrt).trans_le htM)
      ((hj.trans_le hrt).trans_le htM)) = permMean a t p := by
  rw [permMean, permMean, sum_range_comp_finSwap (hi.trans_le hrt) (hj.trans_le hrt) htM a p]

private lemma permVar_mul_finSwap {M r t i j : ℕ} (hi : i < r) (hj : j < r) (hrt : r ≤ t)
    (htM : t ≤ M) (a : Fin M → ℝ) (p : Equiv.Perm (Fin M)) :
    permVar a t (p * finSwap i j ((hi.trans_le hrt).trans_le htM)
      ((hj.trans_le hrt).trans_le htM)) = permVar a t p := by
  set τ := finSwap i j ((hi.trans_le hrt).trans_le htM) ((hj.trans_le hrt).trans_le htM)
  rw [permVar, permVar, permMean_mul_finSwap hi hj hrt htM a p]; congr 1
  have hrew : ∀ q : Equiv.Perm (Fin M),
      ∑ u ∈ Finset.range t, ((if h : u < M then a (q ⟨u, h⟩) else 0) - permMean a t p) ^ 2 =
      ∑ u ∈ Finset.range t, if h : u < M then (a (q ⟨u, h⟩) - permMean a t p) ^ 2 else 0 :=
    fun q ↦ Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_range.mp hu).trans_le htM]
  rw [hrew (p * τ), hrew p]
  exact sum_range_comp_finSwap (hi.trans_le hrt) (hj.trans_le hrt) htM
    (fun z ↦ (a z - permMean a t p) ^ 2) p

private lemma rev_mul_finSwap {M k j l : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) (hl : l < M - k + 1)
    (a : Fin M → ℝ) (p : Equiv.Perm (Fin M)) :
    (j < k → revDev a j (p * finSwap l (M - k) (by omega) (by omega)) = revDev a j p) ∧
    (1 ≤ j → j ≤ k →
      revCondVar a j (p * finSwap l (M - k) (by omega) (by omega)) = revCondVar a j p) ∧
    (j ≤ k → revCumVar a j (p * finSwap l (M - k) (by omega) (by omega)) = revCumVar a j p) := by
  have hcv : ∀ i, 1 ≤ i → i ≤ k →
      revCondVar a i (p * finSwap l (M - k) (by omega) (by omega)) = revCondVar a i p :=
    fun i _ _ ↦ by
      rw [revCondVar, revCondVar,
        permVar_mul_finSwap (r := M - k + 1) hl (by omega) (by omega) (by omega) a p]
  exact ⟨fun _ ↦ by
      rw [revDev, revDev,
        permMean_mul_finSwap (r := M - k + 1) hl (by omega) (by omega) (Nat.sub_le M j) a p],
    hcv j, fun hjk ↦ Finset.sum_congr rfl fun i hi ↦
      hcv i (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hjk)⟩

private lemma sum_mul_exp_revInc_le {M n k : ℕ} (hn1 : 1 ≤ n) (hnM : n < M)
    (hk1 : 1 ≤ k) (hkMn : k ≤ M - n) {a : Fin M → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamc : lam * (1 / (n : ℝ)) < 3)
    {F : Equiv.Perm (Fin M) → ℝ} (hF_nn : ∀ p, 0 ≤ F p)
    (hF_inv : ∀ p (l : ℕ) (hl : l < M - k + 1),
      F (p * finSwap l (M - k) (by omega) (by omega)) = F p) :
    ∑ p : Equiv.Perm (Fin M), F p * Real.exp (lam * revInc a k p) ≤
      ∑ p : Equiv.Perm (Fin M),
        F p * Real.exp ((lam ^ 2 / (2 * (1 - lam * (1 / (n : ℝ)) / 3))) * revCondVar a k p) := by
  set r := M - k + 1; set ψ := lam ^ 2 / (2 * (1 - lam * (1 / (n : ℝ)) / 3))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let y : Equiv.Perm (Fin M) → ℕ → ℝ := fun p l ↦
    (permMean a r p - (if h : l < M then a (p ⟨l, h⟩) else 0)) / ((M - k : ℕ) : ℝ)
  have havg : (r : ℝ) * ∑ p : Equiv.Perm (Fin M), F p * Real.exp (lam * revInc a k p) =
      ∑ p : Equiv.Perm (Fin M), F p * ∑ l ∈ Finset.range r, Real.exp (lam * y p l) := by
    calc (r : ℝ) * ∑ p : Equiv.Perm (Fin M), F p * Real.exp (lam * revInc a k p)
        = ∑ _l ∈ Finset.range r, ∑ p : Equiv.Perm (Fin M), F p * Real.exp (lam * revInc a k p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ l ∈ Finset.range r, ∑ p : Equiv.Perm (Fin M), F p * Real.exp (lam * y p l) :=
          Finset.sum_congr rfl fun l hl ↦ by
            have hlr : l < r := Finset.mem_range.mp hl; have hlM : l < M := by omega
            set τ := finSwap l (M - k) hlM (by omega)
            rw [← Equiv.sum_comp (Equiv.mulRight τ)]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hFp : F (p * τ) = F p := hF_inv p l hlr
            have hinc : revInc a k (p * τ) = y p l := by
              rw [revInc_eq a hk1 (by omega) (p * τ),
                permMean_mul_finSwap (r := r) hlr (by omega) le_rfl (by omega) a p]
              simp [y, τ, finSwap, hlM]
            simp only [Equiv.coe_mulRight, hFp, hinc]
      _ = ∑ p : Equiv.Perm (Fin M), F p * ∑ l ∈ Finset.range r, Real.exp (lam * y p l) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  refine le_of_mul_le_mul_left ?_ hr_pos; rw [havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hmgf := finite_bernstein_mgf (Finset.range r) (Finset.nonempty_range_iff.mpr (by omega))
    (y := y p) (c := 1 / (n : ℝ)) (by
      dsimp only [y]; rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, permMean, mul_div_cancel₀ _ hr_pos.ne', sub_self,
        zero_div]) (fun l hl ↦ by
      have hlM : l < M := (Finset.mem_range.mp hl).trans_le (by omega)
      simp only [y, hlM, ↓reduceDIte, abs_div, abs_of_pos hm_pos]
      have hm := permMean_mem_Icc ha (t := r) (by omega) (by omega) p; have ha' := ha (p ⟨l, hlM⟩)
      exact (div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hm.1, ha'.2], by linarith [hm.2, ha'.1]⟩) hm_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr (by omega))))
    hlam0 hlamc
  have hvar : (∑ l ∈ Finset.range r, (y p l) ^ 2) / (r : ℝ) = revCondVar a k p := by
    rw [revCondVar, permVar, Finset.sum_congr rfl fun _ _ ↦ (by dsimp only [y]; ring :
      (y p _) ^ 2 = ((if h : _ < M then a (p ⟨_, h⟩) else 0) - permMean a r p) ^ 2 /
        ((M - k : ℕ) : ℝ) ^ 2), ← Finset.sum_div]; ring
  rw [Finset.card_range, hvar] at hmgf
  exact (mul_le_mul_of_nonneg_left (((div_le_iff₀ hr_pos).mp hmgf).trans_eq (mul_comm _ _))
    (hF_nn p)).trans_eq (by ring)

private noncomputable def stoppedExp {M : ℕ} (a : Fin M → ℝ) (lam ψ L : ℝ) :
    ℕ → Equiv.Perm (Fin M) → ℝ
  | 0, _ => 1
  | k + 1, p => by
      classical
      exact if ∃ j ≤ k, Real.exp L ≤ Real.exp (lam * revDev a j p - ψ * revCumVar a j p) then
        stoppedExp a lam ψ L k p
      else Real.exp (lam * revDev a (k + 1) p - ψ * revCumVar a (k + 1) p)

private lemma stoppedExp_props {M : ℕ} (a : Fin M → ℝ) (lam ψ L : ℝ) (k : ℕ)
    (p : Equiv.Perm (Fin M)) :
    0 ≤ stoppedExp a lam ψ L k p ∧
    ((¬ ∃ j < k, Real.exp L ≤ Real.exp (lam * revDev a j p - ψ * revCumVar a j p)) →
      stoppedExp a lam ψ L k p = Real.exp (lam * revDev a k p - ψ * revCumVar a k p)) ∧
    ((∃ j ≤ k, Real.exp L ≤ Real.exp (lam * revDev a j p - ψ * revCumVar a j p)) →
      Real.exp L ≤ stoppedExp a lam ψ L k p) := by
  induction k with
  | zero =>
    refine ⟨zero_le_one, fun _ ↦ by simp [stoppedExp, revDev, permMean_full, revCumVar],
      fun ⟨j, hj0, hj⟩ ↦ by
        obtain rfl := Nat.eq_zero_of_le_zero hj0
        simpa [stoppedExp, revDev, permMean_full, revCumVar] using hj⟩
  | succ k ih =>
    refine ⟨by rw [stoppedExp]; split_ifs <;> [exact ih.1; exact (Real.exp_pos _).le],
      fun h ↦ by rw [stoppedExp]; split_ifs with hhit
                 · obtain ⟨j, hjk, hj⟩ := hhit; exact (h ⟨j, Nat.lt_succ_of_le hjk, hj⟩).elim
                 · rfl,
      fun ⟨j, hjk, hj⟩ ↦ by rw [stoppedExp]; split_ifs with hhit
                            · exact ih.2.2 hhit
                            · rcases eq_or_lt_of_le hjk with rfl | hlt
                              · exact hj
                              · exact (hhit ⟨j, Nat.le_of_lt_succ hlt, hj⟩).elim⟩

private lemma permProb_exists_revDev_le {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {a : Fin M → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlamc : lam * (1 / (n : ℝ)) < 3) (L : ℝ) :
    let ψ := lam ^ 2 / (2 * (1 - lam * (1 / (n : ℝ)) / 3))
    permProb (fun p ↦ ∃ k ≤ M - n, L ≤ lam * revDev a k p - ψ * revCumVar a k p) ≤
      Real.exp (-L) := by
  classical
  intro ψ
  let hit : ℕ → Equiv.Perm (Fin M) → Prop :=
    fun k p ↦ ∃ j ≤ k, Real.exp L ≤ Real.exp (lam * revDev a j p - ψ * revCumVar a j p)
  have hsum_le : ∀ k : ℕ, k ≤ M - n →
      ∑ p : Equiv.Perm (Fin M), stoppedExp a lam ψ L k p ≤
        (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
    intro k; induction k with
    | zero => intro _; simp [stoppedExp]
    | succ k ih =>
      intro hk; have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      let F : Equiv.Perm (Fin M) → ℝ := fun p ↦ if hit k p then 0 else
        Real.exp (lam * revDev a k p - ψ * revCumVar a k p) * Real.exp (-ψ * revCondVar a (k + 1) p)
      have hF_le := sum_mul_exp_revInc_le hn1 (by omega) hk1 hk ha hlam0 hlamc (F := F)
        (fun p ↦ by dsimp only [F]; split_ifs <;> positivity) (fun p l hl ↦ by
          have hkM : k + 1 < M := by omega
          have hcond : hit k (p * finSwap l (M - (k + 1)) (by omega) (by omega)) ↔ hit k p :=
            exists_congr fun j ↦ and_congr_right fun hjk ↦ by
              have hsw := rev_mul_finSwap (j := j) hk1 hkM hl a p
              rw [hsw.1 (Nat.lt_succ_of_le hjk), hsw.2.2 (hjk.trans (Nat.le_succ k))]
          dsimp only [F]; by_cases hhit : hit k p
          · simp only [hhit, hcond.mpr hhit, ↓reduceIte]
          · have hswk := rev_mul_finSwap (j := k) hk1 hkM hl a p
            have hsw1 := rev_mul_finSwap (j := k + 1) hk1 hkM hl a p
            simp only [hhit, mt hcond.mp hhit, ↓reduceIte, hswk.1 (Nat.lt_succ_self k),
              hswk.2.2 (Nat.le_succ k), hsw1.2.1 hk1 le_rfl])
      have hrhs_eq : ∑ p : Equiv.Perm (Fin M), F p * Real.exp (ψ * revCondVar a (k + 1) p) =
          ∑ p : Equiv.Perm (Fin M), (if hit k p then 0 else stoppedExp a lam ψ L k p) :=
        Finset.sum_congr rfl fun p _ ↦ by
          dsimp only [F]; split_ifs with hhit
          · ring
          · rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
            exact ((stoppedExp_props a lam ψ L k p).2.1
              fun ⟨j, hjk, hj⟩ ↦ hhit ⟨j, hjk.le, hj⟩).symm
      calc ∑ p : Equiv.Perm (Fin M), stoppedExp a lam ψ L (k + 1) p
          = (∑ p : Equiv.Perm (Fin M), if hit k p then stoppedExp a lam ψ L k p else 0) +
            ∑ p : Equiv.Perm (Fin M), F p * Real.exp (lam * revInc a (k + 1) p) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by
              rw [stoppedExp]; dsimp only [F, hit]; split_ifs
              · ring
              · rw [zero_add, ← Real.exp_add, ← Real.exp_add]; congr 1
                rw [revInc, Nat.add_sub_cancel, revCumVar_succ]; ring
        _ ≤ (∑ p : Equiv.Perm (Fin M), if hit k p then stoppedExp a lam ψ L k p else 0) +
            ∑ p : Equiv.Perm (Fin M), (if hit k p then 0 else stoppedExp a lam ψ L k p) :=
            add_le_add le_rfl (hF_le.trans_eq hrhs_eq)
        _ = ∑ p : Equiv.Perm (Fin M), stoppedExp a lam ψ L k p := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ ≤ (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := ih (Nat.le_of_succ_le hk)
  rw [permProb_eq_filter]
  set S := (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
    (fun p ↦ ∃ k ≤ M - n, L ≤ lam * revDev a k p - ψ * revCumVar a k p)
  have hmarkov : Real.exp L * (S.card : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin M)) : ℝ) :=
    calc Real.exp L * (S.card : ℝ) = ∑ _p ∈ S, Real.exp L := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S, stoppedExp a lam ψ L (M - n) p := Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨k, hk, hle⟩ := (Finset.mem_filter.mp hp).2
          exact (stoppedExp_props a lam ψ L (M - n) p).2.2 ⟨k, hk, Real.exp_le_exp.mpr hle⟩
      _ ≤ ∑ p ∈ Finset.univ, stoppedExp a lam ψ L (M - n) p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun p _ _ ↦ (stoppedExp_props a lam ψ L (M - n) p).1)
      _ ≤ (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := hsum_le (M - n) le_rfl
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos L)).mpr hmarkov

private lemma revDev_eq_zero_of_revCumVar_le_zero {M : ℕ} (a : Fin M → ℝ) {k : ℕ} (hkM : k < M)
    (p : Equiv.Perm (Fin M)) (hV : revCumVar a k p ≤ 0) : revDev a k p = 0 := by
  induction k with
  | zero => rw [revDev, Nat.sub_zero, permMean_full, sub_self]
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hkM) ((revCumVar_mono a (Nat.le_succ k) p).trans hV)
    have hv0 : revCondVar a (k + 1) p = 0 := by
      have : 0 ≤ revCumVar a k p := Finset.sum_nonneg fun j _ ↦ revCondVar_nonneg a j p
      have := revCondVar_nonneg a (k + 1) p; rw [revCumVar_succ] at hV; linarith
    rw [revCondVar] at hv0
    have hpv0 := (div_eq_zero_iff.mp hv0).resolve_right
      (pow_ne_zero 2 (Nat.cast_pos.mpr (by omega)).ne')
    rw [permVar] at hpv0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((div_eq_zero_iff.mp hpv0).resolve_right (Nat.cast_pos.mpr (by omega)).ne')
      (M - (k + 1)) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    simp only [show M - (k + 1) < M by omega, ↓reduceDIte, sq_eq_zero_iff, sub_eq_zero] at hterm
    have hinc : revInc a (k + 1) p = 0 := by
      rw [revInc_eq a (Nat.succ_le_succ (Nat.zero_le k)) hkM p, hterm, sub_self, zero_div]
    rw [revInc, Nat.add_sub_cancel, hprev, sub_zero] at hinc; exact hinc

private lemma permProb_bernstein_max_le {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {a : Fin M → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {v L : ℝ} (hv : 0 ≤ v) (hL : 0 < L) :
    let eps := L / (3 * (n : ℝ)) + Real.sqrt (2 * v * L + (L / (3 * (n : ℝ))) ^ 2)
    permProb (fun p ↦ ∃ k ≤ M - n, eps ≤ revDev a k p ∧ revCumVar a k p ≤ v) ≤ Real.exp (-L) := by
  intro eps; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rcases hv.eq_or_lt with rfl | hv_pos
  · rw [permProb_eq_zero_of_false]; · exact (Real.exp_pos _).le
    rintro p ⟨k, hk, hdev, hV⟩
    have := revDev_eq_zero_of_revCumVar_le_zero a (by omega) p hV
    linarith [show 0 < eps by dsimp only [eps]; positivity]
  · obtain ⟨hlam0, hlamc, hopt⟩ := bernstein_opt_params hv_pos (by positivity : (0 : ℝ) < 1 / n) hL
    set eps' := (1 / (n : ℝ)) * L / 3 + Real.sqrt (2 * v * L + ((1 / (n : ℝ)) * L / 3) ^ 2)
    have heps_eq : eps' = eps := by
      dsimp only [eps', eps]; rw [show (1 / (n : ℝ)) * L / 3 = L / (3 * (n : ℝ)) by ring]
    set lam := eps' / (v + (1 / (n : ℝ)) * eps' / 3)
    set ψ := lam ^ 2 / (2 * (1 - lam * (1 / (n : ℝ)) / 3))
    have hψ_nn : 0 ≤ ψ := by
      have : 0 < 1 - lam * (1 / (n : ℝ)) / 3 := by linarith
      dsimp only [ψ]; positivity
    refine (permProb_mono fun p ⟨k, hk, hdev, hV⟩ ↦ ⟨k, hk, ?_⟩).trans
      (permProb_exists_revDev_le hn1 hnM ha hlam0 hlamc L)
    linarith [mul_le_mul_of_nonneg_left (heps_eq ▸ hdev) hlam0,
      mul_le_mul_of_nonneg_left hV hψ_nn, hopt]

/-! ### 3. Variance bounds and Bardenet–Maillard algebraic combination -/

private lemma sum_inv_mul_succ_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
      push_cast; field_simp [hb_pos.ne', (by positivity : (b : ℝ) + 1 ≠ 0)]; ring

private lemma sum_inv_sq_Ico_le {n M : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    ∑ m ∈ Finset.Ico n M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  calc ∑ m ∈ Finset.Ico n M, (1 : ℝ) / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Ico n M, (1 + 1 / (n : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hnm : (n : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_Ico.mp hm).1
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
          rw [show (1 : ℝ) / (m : ℝ) ^ 2 = (1 + 1 / (m : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) by
            field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]]
          exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    _ = (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) / n := by
        rw [← Finset.mul_sum, sum_inv_mul_succ_Ico hn1 hnM]; field_simp [hn_pos.ne', hM_pos.ne']

private lemma sum_inv_sq_mul_succ_Ico_le {m₀ M : ℕ} (hm0 : 1 ≤ m₀) (hm0M : m₀ ≤ M) :
    ∑ m ∈ Finset.Ico m₀ M, (1 : ℝ) / ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) ≤
      (1 / (m₀ : ℝ)) * (1 / (m₀ : ℝ) - 1 / (M : ℝ)) := by
  have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm0
  calc ∑ m ∈ Finset.Ico m₀ M, (1 : ℝ) / ((m : ℝ) ^ 2 * ((m : ℝ) + 1))
      ≤ ∑ m ∈ Finset.Ico m₀ M, (1 / (m₀ : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hm).1; omega)
          rw [show (1 : ℝ) / ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) =
              (1 / (m : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) by
            field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one hm0_pos
            (Nat.cast_le.mpr (Finset.mem_Ico.mp hm).1)) (by positivity)
    _ = (1 / (m₀ : ℝ)) * (1 / (m₀ : ℝ) - 1 / (M : ℝ)) := by
        rw [← Finset.mul_sum, sum_inv_mul_succ_Ico hm0 hm0M]

private lemma permVar_le_sq_dev {M : ℕ} (a : Fin M → ℝ) {t : ℕ} (ht1 : 1 ≤ t)
    (p : Equiv.Perm (Fin M)) (c : ℝ) :
    permVar a t p ≤
      (∑ i ∈ Finset.range t, ((if h : i < M then a (p ⟨i, h⟩) else 0) - c) ^ 2) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  rw [permVar]; refine div_le_div_of_nonneg_right ?_ ht_pos.le
  set m := permMean a t p
  have hsum_z : ∑ i ∈ Finset.range t, (if h : i < M then a (p ⟨i, h⟩) else 0) = (t : ℝ) * m := by
    rw [show m = (∑ i ∈ Finset.range t, if h : i < M then a (p ⟨i, h⟩) else 0) / (t : ℝ) from rfl,
      mul_div_cancel₀ _ ht_pos.ne']
  have hexp : ∑ i ∈ Finset.range t, ((if h : i < M then a (p ⟨i, h⟩) else 0) - c) ^ 2 =
      (∑ i ∈ Finset.range t, ((if h : i < M then a (p ⟨i, h⟩) else 0) - m) ^ 2) +
        (t : ℝ) * (m - c) ^ 2 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ (by ring :
          ((if h : _ < M then a (p ⟨_, h⟩) else 0) - c) ^ 2 =
          ((if h : _ < M then a (p ⟨_, h⟩) else 0) - m) ^ 2 +
            2 * (m - c) * ((if h : _ < M then a (p ⟨_, h⟩) else 0) - m) + (m - c) ^ 2),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hsum_z, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_self, mul_zero, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith [sq_nonneg (m - c)]

private noncomputable def sqDev {M : ℕ} (x : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ (x i - worPopMean x) ^ 2

private lemma sqDev_mem_Icc {M : ℕ} (hM : 1 ≤ M) {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : Fin M) : sqDev x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hμ := worPopMean_mem_Icc hM hx; have hxi := hx i
  rw [sqDev]; exact ⟨sq_nonneg _, by nlinarith [hμ.1, hμ.2, hxi.1, hxi.2]⟩

private lemma permVar_sqDev_le {M : ℕ} (hM : 1 ≤ M) {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M)
    (p : Equiv.Perm (Fin M)) : permVar (sqDev x) t p ≤ (M : ℝ) * worPopVar x / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfull : ∑ i ∈ Finset.range M, (if h : i < M then sqDev x (p ⟨i, h⟩) else 0) =
      (M : ℝ) * worPopVar x := by
    have h : permMean (sqDev x) M p = worPopVar x :=
      (permMean_full (sqDev x) p).trans (by rw [worPopMean_def, worPopVar_def]; rfl)
    rw [permMean] at h; rw [← h, mul_div_cancel₀ _ hM_pos.ne']
  calc permVar (sqDev x) t p
      ≤ (∑ i ∈ Finset.range t, ((if h : i < M then sqDev x (p ⟨i, h⟩) else 0) - 0) ^ 2) /
          (t : ℝ) := permVar_le_sq_dev (sqDev x) ht1 p 0
    _ ≤ (∑ i ∈ Finset.range t, (if h : i < M then sqDev x (p ⟨i, h⟩) else 0)) / (t : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ by
          have hiM : i < M := (Finset.mem_range.mp hi).trans_le htM
          simp only [hiM, ↓reduceDIte, sub_zero]
          have hy := sqDev_mem_Icc hM hx (p ⟨i, hiM⟩); nlinarith [hy.1, hy.2]) ht_pos.le
    _ ≤ (M : ℝ) * worPopVar x / (t : ℝ) := by
        rw [← hfull]; exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htM) fun i hi _ ↦ by
            simp only [Finset.mem_range.mp hi, ↓reduceDIte]; exact (sqDev_mem_Icc hM hx _).1)
          ht_pos.le

private lemma revCumVar_eq_sum_Ico {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    (a : Fin M → ℝ) (p : Equiv.Perm (Fin M)) :
    revCumVar a (M - n) p = ∑ m ∈ Finset.Ico n M, permVar a (m + 1) p / (m : ℝ) ^ 2 := by
  rw [revCumVar]
  refine Finset.sum_bij (fun j _ ↦ M - j)
    (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun m hm ↦ ⟨M - m, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega,
      by simp only [Finset.mem_Ico] at hm; omega⟩) (fun _ _ ↦ rfl)

private lemma revCumVar_sqDev_le {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n < M) {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : k ≤ M - (n + 1))
    (p : Equiv.Perm (Fin M)) :
    revCumVar (sqDev x) k p ≤ (worPopVar x / ((n : ℝ) + 1)) * ((M : ℝ) / ((n : ℝ) + 1) - 1) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  calc revCumVar (sqDev x) k p
      ≤ ∑ m ∈ Finset.Ico (n + 1) M, permVar (sqDev x) (m + 1) p / (m : ℝ) ^ 2 :=
        (revCumVar_mono (sqDev x) hk p).trans_eq (revCumVar_eq_sum_Ico (by omega) hnM (sqDev x) p)
    _ ≤ ∑ m ∈ Finset.Ico (n + 1) M,
          ((M : ℝ) * worPopVar x) * (1 / ((m : ℝ) ^ 2 * ((m : ℝ) + 1))) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hmI := Finset.mem_Ico.mp hm
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          refine (div_le_div_of_nonneg_right
            (permVar_sqDev_le (by omega) hx (t := m + 1) (by omega) hmI.2 p)
            (sq_nonneg _)).trans_eq ?_
          push_cast; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
    _ ≤ ((M : ℝ) * worPopVar x) *
          ((1 / ((n + 1 : ℕ) : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / (M : ℝ))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_mul_succ_Ico_le (by omega) hnM)
          (mul_nonneg hM_pos.le (worPopVar_nonneg x))
    _ = (worPopVar x / ((n : ℝ) + 1)) * ((M : ℝ) / ((n : ℝ) + 1) - 1) := by
        push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), hM_pos.ne']

private noncomputable def worBernsteinHalfWidthLog (M n : ℕ) (σ L : ℝ) : ℝ :=
  σ * Real.sqrt (2 * (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) * L / n) +
    (4 / 3 + Real.sqrt (((M : ℝ) / (n + 1) - 1) * (1 - (n : ℝ) / M))) * (L / n)
private noncomputable def bmS (M n : ℕ) : ℝ := (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) / n
private noncomputable def bmVY (M n : ℕ) (v : ℝ) : ℝ :=
  (v / ((n : ℝ) + 1)) * ((M : ℝ) / ((n : ℝ) + 1) - 1)
private noncomputable def bmEpsY (M n : ℕ) (v L : ℝ) : ℝ :=
  L / (3 * ((n : ℝ) + 1)) + Real.sqrt (2 * bmVY M n v * L + (L / (3 * ((n : ℝ) + 1))) ^ 2)
private noncomputable def bmVX (M n : ℕ) (v L : ℝ) : ℝ := bmS M n * (v + bmEpsY M n v L)
private noncomputable def bmEpsX (M n : ℕ) (v L : ℝ) : ℝ :=
  L / (3 * (n : ℝ)) + Real.sqrt (2 * bmVX M n v L * L + (L / (3 * (n : ℝ))) ^ 2)

private lemma bernstein_epsX_le_halfWidthLog {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n < M)
    (hM2n : M ≤ 2 * n) {v L : ℝ} (hv : 0 ≤ v) (hL : 0 < L) :
    bmEpsX M n v L ≤ worBernsteinHalfWidthLog M n (Real.sqrt v) L := by
  set σ := Real.sqrt v; set S := bmS M n; set VY := bmVY M n v
  set epsY := bmEpsY M n v L; set vX := bmVX M n v L
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1nm_pos : 0 < 1 - (n : ℝ) / M := by rw [sub_pos, div_lt_one hM_pos]; exact_mod_cast hnM
  have h1nm_le : 1 - (n : ℝ) / M ≤ 1 / 2 := by
    have : (1 : ℝ) / 2 ≤ (n : ℝ) / M :=
      (div_le_div_iff₀ two_pos hM_pos).mpr (by exact_mod_cast (by omega : 1 * M ≤ n * 2))
    linarith
  have hMn1_nn : 0 ≤ (M : ℝ) / ((n : ℝ) + 1) - 1 := by
    rw [sub_nonneg, one_le_div hn1_pos]; exact_mod_cast hnM
  have hS_pos : 0 < S := by rw [show S = bmS M n from rfl, bmS]; positivity
  have hS_div : S / ((n : ℝ) + 1) = (1 - (n : ℝ) / M) / (n : ℝ) ^ 2 := by
    rw [show S = bmS M n from rfl, bmS]; field_simp [hn_pos.ne', hM_pos.ne', hn1_pos.ne']
  have hVY_nn : 0 ≤ VY := by rw [show VY = bmVY M n v from rfl, bmVY]; positivity
  have hepsY_le : epsY ≤ Real.sqrt (2 * VY * L) + 2 * L / (3 * ((n : ℝ) + 1)) := by
    have hsq : Real.sqrt (2 * VY * L + (L / (3 * ((n : ℝ) + 1))) ^ 2) ≤
        Real.sqrt (2 * VY * L) + L / (3 * ((n : ℝ) + 1)) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (by positivity)]
      nlinarith [Real.sqrt_nonneg (2 * VY * L),
        show (0 : ℝ) ≤ L / (3 * ((n : ℝ) + 1)) by positivity]
    calc epsY = L / (3 * ((n : ℝ) + 1)) +
          Real.sqrt (2 * VY * L + (L / (3 * ((n : ℝ) + 1))) ^ 2) := rfl
      _ ≤ L / (3 * ((n : ℝ) + 1)) +
          (Real.sqrt (2 * VY * L) + L / (3 * ((n : ℝ) + 1))) := by linarith
      _ = Real.sqrt (2 * VY * L) + 2 * L / (3 * ((n : ℝ) + 1)) := by ring
  set K := Real.sqrt (((M : ℝ) / ((n : ℝ) + 1) - 1) * (1 - (n : ℝ) / M))
  have hcross : 2 * S * L * Real.sqrt (2 * VY * L) =
      2 * (σ * Real.sqrt (2 * S * L)) * (K * (L / n)) := by
    have h1 : 2 * L * Real.sqrt (S * (2 * S * VY * L)) = 2 * S * L * Real.sqrt (2 * VY * L) := by
      rw [show S * (2 * S * VY * L) = S ^ 2 * (2 * VY * L) by ring,
        Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS_pos.le]; ring
    have h2 : S * (2 * S * VY * L) = (σ * Real.sqrt (2 * S * L) * (K / n)) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, hσ_sq, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (mul_nonneg hMn1_nn h1nm_pos.le),
        show S * (2 * S * VY * L) =
          2 * S * L * v * (S / ((n : ℝ) + 1)) * ((M : ℝ) / ((n : ℝ) + 1) - 1) by
          rw [show VY = bmVY M n v from rfl, bmVY]; ring, hS_div]; ring
    rw [← h1, h2, Real.sqrt_sq (by positivity)]; ring
  have hsqrt_le : Real.sqrt (2 * vX * L + (L / (3 * (n : ℝ))) ^ 2) ≤
      σ * Real.sqrt (2 * S * L) + (1 + K) * (L / n) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hrem : 2 * S * L * (2 * L / (3 * ((n : ℝ) + 1))) + (L / (3 * (n : ℝ))) ^ 2 ≤
        (L / n) ^ 2 := by
      rw [show 2 * S * L * (2 * L / (3 * ((n : ℝ) + 1))) + (L / (3 * (n : ℝ))) ^ 2 =
          ((4 / 3) * (1 - (n : ℝ) / M) + 1 / 9) * (L / n) ^ 2 by
        rw [show 2 * S * L * (2 * L / (3 * ((n : ℝ) + 1))) =
          (4 / 3) * (S / ((n : ℝ) + 1)) * L ^ 2 by field_simp [hn1_pos.ne']; ring, hS_div]; ring]
      nlinarith [sq_nonneg (L / (n : ℝ)), h1nm_le]
    have hbound1 : 2 * vX * L + (L / (3 * (n : ℝ))) ^ 2 ≤
        2 * S * v * L + 2 * S * L * Real.sqrt (2 * VY * L) + (L / n) ^ 2 := by
      rw [show vX = S * (v + epsY) from rfl]
      nlinarith [mul_le_mul_of_nonneg_left hepsY_le (by positivity : 0 ≤ 2 * S * L)]
    rw [add_sq, mul_pow, hσ_sq, Real.sq_sqrt (by positivity)]
    nlinarith [hcross, show (0 : ℝ) ≤ 2 * (σ * Real.sqrt (2 * S * L)) * (L / n) +
        (K ^ 2 + 2 * K) * (L / n) ^ 2 by positivity]
  rw [bmEpsX, worBernsteinHalfWidthLog,
    show 2 * (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) * L / n = 2 * S * L by
      rw [show S = bmS M n from rfl, bmS]; ring]
  linarith [show L / (3 * (n : ℝ)) + (1 + K) * (L / n) = (4 / 3 + K) * (L / n) by ring]

/-! ### 4. Main Bardenet–Maillard Bernstein–Serfling theorems (`fact:wor-bernstein`) -/

private lemma reflect_pop_props {M : ℕ} (hM : 1 ≤ M) (x : Fin M → ℝ) :
    let x' : Fin M → ℝ := fun i ↦ 1 - x i
    worPopMean x' = 1 - worPopMean x ∧ worPopVar x' = worPopVar x ∧
    sqDev x' = sqDev x ∧ (∀ t, 1 ≤ t → t ≤ M → ∀ p, permMean x' t p = 1 - permMean x t p) := by
  intro x'
  have hμ' : worPopMean x' = 1 - worPopMean x := by
    rw [worPopMean_def, worPopMean_def, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  refine ⟨hμ', ?_, funext fun i ↦ by simp only [sqDev, hμ', x']; ring, fun t ht1 htM p ↦ ?_⟩
  · rw [worPopVar_def, worPopVar_def, hμ']; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x']; ring
  · rw [permMean, permMean, Finset.sum_congr rfl fun i hi ↦ show (if h : i < M then
          x' (p ⟨i, h⟩) else 0) = 1 - (if h : i < M then x (p ⟨i, h⟩) else 0) by
            simp [(Finset.mem_range.mp hi).trans_le htM, x'],
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_div,
      div_self (Nat.cast_pos.mpr ht1).ne']

private def bmEY {M : ℕ} (n : ℕ) (x : Fin M → ℝ) (L : ℝ) (p : Equiv.Perm (Fin M)) : Prop :=
  ∃ k ≤ M - (n + 1), bmEpsY M n (worPopVar x) L ≤ revDev (sqDev x) k p ∧
    revCumVar (sqDev x) k p ≤ bmVY M n (worPopVar x)

private def bmEX {M : ℕ} (n : ℕ) (v : ℝ) (a : Fin M → ℝ) (L : ℝ) (p : Equiv.Perm (Fin M)) : Prop :=
  ∃ k ≤ M - n, bmEpsX M n v L ≤ revDev a k p ∧ revCumVar a k p ≤ bmVX M n v L

private lemma bm_exceed_imp_EY_or_EX {M n t : ℕ} (hn1 : 1 ≤ n) (hnM : n < M) (hM2n : M ≤ 2 * n)
    (hnt : n ≤ t) (htM : t ≤ M) {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {L : ℝ} (hL : 0 < L) (p : Equiv.Perm (Fin M))
    (hlt : worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x)) L <
      permMean x t p - worPopMean x) :
    bmEY n x L p ∨ bmEX n (worPopVar x) x L p := by
  by_cases hEY : bmEY n x L p
  · exact Or.inl hEY
  · right
    have heps := bernstein_epsX_le_halfWidthLog hn1 hnM hM2n (worPopVar_nonneg x) hL
    have hV : ∀ m ∈ Finset.Ico n M,
        permVar x (m + 1) p ≤ worPopVar x + bmEpsY M n (worPopVar x) L := fun m hm ↦ by
      have hmI := Finset.mem_Ico.mp hm
      have hle1 : permVar x (m + 1) p ≤ permMean (sqDev x) (m + 1) p :=
        (permVar_le_sq_dev x (by omega) p (worPopMean x)).trans_eq (by
          rw [permMean]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp [(Finset.mem_range.mp hi).trans_le hmI.2, sqDev])
      have hlt' : revDev (sqDev x) (M - (m + 1)) p < bmEpsY M n (worPopVar x) L :=
        lt_of_not_ge fun hge ↦
          hEY ⟨M - (m + 1), by omega, hge, revCumVar_sqDev_le hn1 hnM hx (by omega) p⟩
      rw [revDev, show M - (M - (m + 1)) = m + 1 by omega,
        show worPopMean (sqDev x) = worPopVar x by rw [worPopMean_def, worPopVar_def]; rfl] at hlt'
      linarith
    refine ⟨M - t, by omega, by rw [revDev, show M - (M - t) = t by omega]; linarith, ?_⟩
    calc revCumVar x (M - t) p
        ≤ ∑ m ∈ Finset.Ico n M, permVar x (m + 1) p / (m : ℝ) ^ 2 :=
          (revCumVar_mono x (by omega) p).trans_eq (revCumVar_eq_sum_Ico hn1 hnM.le x p)
      _ ≤ ∑ m ∈ Finset.Ico n M, (worPopVar x + bmEpsY M n (worPopVar x) L) * (1 / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun m hm ↦ by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (hV m hm) (sq_nonneg _)
      _ ≤ bmVX M n (worPopVar x) L := by
          rw [← Finset.mul_sum, bmVX, mul_comm]
          exact mul_le_mul_of_nonneg_right (sum_inv_sq_Ico_le hn1 hnM.le)
            (add_nonneg (worPopVar_nonneg x)
              (show 0 ≤ bmEpsY M n (worPopVar x) L by rw [bmEpsY]; positivity))

private lemma bm_var_event_prob_le {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n < M)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 0 < L) :
    permProb (bmEY n x L) ≤ Real.exp (-L) ∧ 0 ≤ bmVX M n (worPopVar x) L := by
  have hVY_nn : 0 ≤ bmVY M n (worPopVar x) := by
    have : 0 ≤ (M : ℝ) / ((n : ℝ) + 1) - 1 := by
      rw [sub_nonneg, one_le_div (by positivity)]; exact_mod_cast hnM
    have := worPopVar_nonneg x; rw [bmVY]; positivity
  have hvX_nn : 0 ≤ bmVX M n (worPopVar x) L := by
    have : 0 ≤ 1 - (n : ℝ) / M := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hnM.le
    have := worPopVar_nonneg x; rw [bmVX, bmS, bmEpsY]; positivity
  refine ⟨(permProb_mono fun p hp ↦ by
    simpa only [bmEY, bmEpsY, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      using hp).trans (permProb_bernstein_max_le (n := n + 1) (M := M) (by omega) hnM
        (sqDev_mem_Icc (by omega) hx) hVY_nn hL), hvX_nn⟩

/-- One-sided upper Bardenet–Maillard Bernstein–Serfling maximal concentration inequality for
uniform sampling without replacement from a `[0, 1]`-valued population of size `M` with
`M / 2 ≤ n ≤ M` and `1 ≤ n`. -/
theorem fact_wor_bernstein_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM2n : M ≤ 2 * n)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | ∀ t, n ≤ t → t ≤ M →
      sampleMeanPrefix (worObs x π) t ω - worPopMean x ≤
        worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) α} ≥ 1 - α := by
  set L := Real.log (2 / α)
  have hL : 0 < L := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have h2e : 2 * Real.exp (-L) = α := by
    rw [Real.exp_neg, Real.exp_log (div_pos two_pos hα0)]; field_simp [hα0.ne']
  have hbad : permProb (fun p ↦ ∃ t, n ≤ t ∧ t ≤ M ∧
      worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x)) L <
        permMean x t p - worPopMean x) ≤ α := by
    rcases eq_or_lt_of_le hnM with rfl | hnM_lt
    · rw [permProb_eq_zero_of_false]; · exact hα0.le
      rintro p ⟨t, hnt, htn, hlt⟩; rw [le_antisymm htn hnt, permMean_full, sub_self] at hlt
      linarith [show 0 ≤ worBernsteinHalfWidthLog n n (Real.sqrt (worPopVar x)) L by
        rw [worBernsteinHalfWidthLog]; positivity]
    · obtain ⟨hEY_le, hvX_nn⟩ := bm_var_event_prob_le hn1 hnM_lt hx hL
      have hEX_le : permProb (bmEX n (worPopVar x) x L) ≤ Real.exp (-L) :=
        permProb_bernstein_max_le hn1 hnM_lt.le hx hvX_nn hL
      refine ((permProb_mono fun p ⟨t, hnt, htM, hlt⟩ ↦
        bm_exceed_imp_EY_or_EX hn1 hnM_lt hM2n hnt htM hx hL p hlt).trans
        (permProb_or_le _ _)).trans (by linarith)
  let Q : Equiv.Perm (Fin M) → Prop := fun p ↦ ∀ t, n ≤ t → t ≤ M →
    permMean x t p - worPopMean x ≤ worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x)) L
  rw [show {ω | ∀ t, n ≤ t → t ≤ M → sampleMeanPrefix (worObs x π) t ω - worPopMean x ≤
      worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) α} = {ω | Q (π ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, Q, permMean_eq_sampleMeanPrefix,
      worBernsteinHalfWidthLog, worBernsteinHalfWidth_def, L]]
  exact measureReal_good_ge_of_permProb_le hπ Q
    ((permProb_mono fun p hp ↦ by dsimp only [Q] at hp; push Not at hp; exact hp).trans hbad)

/-- One-sided lower Bardenet–Maillard Bernstein–Serfling maximal concentration inequality for
uniform sampling without replacement, obtained by reflecting the population `i ↦ 1 - x i`. -/
theorem fact_wor_bernstein_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM2n : M ≤ 2 * n)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | ∀ t, n ≤ t → t ≤ M →
      worPopMean x - sampleMeanPrefix (worObs x π) t ω ≤
        worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) α} ≥ 1 - α := by
  set x' : Fin M → ℝ := fun i ↦ 1 - x i
  obtain ⟨hμ', hvar', _, hpm'⟩ := reflect_pop_props (hn1.trans hnM) x
  have hup := fact_wor_bernstein_upper hn1 hnM hM2n (x := x')
    (fun i ↦ ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩) hπ hα0 hα1
  rw [hvar'] at hup
  refine hup.trans_eq (congrArg P.real (Set.ext fun ω ↦ forall_congr' fun t ↦
    imp_congr_right fun hnt ↦ imp_congr_right fun htM ↦ ?_))
  rw [← permMean_eq_sampleMeanPrefix, ← permMean_eq_sampleMeanPrefix, hpm' t (by omega) htM (π ω),
    hμ', show 1 - permMean x t (π ω) - (1 - worPopMean x) =
      worPopMean x - permMean x t (π ω) by ring]

/-- Two-sided Bardenet–Maillard Bernstein–Serfling maximal concentration inequality at level
`1 - α`, using the shared-variance three-event union bound with `log (3 / α)`. -/
theorem fact_wor_bernstein_two_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM2n : M ≤ 2 * n)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | ∀ t, n ≤ t → t ≤ M →
      |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤
        worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) (2 * α / 3)} ≥ 1 - α := by
  set L := Real.log (3 / α)
  have hL : 0 < L := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have h3e : 3 * Real.exp (-L) = α := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hα0)]; field_simp [hα0.ne']
  have harg : (2 : ℝ) / (2 * α / 3) = 3 / α := by field_simp [hα0.ne']
  have hbad : permProb (fun p ↦ ∃ t, n ≤ t ∧ t ≤ M ∧
      worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x)) L <
        |permMean x t p - worPopMean x|) ≤ α := by
    rcases eq_or_lt_of_le hnM with rfl | hnM_lt
    · rw [permProb_eq_zero_of_false]; · exact hα0.le
      rintro p ⟨t, hnt, htn, hlt⟩
      rw [le_antisymm htn hnt, permMean_full, sub_self, abs_zero] at hlt
      linarith [show 0 ≤ worBernsteinHalfWidthLog n n (Real.sqrt (worPopVar x)) L by
        rw [worBernsteinHalfWidthLog]; positivity]
    · set x' : Fin M → ℝ := fun i ↦ 1 - x i
      have hx' : ∀ i, x' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
      obtain ⟨hμ', hvar', hsq', hpm'⟩ := reflect_pop_props (by omega : 1 ≤ M) x
      obtain ⟨hEY_le, hvX_nn⟩ := bm_var_event_prob_le hn1 hnM_lt hx hL
      have hEXp_le : permProb (bmEX n (worPopVar x) x L) ≤ Real.exp (-L) :=
        permProb_bernstein_max_le hn1 hnM_lt.le hx hvX_nn hL
      have hEXm_le : permProb (bmEX n (worPopVar x) x' L) ≤ Real.exp (-L) :=
        permProb_bernstein_max_le hn1 hnM_lt.le hx' hvX_nn hL
      have hsub : ∀ p, (∃ t, n ≤ t ∧ t ≤ M ∧
          worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x)) L <
            |permMean x t p - worPopMean x|) →
          bmEY n x L p ∨ (bmEX n (worPopVar x) x L p ∨ bmEX n (worPopVar x) x' L p) := by
        rintro p ⟨t, hnt, htM, hlt⟩
        rcases lt_abs.mp hlt with hpos | hneg
        · exact (bm_exceed_imp_EY_or_EX hn1 hnM_lt hM2n hnt htM hx hL p hpos).imp id Or.inl
        · have hpos' : worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x')) L <
              permMean x' t p - worPopMean x' := by
            rw [hvar', hpm' t (by omega) htM p, hμ']; linarith
          rcases bm_exceed_imp_EY_or_EX hn1 hnM_lt hM2n hnt htM hx' hL p hpos' with h | h
          · rw [bmEY, hvar', hsq'] at h; exact Or.inl h
          · rw [bmEX, hvar'] at h; exact Or.inr (Or.inr h)
      linarith [(permProb_mono hsub).trans ((permProb_or_le _ _).trans
        (add_le_add le_rfl (permProb_or_le _ _)))]
  let Q : Equiv.Perm (Fin M) → Prop := fun p ↦ ∀ t, n ≤ t → t ≤ M →
    |permMean x t p - worPopMean x| ≤ worBernsteinHalfWidthLog M n (Real.sqrt (worPopVar x)) L
  rw [show {ω | ∀ t, n ≤ t → t ≤ M → |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤
      worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) (2 * α / 3)} = {ω | Q (π ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, Q, permMean_eq_sampleMeanPrefix,
      worBernsteinHalfWidthLog, worBernsteinHalfWidth_def, harg, L]]
  exact measureReal_good_ge_of_permProb_le hπ Q
    ((permProb_mono fun p hp ↦ by dsimp only [Q] at hp; push Not at hp; exact hp).trans hbad)

/-- Two-sided Bardenet–Maillard Bernstein–Serfling maximal concentration inequality with confidence
parameter `α / 2` (`log (4 / α)`). -/
theorem fact_wor_bernstein_two_sided_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM2n : M ≤ 2 * n)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | ∀ t, n ≤ t → t ≤ M →
      |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤
        worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) (α / 2)} ≥ 1 - α := by
  have _ : IsProbabilityMeasure P := hπ.isProbabilityMeasure
  have hmono : worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) (2 * α / 3) ≤
      worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) (α / 2) := by
    rw [worBernsteinHalfWidth_def, worBernsteinHalfWidth_def]
    have hlog : Real.log (2 / (2 * α / 3)) ≤ Real.log (2 / (α / 2)) :=
      Real.log_le_log (by positivity)
        (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    have h1nm : 0 ≤ 1 - (n : ℝ) / M := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hnM
    gcongr
  exact (fact_wor_bernstein_two_sided hn1 hnM hM2n hx hπ hα0 hα1).trans
    (measureReal_mono fun _ hω t hnt htM ↦ (hω t hnt htM).trans hmono)

private lemma measureReal_mem_worBernsteinCI_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hnM : n ≤ M) {x : Fin M → ℝ} {π : Ω → Equiv.Perm (Fin M)}
    (hπ : IsUniformFintype π P) {β α : ℝ}
    (hmax : P.real {ω | ∀ t, n ≤ t → t ≤ M →
      |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤
        worBernsteinHalfWidth M n (Real.sqrt (worPopVar x)) β} ≥ 1 - α) :
    P.real {ω | worPopMean x ∈
      worBernsteinCI (worObs x π) M n (Real.sqrt (worPopVar x)) β ω} ≥ 1 - α := by
  have _ : IsProbabilityMeasure P := hπ.isProbabilityMeasure
  refine hmax.trans (measureReal_mono fun ω hω ↦ ?_)
  have hn := abs_sub_le_iff.mp (hω n le_rfl hnM)
  rw [Set.mem_ofPred_eq, worBernsteinCI_def, Set.mem_Icc]; constructor <;> linarith [hn.1, hn.2]

/-- Fixed-sample-size coverage guarantee for the Bardenet–Maillard Bernstein–Serfling confidence
interval `worBernsteinCI` with confidence parameter `2 * α / 3` (`log (3 / α)`). -/
theorem fact_wor_bernstein_ci {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM2n : M ≤ 2 * n)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | worPopMean x ∈
      worBernsteinCI (worObs x π) M n (Real.sqrt (worPopVar x)) (2 * α / 3) ω} ≥ 1 - α :=
  measureReal_mem_worBernsteinCI_ge hnM hπ
    (fact_wor_bernstein_two_sided hn1 hnM hM2n hx hπ hα0 hα1)

/-- Fixed-sample-size coverage guarantee for the Bardenet–Maillard Bernstein–Serfling confidence
interval `worBernsteinCI` with confidence parameter `α / 2` (`log (4 / α)`). -/
theorem fact_wor_bernstein_ci_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM2n : M ≤ 2 * n)
    {x : Fin M → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | worPopMean x ∈
      worBernsteinCI (worObs x π) M n (Real.sqrt (worPopVar x)) (α / 2) ω} ≥ 1 - α :=
  measureReal_mem_worBernsteinCI_ge hnM hπ
    (fact_wor_bernstein_two_sided_half hn1 hnM hM2n hx hπ hα0 hα1)

end Papers.arxiv_2310_01547
