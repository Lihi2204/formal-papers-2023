module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2306_06886.PhilippBorelCantelli

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Khinchin-Type Reciprocal-Square Tail Integrals and Weighted Lüroth Tail Sums

This module establishes the two analytic tail-asymptotic lemmas in Section 3 of Brown-Sarre,
González Robert, and Hussain (`arXiv:2306.06886v1`), proved under standard Lean axioms:

* Lemma 3.3: the $m$-fold reciprocal-square tail integral
  `reciprocalSqTailIntegral`, its exact finite Poisson/Erlang closed form
  `reciprocalSqTailIntegral_eq_sum`, and its two-sided asymptotic bounds
  `exists_reciprocalSqTailIntegral_bounds`.
* Lemma 3.4: the weighted discrete Lüroth tail sum
  `weightedTailSum`, its cylinder-union measure identity `volumeReal_weightedThresholdUnion`,
  and its two-sided asymptotic bounds `exists_weightedTailSum_bounds`.

## Main declarations

* `Papers.arxiv_2306_06886.reciprocalSqTailIntegral`,
  `Papers.arxiv_2306_06886.reciprocalSqTailIntegral_eq_sum`,
  `Papers.arxiv_2306_06886.exists_reciprocalSqTailIntegral_bounds`: the $m$-fold tail integral
  $\int_{\{x_i \ge 2,\, \prod x_i > g\}} \prod_{i=1}^m x_i^{-2}\,dx$, its closed form
  $\frac{1}{g} \sum_{k=0}^{m-1} \frac{(\log(g / 2^m))^k}{k!}$ for $g \ge 2^m$, and its bounds
  $\asymp_m \frac{(\log g)^{m-1}}{g}$.
* `Papers.arxiv_2306_06886.weightedTailSum`,
  `Papers.arxiv_2306_06886.weightedThresholdUnion`,
  `Papers.arxiv_2306_06886.volumeReal_weightedThresholdUnion`,
  `Papers.arxiv_2306_06886.exists_weightedTailSum_bounds`: the weighted discrete tail sum
  $S_m(\mathbf{t}; g) = \sum_{\prod d_j^{t_j} \ge g} \prod_{j=1}^m \frac{1}{d_j(d_j - 1)}$,
  its equality with the Lebesgue measure of the corresponding level-$m$ cylinder union, and its
  asymptotic estimate $\asymp_{m, \mathbf{t}} \frac{(\log g)^{\ell(\mathbf{t}) - 1}}{g^{1 / T}}$
  for $g \ge 2^{m \min(\mathbf{t})}$.

## Source correspondence

* Section 3 (`\label{LE:EstimLmm}`, lines 344–456): `reciprocalSqTailIntegral`,
  `reciprocalSqTailIntegral_eq_sum`, `exists_reciprocalSqTailIntegral_bounds`.
* Section 3 (`\label{PROPO:LEMMA3.2:BHKW}`, lines 458–603): `weightedTailSum`,
  `weightedThresholdUnion`, `volumeReal_weightedThresholdUnion`, `exists_weightedTailSum_bounds`.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Khinchin-Type Reciprocal-Square Tail Integral (Lemma 3.3) -/

/-- The $m$-fold reciprocal-square tail integral
$\int_{\{x \in \mathbb{R}^m \mid (\forall i,\, 2 \le x_i) \wedge g < \prod_i x_i\}}
\prod_{i=1}^m \frac{1}{x_i^2}\,dx$. -/
noncomputable def reciprocalSqTailIntegral (m : ℕ) (g : ℝ) : ℝ :=
  ∫ x : Fin m → ℝ in {x | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i}, ∏ i, 1 / (x i) ^ 2

/-- Definitional equation for `reciprocalSqTailIntegral`. -/
theorem reciprocalSqTailIntegral_def (m : ℕ) (g : ℝ) :
    reciprocalSqTailIntegral m g =
      ∫ x : Fin m → ℝ in {x | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i}, ∏ i, 1 / (x i) ^ 2 := by rfl

/-- Base value of `reciprocalSqTailIntegral` at $m = 0$. -/
@[simp, grind =]
theorem reciprocalSqTailIntegral_zero (g : ℝ) :
    reciprocalSqTailIntegral 0 g = if g < 1 then 1 else 0 := by
  rw [reciprocalSqTailIntegral_def]
  have hdom : {x : Fin 0 → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} =
      if g < 1 then Set.univ else ∅ := by
    ext x; split_ifs with hg <;> simp [hg]
  rw [hdom]
  split_ifs with hg
  · simp [MeasureTheory.measureReal_def, MeasureTheory.volume_pi]
  · simp

/-- `reciprocalSqTailIntegral m g` is always non-negative. -/
theorem reciprocalSqTailIntegral_nonneg (m : ℕ) (g : ℝ) :
    0 ≤ reciprocalSqTailIntegral m g := by
  rw [reciprocalSqTailIntegral_def]
  exact MeasureTheory.integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

section TailIntegralAux

private noncomputable def invSqIci (u : ℝ) : ℝ :=
  (Set.Ici (2 : ℝ)).indicator (fun v ↦ 1 / v ^ 2) u

private lemma invSqIci_nonneg (u : ℝ) : 0 ≤ invSqIci u :=
  Set.indicator_nonneg (fun _ _ ↦ by positivity) u

private lemma measurable_invSqIci : Measurable invSqIci :=
  (measurable_const.div (measurable_id.pow_const 2)).indicator measurableSet_Ici

private lemma hasDerivAt_neg_inv {x : ℝ} (hx0 : x ≠ 0) :
    HasDerivAt (fun v : ℝ ↦ -(1 / v)) (1 / x ^ 2) x := by
  have hd := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx0).neg
  exact hd.congr_deriv (by dsimp; ring)

private lemma integrableOn_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ 1 / v ^ 2) (Set.Ioi a) := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun v : ℝ ↦ -(1 / v)) (1 / x ^ 2) x :=
    fun x hx ↦ hasDerivAt_neg_inv (ha.trans_le hx).ne'
  have htend : Filter.Tendsto (fun v : ℝ ↦ -(1 / v)) Filter.atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ by positivity) htend

private lemma integral_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ in Set.Ioi a, 1 / v ^ 2) = 1 / a := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun v : ℝ ↦ -(1 / v)) (1 / x ^ 2) x :=
    fun x hx ↦ hasDerivAt_neg_inv (ha.trans_le hx).ne'
  have htend : Filter.Tendsto (fun v : ℝ ↦ -(1 / v)) Filter.atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  simpa using
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ by positivity) htend

private lemma integrable_invSqIci : MeasureTheory.Integrable invSqIci :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ici).2
    ((integrableOn_inv_sq_Ioi zero_lt_two).congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm)

private lemma integral_invSqIci : (∫ u : ℝ, invSqIci u) = 1 / 2 := by
  have hfun : invSqIci = (Set.Ici (2 : ℝ)).indicator (fun v ↦ 1 / v ^ 2) := rfl
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi, integral_inv_sq_Ioi zero_lt_two]

private noncomputable def tailIntegrand (m : ℕ) (g : ℝ) (x : Fin m → ℝ) : ℝ :=
  ({x : Fin m → ℝ | g < ∏ i, x i}).indicator (fun x ↦ ∏ i, invSqIci (x i)) x

private lemma measurableSet_gt_prod (m : ℕ) (g : ℝ) :
    MeasurableSet {x : Fin m → ℝ | g < ∏ i, x i} :=
  (isOpen_lt continuous_const
    (continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i)).measurableSet

private lemma measurableSet_tailDom (m : ℕ) (g : ℝ) :
    MeasurableSet {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} := by
  have heq : {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} =
      (⋂ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' Set.Ici (2 : ℝ)) ∩
        {x : Fin m → ℝ | g < ∏ i, x i} := by
    ext x; simp
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)).inter
    (measurableSet_gt_prod m g)

private lemma measurable_tailIntegrand (m : ℕ) (g : ℝ) : Measurable (tailIntegrand m g) :=
  (Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_invSqIci.comp (measurable_pi_apply i)).indicator (measurableSet_gt_prod m g)

private lemma tailIntegrand_eq_indicator (m : ℕ) (g : ℝ) (x : Fin m → ℝ) :
    tailIntegrand m g x =
      ({x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i}).indicator
        (fun x ↦ ∏ i, 1 / (x i) ^ 2) x := by
  by_cases hg : g < ∏ i, x i
  · by_cases hx : ∀ i, 2 ≤ x i
    · have hmem : x ∈ {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} := ⟨hx, hg⟩
      rw [tailIntegrand, Set.indicator_of_mem hg, Set.indicator_of_mem hmem]
      exact Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hx i) _
    · have hnot : x ∉ {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} := fun h ↦ hx h.1
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [tailIntegrand, Set.indicator_of_mem hg, Set.indicator_of_notMem hnot]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (not_le.2 hi) _)
  · have hnot : x ∉ {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} := fun h ↦ hg h.2
    rw [tailIntegrand, Set.indicator_of_notMem hg, Set.indicator_of_notMem hnot]

private lemma integrable_tailIntegrand (m : ℕ) (g : ℝ) :
    MeasureTheory.Integrable (tailIntegrand m g) := by
  have hprod : MeasureTheory.Integrable (fun x : Fin m → ℝ ↦ ∏ i, invSqIci (x i)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fin_nat_prod fun _ ↦ integrable_invSqIci
  refine hprod.mono (measurable_tailIntegrand m g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ∏ i, invSqIci (x i) := Finset.prod_nonneg fun i _ ↦ invSqIci_nonneg (x i)
  have ht_nn : 0 ≤ tailIntegrand m g x :=
    Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ invSqIci_nonneg _) x
  rw [Real.norm_of_nonneg ht_nn, Real.norm_of_nonneg hnn]
  by_cases hg : g < ∏ i, x i
  · rw [tailIntegrand, Set.indicator_of_mem hg]
  · rw [tailIntegrand, Set.indicator_of_notMem hg]; exact hnn

private lemma integrableOn_tailDom (m : ℕ) (g : ℝ) :
    MeasureTheory.IntegrableOn (fun x : Fin m → ℝ ↦ ∏ i, 1 / (x i) ^ 2)
      {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} := by
  rw [← MeasureTheory.integrable_indicator_iff (measurableSet_tailDom m g)]
  exact (integrable_tailIntegrand m g).congr
    (Filter.Eventually.of_forall (tailIntegrand_eq_indicator m g))

private lemma reciprocalSqTailIntegral_eq_integral_tailIntegrand (m : ℕ) (g : ℝ) :
    reciprocalSqTailIntegral m g = ∫ x : Fin m → ℝ, tailIntegrand m g x := by
  rw [reciprocalSqTailIntegral_def, ← MeasureTheory.integral_indicator (measurableSet_tailDom m g)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ (tailIntegrand_eq_indicator m g x).symm)

private lemma reciprocalSqTailIntegral_of_lt_two_pow {m : ℕ} {g : ℝ} (hg : g < (2 : ℝ) ^ m) :
    reciprocalSqTailIntegral m g = 1 / (2 : ℝ) ^ m := by
  rw [reciprocalSqTailIntegral_eq_integral_tailIntegrand]
  have heq : tailIntegrand m g = fun x : Fin m → ℝ ↦ ∏ i, invSqIci (x i) := by
    ext x
    by_cases hx : ∀ i, 2 ≤ x i
    · have hprod : (2 : ℝ) ^ m ≤ ∏ i, x i := by
        calc
          (2 : ℝ) ^ m = ∏ _i : Fin m, (2 : ℝ) := by simp
          _ ≤ ∏ i : Fin m, x i := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ hx i
      rw [tailIntegrand, Set.indicator_of_mem (hg.trans_le hprod)]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have h0 : ∏ j, invSqIci (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem (not_le.2 hi) _)
      by_cases hg' : g < ∏ j, x j
      · rw [tailIntegrand, Set.indicator_of_mem hg']
      · rw [tailIntegrand, Set.indicator_of_notMem hg', h0]
  rw [heq, MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  simp [integral_invSqIci]

private lemma tailIntegrand_cons (m : ℕ) (g t : ℝ) (y : Fin m → ℝ) :
    tailIntegrand (m + 1) g (Fin.cons (α := fun _ ↦ ℝ) t y) =
      if 2 ≤ t then (1 / t ^ 2) * tailIntegrand m (g / t) y else 0 := by
  by_cases ht : 2 ≤ t
  · rw [ite_eq_left ht]
    have ht_pos : 0 < t := by linarith
    have hiff : g < (∏ i : Fin (m + 1), Fin.cons (α := fun _ ↦ ℝ) t y i) ↔
        g / t < ∏ j : Fin m, y j := by
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, div_lt_iff₀ ht_pos, mul_comm]
    have hprod : (∏ i : Fin (m + 1), invSqIci (Fin.cons (α := fun _ ↦ ℝ) t y i)) =
        (1 / t ^ 2) * ∏ j : Fin m, invSqIci (y j) := by
      rw [Fin.prod_univ_succ, Fin.cons_zero, invSqIci, Set.indicator_of_mem ht]
      simp only [Fin.cons_succ]
    by_cases hgt : g / t < ∏ j : Fin m, y j
    · rw [tailIntegrand, Set.indicator_of_mem (hiff.2 hgt), hprod, tailIntegrand,
        Set.indicator_of_mem hgt]
    · rw [tailIntegrand, Set.indicator_of_notMem (mt hiff.1 hgt), tailIntegrand,
        Set.indicator_of_notMem hgt, mul_zero]
  · rw [ite_eq_right ht]
    have h0 : (∏ i : Fin (m + 1), invSqIci (Fin.cons (α := fun _ ↦ ℝ) t y i)) = 0 := by
      rw [Fin.prod_univ_succ, Fin.cons_zero, invSqIci, Set.indicator_of_notMem ht, zero_mul]
    by_cases hg' : g < ∏ i : Fin (m + 1), Fin.cons (α := fun _ ↦ ℝ) t y i
    · rw [tailIntegrand, Set.indicator_of_mem hg', h0]
    · rw [tailIntegrand, Set.indicator_of_notMem hg']

private lemma reciprocalSqTailIntegral_succ (m : ℕ) (g : ℝ) :
    reciprocalSqTailIntegral (m + 1) g =
      ∫ t : ℝ in Set.Ici 2, (1 / t ^ 2) * reciprocalSqTailIntegral m (g / t) ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (1 / t ^ 2) * reciprocalSqTailIntegral m (g / t)) (Set.Ici 2) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hmp : MeasureTheory.MeasurePreserving e
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℝ)))
      (MeasureTheory.volume : MeasureTheory.Measure (Fin (m + 1) → ℝ)) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ)) 0).symm
  have he_apply : ∀ z : ℝ × (Fin m → ℝ), e z = Fin.cons (α := fun _ ↦ ℝ) z.1 z.2 := fun z ↦ by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    · intro j; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hint_comp : MeasureTheory.Integrable (fun z : ℝ × (Fin m → ℝ) ↦
      tailIntegrand (m + 1) g (e z))
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℝ))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).2 (integrable_tailIntegrand (m + 1) g)
  have hslice : ∀ t : ℝ,
      (∫ y : Fin m → ℝ, tailIntegrand (m + 1) g (e (t, y))) =
        (Set.Ici (2 : ℝ)).indicator
          (fun t ↦ (1 / t ^ 2) * reciprocalSqTailIntegral m (g / t)) t := fun t ↦ by
    simp_rw [he_apply, tailIntegrand_cons]
    by_cases ht : 2 ≤ t
    · rw [Set.indicator_of_mem ht]
      simp_rw [ite_eq_left ht]
      rw [MeasureTheory.integral_const_mul, ← reciprocalSqTailIntegral_eq_integral_tailIntegrand]
    · rw [Set.indicator_of_notMem ht]
      simp_rw [ite_eq_right ht]
      simp
  have hint_left := hint_comp.integral_prod_left
  simp_rw [hslice] at hint_left
  refine ⟨?_, (MeasureTheory.integrable_indicator_iff measurableSet_Ici).1 hint_left⟩
  rw [reciprocalSqTailIntegral_eq_integral_tailIntegrand, ← hmp.integral_comp',
    MeasureTheory.integral_prod _ hint_comp]
  simp_rw [hslice]
  exact MeasureTheory.integral_indicator measurableSet_Ici

end TailIntegralAux

/-- Closed-form Poisson/Erlang representation of the $m$-fold reciprocal-square tail integral for
$m \ge 1$ and $g \ge 2^m$:
$\int_{\{x_i \ge 2,\, \prod x_i > g\}} \prod_{i=1}^m \frac{1}{x_i^2}\,dx =
\frac{1}{g} \sum_{k=0}^{m-1} \frac{(\log(g / 2^m))^k}{k!}$. -/
theorem reciprocalSqTailIntegral_eq_sum {m : ℕ} (hm : 1 ≤ m) {g : ℝ} (hg : (2 : ℝ) ^ m ≤ g) :
    reciprocalSqTailIntegral m g =
      (1 / g) * ∑ k ∈ Finset.range m, (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction M generalizing g with
  | zero =>
    rw [Nat.zero_add] at hg ⊢
    rw [(reciprocalSqTailIntegral_succ 0 g).1]
    have hge2 : (2 : ℝ) ≤ g := by simpa using hg
    have heq : Set.EqOn
        (fun t : ℝ ↦ (1 / t ^ 2) * reciprocalSqTailIntegral 0 (g / t))
        (Set.Ioi g |>.indicator fun t ↦ 1 / t ^ 2) (Set.Ici 2) := fun t ht ↦ by
      dsimp only
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_two ht
      rw [reciprocalSqTailIntegral_zero]
      have hlt : g / t < 1 ↔ g < t := div_lt_one ht_pos
      by_cases hgt : g < t
      · rw [ite_eq_left (hlt.2 hgt), mul_one, Set.indicator_of_mem hgt]
      · rw [ite_eq_right (mt hlt.1 hgt), mul_zero, Set.indicator_of_notMem hgt]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ici heq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 ((Set.Ioi_subset_Ici_self).trans (Set.Ici_subset_Ici.2 hge2)),
      integral_inv_sq_Ioi (lt_of_lt_of_le zero_lt_two hge2)]
    simp
  | succ M ih =>
    set n : ℕ := M + 1
    have hn : 1 ≤ n := Nat.succ_pos M
    have hg_n : (2 : ℝ) ^ (n + 1) ≤ g := hg
    change reciprocalSqTailIntegral (n + 1) g =
      (1 / g) *
        ∑ k ∈ Finset.range (n + 1), (Real.log (g / (2 : ℝ) ^ (n + 1))) ^ k / (Nat.factorial k : ℝ)
    obtain ⟨hrec, hint_Ici⟩ := reciprocalSqTailIntegral_succ n g
    rw [hrec]
    set B : ℝ := g / (2 : ℝ) ^ n
    have h2B : 2 ≤ B := by
      rw [le_div_iff₀ (by positivity)]; linarith [show 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) by ring]
    have hg_pos : 0 < g := lt_of_lt_of_le (by positivity) hg_n
    have hsplit_set : Set.Ici (2 : ℝ) = Set.Icc 2 B ∪ Set.Ioi B :=
      (Set.Icc_union_Ioi_eq_Ici h2B).symm
    have hdisj : Disjoint (Set.Icc (2 : ℝ) B) (Set.Ioi B) :=
      Set.disjoint_left.2 fun _ hx hy ↦ not_lt_of_ge hx.2 hy
    rw [hsplit_set, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_Ici.mono_set (by rw [hsplit_set]; exact Set.subset_union_left))
      (hint_Ici.mono_set (by rw [hsplit_set]; exact Set.subset_union_right))]
    have hIoi : (∫ t : ℝ in Set.Ioi B, (1 / t ^ 2) * reciprocalSqTailIntegral n (g / t)) =
        1 / g := by
      have heq : Set.EqOn
          (fun t : ℝ ↦ (1 / t ^ 2) * reciprocalSqTailIntegral n (g / t))
          (fun t : ℝ ↦ (1 / (2 : ℝ) ^ n) * (1 / t ^ 2)) (Set.Ioi B) := fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) (Set.mem_Ioi.1 ht).le
        have hlt : g / t < (2 : ℝ) ^ n := by
          rw [div_lt_iff₀ ht_pos]
          linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).1 ht]
        dsimp only; rw [reciprocalSqTailIntegral_of_lt_two_pow hlt, mul_comm]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
        MeasureTheory.integral_const_mul, integral_inv_sq_Ioi (by linarith)]
      dsimp [B]; field_simp
    have hIcc : (∫ t : ℝ in Set.Icc 2 B, (1 / t ^ 2) * reciprocalSqTailIntegral n (g / t)) =
        (1 / g) * ∑ k ∈ Finset.range n,
          (Real.log (g / (2 : ℝ) ^ (n + 1))) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      have heq : Set.EqOn
          (fun t : ℝ ↦ (1 / t ^ 2) * reciprocalSqTailIntegral n (g / t))
          (fun t ↦ (1 / g) * ∑ k ∈ Finset.range n,
            (1 / t) * ((Real.log B - Real.log t) ^ k / (Nat.factorial k : ℝ)))
          (Set.Icc 2 B) := fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hgt_bound : (2 : ℝ) ^ n ≤ g / t := by
          rw [le_div_iff₀ ht_pos]
          have hcan : (2 : ℝ) ^ n * B = g := mul_div_cancel₀ g (by positivity)
          nlinarith [ht.2, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
        have hrec_ih := ih hn (g := g / t) hgt_bound
        change reciprocalSqTailIntegral n (g / t) =
          (1 / (g / t)) *
            ∑ k ∈ Finset.range n, (Real.log ((g / t) / (2 : ℝ) ^ n)) ^ k / (Nat.factorial k : ℝ)
          at hrec_ih
        dsimp only; rw [hrec_ih]
        have hlog : Real.log ((g / t) / (2 : ℝ) ^ n) = Real.log B - Real.log t := by
          rw [show (g / t) / (2 : ℝ) ^ n = B / t by dsimp [B]; ring,
            Real.log_div (by linarith) ht_pos.ne']
        simp_rw [hlog]
        rw [← mul_assoc, show (1 / t ^ 2) * (1 / (g / t)) = (1 / g) * (1 / t) by
          field_simp [ht_pos.ne', hg_pos.ne'], mul_assoc, Finset.mul_sum]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq,
        MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_const_mul]
      congr 1
      have hterm_cont : ∀ k : ℕ, ContinuousOn
          (fun t : ℝ ↦ (1 / t) * ((Real.log B - Real.log t) ^ k / (Nat.factorial k : ℝ)))
          (Set.Icc 2 B) := fun k ↦
        (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc 2 B) ↦
          (lt_of_lt_of_le zero_lt_two ht.1).ne').mul
          (((continuousOn_const.sub (Real.continuousOn_log.mono fun t ht ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [ht.1])).pow k).div_const _)
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
        (hterm_cont k).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← intervalIntegral.integral_of_le h2B]
      have hterm_int : IntervalIntegrable
          (fun t : ℝ ↦ (1 / t) * ((Real.log B - Real.log t) ^ k / (Nat.factorial k : ℝ)))
          MeasureTheory.volume 2 B :=
        (Set.uIcc_of_le h2B ▸ hterm_cont k).intervalIntegrable
      let F : ℝ → ℝ := fun t ↦ -((Real.log B - Real.log t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      have hderiv : ∀ t ∈ Set.uIcc 2 B, HasDerivAt F
          ((1 / t) * ((Real.log B - Real.log t) ^ k / (Nat.factorial k : ℝ))) t := fun t ht ↦ by
        rw [Set.uIcc_of_le h2B] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hd1 : HasDerivAt (fun u ↦ Real.log B - Real.log u) (-(1 / t)) t := by
          simpa [one_div] using (Real.hasDerivAt_log ht_pos.ne').const_sub (Real.log B)
        refine (((hd1.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ)).neg).congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
        field_simp [hk1_ne, hfac_ne, ht_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hterm_int]
      have hlog2 : Real.log B - Real.log 2 = Real.log (g / (2 : ℝ) ^ (n + 1)) := by
        rw [← Real.log_div (by linarith) two_ne_zero]; congr 1; dsimp [B]; rw [pow_succ]; ring
      dsimp [F]
      rw [sub_self, zero_pow (Nat.succ_ne_zero k), zero_div, neg_zero, zero_sub, neg_neg, hlog2]
    rw [hIcc, hIoi, Finset.sum_range_succ' _ n]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring

/-- Base case $m = 1$ of `reciprocalSqTailIntegral`: for $g \ge 2$,
$\int_{\{x_0 > g\}} x_0^{-2}\,dx_0 = 1 / g$. -/
theorem reciprocalSqTailIntegral_one {g : ℝ} (hg : 2 ≤ g) :
    reciprocalSqTailIntegral 1 g = 1 / g := by
  simpa using reciprocalSqTailIntegral_eq_sum le_rfl (by simpa using hg)

/-- Khinchin-type asymptotic bounds for the $m$-fold reciprocal-square tail integral (Lemma 3.3):
for every $m \ge 1$, there exist constants $0 < c_1 \le c_2$ such that
$c_1 \frac{(\log g)^{m-1}}{g} \le \mathrm{reciprocalSqTailIntegral}\, m\, g \le
c_2 \frac{(\log g)^{m-1}}{g}$ for all $g \ge 2^m$. -/
theorem exists_reciprocalSqTailIntegral_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ g : ℝ, (2 : ℝ) ^ m ≤ g →
        c₁ * ((Real.log g) ^ (m - 1) / g) ≤ reciprocalSqTailIntegral m g ∧
        reciprocalSqTailIntegral m g ≤ c₂ * ((Real.log g) ^ (m - 1) / g) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α : ℝ := max 1 (1 / Real.log 2)
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c₁ : ℝ := min (1 / ((2 : ℝ) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ)))
    (1 / (2 * (m : ℝ) * Real.log 2) ^ (m - 1))
  let c₂ : ℝ := (m : ℝ) * α ^ (m - 1)
  have hc₁_pos : 0 < c₁ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) :=
      Nat.cast_pos.2 (Nat.factorial_pos _)
    exact lt_min (by positivity) (by positivity)
  have hbounds : ∀ g : ℝ, (2 : ℝ) ^ m ≤ g →
      c₁ * ((Real.log g) ^ (m - 1) / g) ≤ reciprocalSqTailIntegral m g ∧
      reciprocalSqTailIntegral m g ≤ c₂ * ((Real.log g) ^ (m - 1) / g) := by
    intro g hg
    have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    have hg_ge2 : (2 : ℝ) ≤ g := h2m_ge2.trans hg
    have hg_pos : 0 < g := by linarith
    have hlogg_ge : Real.log 2 ≤ Real.log g := Real.log_le_log zero_lt_two hg_ge2
    have hlogg_pos : 0 < Real.log g := hlog2_pos.trans_le hlogg_ge
    have hdiv_ge1 : 1 ≤ g / (2 : ℝ) ^ m := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hlog_div_nn : 0 ≤ Real.log (g / (2 : ℝ) ^ m) := Real.log_nonneg hdiv_ge1
    have hterm_nn : ∀ k ∈ Finset.range m,
        0 ≤ (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) :=
      fun k _ ↦ div_nonneg (pow_nonneg hlog_div_nn k) (Nat.cast_nonneg _)
    rw [reciprocalSqTailIntegral_eq_sum hm hg]
    constructor
    · by_cases hlarge : (2 : ℝ) ^ (2 * m) ≤ g
      · have hlog_2m : (2 : ℝ) * (m : ℝ) * Real.log 2 ≤ Real.log g := by
          have := Real.log_le_log (by positivity) hlarge
          rwa [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at this
        have hlog_half : (1 / 2 : ℝ) * Real.log g ≤ Real.log (g / (2 : ℝ) ^ m) := by
          rw [Real.log_div hg_pos.ne' (by positivity), Real.log_pow]; linarith
        have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.2 (Nat.sub_lt hm zero_lt_one)
        have hsum_ge : ((1 / 2 : ℝ) * Real.log g) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ) ≤
            ∑ k ∈ Finset.range m, (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) :=
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hlog_half (m - 1)) (Nat.cast_nonneg _)).trans
            (Finset.single_le_sum hterm_nn hmem)
        calc
          c₁ * ((Real.log g) ^ (m - 1) / g)
            ≤ (1 / ((2 : ℝ) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ))) *
                ((Real.log g) ^ (m - 1) / g) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (1 / g) *
                (((1 / 2 : ℝ) * Real.log g) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) := by
              rw [mul_pow, one_div_pow]; ring
          _ ≤ (1 / g) * ∑ k ∈ Finset.range m,
                (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      · push Not at hlarge
        have hlog_le : Real.log g ≤ 2 * (m : ℝ) * Real.log 2 := by
          have := Real.log_le_log hg_pos hlarge.le
          rwa [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at this
        have hsum_ge1 : (1 : ℝ) ≤
            ∑ k ∈ Finset.range m, (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) := by
          simpa using Finset.single_le_sum hterm_nn (Finset.mem_range.2 hm)
        have hpow_le : (Real.log g) ^ (m - 1) ≤ (2 * (m : ℝ) * Real.log 2) ^ (m - 1) :=
          pow_le_pow_left₀ hlogg_pos.le hlog_le (m - 1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        calc
          c₁ * ((Real.log g) ^ (m - 1) / g)
            ≤ (1 / (2 * (m : ℝ) * Real.log 2) ^ (m - 1)) * ((Real.log g) ^ (m - 1) / g) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ ≤ (1 / (2 * (m : ℝ) * Real.log 2) ^ (m - 1)) *
                ((2 * (m : ℝ) * Real.log 2) ^ (m - 1) / g) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hpow_le hg_pos.le) (by positivity)
          _ = (1 / g) * 1 := by
              have hne : (2 * (m : ℝ) * Real.log 2) ^ (m - 1) ≠ 0 := by positivity
              field_simp [hne, hg_pos.ne']
          _ ≤ (1 / g) * ∑ k ∈ Finset.range m,
                (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_ge1 (by positivity)
    · have hlog_div_le : Real.log (g / (2 : ℝ) ^ m) ≤ α * Real.log g := by
        have h1 : Real.log (g / (2 : ℝ) ^ m) ≤ Real.log g :=
          Real.log_le_log (by positivity)
            (div_le_self hg_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
        have h2 : 1 * Real.log g ≤ α * Real.log g :=
          mul_le_mul_of_nonneg_right (le_max_left 1 _) hlogg_pos.le
        linarith
      have hα_ge1 : 1 ≤ α * Real.log g :=
        (one_div_mul_cancel hlog2_pos.ne').symm.trans_le
          (mul_le_mul (le_max_right 1 _) hlogg_ge hlog2_pos.le hα_pos.le)
      have hsum_le : ∑ k ∈ Finset.range m,
          (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ) ≤
          c₂ * (Real.log g) ^ (m - 1) := by
        calc
          ∑ k ∈ Finset.range m, (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ)
            ≤ ∑ _k ∈ Finset.range m, (α * Real.log g) ^ (m - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le : k ≤ m - 1 := by have := Finset.mem_range.1 hk; omega
              have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
              exact (div_le_self (pow_nonneg hlog_div_nn k) hfac1).trans
                ((pow_le_pow_left₀ hlog_div_nn hlog_div_le k).trans
                  (pow_le_pow_right₀ hα_ge1 hk_le))
          _ = c₂ * (Real.log g) ^ (m - 1) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, c₂]; ring
      calc
        (1 / g) * ∑ k ∈ Finset.range m,
            (Real.log (g / (2 : ℝ) ^ m)) ^ k / (Nat.factorial k : ℝ)
          ≤ (1 / g) * (c₂ * (Real.log g) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = c₂ * ((Real.log g) ^ (m - 1) / g) := by ring
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    obtain ⟨hlo, hhi⟩ := hbounds ((2 : ℝ) ^ m) le_rfl
    have hlog_pos : 0 < Real.log ((2 : ℝ) ^ m) :=
      Real.log_pos (by exact_mod_cast (Nat.one_lt_two_pow (by omega : m ≠ 0)))
    have hfac_pos : 0 < (Real.log ((2 : ℝ) ^ m)) ^ (m - 1) / (2 : ℝ) ^ m := by positivity
    exact le_of_mul_le_mul_right (hlo.trans hhi) hfac_pos
  exact ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, hbounds⟩

/-! ### 2. Weighted Discrete Lüroth Tail Sums (Lemma 3.4) -/

/-- The weighted discrete Lüroth tail sum
$S_m(\mathbf{t}; g) = \sum_{\substack{d \in \mathscr{D}^m \\ \prod_{i=0}^{m-1} d_i^{t_i} \ge g}}
\prod_{i=0}^{m-1} \frac{1}{d_i (d_i - 1)}$. -/
noncomputable def weightedTailSum {m : ℕ} (t : Fin m → ℝ) (g : ℝ) : ℝ :=
  ∑' d : Fin m → LurothDigit,
    if g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i) then
      ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))
    else 0

/-- Definitional equation for `weightedTailSum`. -/
theorem weightedTailSum_def {m : ℕ} (t : Fin m → ℝ) (g : ℝ) :
    weightedTailSum t g =
      ∑' d : Fin m → LurothDigit,
        if g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i) then
          ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))
        else 0 := by rfl

/-- The union of level-$m$ Lüroth cylinders whose weighted digit product is at least $g$. -/
def weightedThresholdUnion {m : ℕ} (t : Fin m → ℝ) (g : ℝ) : Set ℝ :=
  ⋃ c ∈ {c : Fin m → ℕ | (∀ i, 2 ≤ c i) ∧ g ≤ ∏ i : Fin m, (c i : ℝ) ^ (t i)}, lurothCylinder c

theorem weightedThresholdUnion_def {m : ℕ} (t : Fin m → ℝ) (g : ℝ) :
    weightedThresholdUnion t g =
      ⋃ c ∈ {c : Fin m → ℕ | (∀ i, 2 ≤ c i) ∧ g ≤ ∏ i : Fin m, (c i : ℝ) ^ (t i)},
        lurothCylinder c := by rfl

/-- For every weight tuple $\mathbf{t}$ and threshold $g$, `weightedThresholdUnion t g` is a
level-$m$ Lüroth cylinder union. -/
theorem isLevelCylinderUnion_weightedThresholdUnion {m : ℕ} (t : Fin m → ℝ) (g : ℝ) :
    IsLevelCylinderUnion m (weightedThresholdUnion t g) := by
  rw [isLevelCylinderUnion_iff]
  exact ⟨{c : Fin m → ℕ | (∀ i, 2 ≤ c i) ∧ g ≤ ∏ i : Fin m, (c i : ℝ) ^ (t i)},
    fun _ hc ↦ hc.1, rfl⟩

private lemma lurothDigit_inv_pos (d : LurothDigit) :
    0 < 1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast d.2
  have hden : 0 < (d.1 : ℝ) * ((d.1 : ℝ) - 1) := by nlinarith
  positivity

private lemma lurothDigit_prod_inv_pos {m : ℕ} (d : Fin m → LurothDigit) :
    0 < ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)) :=
  Finset.prod_pos fun i _ ↦ lurothDigit_inv_pos (d i)

/-- The cylinder-length product $\prod_{i=0}^{m-1} \frac{1}{d_i(d_i - 1)}$ is summable over
$\mathscr{D}^m$ and sums to $1$. -/
theorem hasSum_lurothDigit_prod_inv (m : ℕ) :
    HasSum (fun d : Fin m → LurothDigit ↦
      ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hasSum_unique]
  · let S : Set (Fin m → ℕ) := {c | ∀ i, 2 ≤ c i}
    have hcover : (⋃ c : S, lurothCylinder c.1) = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_iUnion, mem_lurothCylinder_iff]
      refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨⟨fun i ↦ lurothDigit (i.1 + 1) x,
        fun i ↦ two_le_lurothDigit hx (Nat.succ_pos i.1)⟩, hx, fun _ ↦ rfl⟩⟩
    have : Countable S := Set.to_countable S
    have hdisj : Pairwise fun c₁ c₂ : S ↦ Disjoint (lurothCylinder c₁.1) (lurothCylinder c₂.1) :=
      fun _ _ hne ↦ disjoint_lurothCylinder (Subtype.coe_injective.ne hne)
    have hvol : (∑' c : S, MeasureTheory.volume (lurothCylinder c.1)) = 1 := by
      rw [← MeasureTheory.measure_iUnion hdisj fun c ↦ measurableSet_lurothCylinder c.1,
        hcover, Real.volume_Ioc]
      norm_num
    have hfin : (∑' c : S, MeasureTheory.volume (lurothCylinder c.1)) ≠ ∞ := by
      rw [hvol]; exact ENNReal.one_ne_top
    have hsumS : Summable (fun c : S ↦ (MeasureTheory.volume (lurothCylinder c.1)).toReal) :=
      ENNReal.summable_toReal hfin
    have htsumS : (∑' c : S, (MeasureTheory.volume (lurothCylinder c.1)).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun c ↦ ne_top_of_tsum_ne_top hfin c, hvol]; simp
    let e : (Fin m → LurothDigit) ≃ S :=
      { toFun := fun d ↦ ⟨fun i ↦ (d i).1, fun i ↦ (d i).2⟩
        invFun := fun c i ↦ ⟨c.1 i, c.2 i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hhas := (e.hasSum_iff).2 (htsumS ▸ hsumS.hasSum)
    refine hhas.congr_fun fun d ↦ ?_
    change _ = MeasureTheory.volume.real (lurothCylinder (fun i ↦ (d i).1))
    rw [volumeReal_lurothCylinder hm fun i ↦ (d i).2, lurothCylinderLength_def]

/-- Summability of the full cylinder-length product over $\mathscr{D}^m$. -/
theorem summable_lurothDigit_prod_inv (m : ℕ) :
    Summable (fun d : Fin m → LurothDigit ↦
      ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))) :=
  (hasSum_lurothDigit_prod_inv m).summable

/-- Total sum of the cylinder-length product over $\mathscr{D}^m$ equals $1$. -/
theorem tsum_lurothDigit_prod_inv (m : ℕ) :
    (∑' d : Fin m → LurothDigit, ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))) = 1 :=
  (hasSum_lurothDigit_prod_inv m).tsum_eq

private lemma summable_lurothDigit_inv :
    Summable (fun d : LurothDigit ↦ 1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) := by
  let e : LurothDigit ≃ (Fin 1 → LurothDigit) :=
    { toFun := fun d _ ↦ d
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
  have h : Summable ((fun d : Fin 1 → LurothDigit ↦
      ∏ i : Fin 1, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))) ∘ e) :=
    (e.summable_iff).2 (summable_lurothDigit_prod_inv 1)
  exact h.congr fun d ↦ by simp [e]

/-- The filtered summand defining `weightedTailSum t g` is always summable. -/
theorem summable_weightedTailTerm {m : ℕ} (t : Fin m → ℝ) (g : ℝ) :
    Summable (fun d : Fin m → LurothDigit ↦
      if g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i) then
        ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))
      else 0) :=
  Summable.of_nonneg_of_le
    (fun d ↦ by split_ifs; exacts [(lurothDigit_prod_inv_pos d).le, le_rfl])
    (fun d ↦ by split_ifs; exacts [le_rfl, (lurothDigit_prod_inv_pos d).le])
    (summable_lurothDigit_prod_inv m)

/-- `weightedTailSum t g` is always non-negative. -/
theorem weightedTailSum_nonneg {m : ℕ} (t : Fin m → ℝ) (g : ℝ) : 0 ≤ weightedTailSum t g :=
  tsum_nonneg fun d ↦ by split_ifs; exacts [(lurothDigit_prod_inv_pos d).le, le_rfl]

/-- `weightedTailSum t g` is bounded above by $1$. -/
theorem weightedTailSum_le_one {m : ℕ} (t : Fin m → ℝ) (g : ℝ) : weightedTailSum t g ≤ 1 := by
  rw [weightedTailSum_def]
  have hle : (∑' d : Fin m → LurothDigit,
      if g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i) then
        ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))
      else 0) ≤
      ∑' d : Fin m → LurothDigit, ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)) :=
    (summable_weightedTailTerm t g).tsum_le_tsum
      (fun d ↦ by split_ifs; exacts [le_rfl, (lurothDigit_prod_inv_pos d).le])
      (summable_lurothDigit_prod_inv m)
  exact hle.trans_eq (tsum_lurothDigit_prod_inv m)

/-- `weightedTailSum t` is antitone in the threshold $g$. -/
theorem weightedTailSum_anti {m : ℕ} (t : Fin m → ℝ) : Antitone (weightedTailSum t) := by
  intro g₁ g₂ hle
  rw [weightedTailSum_def, weightedTailSum_def]
  refine (summable_weightedTailTerm t g₂).tsum_le_tsum (fun d ↦ ?_)
    (summable_weightedTailTerm t g₁)
  by_cases h2 : g₂ ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i)
  · rw [ite_eq_left h2, ite_eq_left (hle.trans h2)]
  · rw [ite_eq_right h2]; split_ifs; exacts [(lurothDigit_prod_inv_pos d).le, le_rfl]

/-- Real Lebesgue measure of `weightedThresholdUnion t g` equals `weightedTailSum t g` for
$m \ge 1$. -/
theorem volumeReal_weightedThresholdUnion {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) (g : ℝ) :
    MeasureTheory.volume.real (weightedThresholdUnion t g) = weightedTailSum t g := by
  let G : Set (Fin m → ℕ) :=
    {c | (∀ i, 2 ≤ c i) ∧ g ≤ ∏ i : Fin m, (c i : ℝ) ^ (t i)}
  let P : Set (Fin m → LurothDigit) := {d | g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i)}
  let e : P ≃ G :=
    { toFun := fun d ↦ ⟨fun i ↦ (d.1 i).1, ⟨fun i ↦ (d.1 i).2, d.2⟩⟩
      invFun := fun c ↦ ⟨fun i ↦ ⟨c.1 i, c.2.1 i⟩, c.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [weightedThresholdUnion_def, volumeReal_biUnion_lurothCylinder G, ← e.tsum_eq]
  have hcongr : (∑' d : P, MeasureTheory.volume.real (lurothCylinder (e d).1)) =
      ∑' d : P, ∏ i : Fin m, 1 / (((d.1 i).1 : ℝ) * (((d.1 i).1 : ℝ) - 1)) :=
    tsum_congr fun d ↦ by
      dsimp [e]; rw [volumeReal_lurothCylinder hm (fun i ↦ (d.1 i).2), lurothCylinderLength_def]
  rw [hcongr, tsum_subtype P (fun d : Fin m → LurothDigit ↦
    ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))), weightedTailSum_def]
  exact tsum_congr fun d ↦ by simp [Set.indicator, P]

/-- Permuting the weight coordinates preserves `weightedTailSum`. -/
theorem weightedTailSum_comp_equiv {m : ℕ} (t : Fin m → ℝ) (e : Fin m ≃ Fin m) (g : ℝ) :
    weightedTailSum (t ∘ e) g = weightedTailSum t g := by
  rw [weightedTailSum_def, weightedTailSum_def]
  let Φ : (Fin m → LurothDigit) ≃ (Fin m → LurothDigit) :=
    { toFun := fun d i ↦ d (e i)
      invFun := fun d i ↦ d (e.symm i)
      left_inv := fun d ↦ funext fun i ↦ by simp
      right_inv := fun d ↦ funext fun i ↦ by simp }
  rw [← Φ.tsum_eq]
  refine tsum_congr fun d ↦ ?_
  have h1 : (∏ i : Fin m, ((Φ d i).1 : ℝ) ^ ((t ∘ e) i)) =
      ∏ i : Fin m, ((d i).1 : ℝ) ^ (t i) := by
    simpa [Φ, Function.comp] using e.prod_comp (fun i ↦ ((d i).1 : ℝ) ^ (t i))
  have h2 : (∏ i : Fin m, 1 / (((Φ d i).1 : ℝ) * (((Φ d i).1 : ℝ) - 1))) =
      ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)) := by
    simpa [Φ] using e.prod_comp (fun i ↦ 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)))
  rw [h1, h2]

/-- Splitting `weightedTailSum` along the last coordinate `Fin.last M`. -/
theorem weightedTailSum_snoc {M : ℕ} (t : Fin (M + 1) → ℝ) (g : ℝ) :
    weightedTailSum t g =
      ∑' d : LurothDigit,
        (1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
          weightedTailSum (Fin.init t) (g / ((d.1 : ℝ) ^ (t (Fin.last M)))) := by
  let Φ : LurothDigit × (Fin M → LurothDigit) ≃ (Fin (M + 1) → LurothDigit) :=
    { toFun := fun p ↦ Fin.snoc p.2 p.1
      invFun := fun c ↦ (c (Fin.last M), Fin.init c)
      left_inv := fun ⟨d, c⟩ ↦ by simp
      right_inv := fun c ↦ Fin.snoc_init_self c }
  rw [weightedTailSum_def, ← Φ.tsum_eq]
  have hsum_prod : Summable (fun p : LurothDigit × (Fin M → LurothDigit) ↦
      if g ≤ ∏ i : Fin (M + 1), ((Φ p i).1 : ℝ) ^ (t i) then
        ∏ i : Fin (M + 1), 1 / (((Φ p i).1 : ℝ) * (((Φ p i).1 : ℝ) - 1))
      else 0) :=
    (Φ.summable_iff).2 (summable_weightedTailTerm t g)
  rw [hsum_prod.tsum_prod' fun d ↦ hsum_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2]
  refine tsum_congr fun d ↦ ?_
  have hd_pos : 0 < ((d.1 : ℝ) ^ (t (Fin.last M))) := by
    have h2 : (2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast d.2
    exact Real.rpow_pos_of_pos (by linarith) _
  rw [weightedTailSum_def, ← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  have hprod_wt : (∏ i : Fin (M + 1), ((Φ (d, c) i).1 : ℝ) ^ (t i)) =
      (∏ j : Fin M, ((c j).1 : ℝ) ^ (Fin.init t j)) * ((d.1 : ℝ) ^ (t (Fin.last M))) := by
    rw [Fin.prod_univ_castSucc]; simp [Φ, Fin.init]
  have hprod_inv : (∏ i : Fin (M + 1), 1 / (((Φ (d, c) i).1 : ℝ) * (((Φ (d, c) i).1 : ℝ) - 1))) =
      (1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
        ∏ j : Fin M, 1 / (((c j).1 : ℝ) * (((c j).1 : ℝ) - 1)) := by
    rw [Fin.prod_univ_castSucc]; simp [Φ, mul_comm]
  simp only [hprod_wt, hprod_inv, ← div_le_iff₀ hd_pos]
  split_ifs <;> ring

section WeightedTailAux

private lemma integral_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u : ℝ in Set.Ioc a b, 1 / u ^ 2) = 1 / a - 1 / b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun u (hu : u ∈ Set.Icc a b) ↦
      pow_ne_zero 2 (ha.trans_le hu.1).ne'
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun v : ℝ ↦ -(1 / v)) (1 / u ^ 2) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu; exact hasDerivAt_neg_inv (ha.trans_le hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; ring

private lemma integrableOn_inv_sq_Icc {a b : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.Icc a b) :=
  (continuousOn_const.div (continuousOn_id.pow 2) fun u (hu : u ∈ Set.Icc a b) ↦
    pow_ne_zero 2 (ha.trans_le hu.1).ne').integrableOn_Icc

private lemma pi_indicator_inv_sq {m : ℕ} (s : Fin m → Set ℝ) (x : Fin m → ℝ) :
    (Set.univ.pi s).indicator (fun y ↦ ∏ i, 1 / (y i) ^ 2) x =
      ∏ i, (s i).indicator (fun u ↦ 1 / u ^ 2) (x i) := by
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ ↦
      (Set.indicator_of_mem (hx i trivial) (fun u : ℝ ↦ 1 / u ^ 2)).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (Set.indicator_of_notMem hi (fun u : ℝ ↦ 1 / u ^ 2))).symm

private lemma setIntegral_pi_inv_sq {m : ℕ} (s : Fin m → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) :
    (∫ x : Fin m → ℝ in Set.univ.pi s, ∏ i, 1 / (x i) ^ 2) =
      ∏ i, ∫ u : ℝ in s i, 1 / u ^ 2 := by
  rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [pi_indicator_inv_sq, MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ MeasureTheory.integral_indicator (hs i)

private lemma integrableOn_pi_inv_sq {m : ℕ} (s : Fin m → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i))
    (hint : ∀ i, MeasureTheory.IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (s i)) :
    MeasureTheory.IntegrableOn (fun x : Fin m → ℝ ↦ ∏ i, 1 / (x i) ^ 2) (Set.univ.pi s) := by
  rw [← MeasureTheory.integrable_indicator_iff (MeasurableSet.univ_pi hs),
    show (Set.univ.pi s).indicator (fun y ↦ ∏ i, 1 / (y i) ^ 2) =
      fun x ↦ ∏ i, (s i).indicator (fun u ↦ 1 / u ^ 2) (x i) from funext (pi_indicator_inv_sq s),
    MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fin_nat_prod fun i ↦
    (MeasureTheory.integrable_indicator_iff (hs i)).2 (hint i)

private noncomputable def lurothBoxIco {m : ℕ} (d : Fin m → LurothDigit) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (((d i).1 : ℝ) - 1) ((d i).1 : ℝ)

private lemma lintegral_lurothBoxIco_inv_sq {m : ℕ} (d : Fin m → LurothDigit) :
    (∫⁻ x in lurothBoxIco d, ENNReal.ofReal (∏ i, 1 / (x i) ^ 2)) =
      ENNReal.ofReal (∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))) := by
  have hintB : MeasureTheory.IntegrableOn (fun x : Fin m → ℝ ↦ ∏ i, 1 / (x i) ^ 2)
      (lurothBoxIco d) :=
    integrableOn_pi_inv_sq _ (fun _ ↦ measurableSet_Ico) fun i ↦ by
      have h2 : (2 : ℝ) ≤ ((d i).1 : ℝ) := by exact_mod_cast (d i).2
      exact (integrableOn_inv_sq_Icc (by linarith)).mono_set Set.Ico_subset_Icc_self
  have hnn : ∀ x : Fin m → ℝ, 0 ≤ ∏ i, 1 / (x i) ^ 2 :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintB
    (Filter.Eventually.of_forall hnn), lurothBoxIco,
    setIntegral_pi_inv_sq _ (fun _ ↦ measurableSet_Ico)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h2 : (2 : ℝ) ≤ ((d i).1 : ℝ) := by exact_mod_cast (d i).2
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, integral_inv_sq_Ioc (by linarith) (by linarith)]
  have hd_ne : ((d i).1 : ℝ) ≠ 0 := by linarith
  have hd1_ne : ((d i).1 : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

private lemma tailDom_subset_iUnion_lurothBoxIco (m : ℕ) (g : ℝ) :
    {x : Fin m → ℝ | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i} ⊆
      ⋃ d : {d : Fin m → LurothDigit | g ≤ ∏ i : Fin m, ((d i).1 : ℝ)}, lurothBoxIco d.1 := by
  intro x hx
  let d : Fin m → LurothDigit := fun i ↦
    ⟨⌊x i⌋₊ + 1, by
      have hfl : 2 ≤ ⌊x i⌋₊ :=
        (Nat.le_floor_iff (by linarith [hx.1 i])).2 (by exact_mod_cast hx.1 i)
      omega⟩
  have hxB : x ∈ lurothBoxIco d := fun i _ ↦ by
    dsimp [d]
    rw [Set.mem_Ico, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact ⟨Nat.floor_le (by linarith [hx.1 i]), Nat.lt_floor_add_one (x i)⟩
  have hdS : g ≤ ∏ i : Fin m, ((d i).1 : ℝ) :=
    (hx.2.trans_le (Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hx.1 i])
      fun i _ ↦ (hxB i trivial).2.le)).le
  exact Set.mem_iUnion.2 ⟨⟨d, hdS⟩, hxB⟩

private lemma reciprocalSqTailIntegral_le_weightedTailSum_ones (m : ℕ) (g : ℝ) :
    reciprocalSqTailIntegral m g ≤ weightedTailSum (fun _ : Fin m ↦ (1 : ℝ)) g := by
  let S : Set (Fin m → LurothDigit) := {d | g ≤ ∏ i : Fin m, ((d i).1 : ℝ)}
  let f : S → ℝ := fun d ↦ ∏ i : Fin m, 1 / (((d.1 i).1 : ℝ) * (((d.1 i).1 : ℝ) - 1))
  have hsumS : Summable f := (summable_lurothDigit_prod_inv m).comp_injective Subtype.val_injective
  have htsum_eq : (∑' d : S, f d) = weightedTailSum (fun _ : Fin m ↦ (1 : ℝ)) g := by
    rw [tsum_subtype S (fun d : Fin m → LurothDigit ↦
      ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))), weightedTailSum_def]
    exact tsum_congr fun d ↦ by simp [Set.indicator, S]
  have hnn : ∀ x : Fin m → ℝ, 0 ≤ ∏ i, 1 / (x i) ^ 2 :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hstep1 : ENNReal.ofReal (reciprocalSqTailIntegral m g) ≤
      ∑' d : S, ∫⁻ x in lurothBoxIco d.1, ENNReal.ofReal (∏ i, 1 / (x i) ^ 2) := by
    rw [reciprocalSqTailIntegral_def,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_tailDom m g)
        (Filter.Eventually.of_forall hnn)]
    exact (MeasureTheory.lintegral_mono_set (tailDom_subset_iUnion_lurothBoxIco m g)).trans
      (MeasureTheory.lintegral_iUnion_le _ _)
  have hcongr : (∑' d : S, ∫⁻ x in lurothBoxIco d.1, ENNReal.ofReal (∏ i, 1 / (x i) ^ 2)) =
      ∑' d : S, ENNReal.ofReal (f d) :=
    tsum_congr fun d ↦ lintegral_lurothBoxIco_inv_sq d.1
  have hofReal_tsum : ENNReal.ofReal (∑' d : S, f d) = ∑' d : S, ENNReal.ofReal (f d) :=
    ENNReal.ofReal_tsum_of_nonneg (fun d ↦ (lurothDigit_prod_inv_pos d.1).le) hsumS
  refine (ENNReal.ofReal_le_ofReal_iff (weightedTailSum_nonneg _ _)).1 ?_
  rw [← htsum_eq, hofReal_tsum, ← hcongr]; exact hstep1

private lemma weightedTailSum_ones_le_three_pow_mul {m : ℕ} [NeZero m] (g : ℝ) :
    weightedTailSum (fun _ : Fin m ↦ (1 : ℝ)) g ≤ (3 : ℝ) ^ m * reciprocalSqTailIntegral m g := by
  let D : Set (Fin m → ℝ) := {x | (∀ i, 2 ≤ x i) ∧ g < ∏ i, x i}
  let B : (Fin m → LurothDigit) → Set (Fin m → ℝ) :=
    fun d ↦ Set.univ.pi fun i ↦ Set.Ioo ((d i).1 : ℝ) (((d i).1 : ℝ) + 1)
  have hB_meas : ∀ d, MeasurableSet (B d) := fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_disj : Pairwise fun d₁ d₂ : Fin m → LurothDigit ↦ Disjoint (B d₁) (B d₂) := by
    intro d₁ d₂ hne
    have hex : ∃ i : Fin m, (d₁ i).1 ≠ (d₂ i).1 := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ Subtype.ext (hall i))
    obtain ⟨i, hi⟩ := hex
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    have h1 := hx₁ i trivial; have h2 := hx₂ i trivial
    rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
    · have : ((d₁ i).1 : ℝ) + 1 ≤ ((d₂ i).1 : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have : ((d₂ i).1 : ℝ) + 1 ≤ ((d₁ i).1 : ℝ) := by exact_mod_cast hgt
      linarith [h2.2, h1.1]
  have hB_sub : ∀ d : Fin m → LurothDigit, g ≤ ∏ i : Fin m, ((d i).1 : ℝ) → B d ⊆ D := by
    intro d hd x hx
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h2 : (2 : ℝ) ≤ ((d i).1 : ℝ) := by exact_mod_cast (d i).2
      linarith [(hx i trivial).1]
    · have h0_lt : ((d 0).1 : ℝ) < x 0 := (hx 0 trivial).1
      have hrest_le : ∏ i ∈ Finset.univ.erase (0 : Fin m), ((d i).1 : ℝ) ≤
          ∏ i ∈ Finset.univ.erase (0 : Fin m), x i :=
        Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ (hx i trivial).1.le
      have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase (0 : Fin m), ((d i).1 : ℝ) :=
        Finset.prod_pos fun i _ ↦ by
          have h2 : (2 : ℝ) ≤ ((d i).1 : ℝ) := by exact_mod_cast (d i).2
          linarith
      have hx0_pos : 0 < x 0 := by
        have h2 : (2 : ℝ) ≤ ((d 0).1 : ℝ) := by exact_mod_cast (d 0).2
        linarith
      have hlt : (∏ i : Fin m, ((d i).1 : ℝ)) < ∏ i : Fin m, x i := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
        exact (mul_lt_mul_of_pos_right h0_lt hrest_pos).trans_le
          (mul_le_mul_of_nonneg_left hrest_le hx0_pos.le)
      exact hd.trans_lt hlt
  have hB_int : ∀ d : Fin m → LurothDigit,
      ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)) ≤
        (3 : ℝ) ^ m * ∫ x in B d, ∏ i, 1 / (x i) ^ 2 := fun d ↦ by
    rw [setIntegral_pi_inv_sq _ (fun _ ↦ measurableSet_Ioo),
      show (3 : ℝ) ^ m = ∏ _i : Fin m, (3 : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (lurothDigit_inv_pos (d i)).le) fun i _ ↦ ?_
    have h2 : (2 : ℝ) ≤ ((d i).1 : ℝ) := by exact_mod_cast (d i).2
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_inv_sq_Ioc (by linarith) (by linarith)]
    have hsub : 1 / ((d i).1 : ℝ) - 1 / (((d i).1 : ℝ) + 1) =
        1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) + 1)) := by
      have hne1 : ((d i).1 : ℝ) ≠ 0 := by linarith
      have hne2 : ((d i).1 : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hsub, mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  have hfin : ∀ F : Finset (Fin m → LurothDigit),
      (∑ d ∈ F, if g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (1 : ℝ) then
          ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1))
        else 0) ≤ (3 : ℝ) ^ m * reciprocalSqTailIntegral m g := fun F ↦ by
    let F' : Finset (Fin m → LurothDigit) := F.filter fun d ↦ g ≤ ∏ i : Fin m, ((d i).1 : ℝ)
    rw [show (∑ d ∈ F, if g ≤ ∏ i : Fin m, ((d i).1 : ℝ) ^ (1 : ℝ) then
          ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)) else 0) =
          ∑ d ∈ F', ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)) by
      simp_rw [Real.rpow_one]; rw [Finset.sum_filter]]
    have hsum_int : (∑ d ∈ F', ∫ x in B d, ∏ i, 1 / (x i) ^ 2) =
        ∫ x in ⋃ d ∈ F', B d, ∏ i, 1 / (x i) ^ 2 :=
      (MeasureTheory.integral_biUnion_finset F' (fun d _ ↦ hB_meas d)
        (fun _ _ _ _ hne ↦ hB_disj hne)
        fun d hd ↦ (integrableOn_tailDom m g).mono_set (hB_sub d (Finset.mem_filter.1 hd).2)).symm
    have hsub_F' : (⋃ d ∈ F', B d) ⊆ D :=
      Set.iUnion_subset fun d ↦ Set.iUnion_subset fun hd ↦ hB_sub d (Finset.mem_filter.1 hd).2
    have hmono : (∫ x in ⋃ d ∈ F', B d, ∏ i, 1 / (x i) ^ 2) ≤ reciprocalSqTailIntegral m g :=
      MeasureTheory.setIntegral_mono_set (integrableOn_tailDom m g)
        (Filter.Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        hsub_F'.eventuallySubset
    calc
      (∑ d ∈ F', ∏ i : Fin m, 1 / (((d i).1 : ℝ) * (((d i).1 : ℝ) - 1)))
        ≤ (3 : ℝ) ^ m * ∑ d ∈ F', ∫ x in B d, ∏ i, 1 / (x i) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ ↦ hB_int d
      _ = (3 : ℝ) ^ m * ∫ x in ⋃ d ∈ F', B d, ∏ i, 1 / (x i) ^ 2 := by rw [hsum_int]
      _ ≤ (3 : ℝ) ^ m * reciprocalSqTailIntegral m g :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  rw [weightedTailSum_def]
  exact le_of_tendsto (summable_weightedTailTerm (fun _ : Fin m ↦ (1 : ℝ)) g).hasSum
    (Filter.Eventually.of_forall hfin)

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, (f i) ^ p) = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma weightedTailSum_const_eq {m : ℕ} {T : ℝ} (hT : 0 < T) {g : ℝ} (hg : 0 < g) :
    weightedTailSum (fun _ : Fin m ↦ T) g =
      weightedTailSum (fun _ : Fin m ↦ (1 : ℝ)) (g ^ (1 / T)) := by
  rw [weightedTailSum_def, weightedTailSum_def]
  refine tsum_congr fun d ↦ ?_
  have hprod_pos : 0 < ∏ i : Fin m, ((d i).1 : ℝ) :=
    Finset.prod_pos fun i _ ↦ by
      have h2 : (2 : ℝ) ≤ ((d i).1 : ℝ) := by exact_mod_cast (d i).2
      linarith
  have hpow : (∏ i : Fin m, ((d i).1 : ℝ) ^ T) = (∏ i : Fin m, ((d i).1 : ℝ)) ^ T :=
    finset_prod_rpow_eq Finset.univ (fun i ↦ ((d i).1 : ℝ)) (fun _ _ ↦ by positivity) T
  have hiff : g ≤ (∏ i : Fin m, ((d i).1 : ℝ)) ^ T ↔ g ^ (1 / T) ≤ ∏ i : Fin m, ((d i).1 : ℝ) := by
    constructor
    · intro h
      have h1 := Real.rpow_le_rpow hg.le h (by positivity : (0 : ℝ) ≤ 1 / T)
      rwa [← Real.rpow_mul hprod_pos.le, mul_one_div_cancel hT.ne', Real.rpow_one] at h1
    · intro h
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hg.le _) h hT.le
      rwa [← Real.rpow_mul hg.le, one_div_mul_cancel hT.ne', Real.rpow_one] at h1
  simp only [Real.rpow_one, hpow, hiff]

private lemma tsum_lurothDigit_gt {u : ℕ} (hu : 1 ≤ u) :
    (∑' d : LurothDigit, if u < d.1 then 1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1)) else 0) =
      1 / (u : ℝ) := by
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        1 / (((k + u + 1 : ℕ) : ℝ) * (((k + u + 1 : ℕ) : ℝ) - 1))) =
      1 / (u : ℝ) - 1 / ((N + u : ℕ) : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((N + u : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N + u ≠ 0)
      have h2 : ((N + u + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N + u + 1 ≠ 0)
      push_cast at h1 h2 ⊢
      rw [show (N : ℝ) + (u : ℝ) + 1 - 1 = (N : ℝ) + (u : ℝ) by ring,
        show (N : ℝ) + 1 + (u : ℝ) = (N : ℝ) + (u : ℝ) + 1 by ring]
      field_simp [h1, h2]; ring
  have htend : Filter.Tendsto (fun N : ℕ ↦ 1 / (u : ℝ) - 1 / ((N + u : ℕ) : ℝ))
      Filter.atTop (𝓝 (1 / (u : ℝ))) := by
    have hnat : Filter.Tendsto (fun N : ℕ ↦ ((N + u : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat u)
    have h0 : Filter.Tendsto (fun N : ℕ ↦ 1 / ((N + u : ℕ) : ℝ)) Filter.atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hnat).congr fun N ↦ by simp [one_div]
    simpa using tendsto_const_nhds.sub h0
  have hhas_nat : HasSum (fun k : ℕ ↦
      1 / (((k + u + 1 : ℕ) : ℝ) * (((k + u + 1 : ℕ) : ℝ) - 1))) (1 / (u : ℝ)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).2 ?_
    · have hge : (2 : ℝ) ≤ ((k + u + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + u + 1)
      have hden : 0 < ((k + u + 1 : ℕ) : ℝ) * (((k + u + 1 : ℕ) : ℝ) - 1) := by nlinarith
      positivity
    · simp_rw [hpartial]; exact htend
  let S : Set LurothDigit := {d | u < d.1}
  let e : ℕ ≃ S :=
    { toFun := fun k ↦ ⟨⟨k + u + 1, by omega⟩, show u < k + u + 1 by omega⟩
      invFun := fun d ↦ d.1.1 - (u + 1)
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun d ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hd : u < d.1.1 := d.2; dsimp; omega }
  have hhasS : HasSum (fun d : S ↦ 1 / ((d.1.1 : ℝ) * ((d.1.1 : ℝ) - 1))) (1 / (u : ℝ)) :=
    (e.hasSum_iff).1 hhas_nat
  rw [← hhasS.tsum_eq, tsum_subtype S (fun d : LurothDigit ↦ 1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1)))]
  refine tsum_congr fun d ↦ ?_
  by_cases hd : u < d.1
  · rw [Set.indicator_of_mem hd, ite_eq_left hd]
  · rw [Set.indicator_of_notMem hd, ite_eq_right hd]

private lemma exists_weightedTailSum_bounds_of_eq {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) (heq : maxWeightCount t = m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ g : ℝ, (2 : ℝ) ^ ((m : ℝ) * minWeight t) ≤ g →
        c₁ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) ≤
          weightedTailSum t g ∧
        weightedTailSum t g ≤
          c₂ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) := by
  have hall : ∀ i : Fin m, t i = maxWeight t := (maxWeightCount_eq_iff_forall_eq t).1 heq
  set T : ℝ := maxWeight t
  have hT : 0 < T := maxWeight_pos ht
  have hmin : minWeight t = T :=
    le_antisymm (minWeight_le_maxWeight t) (let ⟨i, hi⟩ := exists_eq_minWeight t; hi ▸ (hall i).ge)
  have ht_const : t = fun _ : Fin m ↦ T := funext hall
  obtain ⟨a₁, a₂, ha₁_pos, ha₁_le_a₂, ha⟩ :=
    exists_reciprocalSqTailIntegral_bounds (NeZero.one_le (n := m))
  let c₁ : ℝ := a₁ / T ^ (m - 1)
  let c₂ : ℝ := (3 : ℝ) ^ m * a₂ / T ^ (m - 1)
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine ⟨c₁, c₂, by dsimp [c₁]; positivity, hc₁_le_c₂, fun g hg ↦ ?_⟩
  rw [hmin] at hg
  have hg_pos : 0 < g := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hg
  have hg'_ge : (2 : ℝ) ^ m ≤ g ^ (1 / T) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hg
      (by positivity : (0 : ℝ) ≤ 1 / T)
    rwa [← Real.rpow_mul zero_le_two, mul_assoc, mul_one_div_cancel hT.ne', mul_one,
      Real.rpow_natCast] at h1
  obtain ⟨hlo, hhi⟩ := ha (g ^ (1 / T)) hg'_ge
  rw [Real.log_rpow hg_pos, mul_pow, one_div_pow] at hlo hhi
  rw [heq, ht_const, weightedTailSum_const_eq hT hg_pos]
  exact ⟨(show c₁ * ((Real.log g) ^ (m - 1) / g ^ (1 / T)) =
      a₁ * ((1 / T ^ (m - 1)) * (Real.log g) ^ (m - 1) / g ^ (1 / T)) by dsimp [c₁]; ring).trans_le
      (hlo.trans (reciprocalSqTailIntegral_le_weightedTailSum_ones m _)),
    (weightedTailSum_ones_le_three_pow_mul (m := m) _).trans
      ((mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by dsimp [c₂]; ring))⟩

private lemma minWeight_comp_equiv {m : ℕ} [NeZero m] (t : Fin m → ℝ) (e : Fin m ≃ Fin m) :
    minWeight (t ∘ e) = minWeight t :=
  le_antisymm
    (let ⟨i, hi⟩ := exists_eq_minWeight t;
      (minWeight_le (t ∘ e) (e.symm i)).trans_eq (by simp [hi]))
    (let ⟨i, hi⟩ := exists_eq_minWeight (t ∘ e); (minWeight_le t (e i)).trans_eq hi)

private lemma maxWeight_comp_equiv {m : ℕ} [NeZero m] (t : Fin m → ℝ) (e : Fin m ≃ Fin m) :
    maxWeight (t ∘ e) = maxWeight t :=
  le_antisymm
    (let ⟨i, hi⟩ := exists_eq_maxWeight (t ∘ e); hi ▸ le_maxWeight t (e i))
    (let ⟨i, hi⟩ := exists_eq_maxWeight t; hi ▸ (by simpa using le_maxWeight (t ∘ e) (e.symm i)))

private lemma maxWeightCount_comp_equiv {m : ℕ} [NeZero m] (t : Fin m → ℝ) (e : Fin m ≃ Fin m) :
    maxWeightCount (t ∘ e) = maxWeightCount t := by
  rw [maxWeightCount_def, maxWeightCount_def, maxWeight_comp_equiv]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩)

private lemma summable_snoc_terms {M : ℕ} (t : Fin (M + 1) → ℝ) (g : ℝ) :
    Summable (fun d : LurothDigit ↦
      (1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
        weightedTailSum (Fin.init t) (g / ((d.1 : ℝ) ^ (t (Fin.last M))))) :=
  Summable.of_nonneg_of_le
    (fun d ↦ mul_nonneg (lurothDigit_inv_pos d).le (weightedTailSum_nonneg _ _))
    (fun d ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (weightedTailSum_le_one (Fin.init t) (g / ((d.1 : ℝ) ^ (t (Fin.last M)))))
        (lurothDigit_inv_pos d).le)
    summable_lurothDigit_inv

private lemma weightedTailSum_step_large_lower {M : ℕ} {t : Fin (M + 2) → ℝ}
    {T w s a₁ : ℝ} {ℓ : ℕ}
    (hw_eq : t (Fin.last (M + 1)) = w) (hT_pos : 0 < T) (hw_pos : 0 < w) (hs_pos : 0 < s)
    (ha₁_pos : 0 < a₁) (hℓ_pos : 1 ≤ ℓ)
    (hlo_ih : ∀ h : ℝ, (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) ≤ h →
      a₁ * ((Real.log h) ^ (ℓ - 1) / h ^ (1 / T)) ≤ weightedTailSum (Fin.init t) h)
    {g : ℝ} (hg : (2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w) ≤ g) :
    (a₁ / (2 : ℝ) ^ ℓ) * ((Real.log g) ^ (ℓ - 1) / g ^ (1 / T)) ≤ weightedTailSum t g := by
  have hMs_pos : 0 < ((M + 1 : ℕ) : ℝ) * s := mul_pos (by positivity) hs_pos
  have hG₀_pos : 0 < (2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hg_pos : 0 < g := hG₀_pos.trans_le hg
  have h2w_pos : 0 < (2 : ℝ) ^ w := Real.rpow_pos_of_pos zero_lt_two w
  have hdiv_pos : 0 < g / (2 : ℝ) ^ w := div_pos hg_pos h2w_pos
  have hlogg_ge : (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w) * Real.log 2 ≤ Real.log g := by
    have := Real.log_le_log hG₀_pos hg; rwa [Real.log_rpow zero_lt_two] at this
  have hdiv_ge : (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) ≤ g / (2 : ℝ) ^ w := by
    rw [le_div_iff₀ h2w_pos, ← Real.rpow_add zero_lt_two]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans hg
  have hlog_half : (1 / 2 : ℝ) * Real.log g ≤ Real.log (g / (2 : ℝ) ^ w) := by
    rw [Real.log_div hg_pos.ne' h2w_pos.ne', Real.log_rpow zero_lt_two]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  have hlogg_nn : 0 ≤ Real.log g :=
    Real.log_nonneg ((Real.one_lt_rpow one_lt_two (by linarith)).le.trans hg)
  have hlog_div_nn : 0 ≤ Real.log (g / (2 : ℝ) ^ w) := by linarith
  have hpow_log : ((1 / 2 : ℝ) * Real.log g) ^ (ℓ - 1) ≤ (Real.log (g / (2 : ℝ) ^ w)) ^ (ℓ - 1) :=
    pow_le_pow_left₀ (by positivity) hlog_half (ℓ - 1)
  have hrpow_le : (g / (2 : ℝ) ^ w) ^ (1 / T) ≤ g ^ (1 / T) :=
    Real.rpow_le_rpow hdiv_pos.le
      (div_le_self hg_pos.le (Real.one_le_rpow one_le_two hw_pos.le)) (by positivity)
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (ℓ - 1) = (2 : ℝ) ^ ℓ := by
    conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  rw [weightedTailSum_snoc]
  have hterm2 := (summable_snoc_terms t g).le_tsum (⟨2, le_rfl⟩ : LurothDigit) fun d _ ↦
    mul_nonneg (lurothDigit_inv_pos d).le (weightedTailSum_nonneg _ _)
  rw [hw_eq] at hterm2 ⊢
  rw [show (1 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 / 2 by norm_num] at hterm2
  calc
    (a₁ / (2 : ℝ) ^ ℓ) * ((Real.log g) ^ (ℓ - 1) / g ^ (1 / T))
      = (1 / 2 : ℝ) * (a₁ * (((1 / 2 : ℝ) * Real.log g) ^ (ℓ - 1) / g ^ (1 / T))) := by
        rw [mul_pow, one_div_pow, ← h2pow]
        have hne : (2 : ℝ) ^ (ℓ - 1) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ (1 / 2 : ℝ) * (a₁ * ((Real.log (g / (2 : ℝ) ^ w)) ^ (ℓ - 1) /
          (g / (2 : ℝ) ^ w) ^ (1 / T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) hpow_log (Real.rpow_pos_of_pos hdiv_pos _) hrpow_le)
          ha₁_pos.le) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * weightedTailSum (Fin.init t) (g / (2 : ℝ) ^ w) :=
        mul_le_mul_of_nonneg_left (hlo_ih _ hdiv_ge) (by norm_num)
    _ ≤ _ := by simpa only [Nat.cast_ofNat] using hterm2

private lemma weightedTailSum_step_large_upper {M : ℕ} {t : Fin (M + 2) → ℝ}
    {T w s a₂ : ℝ} {ℓ : ℕ}
    (hw_eq : t (Fin.last (M + 1)) = w) (hw_pos : 0 < w) (hw_lt_T : w < T) (hs_pos : 0 < s)
    (ha₂_pos : 0 < a₂)
    (hhi_ih : ∀ h : ℝ, (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) ≤ h →
      weightedTailSum (Fin.init t) h ≤ a₂ * ((Real.log h) ^ (ℓ - 1) / h ^ (1 / T)))
    {g : ℝ} (hg : (2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w) ≤ g) :
    weightedTailSum t g ≤
      (2 * a₂ * (∑' n : ℕ, ((n : ℝ) ^ (2 - w / T))⁻¹) +
        2 * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s / w) /
          (Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w))) ^ (ℓ - 1)) *
        ((Real.log g) ^ (ℓ - 1) / g ^ (1 / T)) := by
  have hT_pos : 0 < T := hw_pos.trans hw_lt_T
  have hMs_pos : 0 < ((M + 1 : ℕ) : ℝ) * s := mul_pos (by positivity) hs_pos
  have hG₀_gt1 : 1 < (2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w) :=
    Real.one_lt_rpow one_lt_two (by linarith)
  have hG₀_pos : 0 < (2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w) := zero_lt_one.trans hG₀_gt1
  have hlogG₀_pos : 0 < Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w)) :=
    Real.log_pos hG₀_gt1
  have hg_pos : 0 < g := hG₀_pos.trans_le hg
  have hlogg_ge_G₀ : Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w)) ≤ Real.log g :=
    Real.log_le_log hG₀_pos hg
  have hlogg_pos : 0 < Real.log g := hlogG₀_pos.trans_le hlogg_ge_G₀
  have hsum_p : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 - w / T))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by have := (div_lt_one hT_pos).2 hw_lt_T; linarith)
  have hA_ge : (2 : ℝ) ^ (2 * w) ≤ g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _), ← Real.rpow_add zero_lt_two]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans hg
  have hA_pos : 0 < g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) :=
    (Real.rpow_pos_of_pos zero_lt_two _).trans_le hA_ge
  have hAw_ge4 : (4 : ℝ) ≤ (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hA_ge
      (by positivity : (0 : ℝ) ≤ 1 / w)
    rw [← Real.rpow_mul zero_le_two, show 2 * w * (1 / w) = (2 : ℝ) by
      field_simp [hw_pos.ne']] at h1
    exact (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num).trans_le h1
  let u : ℕ := ⌊(g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w)⌋₊
  have hu_ge4 : 4 ≤ u := (Nat.le_floor_iff (by positivity)).2 (by exact_mod_cast hAw_ge4)
  have hu_le : (u : ℝ) ≤ (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) :=
    Nat.floor_le (by positivity)
  have hAw_lt : (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) < (u : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  let K : ℝ := 2 * a₂ * ((Real.log g) ^ (ℓ - 1) / g ^ (1 / T))
  let f₁ : LurothDigit → ℝ := fun d ↦ if d.1 ≤ u then K * ((d.1 : ℝ) ^ (2 - w / T))⁻¹ else 0
  let f₂ : LurothDigit → ℝ := fun d ↦ if u < d.1 then 1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1)) else 0
  have hsum_f₁ : Summable f₁ :=
    Summable.of_nonneg_of_le (fun d ↦ by dsimp [f₁, K]; split_ifs <;> positivity)
      (fun d ↦ by dsimp [f₁, K]; split_ifs; exacts [le_rfl, by positivity])
      ((hsum_p.comp_injective Subtype.val_injective).mul_left K)
  have hsum_f₂ : Summable f₂ :=
    Summable.of_nonneg_of_le
      (fun d ↦ by dsimp [f₂]; split_ifs; exacts [(lurothDigit_inv_pos d).le, le_rfl])
      (fun d ↦ by dsimp [f₂]; split_ifs; exacts [le_rfl, (lurothDigit_inv_pos d).le])
      summable_lurothDigit_inv
  have hpt : ∀ d : LurothDigit,
      (1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) * weightedTailSum (Fin.init t) (g / ((d.1 : ℝ) ^ w)) ≤
        f₁ d + f₂ d := fun d ↦ by
    have h2 : (2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast d.2
    have hd_pos : (0 : ℝ) < (d.1 : ℝ) := by linarith
    have hden : 0 < (d.1 : ℝ) * ((d.1 : ℝ) - 1) := by nlinarith
    by_cases hdu : d.1 ≤ u
    · dsimp [f₁, f₂]; rw [ite_eq_left hdu, ite_eq_right (not_lt.2 hdu), add_zero]
      have hdw_le : (d.1 : ℝ) ^ w ≤ g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) := by
        have h1 : (d.1 : ℝ) ≤ (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) :=
          (by exact_mod_cast hdu : (d.1 : ℝ) ≤ (u : ℝ)).trans hu_le
        have h2' := Real.rpow_le_rpow hd_pos.le h1 hw_pos.le
        rwa [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hw_pos.ne', Real.rpow_one] at h2'
      have hdw_pos : 0 < (d.1 : ℝ) ^ w := Real.rpow_pos_of_pos hd_pos w
      have hdiv_ge : (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s) ≤ g / (d.1 : ℝ) ^ w := by
        rw [le_div_iff₀ hdw_pos]
        linarith [(le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).1 hdw_le]
      have hdiv_gt1 : 1 < g / (d.1 : ℝ) ^ w :=
        (Real.one_lt_rpow one_lt_two hMs_pos).trans_le hdiv_ge
      have hlog_pow : (Real.log (g / (d.1 : ℝ) ^ w)) ^ (ℓ - 1) ≤ (Real.log g) ^ (ℓ - 1) :=
        pow_le_pow_left₀ (Real.log_nonneg hdiv_gt1.le)
          (Real.log_le_log (by positivity)
            (div_le_self hg_pos.le (Real.one_le_rpow (by linarith) hw_pos.le))) (ℓ - 1)
      have hrpow_div : (g / (d.1 : ℝ) ^ w) ^ (1 / T) = g ^ (1 / T) / (d.1 : ℝ) ^ (w / T) := by
        rw [Real.div_rpow hg_pos.le hdw_pos.le, ← Real.rpow_mul hd_pos.le, mul_one_div]
      have hfrac_le : 1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1)) ≤ 2 / (d.1 : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hden (by positivity)]; nlinarith
      have hrpow_comb : (d.1 : ℝ) ^ (w / T) / (d.1 : ℝ) ^ 2 = ((d.1 : ℝ) ^ (2 - w / T))⁻¹ := by
        rw [← Real.rpow_natCast (d.1 : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_sub hd_pos,
          ← Real.rpow_neg hd_pos.le]; congr 1; ring
      calc
        (1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) * weightedTailSum (Fin.init t) (g / ((d.1 : ℝ) ^ w))
          ≤ (2 / (d.1 : ℝ) ^ 2) *
              (a₂ * ((Real.log (g / (d.1 : ℝ) ^ w)) ^ (ℓ - 1) / (g / (d.1 : ℝ) ^ w) ^ (1 / T))) :=
            mul_le_mul hfrac_le (hhi_ih _ hdiv_ge) (weightedTailSum_nonneg _ _) (by positivity)
        _ ≤ (2 / (d.1 : ℝ) ^ 2) *
              (a₂ * ((Real.log g) ^ (ℓ - 1) / (g ^ (1 / T) / (d.1 : ℝ) ^ (w / T)))) := by
            rw [hrpow_div]; gcongr
        _ = K * ((d.1 : ℝ) ^ (w / T) / (d.1 : ℝ) ^ 2) := by
            dsimp [K]
            have hne1 : g ^ (1 / T) ≠ 0 := (Real.rpow_pos_of_pos hg_pos _).ne'
            have hne2 : (d.1 : ℝ) ^ (w / T) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
            have hne3 : (d.1 : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hne1, hne2, hne3]
        _ = K * ((d.1 : ℝ) ^ (2 - w / T))⁻¹ := by rw [hrpow_comb]
    · dsimp [f₁, f₂]; rw [ite_eq_right hdu, ite_eq_left (lt_of_not_ge hdu), zero_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (weightedTailSum_le_one (Fin.init t) (g / ((d.1 : ℝ) ^ w))) (lurothDigit_inv_pos d).le
  have hsum_f₁_le : (∑' d : LurothDigit, f₁ d) ≤
      2 * a₂ * (∑' n : ℕ, ((n : ℝ) ^ (2 - w / T))⁻¹) *
        ((Real.log g) ^ (ℓ - 1) / g ^ (1 / T)) := by
    have hle_all : (∑' d : LurothDigit, f₁ d) ≤
        K * ∑' d : LurothDigit, ((d.1 : ℝ) ^ (2 - w / T))⁻¹ := by
      rw [← tsum_mul_left]
      exact hsum_f₁.tsum_le_tsum
        (fun d ↦ by dsimp [f₁, K]; split_ifs; exacts [le_rfl, by positivity])
        ((hsum_p.comp_injective Subtype.val_injective).mul_left K)
    exact (hle_all.trans (mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj hsum_p (fun _ ↦ by positivity) Subtype.val_injective)
      (by dsimp [K]; positivity))).trans_eq (by dsimp [K]; ring)
  have hsum_f₂_le : (∑' d : LurothDigit, f₂ d) ≤
      (2 * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s / w) /
        (Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w))) ^ (ℓ - 1)) *
        ((Real.log g) ^ (ℓ - 1) / g ^ (1 / T)) := by
    rw [show (∑' d : LurothDigit, f₂ d) = 1 / (u : ℝ) from tsum_lurothDigit_gt (by omega)]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have h1u_le : 1 / (u : ℝ) ≤ 2 / (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have hAw_eq : (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) =
        g ^ (1 / w) / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s / w) := by
      rw [Real.div_rpow hg_pos.le (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_mul zero_le_two, mul_one_div]
    have hgw_ge : g ^ (1 / T) ≤ g ^ (1 / w) :=
      Real.rpow_le_rpow_of_exponent_le (hG₀_gt1.trans_le hg).le
        (one_div_le_one_div_of_le hw_pos hw_lt_T.le)
    have hpow_G₀ : (Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w))) ^ (ℓ - 1) ≤
        (Real.log g) ^ (ℓ - 1) := pow_le_pow_left₀ hlogG₀_pos.le hlogg_ge_G₀ (ℓ - 1)
    have hne : (Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w))) ^ (ℓ - 1) ≠ 0 := by
      positivity
    calc
      1 / (u : ℝ) ≤ 2 / (g / (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s)) ^ (1 / w) := h1u_le
      _ = 2 * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s / w) / g ^ (1 / w) := by
          rw [hAw_eq, div_div_eq_mul_div]
      _ ≤ 2 * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s / w) / g ^ (1 / T) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hg_pos _) hgw_ge
      _ = (2 * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * s / w) /
            (Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w))) ^ (ℓ - 1)) *
            ((Real.log ((2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * s + 2 * w))) ^ (ℓ - 1) /
              g ^ (1 / T)) := by
          rw [div_mul_div_comm, mul_comm _ (g ^ (1 / T)), mul_div_mul_right _ _ hne]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hpow_G₀ (Real.rpow_pos_of_pos hg_pos _).le) (by positivity)
  rw [weightedTailSum_snoc]
  have hsum_snoc := summable_snoc_terms t g
  rw [hw_eq] at hsum_snoc ⊢
  calc
    (∑' d : LurothDigit, (1 / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
        weightedTailSum (Fin.init t) (g / ((d.1 : ℝ) ^ w)))
      ≤ ∑' d : LurothDigit, (f₁ d + f₂ d) := hsum_snoc.tsum_le_tsum hpt (hsum_f₁.add hsum_f₂)
    _ = (∑' d : LurothDigit, f₁ d) + (∑' d : LurothDigit, f₂ d) := hsum_f₁.tsum_add hsum_f₂
    _ ≤ _ := by linarith [add_le_add hsum_f₁_le hsum_f₂_le]

private lemma exists_weightedTailSum_bounds_succ :
    ∀ (M : ℕ) {t : Fin (M + 1) → ℝ}, (∀ i, 0 < t i) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ g : ℝ, (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * minWeight t) ≤ g →
          c₁ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) ≤
            weightedTailSum t g ∧
          weightedTailSum t g ≤
            c₂ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t))
  | 0, t, ht =>
    exists_weightedTailSum_bounds_of_eq ht
      (le_antisymm (maxWeightCount_le t) (one_le_maxWeightCount t))
  | M + 1, t, ht => by
    by_cases heq : maxWeightCount t = M + 2
    · exact exists_weightedTailSum_bounds_of_eq ht heq
    · obtain ⟨i₀, hi₀⟩ := exists_eq_minWeight t
      let σ : Fin (M + 2) ≃ Fin (M + 2) := Equiv.swap i₀ (Fin.last (M + 1))
      let t' : Fin (M + 2) → ℝ := t ∘ σ
      have ht' : ∀ i, 0 < t' i := fun i ↦ ht (σ i)
      have hmin_eq : minWeight t' = minWeight t := minWeight_comp_equiv t σ
      have hmax_eq : maxWeight t' = maxWeight t := maxWeight_comp_equiv t σ
      have hcnt_eq : maxWeightCount t' = maxWeightCount t := maxWeightCount_comp_equiv t σ
      have hlast_min : t' (Fin.last (M + 1)) = minWeight t' := by
        rw [hmin_eq]; simp [t', σ, hi₀]
      have hlast_lt : t' (Fin.last (M + 1)) < maxWeight t' :=
        lt_of_le_of_ne (le_maxWeight t' _) fun hmax_last ↦ heq <| by
          rw [← hcnt_eq, maxWeightCount_eq_iff_forall_eq]
          exact fun i ↦ le_antisymm (le_maxWeight t' i) (hmax_last ▸ hlast_min ▸ minWeight_le t' i)
      let t₀ : Fin (M + 1) → ℝ := Fin.init t'
      have ht₀ : ∀ j, 0 < t₀ j := fun j ↦ ht' j.castSucc
      have hmax₀ : maxWeight t₀ = maxWeight t' := by
        refine le_antisymm
          (let ⟨j, hj⟩ := exists_eq_maxWeight t₀; hj ▸ le_maxWeight t' j.castSucc) ?_
        obtain ⟨i, hi⟩ := exists_eq_maxWeight t'
        refine Fin.lastCases (fun hlast ↦ absurd (hlast ▸ hlast_lt) (lt_irrefl _))
          (fun j hj ↦ hj ▸ le_maxWeight t₀ j) i hi
      have hcnt₀ : maxWeightCount t₀ = maxWeightCount t' := by
        rw [maxWeightCount_def, maxWeightCount_def, hmax₀]
        refine Finset.card_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ by simpa [t₀, Fin.init] using hj)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Fin.lastCases (fun hlast ↦ absurd (hlast ▸ hlast_lt) (lt_irrefl _))
          (fun j hj ↦ ⟨j, by simp [t₀, Fin.init, hj], rfl⟩) i hi
      obtain ⟨a₁, a₂, ha₁_pos, ha₁_le_a₂, ha⟩ := exists_weightedTailSum_bounds_succ M ht₀
      have hT_pos : 0 < maxWeight t' := maxWeight_pos ht'
      have hw_pos : 0 < t' (Fin.last (M + 1)) := ht' (Fin.last (M + 1))
      have hs_pos : 0 < minWeight t₀ := minWeight_pos ht₀
      let G₀ : ℝ :=
        (2 : ℝ) ^ (2 * ((M + 1 : ℕ) : ℝ) * minWeight t₀ + 2 * t' (Fin.last (M + 1)))
      let B₀ : ℝ := (2 : ℝ) ^ (((M + 2 : ℕ) : ℝ) * t' (Fin.last (M + 1)))
      have hG₀_gt1 : 1 < G₀ := Real.one_lt_rpow one_lt_two (by positivity)
      have hG₀_pos : 0 < G₀ := zero_lt_one.trans hG₀_gt1
      have hB₀_gt1 : 1 < B₀ := Real.one_lt_rpow one_lt_two (by positivity)
      have hB₀_pos : 0 < B₀ := zero_lt_one.trans hB₀_gt1
      have hlogB₀_pos : 0 < Real.log B₀ := Real.log_pos hB₀_gt1
      let c₁_lg : ℝ := a₁ / (2 : ℝ) ^ (maxWeightCount t')
      let c₂_lg : ℝ :=
        2 * a₂ * (∑' n : ℕ, ((n : ℝ) ^ (2 - t' (Fin.last (M + 1)) / maxWeight t'))⁻¹) +
          2 * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * minWeight t₀ / t' (Fin.last (M + 1))) /
            (Real.log G₀) ^ (maxWeightCount t' - 1)
      let c₁_sm : ℝ := c₁_lg * (B₀ / G₀) ^ (1 / maxWeight t')
      let c₂_sm : ℝ := G₀ ^ (1 / maxWeight t') / (Real.log B₀) ^ (maxWeightCount t' - 1)
      let c₁ : ℝ := min c₁_lg c₁_sm
      let c₂ : ℝ := max c₂_lg c₂_sm
      have hlo_lg : ∀ g : ℝ, G₀ ≤ g →
          c₁_lg * ((Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t')) ≤
            weightedTailSum t' g := fun g hg ↦
        weightedTailSum_step_large_lower rfl hT_pos hw_pos hs_pos ha₁_pos
          (one_le_maxWeightCount t')
          (fun h hh ↦ by simpa only [hcnt₀, hmax₀] using (ha h hh).1) hg
      have hhi_lg : ∀ g : ℝ, G₀ ≤ g →
          weightedTailSum t' g ≤
            c₂_lg * ((Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t')) := fun g hg ↦
        weightedTailSum_step_large_upper rfl hw_pos hlast_lt hs_pos (ha₁_pos.trans_le ha₁_le_a₂)
          (fun h hh ↦ by simpa only [hcnt₀, hmax₀] using (ha h hh).2) hg
      have hbounds : ∀ g : ℝ, (2 : ℝ) ^ (((M + 2 : ℕ) : ℝ) * minWeight t) ≤ g →
          c₁ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) ≤
            weightedTailSum t g ∧
          weightedTailSum t g ≤
            c₂ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) := by
        intro g hg
        rw [← hmin_eq, ← hlast_min] at hg
        rw [← hcnt_eq, ← hmax_eq, ← weightedTailSum_comp_equiv t σ g]
        have hg_pos : 0 < g := hB₀_pos.trans_le hg
        have hlogg_pos : 0 < Real.log g := Real.log_pos (hB₀_gt1.trans_le hg)
        by_cases hG : G₀ ≤ g
        · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hlo_lg g hG),
            (hhi_lg g hG).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
        · have hg_le_G₀ : g ≤ G₀ := le_of_not_ge hG
          have hlogG₀_pos : 0 < Real.log G₀ := Real.log_pos hG₀_gt1
          constructor
          · have hfrac_le : (Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t') ≤
                (Real.log G₀) ^ (maxWeightCount t' - 1) / B₀ ^ (1 / maxWeight t') :=
              div_le_div₀ (by positivity)
                (pow_le_pow_left₀ hlogg_pos.le (Real.log_le_log hg_pos hg_le_G₀) _)
                (Real.rpow_pos_of_pos hB₀_pos _) (Real.rpow_le_rpow hB₀_pos.le hg (by positivity))
            calc
              c₁ * ((Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t'))
                ≤ c₁_sm * ((Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t')) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
              _ ≤ c₁_sm * ((Real.log G₀) ^ (maxWeightCount t' - 1) / B₀ ^ (1 / maxWeight t')) :=
                  mul_le_mul_of_nonneg_left hfrac_le (by dsimp [c₁_sm, c₁_lg]; positivity)
              _ = c₁_lg * ((Real.log G₀) ^ (maxWeightCount t' - 1) / G₀ ^ (1 / maxWeight t')) := by
                  dsimp [c₁_sm]
                  rw [Real.div_rpow hB₀_pos.le hG₀_pos.le, mul_assoc, div_mul_div_comm,
                    mul_comm (G₀ ^ _), mul_div_mul_left _ _ (Real.rpow_pos_of_pos hB₀_pos _).ne']
              _ ≤ weightedTailSum t' G₀ := hlo_lg G₀ le_rfl
              _ ≤ weightedTailSum t' g := weightedTailSum_anti t' hg_le_G₀
          · have hfrac_ge : (Real.log B₀) ^ (maxWeightCount t' - 1) / G₀ ^ (1 / maxWeight t') ≤
                (Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t') :=
              div_le_div₀ (by positivity)
                (pow_le_pow_left₀ hlogB₀_pos.le (Real.log_le_log hB₀_pos hg) _)
                (Real.rpow_pos_of_pos hg_pos _)
                (Real.rpow_le_rpow hg_pos.le hg_le_G₀ (by positivity))
            calc
              weightedTailSum t' g ≤ 1 := weightedTailSum_le_one t' g
              _ = c₂_sm * ((Real.log B₀) ^ (maxWeightCount t' - 1) / G₀ ^ (1 / maxWeight t')) := by
                  dsimp [c₂_sm]
                  rw [div_mul_div_comm, mul_comm ((Real.log B₀) ^ _),
                    div_self (mul_ne_zero (Real.rpow_pos_of_pos hG₀_pos _).ne' (by positivity))]
              _ ≤ c₂_sm * ((Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t')) :=
                  mul_le_mul_of_nonneg_left hfrac_ge (by dsimp [c₂_sm]; positivity)
              _ ≤ c₂ * ((Real.log g) ^ (maxWeightCount t' - 1) / g ^ (1 / maxWeight t')) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hc₁_pos : 0 < c₁ :=
        lt_min (by dsimp [c₁_lg]; positivity) (by dsimp [c₁_sm, c₁_lg]; positivity)
      have hc₁_le_c₂ : c₁ ≤ c₂ := by
        obtain ⟨hlo, hhi⟩ := hbounds ((2 : ℝ) ^ (((M + 2 : ℕ) : ℝ) * minWeight t)) le_rfl
        have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (((M + 2 : ℕ) : ℝ) * minWeight t)) :=
          Real.log_pos (Real.one_lt_rpow one_lt_two (mul_pos (by positivity) (minWeight_pos ht)))
        exact le_of_mul_le_mul_right (hlo.trans hhi) (by positivity)
      exact ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, hbounds⟩

end WeightedTailAux

/-- Weighted discrete Lüroth tail sum asymptotics (Lemma 3.4): for every $m \ge 1$ and positive
weight tuple $\mathbf{t} \in \mathbb{R}_{>0}^m$, there exist $0 < c_1 \le c_2$ such that for all
$g \ge 2^{m \min(\mathbf{t})}$,
$c_1 \frac{(\log g)^{\ell(\mathbf{t}) - 1}}{g^{1 / \max(\mathbf{t})}} \le S_m(\mathbf{t}; g) \le
c_2 \frac{(\log g)^{\ell(\mathbf{t}) - 1}}{g^{1 / \max(\mathbf{t})}}$. -/
theorem exists_weightedTailSum_bounds {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : ∀ i, 0 < t i) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ g : ℝ, (2 : ℝ) ^ ((m : ℝ) * minWeight t) ≤ g →
        c₁ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) ≤
          weightedTailSum t g ∧
        weightedTailSum t g ≤
          c₂ * ((Real.log g) ^ (maxWeightCount t - 1) / g ^ (1 / maxWeight t)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (NeZero.one_le (n := m))
  exact exists_weightedTailSum_bounds_succ M ht

end Papers.arxiv_2306_06886
end
