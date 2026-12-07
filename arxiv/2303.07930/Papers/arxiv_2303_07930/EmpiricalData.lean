module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Dobson, "Models, metrics, and their
   formulas for typical electric power system resilience events", arXiv:2303.07930 (v2),
   https://arxiv.org/abs/2303.07930, DOI: https://doi.org/10.1109/TPWRS.2023.3300125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Area Metric for Empirical Outage and Restore Data

Formalizes Section IV of Dobson (`arXiv:2303.07930v2`), deriving exact area formulas for empirical
step-function outage, restore, and performance curves in terms of outage/restore times, repair
permutations, equal-quantity averages, and independent random outage quantities.

## Main definitions

* `Papers.«arxiv-2303.07930».empiricalOutages`: empirical step function
  $O(t) = \sum_{k : o_k \le t} c_k$.
* `Papers.«arxiv-2303.07930».empiricalRestores`: empirical step function
  $R(t) = \sum_{k : r_k \le t} c_{\pi(k)}$.
* `Papers.«arxiv-2303.07930».empiricalPerformance`: empirical performance curve
  $P(t) = R(t) - O(t)$.
* `Papers.«arxiv-2303.07930».empiricalArea`: area metric $A = -\int_0^\infty P(t)\,dt$.
* `Papers.«arxiv-2303.07930».empiricalRepairTime`: component repair time
  $\rho_i = r_{\pi^{-1}(i)} - o_i$.
* `Papers.«arxiv-2303.07930».empiricalMeanTime`: empirical arithmetic mean $\frac{1}{n}\sum_i x_i$.

## Main results

* `Papers.«arxiv-2303.07930».empiricalArea_eq_sum_sub`:
  $A = \sum_{i=1}^n (c_{\pi(i)} r_i - c_i o_i)$ (Equation `(Adiscrete)`).
* `Papers.«arxiv-2303.07930».empiricalArea_eq_sum_repair`:
  $A = \sum_{i=1}^n c_i \rho_i$ (Equation `(Adiscreterepair)`).
* `Papers.«arxiv-2303.07930».empiricalArea_mean_qty`:
  $A_{\overline{c}} = n\overline{c}(\overline{r} - \overline{o}) = n_c\overline{\rho}$
  and $A_{\overline{c}} = n_c(\overline{r} - \overline{o})$ (Equation `(A1discrete)`).
* `Papers.«arxiv-2303.07930».empiricalArea_expectation_indep`:
  $\mathbb{E}[A] = n\overline{c}(\mathbb{E}[\overline{r}] - \mathbb{E}[\overline{o}]) =
  n\overline{c}\,\mathbb{E}[\overline{\rho}]$ for independent random outage quantities with mean
  $\overline{c}$ (Equation `(311)`).

## Source correspondence

* `relatemetricsARXIV2.tex` (`arXiv:2303.07930v2`), Section IV,
  Equations `(cumulativeoutages)`, `(285)`, `(Adiscrete)`, `(Adiscreterepair)`, `(A1discrete)`,
  and `(311)`.
-/

public section

open MeasureTheory Set Finset BigOperators ProbabilityTheory

namespace Papers.arxiv_2303_07930

/-- Empirical cumulative outaged quantity $O(t) = \sum_{k : o_k \le t} c_k$. -/
noncomputable def empiricalOutages {n : ℕ} (o c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ univ.filter (fun k ↦ o k ≤ t), c k

/-- Empirical cumulative restored quantity $R(t) = \sum_{k : r_k \le t} c_{\pi(k)}$
under restore permutation $\pi$. -/
noncomputable def empiricalRestores {n : ℕ} (r c : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (t : ℝ) : ℝ :=
  ∑ k ∈ univ.filter (fun k ↦ r k ≤ t), c (π k)

/-- Empirical performance curve $P(t) = R(t) - O(t)$. -/
noncomputable def empiricalPerformance {n : ℕ} (o r c : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (t : ℝ) : ℝ :=
  empiricalRestores r c π t - empiricalOutages o c t

/-- Area metric $A = -\int_0^\infty P(t)\,dt$ of the empirical performance curve. -/
noncomputable def empiricalArea {n : ℕ} (o r c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  -∫ t in Ioi 0, empiricalPerformance o r c π t

/-- Component repair duration $\rho_i = r_{\pi^{-1}(i)} - o_i$ for outage `i`. -/
def empiricalRepairTime {n : ℕ} (o r : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  r (π.symm i) - o i

/-- Arithmetic mean $\frac{1}{n}\sum_{i=1}^n x_i$ of an `n`-tuple of real numbers. -/
noncomputable def empiricalMeanTime {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / n

section EmpiricalAPI

@[simp]
lemma empiricalPerformance_apply {n : ℕ} (o r c : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (t : ℝ) :
    empiricalPerformance o r c π t = empiricalRestores r c π t - empiricalOutages o c t := by
  unfold empiricalPerformance; rfl

@[simp]
lemma empiricalRepairTime_apply {n : ℕ} (o r : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    empiricalRepairTime o r π i = r (π.symm i) - o i := by
  unfold empiricalRepairTime; rfl

lemma empiricalMeanTime_def {n : ℕ} (x : Fin n → ℝ) :
    empiricalMeanTime x = (∑ i : Fin n, x i) / n := by
  unfold empiricalMeanTime; rfl

lemma empiricalOutages_eq_sum_indicator {n : ℕ} (o c : Fin n → ℝ) (t : ℝ) :
    empiricalOutages o c t = ∑ k : Fin n, (Ici (o k)).indicator (fun _ ↦ c k) t := by
  classical
  rw [empiricalOutages, sum_filter]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : o k ≤ t
  · simp [hk]
  · simp [hk]

lemma empiricalRestores_eq_sum_indicator {n : ℕ} (r c : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (t : ℝ) :
    empiricalRestores r c π t = ∑ k : Fin n, (Ici (r k)).indicator (fun _ ↦ c (π k)) t :=
  empiricalOutages_eq_sum_indicator r (fun k ↦ c (π k)) t

lemma empiricalOutages_eq_sum_of_ge {n : ℕ} (o c : Fin n → ℝ) {t : ℝ}
    (ht : ∀ k : Fin n, o k ≤ t) :
    empiricalOutages o c t = ∑ k : Fin n, c k := by
  classical
  rw [empiricalOutages, filter_true_of_mem]
  intro k _
  exact ht k

lemma empiricalRestores_eq_sum_of_ge {n : ℕ} (r c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {t : ℝ}
    (ht : ∀ k : Fin n, r k ≤ t) :
    empiricalRestores r c π t = ∑ k : Fin n, c k := by
  rw [empiricalRestores_eq_sum_indicator]
  have h1 : (∑ k : Fin n, (Ici (r k)).indicator (fun _ ↦ c (π k)) t) = ∑ k : Fin n, c (π k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    exact indicator_of_mem (show t ∈ Ici (r k) from ht k) _
  rw [h1]
  exact Equiv.sum_comp π c

lemma empiricalArea_eq_integral_sub {n : ℕ} (o r c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    empiricalArea o r c π = ∫ t in Ioi 0, (empiricalOutages o c t - empiricalRestores r c π t) := by
  rw [empiricalArea, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [neg_sub]

private lemma integrable_finset_sum' {ι α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_Ioc_indicator_Ici {a T : ℝ} (w : ℝ) :
    IntegrableOn ((Ici a).indicator (fun _ ↦ w)) (Ioc 0 T) := by
  rw [← integrable_indicator_iff measurableSet_Ioc, indicator_indicator,
    integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ici)]
  exact (integrableOn_const (by simp)).mono_set inter_subset_left

private lemma integral_Ioc_indicator_Ici {a T : ℝ} (ha : 0 ≤ a) (hT : a ≤ T) (w : ℝ) :
    ∫ t in Ioc 0 T, (Ici a).indicator (fun _ ↦ w) t = w * (T - a) := by
  rw [← integral_indicator measurableSet_Ioc, indicator_indicator]
  by_cases ha0 : a = 0
  · subst ha0
    have hinter : Ioc 0 T ∩ Ici (0 : ℝ) = Ioc 0 T :=
      inter_eq_left.mpr fun _ hx ↦ hx.1.le
    rw [hinter, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hT, sub_zero, mul_comm]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hinter : Ioc 0 T ∩ Ici a = Icc a T := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ha_pos.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [hinter, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hT, mul_comm]

/-- Equation `(Adiscrete)`: for non-negative outage and restore times, the empirical performance
area equals $A = \sum_{i=1}^n (c_{\pi(i)} r_i - c_i o_i)$. -/
theorem empiricalArea_eq_sum_sub {n : ℕ} (o r c : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (ho : ∀ i : Fin n, 0 ≤ o i) (hr : ∀ i : Fin n, 0 ≤ r i) :
    empiricalArea o r c π = ∑ i : Fin n, (c (π i) * r i - c i * o i) := by
  rw [empiricalArea_eq_integral_sub]
  by_cases hn : n = 0
  · subst hn
    simp only [empiricalOutages, empiricalRestores, univ_eq_empty, filter_empty, sum_empty,
      sub_self, integral_zero]
  · have hne : (univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
    let T : ℝ := univ.sup' hne (fun i : Fin n ↦ max (o i) (r i))
    have hT_o : ∀ i : Fin n, o i ≤ T := fun i ↦
      (le_max_left _ _).trans (le_sup' (fun j : Fin n ↦ max (o j) (r j)) (mem_univ i))
    have hT_r : ∀ i : Fin n, r i ≤ T := fun i ↦
      (le_max_right _ _).trans (le_sup' (fun j : Fin n ↦ max (o j) (r j)) (mem_univ i))
    rcases hne with ⟨i₀, _⟩
    have hT_nonneg : 0 ≤ T := (ho i₀).trans (hT_o i₀)
    have hint_O : IntegrableOn (empiricalOutages o c) (Ioc 0 T) := by
      have heq : empiricalOutages o c =
          fun t ↦ ∑ k : Fin n, (Ici (o k)).indicator (fun _ ↦ c k) t :=
        funext (empiricalOutages_eq_sum_indicator o c)
      rw [heq]
      exact integrable_finset_sum' univ fun i _ ↦ integrableOn_Ioc_indicator_Ici (c i)
    have hint_R : IntegrableOn (empiricalRestores r c π) (Ioc 0 T) := by
      have heq : empiricalRestores r c π =
          fun t ↦ ∑ k : Fin n, (Ici (r k)).indicator (fun _ ↦ c (π k)) t :=
        funext (empiricalRestores_eq_sum_indicator r c π)
      rw [heq]
      exact integrable_finset_sum' univ fun i _ ↦ integrableOn_Ioc_indicator_Ici (c (π i))
    have htail_zero : ∀ t ∈ Ioi T, empiricalOutages o c t - empiricalRestores r c π t = 0 := by
      intro t ht
      have hge_o : ∀ i, o i ≤ t := fun i ↦ (hT_o i).trans ht.le
      have hge_r : ∀ i, r i ≤ t := fun i ↦ (hT_r i).trans ht.le
      rw [empiricalOutages_eq_sum_of_ge o c hge_o, empiricalRestores_eq_sum_of_ge r c π hge_r,
        sub_self]
    have hint_tail : IntegrableOn (fun t ↦ empiricalOutages o c t - empiricalRestores r c π t)
        (Ioi T) :=
      (integrableOn_zero).congr_fun (fun t ht ↦ (htail_zero t ht).symm) measurableSet_Ioi
    have hsub_int : ∫ t in Ioc 0 T ∪ Ioi T,
        (empiricalOutages o c t - empiricalRestores r c π t) =
        (∫ t in Ioc 0 T, (empiricalOutages o c t - empiricalRestores r c π t)) +
        ∫ t in Ioi T, (empiricalOutages o c t - empiricalRestores r c π t) :=
      setIntegral_union (f := fun t ↦ empiricalOutages o c t - empiricalRestores r c π t)
        Ioc_disjoint_Ioi_same measurableSet_Ioi (hint_O.sub hint_R) hint_tail
    rw [← Ioc_union_Ioi_eq_Ioi hT_nonneg, hsub_int,
      setIntegral_eq_zero_of_forall_eq_zero htail_zero, add_zero,
      integral_sub hint_O hint_R]
    simp_rw [empiricalOutages_eq_sum_indicator]
    rw [integral_finset_sum' univ fun i _ ↦ integrableOn_Ioc_indicator_Ici (c i)]
    simp_rw [empiricalRestores_eq_sum_indicator]
    rw [integral_finset_sum' univ fun i _ ↦ integrableOn_Ioc_indicator_Ici (c (π i))]
    simp_rw [integral_Ioc_indicator_Ici (ho _) (hT_o _) _,
      integral_Ioc_indicator_Ici (hr _) (hT_r _) _]
    have hsum_c : ∑ i : Fin n, c (π i) * T = ∑ i : Fin n, c i * T :=
      Equiv.sum_comp π (fun j ↦ c j * T)
    calc (∑ i : Fin n, c i * (T - o i)) - ∑ i : Fin n, c (π i) * (T - r i)
      _ = (∑ i : Fin n, c i * T - ∑ i : Fin n, c i * o i) -
            (∑ i : Fin n, c (π i) * T - ∑ i : Fin n, c (π i) * r i) := by
          simp [mul_sub, sum_sub_distrib]
      _ = ∑ i : Fin n, c (π i) * r i - ∑ i : Fin n, c i * o i := by
          rw [hsum_c]
          ring
      _ = ∑ i : Fin n, (c (π i) * r i - c i * o i) := by
          rw [← sum_sub_distrib]

/-- Equation `(Adiscreterepair)`: expressing the empirical performance area in terms of component
repair durations $\rho_i = r_{\pi^{-1}(i)} - o_i$, namely $A = \sum_{i=1}^n c_i \rho_i$. -/
theorem empiricalArea_eq_sum_repair {n : ℕ} (o r c : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (ho : ∀ i : Fin n, 0 ≤ o i) (hr : ∀ i : Fin n, 0 ≤ r i) :
    empiricalArea o r c π = ∑ i : Fin n, c i * empiricalRepairTime o r π i := by
  rw [empiricalArea_eq_sum_sub o r c π ho hr, sum_sub_distrib]
  have hperm : ∑ i : Fin n, c (π i) * r i = ∑ j : Fin n, c j * r (π.symm j) := by
    have h := Equiv.sum_comp π (fun j ↦ c j * r (π.symm j))
    simp only [Equiv.symm_apply_apply] at h
    exact h
  rw [hperm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [mul_sub]

/-- Equal-quantity specialization $A_x = x \sum_{i=1}^n (r_i - o_i)$ when
$c_1 = \dots = c_n = x$. -/
theorem empiricalArea_const_qty {n : ℕ} (o r : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (ho : ∀ i : Fin n, 0 ≤ o i) (hr : ∀ i : Fin n, 0 ≤ r i) (x : ℝ) :
    empiricalArea o r (fun _ ↦ x) π = x * ∑ i : Fin n, (r i - o i) := by
  rw [empiricalArea_eq_sum_sub o r (fun _ ↦ x) π ho hr, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sub]

/-- Equation `(A1discrete)`: when each outage affects the mean quantity $\overline{c} = n_c / n$
($n > 0$), $A_{\overline{c}} = n\overline{c}(\overline{r} - \overline{o}) = n_c\overline{\rho}$
and $A_{\overline{c}} = n_c(\overline{r} - \overline{o})$. -/
theorem empiricalArea_mean_qty {n : ℕ} (hn : 0 < n) (o r : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (ho : ∀ i : Fin n, 0 ≤ o i) (hr : ∀ i : Fin n, 0 ≤ r i) (nc : ℝ) :
    let cBar := nc / n
    empiricalArea o r (fun _ ↦ cBar) π =
      n * cBar * (empiricalMeanTime r - empiricalMeanTime o) ∧
    empiricalArea o r (fun _ ↦ cBar) π =
      nc * (empiricalMeanTime r - empiricalMeanTime o) ∧
    empiricalArea o r (fun _ ↦ cBar) π =
      nc * empiricalMeanTime (empiricalRepairTime o r π) := by
  intro cBar
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnc_eq : (n : ℝ) * cBar = nc := mul_div_cancel₀ nc hn_ne
  have hbase : empiricalArea o r (fun _ ↦ cBar) π =
      nc * (empiricalMeanTime r - empiricalMeanTime o) := by
    rw [empiricalArea_const_qty o r π ho hr cBar, sum_sub_distrib, empiricalMeanTime_def,
      empiricalMeanTime_def, ← sub_div, mul_comm cBar]
    dsimp only [cBar]
    ring
  have hmean_rho : empiricalMeanTime (empiricalRepairTime o r π) =
      empiricalMeanTime r - empiricalMeanTime o := by
    simp only [empiricalMeanTime_def, empiricalRepairTime_apply, sum_sub_distrib,
      Equiv.sum_comp π.symm r, sub_div]
  refine ⟨?_, hbase, ?_⟩
  · rw [hnc_eq, hbase]
  · rw [hmean_rho, hbase]

/-- Equation `(311)`: when random outage quantities $C_1, \dots, C_n$ have common expectation
$\overline{c}$ and are independent of the random repair times $\rho_i = R_{\Pi^{-1}(i)} - O_i$,
expected area satisfies
$\mathbb{E}[A] = n\overline{c}(\mathbb{E}[\overline{r}] - \mathbb{E}[\overline{o}]) =
n\overline{c}\,\mathbb{E}[\overline{\rho}]$. -/
theorem empiricalArea_expectation_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ}
    (O R C : Ω → Fin n → ℝ) (perm : Ω → Equiv.Perm (Fin n)) (cBar : ℝ)
    (ho : ∀ ω i, 0 ≤ O ω i) (hr : ∀ ω i, 0 ≤ R ω i)
    (hintC : ∀ i : Fin n, Integrable (fun ω ↦ C ω i) P)
    (hmeanC : ∀ i : Fin n, ∫ ω, C ω i ∂P = cBar)
    (hintO : ∀ i : Fin n, Integrable (fun ω ↦ O ω i) P)
    (hintR : ∀ i : Fin n, Integrable (fun ω ↦ R ω ((perm ω).symm i)) P)
    (hindep : ∀ i : Fin n, IndepFun (fun ω ↦ C ω i)
      (fun ω ↦ empiricalRepairTime (O ω) (R ω) (perm ω) i) P) :
    (∫ ω, empiricalArea (O ω) (R ω) (C ω) (perm ω) ∂P) =
      n * cBar * ((∫ ω, empiricalMeanTime (R ω) ∂P) - (∫ ω, empiricalMeanTime (O ω) ∂P)) ∧
    (∫ ω, empiricalArea (O ω) (R ω) (C ω) (perm ω) ∂P) =
      n * cBar * (∫ ω, empiricalMeanTime (empiricalRepairTime (O ω) (R ω) (perm ω)) ∂P) := by
  have hint_rho : ∀ i : Fin n,
      Integrable (fun ω ↦ empiricalRepairTime (O ω) (R ω) (perm ω) i) P := fun i ↦
    (hintR i).sub (hintO i)
  have hint_prod : ∀ i : Fin n,
      Integrable (fun ω ↦ C ω i * empiricalRepairTime (O ω) (R ω) (perm ω) i) P := fun i ↦
    (hindep i).integrable_mul (hintC i) (hint_rho i)
  have h1 : (∫ ω, empiricalArea (O ω) (R ω) (C ω) (perm ω) ∂P) =
      n * cBar * (∫ ω, empiricalMeanTime (empiricalRepairTime (O ω) (R ω) (perm ω)) ∂P) := by
    simp_rw [empiricalArea_eq_sum_repair _ _ _ _ (ho _) (hr _)]
    rw [integral_finset_sum' univ fun i _ ↦ hint_prod i]
    have hterm : ∀ i : Fin n,
        (∫ ω, C ω i * empiricalRepairTime (O ω) (R ω) (perm ω) i ∂P) =
          cBar * ∫ ω, empiricalRepairTime (O ω) (R ω) (perm ω) i ∂P := by
      intro i
      have hmul := (hindep i).integral_mul_eq_mul_integral (hintC i).aestronglyMeasurable
        (hint_rho i).aestronglyMeasurable
      simpa [hmeanC i] using hmul
    simp_rw [hterm, ← mul_sum, ← integral_finset_sum' univ fun i _ ↦ hint_rho i]
    simp only [empiricalMeanTime_def, integral_div, ← mul_div_assoc]
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
  have h2 : (∫ ω, empiricalMeanTime (empiricalRepairTime (O ω) (R ω) (perm ω)) ∂P) =
      (∫ ω, empiricalMeanTime (R ω) ∂P) - (∫ ω, empiricalMeanTime (O ω) ∂P) := by
    have heq_fn : (fun ω ↦ empiricalMeanTime (empiricalRepairTime (O ω) (R ω) (perm ω))) =
        fun ω ↦ empiricalMeanTime (R ω) - empiricalMeanTime (O ω) := by
      ext ω
      simp only [empiricalMeanTime_def, empiricalRepairTime_apply, sum_sub_distrib,
        Equiv.sum_comp (perm ω).symm (R ω), sub_div]
    have hint_meanR : Integrable (fun ω ↦ empiricalMeanTime (R ω)) P := by
      have heqR : (fun ω ↦ empiricalMeanTime (R ω)) =
          fun ω ↦ (∑ i : Fin n, R ω ((perm ω).symm i)) / n := by
        ext ω
        simp only [empiricalMeanTime_def, Equiv.sum_comp (perm ω).symm (R ω)]
      rw [heqR]
      exact (integrable_finset_sum' univ fun i _ ↦ hintR i).div_const _
    have hint_meanO : Integrable (fun ω ↦ empiricalMeanTime (O ω)) P :=
      (integrable_finset_sum' univ fun i _ ↦ hintO i).div_const _
    rw [heq_fn, integral_sub hint_meanR hint_meanO]
  exact ⟨by rw [h1, h2], h1⟩

end EmpiricalAPI

end Papers.arxiv_2303_07930
