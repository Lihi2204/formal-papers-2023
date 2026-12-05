module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.IsotonicRegression
public import Papers.arxiv_2303_17988.KernelAnalysis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothed Least Squares Estimator and Boundary Corrections

This module formalizes the Smoothed Least Squares Estimator (SLSE), its exact jump-sum and
derivative identities, uniform deterministic bounds, joint measurability, and the boundary-corrected
quadratic Taylor extensions from Section 2 of Groeneboom and Jongbloed (arXiv:2303.17988v1).

## Main declarations

- **Interior SLSE, jump-sum representation, monotonicity, and derivatives**:
  `Papers.arxiv_2303_17988.slseInterior`, `slseInterior_eq_sum`,
  `monotone_slseInterior`, `le_slseInterior_of_le`, `slseInterior_le_of_le`,
  `abs_slseInterior_le_max_abs`, `slseDeriv`, `slseDeriv2`, `hasDerivAt_slseInterior`,
  `hasDerivAt_slseDeriv`, `deriv_slseInterior_eq`, `deriv_deriv_slseInterior_eq`,
  `slseDeriv_eq_integral`, `slseDeriv2_eq_integral`, `abs_slseDeriv_le`, `abs_slseDeriv2_le`,
  `measurable_slseInterior_eval`, `measurable_slseDeriv_eval`, `measurable_slseDeriv2_eval`.
- **Boundary-corrected SLSE and eq. (8) erratum witness**:
  `Papers.arxiv_2303_17988.slse`, `slse_eq_slseInterior_of_mem_Icc`,
  `continuous_slse`, `abs_slse_le_of_abs_le`, `measurable_slse_eval`,
  `measurable_slse_apply_coord`, `slseLiteralRight`, `slseLiteralRight_ne_slseInterior_witness`.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:smoot_est}`, eq. (3) `\label{def_SLSE}` and eq. (5) `\label{SLSE_as_sum}`:
  `slseInterior`, `slseInterior_eq_sum`, `monotone_slseInterior`.
- Section `\ref{section:smoot_est}`, eq. (7) `\label{SMLE2}` and eq. (8) `\label{SMLE3}`: `slse`,
  `continuous_slse`, `slseLiteralRight`, `slseLiteralRight_ne_slseInterior_witness`.
- Section `\ref{section:appendix}`, proof of Lemma `\ref{lemma:bias_term}` (line 882):
  `slseDeriv_eq_integral`, `slseDeriv2_eq_integral`.

## Formalization Notes

In Section `\ref{section:smoot_est}`, eq. (8) (`\label{SMLE3}`, line 200), the paper prints
$\widetilde{f}_{nh}(h)$ instead of $\widetilde{f}_{nh}(1 - h)$ as the constant term of the
right-boundary Taylor expansion for $t \in [1 - h, 1]$. We formalize the repaired continuous
estimator in `slse` and witness the jump discontinuity of the literal formula in
`slseLiteralRight_ne_slseInterior_witness`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace Papers.arxiv_2303_17988

open ProbabilityTheory


/-! ### Private auxiliary lemmas -/

section Helpers

variable {n : ℕ}

private lemma sum_diff_fin_succ : ∀ (m : ℕ) (v : Fin (m + 1) → ℝ),
    ∑ k : Fin m, (v k.succ - v k.castSucc) = v (Fin.last m) - v 0
  | 0, _ => by simp
  | m + 1, v => by
    rw [Fin.sum_univ_castSucc]
    have hih := sum_diff_fin_succ m (fun i : Fin (m + 1) ↦ v i.castSucc)
    have hcongr : ∑ i : Fin m, (v i.castSucc.succ - v i.castSucc.castSucc) =
        ∑ i : Fin m, (v i.succ.castSucc - v i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, hih]
    change v (Fin.last m).castSucc - v 0 + (v (Fin.last (m + 1)) - v (Fin.last m).castSucc) = _
    ring

private lemma sum_diff_fin (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) =
      v ⟨n - 1, by omega⟩ - v ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact sum_diff_fin_succ m v

private lemma isotonicOrdered_of_monotone {y : Fin n → ℝ} (hy : Monotone y) :
    isotonicOrdered y = y :=
  isotonicOrdered_eq_of_isMinimizer y hy fun _ _ ↦ by
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma measurableSet_tupleSort_eq (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | Tuple.sort x = σ} := by
  have heq : {x : Fin n → ℝ | Tuple.sort x = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x (σ i) ≤ x (σ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : σ j < σ i),
        {x : Fin n → ℝ | x (σ i) < x (σ j)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    refine ⟨fun ⟨hmono, hstab⟩ ↦ ⟨fun i j hij ↦ hmono hij, fun i j hij hji ↦
      (hmono hij).lt_of_ne fun hEq ↦ not_le_of_gt hji (hstab hij hEq)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, fun i j hij hEq ↦ by
        by_contra hnot; push Not at hnot; linarith [h2 i j hij hnot]⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_apply (σ i)).measurable
        (continuous_apply (σ j)).measurable).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_apply (σ i)).measurable (continuous_apply (σ j)).measurable)

private lemma measurable_perm_decomp {f : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    (F : Equiv.Perm (Fin n) → ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (heq : ∀ p, f p = F (Tuple.sort p.1.1) p) (hF : ∀ σ, Measurable (F σ)) :
    Measurable f := by
  have hfun : f = fun p ↦ ∑ σ : Equiv.Perm (Fin n),
      Set.indicator {q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | Tuple.sort q.1.1 = σ} (F σ) p := by
    funext p
    rw [Finset.sum_eq_single (Tuple.sort p.1.1)]
    · rw [Set.indicator_of_mem (by simp : Tuple.sort p.1.1 = Tuple.sort p.1.1), heq p]
    · intro σ _ hne; rw [Set.indicator_of_notMem]; simpa using hne.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  have hS : MeasurableSet {q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | Tuple.sort q.1.1 = σ} :=
    (measurableSet_tupleSort_eq σ).preimage (measurable_fst.comp measurable_fst)
  exact (hF σ).indicator hS

private lemma measurable_isotonicOrdered_comp_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ isotonicOrdered (p.1.2 ∘ σ) j) :=
  ((continuous_apply j).comp
    (continuous_isotonicOrdered.comp
      ((continuous_pi fun k ↦ continuous_apply (σ k)).comp
        (continuous_snd.comp continuous_fst)))).measurable

private lemma measurable_perm_jump_sum_fixed (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    {G : ℝ → ℝ} (hG : Measurable G) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      ∑ k : Fin (n - 1),
        (isotonicOrdered (p.1.2 ∘ σ) ⟨k.val + 1, by omega⟩ -
          isotonicOrdered (p.1.2 ∘ σ) ⟨k.val, by omega⟩) *
          G (p.2 - p.1.1 (σ ⟨k.val + 1, by omega⟩))) := by
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have harg : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      p.2 - p.1.1 (σ ⟨k.val + 1, by omega⟩)) :=
    measurable_snd.sub
      ((continuous_apply (σ ⟨k.val + 1, by omega⟩)).comp
        (continuous_fst.comp continuous_fst)).measurable
  exact ((measurable_isotonicOrdered_comp_perm σ ⟨k.val + 1, by omega⟩).sub
    (measurable_isotonicOrdered_comp_perm σ ⟨k.val, by omega⟩)).mul (hG.comp harg)

private lemma measurable_perm_jump_sum {f : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    (hn : 0 < n) {G : ℝ → ℝ} (hG : Measurable G)
    (heq : ∀ p, f p = ∑ k : Fin (n - 1),
      (isotonicOrdered (p.1.2 ∘ Tuple.sort p.1.1) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (p.1.2 ∘ Tuple.sort p.1.1) ⟨k.val, by omega⟩) *
        G (p.2 - p.1.1 (Tuple.sort p.1.1 ⟨k.val + 1, by omega⟩))) :
    Measurable f :=
  measurable_perm_decomp _ heq fun σ ↦ measurable_perm_jump_sum_fixed σ hn hG

private lemma integrable_comp_sub_div {F : ℝ → ℝ} (hF_int : Integrable F volume)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Integrable (fun u ↦ F ((t - u) / h)) volume := by
  simpa only [Function.comp_def] using (hF_int.comp_div hh.ne').comp_sub_left t

private lemma integrable_mul_indicator_Ici_const {f : ℝ → ℝ} (hf : Integrable f volume)
    (c a : ℝ) :
    Integrable (fun u ↦ c * (f u * Set.indicator (Set.Ici a) (fun _ ↦ (1 : ℝ)) u)) volume := by
  have heq : (fun u ↦ c * (f u * Set.indicator (Set.Ici a) (fun _ ↦ (1 : ℝ)) u)) =
      fun u ↦ c * Set.indicator (Set.Ici a) f u := by
    ext u; by_cases hu : a ≤ u <;> simp [hu]
  rw [heq]; exact (hf.indicator measurableSet_Ici).const_mul c

private lemma integral_deriv_comp_sub_div_eq_zero {G G' : ℝ → ℝ}
    (hGd : ∀ u, HasDerivAt G (G' u) u) (hG'_cont : Continuous G')
    (hG_supp : ∀ u, 1 ≤ |u| → G u = 0) (hG'_supp : ∀ u, 1 ≤ |u| → G' u = 0)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ u, G' ((t - u) / h) = 0 := by
  have h1 : ∫ u, G' ((t - u) / h) = ∫ w, G' (w / h) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun u ↦ G' ((t - u) / h)) volume t).symm
  have h2 : ∫ v, G' v = ∫ v in (-1 : ℝ)..1, G' v := by
    have hind : G' = (Set.Icc (-1 : ℝ) 1).indicator G' := by
      ext v
      by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv]
        exact hG'_supp v (le_of_lt (lt_of_not_ge fun hle ↦ hv (abs_le.mp hle)))
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    exact (Set.indicator_of_mem hv G').symm
  rw [h1, Measure.integral_comp_div G' h, abs_of_pos hh, smul_eq_mul, h2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGd x)
      (hG'_cont.intervalIntegrable _ _),
    hG_supp 1 (by norm_num), hG_supp (-1) (by norm_num), sub_self, mul_zero]

private lemma integral_deriv_comp_sub_div_mul_indicator_Ici {G G' : ℝ → ℝ}
    (hGd : ∀ u, HasDerivAt G (G' u) u) (hG'_cont : Continuous G')
    (hG'_int : Integrable G' volume)
    (hG_supp : ∀ u, 1 ≤ |u| → G u = 0) (hG'_supp : ∀ u, 1 ≤ |u| → G' u = 0)
    {h : ℝ} (hh : 0 < h) (a t : ℝ) :
    ∫ u, G' ((t - u) / h) * Set.indicator (Set.Ici a) (fun _ ↦ (1 : ℝ)) u =
      h * G ((t - a) / h) := by
  have h1 : (fun u : ℝ ↦ G' ((t - u) / h) * Set.indicator (Set.Ici a) (fun _ ↦ (1 : ℝ)) u) =
      Set.indicator (Set.Ici a) (fun u ↦ G' ((t - u) / h)) := by
    ext u; by_cases hu : a ≤ u <;> simp [hu]
  rw [h1, ← integral_sub_left_eq_self (Set.indicator (Set.Ici a) (fun u ↦ G' ((t - u) / h)))
    volume t]
  have h2 : (fun w : ℝ ↦ Set.indicator (Set.Ici a) (fun u ↦ G' ((t - u) / h)) (t - w)) =
      fun w ↦ (Set.Iic ((t - a) / h)).indicator G' (w / h) := by
    ext w
    have hmem : t - w ∈ Set.Ici a ↔ w / h ∈ Set.Iic ((t - a) / h) := by
      simp only [Set.mem_Ici, Set.mem_Iic, div_le_div_iff_of_pos_right hh]
      constructor <;> intro hw <;> linarith
    by_cases hw : w / h ∈ Set.Iic ((t - a) / h)
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw, sub_sub_cancel]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  rw [h2, Measure.integral_comp_div ((Set.Iic ((t - a) / h)).indicator G') h, abs_of_pos hh,
    smul_eq_mul, integral_indicator measurableSet_Iic]
  congr 1
  set y : ℝ := (t - a) / h; set c : ℝ := min (-2) (y - 1)
  have hc_le : c ≤ -1 := le_trans (min_le_left _ _) (by norm_num)
  have hcy : c < y := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hzero : ∫ v in Set.Iic c, G' v = 0 := setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
    have hvc : v ≤ -1 := le_trans (Set.mem_Iic.mp hv) hc_le
    exact hG'_supp v (by rw [abs_of_neg (by linarith)]; linarith)
  rw [← Set.Iic_union_Ioc_eq_Iic hcy.le,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hG'_int.integrableOn hG'_int.integrableOn,
    hzero, zero_add, ← intervalIntegral.integral_of_le hcy.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGd x)
      (hG'_cont.intervalIntegrable _ _),
    hG_supp c (by rw [abs_of_neg (by linarith)]; linarith), sub_zero]

private lemma integral_deriv_comp_mul_isotonicStepFun_eq_sum {G G' : ℝ → ℝ}
    (hGd : ∀ u, HasDerivAt G (G' u) u) (hG'_cont : Continuous G')
    (hG'_int : Integrable G' volume)
    (hG_supp : ∀ u, 1 ≤ |u| → G u = 0) (hG'_supp : ∀ u, 1 ≤ |u| → G' u = 0)
    {h : ℝ} (hh : 0 < h) (hn : 0 < n) (x y : Fin n → ℝ) (t : ℝ) :
    ∫ u, G' ((t - u) / h) * isotonicStepFun x y u =
      ∑ k : Fin (n - 1),
        (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
          isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
          (h * G ((t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) / h)) := by
  set σ := Tuple.sort x; set v := isotonicOrdered (y ∘ σ)
  have hG'c_int : Integrable (fun u ↦ G' ((t - u) / h)) volume :=
    integrable_comp_sub_div hG'_int hh t
  have hG'c_zero : ∫ u, G' ((t - u) / h) = 0 :=
    integral_deriv_comp_sub_div_eq_zero hGd hG'_cont hG_supp hG'_supp hh t
  have hterm_int : ∀ k : Fin (n - 1),
      Integrable (fun u ↦ (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
        (G' ((t - u) / h) *
          Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) u)) volume :=
    fun k ↦ integrable_mul_indicator_Ici_const hG'c_int _ _
  have hrew : (fun u ↦ G' ((t - u) / h) * isotonicStepFun x y u) =
      fun u ↦ v ⟨0, hn⟩ * G' ((t - u) / h) +
        ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
          (G' ((t - u) / h) *
            Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) u) := by
    funext u; rw [isotonicStepFun_eq_sum_indicator hn x y u, mul_add, Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew,
    integral_add (hG'c_int.const_mul _) (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k),
    integral_const_mul, hG'c_zero, mul_zero, zero_add,
    integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul,
    integral_deriv_comp_sub_div_mul_indicator_Ici hGd hG'_cont hG'_int hG_supp hG'_supp hh]

private lemma abs_sum_jump_mul_le {M C : ℝ} (hC : 0 ≤ C) (hn : 0 < n)
    (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ M)
    (w : Fin (n - 1) → ℝ) (hw : ∀ k, |w k| ≤ C) :
    |∑ k : Fin (n - 1),
        (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
          isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) * w k| ≤ 2 * M * C := by
  set v := isotonicOrdered (y ∘ Tuple.sort x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∑ k : Fin (n - 1), |(v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) * w k| ≤
      ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) * C := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hjump : 0 ≤ v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩ :=
      sub_nonneg.mpr (monotone_isotonicOrdered _ (by change k.val ≤ k.val + 1; omega))
    rw [abs_mul, abs_of_nonneg hjump]; exact mul_le_mul_of_nonneg_left (hw k) hjump
  refine hstep.trans ?_
  rw [← Finset.sum_mul, sum_diff_fin hn v]
  have hv_hi : v ⟨n - 1, by omega⟩ ≤ M :=
    isotonicOrdered_le_of_le (fun j ↦ (abs_le.mp (hy (Tuple.sort x j))).2) _
  have hv_lo : -M ≤ v ⟨0, hn⟩ :=
    le_isotonicOrdered_of_le (fun j ↦ (abs_le.mp (hy (Tuple.sort x j))).1) _
  exact mul_le_mul_of_nonneg_right (by linarith) hC

end Helpers

/-! ### Interior SLSE, Jump-Sum Representation, Monotonicity, and Derivatives -/

section InteriorSLSE

variable {n : ℕ}

/-- Interior Smoothed Least Squares Estimator (SLSE)
$\tilde{f}_{nh}(t) = \int_{\mathbb{R}} K_h(t - u)\,\hat{f}_n(u)\,\mathrm{d}u$
(`SLSE.tex` eq. (2)). -/
noncomputable def slseInterior (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ u, scaledKernel K h (t - u) * isotonicStepFun x y u

/-- Unfolding lemma for `slseInterior`. -/
lemma slseInterior_def (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) :
    slseInterior K h x y = fun t ↦ ∫ u, scaledKernel K h (t - u) * isotonicStepFun x y u := rfl

/-- Pointwise evaluation of `slseInterior`. -/
@[simp, grind =]
lemma slseInterior_apply (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    slseInterior K h x y t = ∫ u, scaledKernel K h (t - u) * isotonicStepFun x y u := rfl

/-- For empty samples (`n = 0`), `slseInterior` vanishes identically. -/
@[grind =]
theorem slseInterior_zero (K : ℝ → ℝ) (h : ℝ) (x y : Fin 0 → ℝ) (t : ℝ) :
    slseInterior K h x y t = 0 := by simp [slseInterior_apply]

/-- Integrability of `u ↦ scaledKernel K h (t - u) * isotonicStepFun x y u` for a smooth symmetric
kernel and $h > 0$. -/
theorem integrable_scaledKernel_mul_isotonicStepFun {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (x y : Fin n → ℝ) (t : ℝ) :
    Integrable (fun u ↦ scaledKernel K h (t - u) * isotonicStepFun x y u) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isotonicStepFun_zero]
  · let M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|)
    have hK_int : Integrable (fun u ↦ scaledKernel K h (t - u)) volume :=
      (integrable_scaledKernel hK.integrable hh).comp_sub_left t
    refine (hK_int.norm.const_mul M).mono'
      ((measurable_scaledKernel hK.continuous.measurable h).comp
        (measurable_const.sub measurable_id) |>.mul
        (monotone_isotonicStepFun x y).measurable).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hbd : |isotonicStepFun x y u| ≤ M := abs_le.mpr
      ⟨le_isotonicStepFun_of_le hn x (fun j ↦ (abs_le.mp (Finset.le_sup' (fun i ↦ |y i|)
          (Finset.mem_univ j))).1) u,
       isotonicStepFun_le_of_le hn x (fun j ↦ (abs_le.mp (Finset.le_sup' (fun i ↦ |y i|)
          (Finset.mem_univ j))).2) u⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)

/-- Exact jump-sum representation of `slseInterior` (`SLSE.tex` eq. (4) `SLSE_as_sum`):
for any smooth symmetric kernel $K$, $h > 0$, $n > 0$, and arbitrary $(x, y)$,
$\tilde{f}_{nh}(t) = v_0 + \sum_{k=0}^{n-2} (v_{k+1} - v_k)\,\mathbb{I}K_h(t - x_{\sigma(k+1)})$
where $\sigma = \mathrm{sort}(x)$ and $v = \mathrm{isotonicOrdered}(y \circ \sigma)$. -/
theorem slseInterior_eq_sum {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (hn : 0 < n) (x y : Fin n → ℝ) (t : ℝ) :
    slseInterior K h x y t =
      isotonicOrdered (y ∘ Tuple.sort x) ⟨0, hn⟩ +
        ∑ k : Fin (n - 1),
          (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
            isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
            scaledIntegratedKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) := by
  set σ := Tuple.sort x; set v := isotonicOrdered (y ∘ σ)
  have hK_int : Integrable (fun u ↦ scaledKernel K h (t - u)) volume :=
    (integrable_scaledKernel hK.integrable hh).comp_sub_left t
  have hK_one : ∫ u, scaledKernel K h (t - u) = 1 := by
    have hshift : ∫ u, scaledKernel K h (t - u) = ∫ u, scaledKernel K h u := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun u ↦ scaledKernel K h (t - u)) volume t).symm
    rw [hshift, integral_scaledKernel K hh, hK.integral_eq_one]
  have hterm_int : ∀ k : Fin (n - 1),
      Integrable (fun u ↦ (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
        (scaledKernel K h (t - u) *
          Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) u)) volume :=
    fun k ↦ integrable_mul_indicator_Ici_const hK_int _ _
  have hrew : (fun u ↦ scaledKernel K h (t - u) * isotonicStepFun x y u) =
      fun u ↦ v ⟨0, hn⟩ * scaledKernel K h (t - u) +
        ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
          (scaledKernel K h (t - u) *
            Set.indicator (Set.Ici (x (σ ⟨k.val + 1, by omega⟩))) (fun _ ↦ (1 : ℝ)) u) := by
    funext u; rw [isotonicStepFun_eq_sum_indicator hn x y u, mul_add, Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [slseInterior_apply, hrew,
    integral_add (hK_int.const_mul _) (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k),
    integral_const_mul, hK_one, mul_one,
    integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_const_mul, integral_scaledKernel_mul_indicator_Ici]

/-- Monotonicity of `slseInterior K h x y` on $\mathbb{R}$ for any smooth symmetric kernel and
$h > 0$. -/
theorem monotone_slseInterior {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) : Monotone (slseInterior K h x y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro _ _ _; simp
  · intro t₁ t₂ ht
    rw [slseInterior_eq_sum hK hh hn x y t₁, slseInterior_eq_sum hK hh hn x y t₂]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    have hjump : 0 ≤ isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩ :=
      sub_nonneg.mpr (monotone_isotonicOrdered _ (by change k.val ≤ k.val + 1; omega))
    exact mul_le_mul_of_nonneg_left
      (monotone_scaledIntegratedKernel hK hh (sub_le_sub_right ht _)) hjump

/-- Uniform lower bound propagation for `slseInterior` when $n > 0$. -/
theorem le_slseInterior_of_le {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h a : ℝ} (hh : 0 < h)
    (hn : 0 < n) (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ j, a ≤ y j) (t : ℝ) :
    a ≤ slseInterior K h x y t := by
  rw [slseInterior_eq_sum hK hh hn x y t]
  have hv0 : a ≤ isotonicOrdered (y ∘ Tuple.sort x) ⟨0, hn⟩ :=
    le_isotonicOrdered_of_le (fun j ↦ hy (Tuple.sort x j)) ⟨0, hn⟩
  have hsum_nn : 0 ≤ ∑ k : Fin (n - 1),
      (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
        scaledIntegratedKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (sub_nonneg.mpr (monotone_isotonicOrdered _ (by change k.val ≤ k.val + 1; omega)))
      (by
        rw [scaledIntegratedKernel_eq_integratedKernel_div K hh]
        exact integratedKernel_nonneg hK _)
  linarith

/-- Uniform upper bound propagation for `slseInterior` when $n > 0$. -/
theorem slseInterior_le_of_le {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h b : ℝ} (hh : 0 < h)
    (hn : 0 < n) (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ j, y j ≤ b) (t : ℝ) :
    slseInterior K h x y t ≤ b := by
  rw [slseInterior_eq_sum hK hh hn x y t]
  set v := isotonicOrdered (y ∘ Tuple.sort x)
  have hsum_le : ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) *
        scaledIntegratedKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) ≤
      ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hjump : 0 ≤ v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩ :=
      sub_nonneg.mpr (monotone_isotonicOrdered _ (by change k.val ≤ k.val + 1; omega))
    have hIK_le : scaledIntegratedKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) ≤ 1 := by
      rw [scaledIntegratedKernel_eq_integratedKernel_div K hh]; exact integratedKernel_le_one hK _
    nlinarith
  have htele := sum_diff_fin hn v
  have hv_last : v ⟨n - 1, by omega⟩ ≤ b :=
    isotonicOrdered_le_of_le (fun j ↦ hy (Tuple.sort x j)) ⟨n - 1, by omega⟩
  linarith

/-- Uniform absolute-value bound for `slseInterior` under $|y_j| \le M$. -/
theorem abs_slseInterior_le_of_abs_le {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h M : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M) (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ j, |y j| ≤ M) (t : ℝ) :
    |slseInterior K h x y t| ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hM
  · exact abs_le.mpr
      ⟨le_slseInterior_of_le hK hh hn x (fun j ↦ (abs_le.mp (hy j)).1) t,
       slseInterior_le_of_le hK hh hn x (fun j ↦ (abs_le.mp (hy j)).2) t⟩

/-- Pointwise bound $|\tilde{f}_{nh}(t)| \le \max_i |y_i|$ for $n > 0$. -/
theorem abs_slseInterior_le_max_abs {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (hn : 0 < n) (x y : Fin n → ℝ) (t : ℝ) :
    |slseInterior K h x y t| ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |y i|) :=
  abs_slseInterior_le_of_abs_le hK hh
    (le_trans (abs_nonneg (y ⟨0, hn⟩)) (Finset.le_sup' (fun i ↦ |y i|) (Finset.mem_univ ⟨0, hn⟩)))
    x (fun j ↦ Finset.le_sup' (fun i ↦ |y i|) (Finset.mem_univ j)) t

/-- Explicit jump-sum first derivative of `slseInterior`:
$\tilde{f}_{nh}'(t) = \sum_{k = 0}^{n - 2} (v_{k+1} - v_k)\, K_h(t - x_{\sigma(k+1)})$. -/
noncomputable def slseDeriv (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n - 1),
    (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
      isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
      scaledKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩))

/-- Unfolding lemma for `slseDeriv`. -/
lemma slseDeriv_def (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) :
    slseDeriv K h x y = fun t ↦ ∑ k : Fin (n - 1),
      (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
        scaledKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) := rfl

/-- Pointwise evaluation of `slseDeriv`. -/
@[simp, grind =]
lemma slseDeriv_apply (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    slseDeriv K h x y t = ∑ k : Fin (n - 1),
      (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
        scaledKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) := rfl

/-- For empty samples (`n = 0`), `slseDeriv` vanishes identically. -/
@[grind =]
theorem slseDeriv_zero (K : ℝ → ℝ) (h : ℝ) (x y : Fin 0 → ℝ) (t : ℝ) :
    slseDeriv K h x y t = 0 := by simp [slseDeriv_apply]

/-- Nonnegativity of `slseDeriv` for any smooth symmetric kernel and $h > 0$. -/
theorem slseDeriv_nonneg {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) : 0 ≤ slseDeriv K h x y t := by
  rw [slseDeriv_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (scaledKernel_nonneg hK.nonneg hh.le _)
  exact sub_nonneg.mpr (monotone_isotonicOrdered _ (by change k.val ≤ k.val + 1; omega))

/-- Explicit jump-sum second derivative of `slseInterior`:
$\tilde{f}_{nh}''(t) = \sum_{k=0}^{n-2} (v_{k+1} - v_k)\,h^{-2} K'((t - x_{\sigma(k+1)})/h)$. -/
noncomputable def slseDeriv2 (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n - 1),
    (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
      isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
      (h⁻¹ ^ 2 * deriv K ((t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) / h))

/-- Unfolding lemma for `slseDeriv2`. -/
lemma slseDeriv2_def (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) :
    slseDeriv2 K h x y = fun t ↦ ∑ k : Fin (n - 1),
      (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
        (h⁻¹ ^ 2 * deriv K ((t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) / h)) := rfl

/-- Pointwise evaluation of `slseDeriv2`. -/
@[simp, grind =]
lemma slseDeriv2_apply (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    slseDeriv2 K h x y t = ∑ k : Fin (n - 1),
      (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
        (h⁻¹ ^ 2 * deriv K ((t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) / h)) := rfl

/-- For empty samples (`n = 0`), `slseDeriv2` vanishes identically. -/
@[grind =]
theorem slseDeriv2_zero (K : ℝ → ℝ) (h : ℝ) (x y : Fin 0 → ℝ) (t : ℝ) :
    slseDeriv2 K h x y t = 0 := by simp [slseDeriv2_apply]

/-- `slseInterior K h x y` has derivative `slseDeriv K h x y t` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_slseInterior {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (slseInterior K h x y) (slseDeriv K h x y t) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : slseInterior K h x y = fun _ ↦ (0 : ℝ) := funext (slseInterior_zero K h x y)
    rw [hzero, slseDeriv_zero]; exact hasDerivAt_const t (0 : ℝ)
  · have hfun : slseInterior K h x y = fun z ↦
        isotonicOrdered (y ∘ Tuple.sort x) ⟨0, hn⟩ +
          ∑ k : Fin (n - 1),
            (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
              isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩) *
              scaledIntegratedKernel K h (z - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) :=
      funext (slseInterior_eq_sum hK hh hn x y)
    rw [hfun, slseDeriv_apply]
    refine (HasDerivAt.fun_sum fun k _ ↦ ?_).const_add _
    have hcomp := (hasDerivAt_scaledIntegratedKernel hK hh
      (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩))).comp t ((hasDerivAt_id t).sub_const _)
    simpa [mul_one] using hcomp.const_mul
      (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
        isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩)

/-- `slseDeriv K h x y` has derivative `slseDeriv2 K h x y t` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_slseDeriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (slseDeriv K h x y) (slseDeriv2 K h x y t) t := by
  rw [slseDeriv_def, slseDeriv2_apply]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hcomp := (hasDerivAt_scaledKernel hK hh
    (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩))).comp t ((hasDerivAt_id t).sub_const _)
  simpa [mul_one] using hcomp.const_mul
    (isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val + 1, by omega⟩ -
      isotonicOrdered (y ∘ Tuple.sort x) ⟨k.val, by omega⟩)

/-- Exact first-derivative formula `deriv (slseInterior K h x y) t = slseDeriv K h x y t`. -/
theorem deriv_slseInterior_eq {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    deriv (slseInterior K h x y) t = slseDeriv K h x y t :=
  (hasDerivAt_slseInterior hK hh x y t).deriv

/-- Exact second-derivative formula for `slseDeriv`. -/
theorem deriv_slseDeriv_eq {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    deriv (slseDeriv K h x y) t = slseDeriv2 K h x y t :=
  (hasDerivAt_slseDeriv hK hh x y t).deriv

/-- Exact second-derivative formula for `slseInterior`:
`deriv (deriv (slseInterior K h x y)) t = slseDeriv2 K h x y t`. -/
theorem deriv_deriv_slseInterior_eq {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    deriv (deriv (slseInterior K h x y)) t = slseDeriv2 K h x y t := by
  rw [show deriv (slseInterior K h x y) = slseDeriv K h x y from
    funext (deriv_slseInterior_eq hK hh x y)]
  exact deriv_slseDeriv_eq hK hh x y t

/-- Continuity of `slseInterior K h x y` on $\mathbb{R}$. -/
theorem continuous_slseInterior {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) : Continuous (slseInterior K h x y) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_slseInterior hK hh x y t).continuousAt

/-- Continuity of `slseDeriv K h x y` on $\mathbb{R}$. -/
theorem continuous_slseDeriv {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) : Continuous (slseDeriv K h x y) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_slseDeriv hK hh x y t).continuousAt

/-- Continuity of `slseDeriv2 K h x y` on $\mathbb{R}$. -/
theorem continuous_slseDeriv2 {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (h : ℝ)
    (x y : Fin n → ℝ) : Continuous (slseDeriv2 K h x y) := by
  rw [slseDeriv2_def]
  have hK' : Continuous (deriv K) := hK.continuous_deriv
  fun_prop

/-- Integral representation of `slseDeriv`:
$\tilde{f}_{nh}'(t) = h^{-2} \int_{\mathbb{R}} K'((t - u) / h)\,\hat{f}_n(u)\,\mathrm{d}u$. -/
theorem slseDeriv_eq_integral {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    slseDeriv K h x y t = h⁻¹ ^ 2 * ∫ u, deriv K ((t - u) / h) * isotonicStepFun x y u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [integral_deriv_comp_mul_isotonicStepFun_eq_sum (fun u ↦ (hK.differentiable u).hasDerivAt)
        hK.continuous_deriv hK.integrable_deriv (fun _ hu ↦ hK.eq_zero_of_one_le_abs hu)
        (fun _ hu ↦ hK.deriv_eq_zero_of_one_le_abs hu) hh hn x y t,
      Finset.mul_sum, slseDeriv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [scaledKernel_apply]; field_simp [hh.ne']

/-- Integral representation of `slseDeriv2` (`SLSE.tex`, proof of Lemma 1, line 882):
$\tilde{f}_{nh}''(t) = h^{-3} \int_{\mathbb{R}} K''((t - u) / h)\,\hat{f}_n(u)\,\mathrm{d}u$. -/
theorem slseDeriv2_eq_integral {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h : ℝ} (hh : 0 < h)
    (x y : Fin n → ℝ) (t : ℝ) :
    slseDeriv2 K h x y t =
      h⁻¹ ^ 3 * ∫ u, deriv (deriv K) ((t - u) / h) * isotonicStepFun x y u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [integral_deriv_comp_mul_isotonicStepFun_eq_sum
        (fun u ↦ (hK.differentiable_deriv u).hasDerivAt)
        hK.continuous_deriv_deriv hK.integrable_deriv_deriv
        (fun _ hu ↦ hK.deriv_eq_zero_of_one_le_abs hu)
        (fun _ hu ↦ hK.deriv_deriv_eq_zero_of_one_le_abs hu) hh hn x y t,
      Finset.mul_sum, slseDeriv2_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hh.ne']

/-- Deterministic uniform bound on `slseDeriv`: under $|y_i| \le M$ and $|K| \le M_0$,
$|\tilde{f}_{nh}'(t)| \le 2 M M_0 / h$. -/
theorem abs_slseDeriv_le {K : ℝ → ℝ} {h M M₀ : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hM₀ : ∀ u, |K u| ≤ M₀) (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ M) (t : ℝ) :
    |slseDeriv K h x y t| ≤ (2 * M * M₀) / h := by
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [slseDeriv_zero, abs_zero]; positivity
  · rw [slseDeriv_apply, show (2 * M * M₀) / h = 2 * M * (M₀ / h) by ring]
    refine abs_sum_jump_mul_le (div_nonneg hM₀_nn hh.le) hn x hy _ fun k ↦ ?_
    calc |scaledKernel K h (t - x (Tuple.sort x ⟨k.val + 1, by omega⟩))|
        = h⁻¹ * |K ((t - x (Tuple.sort x ⟨k.val + 1, by omega⟩)) / h)| := by
          rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hh]
      _ ≤ h⁻¹ * M₀ := mul_le_mul_of_nonneg_left (hM₀ _) (inv_nonneg.mpr hh.le)
      _ = M₀ / h := by ring

/-- Deterministic uniform bound on `slseDeriv2`: under $|y_i| \le M$ and $|K'| \le M_1$,
$|\tilde{f}_{nh}''(t)| \le 2 M M_1 / h^2$. -/
theorem abs_slseDeriv2_le {K : ℝ → ℝ} {h M M₁ : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hM₁ : ∀ u, |deriv K u| ≤ M₁) (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ M) (t : ℝ) :
    |slseDeriv2 K h x y t| ≤ (2 * M * M₁) / h ^ 2 := by
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg (deriv K 0)) (hM₁ 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [slseDeriv2_zero, abs_zero]; positivity
  · rw [slseDeriv2_apply, show (2 * M * M₁) / h ^ 2 = 2 * M * (M₁ / h ^ 2) by ring]
    refine abs_sum_jump_mul_le (div_nonneg hM₁_nn (sq_nonneg h)) hn x hy _ fun k ↦ ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < h⁻¹ ^ 2),
      show M₁ / h ^ 2 = h⁻¹ ^ 2 * M₁ by ring]
    exact mul_le_mul_of_nonneg_left (hM₁ _) (by positivity)

/-- Joint Borel measurability of `((x, y), t) ↦ slseInterior K h x y t`. -/
theorem measurable_slseInterior_uncurry {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ slseInterior K h p.1.1 p.1.2 p.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [slseInterior_zero]; exact measurable_const
  · have hIK_cont : Continuous (scaledIntegratedKernel K h) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_scaledIntegratedKernel hK hh z).continuousAt
    exact measurable_perm_decomp _ (fun p ↦ slseInterior_eq_sum hK hh hn p.1.1 p.1.2 p.2)
      fun σ ↦ (measurable_isotonicOrdered_comp_perm σ ⟨0, hn⟩).add
        (measurable_perm_jump_sum_fixed σ hn hIK_cont.measurable)

/-- Borel measurability of `(x, y) ↦ slseInterior K h x y t` for fixed $t \in \mathbb{R}$. -/
theorem measurable_slseInterior_eval {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slseInterior K h p.1 p.2 t) :=
  (measurable_slseInterior_uncurry hK hh).comp (measurable_id.prodMk measurable_const)

/-- Joint Borel measurability of `((x, y), t) ↦ slseDeriv K h x y t`. -/
theorem measurable_slseDeriv_uncurry {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (h : ℝ) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ slseDeriv K h p.1.1 p.1.2 p.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [slseDeriv_zero]; exact measurable_const
  · exact measurable_perm_jump_sum hn (measurable_scaledKernel hK.continuous.measurable h)
      fun p ↦ slseDeriv_apply K h p.1.1 p.1.2 p.2

private lemma measurable_eval_of_uncurry {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (hF : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ F p.1.1 p.1.2 p.2)) (t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ F p.1 p.2 t) :=
  hF.comp (measurable_id.prodMk measurable_const)

/-- Borel measurability of `(x, y) ↦ slseDeriv K h x y t` for fixed $t \in \mathbb{R}$. -/
theorem measurable_slseDeriv_eval {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (h t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slseDeriv K h p.1 p.2 t) :=
  measurable_eval_of_uncurry (measurable_slseDeriv_uncurry hK h) t

/-- Joint Borel measurability of `((x, y), t) ↦ slseDeriv2 K h x y t`. -/
theorem measurable_slseDeriv2_uncurry {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (h : ℝ) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ slseDeriv2 K h p.1.1 p.1.2 p.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [slseDeriv2_zero]; exact measurable_const
  · exact measurable_perm_jump_sum hn
      (measurable_const.mul (hK.continuous_deriv.measurable.comp (measurable_id.div_const h)))
      fun p ↦ slseDeriv2_apply K h p.1.1 p.1.2 p.2

/-- Borel measurability of `(x, y) ↦ slseDeriv2 K h x y t` for fixed $t \in \mathbb{R}$. -/
theorem measurable_slseDeriv2_eval {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (h t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slseDeriv2 K h p.1 p.2 t) :=
  measurable_eval_of_uncurry (measurable_slseDeriv2_uncurry hK h) t

end InteriorSLSE

/-! ### Boundary-Corrected SLSE and Eq. (8) Erratum Witness -/

section BoundarySLSE

variable {n : ℕ}

/-- Boundary-corrected Smoothed Least Squares Estimator (SLSE) on $\mathbb{R}$, combining the
interior convolution `slseInterior` on $[h, 1 - h]$ (`SLSE.tex` eq. (3)), the left quadratic
Taylor extension on $(-\infty, h)$ (`SLSE.tex` eq. (7)), and the repaired right quadratic Taylor
extension at $1 - h$ on $(1 - h, \infty)$ (repaired `SLSE.tex` eq. (8)). -/
noncomputable def slse (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  if t < h then
    slseInterior K h x y h + (t - h) * slseDeriv K h x y h +
      (1 / 2 : ℝ) * (t - h) ^ 2 * slseDeriv2 K h₀ x y h₀
  else if t ≤ 1 - h then
    slseInterior K h x y t
  else
    slseInterior K h x y (1 - h) + (t - (1 - h)) * slseDeriv K h x y (1 - h) +
      (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀)

/-- Unfolding lemma for `slse`. -/
lemma slse_def (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) :
    slse K h h₀ x y = fun t ↦
      if t < h then
        slseInterior K h x y h + (t - h) * slseDeriv K h x y h +
          (1 / 2 : ℝ) * (t - h) ^ 2 * slseDeriv2 K h₀ x y h₀
      else if t ≤ 1 - h then
        slseInterior K h x y t
      else
        slseInterior K h x y (1 - h) + (t - (1 - h)) * slseDeriv K h x y (1 - h) +
          (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀) := rfl

/-- Pointwise evaluation of `slse`. -/
@[simp, grind =]
lemma slse_apply (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    slse K h h₀ x y t =
      if t < h then
        slseInterior K h x y h + (t - h) * slseDeriv K h x y h +
          (1 / 2 : ℝ) * (t - h) ^ 2 * slseDeriv2 K h₀ x y h₀
      else if t ≤ 1 - h then
        slseInterior K h x y t
      else
        slseInterior K h x y (1 - h) + (t - (1 - h)) * slseDeriv K h x y (1 - h) +
          (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀) := rfl

/-- For empty samples (`n = 0`), `slse` vanishes identically. -/
@[grind =]
theorem slse_zero (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin 0 → ℝ) (t : ℝ) :
    slse K h h₀ x y t = 0 := by simp [slse_apply]

/-- On the interior interval $[h, 1 - h]$, `slse` coincides with `slseInterior`. -/
theorem slse_eq_slseInterior_of_mem_Icc (K : ℝ → ℝ) {h h₀ t : ℝ} (x y : Fin n → ℝ)
    (ht : t ∈ Set.Icc h (1 - h)) :
    slse K h h₀ x y t = slseInterior K h x y t := by
  rw [slse_apply, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]

/-- Global continuity of the boundary-corrected SLSE `slse K h h₀ x y` on $\mathbb{R}$
(in particular, continuity at both boundary knots $h$ and $1 - h$). -/
theorem continuous_slse {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K) {h h₀ : ℝ}
    (hh : 0 < h) (hh_half : h ≤ 1 / 2) (x y : Fin n → ℝ) :
    Continuous (slse K h h₀ x y) := by
  let L : ℝ → ℝ := fun t ↦ slseInterior K h x y h + (t - h) * slseDeriv K h x y h +
    (1 / 2 : ℝ) * (t - h) ^ 2 * slseDeriv2 K h₀ x y h₀
  let M : ℝ → ℝ := slseInterior K h x y
  let R : ℝ → ℝ := fun t ↦ slseInterior K h x y (1 - h) +
    (t - (1 - h)) * slseDeriv K h x y (1 - h) +
    (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀)
  have hL : Continuous L := by fun_prop
  have hM : Continuous M := continuous_slseInterior hK hh x y
  have hR : Continuous R := by fun_prop
  have hMR : Continuous (fun t ↦ if t ≤ 1 - h then M t else R t) :=
    Continuous.if_le hM hR continuous_id continuous_const fun t ht ↦ by simp [M, R, ht]
  have hrew : slse K h h₀ x y =
      fun t ↦ if h ≤ t then (if t ≤ 1 - h then M t else R t) else L t := by
    funext t; rw [slse_apply]
    by_cases hlt : t < h
    · rw [ite_eq_left hlt, ite_eq_right (not_le.mpr hlt)]
    · rw [ite_eq_right hlt, ite_eq_left (not_lt.mp hlt)]
  rw [hrew]
  refine Continuous.if_le hMR hL continuous_const continuous_id fun t ht ↦ ?_
  have ht_eq : t = h := ht.symm
  rw [ht_eq, ite_eq_left (by linarith)]; simp [M, L]

/-- Uniform bound on $[0, 1]$ for the boundary-corrected SLSE: under $|y_i| \le M$, $|K| \le M_0$,
$|K'| \le M_1$, and $0 < h \le h_0$, $|\tilde{f}_{nh}(t)| \le (1 + 2 M_0 + M_1) M$ for every
$t \in [0, 1]$. -/
theorem abs_slse_le_of_abs_le {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h h₀ M M₀ M₁ : ℝ} (hh : 0 < h) (hh_le : h ≤ h₀)
    (hM : 0 ≤ M) (hM₀ : ∀ u, |K u| ≤ M₀) (hM₁ : ∀ u, |deriv K u| ≤ M₁)
    (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |slse K h h₀ x y t| ≤ (1 + 2 * M₀ + M₁) * M := by
  have hh₀ : 0 < h₀ := lt_of_lt_of_le hh hh_le
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg (deriv K 0)) (hM₁ 0)
  have hsq_ratio : h ^ 2 / h₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hh₀)).mpr (by nlinarith)
  have hquad_bound : ∀ {a b c : ℝ}, |a| ≤ M → |b| ≤ (2 * M * M₀) / h →
      |c| ≤ (2 * M * M₁) / h₀ ^ 2 → ∀ {d : ℝ}, |d| ≤ h →
      |a + d * b + (1 / 2 : ℝ) * d ^ 2 * c| ≤ (1 + 2 * M₀ + M₁) * M := by
    intro a b c ha hb hc d hd
    have ht1 : |d * b| ≤ 2 * M * M₀ := by
      rw [abs_mul]
      calc |d| * |b| ≤ h * ((2 * M * M₀) / h) := mul_le_mul hd hb (abs_nonneg _) hh.le
        _ = 2 * M * M₀ := mul_div_cancel₀ _ hh.ne'
    have ht2 : |(1 / 2 : ℝ) * d ^ 2 * c| ≤ M * M₁ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
      have hsq : |d| ^ 2 ≤ h ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hh, abs_abs])
      calc (1 / 2 : ℝ) * |d| ^ 2 * |c|
          ≤ (1 / 2 : ℝ) * h ^ 2 * ((2 * M * M₁) / h₀ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hc
              (abs_nonneg _) (by positivity)
        _ = (h ^ 2 / h₀ ^ 2) * (M * M₁) := by ring
        _ ≤ 1 * (M * M₁) := mul_le_mul_of_nonneg_right hsq_ratio (mul_nonneg hM hM₁_nn)
        _ = M * M₁ := one_mul _
    have htri1 := abs_add_le (a + d * b) ((1 / 2 : ℝ) * d ^ 2 * c)
    have htri2 := abs_add_le a (d * b)
    linarith
  rw [slse_apply]
  split_ifs with h1 h2
  · exact hquad_bound (abs_slseInterior_le_of_abs_le hK hh hM x hy h)
      (abs_slseDeriv_le hh hM hM₀ x hy h) (abs_slseDeriv2_le hh₀ hM hM₁ x hy h₀)
      (by rw [abs_of_neg (sub_neg.mpr h1)]; linarith [ht.1])
  · have h0 := abs_slseInterior_le_of_abs_le hK hh hM x hy t
    nlinarith [mul_nonneg hM₀_nn hM, mul_nonneg hM₁_nn hM]
  · have hgt : 1 - h < t := lt_of_not_ge h2
    exact hquad_bound (abs_slseInterior_le_of_abs_le hK hh hM x hy (1 - h))
      (abs_slseDeriv_le hh hM hM₀ x hy (1 - h)) (abs_slseDeriv2_le hh₀ hM hM₁ x hy (1 - h₀))
      (by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.2])

/-- Joint Borel measurability of `((x, y), t) ↦ slse K h h₀ x y t`. -/
theorem measurable_slse_uncurry {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (h₀ : ℝ) :
    Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ slse K h h₀ p.1.1 p.1.2 p.2) := by
  have h1 : MeasurableSet {p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | p.2 < h} :=
    measurableSet_lt measurable_snd measurable_const
  have h2 : MeasurableSet {p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ | p.2 ≤ 1 - h} :=
    measurableSet_le measurable_snd measurable_const
  have hL : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      slseInterior K h p.1.1 p.1.2 h + (p.2 - h) * slseDeriv K h p.1.1 p.1.2 h +
        (1 / 2 : ℝ) * (p.2 - h) ^ 2 * slseDeriv2 K h₀ p.1.1 p.1.2 h₀) :=
    (((measurable_slseInterior_eval hK hh h).comp measurable_fst).add
      ((measurable_snd.sub measurable_const).mul
        ((measurable_slseDeriv_eval hK h h).comp measurable_fst))).add
      ((measurable_const.mul ((measurable_snd.sub measurable_const).pow_const 2)).mul
        ((measurable_slseDeriv2_eval hK h₀ h₀).comp measurable_fst))
  have hR : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
      slseInterior K h p.1.1 p.1.2 (1 - h) +
        (p.2 - (1 - h)) * slseDeriv K h p.1.1 p.1.2 (1 - h) +
        (1 / 2 : ℝ) * (p.2 - (1 - h)) ^ 2 * slseDeriv2 K h₀ p.1.1 p.1.2 (1 - h₀)) :=
    (((measurable_slseInterior_eval hK hh (1 - h)).comp measurable_fst).add
      ((measurable_snd.sub measurable_const).mul
        ((measurable_slseDeriv_eval hK h (1 - h)).comp measurable_fst))).add
      ((measurable_const.mul ((measurable_snd.sub measurable_const).pow_const 2)).mul
        ((measurable_slseDeriv2_eval hK h₀ (1 - h₀)).comp measurable_fst))
  exact Measurable.ite h1 hL (Measurable.ite h2 (measurable_slseInterior_uncurry hK hh) hR)

/-- Borel measurability of `(x, y) ↦ slse K h h₀ x y t` for fixed $t \in \mathbb{R}$. -/
theorem measurable_slse_eval {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (h₀ t : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slse K h h₀ p.1 p.2 t) :=
  (measurable_slse_uncurry hK hh h₀).comp (measurable_id.prodMk measurable_const)

/-- Borel measurability of `(x, y) ↦ slse K h h₀ x y (x i)` for each sample index `i : Fin n`. -/
theorem measurable_slse_apply_coord {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (h₀ : ℝ) (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ slse K h h₀ p.1 p.2 (p.1 i)) :=
  (measurable_slse_uncurry hK hh h₀).comp
    (measurable_id.prodMk ((continuous_apply i).comp continuous_fst).measurable)

/-- Literal right-boundary formula printed in `SLSE.tex` eq. (8), containing the
typo $\tilde{f}_{nh}(h)$ in place of $\tilde{f}_{nh}(1 - h)$. -/
noncomputable def slseLiteralRight (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) : ℝ :=
  slseInterior K h x y h + (t - (1 - h)) * slseDeriv K h x y (1 - h) +
    (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀)

/-- Unfolding lemma for `slseLiteralRight`. -/
lemma slseLiteralRight_def (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) :
    slseLiteralRight K h h₀ x y = fun t ↦
      slseInterior K h x y h + (t - (1 - h)) * slseDeriv K h x y (1 - h) +
        (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀) := rfl

/-- Pointwise evaluation of `slseLiteralRight`. -/
@[simp, grind =]
lemma slseLiteralRight_apply (K : ℝ → ℝ) (h h₀ : ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    slseLiteralRight K h h₀ x y t =
      slseInterior K h x y h + (t - (1 - h)) * slseDeriv K h x y (1 - h) +
        (1 / 2 : ℝ) * (t - (1 - h)) ^ 2 * slseDeriv2 K h₀ x y (1 - h₀) := rfl

/-- Erratum witness for `SLSE.tex` eq. (8): on the strictly increasing sample
$x = (1/4, 3/4)$, $y = (0, 1)$ with the triweight kernel and $h = 1/10$, $h_0 = 1/4$, the literal
eq. (8) evaluates to $0$ at $t = 1 - h$ whereas the interior SLSE evaluates to $1$, yielding a
unit jump discontinuity at $t = 1 - h$. -/
theorem slseLiteralRight_ne_slseInterior_witness :
    let x : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let y : Fin 2 → ℝ := ![0, 1]
    slseLiteralRight triweightKernel (1 / 10) (1 / 4) x y (1 - 1 / 10) = 0 ∧
      slseInterior triweightKernel (1 / 10) x y (1 - 1 / 10) = 1 ∧
      slseLiteralRight triweightKernel (1 / 10) (1 / 4) x y (1 - 1 / 10) ≠
        slseInterior triweightKernel (1 / 10) x y (1 - 1 / 10) := by
  intro x y
  have hx_mono : Monotone x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢; norm_num
  have hsort : Tuple.sort x = 1 := by
    symm; rw [Tuple.eq_sort_iff]; exact ⟨hx_mono, fun _ _ hij _ ↦ hij⟩
  have hy_mono : Monotone y := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢
  have hiso : isotonicOrdered (y ∘ Tuple.sort x) = y := by
    rw [hsort]; exact isotonicOrdered_of_monotone hy_mono
  have heval : ∀ t : ℝ, slseInterior triweightKernel (1 / 10) x y t =
      integratedKernel triweightKernel ((t - 3 / 4) / (1 / 10)) := fun t ↦ by
    rw [slseInterior_eq_sum isSmoothSymmKernel_triweightKernel (by norm_num) (by omega) x y t,
      hiso, hsort]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [Fin.sum_univ_one]
    have hx1 : x ⟨(0 : Fin 1).val + 1, by omega⟩ = 3 / 4 := by rfl
    have hy0 : y ⟨0, by omega⟩ = 0 := by rfl
    have hy1 : y ⟨(0 : Fin 1).val + 1, by omega⟩ = 1 := by rfl
    have hy0' : y ⟨(0 : Fin 1).val, by omega⟩ = 0 := by rfl
    rw [hx1, hy0, hy1, hy0',
      scaledIntegratedKernel_eq_integratedKernel_div triweightKernel (by norm_num)]
    ring_nf
  have hleft : slseInterior triweightKernel (1 / 10) x y (1 / 10) = 0 := by
    rw [heval]
    exact integratedKernel_eq_zero_of_le_neg_one isSmoothSymmKernel_triweightKernel (by norm_num)
  have hright : slseInterior triweightKernel (1 / 10) x y (1 - 1 / 10) = 1 := by
    rw [heval]
    exact integratedKernel_eq_one_of_one_le isSmoothSymmKernel_triweightKernel (by norm_num)
  have hlit : slseLiteralRight triweightKernel (1 / 10) (1 / 4) x y (1 - 1 / 10) = 0 := by
    rw [slseLiteralRight_apply, hleft]; ring
  exact ⟨hlit, hright, by rw [hlit, hright]; norm_num⟩

end BoundarySLSE

end Papers.arxiv_2303_17988
