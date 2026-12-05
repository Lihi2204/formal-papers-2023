module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.BarPsiProjection
public import Papers.arxiv_2303_17988.IsotonicRegression
public import Papers.arxiv_2303_17988.KernelAnalysis
public import Papers.arxiv_2303_17988.EmpiricalBounds

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Uniform Isotonic Regression Rates and Empirical-Process Remainder Bounds

This module establishes uniform finite-sample and almost-sure convergence rates for the monotone
least squares estimator `isotonicStepFun`, deterministic and sub-Gaussian `K`-block Abel-summation
bounds for weighted empirical noise processes involving `barPsi`, and the exact three-term
algebraic decomposition of the smoothed least squares estimator (SLSE) error.

## Main declarations

- **Uniform isotonic regression rates**:
  - `Papers.arxiv_2303_17988.sup_isotonicStepFun_sub_le_of_blockAvg_bound`:
    deterministic uniform error bound on $[a, b]$ from sub-block noise averages and empirical CDF
    discrepancy.
  - `Papers.arxiv_2303_17988.measureReal_exists_abs_isotonicStepFun_sub_gt_le`:
    fixed-design finite-sample sub-Gaussian tail bound for the uniform isotonic regression error on
    $[a, b]$.
  - `Papers.arxiv_2303_17988.eventually_sup_isotonicStepFun_sub_le_ae`:
    random-design almost-sure $O(n^{-1/3} (\log n)^{1/3})$ uniform convergence rate on $[a, b]$.
- **`K`-block Abel-summation bounds for `barPsi`**:
  - `Papers.arxiv_2303_17988.abs_sum_barPsi_sub_mul_le_of_block_max`:
    deterministic `K`-block Abel-summation bound on
    $\left|n^{-1} \sum_i (\bar\psi(x_i) - \psi(x_i)) \varepsilon_i\right|$.
  - `Papers.arxiv_2303_17988.measureReal_abs_sum_barPsi_sub_mul_gt_le`:
    fixed-design finite-sample sub-Gaussian tail bound for the weighted `barPsi - ψ` noise sum.
- **Exact SLSE algebraic decomposition**:
  - `Papers.arxiv_2303_17988.slse_decomposition_identity`: exact three-term algebraic
    decomposition of $\int_0^1 \psi(u) (\hat f_n(u) - f_0(u)) g(u)\,\mathrm{d}u$.

## Source correspondence

Supports the proofs in Section `\ref{section:appendix}` of
`SLSE.tex` (`arXiv:2303.17988v1`):
- Proof of Theorem `\label{th:limit_SLSE}` (eqs. `\label{decomposition_SLSE}`): uniform isotonic
  regression rate and SLSE error
  decomposition.
- Proof of Theorem `\label{th:bootstrap_SLSE}` (eq. `\label{last_decomp}`): fixed-design
  finite-sample uniform isotonic regression tail bound, `K`-block Abel-summation noise tail bound,
  and the exact three-term SLSE error identity.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

/-! ### 1. Deterministic and Fixed-Design Uniform Isotonic Regression Rates -/

section UniformIsotonicRate

/-- Deterministic order-statistic spacing bound using direct linear growth bounds on $G$. -/
private lemma order_stat_gap_le_of_cdf_slope {n : ℕ} (hn : 0 < n) {g_min g_max D : ℝ}
    (hg_min : 0 < g_min) {G : ℝ → ℝ}
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    {x : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) :
    x (Tuple.sort x j₂) - x (Tuple.sort x j₁) ≤
      (((j₂.val - j₁.val : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
  set xs : Fin n → ℝ := fun k ↦ x (Tuple.sort x k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have hxs_le : xs j₁ ≤ xs j₂ := hxs_mono hj
  have h1_mem : xs j₁ ∈ Set.Icc (0 : ℝ) 1 := hx_mem _
  have h2_mem : xs j₂ ∈ Set.Icc (0 : ℝ) 1 := hx_mem _
  have hG_diff := (hG_slope (xs j₁) (xs j₂) h1_mem.1 hxs_le h2_mem.2).1
  have hcard1 : j₁.val + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁)).card := by
    let s : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k ≤ j₁)
    have hcard_s : s.card = j₁.val + 1 := by
      have hbij : s.card = (Finset.range (j₁.val + 1)).card :=
        Finset.card_bij (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
          (fun _ _ _ _ hab ↦ Fin.ext hab)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_of_lt j₁.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, rfl⟩)
      rwa [Finset.card_range] at hbij
    have himg : s.image (Tuple.sort x) ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁) := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs_mono (Finset.mem_filter.mp hk).2⟩
    calc j₁.val + 1 = s.card := hcard_s.symm
      _ = (s.image (Tuple.sort x)).card :=
          (Finset.card_image_of_injective s (Tuple.sort x).injective).symm
      _ ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁)).card := Finset.card_le_card himg
  have hG1_lb : ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) - D ≤ G (xs j₁) := by
    have hd1 := abs_le.mp (hKS (xs j₁) h1_mem)
    have hc1 : ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁)).card : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard1) (inv_nonneg.mpr hn_pos.le)
    linarith
  rcases eq_or_lt_of_le hxs_le with heq | hlt
  · change xs j₂ - xs j₁ ≤ _
    rw [heq, sub_self]
    have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hKS (xs j₁) h1_mem)
    positivity
  · have h2_pos : 0 < xs j₂ := lt_of_le_of_lt h1_mem.1 hlt
    have hg_max_nn : 0 ≤ g_max := by
      have h01 := hG_slope 0 1 le_rfl (zero_le_one' ℝ) le_rfl; linarith
    have hG_lt_ub : ∀ u : ℝ, 0 ≤ u → u < xs j₂ → G u ≤ (j₂.val : ℝ) / (n : ℝ) + D := by
      intro u hu0 hlt2
      have hcard_u : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card ≤ j₂.val := by
        let t : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ xs k ≤ u)
        have hsub_t : t ⊆ Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val) := fun k hk ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push Not at hge
          linarith [hxs_mono (Fin.le_def.mpr hge), (Finset.mem_filter.mp hk).2]
        have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card = t.card :=
          Finset.card_bij (fun i _ ↦ (Tuple.sort x).symm i)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [xs] using (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ hab ↦ (Tuple.sort x).symm.injective hab)
            (fun k hk ↦ ⟨Tuple.sort x k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hk).2⟩, (Tuple.sort x).symm_apply_apply k⟩)
        have hcard_lt : (Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val)).card ≤ j₂.val := by
          have hle : (Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val)).card ≤
              (Finset.range j₂.val).card :=
            Finset.card_le_card_of_injOn (fun k : Fin n ↦ k.val)
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ hab ↦ Fin.ext hab)
          rwa [Finset.card_range] at hle
        rw [hcard_eq]; exact (Finset.card_le_card hsub_t).trans hcard_lt
      have hdu := abs_le.mp (hKS u ⟨hu0, hlt2.le.trans h2_mem.2⟩)
      have hc_le : (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) ≤
          (j₂.val : ℝ) / (n : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_u) (inv_nonneg.mpr hn_pos.le)
      linarith
    have hG2_ub : G (xs j₂) ≤ (j₂.val : ℝ) / (n : ℝ) + D := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      let d : ℝ := min (xs j₂ / 2) (η / (g_max + 1))
      have hd_pos : 0 < d := lt_min (half_pos h2_pos) (div_pos hη (by linarith))
      have hGu := hG_lt_ub (xs j₂ - d) (by linarith [min_le_left (xs j₂ / 2) (η / (g_max + 1))])
        (by linarith)
      have hstep := (hG_slope (xs j₂ - d) (xs j₂)
        (by linarith [min_le_left (xs j₂ / 2) (η / (g_max + 1))]) (by linarith) h2_mem.2).2
      have hgd : g_max * d ≤ η :=
        (mul_le_mul (by linarith) (min_le_right _ _) hd_pos.le (by linarith)).trans_eq
          (mul_div_cancel₀ η (by linarith))
      linarith
    rw [le_div_iff₀ hg_min, mul_comm]
    have hdiff_le : (j₂.val : ℝ) / (n : ℝ) - ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        ((j₂.val - j₁.val : ℕ) : ℝ) / (n : ℝ) := by
      have hj_le : j₁.val ≤ j₂.val := hj
      rw [Nat.cast_sub hj_le, Nat.cast_add, Nat.cast_one]
      have : ((j₂.val : ℝ) - ((j₁.val : ℝ) + 1)) / (n : ℝ) ≤
          ((j₂.val : ℝ) - (j₁.val : ℝ)) / (n : ℝ) := by gcongr; linarith
      linarith [sub_div (j₂.val : ℝ) ((j₁.val : ℝ) + 1) (n : ℝ)]
    linarith

/-- **Deterministic uniform isotonic regression bound** on $[a, b] \subseteq [a', b'] \subseteq
[0, 1]$: given empirical CDF discrepancy $D$, slope bounds $0 < g_{\min} \le G' \le g_{\max}$ on
$[0, 1]$, a nondecreasing signal $f_0$ that is $L_f$-Lipschitz on $[a', b']$, a margin condition
ensuring at least $L$ order statistics on each side within $[a', b']$, and uniform bound $\delta$ on
all sorted noise block averages of length at least $L$,
$\sup_{u \in [a, b]} |\hat f_n(u) - f_0(u)| \le L_f ((L + 1)/n + 2 D) / g_{\min} + \delta$. -/
theorem sup_isotonicStepFun_sub_le_of_blockAvg_bound {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x ε : Fin n → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' g_min g_max D L_f δ : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hg_min : 0 < g_min) (hLf : 0 ≤ L_f)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hmargin : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * min (a - a') (b' - b))
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ) :
    ∀ u ∈ Set.Icc a b,
      |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u - f₀ u| ≤
        L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) + δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set σ := Tuple.sort x
  set xs : Fin n → ℝ := fun k ↦ x (σ k)
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans ha'a.le, hab.le.trans (hbb'.le.trans hb'1)⟩
  have ha'_mem : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0, ha'a.le.trans (hab.le.trans (hbb'.le.trans hb'1))⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans hab.le), hbb'.le.trans hb'1⟩
  have hb'_mem : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans (hab.le.trans hbb'.le)), hb'1⟩
  have hm1 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * (a - a') :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left (min_le_left _ _) hg_min.le)
  have hm2 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * (b' - b) :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left (min_le_right _ _) hg_min.le)
  have hcard_a : L + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card := by
    have hlow := le_card_mem_Ioc_of_cdf_dist hn ha'a.le (hKS a' ha'_mem) (hKS a ha_mem)
    have hga := (hG_slope a' a ha'0 ha'a.le ha_mem.2).1
    have hIoc_le : (Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card ≤
        (Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    have hreal : ((L + 1 : ℕ) : ℝ) <
        ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card : ℝ) := by
      have h1 : ((L + 1 : ℕ) : ℝ) < (n : ℝ) * (G a - G a' - 2 * D) := by
        have hpos : ((L + 1 : ℕ) : ℝ) / (n : ℝ) < G a - G a' - 2 * D := by linarith
        rwa [div_lt_iff₀ hn_pos, mul_comm] at hpos
      have h2 : ((Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card : ℝ) := by exact_mod_cast hIoc_le
      linarith
    exact le_of_lt (by exact_mod_cast hreal)
  have hcard_b : L + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ b < x i)).card := by
    have hlow := le_card_mem_Ioc_of_cdf_dist hn hbb'.le (hKS b hb_mem) (hKS b' hb'_mem)
    have hgb := (hG_slope b b' hb_mem.1 hbb'.le hb'1).1
    have hIoc_le : (Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card ≤
        (Finset.univ.filter (fun i : Fin n ↦ b < x i)).card :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have hreal : ((L + 1 : ℕ) : ℝ) <
        ((Finset.univ.filter (fun i : Fin n ↦ b < x i)).card : ℝ) := by
      have h1 : ((L + 1 : ℕ) : ℝ) < (n : ℝ) * (G b' - G b - 2 * D) := by
        have hpos : ((L + 1 : ℕ) : ℝ) / (n : ℝ) < G b' - G b - 2 * D := by linarith
        rwa [div_lt_iff₀ hn_pos, mul_comm] at hpos
      have h2 : ((Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin n ↦ b < x i)).card : ℝ) := by exact_mod_cast hIoc_le
      linarith
    exact le_of_lt (by exact_mod_cast hreal)
  intro u hu
  have hu_ab' : u ∈ Set.Icc a' b' := ⟨ha'a.le.trans hu.1, hu.2.trans hbb'.le⟩
  set S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ xs k ≤ u)
  have hS_card_lb : L + 1 ≤ S.card := by
    have hbij : S.card = (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card :=
      Finset.card_bij (fun k _ ↦ σ k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
    rw [hbij]
    exact hcard_a.trans (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hu.1⟩)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let k : Fin n := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hxsk_le : xs k ≤ u := (Finset.mem_filter.mp hk_mem).2
  have hk_ge_L : L ≤ k.val := by
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le (Finset.le_max' S j hj)⟩
    have hcard_lt : (Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card ≤ k.val + 1 := by
      have hle : (Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card ≤
          (Finset.range (k.val + 1)).card :=
        Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      rwa [Finset.card_range] at hle
    have := hS_card_lb.trans ((Finset.card_le_card hsub).trans hcard_lt)
    omega
  have hk_add_L : k.val + L < n := by
    have hbij : (Finset.univ.filter (fun j : Fin n ↦ u < xs j)).card =
        (Finset.univ.filter (fun i : Fin n ↦ u < x i)).card :=
      Finset.card_bij (fun j _ ↦ σ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
    have hS_compl_lb : L + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ u < xs j)).card := by
      rw [hbij]
      exact hcard_b.trans (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hu.2 (Finset.mem_filter.mp hi).2⟩)
    have hsub_gt : Finset.univ.filter (fun j : Fin n ↦ u < xs j) ⊆
        Finset.univ.filter (fun j : Fin n ↦ k.val < j.val) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hle; push Not at hle
      linarith [hxs_mono (Fin.le_def.mpr hle), (Finset.mem_filter.mp hj).2]
    have hcard_gt :
        (Finset.univ.filter (fun j : Fin n ↦ k.val < j.val)).card ≤ n - (k.val + 1) := by
      have hle : (Finset.univ.filter (fun j : Fin n ↦ k.val < j.val)).card ≤
          (Finset.Ico (k.val + 1) n).card :=
        Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      rwa [Nat.card_Ico] at hle
    have := hS_compl_lb.trans ((Finset.card_le_card hsub_gt).trans hcard_gt)
    omega
  let k1 : Fin n := ⟨k.val + 1, by omega⟩
  let kL_lo : Fin n := ⟨k.val - L, by omega⟩
  let kL_hi : Fin n := ⟨k.val + L, hk_add_L⟩
  have hu_lt_k1 : u < xs k1 := by
    by_contra hle; push Not at hle
    have := Finset.le_max' S k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change k.val + 1 ≤ k.val at this; omega
  have hklo_le : kL_lo ≤ k := Fin.le_def.mpr (by dsimp only [kL_lo]; omega)
  have hk_le_khi : k ≤ kL_hi := Fin.le_def.mpr (by dsimp only [kL_hi]; omega)
  have hk1_le_khi : k1 ≤ kL_hi := Fin.le_def.mpr (by dsimp only [k1, kL_hi]; omega)
  have hklo_le_k1 : kL_lo ≤ k1 := Fin.le_def.mpr (by dsimp only [kL_lo, k1]; omega)
  have hgap_lo : xs k1 - xs kL_lo ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hraw := order_stat_gap_le_of_cdf_slope hn hg_min hG_slope hx_mem hKS hklo_le_k1
    have hval : k1.val - kL_lo.val = L + 1 := by dsimp only [k1, kL_lo]; omega
    simpa only [xs, σ, hval] using hraw
  have hgap_hi : xs kL_hi - xs k ≤ (((L : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hraw := order_stat_gap_le_of_cdf_slope hn hg_min hG_slope hx_mem hKS hk_le_khi
    have hval : kL_hi.val - k.val = L := by dsimp only [kL_hi]; omega
    simpa only [xs, σ, hval] using hraw
  have hu_sub_lo : u - xs kL_lo ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by linarith
  have hi_sub_u : xs kL_hi - u ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hL_le : (L : ℝ) / (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) / (n : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ L
    have hdiv : ((L : ℝ) / (n : ℝ) + 2 * D) / g_min ≤
        (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by gcongr
    linarith
  have hklo_mem : xs kL_lo ∈ Set.Icc a' b' :=
    ⟨by have h1 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min < a - a' := by
          rw [div_lt_iff₀ hg_min]; linarith [hm1]
        linarith [hu.1],
      (hxs_mono hklo_le).trans (hxsk_le.trans (hu.2.trans hbb'.le))⟩
  have hkhi_mem : xs kL_hi ∈ Set.Icc a' b' :=
    ⟨(ha'a.le.trans hu.1).trans (hu_lt_k1.le.trans (hxs_mono hk1_le_khi)),
      by have h2 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min < b' - b := by
           rw [div_lt_iff₀ hg_min]; linarith [hm2]
         linarith [hu.2]⟩
  have hstep_eq : isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u =
      isotonicOrdered (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) k := by
    rw [isotonicStepFun_def, dite_eq_left hn, dite_eq_left hS_ne]
    exact le_antisymm
      (Finset.sup'_le _ _ fun j hj ↦ monotone_isotonicOrdered _ (Finset.le_max' S j hj))
      (Finset.le_sup' _ hk_mem)
  have hfxs_mono : Monotone (fun j : Fin n ↦ f₀ (xs j)) :=
    fun _ _ hj ↦ hf₀_mono (hx_mem _) (hx_mem _) (hxs_mono hj)
  have hub_iso := isotonicOrdered_le_of_monotone hfxs_mono (ε ∘ σ) hk_le_khi
  have hlb_iso := le_isotonicOrdered_of_monotone hfxs_mono (ε ∘ σ) hklo_le
  have hnoise_hi : (Finset.univ.filter (· ≤ k)).sup' ⟨k, by simp⟩
      (fun j ↦ blockAvg (ε ∘ σ) j kL_hi) ≤ δ :=
    Finset.sup'_le _ _ fun j hj ↦ by
      have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
      have hlen : L ≤ kL_hi.val - j.val + 1 := by
        have : j.val ≤ k.val := hjk; dsimp only [kL_hi]; omega
      exact (le_abs_self _).trans (hnoise j kL_hi (le_trans hjk hk_le_khi) hlen)
  have hnoise_lo : -δ ≤ (Finset.univ.filter (k ≤ ·)).inf' ⟨k, by simp⟩
      (fun j ↦ blockAvg (ε ∘ σ) kL_lo j) :=
    Finset.le_inf' _ _ fun j hj ↦ by
      have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
      have hlen : L ≤ j.val - kL_lo.val + 1 := by
        have : k.val ≤ j.val := hkj; dsimp only [kL_lo]; omega
      exact (abs_le.mp (hnoise kL_lo j (le_trans hklo_le hkj) hlen)).1
  have hf_hi : f₀ (xs kL_hi) - f₀ u ≤
      L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) := by
    have hlip := hf₀_lip (xs kL_hi) hkhi_mem u hu_ab'
    rw [abs_of_nonneg (sub_nonneg.mpr (hu_lt_k1.le.trans (hxs_mono hk1_le_khi)))] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hi_sub_u hLf))
  have hf_lo : f₀ u - f₀ (xs kL_lo) ≤
      L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) := by
    have hlip := hf₀_lip u hu_ab' (xs kL_lo) hklo_mem
    rw [abs_of_nonneg (sub_nonneg.mpr ((hxs_mono hklo_le).trans hxsk_le))] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hu_sub_lo hLf))
  rw [hstep_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Fixed-design finite-sample sub-Gaussian tail bound** for the uniform isotonic regression
error on $[a, b]$: under the deterministic design assumptions of
`sup_isotonicStepFun_sub_le_of_blockAvg_bound` and mutually independent $c$-sub-Gaussian noise
variables $(\varepsilon_i)_{i < n}$ ($c > 0$) on a finite measure space, for every $\delta > 0$,
$$P^{\mathrm{real}}\!\left\{\exists u \in [a, b],\ |\hat f_n(u) - f_0(u)| >
  L_f \frac{(L + 1)/n + 2 D}{g_{\min}} + \delta\right\}
  \le 2 n^2 \exp\!\left(-\frac{L \delta^2}{2 c}\right).$$ -/
theorem measureReal_exists_abs_isotonicStepFun_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x : Fin n → ℝ) (ε : Fin n → Ω → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' g_min g_max D L_f δ : ℝ} {c : ℝ≥0}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hg_min : 0 < g_min) (hLf : 0 ≤ L_f) (hδ : 0 < δ) (hc : 0 < c)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hmargin : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * min (a - a') (b' - b))
    (hindep : iIndepFun ε P) (hsub : ∀ i : Fin n, HasSubgaussianMGF (ε i) c P) :
    P.real {ω | ∃ u ∈ Set.Icc a b,
      L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) + δ <
        |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i ω) u - f₀ u|} ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  set σ := Tuple.sort x
  let εs : Fin n → Ω → ℝ := fun j ω ↦ ε (σ j) ω
  have hsub_ev :
      {ω | ∃ u ∈ Set.Icc a b,
        L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) + δ <
          |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i ω) u - f₀ u|} ⊆
      {ω | ∃ i j : Fin n, i ≤ j ∧ L ≤ j.val - i.val + 1 ∧
        δ ≤ |(∑ k ∈ Finset.Icc i j, εs k ω) / ((j.val - i.val + 1 : ℕ) : ℝ)|} := by
    intro ω ⟨u, hu, hgt⟩
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hbound := sup_isotonicStepFun_sub_le_of_blockAvg_bound hn hL x (fun i ↦ ε i ω)
      ha'0 ha'a hab hbb' hb'1 hg_min hLf hx_mem hf₀_mono hf₀_lip hG_slope hKS hmargin
      (fun i j hij hlen ↦ by rw [blockAvg_def]; exact (hnot i j hij hlen).le) u hu
    linarith
  exact (measureReal_mono hsub_ev (measure_ne_top P _)).trans
    (measureReal_sup_blockAvg_ge_le_of_hasSubgaussianMGF hL (hindep.precomp σ.injective)
      (fun j ↦ hsub (σ j)) hc hδ.le)

/-- Density law on $[0, 1]$: extracts positivity bounds, CDF primitive, and almost-sure membership
in $[0, 1]$ from a continuous strictly positive density $g$ on $[0, 1]$. -/
private lemma density_Icc_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hmap : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u))) :
    ∃ g_min g_max : ℝ, 0 < g_min ∧ 0 < g_max ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g u ∧ g u ≤ g_max) ∧
      (∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
        (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) = ∫ t in u..v, g t) ∧
      (∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
        g_min * (v - u) ≤ (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ∧
          (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ≤ g_max * (v - u)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨u_min, hu_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  obtain ⟨u_max, hu_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  set μX : Measure ℝ :=
    volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u))
  have hμX_int : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) g) volume :=
    hg_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hμX_real : ∀ s : Set ℝ, MeasurableSet s →
      μX.real s = ∫ t in s, Set.indicator (Set.Icc (0 : ℝ) 1) g t := fun s hs ↦ by
    rw [Measure.real, withDensity_apply _ hs, integral_eq_lintegral_of_nonneg_ae]
    · exact ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem ht]; exact (hg_pos t ht).le
        · rw [Set.indicator_of_notMem ht]; exact le_rfl
    · exact hμX_int.aestronglyMeasurable.restrict
  have hdiff : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) = ∫ t in u..v, g t := by
    intro u v h0 huv hv1
    rw [hmap 0, hμX_real _ measurableSet_Iic, hμX_real _ measurableSet_Iic,
      ← Set.Iic_union_Ioc_eq_Iic huv,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hμX_int.integrableOn hμX_int.integrableOn,
      add_sub_cancel_left, intervalIntegral.integral_of_le huv]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      Set.indicator_of_mem (⟨h0.trans ht.1.le, ht.2.trans hv1⟩ : t ∈ Set.Icc (0 : ℝ) 1) g
  have hslope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g u_min * (v - u) ≤ (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ∧
        (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ≤ g u_max * (v - u) := by
    intro u v h0 huv hv1
    rw [hdiff u v h0 huv hv1]
    have hg_int : IntervalIntegrable g volume u v :=
      (hg_cont.mono (by rw [Set.uIcc_of_le huv]; exact fun t ht ↦
        ⟨h0.trans ht.1, ht.2.trans hv1⟩)).intervalIntegrable
    refine ⟨?_, ?_⟩
    · calc g u_min * (v - u) = ∫ _ in u..v, g u_min := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in u..v, g t := intervalIntegral.integral_mono_on huv intervalIntegrable_const
              hg_int fun t ht ↦ hmin ⟨h0.trans ht.1, ht.2.trans hv1⟩
    · calc ∫ t in u..v, g t ≤ ∫ _ in u..v, g u_max :=
              intervalIntegral.integral_mono_on huv hg_int intervalIntegrable_const
                fun t ht ↦ hmax ⟨h0.trans ht.1, ht.2.trans hv1⟩
        _ = g u_max * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hae_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hzero : (P.map (X i)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [hmap i, withDensity_apply _ measurableSet_Icc.compl]
      refine setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ ?_
      rw [Set.indicator_of_notMem ht]; simp
    rw [ae_iff]
    simpa [Set.preimage] using (Measure.map_apply (hX_meas i) measurableSet_Icc.compl).symm.trans
      hzero
  exact ⟨g u_min, g u_max, hg_pos u_min hu_min, hg_pos u_max hu_max,
    fun u hu ↦ ⟨hmin hu, hmax hu⟩, hdiff, hslope, hae_Icc⟩

/-- Independence of the prefix noise block-average bad event from the covariate tuple via Fubini. -/
private lemma measureReal_sorted_blockAvg_bad_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n L : ℕ} (hL : 0 < L)
    {X ε : ℕ → Ω → ℝ} {c : ℝ≥0} (hc : 0 < c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hε_indep : iIndepFun ε P) (hε_sub : ∀ i, HasSubgaussianMGF (ε i) c P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P) :
    P.real {ω | ∃ i j : Fin n, i ≤ j ∧ L ≤ j.val - i.val + 1 ∧
      δ ≤ |blockAvg (fun k : Fin n ↦ ε (Tuple.sort (fun r : Fin n ↦ X r.val ω) k).val ω) i j|} ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  let Xn : Ω → Fin n → ℝ := fun ω i ↦ X i.val ω
  let εn : Ω → Fin n → ℝ := fun ω i ↦ ε i.val ω
  have hXn_meas : Measurable Xn := Measurable.of_eval fun i ↦ hX_meas i.val
  have hεn_meas : Measurable εn := Measurable.of_eval fun i ↦ hε_meas i.val
  have hindep_n : IndepFun Xn εn P :=
    hXε_indep.comp (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val)
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val)
  let B : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | ∃ i j : Fin n, i ≤ j ∧ L ≤ j.val - i.val + 1 ∧
      δ ≤ |blockAvg (fun k : Fin n ↦ p.2 (Tuple.sort p.1 k)) i j|}
  have hB_meas : MeasurableSet B := by
    have hEq : B = ⋃ σ : Equiv.Perm (Fin n),
        ({p : (Fin n → ℝ) × (Fin n → ℝ) | Tuple.sort p.1 = σ} ∩
          ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≤ j), ⋃ (_ : L ≤ j.val - i.val + 1),
            {p : (Fin n → ℝ) × (Fin n → ℝ) |
              δ ≤ |blockAvg (fun k : Fin n ↦ p.2 (σ k)) i j|}) := by
      ext p; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨i, j, hij, hlen, hge⟩ ↦ ⟨Tuple.sort p.1, rfl, i, j, hij, hlen, hge⟩,
        fun ⟨σ, hσ, i, j, hij, hlen, hge⟩ ↦ ⟨i, j, hij, hlen, hσ ▸ hge⟩⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun σ ↦ ?_
    have hsort_meas : MeasurableSet {x : Fin n → ℝ | Tuple.sort x = σ} := by
      have heq : {x : Fin n → ℝ | Tuple.sort x = σ} =
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x (σ i) ≤ x (σ j)}) ∩
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : σ j < σ i),
            {x : Fin n → ℝ | x (σ i) < x (σ j)}) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        rw [eq_comm, Tuple.eq_sort_iff]
        refine ⟨fun ⟨hmono, hstab⟩ ↦ ⟨fun i j hij ↦ hmono hij, fun i j hij hji ↦
          (hmono hij).lt_of_ne fun hEq ↦ not_le_of_gt hji (hstab hij hEq)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, fun i j hij hEq ↦ by
            by_contra hnot; push Not at hnot; linarith [h2 i j hij hnot]⟩⟩
      rw [heq]
      exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun _ ↦
            measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j)))
    refine (hsort_meas.preimage measurable_fst).inter
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ ?_)
    have hbm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        |blockAvg (fun k : Fin n ↦ p.2 (σ k)) i j|) := by
      simp_rw [blockAvg_def]
      exact continuous_abs.measurable.comp
        ((Finset.measurable_sum (Finset.Icc i j) fun k _ ↦
          (measurable_pi_apply (σ k)).comp measurable_snd).div_const _)
    exact measurableSet_le measurable_const hbm
  have hpre : {ω | ∃ i j : Fin n, i ≤ j ∧ L ≤ j.val - i.val + 1 ∧
      δ ≤ |blockAvg (fun k : Fin n ↦ ε (Tuple.sort (fun r : Fin n ↦ X r.val ω) k).val ω) i j|} =
      (fun ω ↦ (Xn ω, εn ω)) ⁻¹' B := rfl
  have : IsProbabilityMeasure (P.map Xn) :=
    (Measure.isProbabilityMeasure_map_iff hXn_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map εn) :=
    (Measure.isProbabilityMeasure_map_iff hεn_meas.aemeasurable).mpr inferInstance
  have hprod := hindep_n.map_prod_eq_prod_map_map hXn_meas.aemeasurable hεn_meas.aemeasurable
  have hslice : ∀ x : Fin n → ℝ,
      (P.map εn) (Prod.mk x ⁻¹' B) ≤
        ENNReal.ofReal (2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ)))) := by
    intro x
    set σ := Tuple.sort x
    have hpre_x : εn ⁻¹' (Prod.mk x ⁻¹' B) =
        {ω | ∃ i j : Fin n, i ≤ j ∧ L ≤ j.val - i.val + 1 ∧
          δ ≤ |(∑ k ∈ Finset.Icc i j, ε (σ k).val ω) / ((j.val - i.val + 1 : ℕ) : ℝ)|} := by
      ext ω; simp [B, blockAvg_def, εn, σ]
    rw [Measure.map_apply hεn_meas (hB_meas.preimage measurable_prodMk_left), hpre_x]
    have hbound := measureReal_sup_blockAvg_ge_le_of_hasSubgaussianMGF hL
      (hε_indep.precomp (Fin.val_injective.comp σ.injective))
      (fun j ↦ hε_sub (σ j).val) hc hδ
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hbound
  have hmeas_le : P ((fun ω ↦ (Xn ω, εn ω)) ⁻¹' B) ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ)))) := by
    rw [← Measure.map_apply (hXn_meas.prodMk hεn_meas) hB_meas, hprod, Measure.prod_apply hB_meas]
    calc ∫⁻ x, (P.map εn) (Prod.mk x ⁻¹' B) ∂(P.map Xn)
        ≤ ∫⁻ _x, ENNReal.ofReal (2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))))
            ∂(P.map Xn) := lintegral_mono hslice
      _ = ENNReal.ofReal (2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ)))) := by
            rw [lintegral_const, measure_univ, mul_one]
  rw [hpre, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans
    (ENNReal.toReal_ofReal (by positivity)).le

/-- **Almost-sure $O(n^{-1/3} (\log n)^{1/3})$ uniform convergence rate** for the isotonic
regression estimator on any compact interior interval $[a, b] \subset (0, 1)$. -/
theorem eventually_sup_isotonicStepFun_sub_le_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : ℕ → Ω → ℝ} {f₀ g : ℝ → ℝ} {a b a' b' L_f : ℝ} {c : ℝ≥0}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hLf : 0 ≤ L_f) (hc : 0 < c)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) c P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc a b,
      |isotonicStepFun (fun i : Fin n ↦ X i.val ω)
          (fun i : Fin n ↦ f₀ (X i.val ω) + ε i.val ω) u - f₀ u| ≤
        C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
  obtain ⟨g_min, g_max, hg_min, _, _, _, hG_slope, hae_Icc⟩ :=
    density_Icc_properties hX_meas hg_cont hg_pos hX_map
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hX_map0 : ∀ i, P.map (X i) = μX := fun i ↦ (hX_map i).trans (hX_map 0).symm
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hX_map0
    (α := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  let Ln : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ))
  let δn : ℕ → ℝ := fun n ↦ √(8 * (c : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)
  let E : ℕ → Set Ω := fun n ↦
    if n < 3 then ∅ else
      {ω | ∃ i j : Fin n, i ≤ j ∧ Ln n ≤ j.val - i.val + 1 ∧
        δn n ≤ |blockAvg
          (fun k : Fin n ↦ ε (Tuple.sort (fun r : Fin n ↦ X r.val ω) k).val ω) i j|}
  have hc_pos : (0 : ℝ) < c := mod_cast hc
  have hE_bound : ∀ᶠ n : ℕ in atTop, P.real (E n) ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hLn_pos : 0 < Ln n := Nat.ceil_pos.mpr (by positivity)
    simp only [E, ite_eq_right (by omega : ¬ n < 3)]
    refine (measureReal_sorted_blockAvg_bad_le hLn_pos hc (by positivity) hX_meas hε_meas hε_indep
      hε_sub hXε_indep).trans ?_
    have hLn_ge : (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ) ≤ (Ln n : ℝ) := Nat.le_ceil _
    have hprod_ge : 8 * (c : ℝ) * Real.log n ≤ (Ln n : ℝ) * (δn n) ^ 2 := by
      have hδsq : (δn n) ^ 2 =
          8 * (c : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log n) ^ (2 / 3 : ℝ) := by
        simp only [δn, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * (c : ℝ))]
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast ((Real.log n) ^ _), ← Real.rpow_mul hlog_pos.le]; norm_num
      have hmul_eq : ((n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)) * (δn n) ^ 2 =
          8 * (c : ℝ) * Real.log n := by
        rw [hδsq]
        have h1 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h2 : (Real.log n) ^ (1 / 3 : ℝ) * (Real.log n) ^ (2 / 3 : ℝ) = Real.log n := by
          rw [← Real.rpow_add hlog_pos]; norm_num
        calc ((n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)) *
              (8 * (c : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log n) ^ (2 / 3 : ℝ))
            = 8 * (c : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) *
              ((Real.log n) ^ (1 / 3 : ℝ) * (Real.log n) ^ (2 / 3 : ℝ)) := by ring
          _ = 8 * (c : ℝ) * Real.log n := by rw [h1, h2]; ring
      rw [← hmul_eq]; exact mul_le_mul_of_nonneg_right hLn_ge (sq_nonneg _)
    have hexp_le : Real.exp (-(Ln n : ℝ) * (δn n) ^ 2 / (2 * (c : ℝ))) ≤ (n : ℝ) ^ (-4 : ℝ) := by
      have hrew : Real.exp (-(4 : ℝ) * Real.log n) = (n : ℝ) ^ (-4 : ℝ) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [← hrew]
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (c : ℝ))]; linarith
    calc 2 * (n : ℝ) ^ 2 * Real.exp (-(Ln n : ℝ) * (δn n) ^ 2 / (2 * (c : ℝ)))
        ≤ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-4 : ℝ) := by gcongr
      _ = 2 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-4 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = 2 * (n : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hsum_E : Summable (fun n : ℕ ↦ P.real (E n)) := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_nat_rpow (p := (-2 : ℝ))).mpr (by norm_num) |>.mul_left 2) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hE_bound] with n hn
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have hnoise_ae := MeasureTheory.ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum_E)
  let C : ℝ := L_f * (5 / g_min) + √(8 * (c : ℝ)) + 1
  refine ⟨C, by positivity, ?_⟩
  have hlog_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log n :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 1
  have hrpow_log_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-1 : ℝ) * Real.log n) ^ (1 / 3 : ℝ))
        atTop (𝓝 ((0 : ℝ) ^ (1 / 3 : ℝ))) := by
      have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, pow_one, one_mul, add_zero] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
            tendsto_natCast_atTop_atTop
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) * Real.log n) atTop (𝓝 0) := by
        refine hdiv.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [Real.rpow_neg_one, div_eq_inv_mul, mul_comm]
      exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp
        hmul
    rw [Real.zero_rpow (by norm_num)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hlog_nn, ← Real.rpow_mul hn_pos.le]; norm_num
  have hmargin_ev : ∀ᶠ n : ℕ in atTop,
      (((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) <
        g_min * min (a - a') (b' - b) ∧
      (((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) ≤
        5 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
    have hmin_pos : 0 < g_min * min (a - a') (b' - b) :=
      mul_pos hg_min (lt_min (sub_pos.mpr ha'a) (sub_pos.mpr hbb'))
    have hrate_small := hrpow_log_zero.eventually
      (gt_mem_nhds (div_pos hmin_pos (by norm_num : (0 : ℝ) < 5)))
    filter_upwards [eventually_ge_atTop (8 : ℕ), hlog_ge1, hrate_small] with n hn8 hlog1 hsmall
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_rpow : (1 : ℝ) ≤ (Real.log n) ^ (1 / 3 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
    have hLn_ub : ((Ln n + 1 : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ) + 2 := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)
        by positivity)
      push_cast; linarith
    have h2_le : (2 : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
        have : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        calc (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := this
          _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
          _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hdiv_eq : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      calc (2 : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) := hdiv_eq
        _ ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le _) hlog_rpow
    have hks_le : (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤
        (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le _) hlog_rpow)
    have hdiv_ln : ((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
      have h1 : ((n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)) / (n : ℝ) =
          (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
        rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      calc ((Ln n + 1 : ℕ) : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ) + 2) / (n : ℝ) := by gcongr
        _ = ((n : ℝ) ^ (2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)) / (n : ℝ) + 2 / (n : ℝ) :=
            add_div _ _ _
        _ ≤ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by linarith
    have htot : ((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤
        5 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
      have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by positivity
      linarith
    refine ⟨?_, htot⟩
    have : 5 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) <
        g_min * min (a - a') (b' - b) := by
      rwa [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5), mul_comm] at hsmall
    linarith
  filter_upwards [hKS_ae, hall_Icc, hnoise_ae] with ω hKSω hIccω hnoiseω
  filter_upwards [hKSω, hnoiseω, hmargin_ev, eventually_ge_atTop (3 : ℕ)] with
      n hKSn hnoisen ⟨hmarg, htot⟩ hn3 u hu
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLn_pos : 0 < Ln n := Nat.ceil_pos.mpr (by positivity)
  simp only [E, ite_eq_right (by omega : ¬ n < 3), Set.mem_ofPred_eq, not_exists, not_and,
    not_le] at hnoisen
  have hbound := sup_isotonicStepFun_sub_le_of_blockAvg_bound (by omega : 0 < n) hLn_pos
    (fun i : Fin n ↦ X i.val ω) (fun i : Fin n ↦ ε i.val ω) (G := fun x ↦ μX.real (Set.Iic x))
    ha'0 ha'a hab hbb' hb'1 hg_min hLf
    (fun i ↦ hIccω i.val) hf₀_mono hf₀_lip hG_slope (fun x _ ↦ hKSn x) hmarg
    (fun i j hij hlen ↦ (hnoisen i j hij hlen).le) u hu
  refine hbound.trans ?_
  have hrate_nn : 0 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by positivity
  have h1 : L_f * ((((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) / g_min) ≤
      L_f * (5 / g_min) * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
    calc L_f * ((((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) / g_min)
        ≤ L_f * ((5 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))) / g_min) := by
            gcongr
      _ = L_f * (5 / g_min) * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by ring
  have h2 : δn n = √(8 * (c : ℝ)) * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
    simp only [δn]; ring
  calc L_f * ((((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) / g_min) + δn n
      ≤ (L_f * (5 / g_min) + √(8 * (c : ℝ))) *
          ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by linarith
    _ ≤ C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by dsimp only [C]; nlinarith

end UniformIsotonicRate

/-! ### 2. `K`-Block Abel-Summation Bounds for Weighted `barPsi - ψ` Sums -/

section KBlockAbel

/-- Selection point behind `barPsiVal`. -/
private noncomputable def barPsiPoint {n : ℕ} (x y : Fin n → ℝ) (f₀ : ℝ → ℝ) (c : ℝ) : ℝ := by
  classical
  exact
    let L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c}
    if L.Nonempty then
      if hex : ∃ s ∈ L, f₀ s = c then Classical.choose hex
      else if ∀ w ∈ L, c < f₀ w then sInf L else sSup L
    else 0

private lemma barPsi_eq_comp_barPsiPoint {n : ℕ} (x y : Fin n → ℝ) (f₀ ψ : ℝ → ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    barPsi x y f₀ ψ u = ψ (barPsiPoint x y f₀ (isotonicStepFun x y u)) := by
  classical
  rw [barPsi_def]
  have hL_ne : {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u}.Nonempty :=
    ⟨u, hu, rfl⟩
  change (let L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u}
      if L.Nonempty then
        if hex : ∃ s ∈ L, f₀ s = isotonicStepFun x y u then ψ (Classical.choose hex)
        else if ∀ w ∈ L, isotonicStepFun x y u < f₀ w then ψ (sInf L) else ψ (sSup L)
      else 0) =
    ψ (let L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u}
      if L.Nonempty then
        if hex : ∃ s ∈ L, f₀ s = isotonicStepFun x y u then Classical.choose hex
        else if ∀ w ∈ L, isotonicStepFun x y u < f₀ w then sInf L else sSup L
      else 0)
  dsimp only []
  rw [ite_eq_left hL_ne, ite_eq_left hL_ne]
  split_ifs <;> rfl

private lemma monotoneOn_barPsiPoint {n : ℕ} (x y : Fin n → ℝ) (f₀ : ℝ → ℝ) :
    MonotoneOn (fun u ↦ barPsiPoint x y f₀ (isotonicStepFun x y u)) (Set.Icc (0 : ℝ) 1) := by
  classical
  intro u₁ hu₁ u₂ hu₂ h12
  dsimp only []
  rcases (monotone_isotonicStepFun x y h12).eq_or_lt with heq | hlt
  · rw [heq]
  · set c₁ := isotonicStepFun x y u₁
    set c₂ := isotonicStepFun x y u₂
    set L₁ := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c₁}
    set L₂ := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c₂}
    have hL₁_ne : L₁.Nonempty := ⟨u₁, hu₁, rfl⟩
    have hL₂_ne : L₂.Nonempty := ⟨u₂, hu₂, rfl⟩
    have hlt_sets : ∀ w₁ ∈ L₁, ∀ w₂ ∈ L₂, w₁ ≤ w₂ := fun w₁ hw₁ w₂ hw₂ ↦ by
      by_contra hgt; push Not at hgt
      linarith [monotone_isotonicStepFun x y hgt.le, hw₁.2, hw₂.2]
    have hL₁_bddB : BddBelow L₁ := ⟨0, fun _ hw ↦ hw.1.1⟩
    have hL₁_bddA : BddAbove L₁ := ⟨1, fun _ hw ↦ hw.1.2⟩
    have hL₂_bddB : BddBelow L₂ := ⟨0, fun _ hw ↦ hw.1.1⟩
    have hL₂_bddA : BddAbove L₂ := ⟨1, fun _ hw ↦ hw.1.2⟩
    have hp₁_le : barPsiPoint x y f₀ c₁ ≤ sSup L₁ := by
      unfold barPsiPoint; dsimp only []; rw [ite_eq_left hL₁_ne]
      split_ifs with hex hgt
      · exact le_csSup hL₁_bddA (Classical.choose_spec hex).1
      · obtain ⟨w₀, hw₀⟩ := hL₁_ne
        exact (csInf_le hL₁_bddB hw₀).trans (le_csSup hL₁_bddA hw₀)
      · exact le_rfl
    have hp₂_ge : sInf L₂ ≤ barPsiPoint x y f₀ c₂ := by
      unfold barPsiPoint; dsimp only []; rw [ite_eq_left hL₂_ne]
      split_ifs with hex hgt
      · exact csInf_le hL₂_bddB (Classical.choose_spec hex).1
      · exact le_rfl
      · obtain ⟨w₀, hw₀⟩ := hL₂_ne
        exact (csInf_le hL₂_bddB hw₀).trans (le_csSup hL₂_bddA hw₀)
    exact hp₁_le.trans ((csSup_le hL₁_ne fun w₁ hw₁ ↦ le_csInf hL₂_ne fun w₂ hw₂ ↦
      hlt_sets w₁ hw₁ w₂ hw₂).trans hp₂_ge)

private lemma abs_barPsiPoint_sub_le_of_levelSet_subset {n : ℕ} (x y : Fin n → ℝ) {f₀ : ℝ → ℝ}
    {a b m_slope u : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m_slope)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hu : u ∈ Set.Icc a b)
    (hL_sub : {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u} ⊆
      Set.Icc a b) :
    |barPsiPoint x y f₀ (isotonicStepFun x y u) - u| ≤
      |isotonicStepFun x y u - f₀ u| / m_slope := by
  classical
  set c := isotonicStepFun x y u
  set L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = c}
  have huL : u ∈ L := ⟨⟨ha0.trans hu.1, hu.2.trans hb1⟩, rfl⟩
  have hL_ne : L.Nonempty := ⟨u, huL⟩
  have hL_bddB : BddBelow L := ⟨a, fun _ hw ↦ (hL_sub hw).1⟩
  have hL_bddA : BddAbove L := ⟨b, fun _ hw ↦ (hL_sub hw).2⟩
  have hord : Set.OrdConnected L := ⟨fun w₁ hw₁ w₂ hw₂ z hz ↦
    ⟨⟨hw₁.1.1.trans hz.1, hz.2.trans hw₂.1.2⟩, by
      have h1 := monotone_isotonicStepFun x y hz.1
      have h2 := monotone_isotonicStepFun x y hz.2
      linarith [hw₁.2, hw₂.2]⟩⟩
  rw [le_div_iff₀ hm, mul_comm]
  unfold barPsiPoint; dsimp only []; rw [ite_eq_left hL_ne]
  split_ifs with hex hgt
  · set s := Classical.choose hex
    have hs_Icc : s ∈ Set.Icc a b := hL_sub (Classical.choose_spec hex).1
    have hfs : f₀ s = c := (Classical.choose_spec hex).2
    rcases le_total s u with hsu | hus
    · rw [abs_of_nonpos (sub_nonpos.mpr hsu), neg_sub]
      have h1 := hf₀_mono s u hs_Icc.1 hsu hu.2; rw [hfs] at h1
      have h2 : f₀ u - c ≤ |c - f₀ u| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hus)]
      have h1 := hf₀_mono u s hu.1 hus hs_Icc.2; rw [hfs] at h1
      exact h1.trans (le_abs_self _)
  · set τ := sInf L
    have hτ_le_u : τ ≤ u := csInf_le hL_bddB huL
    have ha_le_τ : a ≤ τ := le_csInf hL_ne fun _ hw ↦ (hL_sub hw).1
    have : (nhdsWithin τ L).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hL_ne hL_bddB)
    have hc_le : c ≤ f₀ τ :=
      ge_of_tendsto ((hf₀ τ ⟨ha_le_τ, hτ_le_u.trans hu.2⟩).mono_left (nhdsWithin_mono τ hL_sub))
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hgt w hw).le)
    rw [abs_of_nonpos (sub_nonpos.mpr hτ_le_u), neg_sub]
    have h1 := hf₀_mono τ u ha_le_τ hτ_le_u hu.2
    have h2 : f₀ u - c ≤ |c - f₀ u| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hlt_all : ∀ w ∈ L, f₀ w < c := by
      push Not at hgt; obtain ⟨w₀, hw₀L, hw₀_le⟩ := hgt
      have hw₀_lt : f₀ w₀ < c := lt_of_le_of_ne hw₀_le fun h ↦ hex ⟨w₀, hw₀L, h⟩
      intro w hwL; by_contra hnot; push Not at hnot
      have hw_gt : c < f₀ w := lt_of_le_of_ne hnot fun h ↦ hex ⟨w, hwL, h.symm⟩
      rcases le_total w₀ w with hw0w | hww0
      · have hsub := hord.out hw₀L hwL
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hw0w (hf₀.mono (hsub.trans hL_sub))
          ⟨hw₀_lt.le, hw_gt.le⟩
        exact hex ⟨s, hsub hs, hfs⟩
      · have hsub := hord.out hwL hw₀L
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hww0 (hf₀.mono (hsub.trans hL_sub))
          ⟨hw₀_lt.le, hw_gt.le⟩
        exact hex ⟨s, hsub hs, hfs⟩
    set τ' := sSup L
    have hu_le_τ' : u ≤ τ' := le_csSup hL_bddA huL
    have hτ'_le_b : τ' ≤ b := csSup_le hL_ne fun _ hw ↦ (hL_sub hw).2
    have : (nhdsWithin τ' L).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hL_ne hL_bddA)
    have hle_c : f₀ τ' ≤ c :=
      le_of_tendsto ((hf₀ τ' ⟨hu.1.trans hu_le_τ', hτ'_le_b⟩).mono_left (nhdsWithin_mono τ' hL_sub))
        (eventually_nhdsWithin_of_forall fun w hw ↦ (hlt_all w hw).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hu_le_τ')]
    exact le_trans (by linarith [hf₀_mono u τ' hu.1 hu_le_τ' hτ'_le_b]) (le_abs_self (c - f₀ u))

private lemma exists_monotone_barPsi_rep {n : ℕ} (x y : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a t_lo t_hi b m_slope L_ψ E_sup : ℝ}
    (ha0 : 0 ≤ a) (hat : a < t_lo) (ht : t_lo ≤ t_hi) (htb : t_hi < b) (hb1 : b ≤ 1)
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m_slope)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ) (hE : 0 ≤ E_sup)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc t_lo t_hi → ψ w = 0)
    (hclose : ∀ w ∈ Set.Icc a b, |isotonicStepFun x y w - f₀ w| ≤ E_sup)
    (hE_small : 2 * E_sup < m_slope * min (t_lo - a) (b - t_hi)) :
    ∃ s : ℝ → ℝ, MonotoneOn s (Set.Icc a b) ∧
      (∀ u ∈ Set.Icc a b, s u ∈ Set.Icc a b) ∧
      (∀ u ∈ Set.Icc a b, |s u - u| ≤ E_sup / m_slope) ∧
      (∀ u ∈ Set.Icc a b, barPsi x y f₀ ψ u = ψ (s u)) := by
  have hclose_strict : ∀ w ∈ Set.Icc a b,
      |isotonicStepFun x y w - f₀ w| < (m_slope / 2) * min (t_lo - a) (b - t_hi) :=
    fun w hw ↦ (hclose w hw).trans_lt (by linarith)
  have hsep := isotonicStepFun_lt_of_close x y hat ht htb hf₀_mono hclose_strict
  have hψ_open : ∀ w, w ∉ Set.Ioo t_lo t_hi → ψ w = 0 := by
    have hzero_end : ∀ (t : ℝ), t ∈ Set.Icc a b →
        (∀ η > 0, ∃ w ∈ Set.Icc a b, |t - w| ≤ η ∧ ψ w = 0) → ψ t = 0 := fun t ht' happrox ↦ by
      by_contra hne
      have hpos : 0 < |ψ t| := abs_pos.mpr hne
      obtain ⟨w, hw_Icc, hdist, hw0⟩ := happrox (|ψ t| / (2 * (L_ψ + 1))) (by positivity)
      have hlip := hψ_lip t ht' w hw_Icc; rw [hw0, sub_zero] at hlip
      have hbound : L_ψ * (|ψ t| / (2 * (L_ψ + 1))) < |ψ t| := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (L_ψ + 1))]; nlinarith
      linarith [mul_le_mul_of_nonneg_left hdist hLψ]
    have hz1 : ψ t_lo = 0 := hzero_end t_lo ⟨hat.le, ht.trans htb.le⟩ fun η hη ↦ by
      set d := min ((t_lo - a) / 2) η; have hd : 0 < d := lt_min (by linarith) hη
      refine ⟨t_lo - d, ⟨by linarith [min_le_left ((t_lo - a) / 2) η], by linarith⟩, ?_,
        hψ_supp _ fun h ↦ by linarith [h.1]⟩
      rw [show t_lo - (t_lo - d) = d by ring, abs_of_pos hd]; exact min_le_right _ _
    have hz2 : ψ t_hi = 0 := hzero_end t_hi ⟨hat.le.trans ht, htb.le⟩ fun η hη ↦ by
      set d := min ((b - t_hi) / 2) η; have hd : 0 < d := lt_min (by linarith) hη
      refine ⟨t_hi + d, ⟨by linarith, by linarith [min_le_left ((b - t_hi) / 2) η]⟩, ?_,
        hψ_supp _ fun h ↦ by linarith [h.2]⟩
      rw [show t_hi - (t_hi + d) = -d by ring, abs_neg, abs_of_pos hd]; exact min_le_right _ _
    intro w hw
    by_cases hmem : w ∈ Set.Icc t_lo t_hi
    · rcases hmem.1.eq_or_lt with rfl | h1
      · exact hz1
      · rcases hmem.2.eq_or_lt with rfl | h2
        · exact hz2
        · exact absurd ⟨h1, h2⟩ hw
    · exact hψ_supp w hmem
  let p : ℝ → ℝ := fun u ↦ barPsiPoint x y f₀ (isotonicStepFun x y u)
  have hp_mono : MonotoneOn p (Set.Icc a b) :=
    (monotoneOn_barPsiPoint x y f₀).mono fun u hu ↦ ⟨ha0.trans hu.1, hu.2.trans hb1⟩
  have hab : a ≤ b := hat.le.trans (ht.trans htb.le)
  set r : ℝ := E_sup / m_slope
  have hr_nn : 0 ≤ r := div_nonneg hE hm.le
  let s' : ℝ → ℝ := fun u ↦ max a (min b (max (u - r) (min (u + r) (p u))))
  have hs'_mono : MonotoneOn s' (Set.Icc a b) := fun u₁ hu₁ u₂ hu₂ h12 ↦
    max_le_max_left a (min_le_min_left b
      (max_le_max (sub_le_sub_right h12 r) (min_le_min (by linarith) (hp_mono hu₁ hu₂ h12))))
  have hs'_mem : ∀ u ∈ Set.Icc a b, s' u ∈ Set.Icc a b := fun _ _ ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hs'_dist : ∀ u ∈ Set.Icc a b, |s' u - u| ≤ r := fun u hu ↦ by
    have hlo : u - r ≤ s' u := by
      dsimp only [s']
      rcases le_total (u - r) a with hle | hge
      · exact hle.trans (le_max_left _ _)
      · exact (le_min (by linarith [hu.2]) (le_max_left _ _)).trans (le_max_right _ _)
    have hhi : s' u ≤ u + r := by
      dsimp only [s']
      exact max_le (by linarith [hu.1]) ((min_le_right _ _).trans
        (max_le (by linarith) (min_le_left _ _)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs'_eq : ∀ u ∈ Set.Icc a b, barPsi x y f₀ ψ u = ψ (s' u) := fun u hu ↦ by
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hu.1, hu.2.trans hb1⟩
    set L := {w ∈ Set.Icc (0 : ℝ) 1 | isotonicStepFun x y w = isotonicStepFun x y u}
    have huL : u ∈ L := ⟨hu01, rfl⟩
    have hL_ne : L.Nonempty := ⟨u, huL⟩
    by_cases hhit : ∃ w₀ ∈ L, w₀ ∈ Set.Ioo t_lo t_hi
    · obtain ⟨w₀, hw₀L, hw₀_Ioo⟩ := hhit
      have hL_sub : L ⊆ Set.Icc a b := fun w hw ↦ by
        have hfw : isotonicStepFun x y w = isotonicStepFun x y w₀ := hw.2.trans hw₀L.2.symm
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          linarith [monotone_isotonicStepFun x y hlt.le, monotone_isotonicStepFun x y hw₀_Ioo.1.le]
        · by_contra hgt; push Not at hgt
          linarith [monotone_isotonicStepFun x y hgt.le, monotone_isotonicStepFun x y hw₀_Ioo.2.le]
      have hp_dist : |p u - u| ≤ r :=
        (abs_barPsiPoint_sub_le_of_levelSet_subset x y ha0 hb1 hf₀ hm hf₀_mono hu hL_sub).trans
          (div_le_div_of_nonneg_right (hclose u hu) hm.le)
      have hp_mem : p u ∈ Set.Icc a b := by
        classical
        dsimp only [p]; unfold barPsiPoint; dsimp only []; rw [ite_eq_left hL_ne]
        split_ifs with hex hgt
        · exact hL_sub (Classical.choose_spec hex).1
        · exact ⟨le_csInf hL_ne fun _ hw ↦ (hL_sub hw).1,
            (csInf_le ⟨a, fun _ hw ↦ (hL_sub hw).1⟩ huL).trans hu.2⟩
        · exact ⟨hu.1.trans (le_csSup ⟨b, fun _ hw ↦ (hL_sub hw).2⟩ huL),
            csSup_le hL_ne fun _ hw ↦ (hL_sub hw).2⟩
      have hclamp : s' u = p u := by
        have h1 : min (u + r) (p u) = p u := min_eq_right (by linarith [(abs_le.mp hp_dist).2])
        have h2 : max (u - r) (p u) = p u := max_eq_right (by linarith [(abs_le.mp hp_dist).1])
        dsimp only [s']; rw [h1, h2, min_eq_right hp_mem.2, max_eq_right hp_mem.1]
      rw [hclamp, barPsi_eq_comp_barPsiPoint x y f₀ ψ hu01]
    · push Not at hhit
      rw [barPsi_eq_comp_barPsiPoint x y f₀ ψ hu01]
      rcases le_or_gt t_hi t_lo with hte | htlt
      · rw [hψ_open _ fun h ↦ by linarith [h.1, h.2], hψ_open _ fun h ↦ by linarith [h.1, h.2]]
      · have hord : Set.OrdConnected L := ⟨fun w₁ hw₁ w₂ hw₂ z hz ↦
          ⟨⟨hw₁.1.1.trans hz.1, hz.2.trans hw₂.1.2⟩, by
            have h1 := monotone_isotonicStepFun x y hz.1
            have h2 := monotone_isotonicStepFun x y hz.2
            linarith [hw₁.2, hw₂.2]⟩⟩
        have hu_side : u ≤ t_lo ∨ t_hi ≤ u := by
          by_contra h; push Not at h; exact hhit u huL ⟨h.1, h.2⟩
        rcases hu_side with hut1 | ht2u
        · have hL_le : ∀ w ∈ L, w ≤ t_lo := fun w hw ↦ by
            by_contra hnot; push Not at hnot
            have hw_ge : t_hi ≤ w := by
              by_contra hlt2; push Not at hlt2; exact hhit w hw ⟨hnot, hlt2⟩
            exact hhit ((t_lo + t_hi) / 2) (hord.out huL hw ⟨by linarith, by linarith⟩)
              ⟨by linarith, by linarith⟩
          have hL_bddB : BddBelow L := ⟨0, fun _ hw ↦ hw.1.1⟩
          have hp_le : p u ≤ t_lo := by
            classical
            dsimp only [p]; unfold barPsiPoint; dsimp only []; rw [ite_eq_left hL_ne]
            split_ifs with hex hgt
            · exact hL_le _ (Classical.choose_spec hex).1
            · exact (csInf_le hL_bddB huL).trans hut1
            · exact csSup_le hL_ne hL_le
          have hs'_le : s' u ≤ t_lo :=
            max_le hat.le ((min_le_right _ _).trans
              (max_le (by linarith) ((min_le_right _ _).trans hp_le)))
          rw [hψ_open _ fun h ↦ by linarith [h.1, hp_le],
            hψ_open _ fun h ↦ by linarith [h.1, hs'_le]]
        · have hL_ge : ∀ w ∈ L, t_hi ≤ w := fun w hw ↦ by
            by_contra hnot; push Not at hnot
            have hw_le : w ≤ t_lo := by
              by_contra hgt1; push Not at hgt1; exact hhit w hw ⟨hgt1, hnot⟩
            exact hhit ((t_lo + t_hi) / 2) (hord.out hw huL ⟨by linarith, by linarith⟩)
              ⟨by linarith, by linarith⟩
          have hp_ge : t_hi ≤ p u := by
            classical
            dsimp only [p]; unfold barPsiPoint; dsimp only []; rw [ite_eq_left hL_ne]
            split_ifs with hex hgt
            · exact hL_ge _ (Classical.choose_spec hex).1
            · exact le_csInf hL_ne hL_ge
            · exact ht2u.trans (le_csSup ⟨1, fun _ hw ↦ hw.1.2⟩ huL)
          have hs'_ge : t_hi ≤ s' u :=
            (le_min htb.le ((le_min (by linarith) hp_ge).trans (le_max_right _ _))).trans
              (le_max_right _ _)
          rw [hψ_open _ fun h ↦ by linarith [h.2, hp_ge],
            hψ_open _ fun h ↦ by linarith [h.2, hs'_ge]]
  exact ⟨s', hs'_mono, hs'_mem, hs'_dist, hs'_eq⟩

/-- **Deterministic `K`-block Abel-summation bound** for the weighted empirical noise sum
$\left|n^{-1} \sum_i (\bar\psi(x_i) - \psi(x_i)) \varepsilon_i\right|$. -/
theorem abs_sum_barPsi_sub_mul_le_of_block_max {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (x y ε : Fin n → ℝ) {f₀ ψ : ℝ → ℝ}
    {a t_lo t_hi b m_slope L_ψ E_sup M_blk : ℝ}
    (ha0 : 0 ≤ a) (hat : a < t_lo) (ht : t_lo ≤ t_hi) (htb : t_hi < b) (hb1 : b ≤ 1)
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m_slope)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ) (hE : 0 ≤ E_sup) (hM : 0 ≤ M_blk)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc t_lo t_hi → ψ w = 0)
    (hclose : ∀ w ∈ Set.Icc a b, |isotonicStepFun x y w - f₀ w| ≤ E_sup)
    (hE_small : 2 * E_sup < m_slope * min (t_lo - a) (b - t_hi))
    (hM_blk : ∀ r : Fin K,
      let z : ℕ → ℝ := fun q ↦ a + (q : ℝ) * ((b - a) / (K : ℝ))
      ∀ t : ℝ, z r.val ≤ t → t ≤ z (r.val + 1) →
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ t), ε i| ≤ M_blk) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i| ≤
      (n : ℝ)⁻¹ * L_ψ * (2 * (b - a) + 3 * (K : ℝ) * (E_sup / m_slope)) * M_blk := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hab : a < b := lt_of_lt_of_le hat (ht.trans htb.le)
  have hclose_strict : ∀ w ∈ Set.Icc a b,
      |isotonicStepFun x y w - f₀ w| < (m_slope / 2) * min (t_lo - a) (b - t_hi) :=
    fun w hw ↦ (hclose w hw).trans_lt (by linarith)
  obtain ⟨s, hs_mono, hs_mem, hs_dist, hs_eq⟩ := exists_monotone_barPsi_rep x y ha0 hat ht htb hb1
    hf₀ hm hf₀_mono hLψ hE hψ_lip hψ_supp hclose hE_small
  set δ : ℝ := (b - a) / (K : ℝ)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) hK_pos
  set z : ℕ → ℝ := fun q ↦ a + (q : ℝ) * δ
  have hz0 : z 0 = a := by simp [z]
  have hzK : z K = b := by simp only [z, δ]; field_simp [hK_pos.ne']; ring
  have hz_step : ∀ q : ℕ, z (q + 1) - z q = δ := fun q ↦ by
    simp only [z, Nat.cast_add, Nat.cast_one]; ring
  have hz_mono : ∀ q₁ q₂ : ℕ, q₁ ≤ q₂ → z q₁ ≤ z q₂ := fun q₁ q₂ hq ↦ by
    have : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
    simp only [z]; nlinarith
  have hz_mem : ∀ q ≤ K, z q ∈ Set.Icc a b := fun q hq ↦
    ⟨hz0 ▸ hz_mono 0 q (Nat.zero_le q), hzK ▸ hz_mono q K hq⟩
  set Bset : Fin K → Finset (Fin n) := fun r ↦
    Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ z (r.val + 1))
  have hBdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) Bset := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro i _ h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hz_mono _ _ (Nat.succ_le_of_lt hlt); linarith [h1.2, h2.1]
    · have := hz_mono _ _ (Nat.succ_le_of_lt hgt); linarith [h2.2, h1.1]
  have hzero_a : barPsi x y f₀ ψ a - ψ a = 0 := by
    have hψa : ψ a = 0 := hψ_supp a fun h ↦ by linarith [h.1]
    have hbara : barPsi x y f₀ ψ a = 0 := by
      rw [hs_eq a ⟨le_rfl, hab.le⟩]
      have hd := (abs_le.mp (hs_dist a ⟨le_rfl, hab.le⟩)).2
      have hm1 : E_sup / m_slope < (t_lo - a) / 2 := by
        rw [div_lt_iff₀ hm]; have := min_le_left (t_lo - a) (b - t_hi); nlinarith
      exact hψ_supp (s a) fun h ↦ by linarith [h.1]
    rw [hbara, hψa, sub_self]
  have hsum_part : ∑ i : Fin n, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i =
      ∑ r : Fin K, ∑ i ∈ Bset r, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i := by
    rw [← Finset.sum_biUnion hBdisj]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnotIoc : ¬ (a < x i ∧ x i ≤ b) := by
      intro hIoc; apply hi; rw [Finset.mem_biUnion]
      have hS_ne : (Finset.univ.filter (fun r : Fin K ↦ z r.val < x i)).Nonempty :=
        ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0.symm ▸ hIoc.1⟩⟩
      let r0 := (Finset.univ.filter (fun r : Fin K ↦ z r.val < x i)).max' hS_ne
      have hr0_mem := Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)
      refine ⟨r0, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_mem.2, ?_⟩⟩
      by_cases hlast : r0.val + 1 = K
      · rw [hlast, hzK]; exact hIoc.2
      · by_contra hgt; push Not at hgt
        exact Nat.not_succ_le_self r0.val (Finset.le_max' _ (⟨r0.val + 1, by omega⟩ : Fin K)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
    by_cases hmem : x i ∈ Set.Icc a b
    · rcases eq_or_lt_of_le hmem.1 with heq | hlt
      · rw [← heq, hzero_a, zero_mul]
      · exact (hnotIoc ⟨hlt, hmem.2⟩).elim
    · have hψ0 : ψ (x i) = 0 := hψ_supp (x i) fun h ↦ hmem ⟨hat.le.trans h.1, h.2.trans htb.le⟩
      have hbar0 : barPsi x y f₀ ψ (x i) = 0 :=
        barPsi_eq_zero_of_not_mem_Icc_of_close x y hat ht htb hf₀_mono hLψ hψ_lip hψ_supp
          hclose_strict hmem
      rw [hbar0, hψ0, sub_self, zero_mul]
  have hblk_bound : ∀ r : Fin K,
      |∑ i ∈ Bset r, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i| ≤
        L_ψ * (2 * δ + 3 * (E_sup / m_slope)) * M_blk := by
    intro r
    set xs_vals : Finset ℝ := (Bset r).image x
    rcases xs_vals.eq_empty_or_nonempty with hemp | hne
    · rw [Finset.image_eq_empty.mp hemp, Finset.sum_empty, abs_zero]
      have : 0 ≤ 2 * δ + 3 * (E_sup / m_slope) := by positivity
      positivity
    · let m : ℕ := xs_vals.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hne
      let e : Fin m ≃o xs_vals := xs_vals.orderIsoOfFin rfl
      let v : Fin m → ℝ := fun j ↦ (e j).val
      have hv_strict : StrictMono v := fun _ _ hj ↦ e.strictMono hj
      have hv_mem : ∀ j : Fin m, z r.val < v j ∧ v j ≤ z (r.val + 1) := fun j ↦ by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp (e j).property
        have hbi := (Finset.mem_filter.mp hi).2
        dsimp only [v]; rwa [← hxi]
      have hv_ab : ∀ j : Fin m, v j ∈ Set.Icc a b := fun j ↦
        ⟨(hz_mem r.val (by omega)).1.trans (hv_mem j).1.le,
          (hv_mem j).2.trans (hz_mem (r.val + 1) (by omega)).2⟩
      let w : Fin m → ℝ := fun j ↦ barPsi x y f₀ ψ (v j) - ψ (v j)
      let η : Fin m → ℝ := fun j ↦ ∑ i ∈ (Bset r).filter (fun i ↦ x i = v j), ε i
      have hsum_eq : ∑ i ∈ Bset r, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i =
          ∑ j : Fin m, w j * η j := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := xs_vals)
          (fun i hi ↦ Finset.mem_image_of_mem x hi),
          ← Finset.sum_coe_sort xs_vals, ← Equiv.sum_comp e.toEquiv]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [w, η, v]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hsum_eq]
      have habel := abs_sum_mul_le_abel hm_pos w η
      have hsup_le : (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
          fun q : Fin (m + 1) ↦
            |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q.val), η j|) ≤ M_blk := by
        refine Finset.sup'_le _ _ fun q _ ↦ ?_
        rcases Nat.eq_zero_or_pos q.val with hq0 | hq_pos
        · have : Finset.univ.filter (fun j : Fin m ↦ j.val < q.val) = ∅ := by ext j; simp [hq0]
          rw [this, Finset.sum_empty, abs_zero]; exact hM
        · let q' : Fin m := ⟨q.val - 1, by omega⟩
          have hsum_pref : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q.val), η j =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ v q'), ε i := by
            have hdisj : Set.PairwiseDisjoint
                (Finset.univ.filter (fun j : Fin m ↦ j.val < q.val) : Set (Fin m))
                (fun j : Fin m ↦ (Bset r).filter (fun i ↦ x i = v j)) := by
              intro j₁ _ j₂ _ hne
              rw [Function.onFun, Finset.disjoint_filter]
              intro i _ h1 h2; exact hne (hv_strict.injective (h1.symm.trans h2))
            rw [← Finset.sum_biUnion hdisj]; congr 1; ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Bset]
            constructor
            · rintro ⟨j, hj, ⟨hzi, _⟩, hxi⟩
              exact ⟨hzi, hxi.symm ▸ hv_strict.monotone
                (Fin.le_def.mpr (by change j.val ≤ q.val - 1; omega))⟩
            · rintro ⟨hzi, hxi⟩
              have hbi : i ∈ Bset r := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hzi, hxi.trans (hv_mem q').2⟩
              let j : Fin m := e.symm ⟨x i, Finset.mem_image_of_mem x hbi⟩
              have hvj : v j = x i := by simp [v, j]
              have hjle : j ≤ q' := hv_strict.le_iff_le.mp (hvj.symm ▸ hxi)
              exact ⟨j, by have : j.val ≤ q.val - 1 := hjle; omega,
                ⟨hzi, hxi.trans (hv_mem q').2⟩, hvj.symm⟩
          rw [hsum_pref]; exact hM_blk r (v q') (hv_mem q').1.le (hv_mem q').2
      have hlast_le : |w ⟨m - 1, by omega⟩| ≤ L_ψ * (E_sup / m_slope) := by
        dsimp only [w]
        have hm1_ab := hv_ab ⟨m - 1, by omega⟩
        rw [hs_eq _ hm1_ab]
        exact (hψ_lip _ (hs_mem _ hm1_ab) _ hm1_ab).trans
          (mul_le_mul_of_nonneg_left (hs_dist _ hm1_ab) hLψ)
      have htv_w : discreteTV w ≤ L_ψ * (2 * δ + 2 * (E_sup / m_slope)) := by
        have htv1 : discreteTV (fun j ↦ barPsi x y f₀ ψ (v j)) ≤
            L_ψ * (δ + 2 * (E_sup / m_slope)) := by
          have heq_f : (fun j : Fin m ↦ barPsi x y f₀ ψ (v j)) = ψ ∘ (fun j : Fin m ↦ s (v j)) :=
            funext fun j ↦ hs_eq (v j) (hv_ab j)
          rw [heq_f]
          let lo : ℝ := max a (z r.val - E_sup / m_slope)
          let hi : ℝ := min b (z (r.val + 1) + E_sup / m_slope)
          have h1 := hz_mem r.val (by omega)
          have h2 := hz_mem (r.val + 1) (by omega)
          have hle := hz_mono r.val (r.val + 1) (Nat.le_succ _)
          have hlo_hi : lo ≤ hi :=
            max_le (le_min hab.le (by linarith [h2.1, div_nonneg hE hm.le]))
              (le_min (by linarith [h1.2, div_nonneg hE hm.le])
                (by linarith [div_nonneg hE hm.le]))
          have hsub_ab : Set.Icc lo hi ⊆ Set.Icc a b := fun t ht ↦
            ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
          have hs_mono_j : Monotone (fun j : Fin m ↦ s (v j)) := fun j₁ j₂ hj ↦
            hs_mono (hv_ab j₁) (hv_ab j₂) (hv_strict.monotone hj)
          have hs_mem_j : ∀ j : Fin m, s (v j) ∈ Set.Icc lo hi := fun j ↦ by
            have hd := abs_le.mp (hs_dist (v j) (hv_ab j))
            exact ⟨max_le (hs_mem _ (hv_ab j)).1 (by linarith [(hv_mem j).1]),
              le_min (hs_mem _ (hv_ab j)).2 (by linarith [(hv_mem j).2])⟩
          refine (discreteTV_comp_monotone hlo_hi hLψ hs_mono_j hs_mem_j
            fun u₁ hu₁ u₂ hu₂ ↦ hψ_lip u₁ (hsub_ab hu₁) u₂ (hsub_ab hu₂)).trans
            (mul_le_mul_of_nonneg_left ?_ hLψ)
          have ha_lo : z r.val - E_sup / m_slope ≤ lo := le_max_right _ _
          have hb_hi : hi ≤ z (r.val + 1) + E_sup / m_slope := min_le_right _ _
          linarith [hz_step r.val]
        have htv2 : discreteTV (fun j ↦ ψ (v j)) ≤ L_ψ * δ := by
          have hle_z := hz_mono r.val (r.val + 1) (Nat.le_succ _)
          have hsub_ab : Set.Icc (z r.val) (z (r.val + 1)) ⊆ Set.Icc a b := fun t ht ↦
            ⟨(hz_mem r.val (by omega)).1.trans ht.1, ht.2.trans (hz_mem (r.val + 1) (by omega)).2⟩
          have htv := discreteTV_comp_monotone hle_z hLψ hv_strict.monotone
            (fun j ↦ ⟨(hv_mem j).1.le, (hv_mem j).2⟩)
            fun u₁ hu₁ u₂ hu₂ ↦ hψ_lip u₁ (hsub_ab hu₁) u₂ (hsub_ab hu₂)
          rw [hz_step r.val] at htv
          exact htv
        have hsub_tv := discreteTV_sub_le (fun j ↦ barPsi x y f₀ ψ (v j)) (fun j ↦ ψ (v j))
        linarith
      refine habel.trans ?_
      have hcoef_le : |w ⟨m - 1, by omega⟩| + discreteTV w ≤
          L_ψ * (2 * δ + 3 * (E_sup / m_slope)) := by linarith
      exact mul_le_mul hcoef_le hsup_le (Finset.le_sup' (fun q : Fin (m + 1) ↦
        |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q.val), η j|)
        (Finset.mem_univ ⟨0, Nat.zero_lt_succ m⟩) |>.trans' (abs_nonneg _))
        (by positivity)
  rw [hsum_part, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ r : Fin K, ∑ i ∈ Bset r, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i|
      ≤ (n : ℝ)⁻¹ * ∑ r : Fin K, |∑ i ∈ Bset r, (barPsi x y f₀ ψ (x i) - ψ (x i)) * ε i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _r : Fin K, (L_ψ * (2 * δ + 3 * (E_sup / m_slope)) * M_blk) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hblk_bound r)
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * L_ψ * (2 * (b - a) + 3 * (K : ℝ) * (E_sup / m_slope)) * M_blk := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        simp only [δ]; field_simp [hK_pos.ne']

/-- **Fixed-design finite-sample sub-Gaussian tail bound** for the `K`-block weighted empirical
noise sum `|(1/n) ∑_i (barPsi(x_i) - ψ(x_i)) ε_i|`. -/
theorem measureReal_abs_sum_barPsi_sub_mul_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n K m_max : ℕ}
    (hn : 0 < n) (hK : 0 < K) (hm_max : 0 < m_max)
    (x : Fin n → ℝ) (y ε : Fin n → Ω → ℝ) {f₀ ψ : ℝ → ℝ}
    {a t_lo t_hi b m_slope L_ψ E_sup M_blk : ℝ} {c : ℝ≥0}
    (ha0 : 0 ≤ a) (hat : a < t_lo) (ht : t_lo ≤ t_hi) (htb : t_hi < b) (hb1 : b ≤ 1)
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (hm : 0 < m_slope)
    (hf₀_mono : ∀ v₁ v₂, a ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b → m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hLψ : 0 ≤ L_ψ) (hE : 0 ≤ E_sup) (hM : 0 ≤ M_blk) (hc : 0 < c)
    (hψ_lip : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψ v₁ - ψ v₂| ≤ L_ψ * |v₁ - v₂|)
    (hψ_supp : ∀ w, w ∉ Set.Icc t_lo t_hi → ψ w = 0)
    (hE_small : 2 * E_sup < m_slope * min (t_lo - a) (b - t_hi))
    (hblk_card : ∀ r : Fin K,
      let z : ℕ → ℝ := fun q ↦ a + (q : ℝ) * ((b - a) / (K : ℝ))
      (Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ z (r.val + 1))).card ≤ m_max)
    (hindep : iIndepFun ε P) (hsub : ∀ i : Fin n, HasSubgaussianMGF (ε i) c P) :
    P.real {ω | (∀ w ∈ Set.Icc a b, |isotonicStepFun x (fun i ↦ y i ω) w - f₀ w| ≤ E_sup) ∧
      (n : ℝ)⁻¹ * L_ψ * (2 * (b - a) + 3 * (K : ℝ) * (E_sup / m_slope)) * M_blk <
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (barPsi x (fun i ↦ y i ω) f₀ ψ (x i) - ψ (x i)) * ε i ω|} ≤
      2 * (K : ℝ) * ((m_max : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (m_max : ℝ) * (c : ℝ))) := by
  set z : ℕ → ℝ := fun q ↦ a + (q : ℝ) * ((b - a) / (K : ℝ))
  let Bset : Fin K → Finset (Fin n) := fun r ↦
    Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ z (r.val + 1))
  let Bad : Fin K → Set Ω := fun r ↦
    {ω | ∃ t : ℝ, z r.val ≤ t ∧ t ≤ z (r.val + 1) ∧
      M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ t), ε i ω|}
  have hsub_ev :
      {ω | (∀ w ∈ Set.Icc a b, |isotonicStepFun x (fun i ↦ y i ω) w - f₀ w| ≤ E_sup) ∧
        (n : ℝ)⁻¹ * L_ψ * (2 * (b - a) + 3 * (K : ℝ) * (E_sup / m_slope)) * M_blk <
          |(n : ℝ)⁻¹ * ∑ i : Fin n, (barPsi x (fun i ↦ y i ω) f₀ ψ (x i) - ψ (x i)) * ε i ω|} ⊆
      ⋃ r : Fin K, Bad r := by
    intro ω ⟨hcloseω, hgtω⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Bad, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    have hbound := abs_sum_barPsi_sub_mul_le_of_block_max hn hK x (fun i ↦ y i ω) (fun i ↦ ε i ω)
      ha0 hat ht htb hb1 hf₀ hm hf₀_mono hLψ hE hM hψ_lip hψ_supp hcloseω hE_small
      (fun r t ht1 ht2 ↦ hnot r t ht1 ht2)
    linarith
  have hBad_bound : ∀ r : Fin K,
      P.real (Bad r) ≤
        2 * ((m_max : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (m_max : ℝ) * (c : ℝ))) := by
    intro r
    let m : ℕ := (Bset r).card
    have hm_le : m ≤ m_max := hblk_card r
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hB_emp : Bset r = ∅ := Finset.card_eq_zero.mp hm0
      have hBad_emp : Bad r = ∅ := by
        ext ω; simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and, not_lt]
        intro t _ ht2
        have hsub0 : Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ t) ⊆ Bset r :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1,
            (Finset.mem_filter.mp hi).2.2.trans ht2⟩
        have hemp0 : Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ t) = ∅ :=
          Finset.subset_empty.mp (hB_emp ▸ hsub0)
        rw [hemp0, Finset.sum_empty, abs_zero]; exact hM
      rw [hBad_emp, measureReal_empty]; positivity
    · let eB : Fin m ≃ Bset r := (Fintype.equivFinOfCardEq (Fintype.card_coe (Bset r))).symm
      let idx0 : Fin m → Fin n := fun j ↦ (eB j).val
      have hidx0_inj : Function.Injective idx0 := Subtype.val_injective.comp eB.injective
      set σr := Tuple.sort (fun j : Fin m ↦ x (idx0 j))
      let idx : Fin m → Fin n := fun j ↦ idx0 (σr j)
      have hidx_inj : Function.Injective idx := hidx0_inj.comp σr.injective
      have hidx_mono : Monotone (fun j : Fin m ↦ x (idx j)) :=
        Tuple.monotone_sort (fun j : Fin m ↦ x (idx0 j))
      have hidx_mem : ∀ j : Fin m, idx j ∈ Bset r := fun j ↦ (eB (σr j)).property
      have hBad_sub : Bad r ⊆
          {ω | M_blk ≤ Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
            fun q : Fin (m + 1) ↦
              |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q.val), ε (idx j) ω|} := by
        intro ω ⟨t, _, ht2, hgt⟩
        let T : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ x (idx j) ≤ t)
        have hsum_T : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ t), ε i ω =
            ∑ j ∈ T, ε (idx j) ω := by
          symm
          refine Finset.sum_nbij idx ?_ (fun _ _ _ _ heq ↦ hidx_inj heq) ?_ (fun _ _ ↦ rfl)
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (hidx_mem j)).2.1, (Finset.mem_filter.mp hj).2⟩
          · intro i hi
            have hmem := (Finset.mem_filter.mp hi).2
            have hbi : i ∈ Bset r :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, hmem.2.trans ht2⟩
            let j : Fin m := σr.symm (eB.symm ⟨i, hbi⟩)
            have hj_eq : idx j = i := by simp [idx, idx0, j]
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq ▸ hmem.2⟩, hj_eq⟩
        have hT_pref : ∃ q : Fin (m + 1),
            T = Finset.univ.filter (fun j : Fin m ↦ j.val < q.val) := by
          rcases T.eq_empty_or_nonempty with hemp | hTne
          · exact ⟨⟨0, Nat.zero_lt_succ m⟩, by rw [hemp]; ext j; simp⟩
          · let jmax := T.max' hTne
            refine ⟨⟨jmax.val + 1, Nat.succ_lt_succ jmax.isLt⟩, ?_⟩
            ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hj ↦ Nat.lt_succ_of_le (Finset.le_max' T j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)),
              fun hj ↦ (hidx_mono (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj))).trans
                (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2⟩
        obtain ⟨q, hq⟩ := hT_pref
        rw [hsum_T, hq] at hgt
        exact hgt.le.trans (Finset.le_sup' (fun q' : Fin (m + 1) ↦
          |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q'.val), ε (idx j) ω|)
          (Finset.mem_univ q))
      have hmax := measureReal_sup_abs_sum_ge_le_of_hasSubgaussianMGF hm_pos
        (hindep.precomp hidx_inj) (fun j ↦ hsub (idx j)) hc hM
      refine ((measureReal_mono hBad_sub (measure_ne_top P _)).trans hmax).trans ?_
      have hm_le_r : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
      have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hm_max_pos_r : (0 : ℝ) < m_max := Nat.cast_pos.mpr hm_max
      have hc_pos : (0 : ℝ) < c := mod_cast hc
      have hexp_mono : Real.exp (-M_blk ^ 2 / (2 * (m : ℝ) * (c : ℝ))) ≤
          Real.exp (-M_blk ^ 2 / (2 * (m_max : ℝ) * (c : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg M_blk) (by positivity) (by nlinarith)
      exact mul_le_mul (by linarith) hexp_mono (Real.exp_nonneg _) (by positivity)
  calc P.real {ω | (∀ w ∈ Set.Icc a b, |isotonicStepFun x (fun i ↦ y i ω) w - f₀ w| ≤ E_sup) ∧
        (n : ℝ)⁻¹ * L_ψ * (2 * (b - a) + 3 * (K : ℝ) * (E_sup / m_slope)) * M_blk <
          |(n : ℝ)⁻¹ * ∑ i : Fin n, (barPsi x (fun i ↦ y i ω) f₀ ψ (x i) - ψ (x i)) * ε i ω|}
      ≤ ∑ r : Fin K, P.real (Bad r) :=
        (measureReal_mono hsub_ev (measure_ne_top P _)).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _r : Fin K,
          (2 * ((m_max : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (m_max : ℝ) * (c : ℝ)))) :=
        Finset.sum_le_sum fun r _ ↦ hBad_bound r
    _ = 2 * (K : ℝ) * ((m_max : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (m_max : ℝ) * (c : ℝ))) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end KBlockAbel

/-! ### 3. Exact SLSE Decomposition and Almost-Sure $o(n^{-2/5})$ Remainder Bounds -/

section SLSEDecomposition

/-- **Exact three-term SLSE algebraic decomposition**: when the covariates $x : \mathrm{Fin}\,n \to
\mathbb{R}$ are distinct and $y_i = f_0(x_i) + e_i$, the orthogonality of
$\bar\psi = \mathrm{barPsi}\;x\;y\;f_0\;\psi$ to the isotonic residuals yields
$$\int_0^1 \psi(u) (\hat f_n(u) - f_0(u)) g(u)\,\mathrm{d}u
  = n^{-1} \sum_i \psi(x_i) e_i
  + n^{-1} \sum_i (\bar\psi(x_i) - \psi(x_i)) e_i
  + \left(n^{-1} \sum_i \psi(x_i) (f_0(x_i) - \hat f_n(x_i))
      - \int_0^1 \psi(u) (f_0(u) - \hat f_n(u)) g(u)\,\mathrm{d}u\right)
  + n^{-1} \sum_i (\bar\psi(x_i) - \psi(x_i)) (f_0(x_i) - \hat f_n(x_i)).$$ -/
theorem slse_decomposition_identity {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (f₀ ψ g : ℝ → ℝ) (e : Fin n → ℝ) :
    let y : Fin n → ℝ := fun i ↦ f₀ (x i) + e i
    let fhat : ℝ → ℝ := isotonicStepFun x y
    let bψ : ℝ → ℝ := barPsi x y f₀ ψ
    (∫ u in Set.Icc (0 : ℝ) 1, ψ u * (fhat u - f₀ u) * g u) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (x i) * e i +
      (n : ℝ)⁻¹ * ∑ i : Fin n, (bψ (x i) - ψ (x i)) * e i +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ψ (x i) * (f₀ (x i) - fhat (x i)) -
        ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f₀ u - fhat u) * g u) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, (bψ (x i) - ψ (x i)) * (f₀ (x i) - fhat (x i)) := by
  intro y fhat bψ
  have horth : ∑ i : Fin n, bψ (x i) * (y i - fhat (x i)) = 0 :=
    sum_barPsi_mul_sub_isotonicStepFun_eq_zero hx y f₀ ψ
  have hcomb :
      (∑ i : Fin n, ψ (x i) * e i) +
      (∑ i : Fin n, (bψ (x i) - ψ (x i)) * e i) +
      (∑ i : Fin n, ψ (x i) * (f₀ (x i) - fhat (x i))) +
      (∑ i : Fin n, (bψ (x i) - ψ (x i)) * (f₀ (x i) - fhat (x i))) =
      ∑ i : Fin n, bψ (x i) * (y i - fhat (x i)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [y]; ring
  have hmul : (n : ℝ)⁻¹ * (
      (∑ i : Fin n, ψ (x i) * e i) +
      (∑ i : Fin n, (bψ (x i) - ψ (x i)) * e i) +
      (∑ i : Fin n, ψ (x i) * (f₀ (x i) - fhat (x i))) +
      (∑ i : Fin n, (bψ (x i) - ψ (x i)) * (f₀ (x i) - fhat (x i)))) = 0 := by
    rw [hcomb, horth, mul_zero]
  have hint_neg :
      ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f₀ u - fhat u) * g u =
        -(∫ u in Set.Icc (0 : ℝ) 1, ψ u * (fhat u - f₀ u) * g u) := by
    rw [← integral_neg]
    exact congrArg (integral (volume.restrict (Set.Icc (0 : ℝ) 1))) (funext fun u ↦ by ring)
  rw [hint_neg]; linarith

end SLSEDecomposition

end Papers.arxiv_2303_17988
