module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v1, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.BMOSeminorm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Initial BMO-Discrepancy and Dyadic Box Counting

Exact evaluation of the initial $\mathrm{BMO}$-discrepancy
$\|\Delta_\emptyset\|_{\mathrm{BMO}} = 12^{-d/2}$ (Lemma 1), together with the Haar coefficients
of the empty-set anchored discrepancy, a dyadic box counting bound, and a finite-product `HasSum`
factorization lemma, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06853.haarCoeffPair_anchoredDiscrepancyFun_empty`,
  `Papers.arxiv_2301_06853.haarCoeffPair_anchoredDiscrepancyFun_empty_sign_counterexample`:
  Haar coefficients of $\Delta_\emptyset$ and explicit sign-correction witness at $d = 1$.
* `Papers.arxiv_2301_06853.card_dyadicIntervalBox_subset_le`,
  `Papers.arxiv_2301_06853.hasSum_fin_pi_prod`:
  dyadic box counting bound inside a finite-measure measurable set and finite-product `HasSum`
  factorization over `Fin d → ℕ`.
* `Papers.arxiv_2301_06853.bmoDiscrepancy_empty`,
  `Papers.arxiv_2301_06853.initialDiscrepancy_bmoDiscrepancy`:
  exact evaluation of the initial $\mathrm{BMO}$-discrepancy
  $\|\Delta_\emptyset\|_{\mathrm{BMO}} = 12^{-d/2}$.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v1`), lines 176–195:
  - Lemma 1 (`\|\Delta_\emptyset\|_{\mathrm{BMO}} = 12^{-d/2}`, lines 176–195):
    `haarCoeffPair_anchoredDiscrepancyFun_empty`,
    `haarCoeffPair_anchoredDiscrepancyFun_empty_sign_counterexample`,
    `card_dyadicIntervalBox_subset_le`, `bmoDiscrepancy_empty`,
    `initialDiscrepancy_bmoDiscrepancy`.

## Formalization notes

* In the proof of Lemma 1 (`main.tex`, lines 183–185), the anchored
  discrepancy of the empty point set satisfies $\Delta_\emptyset([0, \mathbf{x})) =
  -\prod_{i=1}^d x_i$ with a single overall minus sign rather than $+\prod_{i=1}^d x_i$. Because
  $\int_0^1 x h_{j, m}(x)\,dx = -2^{-2(j + 1)}$ for $j \in \mathbb{N}_0$ and $m \in \mathbb{D}_j$,
  each Haar coefficient for $\mathbf{j} \in \mathbb{N}_0^d$ and
  $\mathbf{m} \in \mathbb{D}_{\mathbf{j}}$ equals $\langle \Delta_\emptyset,
  h_{\mathbf{j}, \mathbf{m}} \rangle = (-1)^{d + 1} / 2^{2(d + |\mathbf{j}|)}$
  (`haarCoeffPair_anchoredDiscrepancyFun_empty`) rather than $(-1)^d / 2^{2(d + |\mathbf{j}|)}$ as
  written on line 184 (witnessed at $d = 1$, $j_1 = 0$, $m_1 = 0$ by
  `haarCoeffPair_anchoredDiscrepancyFun_empty_sign_counterexample`). Since lines 188 and 192 square
  this Haar coefficient, the sign cancels and the conclusion
  $\|\Delta_\emptyset\|_{\mathrm{BMO}} = 12^{-d/2}$ of Lemma 1 holds unchanged. See
  `Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

/-! ### 1. Initial BMO-Discrepancy and Sign Counterexample -/

private lemma integral_Ico_id_mul_haar1D_succ (j m : ℕ) (hm : m < 2 ^ j) :
    ∫ t in Set.Ico (0 : ℝ) 1, t * haar1D (j + 1) m t =
      (-1 : ℝ) / (2 : ℝ) ^ (2 * (j + 1)) := by
  have hsub (r : ℤ) (hr0 : 0 ≤ r) (hr : r < (2 : ℤ) ^ (j + 1)) :
      dyadicInterval1D ((j + 1 : ℕ) : ℤ) r ⊆ Set.Ico (0 : ℝ) 1 :=
    dyadicInterval1D_subset_Ico hr0 hr
  have hint_id (r : ℤ) :
      ∫ t in dyadicInterval1D ((j + 1 : ℕ) : ℤ) r, t =
        ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ (2 * (j + 1)) := by
    set s : ℝ := (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))
    have hs_pos : 0 < s := zpow_pos two_pos _
    have hab : (r : ℝ) * s ≤ ((r : ℝ) + 1) * s := by nlinarith
    rw [dyadicInterval1D_def, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_id]
    have hs2 : s ^ 2 = ((2 : ℝ) ^ (2 * (j + 1)))⁻¹ := by
      dsimp only [s]; rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm]
    have hpow : (((r : ℝ) + 1) * s) ^ 2 / 2 - ((r : ℝ) * s) ^ 2 / 2 =
        ((r : ℝ) + 1 / 2) * s ^ 2 := by ring
    rw [sub_div, hpow, hs2, ← div_eq_mul_inv]
  have hint_on (r : ℤ) :
      IntegrableOn ((dyadicInterval1D ((j + 1 : ℕ) : ℤ) r).indicator fun t : ℝ ↦ t)
        (Set.Ico (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp)
      (measurable_id.indicator (measurableSet_dyadicInterval1D _ _)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs]; by_cases hmem : t ∈ dyadicInterval1D ((j + 1 : ℕ) : ℤ) r
    · rw [Set.indicator_of_mem hmem, abs_of_nonneg ht.1]; exact ht.2.le
    · rw [Set.indicator_of_notMem hmem, abs_zero]; exact zero_le_one
  have hEq : (fun t : ℝ ↦ t * haar1D (j + 1) m t) =
      fun t ↦ (dyadicInterval1D ((j + 1 : ℕ) : ℤ) (2 * m)).indicator (fun u ↦ u) t -
        (dyadicInterval1D ((j + 1 : ℕ) : ℤ) (2 * m + 1)).indicator (fun u ↦ u) t := by
    ext t; rw [haar1D_succ, mul_sub]
    have hmul (J : Set ℝ) : t * J.indicator (1 : ℝ → ℝ) t = J.indicator (fun u ↦ u) t := by
      by_cases ht : t ∈ J <;> simp [ht]
    push_cast; rw [hmul, hmul]
  have hlt0 : 2 * (m : ℤ) < (2 : ℤ) ^ (j + 1) := by
    have : 2 * m < 2 ^ (j + 1) := by rw [pow_succ]; omega
    exact_mod_cast this
  have hlt1 : 2 * (m : ℤ) + 1 < (2 : ℤ) ^ (j + 1) := by
    have : 2 * m + 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
    exact_mod_cast this
  rw [hEq, integral_sub (hint_on _) (hint_on _),
    setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
    setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
    Set.inter_eq_right.mpr (hsub _ (by omega) hlt0),
    Set.inter_eq_right.mpr (hsub _ (by omega) hlt1), hint_id, hint_id]
  push_cast; ring

/-- Exact Haar coefficient of the empty-set anchored discrepancy $\Delta_\emptyset([0, \cdot))$ for
$\mathbf{j} \in \mathbb{N}_0^d$ and $\mathbf{m} \in \mathbb{D}_{\mathbf{j}}$:
$\langle \Delta_\emptyset, h_{\mathbf{j}, \mathbf{m}} \rangle =
(-1)^{d + 1} / 2^{2(d + |\mathbf{j}|)}$. -/
theorem haarCoeffPair_anchoredDiscrepancyFun_empty {d : ℕ} (P : Fin 0 → Fin d → ℝ)
    {j : Fin d → ℕ} {m : Fin d → ℕ}
    (hm : m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ))) :
    haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m =
      (-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + ∑ i : Fin d, j i)) := by
  rw [haarCoeffPair_def]
  have hcongr : Set.EqOn
      (fun x ↦ anchoredDiscrepancyFun P x * dyadicHaarFun (fun i ↦ (j i : ℤ)) m x)
      (fun x ↦ -(∏ i : Fin d, x i * haar1D (j i + 1) (m i) (x i))) (unitCube d) := fun x hx ↦ by
    dsimp only
    rw [anchoredDiscrepancyFun_zero_pts P fun i ↦ (mem_unitCube.mp hx i).1,
      dyadicHaarFun_def, neg_mul]
    congr 1; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [dyadicHaar1D_def, levelToShape_natCast]
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr, integral_neg,
    setIntegral_unitCube_prod_eq fun i t ↦ t * haar1D (j i + 1) (m i) t]
  have hprod : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, t * haar1D (j i + 1) (m i) t) =
      (-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * (d + ∑ i : Fin d, j i)) := by
    calc ∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, t * haar1D (j i + 1) (m i) t
        = ∏ i : Fin d, ((-1 : ℝ) / (2 : ℝ) ^ (2 * (j i + 1))) :=
          Finset.prod_congr rfl fun i _ ↦
            integral_Ico_id_mul_haar1D_succ (j i) (m i) (by simpa using mem_dyadicPosFinset.mp hm i)
      _ = (-1 : ℝ) ^ d / ∏ i : Fin d, (2 : ℝ) ^ (2 * (j i + 1)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * (d + ∑ i : Fin d, j i)) := by
          congr 1; rw [Finset.prod_pow_eq_pow_sum]
          congr 1; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
  rw [hprod, pow_succ]; ring

/-- Explicit one-dimensional witness ($d = 1$, $j_1 = 0$, $m_1 = 0$) showing that
$\langle \Delta_\emptyset, h_{0, 0} \rangle = 1/4 \neq (-1)^1 / 2^{2(1 + 0)}$. -/
theorem haarCoeffPair_anchoredDiscrepancyFun_empty_sign_counterexample :
    let j : Fin 1 → ℕ := fun _ ↦ 0
    let m : Fin 1 → ℕ := fun _ ↦ 0
    1 ≤ (1 : ℕ) ∧ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)) ∧
      haarCoeffPair (anchoredDiscrepancyFun (Fin.elim0 : Fin 0 → Fin 1 → ℝ))
        (fun i ↦ (j i : ℤ)) m = 1 / 4 ∧
      haarCoeffPair (anchoredDiscrepancyFun (Fin.elim0 : Fin 0 → Fin 1 → ℝ))
        (fun i ↦ (j i : ℤ)) m ≠
        (-1 : ℝ) ^ (1 : ℕ) / (2 : ℝ) ^ (2 * (1 + ∑ i : Fin 1, j i)) := by
  dsimp only
  have hm : (fun _ : Fin 1 ↦ 0) ∈ dyadicPosFinset (fun _ : Fin 1 ↦ ((0 : ℕ) : ℤ)) := by
    rw [mem_dyadicPosFinset]; intro _
    rw [dyadicLevelBound_natCast]; exact one_pos
  have hval := haarCoeffPair_anchoredDiscrepancyFun_empty (Fin.elim0 : Fin 0 → Fin 1 → ℝ) hm
  refine ⟨le_rfl, hm, ?_, ?_⟩
  · rw [hval]; norm_num
  · rw [hval]; norm_num

/-- For any measurable set $U$ of finite Lebesgue measure and level $\mathbf{j} \in \mathbb{N}_0^d$,
at most $2^{|\mathbf{j}|} \lambda_d(U)$ dyadic boxes $I_{\mathbf{j}, \mathbf{m}}$
($\mathbf{m} \in \mathbb{D}_{\mathbf{j}}$) are contained in $U$. -/
theorem card_dyadicIntervalBox_subset_le {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : MeasurableSet U) (hfin : volume U ≠ ⊤) (j : Fin d → ℕ) :
    ((@Finset.filter (Fin d → ℕ) (fun m ↦ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U)
        (Classical.decPred _) (dyadicPosFinset (fun i ↦ (j i : ℤ)))).card : ℝ) ≤
      (2 : ℝ) ^ (∑ i : Fin d, j i) * volume.real U := by
  classical
  let S := @Finset.filter (Fin d → ℕ) (fun m ↦ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U)
    (Classical.decPred _) (dyadicPosFinset (fun i ↦ (j i : ℤ)))
  have hint_box (m : Fin d → ℕ) :
      IntegrableOn ((dyadicIntervalBox (fun i ↦ (j i : ℤ)) m).indicator (1 : (Fin d → ℝ) → ℝ))
        U volume := by
    refine IntegrableOn.of_bound hfin.lt_top
      (measurable_const.indicator (measurableSet_dyadicIntervalBox _ _)).aestronglyMeasurable 1 ?_
    filter_upwards with x; rw [Real.norm_eq_abs]
    by_cases hx : x ∈ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m
    · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one
  have hdisj {m₁ m₂ : Fin d → ℕ} (hne : m₁ ≠ m₂) {x : Fin d → ℝ}
      (h1 : x ∈ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m₁)
      (h2 : x ∈ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m₂) : False := by
    have ⟨i, hi⟩ : ∃ i, m₁ i ≠ m₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [dyadicIntervalBox_natCast, DyadicBox.mem_toSet] at h1 h2
    exact Set.disjoint_left.mp
      (disjoint_dyadicInterval1D_of_ne (ℓ := (j i : ℤ)) (a := (m₁ i : ℤ)) (b := (m₂ i : ℤ))
        (by exact_mod_cast hi))
      (h1 i) (h2 i)
  have hpt : ∀ x ∈ U,
      (∑ m ∈ S, (dyadicIntervalBox (fun i ↦ (j i : ℤ)) m).indicator (1 : (Fin d → ℝ) → ℝ) x) ≤
        (1 : ℝ) := fun x _ ↦ by
    by_cases hex : ∃ m ∈ S, x ∈ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m
    · rcases hex with ⟨m₀, hm₀S, hxm₀⟩
      rw [Finset.sum_eq_single m₀]
      · rw [Set.indicator_of_mem hxm₀, Pi.one_apply]
      · intro m _ hne
        have hnot : x ∉ dyadicIntervalBox (fun i ↦ (j i : ℤ)) m := fun hm ↦ hdisj hne hm hxm₀
        rw [Set.indicator_of_notMem hnot]
      · exact fun hnot ↦ (hnot hm₀S).elim
    · push Not at hex
      rw [Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (hex m hm) _]; exact zero_le_one
  have hmono := setIntegral_mono_on (integrable_finsetSum S fun m _ ↦ hint_box m)
    (integrableOn_const (C := (1 : ℝ)) hfin) hU hpt
  rw [integral_finsetSum S fun m _ ↦ hint_box m, setIntegral_const, smul_eq_mul, mul_one] at hmono
  have hsum_val :
      (∑ m ∈ S, ∫ x in U,
        (dyadicIntervalBox (fun i ↦ (j i : ℤ)) m).indicator (1 : (Fin d → ℝ) → ℝ) x) =
      (S.card : ℝ) * ((2 : ℝ) ^ (∑ i : Fin d, j i))⁻¹ := by
    have hterm : ∀ m ∈ S,
        ∫ x in U, (dyadicIntervalBox (fun i ↦ (j i : ℤ)) m).indicator (1 : (Fin d → ℝ) → ℝ) x =
          ((2 : ℝ) ^ (∑ i : Fin d, j i))⁻¹ := fun m hm ↦ by
      rw [setIntegral_indicator (measurableSet_dyadicIntervalBox _ _),
        Set.inter_eq_right.mpr (Finset.mem_filter.mp hm).2,
        show (1 : (Fin d → ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
        setIntegral_const, smul_eq_mul, mul_one, volume_real_dyadicIntervalBox,
        haarLevelOrder_natCast, zpow_neg, zpow_natCast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_val, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hmono
  exact hmono.trans_eq (mul_comm _ _)

/-- Product factorization of absolutely summable series over `Fin d → ℕ`: if each coordinate series
$g_i$ is absolutely summable with sum $a_i$, then $\mathbf{j} \mapsto \prod_i g_i(j_i)$ is
absolutely summable with sum $\prod_i a_i$. -/
theorem hasSum_fin_pi_prod {d : ℕ} (g : Fin d → ℕ → ℝ) (a : Fin d → ℝ)
    (hg : ∀ i, HasSum (g i) (a i)) (hnorm : ∀ i, Summable fun n ↦ ‖g i n‖) :
    (Summable fun j : Fin d → ℕ ↦ ‖∏ i : Fin d, g i (j i)‖) ∧
      HasSum (fun j : Fin d → ℕ ↦ ∏ i : Fin d, g i (j i)) (∏ i : Fin d, a i) := by
  induction d with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    convert hasSum_fintype (fun j : Fin 0 → ℕ ↦ ∏ i : Fin 0, g i (j i))
    simp
  | succ d ih =>
    rcases ih (fun i ↦ g i.succ) (fun i ↦ a i.succ) (fun i ↦ hg i.succ) (fun i ↦ hnorm i.succ)
      with ⟨hS', hH'⟩
    let consEquiv : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun j ↦ (j 0, Fin.tail j)
        left_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun j ↦ Fin.cons_self_tail j }
    let F : (Fin (d + 1) → ℕ) → ℝ := fun j ↦ ∏ i : Fin (d + 1), g i (j i)
    have hF_eq (p : ℕ × (Fin d → ℕ)) :
        F (consEquiv p) = g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i) :=
      Fin.prod_univ_succ (fun i ↦ g i (consEquiv p i))
    have hSn : Summable fun p : ℕ × (Fin d → ℕ) ↦ ‖F (consEquiv p)‖ := by
      have hmul_norm : Summable fun p : ℕ × (Fin d → ℕ) ↦
          ‖g 0 p.1‖ * ‖∏ i : Fin d, g i.succ (p.2 i)‖ :=
        (hnorm 0).mul_of_nonneg hS' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      exact hmul_norm.congr fun p ↦ by rw [hF_eq p, norm_mul]
    have hHn : HasSum (fun p : ℕ × (Fin d → ℕ) ↦ F (consEquiv p)) (∏ i : Fin (d + 1), a i) := by
      have hsumm : Summable fun p : ℕ × (Fin d → ℕ) ↦
          g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i) :=
        summable_mul_of_summable_norm (hnorm 0) hS'
      have hmul := (hg 0).mul hH' hsumm
      rw [← Fin.prod_univ_succ (fun i ↦ a i)] at hmul
      exact hmul.congr_fun hF_eq
    exact ⟨(consEquiv.summable_iff (f := fun j ↦ ‖F j‖)).mp hSn,
      (consEquiv.hasSum_iff (f := F)).mp hHn⟩

private lemma hasSum_empty_bmo_terms (d : ℕ) :
    HasSum (fun j : Fin d → ℕ ↦
      (2 : ℝ) ^ (2 * ∑ i : Fin d, j i) / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i)))
      ((12 : ℝ) ^ (-(d : ℤ))) := by
  have h1d : HasSum (fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n) (1 / 12 : ℝ) := by
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    convert hgeom.mul_left (1 / 16 : ℝ) using 1; norm_num
  have hnorm1d : Summable fun n : ℕ ↦ ‖(1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n‖ := by
    refine h1d.summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpi := (hasSum_fin_pi_prod (fun _ : Fin d ↦ fun n ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n)
    (fun _ : Fin d ↦ (1 / 12 : ℝ)) (fun _ ↦ h1d) (fun _ ↦ hnorm1d)).2
  have hRHS : (∏ _i : Fin d, (1 / 12 : ℝ)) = (12 : ℝ) ^ (-(d : ℤ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow,
      zpow_neg, zpow_natCast]
  rw [hRHS] at hpi
  refine hpi.congr_fun fun j ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, one_div, one_div, inv_pow, inv_pow]
  have h2_16 : (16 : ℝ) ^ d = (2 : ℝ) ^ (4 * d) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
  have h2_4 : (4 : ℝ) ^ (∑ i : Fin d, j i) = (2 : ℝ) ^ (2 * ∑ i : Fin d, j i) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [h2_16, h2_4, mul_add, pow_add (2 : ℝ) (4 * d) (4 * ∑ i : Fin d, j i),
    show 4 * ∑ i : Fin d, j i = 2 * ∑ i : Fin d, j i + 2 * ∑ i : Fin d, j i by omega,
    pow_add (2 : ℝ) (2 * ∑ i : Fin d, j i) (2 * ∑ i : Fin d, j i)]
  field_simp

@[simp] theorem bmoDiscrepancy_empty {d : ℕ} (P : Fin 0 → Fin d → ℝ) :
    bmoDiscrepancy P = (12 : ℝ) ^ (-(d : ℝ) / 2) := by
  classical
  have hsum := hasSum_empty_bmo_terms d
  have htsum_enn :
      (∑' j : Fin d → ℕ, ENNReal.ofReal
        ((2 : ℝ) ^ (2 * ∑ i : Fin d, j i) / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i)))) =
        ENNReal.ofReal ((12 : ℝ) ^ (-(d : ℤ))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]
  have hsq_eq : eBMOSeminormSq (anchoredDiscrepancyFun P) =
      ENNReal.ofReal ((12 : ℝ) ^ (-(d : ℤ))) := by
    rw [eBMOSeminormSq_def]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun U ↦ iSup_le fun hUm ↦ iSup_le fun hUsub ↦ iSup_le fun hU0 ↦ ?_
      have hUtop : volume U ≠ ⊤ :=
        ((measure_mono hUsub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne
      have hterm_le (j : Fin d → ℕ) :
          (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
              ENNReal.ofReal
                ((haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m) ^ 2)) ≤
            volume U * ENNReal.ofReal
              ((2 : ℝ) ^ (2 * ∑ i : Fin d, j i) / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i))) := by
        let S := (dyadicPosFinset (fun i ↦ (j i : ℤ))).filter fun m ↦
          dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U
        have hval : ∀ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m) ^ 2 =
              1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i)) := fun m hm ↦ by
          rw [haarCoeffPair_anchoredDiscrepancyFun_empty P hm, div_pow,
            show ((-1 : ℝ) ^ (d + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
            ← pow_mul, show 2 * (d + ∑ i : Fin d, j i) * 2 = 4 * (d + ∑ i : Fin d, j i) by omega]
        have hsum_m :
            ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
              (⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
                ENNReal.ofReal
                  ((haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m) ^ 2)) =
              (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i))) := by
          have hcongr : ∀ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
              (⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U),
                ENNReal.ofReal
                  ((haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m) ^ 2)) =
                if dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U then
                  ENNReal.ofReal (1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i)))
                else 0 := fun m hm ↦ by
            by_cases hsub : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ U
            · rw [iSup_pos hsub, hval m hm]
              split_ifs
              · rfl
            · rw [iSup_eq_bot.mpr fun h ↦ (hsub h).elim, bot_eq_zero]
              split_ifs
              · rfl
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_raw := card_dyadicIntervalBox_subset_le hUm hUtop j
        have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ (∑ i : Fin d, j i) * volume.real U := by
          convert hcard_raw using 2
        have hcard_enn := ENNReal.ofReal_le_ofReal hcard
        rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity), measureReal_def,
          ENNReal.ofReal_toReal hUtop, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          at hcard_enn
        rw [hsum_m]
        have hS_le : (S.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * volume U := hcard_enn
        calc (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
                ((S.card : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i))))
            ≤ (2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) *
                (((2 : ℝ≥0∞) ^ (∑ i : Fin d, j i) * volume U) *
                  ENNReal.ofReal (1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i)))) :=
              mul_le_mul_right (mul_le_mul_left hS_le _) _
          _ = volume U * ((2 : ℝ≥0∞) ^ (2 * ∑ i : Fin d, j i) *
                ENNReal.ofReal (1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i)))) := by
              rw [two_mul, pow_add]; ring
          _ = volume U * ENNReal.ofReal
                ((2 : ℝ) ^ (2 * ∑ i : Fin d, j i) / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i))) := by
              congr 1
              rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
                ← ENNReal.ofReal_mul (by positivity), mul_one_div]
      calc (volume U)⁻¹ * ∑' j : Fin d → ℕ, _
          ≤ (volume U)⁻¹ * ∑' j : Fin d → ℕ,
            volume U * ENNReal.ofReal
                ((2 : ℝ) ^ (2 * ∑ i : Fin d, j i) / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i))) :=
          mul_le_mul_right
            (CompleteLattice.summable.tsum_le_tsum hterm_le CompleteLattice.summable) _
        _ = ENNReal.ofReal ((12 : ℝ) ^ (-(d : ℤ))) := by
            rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.inv_mul_cancel hU0 hUtop, one_mul,
              htsum_enn]
    · have hU0 : volume (unitCube d) ≠ 0 := by rw [volume_unitCube]; exact one_ne_zero
      refine le_iSup_of_le (unitCube d) (le_iSup_of_le (measurableSet_unitCube d)
        (le_iSup_of_le Subset.rfl (le_iSup_of_le hU0 ?_)))
      rw [volume_unitCube, inv_one, one_mul, ← htsum_enn]
      refine le_of_eq (tsum_congr fun j ↦ ?_)
      have hterm_eq : ∀ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
          (⨆ (_ : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ unitCube d),
            ENNReal.ofReal
              ((haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m) ^ 2)) =
            ENNReal.ofReal (1 / (2 : ℝ) ^ (4 * (d + ∑ i : Fin d, j i))) := fun m hm ↦ by
        have hsub : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ unitCube d := by
          rw [dyadicIntervalBox_natCast]
          exact DyadicBox.toSet_subset_unitCube fun i ↦
            ⟨Int.natCast_nonneg _, by
              have hmi : m i < 2 ^ (j i) := by simpa using mem_dyadicPosFinset.mp hm i
              change (m i : ℤ) < (2 : ℤ) ^ (j i)
              exact_mod_cast hmi⟩
        rw [iSup_pos hsub, haarCoeffPair_anchoredDiscrepancyFun_empty P hm, div_pow,
          show ((-1 : ℝ) ^ (d + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          ← pow_mul, show 2 * (d + ∑ i : Fin d, j i) * 2 = 4 * (d + ∑ i : Fin d, j i) by omega]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, card_dyadicPosFinset,
        haarLevelOrder_natCast, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        ← pow_add, ← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
        ← ENNReal.ofReal_mul (by positivity), mul_one_div]
  have h12_rpow : ENNReal.ofReal ((12 : ℝ) ^ (-(d : ℤ))) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((12 : ℝ) ^ (-(d : ℝ) / 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg (by norm_num) _) (by norm_num),
      ← Real.rpow_intCast (12 : ℝ) (-(d : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    congr 2; push_cast; ring
  rw [bmoDiscrepancy_def, bmoSeminorm_def, eBMOSeminorm_def, hsq_eq, h12_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)]

@[simp] theorem initialDiscrepancy_bmoDiscrepancy (d : ℕ) :
    initialDiscrepancy bmoDiscrepancy d = (12 : ℝ) ^ (-(d : ℝ) / 2) := by
  rw [initialDiscrepancy_def, bmoDiscrepancy_empty]

end Papers.arxiv_2301_06853
