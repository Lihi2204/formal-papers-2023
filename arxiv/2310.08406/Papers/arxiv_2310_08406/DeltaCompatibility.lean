module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.MaxOperatorDelta

/-!
# Exact Compatibility Characterizations for $\Delta$ Max Terms (Remarks 29 and 32)

This module complements `MaxOperatorDelta` by establishing exact necessary and sufficient
parameter-compatibility conditions for every summand max term in $\Delta(z)$ ($Y = 0$ and
$Y = n + 1$) to vanish or be strictly positive over `IsCompatibleCond`, repairing Appendix
Remarks 29 and 32 (`Appendix/appendix_main.tex`, L506--508 and L544--546) in
`arXiv:2310.08406v1`.

## Main declarations

- `exists_compatible_delta_y0_eq_zero_iff`, `exists_compatible_delta_y0_pos_iff`
- `exists_compatible_delta_succ_eq_zero_iff`, `exists_compatible_delta_succ_pos_iff`

## Source correspondence

- `Appendix/appendix_main.tex`: Remarks 29 and 32 following
  `\label{lem:delta-0-max-operator-bounds}` (L506--508) and
  `\label{lem:delta-max-operator-i-non-0-bounds-test}` (L544--546).

## Formalization notes

- In Remark 29 (`Appendix/appendix_main.tex`, L506--508) and Remark 32 (L544--546), the text
  claims that Lemmas 28, 30, and 31 imply each term $\max(0, z(1, i) - z(0, i))$ can take both
  zero and nonzero values over the range of the free parameters. Because `FreeParamIndivBounds`,
  `FreeParamSumBounds`, and boundary marginals $p^E_{1i} \in \{0, 1\}$ can force individual terms
  to stay strictly positive or identically zero across the entire compatible set, attainment
  requires the exact polytope conditions proved here.
-/

namespace Papers.arxiv_2310_08406

public section

section DeltaCompatibility

private lemma convex_interp_exists_compat {N : ℕ} (py : Fin (N + 1) → ℝ)
    (l u : Fin N → ℝ) (hl : ∀ n, l n ≤ u n)
    (T : ℝ) (hTl : ∑ n : Fin N, py n.succ * l n ≤ T)
    (hTu : T ≤ ∑ n : Fin N, py n.succ * u n) :
    ∃ w : Fin N → ℝ, (∀ n, l n ≤ w n ∧ w n ≤ u n) ∧
      (∑ n : Fin N, py n.succ * w n = T) := by
  set Sl : ℝ := ∑ n : Fin N, py n.succ * l n
  set Su : ℝ := ∑ n : Fin N, py n.succ * u n
  by_cases heq : Sl = Su
  · refine ⟨l, fun n ↦ ⟨le_rfl, hl n⟩, ?_⟩
    exact (le_antisymm (hTu.trans heq.symm.le) hTl).symm
  · have hlt : Sl < Su := lt_of_le_of_ne (hTl.trans hTu) heq
    have hden : 0 < Su - Sl := sub_pos.mpr hlt
    set t : ℝ := (T - Sl) / (Su - Sl)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hTl) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨fun n ↦ (1 - t) * l n + t * u n, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hl n]
    · nlinarith [hl n]
    · calc ∑ n : Fin N, py n.succ * ((1 - t) * l n + t * u n)
          = (1 - t) * Sl + t * Su := by
              dsimp only [Sl, Su]
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ = Sl + t * (Su - Sl) := by ring
        _ = T := by
              rw [show t * (Su - Sl) = T - Sl from div_mul_cancel₀ _ (ne_of_gt hden)]
              ring

/-- Exact compatibility characterization for the $Y = 0$ term in $\Delta$ vanishing
(repairing Remark 29, `Appendix/appendix_main.tex` L506--508): given $0 < q_x < 1$, positive
weights $p_{y_i} > 0$, and at least one compatible distribution $z_0$, there exists a compatible
$z$ with $\max(0, z(1, 0) - z(0, 0)) = 0$ iff
$p^T_{11} - p^E_{10} p_{y_0} \le \sum_{n=1}^N p_{y_n} \min(1, p^E_{1n} / q_x)$. -/
theorem exists_compatible_delta_y0_eq_zero_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) :
    (∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      max 0 (z true 0 - z false 0) = 0) ↔
      pT11 - pE 0 * py 0 ≤ ∑ n : Fin N, py n.succ * min 1 (pE n.succ / qx) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hpos : 0 < (1 - qx) * py 0 := mul_pos h1qx (hpy 0)
  have hcompat := compatibility_identity hz₀
  constructor
  · rintro ⟨z, hz, hmax⟩
    have hv := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz
    rw [freeParamValid_iff] at hv
    rw [isCompatibleCond_iff] at hz
    have hr := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
      (ne_of_gt (hpy 0)) hcompat z).mp hz.2
    have hdiff : z true 0 - z false 0 ≤ 0 := (le_max_right 0 _).trans_eq hmax
    rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr,
      div_le_iff₀ hpos, zero_mul, sub_nonpos] at hdiff
    have hsum : ∑ n : Fin N, py n.succ * z true n.succ ≤
        ∑ n : Fin N, py n.succ * min 1 (pE n.succ / qx) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hn := hv.2 n
      rw [freeParamIndivBounds_iff] at hn
      exact mul_le_mul_of_nonneg_left hn.2 (hpy n.succ).le
    exact hdiff.trans hsum
  · intro hcap_le
    let w₀ : Fin N → ℝ := fun n ↦ z₀ true n.succ
    let u : Fin N → ℝ := fun n ↦ min 1 (pE n.succ / qx)
    by_cases hW0 : pT11 - pE 0 * py 0 ≤ ∑ n : Fin N, py n.succ * w₀ n
    · refine ⟨z₀, hz₀, max_eq_left ?_⟩
      rw [isCompatibleCond_iff] at hz₀
      have hr₀ := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
        (ne_of_gt (hpy 0)) hcompat z₀).mp hz₀.2
      rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr₀]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hW0) hpos.le
    · have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
      rw [freeParamValid_iff] at hv₀
      have hpE0 : 0 ≤ pE 0 ∧ pE 0 ≤ 1 := by
        rw [isCompatibleCond_iff] at hz₀
        have hz01 := hz₀.1
        have hE0 := hz₀.2.2.2 0
        exact ⟨by nlinarith [(hz01 true 0).1, (hz01 false 0).1],
          by nlinarith [(hz01 true 0).2, (hz01 false 0).2]⟩
      have hwu : ∀ n, w₀ n ≤ u n := fun n ↦ by
        have hn := hv₀.2 n
        rw [freeParamIndivBounds_iff] at hn
        exact hn.2
      have hTl : ∑ n : Fin N, py n.succ * w₀ n ≤ pT11 - pE 0 * py 0 := (not_le.mp hW0).le
      rcases convex_interp_exists_compat py w₀ u hwu (pT11 - pE 0 * py 0) hTl hcap_le with
        ⟨w, hw_lu, hw_sum⟩
      have hcap_bounds := delta_y0_bounds_remark (pT11 := pT11) hq0 hq1 (hpy 0).le hpE0
      have hw_valid : FreeParamValid N qx py pT11 pE w := by
        rw [freeParamValid_iff, freeParamSumBounds_iff]
        refine ⟨⟨by rw [hw_sum]; exact hcap_bounds.1, by rw [hw_sum]; exact hcap_bounds.2⟩,
          fun n ↦ ?_⟩
        have h0 := hv₀.2 n
        rw [freeParamIndivBounds_iff] at h0 ⊢
        exact ⟨h0.1.trans (hw_lu n).1, (hw_lu n).2⟩
      have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
      have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
      refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, max_eq_left ?_⟩
      rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr]
      simp only [condOfFreeParam_true_succ]
      rw [hw_sum, sub_self, zero_div]

/-- Exact compatibility characterization for the $Y = 0$ term in $\Delta$ being strictly positive
(repairing Remark 29, `Appendix/appendix_main.tex` L506--508): given $0 < q_x < 1$, positive
weights $p_{y_i} > 0$, and at least one compatible distribution $z_0$, there exists a compatible
$z$ with $\max(0, z(1, 0) - z(0, 0)) > 0$ iff $0 < p^E_{10} < 1$ and
$\sum_{n=1}^N p_{y_n} \max(0, (p^E_{1n} - (1 - q_x)) / q_x) < p^T_{11} - p^E_{10} p_{y_0}$. -/
theorem exists_compatible_delta_y0_pos_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) :
    (∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      0 < max 0 (z true 0 - z false 0)) ↔
      (0 < pE 0 ∧ pE 0 < 1) ∧
        ∑ n : Fin N, py n.succ * max 0 ((pE n.succ - (1 - qx)) / qx) <
          pT11 - pE 0 * py 0 := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hpos : 0 < (1 - qx) * py 0 := mul_pos h1qx (hpy 0)
  have hcompat := compatibility_identity hz₀
  constructor
  · rintro ⟨z, hz, hmax⟩
    have hdiff : 0 < z true 0 - z false 0 :=
      (lt_max_iff.mp hmax).resolve_left (lt_irrefl 0)
    have hv := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz
    rw [freeParamValid_iff] at hv
    rw [isCompatibleCond_iff] at hz
    have hz10_le : z true 0 ≤ 1 := (hz.1 true 0).2
    have hz00_ge : 0 ≤ z false 0 := (hz.1 false 0).1
    have hE0 : qx * z true 0 + (1 - qx) * z false 0 = pE 0 := hz.2.2.2 0
    have hz10_pos : 0 < z true 0 := by linarith
    have hz00_lt1 : z false 0 < 1 := by linarith
    have hmul1 : 0 < qx * z true 0 := mul_pos hq0 hz10_pos
    have hmul2 : 0 ≤ (1 - qx) * z false 0 := mul_nonneg h1qx.le hz00_ge
    have hpE0_pos : 0 < pE 0 := by linarith
    have h1m1 : 0 ≤ qx * (1 - z true 0) := mul_nonneg hq0.le (sub_nonneg.mpr hz10_le)
    have h1m2 : 0 < (1 - qx) * (1 - z false 0) := mul_pos h1qx (sub_pos.mpr hz00_lt1)
    have h1mE : 1 - pE 0 = qx * (1 - z true 0) + (1 - qx) * (1 - z false 0) := by
      rw [← hE0]; ring
    have hpE0_lt1 : pE 0 < 1 := by linarith
    have hr := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
      (ne_of_gt (hpy 0)) hcompat z).mp hz.2
    rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr,
      lt_div_iff₀ hpos, zero_mul, sub_pos] at hdiff
    have hsum : ∑ n : Fin N, py n.succ * max 0 ((pE n.succ - (1 - qx)) / qx) ≤
        ∑ n : Fin N, py n.succ * z true n.succ := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hn := hv.2 n
      rw [freeParamIndivBounds_iff] at hn
      exact mul_le_mul_of_nonneg_left hn.1 (hpy n.succ).le
    exact ⟨⟨hpE0_pos, hpE0_lt1⟩, hsum.trans_lt hdiff⟩
  · rintro ⟨⟨hpE0_pos, hpE0_lt1⟩, hWl_lt⟩
    let l : Fin N → ℝ := fun n ↦ max 0 ((pE n.succ - (1 - qx)) / qx)
    let w₀ : Fin N → ℝ := fun n ↦ z₀ true n.succ
    by_cases hW0 : ∑ n : Fin N, py n.succ * w₀ n < pT11 - pE 0 * py 0
    · refine ⟨z₀, hz₀, lt_max_of_lt_right ?_⟩
      rw [isCompatibleCond_iff] at hz₀
      have hr₀ := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
        (ne_of_gt (hpy 0)) hcompat z₀).mp hz₀.2
      rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr₀,
        lt_div_iff₀ hpos, zero_mul, sub_pos]
      exact hW0
    · have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
      rw [freeParamValid_iff] at hv₀
      let L : ℝ := max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0)
      have hL_lt : L < pT11 - pE 0 * py 0 := by
        refine max_lt ?_ ?_
        · rw [div_lt_iff₀ hq0]
          have hdiff : (pT11 - pE 0 * py 0) * qx - (pT11 * qx - pE 0 * py 0) =
              (1 - qx) * pE 0 * py 0 := by ring
          have hmul : 0 < (1 - qx) * pE 0 * py 0 :=
            mul_pos (mul_pos h1qx hpE0_pos) (hpy 0)
          linarith
        · have hdiff : (pT11 - pE 0 * py 0) - (pT11 - py 0) = (1 - pE 0) * py 0 := by ring
          have hmul : 0 < (1 - pE 0) * py 0 := mul_pos (sub_pos.mpr hpE0_lt1) (hpy 0)
          linarith
      let Wl : ℝ := ∑ n : Fin N, py n.succ * l n
      let T : ℝ := max L Wl
      have hT_lt : T < pT11 - pE 0 * py 0 := max_lt hL_lt hWl_lt
      have hTu : T ≤ ∑ n : Fin N, py n.succ * w₀ n := hT_lt.le.trans (not_lt.mp hW0)
      have hlw : ∀ n, l n ≤ w₀ n := fun n ↦ by
        have hn := hv₀.2 n
        rw [freeParamIndivBounds_iff] at hn
        exact hn.1
      rcases convex_interp_exists_compat py l w₀ hlw T (le_max_right _ _) hTu with
        ⟨w, hw_lu, hw_sum⟩
      have hcap_bounds := delta_y0_bounds_remark (pT11 := pT11) hq0 hq1 (hpy 0).le
        ⟨hpE0_pos.le, hpE0_lt1.le⟩
      have hw_valid : FreeParamValid N qx py pT11 pE w := by
        rw [freeParamValid_iff, freeParamSumBounds_iff]
        refine ⟨⟨by rw [hw_sum]; exact le_max_left _ _,
            by rw [hw_sum]; exact hT_lt.le.trans hcap_bounds.2⟩, fun n ↦ ?_⟩
        have h0 := hv₀.2 n
        rw [freeParamIndivBounds_iff] at h0 ⊢
        exact ⟨(hw_lu n).1, (hw_lu n).2.trans h0.2⟩
      have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
      have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
      refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, lt_max_of_lt_right ?_⟩
      rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr,
        lt_div_iff₀ hpos, zero_mul, sub_pos]
      simp only [condOfFreeParam_true_succ]
      rw [hw_sum]
      exact hT_lt

/-- Exact compatibility characterization for the $Y = n + 1$ term in $\Delta$ vanishing
(repairing Remark 32, `Appendix/appendix_main.tex` L544--546): given $0 < q_x < 1$, positive
weights $p_{y_i} > 0$, and at least one compatible distribution $z_0$, there exists a compatible
$z$ with $\max(0, z(1, n + 1) - z(0, n + 1)) = 0$ iff the weighted-sum lower bound of
`FreeParamSumBounds` does not exceed
$p_{y_{n+1}} p^E_{1,n+1} + \sum_{k \ne n} p_{y_{k+1}} \min(1, p^E_{1,k+1} / q_x)$. -/
theorem exists_compatible_delta_succ_eq_zero_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) (n : Fin N) :
    (∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      max 0 (z true n.succ - z false n.succ) = 0) ↔
      max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0) ≤
        py n.succ * pE n.succ +
          ∑ k ∈ Finset.univ.erase n, py k.succ * min 1 (pE k.succ / qx) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hcompat := compatibility_identity hz₀
  constructor
  · rintro ⟨z, hz, hmax⟩
    have hv := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz
    rw [freeParamValid_iff, freeParamSumBounds_iff] at hv
    rw [isCompatibleCond_iff] at hz
    have hr := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
      (ne_of_gt (hpy 0)) hcompat z).mp hz.2
    have hdiff : z true n.succ - z false n.succ ≤ 0 := (le_max_right 0 _).trans_eq hmax
    rw [delta_succ_eq_freeParam (ne_of_gt h1qx) hr n, div_le_iff₀ h1qx, zero_mul, sub_nonpos]
      at hdiff
    have hterm_n : py n.succ * z true n.succ ≤ py n.succ * pE n.succ :=
      mul_le_mul_of_nonneg_left hdiff (hpy n.succ).le
    have hsum_erase : ∑ k ∈ Finset.univ.erase n, py k.succ * z true k.succ ≤
        ∑ k ∈ Finset.univ.erase n, py k.succ * min 1 (pE k.succ / qx) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := hv.2 k
      rw [freeParamIndivBounds_iff] at hk
      exact mul_le_mul_of_nonneg_left hk.2 (hpy k.succ).le
    calc max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0)
        ≤ ∑ k : Fin N, py k.succ * z true k.succ := hv.1.1
      _ = py n.succ * z true n.succ +
            ∑ k ∈ Finset.univ.erase n, py k.succ * z true k.succ :=
          (Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ py k.succ * z true k.succ)
            (Finset.mem_univ n)).symm
      _ ≤ py n.succ * pE n.succ +
            ∑ k ∈ Finset.univ.erase n, py k.succ * min 1 (pE k.succ / qx) :=
          add_le_add hterm_n hsum_erase
  · intro hcap
    have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
    rw [freeParamValid_iff, freeParamSumBounds_iff] at hv₀
    rw [isCompatibleCond_iff] at hz₀
    have hz01 := hz₀.1
    have hpEn_01 : 0 ≤ pE n.succ ∧ pE n.succ ≤ 1 := by
      have hE := hz₀.2.2.2 n.succ
      exact ⟨by nlinarith [(hz01 true n.succ).1, (hz01 false n.succ).1],
        by nlinarith [(hz01 true n.succ).2, (hz01 false n.succ).2]⟩
    let l : Fin N → ℝ := fun k ↦ max 0 ((pE k.succ - (1 - qx)) / qx)
    let u : Fin N → ℝ := fun k ↦ min 1 (pE k.succ / qx)
    let g : Fin N → ℝ := fun k ↦ if k = n then pE n.succ else u k
    let w₀ : Fin N → ℝ := fun k ↦ z₀ true k.succ
    have hw₀_lu : ∀ k, l k ≤ w₀ k ∧ w₀ k ≤ u k := fun k ↦ by
      have hk := hv₀.2 k
      rw [freeParamIndivBounds_iff] at hk
      exact hk
    have hn_indiv : l n ≤ pE n.succ ∧ pE n.succ ≤ u n := by
      have hn := delta_succ_indivBounds hq0 hq1 hpEn_01
      rw [freeParamIndivBounds_iff] at hn
      exact hn
    have hlg : ∀ k, l k ≤ g k := fun k ↦ by
      by_cases hk : k = n
      · dsimp only [g]; rw [ite_eq_left hk, hk]; exact hn_indiv.1
      · dsimp only [g]; rw [ite_eq_right hk]; exact (hw₀_lu k).1.trans (hw₀_lu k).2
    have hgu : ∀ k, g k ≤ u k := fun k ↦ by
      by_cases hk : k = n
      · dsimp only [g]; rw [ite_eq_left hk, hk]; exact hn_indiv.2
      · dsimp only [g]; rw [ite_eq_right hk]
    let L : ℝ := max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0)
    let U : ℝ := min (((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx) pT11
    let Sl : ℝ := ∑ k : Fin N, py k.succ * l k
    let Sg : ℝ := ∑ k : Fin N, py k.succ * g k
    let W₀ : ℝ := ∑ k : Fin N, py k.succ * w₀ k
    have hSl_W₀ : Sl ≤ W₀ :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw₀_lu k).1 (hpy k.succ).le
    have hSl_Sg : Sl ≤ Sg :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlg k) (hpy k.succ).le
    have hL_W₀ : L ≤ W₀ := hv₀.1.1
    have hW₀_U : W₀ ≤ U := hv₀.1.2
    have hL_U : L ≤ U := hL_W₀.trans hW₀_U
    have hSl_U : Sl ≤ U := hSl_W₀.trans hW₀_U
    have hgn : g n = pE n.succ := by dsimp only [g]; rw [ite_eq_left (rfl : n = n)]
    have hSg_eq : Sg = py n.succ * pE n.succ +
        ∑ k ∈ Finset.univ.erase n, py k.succ * u k := by
      dsimp only [Sg]
      rw [← Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ py k.succ * g k)
        (Finset.mem_univ n), hgn]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ n := (Finset.mem_erase.mp hk).1
      dsimp only [g]
      rw [ite_eq_right hkne]
    have hL_Sg : L ≤ Sg := by rw [hSg_eq]; exact hcap
    set T : ℝ := max Sl L
    have hSl_T : Sl ≤ T := le_max_left _ _
    have hT_Sg : T ≤ Sg := max_le hSl_Sg hL_Sg
    have hL_T : L ≤ T := le_max_right _ _
    have hT_U : T ≤ U := max_le hSl_U hL_U
    rcases convex_interp_exists_compat py l g hlg T hSl_T hT_Sg with ⟨w, hw_lg, hw_sum⟩
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨by rw [hw_sum]; exact hL_T, by rw [hw_sum]; exact hT_U⟩, fun k ↦ ?_⟩
      rw [freeParamIndivBounds_iff]
      exact ⟨(hw_lg k).1, (hw_lg k).2.trans (hgu k)⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, max_eq_left ?_⟩
    rw [delta_succ_eq_freeParam (ne_of_gt h1qx) hr n, condOfFreeParam_true_succ]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hw_lg n).2.trans_eq hgn)) h1qx.le

/-- Exact compatibility characterization for the $Y = n + 1$ term in $\Delta$ being strictly
positive (repairing Remark 32, `Appendix/appendix_main.tex` L544--546): given $0 < q_x < 1$,
positive weights $p_{y_i} > 0$, and at least one compatible distribution $z_0$, there exists a
compatible $z$ with $\max(0, z(1, n + 1) - z(0, n + 1)) > 0$ iff $0 < p^E_{1,n+1} < 1$ and
$p_{y_{n+1}} p^E_{1,n+1} + \sum_{k \ne n} p_{y_{k+1}} \max(0, (p^E_{1,k+1} - (1 - q_x)) / q_x)$
is strictly less than the weighted-sum upper bound of `FreeParamSumBounds`. -/
theorem exists_compatible_delta_succ_pos_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) (n : Fin N) :
    (∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      0 < max 0 (z true n.succ - z false n.succ)) ↔
      (0 < pE n.succ ∧ pE n.succ < 1) ∧
        py n.succ * pE n.succ +
            ∑ k ∈ Finset.univ.erase n, py k.succ * max 0 ((pE k.succ - (1 - qx)) / qx) <
          min (((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx) pT11 := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hcompat := compatibility_identity hz₀
  constructor
  · rintro ⟨z, hz, hmax⟩
    have hdiff : 0 < z true n.succ - z false n.succ :=
      (lt_max_iff.mp hmax).resolve_left (lt_irrefl 0)
    have hv := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz
    rw [freeParamValid_iff, freeParamSumBounds_iff] at hv
    rw [isCompatibleCond_iff] at hz
    have hz1n_le : z true n.succ ≤ 1 := (hz.1 true n.succ).2
    have hz0n_ge : 0 ≤ z false n.succ := (hz.1 false n.succ).1
    have hEn : qx * z true n.succ + (1 - qx) * z false n.succ = pE n.succ := hz.2.2.2 n.succ
    have hz1n_pos : 0 < z true n.succ := by linarith
    have hz0n_lt1 : z false n.succ < 1 := by linarith
    have hmul1 : 0 < qx * z true n.succ := mul_pos hq0 hz1n_pos
    have hmul2 : 0 ≤ (1 - qx) * z false n.succ := mul_nonneg h1qx.le hz0n_ge
    have hpEn_pos : 0 < pE n.succ := by linarith
    have h1m1 : 0 ≤ qx * (1 - z true n.succ) := mul_nonneg hq0.le (sub_nonneg.mpr hz1n_le)
    have h1m2 : 0 < (1 - qx) * (1 - z false n.succ) := mul_pos h1qx (sub_pos.mpr hz0n_lt1)
    have h1mE : 1 - pE n.succ = qx * (1 - z true n.succ) + (1 - qx) * (1 - z false n.succ) := by
      rw [← hEn]; ring
    have hpEn_lt1 : pE n.succ < 1 := by linarith
    have hr := (marginal_system_iff_isRrefSolution (ne_of_gt h1qx)
      (ne_of_gt (hpy 0)) hcompat z).mp hz.2
    rw [delta_succ_eq_freeParam (ne_of_gt h1qx) hr n, lt_div_iff₀ h1qx, zero_mul, sub_pos]
      at hdiff
    have hsplit : ∑ k : Fin N, py k.succ * z true k.succ =
        py n.succ * z true n.succ + ∑ k ∈ Finset.univ.erase n, py k.succ * z true k.succ :=
      (Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ py k.succ * z true k.succ)
        (Finset.mem_univ n)).symm
    have hterm_n : py n.succ * pE n.succ < py n.succ * z true n.succ :=
      mul_lt_mul_of_pos_left hdiff (hpy n.succ)
    have hsum_erase :
        ∑ k ∈ Finset.univ.erase n, py k.succ * max 0 ((pE k.succ - (1 - qx)) / qx) ≤
          ∑ k ∈ Finset.univ.erase n, py k.succ * z true k.succ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := hv.2 k
      rw [freeParamIndivBounds_iff] at hk
      exact mul_le_mul_of_nonneg_left hk.1 (hpy k.succ).le
    have hlt_sum : py n.succ * pE n.succ +
        ∑ k ∈ Finset.univ.erase n, py k.succ * max 0 ((pE k.succ - (1 - qx)) / qx) <
        ∑ k : Fin N, py k.succ * z true k.succ := by
      rw [hsplit]
      exact add_lt_add_of_lt_of_le hterm_n hsum_erase
    exact ⟨⟨hpEn_pos, hpEn_lt1⟩, hlt_sum.trans_le hv.1.2⟩
  · rintro ⟨⟨hpEn_pos, hpEn_lt1⟩, hlt⟩
    have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
    rw [freeParamValid_iff, freeParamSumBounds_iff] at hv₀
    let l : Fin N → ℝ := fun k ↦ max 0 ((pE k.succ - (1 - qx)) / qx)
    let u : Fin N → ℝ := fun k ↦ min 1 (pE k.succ / qx)
    let w₀ : Fin N → ℝ := fun k ↦ z₀ true k.succ
    have hw₀_lu : ∀ k, l k ≤ w₀ k ∧ w₀ k ≤ u k := fun k ↦ by
      have hk := hv₀.2 k
      rw [freeParamIndivBounds_iff] at hk
      exact hk
    let L : ℝ := max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0)
    let U : ℝ := min (((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx) pT11
    let Wl_other : ℝ := ∑ k ∈ Finset.univ.erase n, py k.succ * l k
    have hpE_lt_div : pE n.succ < pE n.succ / qx := by
      rw [lt_div_iff₀ hq0]
      have hmul := mul_lt_mul_of_pos_left hq1 hpEn_pos
      rwa [mul_one] at hmul
    have hpE_lt_un : pE n.succ < u n := lt_min hpEn_lt1 hpE_lt_div
    have hpE_lt_cap : pE n.succ < (U - Wl_other) / py n.succ := by
      rw [lt_div_iff₀ (hpy n.succ), mul_comm]
      exact lt_sub_iff_add_lt.mpr hlt
    let m : ℝ := min (u n) ((U - Wl_other) / py n.succ)
    have hpE_lt_m : pE n.succ < m := lt_min hpE_lt_un hpE_lt_cap
    let a : ℝ := (pE n.succ + m) / 2
    have hpE_lt_a : pE n.succ < a := by dsimp only [a]; linarith
    have ha_lt_m : a < m := by dsimp only [a]; linarith
    have ha_le_un : a ≤ u n := (ha_lt_m.trans_le (min_le_left _ _)).le
    have ha_lt_cap : a < (U - Wl_other) / py n.succ := ha_lt_m.trans_le (min_le_right _ _)
    have hpya_lt_U : py n.succ * a + Wl_other < U := by
      rw [lt_div_iff₀ (hpy n.succ), mul_comm] at ha_lt_cap
      exact lt_sub_iff_add_lt.mp ha_lt_cap
    have hn_lo : l n ≤ pE n.succ := by
      have hn := delta_succ_indivBounds hq0 hq1 ⟨hpEn_pos.le, hpEn_lt1.le⟩
      rw [freeParamIndivBounds_iff] at hn
      exact hn.1
    let f : Fin N → ℝ := fun k ↦ if k = n then a else l k
    have hl_f : ∀ k, l k ≤ f k := fun k ↦ by
      by_cases hk : k = n
      · dsimp only [f]; rw [ite_eq_left hk, hk]; exact hn_lo.trans hpE_lt_a.le
      · dsimp only [f]; rw [ite_eq_right hk]
    have hf_u : ∀ k, f k ≤ u k := fun k ↦ by
      by_cases hk : k = n
      · dsimp only [f]; rw [ite_eq_left hk, hk]; exact ha_le_un
      · dsimp only [f]; rw [ite_eq_right hk]; exact (hw₀_lu k).1.trans (hw₀_lu k).2
    let Sf : ℝ := ∑ k : Fin N, py k.succ * f k
    let Su : ℝ := ∑ k : Fin N, py k.succ * u k
    let W₀ : ℝ := ∑ k : Fin N, py k.succ * w₀ k
    have hfn : f n = a := by dsimp only [f]; rw [ite_eq_left (rfl : n = n)]
    have hSf_eq : Sf = py n.succ * a + Wl_other := by
      dsimp only [Sf, Wl_other]
      rw [← Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ py k.succ * f k)
        (Finset.mem_univ n), hfn]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ n := (Finset.mem_erase.mp hk).1
      dsimp only [f]
      rw [ite_eq_right hkne]
    have hSf_lt_U : Sf < U := by rw [hSf_eq]; exact hpya_lt_U
    have hSf_Su : Sf ≤ Su :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf_u k) (hpy k.succ).le
    have hW₀_Su : W₀ ≤ Su :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw₀_lu k).2 (hpy k.succ).le
    have hL_W₀ : L ≤ W₀ := hv₀.1.1
    have hW₀_U : W₀ ≤ U := hv₀.1.2
    have hL_Su : L ≤ Su := hL_W₀.trans hW₀_Su
    have hL_U : L ≤ U := hL_W₀.trans hW₀_U
    set T : ℝ := max Sf L
    have hSf_T : Sf ≤ T := le_max_left _ _
    have hT_Su : T ≤ Su := max_le hSf_Su hL_Su
    have hL_T : L ≤ T := le_max_right _ _
    have hT_U : T ≤ U := max_le hSf_lt_U.le hL_U
    rcases convex_interp_exists_compat py f u hf_u T hSf_T hT_Su with ⟨w, hw_fu, hw_sum⟩
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨by rw [hw_sum]; exact hL_T, by rw [hw_sum]; exact hT_U⟩, fun k ↦ ?_⟩
      rw [freeParamIndivBounds_iff]
      exact ⟨(hl_f k).trans (hw_fu k).1, (hw_fu k).2⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, lt_max_of_lt_right ?_⟩
    rw [delta_succ_eq_freeParam (ne_of_gt h1qx) hr n, condOfFreeParam_true_succ]
    exact div_pos (sub_pos.mpr (hpE_lt_a.trans_le (hfn.symm.le.trans (hw_fu n).1))) h1qx

end DeltaCompatibility

end

end Papers.arxiv_2310_08406
