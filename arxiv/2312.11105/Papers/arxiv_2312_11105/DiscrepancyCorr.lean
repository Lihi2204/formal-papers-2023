module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v2),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.Defs
public import PaperLib.NumberTheory.Discrepancy.Sequence

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Nth

/-!
# Discrepancy Criterion for Higher-Order Weak Poissonian Box Correlations

Quantitative interval and circular-ball counting bounds from extreme sequence discrepancy,
upper and lower sandwiches linking the $(k, \beta)$-box correlation statistic $R_{k,\beta}$ to
single-coordinate ball counts and the neighborhood count $F_{\beta,k}$, and the discrepancy
sufficient condition for $(k, \beta)$-Poissonian box correlations (`0 < β ≤ 1 - ε`) from
Fiedler and Weiß, *"Weak Poissonian box correlations of higher order"* (`arXiv:2312.11105v2`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy`: half-open
  interval counting error bounded by $N D_N(x)$.
* `Papers.«arxiv-2312.11105».abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy`: closed-interval
  counting error bounded by $2 N D_N(x)$ for sequences in $[0, 1]$.
* `Papers.«arxiv-2312.11105».abs_card_filter_distInt_sub_le_seqExtremeDiscrepancy`:
  nearest-integer neighborhood counting error bounded by $4 N D_N(x)$ for $0 \le r < 1/2$.
* `Papers.«arxiv-2312.11105».boxCorr_mul_rpow_add_diag_eq_sum_boxCenterCount`,
  `Papers.«arxiv-2312.11105».boxCorr_mul_rpow_le_sum_boxCenterCount`,
  `Papers.«arxiv-2312.11105».card_diag_boxCenterCount_le`,
  `Papers.«arxiv-2312.11105».card_diag_boxCenterCount_le_sum_boxCenterCount`: exact identity
  and diagonal-term bounds connecting $R_{k,\beta}$ and $F_{\beta,k}$.
* `Papers.«arxiv-2312.11105».boxCorr_mul_rpow_le_sum_prod_card`,
  `Papers.«arxiv-2312.11105».sum_prod_max_sub_le_boxCorr_mul_rpow`: upper and lower
  single-coordinate product sandwiches for $R_{k,\beta}$.
* `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_one`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy_of_one_le`,
  `Papers.«arxiv-2312.11105».tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_of_seqExtremeDiscrepancy_log_div`: discrepancy
  criterion for $(k, \beta)$-Poissonian box correlations and logarithmic-discrepancy helpers.
* `Papers.«arxiv-2312.11105».errata_sum_boxCenterCount_ne_boxCorr_counterexample`: finite-$N$
  counterexample to the exact unguarded identity on line 431 (diagonal terms $i_l = i$).

## Source correspondence

* `main.tex` (`arXiv:2312.11105v2`, Sections 1–2):
  - Eq. `(13)` (`\label{eq:def_F_t_s_N}`) and line 431:
    `boxCorr_mul_rpow_add_diag_eq_sum_boxCenterCount`,
    `boxCorr_mul_rpow_le_sum_boxCenterCount`, `card_diag_boxCenterCount_le`,
    `boxCorr_mul_rpow_le_sum_prod_card`, `sum_prod_max_sub_le_boxCorr_mul_rpow`,
    `errata_sum_boxCenterCount_ne_boxCorr_counterexample`.
  - `\label{thm:poiss_k_corr_and_discrepancy}` (lines 177–178, proof lines 428–442):
    `hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy`,
    `hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy_of_one_le`,
    `tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div`,
    `hasPoissonianBoxCorr_of_seqExtremeDiscrepancy_log_div`.

## Formalization Notes

See `README.md#formalization-notes` for line 431 (diagonal terms `∃ l, i_l = i` in
`F_{\beta,k}(x_i, ...)`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Closed-Interval and Circular-Ball Counting Bounds from Extreme Discrepancy -/

/-- Half-open interval counting error on `{1, ..., N}` bounded by `N * D_N(x)` for `1 ≤ N`
and `0 ≤ a ≤ b ≤ 1`. -/
theorem abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy
    (x : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b).card : ℝ) - (N : ℝ) * (b - a)| ≤
      (N : ℝ) *
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun n _ ↦ x n
  let a' : Fin 1 → ℝ := fun _ ↦ a
  let b' : Fin 1 → ℝ := fun _ ↦ b
  have ha' : a' ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
    ⟨fun _ ↦ ha, fun _ ↦ hab.trans hb⟩
  have hb' : b' ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
    ⟨fun _ ↦ ha.trans hab, fun _ ↦ hb⟩
  have hab' : ∀ i : Fin 1, a' i ≤ b' i := fun _ ↦ hab
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbox :=
    NumberTheory.Discrepancy.abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy
      ω hN ha' hb' hab'
  have hvol : volume.real (NumberTheory.Discrepancy.axisBox a' b') = b - a := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox hab']
    simp [a', b']
  have hfilt : ((Finset.Icc 1 N).filter fun j ↦ ω j ∈ NumberTheory.Discrepancy.axisBox a' b') =
      (Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b := by
    refine Finset.filter_congr fun j _ ↦ ?_
    simp [ω, a', b', NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico]
  rw [hvol, hfilt] at hbox
  calc |(((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b).card : ℝ) - (N : ℝ) * (b - a)|
      = |(N : ℝ) *
          ((((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b).card : ℝ) / (N : ℝ) -
            (b - a))| := by
        congr 1; field_simp [hNpos.ne']
    _ = (N : ℝ) *
          |(((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b).card : ℝ) / (N : ℝ) -
            (b - a)| := by
        rw [abs_mul, abs_of_pos hNpos]
    _ ≤ (N : ℝ) *
          NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N :=
        mul_le_mul_of_nonneg_left hbox hNpos.le

/-- Closed-interval counting error on `{1, ..., N}` bounded by `2 * N * D_N(x)` for any
sequence `x` in `[0, 1]`, `1 ≤ N`, and `0 ≤ a ≤ b ≤ 1`. -/
theorem abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j ≤ b).card : ℝ) - (N : ℝ) * (b - a)| ≤
      2 * (N : ℝ) *
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N := by
  classical
  let D := NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N
  have hD_nonneg : 0 ≤ D :=
    NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg _ N
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  let cIco : ℝ := (((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b).card : ℝ)
  let cIcc : ℝ := (((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j ≤ b).card : ℝ)
  have hlo : (N : ℝ) * (b - a) - 2 * (N : ℝ) * D ≤ cIcc := by
    have hIco := abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy x hN ha hab hb
    have hsub : ((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b) ⊆
        (Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j ≤ b := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1, hj.2.2.le⟩
    have hle : cIco ≤ cIcc := by
      dsimp only [cIco, cIcc]
      exact_mod_cast Finset.card_le_card hsub
    have h1 := (abs_le.mp hIco).1
    nlinarith
  have hhi : cIcc ≤ (N : ℝ) * (b - a) + 2 * (N : ℝ) * D := by
    rcases lt_or_eq_of_le hb with hb_lt | rfl
    · have hc_le : cIcc ≤ (N : ℝ) * (b - a) + (N : ℝ) * D := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let b' : ℝ := min (b + ε / (N : ℝ)) 1
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hb'_ge : b ≤ b' := le_min (by linarith [div_pos hε hNpos]) hb
        have hb'_lt : b < b' := lt_min (by linarith [div_pos hε hNpos]) hb_lt
        have hb'_le1 : b' ≤ 1 := min_le_right _ _
        have hIco' :=
          abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy x hN ha (hab.trans hb'_ge) hb'_le1
        have hsub : ((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j ≤ b) ⊆
            (Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b' := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.1, hj.2.2.trans_lt hb'_lt⟩
        have hle' : cIcc ≤
            (((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < b').card : ℝ) := by
          dsimp only [cIcc]
          exact_mod_cast Finset.card_le_card hsub
        have hup := (abs_le.mp hIco').2
        have hb'_le_add : b' ≤ b + ε / (N : ℝ) := min_le_left _ _
        have hmul : (N : ℝ) * (b' - a) ≤ (N : ℝ) * (b - a) + ε := by
          calc (N : ℝ) * (b' - a)
              ≤ (N : ℝ) * (b + ε / (N : ℝ) - a) :=
                mul_le_mul_of_nonneg_left (by linarith) hN_nonneg
            _ = (N : ℝ) * (b - a) + ε := by field_simp [hNpos.ne']; ring
        linarith
      nlinarith
    · have hpart1 : ((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j ≤ 1).card =
          ((Finset.Icc 1 N).filter fun j ↦ a ≤ x j ∧ x j < 1).card +
            ((Finset.Icc 1 N).filter fun j ↦ x j = 1).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hj, h1, h2⟩
            rcases lt_or_eq_of_le h2 with hlt | heq
            · exact Or.inl ⟨hj, h1, hlt⟩
            · exact Or.inr ⟨hj, heq⟩
          · rintro (⟨hj, h1, h2⟩ | ⟨hj, heq⟩)
            · exact ⟨hj, h1, h2.le⟩
            · exact ⟨hj, heq ▸ hab, heq.le⟩
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          rw [Finset.mem_filter] at hj1 hj2
          linarith [hj1.2.2, hj2.2]
      have hpart0 : ((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j < 1).card +
          ((Finset.Icc 1 N).filter fun j ↦ x j = 1).card = N := by
        rw [← Finset.card_union_of_disjoint]
        · have huniv : ((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j < 1) ∪
              ((Finset.Icc 1 N).filter fun j ↦ x j = 1) = Finset.Icc 1 N := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter]
            refine ⟨by rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj, fun hj ↦ ?_⟩
            rcases lt_or_eq_of_le (hx j).2 with hlt | heq
            · exact Or.inl ⟨hj, (hx j).1, hlt⟩
            · exact Or.inr ⟨hj, heq⟩
          rw [huniv, Nat.card_Icc, Nat.add_sub_cancel]
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          rw [Finset.mem_filter] at hj1 hj2
          linarith [hj1.2.2, hj2.2]
      have hIco0 := abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy x hN le_rfl zero_le_one le_rfl
      have hIcoA := abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy x hN ha hab le_rfl
      have h0_lo : (N : ℝ) - (N : ℝ) * D ≤
          (((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j < 1).card : ℝ) := by
        have := (abs_le.mp hIco0).1
        linarith
      have heq1_le : (((Finset.Icc 1 N).filter fun j ↦ x j = 1).card : ℝ) ≤ (N : ℝ) * D := by
        have h0_cast : (((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j < 1).card : ℝ) +
            (((Finset.Icc 1 N).filter fun j ↦ x j = 1).card : ℝ) = (N : ℝ) := by
          exact_mod_cast hpart0
        linarith
      have h1_cast : cIcc = cIco + (((Finset.Icc 1 N).filter fun j ↦ x j = 1).card : ℝ) := by
        dsimp only [cIcc, cIco]
        exact_mod_cast hpart1
      have ha_hi := (abs_le.mp hIcoA).2
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma distInt_sub_le_iff_of_mem_Icc {t y r : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hr : r < 1 / 2) :
    Real.distInt (t - y) ≤ r ↔
      (if r < t ∧ t < 1 - r then t - r ≤ y ∧ y ≤ t + r
       else if t ≤ r then (0 ≤ y ∧ y ≤ t + r) ∨ (1 + t - r ≤ y ∧ y ≤ 1)
       else (0 ≤ y ∧ y ≤ t + r - 1) ∨ (t - r ≤ y ∧ y ≤ 1)) := by
  have hdist_iff : Real.distInt (t - y) ≤ r ↔ ∃ m : ℤ, |t - y - m| ≤ r := by
    refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ (Real.distInt_le_abs_sub_int (t - y) m).trans hm⟩
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (t - y)
    exact ⟨m, hm ▸ h⟩
  have hm_range : ∀ m : ℤ, |t - y - m| ≤ r → m = -1 ∨ m = 0 ∨ m = 1 := by
    intro m hm
    obtain ⟨h1, h2⟩ := abs_le.mp hm
    have hlt2 : (m : ℝ) < (2 : ℝ) := by linarith [ht.2, hy.1]
    have hgt2 : (-2 : ℝ) < (m : ℝ) := by linarith [ht.1, hy.2]
    have hm1 : m < 2 := by exact_mod_cast hlt2
    have hm2 : -2 < m := by exact_mod_cast hgt2
    omega
  split_ifs with hmid hlo
  · rw [hdist_iff]
    refine ⟨?_, fun h ↦ ⟨0, by simpa [abs_le] using ⟨by linarith, by linarith⟩⟩⟩
    rintro ⟨m, hm⟩
    rcases hm_range m hm with rfl | rfl | rfl
    · obtain ⟨_, h2⟩ := abs_le.mp hm
      exfalso; push_cast at h2; linarith [hy.2, hmid.1]
    · simp only [Int.cast_zero, sub_zero, abs_le] at hm
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1, _⟩ := abs_le.mp hm
      exfalso; push_cast at h1; linarith [hy.1, hmid.2]
  · rw [hdist_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩
      rcases hm_range m hm with rfl | rfl | rfl
      · obtain ⟨_, h2⟩ := abs_le.mp hm
        push_cast at h2
        exact Or.inr ⟨by linarith, hy.2⟩
      · simp only [Int.cast_zero, sub_zero, abs_le] at hm
        exact Or.inl ⟨hy.1, by linarith⟩
      · obtain ⟨h1, _⟩ := abs_le.mp hm
        exfalso; push_cast at h1; linarith [hy.1, hlo]
    · rintro (⟨_, hy2⟩ | ⟨hy1, hy2⟩)
      · exact ⟨0, by simpa [abs_le] using ⟨by linarith [ht.1], by linarith⟩⟩
      · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one, abs_le]; constructor <;> linarith [ht.1]⟩
  · have hhi : 1 - r ≤ t := by
      push Not at hmid hlo
      exact hmid hlo
    rw [hdist_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩
      rcases hm_range m hm with rfl | rfl | rfl
      · obtain ⟨_, h2⟩ := abs_le.mp hm
        exfalso; push_cast at h2; linarith [hy.2, hhi]
      · simp only [Int.cast_zero, sub_zero, abs_le] at hm
        exact Or.inr ⟨by linarith, hy.2⟩
      · obtain ⟨h1, _⟩ := abs_le.mp hm
        push_cast at h1
        exact Or.inl ⟨hy.1, by linarith⟩
    · rintro (⟨hy1, hy2⟩ | ⟨hy1, _⟩)
      · exact ⟨1, by rw [Int.cast_one, abs_le]; constructor <;> linarith [ht.2]⟩
      · exact ⟨0, by simpa [abs_le] using ⟨by linarith [ht.2], by linarith⟩⟩

private lemma distInt_sub_le_iff_mid {t y r : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hr : r < 1 / 2)
    (hmid : r < t ∧ t < 1 - r) :
    Real.distInt (t - y) ≤ r ↔ t - r ≤ y ∧ y ≤ t + r := by
  rw [distInt_sub_le_iff_of_mem_Icc ht hy hr]
  split_ifs
  rfl

private lemma distInt_sub_le_iff_lo {t y r : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hr : r < 1 / 2)
    (hlo : t ≤ r) :
    Real.distInt (t - y) ≤ r ↔ (0 ≤ y ∧ y ≤ t + r) ∨ (1 + t - r ≤ y ∧ y ≤ 1) := by
  rw [distInt_sub_le_iff_of_mem_Icc ht hy hr]
  split_ifs with h1
  · exfalso; linarith [h1.1]
  · rfl

private lemma distInt_sub_le_iff_hi {t y r : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hr : r < 1 / 2)
    (hhi : 1 - r ≤ t) :
    Real.distInt (t - y) ≤ r ↔ (0 ≤ y ∧ y ≤ t + r - 1) ∨ (t - r ≤ y ∧ y ≤ 1) := by
  rw [distInt_sub_le_iff_of_mem_Icc ht hy hr]
  split_ifs with h1 h2
  · exfalso; linarith [h1.2]
  · exfalso; linarith
  · rfl

/-- Nearest-integer neighborhood counting error on `{1, ..., N}` bounded by `4 * N * D_N(x)` for
any sequence `x` in `[0, 1]`, `1 ≤ N`, `t ∈ [0, 1]`, and `0 ≤ r < 1 / 2`. -/
theorem abs_card_filter_distInt_sub_le_seqExtremeDiscrepancy
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {t r : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    |(((Finset.Icc 1 N).filter fun j ↦ Real.distInt (t - x j) ≤ r).card : ℝ) -
        (N : ℝ) * (2 * r)| ≤
      4 * (N : ℝ) *
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N := by
  classical
  let D := NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N
  have hD_nonneg : 0 ≤ D :=
    NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg _ N
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  by_cases hmid : r < t ∧ t < 1 - r
  · have hfilt : ((Finset.Icc 1 N).filter fun j ↦ Real.distInt (t - x j) ≤ r) =
        (Finset.Icc 1 N).filter fun j ↦ t - r ≤ x j ∧ x j ≤ t + r := by
      refine Finset.filter_congr fun j _ ↦ ?_
      exact distInt_sub_le_iff_mid ht (hx j) hr1 hmid
    rw [hfilt]
    have hbound := abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy hx hN
      (a := t - r) (b := t + r) (by linarith [hmid.1]) (by linarith [hr0]) (by linarith [hmid.2])
    rw [show t + r - (t - r) = 2 * r by ring] at hbound
    exact hbound.trans (by nlinarith)
  · by_cases hlo : t ≤ r
    · have hdisj : Disjoint
          ((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r)
          ((Finset.Icc 1 N).filter fun j ↦ 1 + t - r ≤ x j ∧ x j ≤ 1) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_filter] at hj1 hj2
        linarith [hj1.2.2, hj2.2.1, hr1]
      have hfilt : ((Finset.Icc 1 N).filter fun j ↦ Real.distInt (t - x j) ≤ r) =
          ((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r) ∪
            ((Finset.Icc 1 N).filter fun j ↦ 1 + t - r ≤ x j ∧ x j ≤ 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hj, hdist⟩
          rw [distInt_sub_le_iff_lo ht (hx j) hr1 hlo] at hdist
          rcases hdist with h1 | h2
          · exact Or.inl ⟨hj, h1⟩
          · exact Or.inr ⟨hj, h2⟩
        · rintro (⟨hj, h1⟩ | ⟨hj, h2⟩)
          · exact ⟨hj, (distInt_sub_le_iff_lo ht (hx j) hr1 hlo).mpr (Or.inl h1)⟩
          · exact ⟨hj, (distInt_sub_le_iff_lo ht (hx j) hr1 hlo).mpr (Or.inr h2)⟩
      rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hb1 := abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy hx hN
        (a := 0) (b := t + r) le_rfl (by linarith [ht.1, hr0]) (by linarith [hlo, hr1])
      have hb2 := abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy hx hN
        (a := 1 + t - r) (b := 1) (by linarith [ht.1, hr1]) (by linarith [hlo]) le_rfl
      have hsplit : (N : ℝ) * (2 * r) =
          (N : ℝ) * (t + r - 0) + (N : ℝ) * (1 - (1 + t - r)) := by ring
      rw [hsplit]
      have htri := abs_add_le
        ((((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r).card : ℝ) -
          (N : ℝ) * (t + r - 0))
        ((((Finset.Icc 1 N).filter fun j ↦ 1 + t - r ≤ x j ∧ x j ≤ 1).card : ℝ) -
          (N : ℝ) * (1 - (1 + t - r)))
      have heq : ((((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r).card : ℝ) +
            (((Finset.Icc 1 N).filter fun j ↦ 1 + t - r ≤ x j ∧ x j ≤ 1).card : ℝ)) -
            ((N : ℝ) * (t + r - 0) + (N : ℝ) * (1 - (1 + t - r))) =
          ((((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r).card : ℝ) -
            (N : ℝ) * (t + r - 0)) +
          ((((Finset.Icc 1 N).filter fun j ↦ 1 + t - r ≤ x j ∧ x j ≤ 1).card : ℝ) -
            (N : ℝ) * (1 - (1 + t - r))) := by ring
      rw [heq]
      exact htri.trans (by linarith)
    · have hhi : 1 - r ≤ t := by
        push Not at hmid hlo
        exact hmid hlo
      have hdisj : Disjoint
          ((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r - 1)
          ((Finset.Icc 1 N).filter fun j ↦ t - r ≤ x j ∧ x j ≤ 1) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_filter] at hj1 hj2
        linarith [hj1.2.2, hj2.2.1, hr1]
      have hfilt : ((Finset.Icc 1 N).filter fun j ↦ Real.distInt (t - x j) ≤ r) =
          ((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r - 1) ∪
            ((Finset.Icc 1 N).filter fun j ↦ t - r ≤ x j ∧ x j ≤ 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hj, hdist⟩
          rw [distInt_sub_le_iff_hi ht (hx j) hr1 hhi] at hdist
          rcases hdist with h1 | h2
          · exact Or.inl ⟨hj, h1⟩
          · exact Or.inr ⟨hj, h2⟩
        · rintro (⟨hj, h1⟩ | ⟨hj, h2⟩)
          · exact ⟨hj, (distInt_sub_le_iff_hi ht (hx j) hr1 hhi).mpr (Or.inl h1)⟩
          · exact ⟨hj, (distInt_sub_le_iff_hi ht (hx j) hr1 hhi).mpr (Or.inr h2)⟩
      rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      have hb1 := abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy hx hN
        (a := 0) (b := t + r - 1) le_rfl (by linarith [hhi]) (by linarith [ht.2, hr1])
      have hb2 := abs_card_filter_Icc_sub_le_seqExtremeDiscrepancy hx hN
        (a := t - r) (b := 1) (by linarith [hhi, hr1]) (by linarith [ht.2, hr0]) le_rfl
      have hsplit : (N : ℝ) * (2 * r) =
          (N : ℝ) * (t + r - 1 - 0) + (N : ℝ) * (1 - (t - r)) := by ring
      rw [hsplit]
      have htri := abs_add_le
        ((((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r - 1).card : ℝ) -
          (N : ℝ) * (t + r - 1 - 0))
        ((((Finset.Icc 1 N).filter fun j ↦ t - r ≤ x j ∧ x j ≤ 1).card : ℝ) -
          (N : ℝ) * (1 - (t - r)))
      have heq : ((((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r - 1).card : ℝ) +
            (((Finset.Icc 1 N).filter fun j ↦ t - r ≤ x j ∧ x j ≤ 1).card : ℝ)) -
            ((N : ℝ) * (t + r - 1 - 0) + (N : ℝ) * (1 - (t - r))) =
          ((((Finset.Icc 1 N).filter fun j ↦ 0 ≤ x j ∧ x j ≤ t + r - 1).card : ℝ) -
            (N : ℝ) * (t + r - 1 - 0)) +
          ((((Finset.Icc 1 N).filter fun j ↦ t - r ≤ x j ∧ x j ≤ 1).card : ℝ) -
            (N : ℝ) * (1 - (t - r))) := by ring
      rw [heq]
      exact htri.trans (by linarith)

/-! ### 2. Upper and Lower `boxCenterCount` and `boxCorr` Sandwiches -/

private lemma sum_distinctTupleFinset_succ_last {M : Type*} [AddCommMonoid M]
    (m N : ℕ) (g : (Fin m → ℕ) → ℕ → M) :
    ∑ t ∈ distinctTupleFinset (m + 1) N, g (fun l ↦ t (Fin.castSucc l)) (t (Fin.last m)) =
      ∑ a ∈ Finset.Icc 1 N,
        ∑ j ∈ (distinctTupleFinset m N).filter (fun j ↦ ∀ l : Fin m, j l ≠ a), g j a := by
  classical
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N)
    (t := fun a ↦ (distinctTupleFinset m N).filter (fun j ↦ ∀ l : Fin m, j l ≠ a))
    (f := fun p ↦ g p.2 p.1)]
  refine Finset.sum_bij (fun t _ ↦ ⟨t (Fin.last m), fun l ↦ t (Fin.castSucc l)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    rw [mem_distinctTupleFinset] at ht
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_distinctTupleFinset]
    refine ⟨ht.1 (Fin.last m),
      ⟨fun l ↦ ht.1 (Fin.castSucc l), fun l₁ l₂ h ↦ Fin.castSucc_injective m (ht.2 h)⟩,
      fun l h ↦ (Fin.castSucc_lt_last l).ne (ht.2 h)⟩
  · intro t₁ _ t₂ _ h
    obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp h
    have hsnd' : (fun l ↦ t₁ (Fin.castSucc l)) = fun l ↦ t₂ (Fin.castSucc l) := eq_of_heq hsnd
    ext r
    induction r using Fin.lastCases with
    | cast l => exact congrFun hsnd' l
    | last => exact hfst
  · rintro ⟨a, j⟩ haj
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_distinctTupleFinset] at haj
    refine ⟨Fin.snoc j a, mem_distinctTupleFinset.mpr ⟨?_, ?_⟩, ?_⟩
    · intro r
      induction r using Fin.lastCases with
      | cast l => simpa [Fin.snoc_castSucc] using haj.2.1.1 l
      | last => simpa [Fin.snoc_last] using haj.1
    · intro r₁ r₂ h
      induction r₁ using Fin.lastCases with
      | cast l₁ =>
        induction r₂ using Fin.lastCases with
        | cast l₂ =>
          simp only [Fin.snoc_castSucc] at h
          rw [haj.2.1.2 h]
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd h (haj.2.2 l₁)
      | last =>
        induction r₂ using Fin.lastCases with
        | cast l₂ =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd h.symm (haj.2.2 l₂)
        | last => rfl
    · refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq ?_)
      ext l
      simp [Fin.snoc_castSucc]

private lemma card_filter_boxCorr_eq_sum_off (x : ℕ → ℝ) (m : ℕ) (β : ℝ)
    (s : Fin m → ℝ) (N : ℕ) :
    ((@Finset.filter (Fin (m + 1) → ℕ)
      (fun i ↦ ∀ l : Fin m,
        Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨m, by omega⟩)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (m + 1) N)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 N,
        (((@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∀ l : Fin m, j l ≠ a) ∧
            ∀ l : Fin m, Real.distInt (x a - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)).card : ℝ)) := by
  classical
  let g : (Fin m → ℕ) → ℕ → ℝ :=
    fun j a ↦ if ∀ l : Fin m, Real.distInt (x a - x (j l)) ≤ s l / (N : ℝ) ^ β then 1 else 0
  have hsum := sum_distinctTupleFinset_succ_last m N g
  have hlhs : ∑ t ∈ distinctTupleFinset (m + 1) N,
        g (fun l ↦ t (Fin.castSucc l)) (t (Fin.last m)) =
      ((@Finset.filter (Fin (m + 1) → ℕ)
        (fun i ↦ ∀ l : Fin m,
          Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨m, by omega⟩)) ≤ s l / (N : ℝ) ^ β)
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (m + 1) N)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpred : (∀ l : Fin m,
        Real.distInt (x (t (Fin.last m)) - x (t (Fin.castSucc l))) ≤ s l / (N : ℝ) ^ β) ↔
        (∀ l : Fin m,
          Real.distInt (x (t ⟨l.val, by omega⟩) - x (t ⟨m, by omega⟩)) ≤ s l / (N : ℝ) ^ β) := by
      refine forall_congr' fun l ↦ ?_
      have h1 : (⟨l.val, by omega⟩ : Fin (m + 1)) = Fin.castSucc l := Fin.ext rfl
      have h2 : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
      rw [h1, h2, Real.distInt_sub_comm]
    dsimp only [g]
    by_cases h1 : ∀ l : Fin m,
        Real.distInt (x (t (Fin.last m)) - x (t (Fin.castSucc l))) ≤ s l / (N : ℝ) ^ β
    · simp [h1, hpred.mp h1]
    · simp [h1, mt hpred.mpr h1]
  have hrhs : ∑ a ∈ Finset.Icc 1 N,
        ∑ j ∈ (distinctTupleFinset m N).filter (fun j ↦ ∀ l : Fin m, j l ≠ a), g j a =
      ∑ a ∈ Finset.Icc 1 N,
        (((@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∀ l : Fin m, j l ≠ a) ∧
            ∀ l : Fin m, Real.distInt (x a - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)).card : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    by_cases h1 : ∀ l : Fin m, j l ≠ a <;>
      by_cases h2 : ∀ l : Fin m, Real.distInt (x a - x (j l)) ≤ s l / (N : ℝ) ^ β <;>
      simp [h1, h2]
  rw [← hlhs, ← hrhs, hsum]

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ ↦ Classical.propDecidable _) s a

/-- Exact relation between `boxCorr` and the sum of `boxCenterCount` over `i ∈ {1, ..., N}`,
accounting explicitly for the diagonal tuples `∃ l, j l = i`. -/
theorem boxCorr_mul_rpow_add_diag_eq_sum_boxCenterCount
    (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β s N * (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) +
        ∑ i ∈ Finset.Icc 1 N,
          (((@Finset.filter (Fin (k - 1) → ℕ)
            (fun j ↦ (∃ l : Fin (k - 1), j l = i) ∧
              ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
            (fun _ ↦ Classical.propDecidable _)
            (distinctTupleFinset (k - 1) N)).card : ℝ)) =
      ∑ i ∈ Finset.Icc 1 N, (boxCenterCount x β k (x i) s N : ℝ) := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · simp [boxCorr_zero x hk]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    subst hm
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hrpow_pos : 0 < (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - ((m + 1 - 1 : ℕ) : ℝ) * β) :=
      Real.rpow_pos_of_pos hNpos _
    rw [boxCorr_of_pos x hk, div_mul_cancel₀ _ hrpow_pos.ne']
    have hcorr :
        ((@Finset.filter (Fin (m + 1) → ℕ)
          (fun i ↦ ∀ l : Fin (m + 1 - 1),
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨m + 1 - 1, by omega⟩)) ≤
              s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (m + 1) N)).card : ℝ) =
        ∑ a ∈ Finset.Icc 1 N,
          (((@Finset.filter (Fin (m + 1 - 1) → ℕ)
            (fun j ↦ (∀ l : Fin (m + 1 - 1), j l ≠ a) ∧
              ∀ l : Fin (m + 1 - 1), Real.distInt (x a - x (j l)) ≤ s l / (N : ℝ) ^ β)
            (fun _ ↦ Classical.propDecidable _)
            (distinctTupleFinset (m + 1 - 1) N)).card : ℝ)) :=
      card_filter_boxCorr_eq_sum_off x m β s N
    rw [hcorr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [boxCenterCount_def]
    have hpart :
        (@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∀ l : Fin m, j l ≠ i) ∧
            ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)).card +
        (@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∃ l : Fin m, j l = i) ∧
            ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)).card =
        (@Finset.filter (Fin m → ℕ)
          (fun j ↦ ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)).card := by
      let S := @Finset.filter (Fin m → ℕ)
        (fun j ↦ ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)
      have h1 : (@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∀ l : Fin m, j l ≠ i) ∧
            ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)) =
          S.filter (fun j ↦ ∀ l : Fin m, j l ≠ i) := by
        ext j; simp only [S, Finset.mem_filter]; tauto
      have h2 : (@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∃ l : Fin m, j l = i) ∧
            ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)) =
          S.filter (fun j ↦ ¬ ∀ l : Fin m, j l ≠ i) := by
        ext j
        simp only [S, Finset.mem_filter]
        push Not
        tauto
      rw [h1, h2]
      exact Finset.card_filter_add_card_filter_not (s := S) (p := fun j ↦ ∀ l : Fin m, j l ≠ i)
    exact_mod_cast hpart

/-- Upper comparison between `boxCorr` and the sum of `boxCenterCount`. -/
theorem boxCorr_mul_rpow_le_sum_boxCenterCount
    (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β s N * (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) ≤
      ∑ i ∈ Finset.Icc 1 N, (boxCenterCount x β k (x i) s N : ℝ) := by
  have hdiag : 0 ≤ ∑ i ∈ Finset.Icc 1 N,
      (((@Finset.filter (Fin (k - 1) → ℕ)
        (fun j ↦ (∃ l : Fin (k - 1), j l = i) ∧
          ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
        (fun _ ↦ Classical.propDecidable _)
        (distinctTupleFinset (k - 1) N)).card : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith [boxCorr_mul_rpow_add_diag_eq_sum_boxCenterCount x hk β s N]

/-- Upper bound on the diagonal tuples `(∃ l, j l = i)` in `boxCenterCount` in terms of
single-coordinate ball counts. -/
theorem card_diag_boxCenterCount_le
    (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (i : ℕ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    (@Finset.filter (Fin (k - 1) → ℕ)
      (fun j ↦ (∃ l : Fin (k - 1), j l = i) ∧
        ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)).card ≤
      ∑ l₀ : Fin (k - 1), ∏ l ∈ Finset.univ.erase l₀,
        ((Finset.Icc 1 N).filter fun j ↦ Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card := by
  let A (l : Fin (k - 1)) : Finset ℕ :=
    (Finset.Icc 1 N).filter fun j ↦ Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β
  let B := @Finset.filter (Fin (k - 1) → ℕ)
    (fun j ↦ (∃ l : Fin (k - 1), j l = i) ∧
      ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
    (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)
  let piece (l₀ : Fin (k - 1)) : Finset (Fin (k - 1) → ℕ) :=
    @Finset.filter (Fin (k - 1) → ℕ)
      (fun j ↦ j l₀ = i ∧ ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)
  have hsub : B ⊆ Finset.univ.biUnion piece := by
    intro j hj
    rw [mem_cfilter] at hj
    obtain ⟨⟨l₀, hl₀⟩, hall⟩ := hj.2
    exact Finset.mem_biUnion.mpr ⟨l₀, Finset.mem_univ _, mem_cfilter.mpr ⟨hj.1, hl₀, hall⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro l₀ _
  let T := Fintype.piFinset fun l : {l : Fin (k - 1) // l ≠ l₀} ↦ A l.1
  have hle : (piece l₀).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun j l ↦ j l.1) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, mem_cfilter, mem_distinctTupleFinset] at hj
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      rintro ⟨l, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hj.1.1 l), hj.2.2 l⟩
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_coe, mem_cfilter] at hj₁ hj₂
      ext l
      by_cases hl : l = l₀
      · subst hl; exact hj₁.2.1.trans hj₂.2.1.symm
      · exact congrFun h ⟨l, hl⟩
  refine hle.trans_eq ?_
  rw [Fintype.card_piFinset]
  refine Finset.prod_bij (fun l _ ↦ l.1)
    (fun l _ ↦ Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩)
    (fun l₁ _ l₂ _ h ↦ Subtype.ext h)
    (fun l hl ↦ ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Upper bound on the diagonal tuples `(∃ l, j l = i)` in `boxCenterCount` in terms of
order `k - 1` `boxCenterCount` when `2 ≤ k`. -/
theorem card_diag_boxCenterCount_le_sum_boxCenterCount
    (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ) (i : ℕ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    (@Finset.filter (Fin (k - 1) → ℕ)
      (fun j ↦ (∃ l : Fin (k - 1), j l = i) ∧
        ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)).card ≤
      ∑ l₀ : Fin (k - 1),
        boxCenterCount x β (k - 1) (x i)
          (fun m : Fin (k - 1 - 1) ↦
            s (Fin.cast (by omega)
              ((Fin.cast (by omega : k - 1 = k - 2 + 1) l₀).succAbove
                (Fin.cast (by omega : k - 1 - 1 = k - 2) m)))) N := by
  let B := @Finset.filter (Fin (k - 1) → ℕ)
    (fun j ↦ (∃ l : Fin (k - 1), j l = i) ∧
      ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
    (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)
  let piece (l₀ : Fin (k - 1)) : Finset (Fin (k - 1) → ℕ) :=
    @Finset.filter (Fin (k - 1) → ℕ)
      (fun j ↦ j l₀ = i ∧ ∀ l : Fin (k - 1), Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)
  have hsub : B ⊆ Finset.univ.biUnion piece := by
    intro j hj
    rw [mem_cfilter] at hj
    obtain ⟨⟨l₀, hl₀⟩, hall⟩ := hj.2
    exact Finset.mem_biUnion.mpr ⟨l₀, Finset.mem_univ _, mem_cfilter.mpr ⟨hj.1, hl₀, hall⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro l₀ _
  let l₀' : Fin (k - 2 + 1) := Fin.cast (by omega) l₀
  let emb : Fin (k - 1 - 1) ↪ Fin (k - 1) :=
    (finCongr (by omega : k - 1 - 1 = k - 2)).toEmbedding.trans
      (l₀'.succAboveEmb.trans (finCongr (by omega : k - 2 + 1 = k - 1)).toEmbedding)
  have hemb_apply (m : Fin (k - 1 - 1)) :
      emb m = Fin.cast (by omega) (l₀'.succAbove (Fin.cast (by omega) m)) := rfl
  rw [boxCenterCount_def]
  refine Finset.card_le_card_of_injOn (fun j m ↦ j (emb m)) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, mem_cfilter, mem_distinctTupleFinset] at hj
    rw [Finset.mem_coe, mem_cfilter, mem_distinctTupleFinset]
    refine ⟨⟨fun m ↦ hj.1.1 (emb m), fun m₁ m₂ h ↦ emb.injective (hj.1.2 h)⟩,
      fun m ↦ by simpa only [hemb_apply] using hj.2.2 (emb m)⟩
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_coe, mem_cfilter] at hj₁ hj₂
    ext l
    by_cases hl : l = l₀
    · subst hl; exact hj₁.2.1.trans hj₂.2.1.symm
    · have hl' : Fin.cast (by omega : k - 1 = k - 2 + 1) l ≠ l₀' :=
        fun hEq ↦ hl (Fin.ext (by simpa [l₀'] using congrArg Fin.val hEq))
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hl'
      let m : Fin (k - 1 - 1) := Fin.cast (by omega) r
      have hm : emb m = l := Fin.ext (by simp [hemb_apply, m, hr])
      simpa only [hm] using congrFun h m

/-- Upper bound on `boxCenterCount` by the product of single-coordinate ball counts. -/
theorem boxCenterCount_le_prod_card_filter_distInt
    (x : ℕ → ℝ) (β : ℝ) (k : ℕ) (t : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    (boxCenterCount x β k t s N : ℝ) ≤
      ∏ l : Fin (k - 1),
        (((Finset.Icc 1 N).filter fun j ↦
          Real.distInt (t - x j) ≤ s l / (N : ℝ) ^ β).card : ℝ) := by
  let A (l : Fin (k - 1)) : Finset ℕ :=
    (Finset.Icc 1 N).filter fun j ↦ Real.distInt (t - x j) ≤ s l / (N : ℝ) ^ β
  have hsub : (@Finset.filter (Fin (k - 1) → ℕ)
      (fun i ↦ ∀ l : Fin (k - 1), Real.distInt (t - x (i l)) ≤ s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)) ⊆
      Fintype.piFinset A := by
    intro i hi
    rw [mem_cfilter, mem_distinctTupleFinset] at hi
    rw [Fintype.mem_piFinset]
    intro l
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hi.1.1 l), hi.2 l⟩
  have hnat : boxCenterCount x β k t s N ≤ ∏ l : Fin (k - 1), (A l).card := by
    rw [boxCenterCount_def, ← Fintype.card_piFinset]
    exact Finset.card_le_card hsub
  exact_mod_cast hnat

/-- Upper sandwich bound for `boxCorr` in terms of single-coordinate circular ball counts. -/
theorem boxCorr_mul_rpow_le_sum_prod_card
    (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β s N * (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) ≤
      ∑ i ∈ Finset.Icc 1 N, ∏ l : Fin (k - 1),
        (((Finset.Icc 1 N).filter fun j ↦
          Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℝ) :=
  (boxCorr_mul_rpow_le_sum_boxCenterCount x hk β s N).trans
    (Finset.sum_le_sum fun i _ ↦ boxCenterCount_le_prod_card_filter_distInt x β k (x i) s N)

private lemma prod_card_sub_succ_le_card_filter_piFinset :
    ∀ (m : ℕ) (A : Fin m → Finset ℕ) (i : ℕ),
      ∏ l : Fin m, ((A l).card - (l.val + 1)) ≤
        ((Fintype.piFinset A).filter fun j : Fin m → ℕ ↦
          Function.Injective j ∧ ∀ l : Fin m, j l ≠ i).card
  | 0, A, i => by
    classical
    have hcard : ((Fintype.piFinset A).filter fun j : Fin 0 → ℕ ↦
        Function.Injective j ∧ ∀ l : Fin 0, j l ≠ i).card = 1 := by
      have huniq : (Fintype.piFinset A).filter (fun j : Fin 0 → ℕ ↦
          Function.Injective j ∧ ∀ l : Fin 0, j l ≠ i) = {Fin.elim0} := by
        ext j
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _; ext l; exact l.elim0
        · rintro rfl
          exact ⟨fun l ↦ l.elim0, fun l₁ l₂ _ ↦ Subsingleton.elim l₁ l₂, fun l ↦ l.elim0⟩
      rw [huniq, Finset.card_singleton]
    rw [Fin.prod_univ_zero, hcard]
  | m + 1, A, i => by
    classical
    let A' : Fin m → Finset ℕ := fun l ↦ A (Fin.castSucc l)
    let T' : Finset (Fin m → ℕ) :=
      (Fintype.piFinset A').filter fun j ↦ Function.Injective j ∧ ∀ l : Fin m, j l ≠ i
    let T : Finset (Fin (m + 1) → ℕ) :=
      (Fintype.piFinset A).filter fun j ↦ Function.Injective j ∧ ∀ l : Fin (m + 1), j l ≠ i
    let S (j : Fin m → ℕ) : Finset ℕ :=
      A (Fin.last m) \ insert i (Finset.univ.image j)
    have hS_le (j : Fin m → ℕ) : (A (Fin.last m)).card - (m + 1) ≤ (S j).card := by
      have hsub_le : (insert i (Finset.univ.image j)).card ≤ m + 1 := by
        calc (insert i (Finset.univ.image j)).card
            ≤ (Finset.univ.image j).card + 1 := Finset.card_insert_le _ _
          _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = m + 1 := by simp
      have hcard_sdiff : (A (Fin.last m)).card ≤
          (S j).card + (insert i (Finset.univ.image j)).card :=
        Finset.card_le_card_sdiff_add_card
      omega
    have hsigma : (T'.sigma S).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc p.1 p.2) ?_ ?_
      · rintro ⟨j, a⟩ hp
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hp
        rcases hp with ⟨⟨hjA, hjInj, hjNe⟩, haS⟩
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image] at haS
        push Not at haS
        obtain ⟨haA, haNeI, haNotImg⟩ := haS
        rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_, ?_⟩
        · intro r
          induction r using Fin.lastCases with
          | cast l => simpa [Fin.snoc_castSucc] using hjA l
          | last => simpa [Fin.snoc_last] using haA
        · intro r₁ r₂ h
          induction r₁ using Fin.lastCases with
          | cast l₁ =>
            induction r₂ using Fin.lastCases with
            | cast l₂ =>
              simp only [Fin.snoc_castSucc] at h
              rw [hjInj h]
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
              exact absurd h (haNotImg l₁ (Finset.mem_univ _))
          | last =>
            induction r₂ using Fin.lastCases with
            | cast l₂ =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
              exact absurd h.symm (haNotImg l₂ (Finset.mem_univ _))
            | last => rfl
        · intro r
          induction r using Fin.lastCases with
          | cast l => simpa [Fin.snoc_castSucc] using hjNe l
          | last => simpa [Fin.snoc_last] using haNeI
      · rintro ⟨j₁, a₁⟩ _ ⟨j₂, a₂⟩ _ h
        have h1 : j₁ = j₂ := by
          ext l
          have hl := congrFun h (Fin.castSucc l)
          simpa [Fin.snoc_castSucc] using hl
        have h2 : a₁ = a₂ := by
          have hl := congrFun h (Fin.last m)
          simpa [Fin.snoc_last] using hl
        subst h1; subst h2; rfl
    have ih := prod_card_sub_succ_le_card_filter_piFinset m A' i
    calc ∏ l : Fin (m + 1), ((A l).card - (l.val + 1))
        = (∏ l : Fin m, ((A' l).card - (l.val + 1))) * ((A (Fin.last m)).card - (m + 1)) := by
          rw [Fin.prod_univ_castSucc]
          rfl
      _ ≤ T'.card * ((A (Fin.last m)).card - (m + 1)) :=
          Nat.mul_le_mul_right _ ih
      _ = ∑ _j ∈ T', ((A (Fin.last m)).card - (m + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ T', (S j).card := Finset.sum_le_sum fun j _ ↦ hS_le j
      _ = (T'.sigma S).card := by rw [Finset.card_sigma]
      _ ≤ T.card := hsigma

private lemma natCast_sub_eq_max_intCast (c d : ℕ) :
    ((c - d : ℕ) : ℝ) = max ((((c : ℤ) - (d : ℤ) : ℤ) : ℝ)) 0 := by
  rcases le_or_gt d c with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast; rfl
    · push_cast; exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, max_eq_right]
    push_cast
    linarith [show (c : ℝ) < (d : ℝ) by exact_mod_cast h]

/-- Lower sandwich bound for `boxCorr` in terms of single-coordinate circular ball counts. -/
theorem sum_prod_max_sub_le_boxCorr_mul_rpow
    (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, ∏ l : Fin (k - 1),
        max ((((((Finset.Icc 1 N).filter fun j ↦
          Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℤ) -
            (l.val + 1 : ℤ) : ℤ) : ℝ)) 0 ≤
      boxCorr x k β s N * (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [boxCorr_zero x hk]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    subst hm
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hrpow_pos : 0 < (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - ((m + 1 - 1 : ℕ) : ℝ) * β) :=
      Real.rpow_pos_of_pos hNpos _
    rw [boxCorr_of_pos x hk, div_mul_cancel₀ _ hrpow_pos.ne']
    have hcorr :
        ((@Finset.filter (Fin (m + 1) → ℕ)
          (fun i ↦ ∀ l : Fin (m + 1 - 1),
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨m + 1 - 1, by omega⟩)) ≤
              s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (m + 1) N)).card : ℝ) =
        ∑ a ∈ Finset.Icc 1 N,
          (((@Finset.filter (Fin (m + 1 - 1) → ℕ)
            (fun j ↦ (∀ l : Fin (m + 1 - 1), j l ≠ a) ∧
              ∀ l : Fin (m + 1 - 1), Real.distInt (x a - x (j l)) ≤ s l / (N : ℝ) ^ β)
            (fun _ ↦ Classical.propDecidable _)
            (distinctTupleFinset (m + 1 - 1) N)).card : ℝ)) :=
      card_filter_boxCorr_eq_sum_off x m β s N
    rw [hcorr]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let A (l : Fin m) : Finset ℕ :=
      (Finset.Icc 1 N).filter fun j ↦ Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β
    have hsub : ((Fintype.piFinset A).filter fun j : Fin m → ℕ ↦
          Function.Injective j ∧ ∀ l : Fin m, j l ≠ i) ⊆
        @Finset.filter (Fin m → ℕ)
          (fun j ↦ (∀ l : Fin m, j l ≠ i) ∧
            ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N) := by
      intro j hj
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hj
      rw [mem_cfilter, mem_distinctTupleFinset]
      refine ⟨⟨fun l ↦ Finset.mem_Icc.mp (Finset.mem_filter.mp (hj.1 l)).1, hj.2.1⟩,
        hj.2.2, fun l ↦ (Finset.mem_filter.mp (hj.1 l)).2⟩
    have hnat := (prod_card_sub_succ_le_card_filter_piFinset m A i).trans (Finset.card_le_card hsub)
    have hcast : ((∏ l : Fin m, ((A l).card - (l.val + 1)) : ℕ) : ℝ) ≤
        (((@Finset.filter (Fin m → ℕ)
          (fun j ↦ (∀ l : Fin m, j l ≠ i) ∧
            ∀ l : Fin m, Real.distInt (x i - x (j l)) ≤ s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset m N)).card : ℝ)) := by
      exact_mod_cast hnat
    rw [Nat.cast_prod] at hcast
    refine (Finset.prod_congr rfl fun l _ ↦ ?_).trans_le hcast
    simpa [A, Nat.cast_add, Nat.cast_one] using
      (natCast_sub_eq_max_intCast (A l).card (l.val + 1)).symm

/-! ### 3. Discrepancy Criterion for Higher-Order Weak Poissonian Box Correlations -/

/-- Order `k = 1` box correlations hold unconditionally for every sequence `x` and `β`. -/
theorem hasPoissonianBoxCorr_one (x : ℕ → ℝ) (β : ℝ) : HasPoissonianBoxCorr x 1 β := by
  classical
  rw [hasPoissonianBoxCorr_def]
  intro s _
  have hev : (fun N : ℕ ↦ boxCorr x 1 β s N) =ᶠ[Filter.atTop] fun _ ↦ (1 : ℝ) :=
    (Filter.eventually_ge_atTop 1).mono fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      dsimp only
      rw [boxCorr_of_pos x le_rfl]
      have hfilt : (@Finset.filter (Fin 1 → ℕ)
          (fun i ↦ ∀ l : Fin 0,
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨1 - 1, by omega⟩)) ≤
              s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 1 N)) =
          distinctTupleFinset 1 N := by
        ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _ l; exact l.elim0
      rw [hfilt, card_distinctTupleFinset, Nat.descFactorial_one]
      have hexp : ((1 : ℕ) : ℝ) - ((1 - 1 : ℕ) : ℝ) * β = 1 := by norm_num
      rw [hexp, Real.rpow_one, div_self hNpos.ne']
  simpa using tendsto_const_nhds.congr' hev.symm

/-- Discrepancy criterion for `(k, β)`-Poissonian box correlations (`1 ≤ k`): if `x` takes values
in `[0, 1]` and `N^{1 - ε} D_N(x) → 0` for some `ε > 0`, then `x` has `(k, β)`-Poissonian box
correlations for all `0 < β ≤ 1 - ε` (noting `0 < β ≤ 1 - ε` automatically implies `ε < 1`). -/
theorem hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy_of_one_le
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 < ε)
    (hdisc : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) *
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N)
      Filter.atTop (nhds 0))
    {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 - ε) :
    HasPoissonianBoxCorr x k β := by
  rw [hasPoissonianBoxCorr_def]
  intro s hs
  let D : ℕ → ℝ :=
    fun N ↦ NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N
  let err : ℕ → ℝ := fun N ↦ 4 * ((N : ℝ) ^ (1 - ε) * D N)
  let off : ℕ → ℝ := fun N ↦ (k : ℝ) / (N : ℝ) ^ (1 - β)
  have h1subβ_pos : 0 < 1 - β := by linarith
  have herr : Filter.Tendsto err Filter.atTop (nhds 0) := by
    simpa [err] using hdisc.const_mul 4
  have hrpow_top : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - β)) Filter.atTop Filter.atTop :=
    (_root_.tendsto_rpow_atTop h1subβ_pos).comp tendsto_natCast_atTop_atTop
  have hoff : Filter.Tendsto off Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hrpow_top
  let hiSeq : ℕ → ℝ := fun N ↦ ∏ l : Fin (k - 1), (2 * s l + err N)
  let loSeq : ℕ → ℝ := fun N ↦ ∏ l : Fin (k - 1), max (2 * s l - err N - off N) 0
  have hhi_tend : Filter.Tendsto hiSeq Filter.atTop (nhds (∏ l : Fin (k - 1), 2 * s l)) := by
    refine tendsto_finsetProd _ fun l _ ↦ ?_
    simpa using tendsto_const_nhds.add herr
  have hlo_tend : Filter.Tendsto loSeq Filter.atTop (nhds (∏ l : Fin (k - 1), 2 * s l)) := by
    refine tendsto_finsetProd _ fun l _ ↦ ?_
    have harg : Filter.Tendsto (fun N : ℕ ↦ 2 * s l - err N - off N)
        Filter.atTop (nhds (2 * s l)) := by
      simpa using (tendsto_const_nhds.sub herr).sub hoff
    simpa [max_eq_left (by linarith [hs l] : 0 ≤ 2 * s l)] using
      harg.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hr_small : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ l : Fin (k - 1), s l / (N : ℝ) ^ β < 1 / 2 := by
    rw [Filter.eventually_all]
    intro l
    have ht0 : Filter.Tendsto (fun N : ℕ ↦ s l / (N : ℝ) ^ β) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((_root_.tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop)
    exact ht0.eventually (Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      loSeq N ≤ boxCorr x k β s N ∧ boxCorr x k β s N ≤ hiSeq N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hr_small] with N hN hsmall
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set p : ℝ := (N : ℝ) ^ (1 - β) with hp
    have hp_pos : 0 < p := Real.rpow_pos_of_pos hNpos _
    have hD_nonneg : 0 ≤ D N := NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg _ N
    have hden_eq : (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) = (N : ℝ) * p ^ (k - 1) := by
      have hexp : (k : ℝ) - ((k - 1 : ℕ) : ℝ) * β = 1 + ((k - 1 : ℕ) : ℝ) * (1 - β) := by
        rw [Nat.cast_sub hk, Nat.cast_one]
        ring
      rw [hexp, Real.rpow_add hNpos, Real.rpow_one, mul_comm ((k - 1 : ℕ) : ℝ),
        Real.rpow_mul hNpos.le, Real.rpow_natCast]
    have hden_pos : 0 < (N : ℝ) * p ^ (k - 1) := mul_pos hNpos (pow_pos hp_pos _)
    have hball_bounds : ∀ i ∈ Finset.Icc 1 N, ∀ l : Fin (k - 1),
        let c : ℕ :=
          ((Finset.Icc 1 N).filter fun j ↦
            Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card
        2 * s l * p - err N * p ≤ (c : ℝ) ∧ (c : ℝ) ≤ 2 * s l * p + err N * p := by
      intro i _ l
      have hr0 : 0 ≤ s l / (N : ℝ) ^ β := div_nonneg (hs l).le (Real.rpow_nonneg hNpos.le _)
      have hcnt := abs_card_filter_distInt_sub_le_seqExtremeDiscrepancy hx hN (hx i) hr0 (hsmall l)
      have hlen : (N : ℝ) * (2 * (s l / (N : ℝ) ^ β)) = 2 * s l * p := by
        have hdiv : (N : ℝ) / (N : ℝ) ^ β = p := by
          rw [hp, Real.rpow_sub hNpos, Real.rpow_one]
        calc (N : ℝ) * (2 * (s l / (N : ℝ) ^ β))
            = 2 * s l * ((N : ℝ) / (N : ℝ) ^ β) := by ring
          _ = 2 * s l * p := by rw [hdiv]
      have herr_bound : 4 * (N : ℝ) * D N ≤ err N * p := by
        have hN_fac : (N : ℝ) = (N : ℝ) ^ β * p := by
          rw [hp, ← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
        have hrpow_le : (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 - ε) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hβ1
        calc 4 * (N : ℝ) * D N
            = (4 * (N : ℝ) ^ β * D N) * p := by nth_rw 1 [hN_fac]; ring
          _ ≤ (4 * (N : ℝ) ^ (1 - ε) * D N) * p := by
              gcongr
          _ = err N * p := by simp [err, mul_assoc]
      rw [hlen, abs_le] at hcnt
      exact ⟨by linarith, by linarith⟩
    have hsum_card : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    constructor
    · have hlow := sum_prod_max_sub_le_boxCorr_mul_rpow x hk β s N
      rw [hden_eq] at hlow
      have hterm_le : ∀ i ∈ Finset.Icc 1 N,
          loSeq N * p ^ (k - 1) ≤
            ∏ l : Fin (k - 1),
              max (((((Finset.Icc 1 N).filter fun j ↦
                Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℤ) -
                  (l.val + 1 : ℤ) : ℤ) : ℝ) 0 := by
        intro i hi
        have hprod_p : p ^ (k - 1) = ∏ _ : Fin (k - 1), p := by
          simp
        dsimp only [loSeq]
        rw [hprod_p, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (le_max_right _ _) hp_pos.le) ?_
        intro l _
        have hbb := (hball_bounds i hi l).1
        have hl_le : ((l.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (by omega : l.val + 1 ≤ k)
        have hoff_eq : off N * p = (k : ℝ) := by
          dsimp only [off]
          rw [hp]
          have hne : (N : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
          field_simp [hne]
        have hmax_mul : max (2 * s l - err N - off N) 0 * p =
            max ((2 * s l - err N - off N) * p) 0 := by
          rw [max_mul_of_nonneg _ _ hp_pos.le, zero_mul]
        rw [hmax_mul]
        refine max_le_max ?_ le_rfl
        have hcast_eq :
            (((((Finset.Icc 1 N).filter fun j ↦
              Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℤ) -
                (l.val + 1 : ℤ) : ℤ) : ℝ) =
            ((((Finset.Icc 1 N).filter fun j ↦
              Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℝ)) -
              ((l.val + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast_eq]
        linarith [hoff_eq]
      have hsum_low : (N : ℝ) * (loSeq N * p ^ (k - 1)) ≤
          boxCorr x k β s N * ((N : ℝ) * p ^ (k - 1)) := by
        calc (N : ℝ) * (loSeq N * p ^ (k - 1))
            = ∑ _i ∈ Finset.Icc 1 N, (loSeq N * p ^ (k - 1)) := by
              rw [Finset.sum_const, hsum_card, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.Icc 1 N, ∏ l : Fin (k - 1),
                max (((((Finset.Icc 1 N).filter fun j ↦
                  Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℤ) -
                    (l.val + 1 : ℤ) : ℤ) : ℝ) 0 :=
              Finset.sum_le_sum hterm_le
          _ ≤ boxCorr x k β s N * ((N : ℝ) * p ^ (k - 1)) := hlow
      have hdiv : loSeq N * ((N : ℝ) * p ^ (k - 1)) / ((N : ℝ) * p ^ (k - 1)) ≤
          boxCorr x k β s N * ((N : ℝ) * p ^ (k - 1)) / ((N : ℝ) * p ^ (k - 1)) := by
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        linarith [hsum_low]
      rwa [mul_div_cancel_right₀ _ hden_pos.ne', mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
    · have hup := boxCorr_mul_rpow_le_sum_prod_card x hk β s N
      rw [hden_eq] at hup
      have hterm_le : ∀ i ∈ Finset.Icc 1 N,
          (∏ l : Fin (k - 1),
            (((Finset.Icc 1 N).filter fun j ↦
              Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℝ)) ≤
            hiSeq N * p ^ (k - 1) := by
        intro i hi
        have hprod_p : p ^ (k - 1) = ∏ _ : Fin (k - 1), p := by
          simp
        dsimp only [hiSeq]
        rw [hprod_p, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) ?_
        intro l _
        have hbb := (hball_bounds i hi l).2
        linarith
      have hsum_up : boxCorr x k β s N * ((N : ℝ) * p ^ (k - 1)) ≤
          (N : ℝ) * (hiSeq N * p ^ (k - 1)) := by
        calc boxCorr x k β s N * ((N : ℝ) * p ^ (k - 1))
            ≤ ∑ i ∈ Finset.Icc 1 N, ∏ l : Fin (k - 1),
                (((Finset.Icc 1 N).filter fun j ↦
                  Real.distInt (x i - x j) ≤ s l / (N : ℝ) ^ β).card : ℝ) := hup
          _ ≤ ∑ _i ∈ Finset.Icc 1 N, (hiSeq N * p ^ (k - 1)) := Finset.sum_le_sum hterm_le
          _ = (N : ℝ) * (hiSeq N * p ^ (k - 1)) := by
              rw [Finset.sum_const, hsum_card, nsmul_eq_mul]
      have hdiv : boxCorr x k β s N * ((N : ℝ) * p ^ (k - 1)) / ((N : ℝ) * p ^ (k - 1)) ≤
          hiSeq N * ((N : ℝ) * p ^ (k - 1)) / ((N : ℝ) * p ^ (k - 1)) := by
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        linarith [hsum_up]
      rwa [mul_div_cancel_right₀ _ hden_pos.ne', mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Discrepancy criterion for `(k, β)`-Poissonian box correlations (`2 ≤ k`): if `x` takes values
in `[0, 1]` and `N^{1 - ε} D_N(x) → 0` for some `ε > 0`, then `x` has `(k, β)`-Poissonian box
correlations for all `0 < β ≤ 1 - ε` (noting `0 < β ≤ 1 - ε` automatically implies `ε < 1`). -/
theorem hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 < ε)
    (hdisc : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) *
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N)
      Filter.atTop (nhds 0))
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 - ε) :
    HasPoissonianBoxCorr x k β :=
  hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy_of_one_le hx hε0 hdisc
    (by omega) hβ0 hβ1

/-- Helper showing that `D_N(x) ≤ C * log N / N` eventually implies `N^{1 - ε} D_N(x) → 0` for
every `ε > 0`. -/
theorem tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div
    {x : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) {C : ℝ}
    (hbound : ∀ᶠ N in Filter.atTop,
      NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N ≤
        C * Real.log (N : ℝ) / (N : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) *
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N)
      Filter.atTop (nhds 0) := by
  let D : ℕ → ℝ :=
    fun N ↦ NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N
  have hlog : Filter.Tendsto (fun N : ℕ ↦ C * (Real.log (N : ℝ) / (N : ℝ) ^ ε))
      Filter.atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using h0.const_mul C
  refine squeeze_zero' ?_ ?_ hlog
  · exact Filter.Eventually.of_forall fun N ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg _ N)
  · filter_upwards [Filter.eventually_ge_atTop 1, hbound] with N hN1 hDN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hrpow_pos : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hNpos _
    have hrpow : (N : ℝ) ^ (1 - ε) / (N : ℝ) = ((N : ℝ) ^ ε)⁻¹ := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
      field_simp [hNpos.ne', hrpow_pos.ne']
    calc (N : ℝ) ^ (1 - ε) * D N
        ≤ (N : ℝ) ^ (1 - ε) * (C * Real.log (N : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hDN (Real.rpow_nonneg hNpos.le _)
      _ = C * (Real.log (N : ℝ) * ((N : ℝ) ^ (1 - ε) / (N : ℝ))) := by ring
      _ = C * (Real.log (N : ℝ) / (N : ℝ) ^ ε) := by rw [hrpow, div_eq_mul_inv]

/-- Direct corollary for low-discrepancy sequences: if `x` takes values in `[0, 1]` and
`D_N(x) ≤ C * log N / N` eventually, then `x` has `(k, β)`-Poissonian box correlations for all
`k ≥ 2` and `0 < β < 1`. -/
theorem hasPoissonianBoxCorr_of_seqExtremeDiscrepancy_log_div
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1) {C : ℝ}
    (hbound : ∀ᶠ N in Filter.atTop,
      NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N ≤
        C * Real.log (N : ℝ) / (N : ℝ))
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasPoissonianBoxCorr x k β :=
  hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy hx
    (ε := (1 - β) / 2) (by linarith)
    (tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div (by linarith) hbound)
    hk hβ0 (by linarith)

/-- Concrete counterexample to the finite-$N$ equality on line 431 of `main.tex`: for the dyadic
van der Corput sequence `x = NumberTheory.Discrepancy.radicalInverse 2` (which lies in `[0, 1)`
and satisfies $D_N(x) = o(N^{-(1-\varepsilon)})$ for every $\varepsilon \in (0, 1)$), at
$k = 2$, $\beta = 1/2$, $s_0 = 1/8 > 0$, and $N = 2$, `boxCorr x 2 (1 / 2) (fun _ ↦ 1 / 8) 2 = 0`
whereas the normalized sum of `boxCenterCount` is strictly positive due to the diagonal terms
$i_1 = i$. -/
theorem errata_sum_boxCenterCount_ne_boxCorr_counterexample :
    let x : ℕ → ℝ := NumberTheory.Discrepancy.radicalInverse 2
    (∀ n, x n ∈ Set.Ico (0 : ℝ) 1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) *
          NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ x n) N)
        Filter.atTop (nhds 0)) ∧
    boxCorr x 2 (1 / 2 : ℝ) (fun _ ↦ 1 / 8) 2 ≠
      (∑ i ∈ Finset.Icc 1 2, (boxCenterCount x (1 / 2 : ℝ) 2 (x i) (fun _ ↦ 1 / 8) 2 : ℝ)) /
        (2 : ℝ) ^ ((2 : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
  dsimp only
  let x : ℕ → ℝ := NumberTheory.Discrepancy.radicalInverse 2
  refine ⟨fun n ↦ NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 n, ?_, ?_⟩
  · intro ε hε _
    obtain ⟨C, _, hC⟩ := NumberTheory.Discrepancy.exists_seqExtremeDiscrepancy_haltonSeq_le 1
    have hhalton : NumberTheory.Discrepancy.haltonSeq 1 = fun n (_ : Fin 1) ↦ x n := by
      ext n i
      have hi : i.val = 0 := by omega
      rw [NumberTheory.Discrepancy.haltonSeq_apply, hi, Nat.nth_prime_zero_eq_two]
    refine tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div (C := C) hε ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    simpa [hhalton, pow_one] using hC N hN
  · have hx1 : NumberTheory.Discrepancy.radicalInverse 2 1 = 1 / 2 := by
      rw [NumberTheory.Discrepancy.radicalInverse_rec one_lt_two 1,
        show 1 % 2 = 1 from rfl, show 1 / 2 = 0 from rfl,
        NumberTheory.Discrepancy.radicalInverse_zero]
      norm_num
    have hx2 : NumberTheory.Discrepancy.radicalInverse 2 2 = 1 / 4 := by
      rw [NumberTheory.Discrepancy.radicalInverse_rec one_lt_two 2,
        show 2 % 2 = 0 from rfl, show 2 / 2 = 1 from rfl, hx1]
      norm_num
    have hdist12 : Real.distInt (x 1 - x 2) = 1 / 4 := by
      dsimp only [x]
      rw [hx1, hx2, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
        Real.distInt_eq_min_fract, Int.fract_eq_self.mpr (by norm_num)]
      norm_num
    have hdist21 : Real.distInt (x 2 - x 1) = 1 / 4 := by
      rw [show x 2 - x 1 = -(x 1 - x 2) by ring, Real.distInt_neg, hdist12]
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hrad_lt : (1 / 8 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) < 1 / 4 := by
      have hle : (1 / 8 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 8 :=
        div_le_self (by norm_num) hpow_ge
      linarith
    have hbox0 : boxCorr x 2 (1 / 2 : ℝ) (fun _ ↦ 1 / 8) 2 = 0 := by
      rw [boxCorr_of_pos x (by omega : 1 ≤ 2), div_eq_zero_iff]
      left
      rw [Nat.cast_eq_zero, Finset.card_eq_zero,
        @Finset.filter_eq_empty_iff (Fin 2 → ℕ) _ (fun _ ↦ Classical.propDecidable _)]
      intro t ht hcond
      rw [mem_distinctTupleFinset] at ht
      have ht0 := ht.1 0
      have ht1 := ht.1 1
      have hne : t 0 ≠ t 1 := fun h ↦ Fin.zero_ne_one (ht.2 h)
      have hc0 := hcond ⟨0, by omega⟩
      have hcases : (t 0 = 1 ∧ t 1 = 2) ∨ (t 0 = 2 ∧ t 1 = 1) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · change Real.distInt (x (t 0) - x (t 1)) ≤ _ at hc0
        rw [h0, h1, hdist12] at hc0; linarith
      · change Real.distInt (x (t 0) - x (t 1)) ≤ _ at hc0
        rw [h0, h1, hdist21] at hc0; linarith
    have hc1 : 1 ≤ boxCenterCount x (1 / 2 : ℝ) 2 (x 1) (fun _ ↦ 1 / 8) 2 := by
      rw [boxCenterCount_def]
      refine Finset.one_le_card.mpr ⟨fun _ ↦ 1, ?_⟩
      rw [@Finset.mem_filter (Fin (2 - 1) → ℕ) _ (fun _ ↦ Classical.propDecidable _)]
      refine ⟨mem_distinctTupleFinset.mpr ⟨fun _ ↦ ⟨le_rfl, by omega⟩, fun r₁ r₂ _ ↦ ?_⟩,
        fun _ ↦ ?_⟩
      · ext; omega
      · rw [sub_self, Real.distInt_zero]; positivity
    have hsum_pos :
        0 < (∑ i ∈ Finset.Icc 1 2,
          (boxCenterCount x (1 / 2 : ℝ) 2 (x i) (fun _ ↦ 1 / 8) 2 : ℝ)) /
          (2 : ℝ) ^ ((2 : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
      refine div_pos ?_ (Real.rpow_pos_of_pos (by norm_num) _)
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 2 := by simp
      have hle_sum : (boxCenterCount x (1 / 2 : ℝ) 2 (x 1) (fun _ ↦ 1 / 8) 2 : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 2,
            (boxCenterCount x (1 / 2 : ℝ) 2 (x i) (fun _ ↦ 1 / 8) 2 : ℝ) :=
        Finset.single_le_sum
          (f := fun i ↦ (boxCenterCount x (1 / 2 : ℝ) 2 (x i) (fun _ ↦ 1 / 8) 2 : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) h1mem
      have h1le : (1 : ℝ) ≤ (boxCenterCount x (1 / 2 : ℝ) 2 (x 1) (fun _ ↦ 1 / 8) 2 : ℝ) := by
        exact_mod_cast hc1
      linarith
    rw [hbox0]
    exact hsum_pos.ne

end Papers.arxiv_2312_11105
