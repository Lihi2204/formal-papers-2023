module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Sarkar, Megha Pandey, Tanmoy Som,
   B. S. Choudhury, "Generalized Hausdorff metric on $S_{b}$-metric space and some fixed point
   results", arXiv:2303.02619, https://arxiv.org/abs/2303.02619. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02619.FixedPoint

import Mathlib.Tactic

/-!
# Worked Examples, Discrepancy Counterexamples, and Repaired Contractions

This module formalizes Examples 3.2 and 3.4 of Section 3 (`Main Results`) of
Jayanta Sarkar, Megha Pandey, Tanmoy Som, and B. S. Choudhury, *Generalized Hausdorff metric on
$S_{b}$-metric space and some fixed point results* (`arXiv:2303.02619` / `arXiv:2303.02619v1`).

## Main declarations

- `Papers.arxiv_2303_02619.IccClosedBounded`,
  `Papers.arxiv_2303_02619.hausdorffSbDist_Icc_Icc`: closed-bounded intervals $[a, b]$ in
  $(\mathbb{R}, \mathrm{realLinearSbMetric}\ s)$ and the exact Hausdorff $S_b$-distance formula
  $H_b([a, b], [a, b], [c, d]) = 2 s \max(\lvert a - c \rvert, \lvert b - d \rvert)$.
- `Papers.arxiv_2303_02619.example3_2_map`,
  `Papers.arxiv_2303_02619.example3_2_not_contraction_at_zero`,
  `Papers.arxiv_2303_02619.example3_2_not_continuous_at_zero`,
  `Papers.arxiv_2303_02619.example3_2_fixedPoints`,
  `Papers.arxiv_2303_02619.example3_2_repaired`,
  `Papers.arxiv_2303_02619.example3_2_repaired_contraction`,
  `Papers.arxiv_2303_02619.example3_2_repaired_fixedPoints`: Example 3.2 (lines 395–403),
  including the disproof across $h = 0$, the exact fixed-point set $[0, 24s / (24s - 3)]$, and
  the repaired map on $[0, \infty)$.
- `Papers.arxiv_2303_02619.example3_4_map`,
  `Papers.arxiv_2303_02619.example3_4_not_kikkawa_suzuki_at_zero`,
  `Papers.arxiv_2303_02619.example3_4_fixedPoints`,
  `Papers.arxiv_2303_02619.example3_4_upper_endpoint_ne_of_one_lt`,
  `Papers.arxiv_2303_02619.example3_4_repaired`,
  `Papers.arxiv_2303_02619.example3_4_repaired_contraction`,
  `Papers.arxiv_2303_02619.example3_4_repaired_fixedPoints`: Example 3.4 (lines 486–493),
  including the disproof across $h = 0$, the exact fixed-point set
  $[0, (96s - 3) / (48s - 3)]$, and the repaired map on $[0, \infty)$.

## Source correspondence

- `Sb_metric_space.tex` (`arXiv:2303.02619v1`), Section 3:
  - Example 3.2 (lines 395–403): `example3_2_map`, `example3_2_not_contraction_at_zero`,
    `example3_2_not_continuous_at_zero`, `example3_2_fixedPoints`, `example3_2_repaired`,
    `example3_2_repaired_contraction`, `example3_2_repaired_fixedPoints`.
  - Example 3.4 (lines 486–493): `example3_4_map`,
    `example3_4_not_kikkawa_suzuki_at_zero`, `example3_4_fixedPoints`,
    `example3_4_upper_endpoint_ne_of_one_lt`, `example3_4_repaired`,
    `example3_4_repaired_contraction`, `example3_4_repaired_fixedPoints`.
-/

public section

namespace Papers.arxiv_2303_02619

open PaperLib

/-! ### Closed-Bounded Intervals and Hausdorff $S_b$-Distance on $\mathbb{R}$ -/

section IntervalHausdorff

/-- Every nonempty compact interval $[a, b]$ ($a \le b$) belongs to $\mathcal{CB}(\mathbb{R})$
with respect to `realLinearSbMetric s` for any $s \ge 1$. -/
theorem Icc_isClosedBoundedSet {s : ℝ} (hs : 1 ≤ s) {a b : ℝ} (hab : a ≤ b) :
    SbMetric.IsClosedBoundedSet (realLinearSbMetric s) (Set.Icc a b) := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hs0 : 0 ≤ s := hspos.le
  refine ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, ?_, ?_⟩
  · intro x ⟨seq, hmem, hconv⟩
    rw [SbMetric.convergesTo_iff] at hconv
    have hdist : Filter.Tendsto (fun n : ℕ ↦ dist (seq n) x) Filter.atTop (nhds 0) := by
      have hdiv := hconv.div_const (2 * s)
      rw [zero_div] at hdiv
      have heq : (fun n : ℕ ↦ realLinearSbMetric s (seq n) (seq n) x / (2 * s)) =
          fun n : ℕ ↦ dist (seq n) x := by
        ext n
        rw [realLinearSbMetric_diag, Real.dist_eq]
        field_simp [hspos.ne']
      rwa [heq] at hdiv
    exact isClosed_Icc.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.mpr hdist)
      (Filter.Eventually.of_forall hmem)
  · refine ⟨2 * s * (b - a), ?_⟩
    rintro _ ⟨h, hh, u, hu, v, hv, rfl⟩
    rw [realLinearSbMetric_apply]
    have hhv : |h - v| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [hh.2, hv.1], by linarith [hh.1, hv.2]⟩
    have huv : |u - v| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
    nlinarith

/-- The interval $[a, b]$ ($a \le b$) bundled as an element of
`ClosedBoundedSubsets (realLinearSbMetric s)`. -/
@[expose] def IccClosedBounded {s : ℝ} (hs : 1 ≤ s) (a b : ℝ) (hab : a ≤ b) :
    ClosedBoundedSubsets (realLinearSbMetric s) :=
  ⟨Set.Icc a b, Icc_isClosedBoundedSet hs hab⟩

/-- Carrier set of `IccClosedBounded`. -/
@[simp]
lemma coe_IccClosedBounded {s : ℝ} (hs : 1 ≤ s) (a b : ℝ) (hab : a ≤ b) :
    ((IccClosedBounded hs a b hab : ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) =
      Set.Icc a b := rfl

private lemma ptSetDist_Icc_le_of_mem {s : ℝ} (hs : 1 ≤ s) {a b c d p : ℝ}
    (hp : p ∈ Set.Icc a b) (hcd : c ≤ d) :
    ptSetDist (realLinearSbMetric s) p (Set.Icc c d) ≤ 2 * s * max |a - c| |b - d| := by
  have hS := example1_i_isSymmetricSbMetric hs
  have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
  let q : ℝ := max c (min d p)
  have hq : q ∈ Set.Icc c d := ⟨le_max_left c _, max_le hcd (min_le_left d p)⟩
  have hpq : |p - q| ≤ max |a - c| |b - d| := by
    rcases le_total p c with hpc | hcp
    · have hq_eq : q = c := by
        dsimp only [q]
        rw [min_eq_right (hpc.trans hcd), max_eq_left hpc]
      rw [hq_eq, abs_of_nonpos (sub_nonpos.mpr hpc), neg_sub]
      have h1 : c - p ≤ |a - c| := by
        have h2 : c - a ≤ |a - c| := by
          rw [abs_sub_comm]
          exact le_abs_self (c - a)
        linarith [hp.1]
      exact h1.trans (le_max_left _ _)
    · rcases le_total p d with hpd | hdp
      · have hq_eq : q = p := by
          dsimp only [q]
          rw [min_eq_right hpd, max_eq_right hcp]
        rw [hq_eq, sub_self, abs_zero]
        exact le_trans (abs_nonneg _) (le_max_left _ _)
      · have hq_eq : q = d := by
          dsimp only [q]
          rw [min_eq_left hdp, max_eq_right hcd]
        rw [hq_eq, abs_of_nonneg (sub_nonneg.mpr hdp)]
        have h1 : p - d ≤ |b - d| := by
          have h2 : b - d ≤ |b - d| := le_abs_self (b - d)
          linarith [hp.2]
        exact h1.trans (le_max_right _ _)
  have hpt : ptSetDist (realLinearSbMetric s) p (Set.Icc c d) ≤
      realLinearSbMetric s p p q :=
    hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric p hq
  rw [realLinearSbMetric_diag] at hpt
  nlinarith

private lemma le_ptSetDist_Icc_of_le_left {s : ℝ} (hs : 1 ≤ s) {c d p : ℝ}
    (hcd : c ≤ d) (_hpc : p ≤ c) :
    2 * s * (c - p) ≤ ptSetDist (realLinearSbMetric s) p (Set.Icc c d) := by
  have hS := example1_i_isSymmetricSbMetric hs
  have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
  rw [ptSetDist_eq, SbMetric.ptSetDist_eq_bMetric (realLinearSbMetric s) p (Set.Icc c d),
    (hS.isSbMetric.isBMetric_two_mul hS.isSymmetric).le_ptSetDist_iff
      ⟨c, Set.left_mem_Icc.mpr hcd⟩]
  intro r hr
  rw [SbMetric.inducedBMetric_apply, realLinearSbMetric_diag]
  have hpr : c - p ≤ |p - r| := by
    have h1 : c - p ≤ r - p := by linarith [hr.1]
    have h2 : r - p ≤ |p - r| := by
      rw [abs_sub_comm]
      exact le_abs_self (r - p)
    linarith
  nlinarith

private lemma le_ptSetDist_Icc_of_ge_right {s : ℝ} (hs : 1 ≤ s) {c d p : ℝ}
    (hcd : c ≤ d) (_hdp : d ≤ p) :
    2 * s * (p - d) ≤ ptSetDist (realLinearSbMetric s) p (Set.Icc c d) := by
  have hS := example1_i_isSymmetricSbMetric hs
  have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
  rw [ptSetDist_eq, SbMetric.ptSetDist_eq_bMetric (realLinearSbMetric s) p (Set.Icc c d),
    (hS.isSbMetric.isBMetric_two_mul hS.isSymmetric).le_ptSetDist_iff
      ⟨c, Set.left_mem_Icc.mpr hcd⟩]
  intro r hr
  rw [SbMetric.inducedBMetric_apply, realLinearSbMetric_diag]
  have hpr : p - d ≤ |p - r| := by
    have h1 : p - d ≤ p - r := by linarith [hr.2]
    have h2 : p - r ≤ |p - r| := le_abs_self (p - r)
    linarith
  nlinarith

/-- Exact Hausdorff $S_b$-distance between two nonempty compact intervals $[a, b]$ and $[c, d]$
under `realLinearSbMetric s`: $H_b([a, b], [a, b], [c, d]) = 2 s \max(\lvert a - c \rvert,
\lvert b - d \rvert)$. -/
theorem hausdorffSbDist_Icc_Icc {s : ℝ} (hs : 1 ≤ s) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    hausdorffSbDist (realLinearSbMetric s) (Set.Icc a b) (Set.Icc a b) (Set.Icc c d) =
      2 * s * max |a - c| |b - d| := by
  have hS := example1_i_isSymmetricSbMetric hs
  have hP := Icc_isClosedBoundedSet hs hab
  have hR := Icc_isClosedBoundedSet hs hcd
  refine le_antisymm ?_ ?_
  · rw [hausdorffSbDist_eq, hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric hP hP hR]
    have hcomm : max |c - a| |d - b| = max |a - c| |b - d| := by
      rw [abs_sub_comm c a, abs_sub_comm d b]
    have hself_le : ∀ p ∈ Set.Icc a b,
        SbMetric.ptSetDist (realLinearSbMetric s) p (Set.Icc a b) ≤
          2 * s * max |a - c| |b - d| := by
      intro p hp
      have h0 : 0 ≤ SbMetric.ptSetDist (realLinearSbMetric s) p (Set.Icc a b) :=
        hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric p hP.nonempty
      have hle0 : SbMetric.ptSetDist (realLinearSbMetric s) p (Set.Icc a b) ≤ 0 :=
        (hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric p hp).trans_eq (hS.isSbMetric.self p)
      have hrhs : 0 ≤ 2 * s * max |a - c| |b - d| :=
        mul_nonneg (mul_nonneg (by norm_num) hS.isSbMetric.b_nonneg)
          (le_trans (abs_nonneg _) (le_max_left _ _))
      exact (le_antisymm hle0 h0).le.trans hrhs
    refine ⟨fun p hp ↦ ptSetDist_Icc_le_of_mem hs hp hcd,
      hself_le,
      fun r hr ↦ by simpa [hcomm] using ptSetDist_Icc_le_of_mem hs hr hab,
      fun r hr ↦ by simpa [hcomm] using ptSetDist_Icc_le_of_mem hs hr hab,
      hself_le,
      fun p hp ↦ ptSetDist_Icc_le_of_mem hs hp hcd⟩
  · have hle_self := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric hP hP hR).mp le_rfl
    have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
    have hac : 2 * s * |a - c| ≤
        hausdorffSbDist (realLinearSbMetric s) (Set.Icc a b) (Set.Icc a b) (Set.Icc c d) := by
      rcases le_total a c with hac' | hca'
      · rw [abs_of_nonpos (sub_nonpos.mpr hac'), neg_sub]
        exact (le_ptSetDist_Icc_of_le_left hs hcd hac').trans
          (hle_self.1 a (Set.left_mem_Icc.mpr hab))
      · rw [abs_of_nonneg (sub_nonneg.mpr hca')]
        exact (le_ptSetDist_Icc_of_le_left hs hab hca').trans
          (hle_self.2.2.1 c (Set.left_mem_Icc.mpr hcd))
    have hbd : 2 * s * |b - d| ≤
        hausdorffSbDist (realLinearSbMetric s) (Set.Icc a b) (Set.Icc a b) (Set.Icc c d) := by
      rcases le_total b d with hbd' | hdb'
      · rw [abs_of_nonpos (sub_nonpos.mpr hbd'), neg_sub]
        exact (le_ptSetDist_Icc_of_ge_right hs hab hbd').trans
          (hle_self.2.2.1 d (Set.right_mem_Icc.mpr hcd))
      · rw [abs_of_nonneg (sub_nonneg.mpr hdb')]
        exact (le_ptSetDist_Icc_of_ge_right hs hcd hdb').trans
          (hle_self.1 b (Set.right_mem_Icc.mpr hab))
    rcases le_total |a - c| |b - d| with hmax | hmax
    · rw [max_eq_right hmax]
      exact hbd
    · rw [max_eq_left hmax]
      exact hac

end IntervalHausdorff

/-! ### Example 3.2 (Lines 395–403): Counterexample Across $0$, Fixed Points, and Repair -/

section Example3_2

private lemma example3_2_interval_le {s h : ℝ} (hs : 1 ≤ s) (hh : 0 ≤ h) :
    h / (24 * s) ≤ 3 * h / (24 * s) + 1 := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hdiv : h / (24 * s) ≤ 3 * h / (24 * s) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The multi-valued map $\mathfrak{T} : \mathbb{R} \to \mathcal{CB}(\mathbb{R})$ of Example 3.2
(lines 396–399): $\mathfrak{T} h = [\frac{h}{24s}, \frac{3h}{24s} + 1]$ for $h \ge 0$, and
$\mathfrak{T} h = \{0\}$ for $h < 0$. -/
noncomputable def example3_2_map {s : ℝ} (hs : 1 ≤ s) (h : ℝ) :
    ClosedBoundedSubsets (realLinearSbMetric s) :=
  if hh : 0 ≤ h then
    IccClosedBounded hs (h / (24 * s)) (3 * h / (24 * s) + 1) (example3_2_interval_le hs hh)
  else
    SbMetric.ClosedBoundedSubsets.singleton
      (example1_i_isSymmetricSbMetric hs).isSbMetric
      (example1_i_isSymmetricSbMetric hs).isSymmetric 0

/-- Erratum counterexample for Example 3.2 (`Sb_metric_space.tex`, lines 400–402): at
$(h, u) = (0, -1)$, $H_b(\mathfrak{T}(0), \mathfrak{T}(0), \mathfrak{T}(-1)) = 2 s \ge 2 >
\frac{1}{2} = \frac{1}{4s} S_b(0, 0, -1)$ for every $s \ge 1$. -/
theorem example3_2_not_contraction_at_zero {s : ℝ} (hs : 1 ≤ s) :
    ¬ (∀ h u : ℝ,
      hausdorffSbDist (realLinearSbMetric s) (example3_2_map hs h) (example3_2_map hs h)
        (example3_2_map hs u) ≤ 1 / (4 * s) * realLinearSbMetric s h h u) := by
  intro hall
  have h01 := hall 0 (-1)
  have hT0 : ((example3_2_map hs 0 : ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) =
      Set.Icc 0 1 := by
    rw [example3_2_map]
    split_ifs with h0
    · rw [coe_IccClosedBounded]
      norm_num
    · exact absurd le_rfl h0
  have hTm1 : ((example3_2_map hs (-1) : ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) =
      Set.Icc 0 0 := by
    rw [example3_2_map]
    split_ifs with h0
    · norm_num at h0
    · rw [SbMetric.ClosedBoundedSubsets.coe_singleton, Set.Icc_self]
  rw [hT0, hTm1, hausdorffSbDist_Icc_Icc hs (by norm_num) (by norm_num), realLinearSbMetric_diag]
    at h01
  have hlhs : 2 * s * max |(0 : ℝ) - 0| |(1 : ℝ) - 0| = 2 * s := by norm_num
  rw [hlhs] at h01
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hmul : 2 * s * (4 * s) ≤ (1 / (4 * s) * (2 * s * |(0 : ℝ) - (-1)|)) * (4 * s) :=
    mul_le_mul_of_nonneg_right h01 (by positivity)
  have hrhs : (1 / (4 * s) * (2 * s * |(0 : ℝ) - (-1)|)) * (4 * s) = 2 * s := by
    norm_num
    field_simp [hspos.ne']
  rw [hrhs] at hmul
  nlinarith

/-- Erratum counterexample for Example 3.2 (`Sb_metric_space.tex`, line 402): $\mathfrak{T}$ is
discontinuous at $h = 0$ along $h_n = -1 / (n + 1) \to 0$. -/
theorem example3_2_not_continuous_at_zero {s : ℝ} (hs : 1 ≤ s) :
    ¬ ConvergesTo
        (fun P Q R : ClosedBoundedSubsets (realLinearSbMetric s) ↦
          hausdorffSbDist (realLinearSbMetric s) P Q R)
        (fun n : ℕ ↦ example3_2_map hs (-1 / ((n : ℝ) + 1))) (example3_2_map hs 0) := by
  intro hconv
  have hS := remark2_2_four_mul (example1_i_isSymmetricSbMetric hs)
  rw [convergesTo_iff, hS.isSbMetric.convergesTo_iff_eps] at hconv
  rcases hconv 1 zero_lt_one with ⟨N, hN⟩
  have h0 := hN N le_rfl
  have hTn : ((example3_2_map hs (-1 / ((N : ℝ) + 1)) :
      ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) = Set.Icc 0 0 := by
    have hneg : ¬ (0 ≤ -1 / ((N : ℝ) + 1)) := by
      push Not
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    rw [example3_2_map]
    split_ifs
    rw [SbMetric.ClosedBoundedSubsets.coe_singleton, Set.Icc_self]
  have hT0 : ((example3_2_map hs 0 : ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) =
      Set.Icc 0 1 := by
    rw [example3_2_map]
    split_ifs with h0'
    · rw [coe_IccClosedBounded]
      norm_num
    · exact absurd le_rfl h0'
  rw [hTn, hT0, hausdorffSbDist_Icc_Icc hs (by norm_num) (by norm_num)] at h0
  norm_num at h0
  linarith

/-- Exact fixed-point set of `example3_2_map`:
$\{h \in \mathbb{R} : h \in \mathfrak{T} h\} = [0, \frac{24 s}{24 s - 3}]$. -/
theorem example3_2_fixedPoints {s : ℝ} (hs : 1 ≤ s) :
    {h : ℝ | h ∈ example3_2_map hs h} = Set.Icc 0 (24 * s / (24 * s - 3)) := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hden : 0 < 24 * s - 3 := by linarith
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  by_cases hh : 0 ≤ h
  · rw [← SetLike.mem_coe, example3_2_map]
    split_ifs
    rw [coe_IccClosedBounded, Set.mem_Icc]
    refine ⟨fun ⟨_, hhi⟩ ↦ ⟨hh, ?_⟩, fun ⟨_, hhi⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ hden]
      have hmul : h * (24 * s) ≤ (3 * h / (24 * s) + 1) * (24 * s) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      have hrew : (3 * h / (24 * s) + 1) * (24 * s) = 3 * h + 24 * s := by
        field_simp [hspos.ne']
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have hmul : h * (24 * s - 3) ≤ 24 * s := (le_div_iff₀ hden).mp hhi
      have hdiv : (3 * h + 24 * s) / (24 * s) = 3 * h / (24 * s) + 1 := by
        field_simp [hspos.ne']
      rw [← hdiv, le_div_iff₀ (by positivity)]
      linarith
  · push Not at hh
    have hnot : ¬ (0 ≤ h) := not_le.mpr hh
    rw [← SetLike.mem_coe, example3_2_map]
    split_ifs
    rw [SbMetric.ClosedBoundedSubsets.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact absurd hh (lt_irrefl 0)
    · rintro ⟨hh0, _⟩
      exact absurd hh0 hnot

/-- Repaired multi-valued map for Example 3.2 restricted to $[0, \infty)$:
$\mathfrak{T}_{\mathrm{rep}}(h) = [\frac{h}{24s}, \frac{3h}{24s} + 1]$ for $h \ge 0$. -/
noncomputable def example3_2_repaired {s : ℝ} (hs : 1 ≤ s) (h : Set.Ici (0 : ℝ)) :
    ClosedBoundedSubsets (realLinearSbMetric s) :=
  IccClosedBounded hs ((h : ℝ) / (24 * s)) (3 * (h : ℝ) / (24 * s) + 1)
    (example3_2_interval_le hs h.2)

/-- The repaired map `example3_2_repaired` satisfies the contraction inequality
$H_b(\mathfrak{T}_{\mathrm{rep}} h, \mathfrak{T}_{\mathrm{rep}} h, \mathfrak{T}_{\mathrm{rep}} u)
\le \frac{1}{4s} S_b(h, h, u)$ for all $h, u \in [0, \infty)$. -/
theorem example3_2_repaired_contraction {s : ℝ} (hs : 1 ≤ s) (h u : Set.Ici (0 : ℝ)) :
    hausdorffSbDist (realLinearSbMetric s)
      (example3_2_repaired hs h) (example3_2_repaired hs h) (example3_2_repaired hs u) ≤
        1 / (4 * s) * realLinearSbMetric s (h : ℝ) (h : ℝ) (u : ℝ) := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hs0 : 0 ≤ s := hspos.le
  rw [example3_2_repaired, example3_2_repaired, coe_IccClosedBounded, coe_IccClosedBounded,
    hausdorffSbDist_Icc_Icc hs (example3_2_interval_le hs h.2) (example3_2_interval_le hs u.2),
    realLinearSbMetric_diag]
  have habs1 : |(h : ℝ) / (24 * s) - (u : ℝ) / (24 * s)| = |(h : ℝ) - (u : ℝ)| / (24 * s) := by
    rw [← sub_div, abs_div, abs_of_pos (mul_pos (by norm_num) hspos)]
  have habs2 : |(3 * (h : ℝ) / (24 * s) + 1) - (3 * (u : ℝ) / (24 * s) + 1)| =
      3 * |(h : ℝ) - (u : ℝ)| / (24 * s) := by
    have hid : (3 * (h : ℝ) / (24 * s) + 1) - (3 * (u : ℝ) / (24 * s) + 1) =
        3 * ((h : ℝ) - (u : ℝ)) / (24 * s) := by ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos (mul_pos (by norm_num) hspos)]
  have hmax_le : |(h : ℝ) - (u : ℝ)| / (24 * s) ≤ 3 * |(h : ℝ) - (u : ℝ)| / (24 * s) :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg ((h : ℝ) - u)]) (by positivity)
  rw [habs1, habs2, max_eq_right hmax_le]
  have heq1 : 2 * s * (3 * |(h : ℝ) - (u : ℝ)| / (24 * s)) = |(h : ℝ) - (u : ℝ)| / 4 := by
    field_simp [hspos.ne']
    ring
  have heq2 : 1 / (4 * s) * (2 * s * |(h : ℝ) - (u : ℝ)|) = |(h : ℝ) - (u : ℝ)| / 2 := by
    field_simp [hspos.ne']
    ring
  rw [heq1, heq2]
  linarith [abs_nonneg ((h : ℝ) - u)]

/-- Exact fixed-point set of `example3_2_repaired` on $[0, \infty)$:
$[0, \frac{24 s}{24 s - 3}]$. -/
theorem example3_2_repaired_fixedPoints {s : ℝ} (hs : 1 ≤ s) :
    {h : Set.Ici (0 : ℝ) | (h : ℝ) ∈ example3_2_repaired hs h} =
      {h : Set.Ici (0 : ℝ) | (h : ℝ) ∈ Set.Icc 0 (24 * s / (24 * s - 3))} := by
  ext h
  have hfp := Set.ext_iff.mp (example3_2_fixedPoints hs) (h : ℝ)
  have heq : example3_2_map hs (h : ℝ) = example3_2_repaired hs h := by
    rw [example3_2_map]
    split_ifs with hh0
    · rfl
    · exact absurd h.2 hh0
  simpa [heq] using hfp

end Example3_2

/-! ### Example 3.4 (Lines 486–493): Counterexample, Endpoint, and Repair -/

section Example3_4

private lemma example3_4_interval_le {s h : ℝ} (hs : 1 ≤ s) (hh : 0 ≤ h) :
    (h - 1) / (48 * s) - 1 ≤ 3 * (h - 1) / (48 * s) + 2 := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hdiv : ((h - 1) / (48 * s) - 1) * (48 * s) ≤
      (3 * (h - 1) / (48 * s) + 2) * (48 * s) := by
    have hl : ((h - 1) / (48 * s) - 1) * (48 * s) = (h - 1) - 48 * s := by
      field_simp [hspos.ne']
    have hr : (3 * (h - 1) / (48 * s) + 2) * (48 * s) = 3 * (h - 1) + 96 * s := by
      field_simp [hspos.ne']
      ring
    rw [hl, hr]
    linarith
  exact le_of_mul_le_mul_right hdiv (by positivity)

/-- The multi-valued map $\mathfrak{T} : \mathbb{R} \to \mathcal{CB}(\mathbb{R})$ of Example 3.4
(lines 488–491):
$\mathfrak{T} h = [\frac{h - 1}{48s} - 1, \frac{3(h - 1)}{48s} + 2]$ for $h \ge 0$, and
$\mathfrak{T} h = \{0\}$ for $h < 0$. -/
noncomputable def example3_4_map {s : ℝ} (hs : 1 ≤ s) (h : ℝ) :
    ClosedBoundedSubsets (realLinearSbMetric s) :=
  if hh : 0 ≤ h then
    IccClosedBounded hs ((h - 1) / (48 * s) - 1) (3 * (h - 1) / (48 * s) + 2)
      (example3_4_interval_le hs hh)
  else
    SbMetric.ClosedBoundedSubsets.singleton
      (example1_i_isSymmetricSbMetric hs).isSbMetric
      (example1_i_isSymmetricSbMetric hs).isSymmetric 0

/-- Erratum counterexample for Example 3.4 (`Sb_metric_space.tex`, lines 492–493): at
$(h, u) = (0, -1)$, $0 \in \mathfrak{T}(0)$ implies $\eta(1/(8s)) D_b(0, \mathfrak{T}(0)) = 0 \le
S_b(0, 0, -1)$, whereas $H_b(\mathfrak{T}(0), \mathfrak{T}(0), \mathfrak{T}(-1)) = 4 s - \frac{1}{8}
> \frac{1}{4} = \frac{1}{8s} S_b(0, 0, -1)$ for every $s \ge 1$. -/
theorem example3_4_not_kikkawa_suzuki_at_zero {s : ℝ} (hs : 1 ≤ s) :
    ¬ (∀ h t : ℝ,
      suzukiEta s (1 / (8 * s)) * ptSetDist (realLinearSbMetric s) h (example3_4_map hs h) ≤
        realLinearSbMetric s h h t →
      hausdorffSbDist (realLinearSbMetric s) (example3_4_map hs h) (example3_4_map hs h)
        (example3_4_map hs t) ≤ 1 / (8 * s) * realLinearSbMetric s h h t) := by
  intro hall
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hS := example1_i_isSymmetricSbMetric hs
  have hT0 : ((example3_4_map hs 0 : ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) =
      Set.Icc ((0 - 1) / (48 * s) - 1) (3 * (0 - 1) / (48 * s) + 2) := by
    rw [example3_4_map]
    split_ifs with h0
    · rw [coe_IccClosedBounded]
    · exact absurd le_rfl h0
  have hTm1 : ((example3_4_map hs (-1) : ClosedBoundedSubsets (realLinearSbMetric s)) : Set ℝ) =
      Set.Icc 0 0 := by
    rw [example3_4_map]
    split_ifs with h0
    · norm_num at h0
    · rw [SbMetric.ClosedBoundedSubsets.coe_singleton, Set.Icc_self]
  have h0_mem : (0 : ℝ) ∈ example3_4_map hs 0 := by
    rw [← SetLike.mem_coe, hT0, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · have : (0 - 1) / (48 * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      linarith
    · have hdiv : -2 ≤ -3 / (48 * s) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
  have hpt0 : ptSetDist (realLinearSbMetric s) 0 (example3_4_map hs 0) = 0 :=
    ((example3_4_map hs 0).isClosedBoundedSet.mem_iff_ptSetDist_eq_zero
      hS.isSbMetric hS.isSymmetric).mp h0_mem
  have hant : suzukiEta s (1 / (8 * s)) *
      ptSetDist (realLinearSbMetric s) 0 (example3_4_map hs 0) ≤
        realLinearSbMetric s 0 0 (-1) := by
    rw [hpt0, mul_zero]
    exact hS.isSbMetric.nonneg 0 0 (-1)
  have h01 := hall 0 (-1) hant
  rw [hT0, hTm1, hausdorffSbDist_Icc_Icc hs (example3_4_interval_le hs le_rfl) (by norm_num),
    realLinearSbMetric_diag] at h01
  have habs_l : |(0 - 1) / (48 * s) - 1 - 0| = 1 + 1 / (48 * s) := by
    have hneg : (0 - 1) / (48 * s) - 1 - 0 ≤ 0 := by
      have : (0 - 1) / (48 * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      linarith
    rw [abs_of_nonpos hneg]
    ring
  have habs_r : |3 * (0 - 1) / (48 * s) + 2 - 0| = 2 - 3 / (48 * s) := by
    have hnonneg : 0 ≤ 3 * (0 - 1) / (48 * s) + 2 - 0 := by
      have hdiv : -2 ≤ -3 / (48 * s) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    rw [abs_of_nonneg hnonneg]
    ring
  rw [habs_l, habs_r] at h01
  have hmax : max (1 + 1 / (48 * s)) (2 - 3 / (48 * s)) = 2 - 3 / (48 * s) := by
    refine max_eq_right ?_
    have h4 : 4 / (48 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hsum : 1 / (48 * s) + 3 / (48 * s) = 4 / (48 * s) := by ring
    linarith
  rw [hmax] at h01
  have hmul := mul_le_mul_of_nonneg_right h01 (by positivity : 0 ≤ 48 * s)
  have hlhs : 2 * s * (2 - 3 / (48 * s)) * (48 * s) = 192 * s ^ 2 - 6 * s := by
    field_simp [hspos.ne']
    ring
  have hrhs : 1 / (8 * s) * (2 * s * |(0 : ℝ) - (-1)|) * (48 * s) = 12 * s := by
    rw [zero_sub, neg_neg, abs_one]
    field_simp [hspos.ne']
    norm_num
  rw [hlhs, hrhs] at hmul
  nlinarith

/-- Exact fixed-point set of `example3_4_map`:
$\{h \in \mathbb{R} : h \in \mathfrak{T} h\} = [0, \frac{96 s - 3}{48 s - 3}]$. -/
theorem example3_4_fixedPoints {s : ℝ} (hs : 1 ≤ s) :
    {h : ℝ | h ∈ example3_4_map hs h} = Set.Icc 0 ((96 * s - 3) / (48 * s - 3)) := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hden : 0 < 48 * s - 3 := by linarith
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  by_cases hh : 0 ≤ h
  · rw [← SetLike.mem_coe, example3_4_map]
    split_ifs
    rw [coe_IccClosedBounded, Set.mem_Icc]
    refine ⟨fun ⟨_, hhi⟩ ↦ ⟨hh, ?_⟩, fun ⟨_, hhi⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [le_div_iff₀ hden]
      have hmul : h * (48 * s) ≤ (3 * (h - 1) / (48 * s) + 2) * (48 * s) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      have hrew : (3 * (h - 1) / (48 * s) + 2) * (48 * s) = 3 * (h - 1) + 96 * s := by
        field_simp [hspos.ne']
        ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith
    · have hmul : h * (48 * s - 3) ≤ 96 * s - 3 := (le_div_iff₀ hden).mp hhi
      have hdiv : (3 * (h - 1) + 96 * s) / (48 * s) = 3 * (h - 1) / (48 * s) + 2 := by
        field_simp [hspos.ne']
        ring
      rw [← hdiv, le_div_iff₀ (by positivity)]
      linarith
  · push Not at hh
    have hnot : ¬ (0 ≤ h) := not_le.mpr hh
    rw [← SetLike.mem_coe, example3_4_map]
    split_ifs
    rw [SbMetric.ClosedBoundedSubsets.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact absurd hh (lt_irrefl 0)
    · rintro ⟨hh0, _⟩
      exact absurd hh0 hnot

/-- Erratum witness for Example 3.4 (`Sb_metric_space.tex`, line 492): for every $s > 1$, the
endpoint $\frac{96 s + 3}{48 s - 3}$ claimed in the paper is not a fixed point of $\mathfrak{T}$. -/
theorem example3_4_upper_endpoint_ne_of_one_lt {s : ℝ} (hs : 1 < s) :
    (96 * s + 3) / (48 * s - 3) ∉ example3_4_map hs.le ((96 * s + 3) / (48 * s - 3)) := by
  change (96 * s + 3) / (48 * s - 3) ∉ {h : ℝ | h ∈ example3_4_map hs.le h}
  rw [example3_4_fixedPoints hs.le, Set.mem_Icc]
  rintro ⟨_, hle⟩
  have hden : 0 < 48 * s - 3 := by linarith
  rw [div_le_div_iff_of_pos_right hden] at hle
  linarith

/-- Repaired multi-valued map for Example 3.4 restricted to $[0, \infty)$:
$\mathfrak{T}_{\mathrm{rep}}(h) = [\frac{h - 1}{48s} - 1, \frac{3(h - 1)}{48s} + 2]$ for
$h \ge 0$. -/
noncomputable def example3_4_repaired {s : ℝ} (hs : 1 ≤ s) (h : Set.Ici (0 : ℝ)) :
    ClosedBoundedSubsets (realLinearSbMetric s) :=
  IccClosedBounded hs (((h : ℝ) - 1) / (48 * s) - 1) (3 * ((h : ℝ) - 1) / (48 * s) + 2)
    (example3_4_interval_le hs h.2)

/-- The repaired map `example3_4_repaired` satisfies
$H_b(\mathfrak{T}_{\mathrm{rep}} h, \mathfrak{T}_{\mathrm{rep}} h, \mathfrak{T}_{\mathrm{rep}} u)
\le \frac{1}{8s} S_b(h, h, u)$ for all $h, u \in [0, \infty)$. -/
theorem example3_4_repaired_contraction {s : ℝ} (hs : 1 ≤ s) (h u : Set.Ici (0 : ℝ)) :
    hausdorffSbDist (realLinearSbMetric s)
      (example3_4_repaired hs h) (example3_4_repaired hs h) (example3_4_repaired hs u) ≤
        1 / (8 * s) * realLinearSbMetric s (h : ℝ) (h : ℝ) (u : ℝ) := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hs0 : 0 ≤ s := hspos.le
  rw [example3_4_repaired, example3_4_repaired, coe_IccClosedBounded, coe_IccClosedBounded,
    hausdorffSbDist_Icc_Icc hs (example3_4_interval_le hs h.2) (example3_4_interval_le hs u.2),
    realLinearSbMetric_diag]
  have habs1 : |(((h : ℝ) - 1) / (48 * s) - 1) - (((u : ℝ) - 1) / (48 * s) - 1)| =
      |(h : ℝ) - (u : ℝ)| / (48 * s) := by
    have hid : (((h : ℝ) - 1) / (48 * s) - 1) - (((u : ℝ) - 1) / (48 * s) - 1) =
        ((h : ℝ) - (u : ℝ)) / (48 * s) := by ring
    rw [hid, abs_div, abs_of_pos (mul_pos (by norm_num) hspos)]
  have habs2 : |(3 * ((h : ℝ) - 1) / (48 * s) + 2) - (3 * ((u : ℝ) - 1) / (48 * s) + 2)| =
      3 * |(h : ℝ) - (u : ℝ)| / (48 * s) := by
    have hid : (3 * ((h : ℝ) - 1) / (48 * s) + 2) - (3 * ((u : ℝ) - 1) / (48 * s) + 2) =
        3 * ((h : ℝ) - (u : ℝ)) / (48 * s) := by ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos (mul_pos (by norm_num) hspos)]
  have hmax_le : |(h : ℝ) - (u : ℝ)| / (48 * s) ≤ 3 * |(h : ℝ) - (u : ℝ)| / (48 * s) :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg ((h : ℝ) - u)]) (by positivity)
  rw [habs1, habs2, max_eq_right hmax_le]
  have heq1 : 2 * s * (3 * |(h : ℝ) - (u : ℝ)| / (48 * s)) = |(h : ℝ) - (u : ℝ)| / 8 := by
    field_simp [hspos.ne']
    ring
  have heq2 : 1 / (8 * s) * (2 * s * |(h : ℝ) - (u : ℝ)|) = |(h : ℝ) - (u : ℝ)| / 4 := by
    field_simp [hspos.ne']
    ring
  rw [heq1, heq2]
  linarith [abs_nonneg ((h : ℝ) - u)]

/-- Exact fixed-point set of `example3_4_repaired` on $[0, \infty)$:
$[0, \frac{96 s - 3}{48 s - 3}]$. -/
theorem example3_4_repaired_fixedPoints {s : ℝ} (hs : 1 ≤ s) :
    {h : Set.Ici (0 : ℝ) | (h : ℝ) ∈ example3_4_repaired hs h} =
      {h : Set.Ici (0 : ℝ) | (h : ℝ) ∈ Set.Icc 0 ((96 * s - 3) / (48 * s - 3))} := by
  ext h
  have hfp := Set.ext_iff.mp (example3_4_fixedPoints hs) (h : ℝ)
  have heq : example3_4_map hs (h : ℝ) = example3_4_repaired hs h := by
    rw [example3_4_map]
    split_ifs with hh0
    · rfl
    · exact absurd h.2 hh0
  simpa [heq] using hfp

end Example3_4

end Papers.arxiv_2303_02619
