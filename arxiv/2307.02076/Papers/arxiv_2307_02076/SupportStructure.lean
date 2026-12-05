module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth M. Mayer, Laura Cottatellucci,
   Robert Schober, "Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power
   Supply in an Indoor Space", arXiv:2307.02076 (v1), https://arxiv.org/abs/2307.02076, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3407861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02076.Optimization
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.RealAnalytic.AnalyticSet
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.DiscreteSubset

/-!
# Optimal Transmit Support Structure (2D Nowhere-Density, Null Measure, and 1D Finiteness)

Formalizes Section III-C (Definition 1 and Propositions 2, 3, and 4) and Appendices E–G of
`arXiv:2307.02076v1`, establishing the structural sparsity of optimal transmit power
distributions on both two-dimensional ceiling apertures and one-dimensional linear segments.

## Main declarations

* `Papers.arxiv_2307_02076.analyticOnNhd_fBar`,
  `Papers.arxiv_2307_02076.analyticOnNhd_fBar_lineSegment`,
  `Papers.arxiv_2307_02076.fBar_pos`,
  `Papers.arxiv_2307_02076.exists_fBar_lineSegment_lt`,
  `Papers.arxiv_2307_02076.exists_fBar_lt`,
  `Papers.arxiv_2307_02076.not_constOn_fBar_lineSegment`: real-analyticity, positivity,
  asymptotic decay along lines, and non-constancy of the weighted average kernel `\bar{f}`.
* `Papers.arxiv_2307_02076.isNowhereDense_setOf_fBar_eq`,
  `Papers.arxiv_2307_02076.isNowhereDense_txSupport_of_optimal`,
  `Papers.arxiv_2307_02076.isNowhereDense_carrier_txSupport_of_optimal`,
  `Papers.arxiv_2307_02076.not_dense_inter_open_txSupport`: nowhere-density of the optimal 2D
  transmit support in `ℝ × ℝ` and in `tx.carrier`.
* `Papers.arxiv_2307_02076.finite_inter_setOf_analytic_eq_zero_of_isCompact`,
  `Papers.arxiv_2307_02076.volume_setOf_analytic_eq_zero_real`,
  `Papers.arxiv_2307_02076.volume_setOf_analytic_eq_zero_prod`,
  `Papers.arxiv_2307_02076.volume_txSupport_eq_zero_of_optimal`: 2D Lebesgue measure zero of
  nontrivial real-analytic zero sets and of any optimal 2D transmit support.
* `Papers.arxiv_2307_02076.floorKernel1DC`,
  `Papers.arxiv_2307_02076.worstFloorPower1D`,
  `Papers.arxiv_2307_02076.optimalPowerValue1D`,
  `Papers.arxiv_2307_02076.exists_optimal_power_dist_1D`,
  `Papers.arxiv_2307_02076.exists_saddle_multiplier_1D`,
  `Papers.arxiv_2307_02076.cor1_necessity_of_optimal_1D`,
  `Papers.arxiv_2307_02076.paramSupport1D`, `Papers.arxiv_2307_02076.txSupport1D`,
  `Papers.arxiv_2307_02076.support_map_toCarrier_eq`,
  `Papers.arxiv_2307_02076.finite_paramSupport1D_of_optimal`,
  `Papers.arxiv_2307_02076.finite_txSupport1D_of_optimal`: 1D max-min formulation on
  `LineSegmentAperture` and finiteness of the optimal 1D support.
* `Papers.arxiv_2307_02076.exists_sample_optimal_2D_support_nowhereDense_and_null`,
  `Papers.arxiv_2307_02076.exists_sample_optimal_1D_support_finite`: non-vacuity on
  `sampleAperture`, `sampleLineSegment`, and `sampleRxGrid`.

## Source correspondence

* `Text/Methods.tex` (`arXiv:2307.02076v1`, Section III-C):
  Definition 1, Proposition `\label{proposition: Nowhere dense set}` (Proposition 2),
  Proposition `\label{proposition: Measure zero}` (Proposition 3), and
  Proposition `\label{proposition: 1D result}` (Proposition 4).
* `Text/Appendix.tex`: Appendices E, F, and G.

## Formalization Notes

* Appendix E argues non-constancy of `\bar{f}` from a single partial derivative vanishing only at
  `x = a_x`, which need not hold when multiple terms appear in the sum (witnessed by
  `errata_fBar2_deriv_zero_away_from_rx` in `Errata.lean` and `README.md#formalization-notes`); here
  non-constancy
  is proved unconditionally from strict positivity and quadratic decay as `|t| → ∞`.
* Appendix F deduces Lebesgue measure zero by restricting to open subsets of the support, whereas
  positive-measure compact sets may have empty interior (`errata_positive_measure_nowhere_dense`
  in `Errata.lean` and `README.md#formalization-notes`); here measure zero of the real-analytic
  level set is proved
  rigorously via isolated zeros on one-dimensional slices and Fubini's theorem.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convexity

namespace Papers.arxiv_2307_02076

/-! ### Real-Analyticity and Non-Constancy of the Weighted Average Kernel -/

theorem analyticOnNhd_fBar (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) :
    AnalyticOnNhd ℝ (fBar room rcrit lam) univ := by
  have hfn : fBar room rcrit lam =
      fun a ↦ (∑ r ∈ rcrit, lam r * floorKernel room r a) / ∑ r ∈ rcrit, lam r :=
    funext (fBar_def room rcrit lam)
  rw [hfn]
  have hnum : AnalyticOnNhd ℝ (fun a ↦ ∑ r ∈ rcrit, lam r * floorKernel room r a) univ :=
    Finset.analyticOnNhd_fun_sum rcrit fun r _ ↦
      (analyticOnNhd_const (v := lam r)).mul (analyticOnNhd_floorKernel room r)
  exact hnum.div_const

theorem analyticOnNhd_fBar_lineSegment {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ fBar room rcrit lam (seg.point t)) univ := by
  have hseg : AnalyticOnNhd ℝ seg.point univ := by
    have hfn : seg.point = fun t : ℝ ↦ seg.base + t • seg.dir := funext seg.point_def
    rw [hfn]
    exact analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  exact (analyticOnNhd_fBar room rcrit lam).comp hseg (mapsTo_univ _ _)

theorem fBar_pos (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (hrcrit : rcrit.Nonempty) (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r)
    (hsum : 0 < ∑ r ∈ rcrit, lam r) (a : ℝ × ℝ) :
    0 < fBar room rcrit lam a := by
  let c : ℝ := rcrit.inf' hrcrit fun r ↦ floorKernel room r a
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hrcrit fun r ↦ floorKernel room r a
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [hr₀_eq]
    exact floorKernel_pos room r₀ a
  have hnum_ge : (∑ r ∈ rcrit, lam r) * c ≤ ∑ r ∈ rcrit, lam r * floorKernel room r a := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le (fun r ↦ floorKernel room r a) hr) (hnonneg r hr)
  rw [fBar_def, lt_div_iff₀ hsum, zero_mul]
  exact lt_of_lt_of_le (mul_pos hsum hc_pos) hnum_ge

private lemma fBar_le_of_forall_floorKernel_lt (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ))
    (hrcrit : rcrit.Nonempty) (lam : ℝ × ℝ → ℝ) (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r)
    (hsum : 0 < ∑ r ∈ rcrit, lam r) {a : ℝ × ℝ} {m : ℝ}
    (hlt : ∀ r ∈ rcrit, floorKernel room r a < m) :
    fBar room rcrit lam a < m := by
  let M : ℝ := rcrit.sup' hrcrit fun r ↦ floorKernel room r a
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_sup' hrcrit fun r ↦ floorKernel room r a
  have hM_lt : M < m := by
    dsimp only [M]; rw [hr₀_eq]
    exact hlt r₀ hr₀
  have hnum_le : ∑ r ∈ rcrit, lam r * floorKernel room r a ≤ (∑ r ∈ rcrit, lam r) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ floorKernel room r a) hr) (hnonneg r hr)
  have hf_le : fBar room rcrit lam a ≤ M := by
    rw [fBar_def, div_le_iff₀ hsum]
    exact hnum_le.trans_eq (mul_comm _ _)
  exact lt_of_le_of_lt hf_le hM_lt

private lemma nonempty_of_sum_pos {rcrit : Finset (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    (hsum : 0 < ∑ r ∈ rcrit, lam r) : rcrit.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [hne] at hsum

theorem exists_fBar_lineSegment_lt {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r) (hsum : 0 < ∑ r ∈ rcrit, lam r)
    {m : ℝ} (hm : 0 < m) :
    ∃ t : ℝ, fBar room rcrit lam (seg.point t) < m := by
  have hne : rcrit.Nonempty := nonempty_of_sum_pos hsum
  let u : ℝ := seg.dir.1
  let v : ℝ := seg.dir.2
  let d2 : ℝ := u ^ 2 + v ^ 2
  have hd2 : 0 < d2 := by
    by_contra hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact seg.hdir (Prod.ext hu0 hv0)
  let C : ℝ := rcrit.sup' hne fun r ↦ |u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2)|
  let t : ℝ := (C + d2 / m + 1) / d2
  refine ⟨t, fBar_le_of_forall_floorKernel_lt room rcrit hne lam hnonneg hsum fun r hr ↦ ?_⟩
  have hCr : |u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2)| ≤ C :=
    Finset.le_sup' (fun r ↦ |u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2)|) hr
  have hlin : d2 / m + 1 ≤ t * d2 - (u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2)) := by
    have htd : t * d2 = C + d2 / m + 1 := div_mul_cancel₀ _ hd2.ne'
    linarith [(abs_le.mp hCr).2]
  have hK : 0 < d2 / m := div_pos hd2 hm
  have hsq1 : d2 / m < (t * d2 - (u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2))) ^ 2 := by
    have hsq_ge : (d2 / m + 1) ^ 2 ≤
        (t * d2 - (u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2))) ^ 2 := by
      nlinarith
    have hstrict : d2 / m < (d2 / m + 1) ^ 2 := by nlinarith
    exact lt_of_lt_of_le hstrict hsq_ge
  have hlag : (t * d2 - (u * (r.1 - seg.base.1) + v * (r.2 - seg.base.2))) ^ 2 ≤
      d2 * ((r.1 - (seg.base.1 + t * u)) ^ 2 + (r.2 - (seg.base.2 + t * v)) ^ 2) := by
    have hcross :
        0 ≤ (u * (r.2 - (seg.base.2 + t * v)) - v * (r.1 - (seg.base.1 + t * u))) ^ 2 :=
      sq_nonneg _
    dsimp only [d2] at *
    nlinarith
  have hdist : 1 / m < (r.1 - (seg.base.1 + t * u)) ^ 2 + (r.2 - (seg.base.2 + t * v)) ^ 2 := by
    have hmul : d2 * (1 / m) <
        d2 * ((r.1 - (seg.base.1 + t * u)) ^ 2 + (r.2 - (seg.base.2 + t * v)) ^ 2) := by
      rw [mul_one_div]
      exact lt_of_lt_of_le hsq1 hlag
    exact lt_of_mul_lt_mul_left hmul hd2.le
  rw [floorKernel_def, LineSegmentAperture.point_apply]
  have hLy_pos : 0 < room.Ly := room.hLy
  have hden : 1 / m <
      (r.1 - (seg.base.1 + t * u)) ^ 2 + room.Ly ^ 2 + (r.2 - (seg.base.2 + t * v)) ^ 2 := by
    nlinarith [sq_pos_of_pos hLy_pos]
  have hinv := (inv_lt_inv₀ (by positivity) (by positivity)).mpr hden
  simpa only [one_div, inv_inv] using hinv

theorem exists_fBar_lt (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r) (hsum : 0 < ∑ r ∈ rcrit, lam r)
    {m : ℝ} (hm : 0 < m) :
    ∃ a : ℝ × ℝ, fBar room rcrit lam a < m := by
  have hne : rcrit.Nonempty := nonempty_of_sum_pos hsum
  let C : ℝ := rcrit.sup' hne fun r ↦ |r.1|
  let t : ℝ := C + 1 / m + 1
  refine ⟨(t, 0), fBar_le_of_forall_floorKernel_lt room rcrit hne lam hnonneg hsum fun r hr ↦ ?_⟩
  have hCr : |r.1| ≤ C := Finset.le_sup' (fun r ↦ |r.1|) hr
  have hdiff : 1 / m + 1 ≤ t - r.1 := by linarith [(abs_le.mp hCr).2]
  have hsq : 1 / m < (r.1 - t) ^ 2 := by
    have h1 : (1 / m + 1) ^ 2 ≤ (r.1 - t) ^ 2 := calc
      (1 / m + 1) ^ 2 ≤ (t - r.1) ^ 2 := by nlinarith [one_div_pos.mpr hm]
      _ = (r.1 - t) ^ 2 := by ring
    have h2 : 1 / m < (1 / m + 1) ^ 2 := by nlinarith [one_div_pos.mpr hm]
    exact lt_of_lt_of_le h2 h1
  rw [floorKernel_def]
  have hLy_pos : 0 < room.Ly := room.hLy
  have hden : 1 / m < (r.1 - t) ^ 2 + room.Ly ^ 2 + (r.2 - 0) ^ 2 := by
    nlinarith [sq_pos_of_pos hLy_pos, sq_nonneg (r.2 - 0)]
  have hinv := (inv_lt_inv₀ (by positivity) (by positivity)).mpr hden
  simpa only [one_div, inv_inv] using hinv

theorem not_constOn_fBar_lineSegment {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r) (hsum : 0 < ∑ r ∈ rcrit, lam r) :
    ¬ ∃ c : ℝ, ∀ t ∈ Icc seg.a seg.b, fBar room rcrit lam (seg.point t) = c := by
  rintro ⟨c, hc⟩
  let g : ℝ → ℝ := fun t ↦ fBar room rcrit lam (seg.point t) - c
  have hg : AnalyticOnNhd ℝ g univ :=
    (analyticOnNhd_fBar_lineSegment seg rcrit lam).sub analyticOnNhd_const
  let t₀ : ℝ := (seg.a + seg.b) / 2
  have ht₀ : t₀ ∈ Ioo seg.a seg.b := by
    dsimp only [t₀]; exact ⟨by linarith [seg.hab], by linarith [seg.hab]⟩
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, g t = 0 := by
    have hnhds : Ioo seg.a seg.b ∈ 𝓝[≠] t₀ :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀)
    refine (Filter.Eventually.mono hnhds fun t ht ↦ ?_).frequently
    dsimp only [g]
    rw [hc t (Ioo_subset_Icc_self ht), sub_self]
  have hzero : EqOn g 0 univ :=
    hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ t₀) hfreq
  have hall : ∀ t : ℝ, fBar room rcrit lam (seg.point t) = c := fun t ↦
    sub_eq_zero.mp (hzero (mem_univ t))
  have hc_pos : 0 < c := by
    rw [← hall 0]
    exact fBar_pos room rcrit lam (nonempty_of_sum_pos hsum) hnonneg hsum (seg.point 0)
  obtain ⟨t₁, ht₁⟩ := exists_fBar_lineSegment_lt seg rcrit lam hnonneg hsum hc_pos
  linarith [hall t₁]

/-! ### Nowhere Dense Optimal 2D Support (Proposition 2) -/

theorem isNowhereDense_setOf_fBar_eq (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ))
    (lam : ℝ × ℝ → ℝ) (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r) (hsum : 0 < ∑ r ∈ rcrit, lam r)
    {m : ℝ} (hm : 0 < m) :
    IsNowhereDense {a : ℝ × ℝ | fBar room rcrit lam a = m} := by
  let S : Set (ℝ × ℝ) := {a : ℝ × ℝ | fBar room rcrit lam a = m}
  have hS_eq : S = {a : ℝ × ℝ | fBar room rcrit lam a - m = 0} := by
    ext a; simp only [S, mem_ofPred_eq, sub_eq_zero]
  have hg : AnalyticOnNhd ℝ (fun a ↦ fBar room rcrit lam a - m) univ :=
    (analyticOnNhd_fBar room rcrit lam).sub analyticOnNhd_const
  have hreal : TauCeti.IsRealAnalyticSet S := by
    rw [hS_eq]
    exact hg.isRealAnalyticSet_setOf_eq_zero
  rcases hreal.eq_univ_or_isNowhereDense with huniv | hnd
  · obtain ⟨a, ha⟩ := exists_fBar_lt room rcrit lam hnonneg hsum hm
    have hmem : a ∈ S := by rw [huniv]; exact mem_univ a
    exact False.elim (ha.ne hmem)
  · exact hnd

theorem isNowhereDense_txSupport_of_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    IsNowhereDense (txSupport tx Pstar) := by
  obtain ⟨lam, hnonneg, -, hsum, -, hsup⟩ :=
    cor1_necessity_of_optimal tx rxGrid hrx Pstar hmax
  have hsub : txSupport tx Pstar ⊆
      {a : ℝ × ℝ | fBar room (criticalSet tx rxGrid hrx Pstar) lam a =
        optimalPowerValue tx rxGrid hrx} := fun a ha ↦ hsup a ha
  have hnd : IsNowhereDense
      {a : ℝ × ℝ | fBar room (criticalSet tx rxGrid hrx Pstar) lam a =
        optimalPowerValue tx rxGrid hrx} :=
    isNowhereDense_setOf_fBar_eq room (criticalSet tx rxGrid hrx Pstar) lam
      (fun r _ ↦ hnonneg r) (by rw [hsum]; exact zero_lt_one)
      (optimalPowerValue_pos tx rxGrid hrx)
  exact eq_empty_of_subset_empty ((interior_mono (closure_mono hsub)).trans_eq hnd)

private lemma closure_openBox_eq_carrier {room : CuboidRoom} (tx : TransmitRectangle room) :
    closure (Ioo (-tx.Lax / 2) (tx.Lax / 2) ×ˢ Ioo (-tx.Laz / 2) (tx.Laz / 2)) = tx.carrier := by
  have hx : -tx.Lax / 2 ≠ tx.Lax / 2 := by linarith [tx.hLax_pos]
  have hz : -tx.Laz / 2 ≠ tx.Laz / 2 := by linarith [tx.hLaz_pos]
  rw [closure_prod_eq, closure_Ioo hx, closure_Ioo hz, TransmitRectangle.carrier_def]

private lemma openBox_subset_carrier {room : CuboidRoom} (tx : TransmitRectangle room) :
    Ioo (-tx.Lax / 2) (tx.Lax / 2) ×ˢ Ioo (-tx.Laz / 2) (tx.Laz / 2) ⊆ tx.carrier := by
  rw [TransmitRectangle.carrier_def]
  exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem isNowhereDense_carrier_txSupport_of_optimal {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    IsNowhereDense (Subtype.val ⁻¹' txSupport tx Pstar : Set tx.carrier) := by
  let E : Set tx.carrier := Subtype.val ⁻¹' txSupport tx Pstar
  have hE_closed : IsClosed E := (isClosed_txSupport tx Pstar).preimage continuous_subtype_val
  rw [hE_closed.isNowhereDense_iff]
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hopen_int : IsOpen (interior E) := isOpen_interior
  rw [isOpen_induced_iff] at hopen_int
  obtain ⟨W, hW_open, hW_eq⟩ := hopen_int
  have hx₀W : x₀.1 ∈ W := by
    change x₀ ∈ Subtype.val ⁻¹' W
    rw [hW_eq]
    exact hx₀
  let B : Set (ℝ × ℝ) := Ioo (-tx.Lax / 2) (tx.Lax / 2) ×ˢ Ioo (-tx.Laz / 2) (tx.Laz / 2)
  have hx₀_cl : x₀.1 ∈ closure B := by
    rw [closure_openBox_eq_carrier tx]
    exact x₀.2
  obtain ⟨p, hpW, hpB⟩ := mem_closure_iff.mp hx₀_cl W hW_open hx₀W
  have hWB_open : IsOpen (W ∩ B) := hW_open.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hWB_sub : W ∩ B ⊆ txSupport tx Pstar := by
    intro q ⟨hqW, hqB⟩
    have hq_car : q ∈ tx.carrier := openBox_subset_carrier tx hqB
    have hq_int : (⟨q, hq_car⟩ : tx.carrier) ∈ interior E := by
      rw [← hW_eq]
      exact hqW
    exact (interior_subset hq_int : (⟨q, hq_car⟩ : tx.carrier) ∈ E)
  have hp_int : p ∈ interior (txSupport tx Pstar) :=
    mem_interior.mpr ⟨W ∩ B, hWB_sub, hWB_open, ⟨hpW, hpB⟩⟩
  have hint_empty : interior (txSupport tx Pstar) = ∅ := by
    have hnd := isNowhereDense_txSupport_of_optimal tx rxGrid hrx Pstar hmax
    rwa [IsNowhereDense, (isClosed_txSupport tx Pstar).closure_eq] at hnd
  rw [hint_empty] at hp_int
  exact hp_int

theorem not_subset_closure_inter_open_txSupport {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar)
    {S₂ : Set tx.carrier} (hS₂_open : IsOpen S₂) (hS₂_ne : S₂.Nonempty) :
    ¬ (S₂ ⊆ closure (S₂ ∩ (Subtype.val ⁻¹' txSupport tx Pstar))) := by
  intro hsub
  let E : Set tx.carrier := Subtype.val ⁻¹' txSupport tx Pstar
  have hE_closed : IsClosed E := (isClosed_txSupport tx Pstar).preimage continuous_subtype_val
  have hSE : S₂ ⊆ E :=
    hsub.trans ((closure_mono inter_subset_right).trans hE_closed.closure_eq.subset)
  have hSint : S₂ ⊆ interior E := interior_maximal hSE hS₂_open
  have hint_empty : interior E = ∅ :=
    hE_closed.isNowhereDense_iff.mp
      (isNowhereDense_carrier_txSupport_of_optimal tx rxGrid hrx Pstar hmax)
  obtain ⟨x, hx⟩ := hS₂_ne
  have hx_int : x ∈ interior E := hSint hx
  rw [hint_empty] at hx_int
  exact hx_int

theorem not_dense_inter_open_txSupport {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar)
    {S₂ : Set tx.carrier} (hS₂_open : IsOpen S₂) (hS₂_ne : S₂.Nonempty) :
    ¬ Dense ((S₂ ∩ (Subtype.val ⁻¹' txSupport tx Pstar)) : Set tx.carrier) := by
  intro hdense
  have hsub : S₂ ⊆ closure (S₂ ∩ (Subtype.val ⁻¹' txSupport tx Pstar)) := by
    rw [hdense.closure_eq]
    exact subset_univ S₂
  exact not_subset_closure_inter_open_txSupport tx rxGrid hrx Pstar hmax hS₂_open hS₂_ne hsub

/-! ### Two-Dimensional Lebesgue Measure Zero (Proposition 3) -/

theorem finite_inter_setOf_analytic_eq_zero_of_isCompact {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hne : ∃ t : ℝ, g t ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ {t : ℝ | g t = 0}).Finite := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hcod_univ : g ⁻¹' {0}ᶜ ∈ codiscreteWithin (univ : Set ℝ) :=
    hg.preimage_zero_mem_codiscreteWithin ht₀ (mem_univ t₀) isConnected_univ
  have hcod_K : g ⁻¹' {0}ᶜ ∈ codiscreteWithin K :=
    Filter.codiscreteWithin_mono (subset_univ K) hcod_univ
  have hfin : (K \ (g ⁻¹' {0}ᶜ)).Finite := hK.finite_sdiff_of_mem_codiscreteWithin hcod_K
  have heq : K ∩ {t : ℝ | g t = 0} = K \ (g ⁻¹' {0}ᶜ) := by
    ext t; simp
  rw [heq]
  exact hfin

theorem volume_setOf_analytic_eq_zero_real {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g univ)
    (hne : ∃ t : ℝ, g t ≠ 0) :
    (volume : Measure ℝ) {t : ℝ | g t = 0} = 0 := by
  let Z : Set ℝ := {t : ℝ | g t = 0}
  have hcover : Z = ⋃ n : ℕ, (Icc (-(n : ℝ)) (n : ℝ) ∩ Z) := by
    ext t
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, _, ht⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    refine ⟨n, ⟨?_, ?_⟩, ht⟩
    · linarith [(abs_le.mp hn).1]
    · exact (abs_le.mp hn).2
  have hcount : Z.Countable := by
    rw [hcover]
    exact countable_iUnion fun n ↦
      (finite_inter_setOf_analytic_eq_zero_of_isCompact hg hne isCompact_Icc).countable
  exact hcount.measure_zero volume

theorem volume_setOf_analytic_eq_zero_prod {f : ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hne : ∃ a : ℝ × ℝ, f a ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {a : ℝ × ℝ | f a = 0} = 0 := by
  obtain ⟨⟨x₀, z₀⟩, hne₀⟩ := hne
  let Z : Set (ℝ × ℝ) := {a : ℝ × ℝ | f a = 0}
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage hf.continuous
  have hZ_meas : MeasurableSet Z := hZ_closed.measurableSet
  have hhoriz_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ f (x, z₀)) univ :=
    hf.comp (analyticOnNhd_id.prod analyticOnNhd_const) (mapsTo_univ _ _)
  have hhoriz_vol : (volume : Measure ℝ) {x : ℝ | f (x, z₀) = 0} = 0 :=
    volume_setOf_analytic_eq_zero_real hhoriz_an ⟨x₀, hne₀⟩
  have hae :
      (fun x : ℝ ↦ (volume : Measure ℝ) (Prod.mk x ⁻¹' Z)) =ᵐ[(volume : Measure ℝ)] 0 := by
    have hmem : {x : ℝ | f (x, z₀) = 0}ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl]
      exact hhoriz_vol
    filter_upwards [hmem] with x hx
    change (volume : Measure ℝ) {z : ℝ | f (x, z) = 0} = 0
    have hv_an : AnalyticOnNhd ℝ (fun z : ℝ ↦ f (x, z)) univ :=
      hf.comp (analyticOnNhd_const.prod analyticOnNhd_id) (mapsTo_univ _ _)
    exact volume_setOf_analytic_eq_zero_real hv_an ⟨z₀, hx⟩
  rw [Measure.volume_eq_prod]
  exact Measure.measure_prod_null_of_ae_null hZ_meas hae

theorem volume_setOf_fBar_eq (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r) (hsum : 0 < ∑ r ∈ rcrit, lam r)
    {m : ℝ} (hm : 0 < m) :
    (volume : Measure (ℝ × ℝ)) {a : ℝ × ℝ | fBar room rcrit lam a = m} = 0 := by
  have heq : {a : ℝ × ℝ | fBar room rcrit lam a = m} =
      {a : ℝ × ℝ | fBar room rcrit lam a - m = 0} := by
    ext a; simp only [mem_ofPred_eq, sub_eq_zero]
  rw [heq]
  have hf : AnalyticOnNhd ℝ (fun a ↦ fBar room rcrit lam a - m) univ :=
    (analyticOnNhd_fBar room rcrit lam).sub analyticOnNhd_const
  obtain ⟨a, ha⟩ := exists_fBar_lt room rcrit lam hnonneg hsum hm
  exact volume_setOf_analytic_eq_zero_prod hf ⟨a, sub_ne_zero.mpr ha.ne⟩

theorem volume_txSupport_eq_zero_of_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    (volume : Measure (ℝ × ℝ)) (txSupport tx Pstar) = 0 := by
  obtain ⟨lam, hnonneg, -, hsum, -, hsup⟩ :=
    cor1_necessity_of_optimal tx rxGrid hrx Pstar hmax
  have hsub : txSupport tx Pstar ⊆
      {a : ℝ × ℝ | fBar room (criticalSet tx rxGrid hrx Pstar) lam a =
        optimalPowerValue tx rxGrid hrx} := fun a ha ↦ hsup a ha
  exact measure_mono_null hsub
    (volume_setOf_fBar_eq room (criticalSet tx rxGrid hrx Pstar) lam
      (fun r _ ↦ hnonneg r) (by rw [hsum]; exact zero_lt_one)
      (optimalPowerValue_pos tx rxGrid hrx))

/-! ### One-Dimensional Optimal Support Finiteness (Proposition 4) -/

private lemma continuous_seg_point {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) :
    Continuous (fun t : Icc seg.a seg.b ↦ seg.point t.1) := by
  have hpt : (fun t : Icc seg.a seg.b ↦ seg.point t.1) = Subtype.val ∘ seg.toCarrier :=
    funext fun t ↦ (seg.toCarrier_val t).symm
  rw [hpt]
  exact continuous_subtype_val.comp seg.continuous_toCarrier

/-- Bundled continuous floor kernel `f_{xz}` restricted to the 1D segment `Icc seg.a seg.b`. -/
noncomputable def floorKernel1DC {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (r : ℝ × ℝ) : C(Icc seg.a seg.b, ℝ) :=
  ⟨fun t ↦ floorKernel room r (seg.point t.1),
    (continuous_floorKernel room r).comp (continuous_seg_point seg)⟩

@[simp]
theorem floorKernel1DC_apply {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (r : ℝ × ℝ) (t : Icc seg.a seg.b) :
    floorKernel1DC seg r t = floorKernel room r (seg.point t.1) := by
  rw [floorKernel1DC]; rfl

theorem floorKernel1DC_eq_comp {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (r : ℝ × ℝ) (t : Icc seg.a seg.b) :
    floorKernel1DC seg r t = floorKernelC tx r (seg.toCarrier t) := by
  rw [floorKernel1DC_apply, floorKernelC_apply, seg.toCarrier_val]

/-- Minimum expected floor gain over `rxGrid` for a 1D distribution on `Icc seg.a seg.b`. -/
noncomputable def worstFloorPower1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) : ℝ :=
  rxGrid.inf' hrx fun r ↦ rxPower Ptilde (floorKernel1DC seg r)

theorem worstFloorPower1D_def {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    worstFloorPower1D seg rxGrid hrx Ptilde =
      rxGrid.inf' hrx fun r ↦ rxPower Ptilde (floorKernel1DC seg r) := by
  rw [worstFloorPower1D]

theorem worstFloorPower1D_le {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) {r : ℝ × ℝ} (hr : r ∈ rxGrid) :
    worstFloorPower1D seg rxGrid hrx Ptilde ≤ rxPower Ptilde (floorKernel1DC seg r) := by
  rw [worstFloorPower1D_def]
  exact Finset.inf'_le (fun r ↦ rxPower Ptilde (floorKernel1DC seg r)) hr

theorem exists_worstFloorPower1D_eq {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    ∃ r ∈ rxGrid,
      rxPower Ptilde (floorKernel1DC seg r) = worstFloorPower1D seg rxGrid hrx Ptilde := by
  obtain ⟨r, hr, hmin⟩ :=
    Finset.exists_mem_eq_inf' hrx fun r ↦ rxPower Ptilde (floorKernel1DC seg r)
  exact ⟨r, hr, by rw [worstFloorPower1D_def, hmin]⟩

theorem rxPower_floorKernel1DC_pos {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (Ptilde : PowerDist (Icc seg.a seg.b)) (r : ℝ × ℝ) :
    0 < rxPower Ptilde (floorKernel1DC seg r) := by
  have : Nonempty (Icc seg.a seg.b) := ⟨⟨seg.a, left_mem_Icc.mpr seg.hab.le⟩⟩
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (floorKernel1DC seg r).continuous.continuousOn
  have hpos : 0 < floorKernel1DC seg r t₀ := by
    rw [floorKernel1DC_apply]; exact floorKernel_pos room r (seg.point t₀.1)
  have hf_int : Integrable (floorKernel1DC seg r) (Ptilde : Measure (Icc seg.a seg.b)) :=
    (floorKernel1DC seg r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : floorKernel1DC seg r t₀ ≤ rxPower Ptilde (floorKernel1DC seg r) := by
    calc
      floorKernel1DC seg r t₀ =
          ∫ _ : Icc seg.a seg.b, floorKernel1DC seg r t₀
            ∂(Ptilde : Measure (Icc seg.a seg.b)) := by
        simp
      _ ≤ ∫ t : Icc seg.a seg.b, floorKernel1DC seg r t
            ∂(Ptilde : Measure (Icc seg.a seg.b)) :=
        integral_mono (integrable_const _) hf_int fun t ↦ ht₀ (mem_univ t)
      _ = rxPower Ptilde (floorKernel1DC seg r) := (rxPower_def Ptilde _).symm
  exact lt_of_lt_of_le hpos hle

theorem worstFloorPower1D_pos {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    0 < worstFloorPower1D seg rxGrid hrx Ptilde := by
  obtain ⟨r, -, hr⟩ := exists_worstFloorPower1D_eq seg rxGrid hrx Ptilde
  rw [← hr]
  exact rxPower_floorKernel1DC_pos seg Ptilde r

theorem continuous_worstFloorPower1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    Continuous (worstFloorPower1D seg rxGrid hrx) := by
  have hcont : Continuous (rxGrid.inf' hrx fun r Ptilde ↦ rxPower Ptilde (floorKernel1DC seg r)) :=
    Continuous.finset_inf' hrx fun r _ ↦ continuous_rxPower (floorKernel1DC seg r)
  convert hcont using 1
  ext Ptilde
  rw [worstFloorPower1D_def, Finset.inf'_apply]

/-- Optimal worst-case floor channel gain `m̃ = sup_{P̃} min_{r ∈ rxGrid} Φ_{P̃}{f_r}` on `seg`. -/
noncomputable def optimalPowerValue1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) : ℝ :=
  sSup (Set.range (worstFloorPower1D seg rxGrid hrx))

theorem optimalPowerValue1D_def {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    optimalPowerValue1D seg rxGrid hrx =
      sSup (Set.range (worstFloorPower1D seg rxGrid hrx)) := by
  rw [optimalPowerValue1D]

theorem exists_optimal_power_dist_1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    ∃ Ptilde_star : PowerDist (Icc seg.a seg.b),
      IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star ∧
        worstFloorPower1D seg rxGrid hrx Ptilde_star = optimalPowerValue1D seg rxGrid hrx := by
  have : Nonempty (PowerDist (Icc seg.a seg.b)) :=
    ⟨diracDist ⟨seg.a, left_mem_Icc.mpr seg.hab.le⟩⟩
  obtain ⟨Ptilde_star, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_worstFloorPower1D seg rxGrid hrx).continuousOn
  have heq :
      worstFloorPower1D seg rxGrid hrx Ptilde_star = optimalPowerValue1D seg rxGrid hrx := by
    rw [optimalPowerValue1D_def]
    refine le_antisymm (le_csSup ⟨worstFloorPower1D seg rxGrid hrx Ptilde_star, by
      rintro _ ⟨P, rfl⟩; exact hmax (mem_univ P)⟩ ⟨Ptilde_star, rfl⟩) ?_
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨P, rfl⟩; exact hmax (mem_univ P))
  exact ⟨Ptilde_star, hmax, heq⟩

private lemma isMaxOn_worstFloorPower1D_eq {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    {Ptilde_star : PowerDist (Icc seg.a seg.b)}
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star) :
    worstFloorPower1D seg rxGrid hrx Ptilde_star = optimalPowerValue1D seg rxGrid hrx := by
  obtain ⟨Popt, hopt_max, hopt_eq⟩ := exists_optimal_power_dist_1D seg rxGrid hrx
  rw [← hopt_eq]
  exact le_antisymm (hopt_max (mem_univ Ptilde_star)) (hmax (mem_univ Popt))

theorem optimalPowerValue1D_pos {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    0 < optimalPowerValue1D seg rxGrid hrx := by
  obtain ⟨Ptilde_star, -, heq⟩ := exists_optimal_power_dist_1D seg rxGrid hrx
  rw [← heq]
  exact worstFloorPower1D_pos seg rxGrid hrx Ptilde_star

/-- Critical floor receiver subset for a 1D transmit power distribution on `Icc seg.a seg.b`. -/
noncomputable def criticalSet1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) : Finset (ℝ × ℝ) := by
  classical
  exact rxGrid.filter fun r ↦
    rxPower Ptilde (floorKernel1DC seg r) = worstFloorPower1D seg rxGrid hrx Ptilde

theorem mem_criticalSet1D_iff {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) {r : ℝ × ℝ} :
    r ∈ criticalSet1D seg rxGrid hrx Ptilde ↔
      r ∈ rxGrid ∧ rxPower Ptilde (floorKernel1DC seg r) =
        worstFloorPower1D seg rxGrid hrx Ptilde := by
  classical
  rw [criticalSet1D, Finset.mem_filter]

theorem criticalSet1D_subset {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    criticalSet1D seg rxGrid hrx Ptilde ⊆ rxGrid := fun _ hr ↦
  ((mem_criticalSet1D_iff seg rxGrid hrx Ptilde).mp hr).1

theorem criticalSet1D_nonempty {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    (criticalSet1D seg rxGrid hrx Ptilde).Nonempty := by
  obtain ⟨r, hr, heq⟩ := exists_worstFloorPower1D_eq seg rxGrid hrx Ptilde
  exact ⟨r, (mem_criticalSet1D_iff seg rxGrid hrx Ptilde).mpr ⟨hr, heq⟩⟩

/-- Bundled continuous weighted average kernel `\bar{f}` restricted to `Icc seg.a seg.b`. -/
noncomputable def fBar1DC {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) :
    C(Icc seg.a seg.b, ℝ) :=
  ⟨fun t ↦ fBar room rcrit lam (seg.point t.1),
    (continuous_fBar room rcrit lam).comp (continuous_seg_point seg)⟩

@[simp]
theorem fBar1DC_apply {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (t : Icc seg.a seg.b) :
    fBar1DC seg rcrit lam t = fBar room rcrit lam (seg.point t.1) := by
  rw [fBar1DC]; rfl

theorem rxPower_fBar1DC {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    rxPower Ptilde (fBar1DC seg rcrit lam) =
      (∑ r ∈ rcrit, lam r * rxPower Ptilde (floorKernel1DC seg r)) / ∑ r ∈ rcrit, lam r := by
  rw [rxPower_def]
  have hf_eq : (fun t : Icc seg.a seg.b ↦ fBar1DC seg rcrit lam t) =
      fun t ↦ (∑ r ∈ rcrit, lam r * floorKernel1DC seg r t) / ∑ r ∈ rcrit, lam r := by
    ext t; rw [fBar1DC_apply, fBar_def]
    exact congrArg (· / ∑ r ∈ rcrit, lam r)
      (Finset.sum_congr rfl fun r _ ↦ by rw [floorKernel1DC_apply])
  rw [hf_eq, integral_div, integral_finsetSum (f := fun r t ↦ lam r * floorKernel1DC seg r t) rcrit
    fun r _ ↦ (continuous_const.mul
      (floorKernel1DC seg r).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, ← rxPower_def]

private lemma exists_critical_le_of_optimal_1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    {Ptilde_star : PowerDist (Icc seg.a seg.b)}
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star)
    (Ptilde : PowerDist (Icc seg.a seg.b)) :
    ∃ r ∈ criticalSet1D seg rxGrid hrx Ptilde_star,
      rxPower Ptilde (floorKernel1DC seg r) ≤ worstFloorPower1D seg rxGrid hrx Ptilde_star := by
  by_contra! hgt
  let rcrit := criticalSet1D seg rxGrid hrx Ptilde_star
  let m := worstFloorPower1D seg rxGrid hrx Ptilde_star
  let S := by classical exact rxGrid.filter (· ∉ rcrit)
  have hstep : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ r ∈ S,
      m < (1 - θ) * rxPower Ptilde_star (floorKernel1DC seg r) +
        θ * rxPower Ptilde (floorKernel1DC seg r) := by
    by_cases hS : S.Nonempty
    · have hpos_S : ∀ r ∈ S, 0 < rxPower Ptilde_star (floorKernel1DC seg r) - m := fun r hr ↦ by
        have hmem : r ∈ rxGrid ∧ r ∉ rcrit := by classical simpa [S] using hr
        have hne : rxPower Ptilde_star (floorKernel1DC seg r) ≠ m := fun heq ↦
          hmem.2 ((mem_criticalSet1D_iff seg rxGrid hrx Ptilde_star).mpr ⟨hmem.1, heq⟩)
        exact sub_pos.mpr
          (lt_of_le_of_ne (worstFloorPower1D_le seg rxGrid hrx Ptilde_star hmem.1) hne.symm)
      let δ : ℝ := S.inf' hS fun r ↦ rxPower Ptilde_star (floorKernel1DC seg r) - m
      have hδ : 0 < δ := by
        obtain ⟨r₁, hr₁, hr₁_eq⟩ := Finset.exists_mem_eq_inf' hS
          fun r ↦ rxPower Ptilde_star (floorKernel1DC seg r) - m
        dsimp only [δ]; rw [hr₁_eq]; exact hpos_S r₁ hr₁
      let M : ℝ := S.sup' hS fun r ↦
        |rxPower Ptilde_star (floorKernel1DC seg r) - rxPower Ptilde (floorKernel1DC seg r)|
      have hM : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' (fun r ↦
        |rxPower Ptilde_star (floorKernel1DC seg r) - rxPower Ptilde (floorKernel1DC seg r)|)
        hS.choose_spec)
      let θ : ℝ := min 1 (δ / (2 * (M + 1)))
      refine ⟨θ, lt_min zero_lt_one (by positivity), min_le_left _ _, fun r hr ↦ ?_⟩
      have hδr : δ ≤ rxPower Ptilde_star (floorKernel1DC seg r) - m :=
        Finset.inf'_le (fun r ↦ rxPower Ptilde_star (floorKernel1DC seg r) - m) hr
      have hMr :
          |rxPower Ptilde_star (floorKernel1DC seg r) - rxPower Ptilde (floorKernel1DC seg r)| ≤
            M :=
        Finset.le_sup' (fun r ↦
          |rxPower Ptilde_star (floorKernel1DC seg r) - rxPower Ptilde (floorKernel1DC seg r)|) hr
      have hθ_mul : θ * (rxPower Ptilde_star (floorKernel1DC seg r) -
          rxPower Ptilde (floorKernel1DC seg r)) ≤
          θ * |rxPower Ptilde_star (floorKernel1DC seg r) -
            rxPower Ptilde (floorKernel1DC seg r)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (lt_min zero_lt_one (by positivity)).le
      have hbound : θ * |rxPower Ptilde_star (floorKernel1DC seg r) -
          rxPower Ptilde (floorKernel1DC seg r)| ≤ δ / 2 := calc
        θ * |rxPower Ptilde_star (floorKernel1DC seg r) - rxPower Ptilde (floorKernel1DC seg r)|
            ≤ (δ / (2 * (M + 1))) * M :=
          mul_le_mul (min_le_right _ _) hMr (abs_nonneg _) (by positivity)
        _ = δ / 2 * (M / (M + 1)) := by field_simp
        _ ≤ δ / 2 * 1 := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = δ / 2 := mul_one _
      linarith
    · exact ⟨1, zero_lt_one, le_rfl, fun r hr ↦ False.elim (hS ⟨r, hr⟩)⟩
  obtain ⟨θ, hθ0, hθ1, hθ_S⟩ := hstep
  let Pt := convexComb θ hθ0.le hθ1 Ptilde_star Ptilde
  have hPt_gt : ∀ r ∈ rxGrid, m < rxPower Pt (floorKernel1DC seg r) := fun r hr ↦ by
    rw [rxPower_convexComb θ hθ0.le hθ1 Ptilde_star Ptilde (floorKernel1DC seg r)]
    by_cases hrc : r ∈ rcrit
    · have hrc_eq := ((mem_criticalSet1D_iff seg rxGrid hrx Ptilde_star).mp hrc).2
      have hgt_r := hgt r hrc; rw [hrc_eq]; nlinarith
    · exact hθ_S r (by classical simpa [S] using ⟨hr, hrc⟩)
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := exists_worstFloorPower1D_eq seg rxGrid hrx Pt
  have hlt := hPt_gt r₀ hr₀
  rw [hr₀_eq] at hlt
  exact absurd (hmax (mem_univ Pt)) (not_le_of_gt hlt)

theorem exists_saddle_multiplier_1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde_star : PowerDist (Icc seg.a seg.b))
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star) :
    ∃ lam : ℝ × ℝ → ℝ,
      (∀ r, 0 ≤ lam r) ∧
        (∀ r ∉ criticalSet1D seg rxGrid hrx Ptilde_star, lam r = 0) ∧
        (∑ r ∈ criticalSet1D seg rxGrid hrx Ptilde_star, lam r = 1) ∧
        (∀ Ptilde : PowerDist (Icc seg.a seg.b),
          ∑ r ∈ criticalSet1D seg rxGrid hrx Ptilde_star,
            lam r * rxPower Ptilde (floorKernel1DC seg r) ≤
            optimalPowerValue1D seg rxGrid hrx) ∧
        (∑ r ∈ criticalSet1D seg rxGrid hrx Ptilde_star,
          lam r * rxPower Ptilde_star (floorKernel1DC seg r) =
            optimalPowerValue1D seg rxGrid hrx) := by
  let rcrit := criticalSet1D seg rxGrid hrx Ptilde_star
  have hm_eq := isMaxOn_worstFloorPower1D_eq seg rxGrid hrx hmax
  let m := optimalPowerValue1D seg rxGrid hrx
  have hcrit_ne : rcrit.Nonempty := criticalSet1D_nonempty seg rxGrid hrx Ptilde_star
  have : Nonempty ↥rcrit := ⟨⟨hcrit_ne.choose, hcrit_ne.choose_spec⟩⟩
  let X : Set (↥rcrit → ℝ) :=
    {v | ∃ Ptilde : PowerDist (Icc seg.a seg.b),
      ∀ r : ↥rcrit, v r = rxPower Ptilde (floorKernel1DC seg r.1)}
  let Y : Set (↥rcrit → ℝ) :=
    Set.range (fun (w : Convexity.StdSimplex ℝ ↥rcrit) ↦ ⇑w.weights)
  have hX_conv : Convex ℝ X := by
    rintro v₁ ⟨P₁, hP₁⟩ v₂ ⟨P₂, hP₂⟩ a b ha hb hab
    refine ⟨convexComb b hb (by linarith) P₁ P₂, fun r ↦ ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hP₁ r, hP₂ r,
      rxPower_convexComb, show a = 1 - b by linarith]
  have hY_ne : Y.Nonempty := ⟨_, ⟨Convexity.StdSimplex.single (Classical.arbitrary _), rfl⟩⟩
  have hY_conv : Convex ℝ Y := by
    dsimp only [Y]; rw [Convexity.StdSimplex.range_toFun_comp_weights]
    refine (convex_iInter fun i w₁ hw₁ w₂ hw₂ a b ha hb _ ↦
      add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₂)).inter ?_
    intro w₁ hw₁ w₂ hw₂ a b _ _ hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw₁ hw₂ ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁, hw₂, mul_one, mul_one,
      hab]
  have hY_comp : IsCompact Y :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ↥rcrit).continuous
  let L : (↥rcrit → ℝ) → (↥rcrit → ℝ) → ℝ := fun v w ↦ -∑ r : ↥rcrit, w r * v r
  have hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun v ↦ L v w) := fun w _ ↦ by
    let fL : (↥rcrit → ℝ) →ₗ[ℝ] ℝ := ∑ r : ↥rcrit, (-w r) • LinearMap.proj r
    have hfL : (fun v ↦ L v w) = fL := by
      ext v
      simp only [L, fL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    rw [hfL]; exact fL.convexOn hX_conv
  have hconc : ∀ v ∈ X, ConcaveOn ℝ Y (fun w ↦ L v w) := fun v _ ↦ by
    let fR : (↥rcrit → ℝ) →ₗ[ℝ] ℝ := ∑ r : ↥rcrit, (-v r) • LinearMap.proj r
    have hfR : (fun w ↦ L v w) = fR := by
      ext w
      simp only [L, fR, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hfR]; exact fR.concaveOn hY_conv
  have hminimax : ∃ w ∈ Y, ∀ v ∈ X, -m ≤ L v w := by
    refine (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      hY_ne hY_conv hY_comp (fun w _ ↦ by dsimp only [L]; fun_prop) hconv
      (fun v _ ↦ by dsimp only [L]; fun_prop) hconc).mp ?_
    rintro v ⟨Ptilde, hP⟩
    obtain ⟨r₀, hr₀, hr₀_le⟩ := exists_critical_le_of_optimal_1D seg rxGrid hrx hmax Ptilde
    refine ⟨⇑(Convexity.StdSimplex.single (R := ℝ) (⟨r₀, hr₀⟩ : ↥rcrit)).weights,
      ⟨_, rfl⟩, ?_⟩
    dsimp only [L, m]; rw [neg_le_neg_iff]
    have hsum : ∑ r : ↥rcrit,
        (Convexity.StdSimplex.single (R := ℝ) (⟨r₀, hr₀⟩ : ↥rcrit)).weights r * v r =
          v ⟨r₀, hr₀⟩ := by
      classical
      rw [Finset.sum_eq_single ⟨r₀, hr₀⟩]
      · simp
      · intro r _ hne; simp [Convexity.StdSimplex.single, hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum, hP ⟨r₀, hr₀⟩, ← hm_eq]; exact hr₀_le
  obtain ⟨w, ⟨w0, hw0⟩, hw_le⟩ := hminimax
  let lam : ℝ × ℝ → ℝ := fun r ↦ if h : r ∈ rcrit then w ⟨r, h⟩ else 0
  have hlam_sum : ∑ r ∈ rcrit, lam r = 1 := by
    have h1 : ∑ r ∈ rcrit, lam r = ∑ r : ↥rcrit, w r := by
      rw [← Finset.sum_coe_sort rcrit]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [lam]; rw [dite_eq_left r.2]
    rw [h1, ← hw0]; exact w0.total_of_fintype
  refine ⟨lam, fun r ↦ ?_, fun r hr ↦ ?_, hlam_sum, fun Ptilde ↦ ?_, ?_⟩
  · dsimp only [lam]; split_ifs with h
    · rw [← hw0]; exact w0.weights_nonneg ⟨r, h⟩
    · exact le_rfl
  · dsimp only [lam]; rw [dite_eq_right hr]
  · have hL :=
      hw_le (fun r : ↥rcrit ↦ rxPower Ptilde (floorKernel1DC seg r.1)) ⟨Ptilde, fun _ ↦ rfl⟩
    dsimp only [L] at hL; rw [neg_le_neg_iff] at hL
    have h1 : ∑ r ∈ rcrit, lam r * rxPower Ptilde (floorKernel1DC seg r) =
        ∑ r : ↥rcrit, w r * rxPower Ptilde (floorKernel1DC seg r.1) := by
      rw [← Finset.sum_coe_sort rcrit]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [lam]; rw [dite_eq_left r.2]
    rw [h1]; exact hL
  · have hcongr : ∀ r ∈ rcrit, lam r * rxPower Ptilde_star (floorKernel1DC seg r) = lam r * m :=
      fun r hr ↦ by rw [((mem_criticalSet1D_iff seg rxGrid hrx Ptilde_star).mp hr).2, hm_eq]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hlam_sum, one_mul]

/-- Support `\Tilde{\mathcal{E}}(\Tilde{P})` in the parameter interval `[a, b] ⊂ ℝ`. -/
noncomputable def paramSupport1D {room : CuboidRoom} {tx : TransmitRectangle room}
    {seg : LineSegmentAperture tx} (Ptilde : PowerDist (Icc seg.a seg.b)) : Set ℝ :=
  Subtype.val '' (Ptilde : Measure (Icc seg.a seg.b)).support

theorem paramSupport1D_def {room : CuboidRoom} {tx : TransmitRectangle room}
    {seg : LineSegmentAperture tx} (Ptilde : PowerDist (Icc seg.a seg.b)) :
    paramSupport1D Ptilde = Subtype.val '' (Ptilde : Measure (Icc seg.a seg.b)).support := by
  rw [paramSupport1D]

theorem paramSupport1D_subset {room : CuboidRoom} {tx : TransmitRectangle room}
    {seg : LineSegmentAperture tx} (Ptilde : PowerDist (Icc seg.a seg.b)) :
    paramSupport1D Ptilde ⊆ Icc seg.a seg.b := by
  rw [paramSupport1D_def]
  exact Subtype.coe_image_subset (Icc seg.a seg.b) _

/-- Embedded 1D transmit support `\Tilde{\mathcal{E}}(\Tilde{P}) ⊂ \mathcal{L}_a ⊂ ℝ × ℝ`. -/
noncomputable def txSupport1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (Ptilde : PowerDist (Icc seg.a seg.b)) : Set (ℝ × ℝ) :=
  seg.point '' paramSupport1D Ptilde

theorem txSupport1D_def {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (Ptilde : PowerDist (Icc seg.a seg.b)) :
    txSupport1D seg Ptilde = seg.point '' paramSupport1D Ptilde := by
  rw [txSupport1D]

theorem support_map_toCarrier_eq {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (Ptilde : PowerDist (Icc seg.a seg.b)) :
    Subtype.val '' (Ptilde.map seg.toCarrier : Measure tx.carrier).support =
      txSupport1D seg Ptilde := by
  let supp : Set (Icc seg.a seg.b) := (Ptilde : Measure (Icc seg.a seg.b)).support
  let S : Set tx.carrier := seg.toCarrier '' supp
  have hS_closed : IsClosed S :=
    (Measure.isClosed_support.isCompact.image seg.continuous_toCarrier).isClosed
  have hmap_supp : (Ptilde.map seg.toCarrier : Measure tx.carrier).support = S := by
    refine subset_antisymm ?_ ?_
    · have hmeas_eq : (Ptilde.map seg.toCarrier : Measure tx.carrier) S = 1 := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply seg.continuous_toCarrier.measurable hS_closed.measurableSet]
        have hsub : supp ⊆ seg.toCarrier ⁻¹' S := subset_preimage_image seg.toCarrier supp
        have hsupp_one : (Ptilde : Measure (Icc seg.a seg.b)) supp = 1 :=
          (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp
            Measure.measure_compl_support
        exact le_antisymm prob_le_one (hsupp_one ▸ measure_mono hsub)
      have hae : S ∈ ae (Ptilde.map seg.toCarrier : Measure tx.carrier) := by
        rw [mem_ae_iff]
        exact (prob_compl_eq_zero_iff hS_closed.measurableSet).mpr hmeas_eq
      exact Measure.support_subset_of_isClosed hS_closed hae
    · rintro y ⟨t, ht, rfl⟩
      rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq]
      intro V htV hV_open
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply seg.continuous_toCarrier.measurable hV_open.measurableSet]
      dsimp only [supp] at ht
      rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq] at ht
      exact ht (seg.toCarrier ⁻¹' V) htV (hV_open.preimage seg.continuous_toCarrier)
  rw [hmap_supp, txSupport1D_def, paramSupport1D_def, image_image, image_image]
  congr 1
  funext t
  exact seg.toCarrier_val t

theorem txSupport_map_toCarrier_eq {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (Ptilde : PowerDist (Icc seg.a seg.b)) :
    txSupport tx (Ptilde.map seg.toCarrier) = txSupport1D seg Ptilde := by
  rw [txSupport_def, support_map_toCarrier_eq]

private lemma pointwise_of_integral_fBar1DC {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (m : ℝ)
    (Ptilde_star : PowerDist (Icc seg.a seg.b))
    (hle : ∀ Ptilde : PowerDist (Icc seg.a seg.b), rxPower Ptilde (fBar1DC seg rcrit lam) ≤ m)
    (heq : rxPower Ptilde_star (fBar1DC seg rcrit lam) = m) :
    (∀ t ∈ Icc seg.a seg.b, fBar room rcrit lam (seg.point t) ≤ m) ∧
      ∀ t ∈ paramSupport1D Ptilde_star, fBar room rcrit lam (seg.point t) = m := by
  have hpt : ∀ t ∈ Icc seg.a seg.b, fBar room rcrit lam (seg.point t) ≤ m := fun t ht ↦ by
    have hdir := hle (diracDist ⟨t, ht⟩)
    rwa [rxPower_diracDist, fBar1DC_apply] at hdir
  refine ⟨hpt, fun t ht ↦ ?_⟩
  rw [paramSupport1D_def] at ht; obtain ⟨t', ht'_sup, rfl⟩ := ht
  by_contra hne
  have hlt_t' : fBar room rcrit lam (seg.point t'.1) < m := lt_of_le_of_ne (hpt t'.1 t'.2) hne
  let ε : ℝ := (m - fBar room rcrit lam (seg.point t'.1)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let V : Set (Icc seg.a seg.b) := {x : Icc seg.a seg.b | fBar1DC seg rcrit lam x < m - ε}
  have hV_open : IsOpen V := isOpen_lt (fBar1DC seg rcrit lam).continuous continuous_const
  have ht'_V : t' ∈ V := by
    change fBar1DC seg rcrit lam t' < m - ε; rw [fBar1DC_apply]; dsimp only [ε]; linarith
  have hV_pos : 0 < (Ptilde_star : Measure (Icc seg.a seg.b)) V := by
    rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq] at ht'_sup
    exact ht'_sup V ht'_V hV_open
  have hV_real_pos : 0 < (Ptilde_star : Measure (Icc seg.a seg.b)).real V :=
    ENNReal.toReal_pos hV_pos.ne' (measure_ne_top _ _)
  have hg_int : Integrable (fun x : Icc seg.a seg.b ↦ m - fBar1DC seg rcrit lam x)
      (Ptilde_star : Measure (Icc seg.a seg.b)) :=
    (continuous_const.sub (fBar1DC seg rcrit lam).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ε * (Ptilde_star : Measure (Icc seg.a seg.b)).real V ≤
      ∫ x : Icc seg.a seg.b, (m - fBar1DC seg rcrit lam x)
        ∂(Ptilde_star : Measure (Icc seg.a seg.b)) := by
    calc
      ε * (Ptilde_star : Measure (Icc seg.a seg.b)).real V
          = ∫ x : Icc seg.a seg.b, V.indicator (fun _ ↦ ε) x
              ∂(Ptilde_star : Measure (Icc seg.a seg.b)) := by
        rw [integral_indicator_const ε hV_open.measurableSet, smul_eq_mul, mul_comm]
      _ ≤ ∫ x : Icc seg.a seg.b, (m - fBar1DC seg rcrit lam x)
            ∂(Ptilde_star : Measure (Icc seg.a seg.b)) := by
        refine integral_mono ((integrable_const ε).indicator hV_open.measurableSet) hg_int
          fun x ↦ ?_
        by_cases hx : x ∈ V
        · rw [indicator_of_mem hx]
          have hx_lt : fBar1DC seg rcrit lam x < m - ε := hx
          linarith
        · rw [indicator_of_notMem hx]
          have := hpt x.1 x.2
          rw [fBar1DC_apply]
          linarith
  have hint_eq :
      ∫ x : Icc seg.a seg.b, (m - fBar1DC seg rcrit lam x)
        ∂(Ptilde_star : Measure (Icc seg.a seg.b)) = 0 := by
    have hf_int : Integrable (fBar1DC seg rcrit lam) (Ptilde_star : Measure (Icc seg.a seg.b)) :=
      (fBar1DC seg rcrit lam).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const m) hf_int, integral_const, smul_eq_mul, ← rxPower_def, heq]
    simp
  have hpos_prod : 0 < ε * (Ptilde_star : Measure (Icc seg.a seg.b)).real V :=
    mul_pos hε hV_real_pos
  linarith

theorem cor1_necessity_of_optimal_1D {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde_star : PowerDist (Icc seg.a seg.b))
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star) :
    ∃ lam : ℝ × ℝ → ℝ,
      (∀ r, 0 ≤ lam r) ∧
        (∀ r ∉ criticalSet1D seg rxGrid hrx Ptilde_star, lam r = 0) ∧
        (∑ r ∈ criticalSet1D seg rxGrid hrx Ptilde_star, lam r = 1) ∧
        (∀ t ∈ Icc seg.a seg.b,
          fBar room (criticalSet1D seg rxGrid hrx Ptilde_star) lam (seg.point t) ≤
            optimalPowerValue1D seg rxGrid hrx) ∧
        ∀ t ∈ paramSupport1D Ptilde_star,
          fBar room (criticalSet1D seg rxGrid hrx Ptilde_star) lam (seg.point t) =
            optimalPowerValue1D seg rxGrid hrx := by
  obtain ⟨lam, hnonneg, hout, hsum, hub, heq⟩ :=
    exists_saddle_multiplier_1D seg rxGrid hrx Ptilde_star hmax
  have hle : ∀ Ptilde : PowerDist (Icc seg.a seg.b),
      rxPower Ptilde (fBar1DC seg (criticalSet1D seg rxGrid hrx Ptilde_star) lam) ≤
        optimalPowerValue1D seg rxGrid hrx := fun Ptilde ↦ by
    rw [rxPower_fBar1DC, hsum, div_one]; exact hub Ptilde
  have heq' :
      rxPower Ptilde_star (fBar1DC seg (criticalSet1D seg rxGrid hrx Ptilde_star) lam) =
        optimalPowerValue1D seg rxGrid hrx := by
    rw [rxPower_fBar1DC, hsum, div_one]; exact heq
  have hpt := pointwise_of_integral_fBar1DC seg (criticalSet1D seg rxGrid hrx Ptilde_star) lam
    (optimalPowerValue1D seg rxGrid hrx) Ptilde_star hle heq'
  exact ⟨lam, hnonneg, hout, hsum, hpt.1, hpt.2⟩

theorem finite_paramSupport1D_of_optimal {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde_star : PowerDist (Icc seg.a seg.b))
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star) :
    (paramSupport1D Ptilde_star).Finite := by
  obtain ⟨lam, hnonneg, -, hsum, -, hsup⟩ :=
    cor1_necessity_of_optimal_1D seg rxGrid hrx Ptilde_star hmax
  let rcrit := criticalSet1D seg rxGrid hrx Ptilde_star
  let m := optimalPowerValue1D seg rxGrid hrx
  let g : ℝ → ℝ := fun t ↦ fBar room rcrit lam (seg.point t) - m
  have hg : AnalyticOnNhd ℝ g univ :=
    (analyticOnNhd_fBar_lineSegment seg rcrit lam).sub analyticOnNhd_const
  obtain ⟨t₁, ht₁⟩ := exists_fBar_lineSegment_lt seg rcrit lam (fun r _ ↦ hnonneg r)
    (by rw [hsum]; exact zero_lt_one) (optimalPowerValue1D_pos seg rxGrid hrx)
  have hne : ∃ t : ℝ, g t ≠ 0 := ⟨t₁, sub_ne_zero.mpr ht₁.ne⟩
  have hfin_Icc : (Icc seg.a seg.b ∩ {t : ℝ | g t = 0}).Finite :=
    finite_inter_setOf_analytic_eq_zero_of_isCompact hg hne isCompact_Icc
  have hsub : paramSupport1D Ptilde_star ⊆ Icc seg.a seg.b ∩ {t : ℝ | g t = 0} :=
    fun t ht ↦ ⟨paramSupport1D_subset Ptilde_star ht, sub_eq_zero.mpr (hsup t ht)⟩
  exact hfin_Icc.subset hsub

theorem finite_txSupport1D_of_optimal {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde_star : PowerDist (Icc seg.a seg.b))
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star) :
    (txSupport1D seg Ptilde_star).Finite := by
  rw [txSupport1D_def]
  exact (finite_paramSupport1D_of_optimal seg rxGrid hrx Ptilde_star hmax).image seg.point

theorem finite_support_map_toCarrier_of_optimal {room : CuboidRoom}
    {tx : TransmitRectangle room} (seg : LineSegmentAperture tx)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (Ptilde_star : PowerDist (Icc seg.a seg.b))
    (hmax : IsMaxOn (worstFloorPower1D seg rxGrid hrx) Set.univ Ptilde_star) :
    (Ptilde_star.map seg.toCarrier : Measure tx.carrier).support.Finite := by
  have himg :
      (Subtype.val '' (Ptilde_star.map seg.toCarrier : Measure tx.carrier).support).Finite := by
    rw [support_map_toCarrier_eq]
    exact finite_txSupport1D_of_optimal seg rxGrid hrx Ptilde_star hmax
  exact himg.of_finite_image Subtype.val_injective.injOn

/-! ### Non-Vacuity on the Sample Environment -/

theorem exists_sample_optimal_2D_support_nowhereDense_and_null :
    ∃ Pstar : PowerDist sampleAperture.carrier,
      IsMaxOn (worstFloorPower sampleAperture sampleRxGrid sampleRxGrid_nonempty) Set.univ Pstar ∧
        IsNowhereDense (txSupport sampleAperture Pstar) ∧
        IsNowhereDense (Subtype.val ⁻¹' txSupport sampleAperture Pstar :
          Set sampleAperture.carrier) ∧
        (volume : Measure (ℝ × ℝ)) (txSupport sampleAperture Pstar) = 0 := by
  obtain ⟨Pstar, hmax, -⟩ :=
    exists_optimal_power_dist sampleAperture sampleRxGrid sampleRxGrid_nonempty
  exact ⟨Pstar, hmax,
    isNowhereDense_txSupport_of_optimal sampleAperture sampleRxGrid sampleRxGrid_nonempty
      Pstar hmax,
    isNowhereDense_carrier_txSupport_of_optimal sampleAperture sampleRxGrid sampleRxGrid_nonempty
      Pstar hmax,
    volume_txSupport_eq_zero_of_optimal sampleAperture sampleRxGrid sampleRxGrid_nonempty
      Pstar hmax⟩

theorem exists_sample_optimal_1D_support_finite :
    ∃ Ptilde_star : PowerDist (Icc sampleLineSegment.a sampleLineSegment.b),
      IsMaxOn (worstFloorPower1D sampleLineSegment sampleRxGrid sampleRxGrid_nonempty)
        Set.univ Ptilde_star ∧
        (paramSupport1D Ptilde_star).Nonempty ∧
        (paramSupport1D Ptilde_star).Finite ∧
        (txSupport1D sampleLineSegment Ptilde_star).Finite := by
  obtain ⟨Ptilde_star, hmax, -⟩ :=
    exists_optimal_power_dist_1D sampleLineSegment sampleRxGrid sampleRxGrid_nonempty
  have hsupp_ne :
      (Ptilde_star : Measure (Icc sampleLineSegment.a sampleLineSegment.b)).support.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : (Ptilde_star : Measure (Icc sampleLineSegment.a sampleLineSegment.b))
        (Ptilde_star : Measure (Icc sampleLineSegment.a sampleLineSegment.b)).support = 1 :=
      (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp
        Measure.measure_compl_support
    rw [hne, measure_empty] at h1
    exact zero_ne_one h1
  exact ⟨Ptilde_star, hmax,
    by rw [paramSupport1D_def]; exact hsupp_ne.image Subtype.val,
    finite_paramSupport1D_of_optimal sampleLineSegment sampleRxGrid sampleRxGrid_nonempty
      Ptilde_star hmax,
    finite_txSupport1D_of_optimal sampleLineSegment sampleRxGrid sampleRxGrid_nonempty
      Ptilde_star hmax⟩

end Papers.arxiv_2307_02076
