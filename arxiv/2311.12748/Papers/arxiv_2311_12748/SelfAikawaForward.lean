module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Self-Aikawa Characterization on Euclidean Space: Forward Implication

Formalization of Condition (B) and the forward implication (A) $\implies$ (B) of Theorem 2.4
(`\label{t.self_aikawa}`) of *Characterization of the upper Assouad codimension* on $\mathbb{R}^n$:
the lower Aikawa condition with exponent $0 \le \alpha < n$ implies that $\mathrm{dist}(\cdot,
E)^{-\alpha}$ extends to all radii and belongs to Muckenhoupt $A_1 \subset A_\infty$, yielding the
uniform small-subset average condition (B) for all Lebesgue measurable sets $K \subset
\mathbb{R}^n$.

## Main declarations

- `Papers.arxiv_2311_12748.SelfAikawaConditionB`: Condition (B) in Theorem 2.4
  (`\label{t.self_aikawa}`).
- `Papers.arxiv_2311_12748.selfAikawaConditionB_def`: Definitional unfolding of
  `SelfAikawaConditionB`.
- `Papers.arxiv_2311_12748.self_aikawa_forward`: Forward implication (A) $\implies$ (B) of
  Theorem 2.4 (`\label{t.self_aikawa}`) for $0 \le \alpha < n$.

## Source correspondence

- Theorem 2.4 (`\label{t.self_aikawa}`, forward implication `(A) → (B)`):
  `SelfAikawaConditionB`, `selfAikawaConditionB_def`, `self_aikawa_forward`.
-/

public section

namespace Papers.arxiv_2311_12748

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Measure-density condition (B) on `EuclideanSpace ℝ (Fin n)`: uniform smallness of averages of
`1_K(y) / dist(y, E)^α` on balls `ball z R` (`z ∈ E`, `R > 0`) for Lebesgue measurable sets
`K` (`NullMeasurableSet K volume`) of small relative volume. -/
@[expose] def SelfAikawaConditionB (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ E, ∀ R : ℝ, 0 < R →
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), NullMeasurableSet K volume →
        volume (K ∩ Metric.ball z R) ≤ ENNReal.ofReal δ * volume (Metric.ball z R) →
          (⨍⁻ y in Metric.ball z R,
            K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂volume) ≤
            ENNReal.ofReal (ε * R ^ (-α))

/-- Definitional unfolding of `SelfAikawaConditionB`. -/
theorem selfAikawaConditionB_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    SelfAikawaConditionB n E α =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ E, ∀ R : ℝ, 0 < R →
          ∀ K : Set (EuclideanSpace ℝ (Fin n)), NullMeasurableSet K volume →
            volume (K ∩ Metric.ball z R) ≤ ENNReal.ofReal δ * volume (Metric.ball z R) →
              (⨍⁻ y in Metric.ball z R,
                K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂volume) ≤
                ENNReal.ofReal (ε * R ^ (-α))) :=
  rfl

private lemma ennreal_tsum_ofReal_geom {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ENNReal.ofReal (c * r ^ k)) = ENNReal.ofReal (c * (1 - r)⁻¹) := by
  simp_rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hr0]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1), ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]

private lemma exists_nat_dyadic_shell {d R : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∃ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) + 1)) * R ≤ d ∧ d < (2 : ℝ) ^ (-(k : ℝ)) * R := by
  have hR : 0 < R := hd.trans hdR
  have hex : ∃ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) + 1)) * R ≤ d := by
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1) * R) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 d hd).exists; refine ⟨k, hk.le.trans_eq' ?_⟩
    rw [Real.rpow_neg zero_le_two, inv_pow, ← Real.rpow_natCast]; congr 2; push_cast; ring
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hk0 : Nat.find hex with
  | zero => simpa using hdR
  | succ m =>
    have hnot := Nat.find_min hex (m := m) (by omega); push_cast at hnot ⊢; linarith

/-- Measure on `EuclideanSpace ℝ (Fin n)` with density `aikawaWeight E α` relative to Lebesgue
measure `volume`. -/
noncomputable abbrev aikawaMeas (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (aikawaWeight E α)

/-- Lebesgue volume scaling for Euclidean open balls centered at arbitrary points:
`volume (ball x (c * r)) = ENNReal.ofReal (c ^ n) * volume (ball y r)` for `c > 0`. -/
theorem euclidean_volume_ball_mul {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) {c r : ℝ} (hc : 0 < c) :
    volume (ball x (c * r)) = ENNReal.ofReal (c ^ n) * volume (ball y r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x hc r, Measure.addHaar_ball_center volume y,
    Measure.addHaar_ball_center volume 0, finrank_euclideanSpace_fin]

private lemma scale_rpow_ratio {c D R α : ℝ} {n : ℕ} (hc : 0 < c) (hD : 0 < D) (hR : 0 < R) :
    (D / c) ^ (-α) * (D / (c * R)) ^ n =
      c ^ (α - (n : ℝ)) * R ^ (-α) * (D / R) ^ ((n : ℝ) - α) := by
  rw [show D / c = c⁻¹ * D by ring, show D / (c * R) = c⁻¹ * (D / R) by ring,
    Real.mul_rpow (by positivity) hD.le, ← Real.rpow_natCast,
    Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_sub (div_pos hD hR), Real.div_rpow hD.le hR.le,
    Real.rpow_sub hc, Real.inv_rpow hc.le,
    Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv, Real.rpow_neg hR.le,
    Real.rpow_neg hD.le, Real.div_rpow hD.le hR.le]
  have hDα : D ^ α ≠ 0 := (Real.rpow_pos_of_pos hD α).ne'
  have hRα : R ^ α ≠ 0 := (Real.rpow_pos_of_pos hR α).ne'
  have hcn : c ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp [hDα, hRα, hcn]

private lemma aikawa_thickening_integral_le {n : ℕ} {α D R C : ℝ} (hαn : α < n)
    (hD_pos : 0 < D) (hR : 0 < R) (hRD : D ≤ R) (hC : 0 < C)
    {E : Set (Euc n)} {z : Euc n} (hdist_diam : ∀ e ∈ E, dist e z ≤ D)
    (hAik_half : ∀ x ∈ E,
      (⨍⁻ y in ball x (D / 2), aikawaWeight E α y ∂volume) ≤ ENNReal.ofReal (C * (D / 2) ^ (-α))) :
    ∫⁻ y in thickening (D / 4) E, aikawaWeight E α y ∂volume ≤
      ENNReal.ofReal ((9 : ℝ) ^ n * C * (2 : ℝ) ^ (α - (n : ℝ)) * R ^ (-α)) *
        volume (ball z R) := by
  have hDR_pow : (D / R) ^ ((n : ℝ) - α) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hR).mpr hRD) (sub_nonneg.mpr hαn.le)
  let SepF : Set (Finset (Euc n)) :=
    {F | (F : Set (Euc n)) ⊆ E ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → D / 4 ≤ dist x y}
  have hSep_bdd : ∀ F ∈ SepF, F.card ≤ 9 ^ n := fun F hF ↦ by
    have hdisj : ((F : Set (Euc n)).PairwiseDisjoint fun x ↦ ball x (D / 8)) :=
      fun x hx y hy hxy ↦ Metric.ball_disjoint_ball (by linarith [hF.2 x hx y hy hxy])
    have hvol_le : (F.card : ℝ≥0∞) * volume (ball (0 : Euc n) (D / 8)) ≤
        ENNReal.ofReal ((9 : ℝ) ^ n) * volume (ball (0 : Euc n) (D / 8)) := by
      calc (F.card : ℝ≥0∞) * volume (ball (0 : Euc n) (D / 8))
        _ = volume (⋃ x ∈ F, ball x (D / 8)) := by
            rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
            simp [Measure.addHaar_ball_center volume]
        _ ≤ volume (ball z (9 * (D / 8))) := measure_mono <| iUnion₂_subset fun x hx y hy ↦ by
            rw [mem_ball] at hy ⊢; linarith [dist_triangle y x z, hdist_diam x (hF.1 hx)]
        _ = ENNReal.ofReal ((9 : ℝ) ^ n) * volume (ball (0 : Euc n) (D / 8)) :=
            euclidean_volume_ball_mul z 0 (by norm_num)
    have hcard := (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos volume (0 : Euc n) (by positivity)).ne' measure_ball_lt_top.ne).mp hvol_le
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcard
    exact_mod_cast hcard
  obtain ⟨F₀, hF₀, hF₀_max⟩ : ∃ F₀ ∈ SepF, ∀ F ∈ SepF, F.card ≤ F₀.card := by
    have hbdd_card : BddAbove (Finset.card '' SepF) :=
      ⟨9 ^ n, by rintro _ ⟨F, hF, rfl⟩; exact hSep_bdd F hF⟩
    have hne_card : (Finset.card '' SepF).Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F₀, hF₀, hcard_eq⟩ := Nat.sSup_mem hne_card hbdd_card
    exact ⟨F₀, hF₀, fun F hF ↦ hcard_eq ▸ le_csSup hbdd_card ⟨F, hF, rfl⟩⟩
  have hthick_cov : thickening (D / 4) E ⊆ ⋃ x' ∈ F₀, ball x' (D / 2) := by
    intro y hy; obtain ⟨x, hxE, hyx⟩ := mem_thickening_iff.mp hy
    have hex_x' : ∃ x' ∈ F₀, dist x x' < D / 4 := by
      by_contra hfar; push Not at hfar
      have hx_not : x ∉ F₀ := fun hm ↦ by have := hfar x hm; simp at this; linarith
      classical
      have hsub_ins : ((insert x F₀ : Finset (Euc n)) : Set (Euc n)) ⊆ E := by
        rw [Finset.coe_insert]; exact insert_subset hxE hF₀.1
      have hle := hF₀_max (insert x F₀) ⟨hsub_ins, fun a ha b hb hab ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact hfar b hb'
        · rw [dist_comm]; exact hfar a ha'
        · exact hF₀.2 a ha' b hb' hab⟩
      rw [Finset.card_insert_of_notMem hx_not] at hle; omega
    obtain ⟨x', hx', hxx'⟩ := hex_x'
    exact mem_iUnion₂.mpr ⟨x', hx', mem_ball.mpr (by linarith [dist_triangle y x x'])⟩
  have hball_int : ∀ x' ∈ F₀, ∫⁻ y in ball x' (D / 2), aikawaWeight E α y ∂volume ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (α - (n : ℝ)) * R ^ (-α)) *
        volume (ball z R) := fun x' hx' ↦ by
    have h1 := hAik_half x' (hF₀.1 hx')
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul
      (.inl (measure_ball_pos volume x' (half_pos hD_pos)).ne')
      (.inl measure_ball_lt_top.ne)] at h1
    have hvol : volume (ball x' (D / 2)) =
        ENNReal.ofReal ((D / (2 * R)) ^ n) * volume (ball z R) := by
      rw [show D / 2 = (D / (2 * R)) * R by field_simp [hR.ne']]
      exact euclidean_volume_ball_mul x' z (by positivity)
    refine h1.trans (by
      rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc C * (D / 2) ^ (-α) * (D / (2 * R)) ^ n =
            C * ((D / 2) ^ (-α) * (D / (2 * R)) ^ n) := by ring
        _ ≤ C * 2 ^ (α - (n : ℝ)) * R ^ (-α) := by
            rw [scale_rpow_ratio (c := 2) (D := D) (R := R) (α := α) (n := n) two_pos hD_pos hR]
            nlinarith [show 0 ≤ C * (2 : ℝ) ^ (α - (n : ℝ)) * R ^ (-α) by positivity])
  refine ((lintegral_mono_set (by simpa [Set.iUnion_subtype] using hthick_cov)).trans
    ((lintegral_iUnion_le (fun x' : F₀ ↦ ball x'.1 (D / 2)) _).trans_eq
      ((tsum_fintype (fun x' : F₀ ↦ ∫⁻ y in ball x'.1 (D / 2), aikawaWeight E α y ∂volume)).trans
        (Finset.sum_coe_sort F₀
          (fun x' ↦ ∫⁻ y in ball x' (D / 2), aikawaWeight E α y ∂volume))))).trans
    (((Finset.sum_le_sum hball_int).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hcard : (F₀.card : ℝ) ≤ (9 : ℝ) ^ n := by exact_mod_cast hSep_bdd F₀ hF₀
  nlinarith [show 0 ≤ C * (2 : ℝ) ^ (α - (n : ℝ)) * R ^ (-α) by positivity]

private lemma aikawa_inner_ball_integral_le {n : ℕ} {α D R : ℝ} (hα0 : 0 ≤ α) (hαn : α < n)
    (hD_pos : 0 < D) (hR : 0 < R) (hRD : D ≤ R) {E : Set (Euc n)} (hE : E.Nonempty) (z : Euc n) :
    ∫⁻ y in (ball z R \ thickening (D / 4) E) ∩ ball z (D / 4),
      aikawaWeight E α y ∂volume ≤
      ENNReal.ofReal ((4 : ℝ) ^ (α - (n : ℝ)) * R ^ (-α)) * volume (ball z R) := by
  have hDR_pow : (D / R) ^ ((n : ℝ) - α) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hR).mpr hRD) (sub_nonneg.mpr hαn.le)
  have hvol_in : volume (ball z (D / 4)) =
      ENNReal.ofReal ((D / (4 * R)) ^ n) * volume (ball z R) := by
    rw [show D / 4 = (D / (4 * R)) * R by field_simp [hR.ne']]
    exact euclidean_volume_ball_mul z z (by positivity)
  have hpt_in : ∫⁻ y in (ball z R \ thickening (D / 4) E) ∩ ball z (D / 4),
      aikawaWeight E α y ∂volume ≤ ENNReal.ofReal ((D / 4) ^ (-α)) *
        volume ((ball z R \ thickening (D / 4) E) ∩ ball z (D / 4)) :=
    (setLIntegral_mono' ((measurableSet_ball.diff isOpen_thickening.measurableSet).inter
      measurableSet_ball) fun y hy ↦ aikawaWeight_le_ofReal (by positivity)
      (not_lt.mp (by simpa [mem_thickening_iff, ← infDist_lt_iff hE] using hy.1.2)) hα0
      ).trans_eq (setLIntegral_const _ _)
  refine (hpt_in.trans (mul_le_mul_right (measure_mono inter_subset_right) _)).trans ?_
  rw [hvol_in, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [scale_rpow_ratio (c := 4) (D := D) (R := R) (α := α) (n := n) (by norm_num) hD_pos hR]
  nlinarith [show 0 ≤ (4 : ℝ) ^ (α - (n : ℝ)) * R ^ (-α) by positivity]

private lemma aikawa_outer_annuli_integral_le {n : ℕ} {α D R : ℝ} (hα0 : 0 ≤ α) (hαn : α < n)
    (hD_pos : 0 < D) (hR : 0 < R) {E : Set (Euc n)} (hE : E.Nonempty) (z : Euc n)
    (hdist_diam : ∀ e ∈ E, dist e z ≤ D) :
    let r_ann := (2 : ℝ) ^ (α - (n : ℝ))
    let C_ann := (5 : ℝ) ^ α * (2 : ℝ) ^ α * (1 - r_ann)⁻¹
    ∫⁻ y in (ball z R \ thickening (D / 4) E) \ ball z (D / 4), aikawaWeight E α y ∂volume ≤
      ENNReal.ofReal (C_ann * R ^ (-α)) * volume (ball z R) := by
  intro r_ann C_ann
  have hr_ann_lt1 : r_ann < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let A_ann : ℕ → Set (Euc n) := fun k ↦
    ball z ((2 : ℝ) ^ (-(k : ℝ)) * R) \ ball z ((2 : ℝ) ^ (-((k : ℝ) + 1)) * R)
  have hAnn_cov : (ball z R \ thickening (D / 4) E) \ ball z (D / 4) ⊆ ⋃ k : ℕ, A_ann k := by
    rintro y ⟨⟨hyB, _⟩, hy_not_in⟩
    obtain ⟨k, hlo, hhi⟩ := exists_nat_dyadic_shell
      (lt_of_lt_of_le (by positivity) (not_lt.mp hy_not_in)) (mem_ball.mp hyB)
    exact mem_iUnion.mpr ⟨k, mem_ball.mpr hhi, not_lt.mpr hlo⟩
  have hpt_outer : ∀ y ∈ (ball z R \ thickening (D / 4) E) \ ball z (D / 4),
      aikawaWeight E α y ≤ ENNReal.ofReal ((5 : ℝ) ^ α) * (ENNReal.ofReal (dist y z))⁻¹ ^ α := by
    intro y hy
    have hd_ge : D / 4 ≤ infDist y E := not_lt.mp <| by
      simpa [mem_thickening_iff, ← infDist_lt_iff hE] using hy.1.2
    have hyz_le : dist y z ≤ 5 * infDist y E := by
      have : Nonempty E := hE.to_subtype
      have h1 : dist y z ≤ infDist y E + D := sub_le_iff_le_add.mp <| by
        rw [infDist_eq_iInf]
        exact le_ciInf fun e ↦ sub_le_iff_le_add.mpr
          ((dist_triangle y e.1 z).trans (add_le_add_right (hdist_diam e.1 e.2) _))
      linarith
    have hyz_pos : 0 < dist y z := lt_of_lt_of_le (by positivity) (not_lt.mp hy.2)
    calc aikawaWeight E α y ≤ (ENNReal.ofReal (dist y z / 5))⁻¹ ^ α :=
          ENNReal.rpow_le_rpow
            (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))) hα0
      _ = ENNReal.ofReal ((5 : ℝ) ^ α) * (ENNReal.ofReal (dist y z))⁻¹ ^ α := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
            ENNReal.mul_inv (.inl (by norm_num)) (.inl ENNReal.ofReal_ne_top),
            ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv,
            ENNReal.mul_rpow_of_nonneg _ _ hα0, ENNReal.ofReal_rpow_of_pos (by norm_num),
            mul_comm]
  have hAnn_int : ∀ k : ℕ,
      ∫⁻ y in A_ann k, ENNReal.ofReal ((5 : ℝ) ^ α) * (ENNReal.ofReal (dist y z))⁻¹ ^ α ∂volume ≤
        ENNReal.ofReal ((5 : ℝ) ^ α * (2 : ℝ) ^ α * R ^ (-α) * r_ann ^ k) *
          volume (ball z R) := fun k ↦ by
    have hreal_k : (5 : ℝ) ^ α * ((2 : ℝ) ^ (-((k : ℝ) + 1)) * R) ^ (-α) *
        ((2 : ℝ) ^ (-(k : ℝ))) ^ n = (5 : ℝ) ^ α * (2 : ℝ) ^ α * R ^ (-α) * r_ann ^ k := by
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hR.le, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; dsimp [r_ann]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (α - (n : ℝ))), ← Real.rpow_mul zero_le_two,
        show (5 : ℝ) ^ α * ((2 : ℝ) ^ (-((k : ℝ) + 1) * -α) * R ^ (-α)) *
          (2 : ℝ) ^ (-(k : ℝ) * (n : ℝ)) =
          (5 : ℝ) ^ α * ((2 : ℝ) ^ (-((k : ℝ) + 1) * -α) * (2 : ℝ) ^ (-(k : ℝ) * (n : ℝ))) *
            R ^ (-α) by ring, ← Real.rpow_add two_pos]
      have hexp : -((k : ℝ) + 1) * -α + -(k : ℝ) * (n : ℝ) = α + (α - (n : ℝ)) * (k : ℝ) := by
        ring
      rw [hexp, Real.rpow_add two_pos]; ring
    have hpt_k : ∫⁻ y in A_ann k, ENNReal.ofReal ((5 : ℝ) ^ α) *
        (ENNReal.ofReal (dist y z))⁻¹ ^ α ∂volume ≤
        ENNReal.ofReal ((5 : ℝ) ^ α * ((2 : ℝ) ^ (-((k : ℝ) + 1)) * R) ^ (-α)) *
          volume (A_ann k) :=
      (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ by
        rw [ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_right ?_ _
        have hlo : 0 < (2 : ℝ) ^ (-((k : ℝ) + 1)) * R := by positivity
        rw [Real.rpow_neg hlo.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hlo α),
          ← ENNReal.ofReal_rpow_of_pos hlo, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_le_rpow
          (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (not_lt.mp hy.2))) hα0).trans_eq
        (setLIntegral_const _ _)
    refine (hpt_k.trans (mul_le_mul_right (measure_mono Set.sdiff_subset) _)).trans_eq ?_
    rw [euclidean_volume_ball_mul z z (Real.rpow_pos_of_pos two_pos _), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), hreal_k]
  refine ((setLIntegral_mono' ((measurableSet_ball.diff isOpen_thickening.measurableSet).diff
    measurableSet_ball) hpt_outer).trans (lintegral_mono_set hAnn_cov)).trans
    ((lintegral_iUnion_le _ _).trans ((tsum_le_tsum hAnn_int).trans_eq ?_))
  rw [ENNReal.tsum_mul_right, ennreal_tsum_ofReal_geom (by positivity)
    (by dsimp [r_ann]; positivity) hr_ann_lt1]
  congr 2; dsimp [C_ann]; ring

private lemma satisfiesLowerAikawa_forall_radius_euclidean {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (hαn : α < n) {E : Set (Euc n)} (hE : E.Nonempty) (hAik : SatisfiesLowerAikawa volume E α) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ z ∈ E, ∀ R : ℝ, 0 < R →
      (⨍⁻ y in ball z R, aikawaWeight E α y ∂volume) ≤ ENNReal.ofReal (C₁ * R ^ (-α)) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hαn; linarith
  obtain ⟨C, hC, hAik_lt⟩ := hAik
  by_cases hdiam0 : ediam E = 0
  · refine ⟨C, hC, fun z hz R hR ↦ hAik_lt z hz R hR ?_⟩
    rw [scaleBound_def]; split_ifs with h0
    · simp [hdiam0] at h0
    · have huniv_top : ediam (Set.univ : Set (Euc n)) = ⊤ := by
        rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_; lift b to ℝ≥0 using hb.ne
        have : Nontrivial (Euc n) := ⟨⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, 0,
          fun h ↦ by simpa using congr_fun (congr_arg WithLp.ofLp h) ⟨0, hn_pos⟩⟩⟩
        obtain ⟨v, hv⟩ := exists_ne (0 : Euc n); let t := ((b : ℝ) + 1) / dist v 0
        have ht : 0 < t := div_pos (by linarith [NNReal.coe_nonneg b]) (dist_pos.mpr hv)
        calc (b : ℝ≥0∞) < edist (t • v) 0 := by
              rw [edist_dist, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
                ← ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_lt_ofReal_iff (mul_pos ht (norm_pos_iff.mpr hv))]
              dsimp [t]; rw [dist_zero_right, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]; linarith
          _ ≤ ediam (Set.univ : Set (Euc n)) := edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
      rw [huniv_top]; exact ENNReal.ofReal_lt_top
  by_cases hdiam_top : ediam E = ⊤
  · refine ⟨C, hC, fun z hz R hR ↦ hAik_lt z hz R hR ?_⟩
    rw [scaleBound_def]; split_ifs with h0
    · rw [hdiam_top]; exact ENNReal.ofReal_lt_top
    · simp [hdiam0] at h0
  let D := (ediam E).toReal; have hD_pos := ENNReal.toReal_pos hdiam0 hdiam_top
  have hscale_eq : scaleBound E = ENNReal.ofReal D := by
    rw [scaleBound_def]; split_ifs with h0
    · exact (ENNReal.ofReal_toReal hdiam_top).symm
    · simp [hdiam0] at h0
  let r_ann := (2 : ℝ) ^ (α - (n : ℝ))
  have hr_ann_lt1 : r_ann < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_ann := (5 : ℝ) ^ α * (2 : ℝ) ^ α * (1 - r_ann)⁻¹
  let C₁ := C + (9 : ℝ) ^ n * C * (2 : ℝ) ^ (α - (n : ℝ)) + (4 : ℝ) ^ (α - (n : ℝ)) + C_ann
  have hC_ann_pos : 0 < C_ann := by dsimp [C_ann]; positivity [sub_pos.mpr hr_ann_lt1]
  refine ⟨C₁, by dsimp [C₁]; positivity, fun z hz R hR ↦ ?_⟩
  by_cases hRD : R < D
  · refine (hAik_lt z hz R hR (hscale_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hRD)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR.le _)))
    dsimp [C₁]; linarith [show (0 : ℝ) < (9 : ℝ) ^ n * C * (2 : ℝ) ^ (α - (n : ℝ)) +
      (4 : ℝ) ^ (α - (n : ℝ)) + C_ann by positivity]
  push Not at hRD
  have hdist_diam : ∀ e ∈ E, dist e z ≤ D := fun e he ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff hD_pos.le, ← edist_dist, ENNReal.ofReal_toReal hdiam_top]
    exact edist_le_ediam_of_mem he hz
  have hAik_half : ∀ x ∈ E,
      (⨍⁻ y in ball x (D / 2), aikawaWeight E α y ∂volume) ≤
        ENNReal.ofReal (C * (D / 2) ^ (-α)) := fun x hx ↦
    hAik_lt x hx (D / 2) (half_pos hD_pos)
      (hscale_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr (half_lt_self hD_pos))
  have hint_thick := aikawa_thickening_integral_le hαn hD_pos hR hRD hC hdist_diam hAik_half
  have hint_inner := aikawa_inner_ball_integral_le hα0 hαn hD_pos hR hRD hE z
  have hint_outer := aikawa_outer_annuli_integral_le hα0 hαn hD_pos hR hE z hdist_diam
  rw [setLAverage_eq]; refine ENNReal.div_le_of_le_mul ?_
  have hthick_m : MeasurableSet (thickening (D / 4) E) := isOpen_thickening.measurableSet
  have hsplit1 : ∫⁻ y in ball z R, aikawaWeight E α y ∂volume ≤
      (∫⁻ y in thickening (D / 4) E, aikawaWeight E α y ∂volume) +
        ∫⁻ y in ball z R \ thickening (D / 4) E, aikawaWeight E α y ∂volume := by
    rw [← lintegral_add_compl (aikawaWeight E α) hthick_m,
      Measure.restrict_restrict hthick_m, Measure.restrict_restrict hthick_m.compl,
      inter_comm (thickening (D / 4) E)ᶜ (ball z R), ← Set.sdiff_eq]
    exact add_le_add_left (lintegral_mono_set inter_subset_left) _
  have hsplit2 : ∫⁻ y in ball z R \ thickening (D / 4) E, aikawaWeight E α y ∂volume =
      (∫⁻ y in (ball z R \ thickening (D / 4) E) ∩ ball z (D / 4), aikawaWeight E α y ∂volume) +
      ∫⁻ y in (ball z R \ thickening (D / 4) E) \ ball z (D / 4), aikawaWeight E α y ∂volume := by
    rw [← lintegral_add_compl (aikawaWeight E α) measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball.compl,
      inter_comm (ball z (D / 4)), inter_comm (ball z (D / 4))ᶜ, ← Set.sdiff_eq]
  refine (hsplit1.trans (add_le_add hint_thick
    (hsplit2 ▸ add_le_add hint_inner hint_outer))).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  dsimp [C₁]; nlinarith [Real.rpow_nonneg hR.le (-α)]

private lemma isMuckenhouptInfty_inv_infDist_rpow_of_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    {E : Set (Euc n)} (hE : E.Nonempty) (hAik : SatisfiesLowerAikawa volume E α) :
    IsMuckenhouptInfty volume (aikawaWeight E α) := by
  obtain ⟨C₁, _, hAik_all⟩ := satisfiesLowerAikawa_forall_radius_euclidean hα.le hαn hE hAik
  have ⟨z₀, hz₀⟩ := hE
  have hcl_null : volume (closure E) = 0 := by
    have huniv : closure E = ⋃ k : ℕ, ball z₀ ((k : ℝ) + 1) ∩ closure E := by
      ext y; simp only [mem_iUnion, mem_inter_iff, mem_ball]
      exact ⟨fun hy ↦ let ⟨k, hk⟩ := exists_nat_gt (dist y z₀); ⟨k, by linarith, hy⟩,
        fun ⟨_, _, hy⟩ ↦ hy⟩
    rw [huniv]; refine measure_iUnion_null fun k ↦ ?_
    let Rk := (k : ℝ) + 1; have hRk : 0 < Rk := by dsimp [Rk]; positivity
    have hAvg := hAik_all z₀ hz₀ Rk hRk
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl (measure_ball_pos volume z₀ hRk).ne')
      (.inl measure_ball_lt_top.ne)] at hAvg
    have hint_fin : ∫⁻ y in ball z₀ Rk, aikawaWeight E α y ∂volume < ∞ :=
      hAvg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    by_contra hpos
    have htop_int : ∫⁻ y in ball z₀ Rk ∩ closure E, aikawaWeight E α y ∂volume = ∞ := by
      refine le_antisymm le_top ?_; rw [← ENNReal.top_mul hpos, ← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_ball.inter isClosed_closure.measurableSet)
        fun y hy ↦ ?_
      rw [aikawaWeight_apply, infDist_zero_of_mem_closure hy.2, ENNReal.ofReal_zero,
        ENNReal.inv_zero, ENNReal.top_rpow_of_pos hα]
    exact not_top_lt ((htop_int ▸ lintegral_mono_set inter_subset_left).trans_lt hint_fin)
  let C₂ :=
    Real.toNNReal (max ((2 : ℝ) ^ α) ((6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * (4 : ℝ) ^ α))
  refine (isMuckenhouptOne_iff.mpr ⟨(aikawaWeight_measurable E α).aemeasurable,
    aikawaWeight_ae_pos_lt_top hα.le hE hcl_null, C₂, ?_⟩).isMuckenhouptInfty
  rw [isMuckenhouptOneWith_iff]; filter_upwards [compl_mem_ae_iff.mpr hcl_null] with x hx
  have hd_pos := (infDist_pos_iff_notMem_closure hE).mp hx
  have hwx_eq := aikawaWeight_eq_ofReal hd_pos (α := α)
  have hhalf_eq : (infDist x E / 2) ^ (-α) = (2 : ℝ) ^ α * (infDist x E) ^ (-α) := by
    rw [show infDist x E / 2 = 2⁻¹ * infDist x E by ring, Real.mul_rpow (by positivity) hd_pos.le,
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  have hquarter_eq : (infDist x E / 4) ^ (-α) = (4 : ℝ) ^ α * (infDist x E) ^ (-α) := by
    rw [show infDist x E / 4 = 4⁻¹ * infDist x E by ring, Real.mul_rpow (by positivity) hd_pos.le,
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.mp hxy)
  simp only [eNorm_eq_self]
  by_cases hr_small : r ≤ infDist x E / 4
  · rw [setLAverage_eq]; refine ENNReal.div_le_of_le_mul ?_
    refine (setLIntegral_mono' measurableSet_ball fun u hu ↦ ?_).trans_eq
      (setLIntegral_const _ _)
    have hdu : infDist x E / 2 ≤ infDist u E := by
      have htri : infDist x E ≤ dist x u + infDist u E :=
        Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)
      rw [dist_comm] at htri
      linarith [dist_triangle u y x, dist_comm y x, mem_ball.mp hu, mem_ball.mp hxy]
    calc aikawaWeight E α u ≤ ENNReal.ofReal ((infDist x E / 2) ^ (-α)) :=
          aikawaWeight_le_ofReal (by positivity) hdu hα.le
      _ ≤ (C₂ : ℝ≥0∞) * aikawaWeight E α x := by
          rw [hhalf_eq,
            show (C₂ : ℝ≥0∞) = ENNReal.ofReal
              (max ((2 : ℝ) ^ α) ((6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * (4 : ℝ) ^ α)) from rfl,
            hwx_eq, ← ENNReal.ofReal_mul (le_max_of_le_left (by positivity))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hd_pos.le _))
  · push Not at hr_small
    obtain ⟨z, hzE, hxz⟩ := (infDist_lt_iff hE).mp (by linarith : infDist x E < 4 * r)
    have hsub_ball : ball y r ⊆ ball z (6 * r) := fun u hu ↦ by
      rw [mem_ball] at hu ⊢
      linarith [dist_triangle u y z, dist_triangle y x z, dist_comm y x, mem_ball.mp hxy]
    have hr_pow_le : r ^ (-α) ≤ (4 : ℝ) ^ α * (infDist x E) ^ (-α) := by
      rw [← hquarter_eq, Real.rpow_neg hr_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
        (Real.rpow_le_rpow (by positivity) hr_small.le hα.le)
    calc ⨍⁻ u in ball y r, aikawaWeight E α u ∂volume
      _ ≤ ENNReal.ofReal ((6 : ℝ) ^ n) * ⨍⁻ u in ball z (6 * r), aikawaWeight E α u ∂volume := by
          rw [setLAverage_eq, setLAverage_eq, euclidean_volume_ball_mul z y (by norm_num),
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
              (.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              ENNReal.ofReal_ne_top, one_mul]
          exact mul_le_mul_right (lintegral_mono_set hsub_ball) _
      _ ≤ ENNReal.ofReal ((6 : ℝ) ^ n) * ENNReal.ofReal (C₁ * (6 * r) ^ (-α)) :=
          mul_le_mul_right (hAik_all z hzE (6 * r) (by positivity)) _
      _ ≤ (C₂ : ℝ≥0∞) * aikawaWeight E α x := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hr_pos.le,
            show (C₂ : ℝ≥0∞) = ENNReal.ofReal
              (max ((2 : ℝ) ^ α) ((6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * (4 : ℝ) ^ α)) from rfl,
            hwx_eq, ← ENNReal.ofReal_mul (le_max_of_le_left (by positivity))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul := mul_le_mul_of_nonneg_left hr_pow_le
            (show 0 ≤ (6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) by positivity)
          calc (6 : ℝ) ^ n * (C₁ * ((6 : ℝ) ^ (-α) * r ^ (-α)))
            _ = (6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * r ^ (-α) := by ring
            _ ≤ (6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * ((4 : ℝ) ^ α * infDist x E ^ (-α)) := hmul
            _ = ((6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * (4 : ℝ) ^ α) * infDist x E ^ (-α) := by ring
            _ ≤ max ((2 : ℝ) ^ α) ((6 : ℝ) ^ n * C₁ * (6 : ℝ) ^ (-α) * (4 : ℝ) ^ α) *
                  infDist x E ^ (-α) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _)

/-- Forward implication `(A) → (B)` of the Euclidean self-Aikawa characterization: if `E ⊂ ℝ^n` is
nonempty and satisfies the lower Aikawa condition with exponent `0 ≤ α < n`, then `E` satisfies
`SelfAikawaConditionB n E α`. -/
theorem self_aikawa_forward {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hαn : α < n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : E.Nonempty)
    (hAik : SatisfiesLowerAikawa volume E α) :
    SelfAikawaConditionB n E α := by
  rw [selfAikawaConditionB_def]
  rcases eq_or_lt_of_le hα0 with rfl | hα
  · refine fun ε hε ↦ ⟨ε, hε, fun z _ R _ K hK hK_vol ↦ ?_⟩
    obtain ⟨K', hK'_sub, hK'_meas, hK'_ae⟩ := hK.exists_measurable_subset_ae_eq
    have hK'_vol : volume (K' ∩ ball z R) ≤ ENNReal.ofReal ε * volume (ball z R) :=
      (measure_mono (inter_subset_inter_left _ hK'_sub)).trans hK_vol
    have hind_eq : (⨍⁻ y in ball z R,
        K.indicator (fun y ↦ (ENNReal.ofReal (infDist y E))⁻¹ ^ (0 : ℝ)) y ∂volume) =
        ⨍⁻ y in ball z R, K'.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
      simp only [ENNReal.rpow_zero]
      rw [setLAverage_eq, setLAverage_eq]
      congr 1
      exact lintegral_congr_ae (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set hK'_ae.symm))
    rw [hind_eq, neg_zero, Real.rpow_zero, mul_one, setLAverage_eq]
    have hint_le : ∫⁻ y in ball z R, K'.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume ≤
        volume (K' ∩ ball z R) := by
      rw [lintegral_indicator hK'_meas, Measure.restrict_restrict hK'_meas, setLIntegral_one]
    exact (ENNReal.div_le_div_right hint_le _).trans (ENNReal.div_le_of_le_mul hK'_vol)
  · obtain ⟨C₁, _, hAik_all⟩ := satisfiesLowerAikawa_forall_radius_euclidean hα.le hαn hE hAik
    obtain ⟨C_cf, δ_cf, _, hδ_cf, hcf⟩ :=
      (isMuckenhouptInfty_inv_infDist_rpow_of_pos hα hαn hE hAik).exists_subset_bound
    intro ε hε; let denom := (C_cf : ℝ) * C₁ + 1; let δ := (ε / denom) ^ (1 / δ_cf)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by dsimp [denom]; positivity) _
    refine ⟨δ, hδ_pos, fun z hz R hR K hK hK_vol ↦ ?_⟩
    obtain ⟨K', hK'_sub, hK'_meas, hK'_ae⟩ := hK.exists_measurable_subset_ae_eq
    have hK'_vol : volume (K' ∩ ball z R) ≤ ENNReal.ofReal δ * volume (ball z R) :=
      (measure_mono (inter_subset_inter_left _ hK'_sub)).trans hK_vol
    have hind_eq : (⨍⁻ y in ball z R,
        K.indicator (fun y ↦ (ENNReal.ofReal (infDist y E))⁻¹ ^ α) y ∂volume) =
        ⨍⁻ y in ball z R,
          K'.indicator (fun y ↦ (ENNReal.ofReal (infDist y E))⁻¹ ^ α) y ∂volume := by
      rw [setLAverage_eq, setLAverage_eq]
      congr 1
      exact lintegral_congr_ae (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set hK'_ae.symm))
    rw [hind_eq, setLAverage_eq, lintegral_indicator hK'_meas, Measure.restrict_restrict hK'_meas,
      ← withDensity_apply _ (hK'_meas.inter measurableSet_ball)]
    have hνB_le : aikawaMeas n E α (ball z R) ≤
        ENNReal.ofReal (C₁ * R ^ (-α)) * volume (ball z R) := by
      have hAvg := hAik_all z hz R hR
      rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl (measure_ball_pos volume z hR).ne')
        (.inl measure_ball_lt_top.ne)] at hAvg
      rwa [withDensity_apply _ measurableSet_ball]
    by_cases hνB0 : aikawaMeas n E α (ball z R) = 0
    · have hK0 : aikawaMeas n E α (K' ∩ ball z R) = 0 :=
        le_antisymm (hνB0 ▸ measure_mono inter_subset_right) zero_le
      change aikawaMeas n E α (K' ∩ ball z R) / volume (ball z R) ≤ _
      rw [hK0, ENNReal.zero_div]; exact zero_le
    · have hνB_top : aikawaMeas n E α (ball z R) ≠ ⊤ :=
        (hνB_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)).ne
      have hνK_le := (ENNReal.div_le_iff_le_mul (.inl hνB0) (.inl hνB_top)).mp <|
        (hcf z hR (hK'_meas.inter measurableSet_ball) inter_subset_right).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul hK'_vol) hδ_cf.le) _)
      have hprod_le : (C_cf : ℝ≥0∞) * ENNReal.ofReal δ ^ δ_cf *
          ENNReal.ofReal (C₁ * R ^ (-α)) ≤ ENNReal.ofReal (ε * R ^ (-α)) := by
        rw [ENNReal.ofReal_rpow_of_pos hδ_pos,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C_cf),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : δ ^ δ_cf = ε / denom := by
          simp only [δ]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_cf.ne', Real.rpow_one]
        rw [h1]
        have h2 : (C_cf : ℝ) * (ε / denom) * C₁ ≤ ε := by
          have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
          calc (C_cf : ℝ) * (ε / denom) * C₁
            _ = ε * (((C_cf : ℝ) * C₁) / denom) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one hdenom_pos).mpr (by dsimp only [denom]; linarith)) hε.le
            _ = ε := mul_one ε
        nlinarith [Real.rpow_nonneg hR.le (-α)]
      refine ENNReal.div_le_of_le_mul (hνK_le.trans ((mul_le_mul_right hνB_le _).trans ?_))
      rw [← mul_assoc]; exact mul_le_mul_left hprod_le _

end Papers.arxiv_2311_12748
