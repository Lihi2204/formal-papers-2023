module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04023.Monotonicity

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Independent `p`-Thinning of Marked Poisson Point Configurations

Formalizes independent vertex $p$-thinning `thinConfig` of a marked Poisson point configuration via
i.i.d. uniform retention marks $T : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ indexed by
`indexOfPt`, proves Borel measurability `measurable_thinConfig`, and proves the distributional
identity `(poissonConfigMeasure lam' ν).prod P_T |>.map thinConfig = poissonConfigMeasure lam ν`
for $0 < \lambda < \lambda'$ and $p = \lambda / \lambda'$ via the Poisson Laplace characterization
(`isPoissonRandomMeasure_of_laplaceFunctional`), supporting Section 3 (Lemma 2) of Emmanuel Jacob,
*Only long edges can erase the subcritical annulus-crossing phase of weight-dependent random
connection models* (`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.thinConfig`, `Papers.arxiv_2311_04023.pts_thinConfig`,
  `Papers.arxiv_2311_04023.measurable_thinConfig`: vertex $p$-thinning of a marked point
  configuration and its Borel measurability.
- `Papers.arxiv_2311_04023.map_thinConfig_poissonConfigMeasure`: distributional equality between
  independent $(\lambda / \lambda')$-thinning of $\mathrm{PPP}(\lambda')$ and
  $\mathrm{PPP}(\lambda)$.

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Section 3, proof of Lemma `lem:H_does_not_depend_on_lambda`, `arXiv:2311.04023v3`):
  - Independent vertex retention coupling with probability $p = \lambda / \lambda'$: `thinConfig`,
    `map_thinConfig_poissonConfigMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Independent `p`-thinning configuration and measurability -/

/-- Independent $p$-thinning of a marked point configuration $\xi$ using retention variables
$T : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ indexed by `indexOfPt ξ`: keeps each
$\mathbf{x} \in \xi.\mathrm{pts}$ iff $T(\mathrm{indexOfPt}\;\xi\;\mathbf{x}) < p$. -/
def thinConfig {d : ℕ} (p : ℝ) (ξ : MarkedConfig d) (T : (ℕ × ℕ) → ℝ) : MarkedConfig d where
  pts := {x ∈ ξ.pts | T (indexOfPt ξ x) < p}
  isLocallyFinite := ξ.isLocallyFinite.subset fun _ hx ↦ hx.1

/-- Underlying point set of `thinConfig`. -/
@[simp]
theorem pts_thinConfig {d : ℕ} (p : ℝ) (ξ : MarkedConfig d) (T : (ℕ × ℕ) → ℝ) :
    (thinConfig p ξ T).pts = {x ∈ ξ.pts | T (indexOfPt ξ x) < p} := (rfl)

/-- Joint Borel measurability of `(ξ, T) ↦ thinConfig p ξ T`. -/
theorem measurable_thinConfig {d : ℕ} (p : ℝ) :
    Measurable (fun q : MarkedConfig d × ((ℕ × ℕ) → ℝ) ↦ thinConfig p q.1 q.2) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let term : (ℕ × ℕ) → (MarkedConfig d × ((ℕ × ℕ) → ℝ)) → ℝ≥0∞ := fun idx q ↦
    if (ptOfShellRank d idx q.1).isSome ∧ selPt d idx q.1 ∈ Λ ∧ q.2 idx < p then 1 else 0
  have hterm_meas (idx : ℕ × ℕ) : Measurable (term idx) := by
    have hm_some : MeasurableSet {q : MarkedConfig d × ((ℕ × ℕ) → ℝ) |
        (ptOfShellRank d idx q.1).isSome} :=
      (measurableSet_isSome_ptOfShellRank d idx).preimage measurable_fst
    have hm_sel : MeasurableSet {q : MarkedConfig d × ((ℕ × ℕ) → ℝ) |
        selPt d idx q.1 ∈ Λ} :=
      hΛm.preimage ((measurable_selPt d idx).comp measurable_fst)
    have hm_T : MeasurableSet {q : MarkedConfig d × ((ℕ × ℕ) → ℝ) | q.2 idx < p} :=
      measurableSet_lt ((measurable_pi_apply idx).comp measurable_snd) measurable_const
    exact measurable_const.ite (hm_some.inter (hm_sel.inter hm_T)) measurable_const
  have hsum_meas : Measurable fun q : MarkedConfig d × ((ℕ × ℕ) → ℝ) ↦
      ∑' idx : ℕ × ℕ, term idx q := Measurable.tsum hterm_meas
  have hcard_eq : ∀ q : MarkedConfig d × ((ℕ × ℕ) → ℝ),
      (((thinConfig p q.1 q.2).pts ∩ Λ).ncard : ℝ≥0∞) = ∑' idx : ℕ × ℕ, term idx q := by
    rintro ⟨ξ, T⟩
    let S : Set (MarkedPoint d) := (thinConfig p ξ T).pts ∩ Λ
    have hS_fin : S.Finite := (thinConfig p ξ T).finite_inter hΛb
    let idxPred : Set (ℕ × ℕ) :=
      {idx : ℕ × ℕ | (ptOfShellRank d idx ξ).isSome ∧ selPt d idx ξ ∈ Λ ∧ T idx < p}
    let eS : S ≃ idxPred :=
      { toFun := fun x ↦ ⟨indexOfPt ξ x.1, by
          have hxξ : x.1 ∈ ξ.pts := x.2.1.1
          have hsx := ptOfShellRank_indexOfPt hxξ
          exact ⟨Option.isSome_some ▸ congrArg Option.isSome hsx,
            (selPt_of_ptOfShellRank_eq_some hsx).symm ▸ x.2.2, x.2.1.2⟩⟩
        invFun := fun idx ↦ ⟨selPt d idx.1 ξ, by
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp idx.2.1
          obtain ⟨hxξ, hxi⟩ := ptOfShellRank_eq_some_iff.mp hx
          have hs := selPt_of_ptOfShellRank_eq_some hx
          exact ⟨⟨hs ▸ hxξ, (hs.symm ▸ hxi.symm) ▸ idx.2.2.2⟩, idx.2.2.1⟩⟩
        left_inv := fun x ↦ Subtype.ext (selPt_of_ptOfShellRank_eq_some
          (ptOfShellRank_indexOfPt x.2.1.1))
        right_inv := fun idx ↦ Subtype.ext (by
          dsimp only
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp idx.2.1
          obtain ⟨_, hxi⟩ := ptOfShellRank_eq_some_iff.mp hx
          rw [selPt_of_ptOfShellRank_eq_some hx, hxi]) }
    have : Finite S := hS_fin
    have : Fintype S := Fintype.ofFinite S
    have : Fintype idxPred := Fintype.ofEquiv S eS
    have hterm_ind (idx : ℕ × ℕ) :
        term idx (ξ, T) = idxPred.indicator (fun _ ↦ (1 : ℝ≥0∞)) idx := by
      dsimp only [term, idxPred]
      rw [indicator_apply]
      simp only [mem_ofPred_eq]
    have hts : (∑' idx : ℕ × ℕ, term idx (ξ, T)) = ∑' _ : idxPred, (1 : ℝ≥0∞) := by
      simp_rw [hterm_ind]
      exact (tsum_subtype idxPred (fun _ ↦ (1 : ℝ≥0∞))).symm
    rw [hts, ← eS.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_of_subtype hS_fin.toFinset (fun _ ↦ hS_fin.mem_toFinset),
      ← Set.ncard_coe_finset, Finite.coe_toFinset]
  intro s _
  have hcnt : ((Nat.cast : ℕ → ℝ≥0∞) '' s).Countable := (Set.to_countable s).image _
  convert hsum_meas hcnt.measurableSet using 1
  ext q
  simp only [mem_preimage, ← hcard_eq q, mem_image, Nat.cast_inj, exists_eq_right]

/-! ### 2. Counting-measure and Laplace functional identities -/

/-- Counting-measure integral identity over `ptOfShellRank d idx ξ` for `ξ.toMeasure`. -/
private lemma lintegral_toMeasure_eq_tsum_ptOfShellRank {d : ℕ} (ξ : MarkedConfig d)
    {F : MarkedPoint d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂ξ.toMeasure =
      ∑' idx : ℕ × ℕ, match ptOfShellRank d idx ξ with | none => 0 | some x => F x := by
  rw [ξ.lintegral_toMeasure hF]
  let G : ℕ × ℕ → ℝ≥0∞ := fun idx ↦ match ptOfShellRank d idx ξ with | none => 0 | some x => F x
  have hsub : Function.support G ⊆ range (fun x : ξ.pts ↦ indexOfPt ξ x.1) := by
    intro idx hne
    by_contra hnot
    have hnone : ptOfShellRank d idx ξ = none := ptOfShellRank_eq_none_iff.mpr fun x hx hidx ↦
      hnot ⟨⟨x, hx⟩, hidx⟩
    exact hne (by simp [G, hnone])
  rw [← tsum_subtype_eq_of_support_subset hsub]
  let e : ξ.pts ≃ ↑(range (fun x : ξ.pts ↦ indexOfPt ξ x.1)) :=
    Equiv.ofBijective (fun x ↦ ⟨indexOfPt ξ x.1, mem_range_self x⟩)
      ⟨fun a b h ↦ Subtype.ext (injOn_indexOfPt ξ a.2 b.2 (congrArg Subtype.val h)),
       fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  change F x.1 = G (indexOfPt ξ x.1)
  dsimp only [G]
  rw [ptOfShellRank_indexOfPt x.2]

/-- Counting-measure integral identity over `ptOfShellRank d idx ξ` for
`(thinConfig p ξ T).toMeasure`. -/
private lemma lintegral_thinConfig_toMeasure_eq_tsum {d : ℕ} (p : ℝ) (ξ : MarkedConfig d)
    (T : (ℕ × ℕ) → ℝ) {F : MarkedPoint d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(thinConfig p ξ T).toMeasure =
      ∑' idx : ℕ × ℕ, match ptOfShellRank d idx ξ with
        | none => 0 | some x => if T idx < p then F x else 0 := by
  rw [(thinConfig p ξ T).lintegral_toMeasure hF]
  let G : ℕ × ℕ → ℝ≥0∞ := fun idx ↦ match ptOfShellRank d idx ξ with
    | none => 0 | some x => if T idx < p then F x else 0
  have hsub : Function.support G ⊆
      range (fun x : (thinConfig p ξ T).pts ↦ indexOfPt ξ x.1) := by
    intro idx hne
    by_contra hnot
    cases hpt : ptOfShellRank d idx ξ with
    | none => exact hne (by simp [G, hpt])
    | some x =>
      obtain ⟨hxξ, hxi⟩ := ptOfShellRank_eq_some_iff.mp hpt
      have hlt : T idx < p := by
        by_contra hge
        exact hne (by simp [G, hpt, hge])
      exact hnot ⟨⟨x, hxξ, hxi.symm ▸ hlt⟩, hxi⟩
  rw [← tsum_subtype_eq_of_support_subset hsub]
  let e : (thinConfig p ξ T).pts ≃
      ↑(range (fun x : (thinConfig p ξ T).pts ↦ indexOfPt ξ x.1)) :=
    Equiv.ofBijective (fun x ↦ ⟨indexOfPt ξ x.1, mem_range_self x⟩)
      ⟨fun a b h ↦ Subtype.ext (injOn_indexOfPt ξ a.2.1 b.2.1 (congrArg Subtype.val h)),
       fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  change F x.1 = G (indexOfPt ξ x.1)
  dsimp only [G]
  rw [ptOfShellRank_indexOfPt x.2.1]
  have hTx : T (indexOfPt ξ x.1) < p := x.2.2
  simp [hTx]

/-- Single-point Laplace integral under `μ₀ = volume.restrict (Ioo 0 1)` for Bernoulli retention
probability `p ∈ (0, 1)`. -/
private lemma lintegral_expNeg_ite_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ≥0∞) :
    ∫⁻ t : ℝ, (ENNReal.expNeg (if t < p then c else 0) : ℝ≥0∞)
        ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - p * (1 - ((ENNReal.expNeg c : ℝ≥0) : ℝ))) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have heq : (fun t : ℝ ↦ (ENNReal.expNeg (if t < p then c else 0) : ℝ≥0∞)) =
      fun t ↦ (Iio p).indicator (fun _ ↦ (ENNReal.expNeg c : ℝ≥0∞)) t +
        (Iio p)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
    ext t
    by_cases ht : t < p
    · have hnot : t ∉ (Iio p)ᶜ := not_not.mpr ht
      rw [ite_eq_left ht, indicator_of_mem ht, indicator_of_notMem hnot, add_zero]
    · have hmem : t ∈ (Iio p)ᶜ := ht
      rw [ite_eq_right ht, indicator_of_notMem ht, indicator_of_mem hmem, zero_add,
        ENNReal.expNeg_zero, ENNReal.coe_one]
  rw [heq, lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const measurableSet_Iio.compl]
  have h1 : μ₀ (Iio p) = ENNReal.ofReal p := by
    rw [Measure.restrict_apply measurableSet_Iio, show Iio p ∩ Ioo 0 1 = Ioo 0 p by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
      · rintro ⟨htp, ht0, _⟩; exact ⟨ht0, htp⟩
      · rintro ⟨ht0, htp⟩; exact ⟨htp, ht0, htp.trans hp1⟩,
      Real.volume_Ioo, sub_zero]
  have h2 : μ₀ (Iio p)ᶜ = ENNReal.ofReal (1 - p) := by
    rw [Measure.restrict_apply measurableSet_Iio.compl, show (Iio p)ᶜ ∩ Ioo 0 1 = Ico p 1 by
      ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Iio, not_lt, mem_Ico, mem_Ioo]
      constructor
      · rintro ⟨hpt, _, ht1⟩; exact ⟨hpt, ht1⟩
      · rintro ⟨hpt, ht1⟩; exact ⟨hpt, hp0.trans_le hpt, ht1⟩,
      Real.volume_Ico]
  rw [h1, h2, one_mul, ← ENNReal.ofReal_coe_nnreal]
  have h01 : 0 ≤ ((ENNReal.expNeg c : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  rw [← ENNReal.ofReal_mul h01,
    ← ENNReal.ofReal_add (mul_nonneg h01 hp0.le) (sub_nonneg.mpr hp1.le)]
  congr 1
  ring

/-- Auxiliary `g_p(u) = -log(1 - p(1 - exp(-u)))` used to express the Laplace functional of a
`p`-thinned Poisson point process. -/
private def thinTestTransform (p : ℝ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log (1 - p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ))))

private lemma measurable_thinTestTransform (p : ℝ) : Measurable (thinTestTransform p) := by
  have hm_exp : Measurable fun u : ℝ≥0∞ ↦ ((ENNReal.expNeg u : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.measurable.comp ENNReal.measurable_expNeg
  have hm_arg : Measurable fun u : ℝ≥0∞ ↦
      1 - p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ)) :=
    measurable_const.sub (measurable_const.mul (measurable_const.sub hm_exp))
  exact ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp hm_arg).neg)

private lemma expNeg_thinTestTransform {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ≥0∞) :
    (ENNReal.expNeg (thinTestTransform p u) : ℝ≥0∞) =
      ENNReal.ofReal (1 - p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ))) := by
  let v : ℝ := 1 - p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ))
  have hexp_le : ((ENNReal.expNeg u : ℝ≥0) : ℝ) ≤ 1 := by
    exact_mod_cast ENNReal.expNeg_le_one u
  have hexp_ge : 0 ≤ ((ENNReal.expNeg u : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hv_lo : 0 < 1 - p := sub_pos.mpr hp1
  have hv_ge : 1 - p ≤ v := by dsimp only [v]; nlinarith
  have hv_le : v ≤ 1 := by dsimp only [v]; nlinarith
  have hv_pos : 0 < v := hv_lo.trans_le hv_ge
  have hneglog_nn : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos hv_pos.le hv_le)
  let r_log : ℝ≥0 := ⟨-Real.log v, hneglog_nn⟩
  have hlog_eq : thinTestTransform p u = (r_log : ℝ≥0∞) := by
    dsimp only [thinTestTransform, r_log, v]
    exact ENNReal.ofReal_eq_coe_nnreal hneglog_nn
  rw [hlog_eq, ENNReal.expNeg_coe]
  have hexp_v : Real.exp (-(r_log : ℝ)) = v := by
    change Real.exp (-(-Real.log v)) = v
    rw [neg_neg, Real.exp_log hv_pos]
  rw [hexp_v]
  rfl

private lemma one_sub_expNeg_thinTestTransform {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ≥0∞) :
    1 - (ENNReal.expNeg (thinTestTransform p u) : ℝ≥0∞) =
      ENNReal.ofReal p * (1 - (ENNReal.expNeg u : ℝ≥0∞)) := by
  rw [expNeg_thinTestTransform hp0 hp1 u]
  let v : ℝ := 1 - p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ))
  have hexp_le : ((ENNReal.expNeg u : ℝ≥0) : ℝ) ≤ 1 := by
    exact_mod_cast ENNReal.expNeg_le_one u
  have hexp_ge : 0 ≤ ((ENNReal.expNeg u : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hv_nn : 0 ≤ v := by dsimp only [v]; nlinarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hv_nn]
  rw [show (1 : ℝ) - (1 - p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ))) =
    p * (1 - ((ENNReal.expNeg u : ℝ≥0) : ℝ)) by ring]
  rw [ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_sub 1 hexp_ge, ENNReal.ofReal_one,
    ENNReal.ofReal_coe_nnreal]

/-- Pushforward law of independent $p$-thinning ($p = \lambda / \lambda' \in (0, 1)$): applying
`thinConfig (lam / lam')` to an independent pair `(ξ', T)` with `ξ' ~ PPP(lam')` and
`T ~ infinitePi μ₀` produces `poissonConfigMeasure lam (markedLebesgueMeasure d)`. -/
theorem map_thinConfig_poissonConfigMeasure {d : ℕ} {lam lam' : ℝ≥0}
    (hlam : 0 < lam) (hlt : lam < lam') :
    let P_T : Measure ((ℕ × ℕ) → ℝ) :=
      Measure.infinitePi (fun _ : ℕ × ℕ ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
    ((poissonConfigMeasure lam' (markedLebesgueMeasure d)).prod P_T).map
        (fun q ↦ thinConfig ((lam : ℝ) / (lam' : ℝ)) q.1 q.2) =
      poissonConfigMeasure lam (markedLebesgueMeasure d) := by
  classical
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let P_T : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi (fun _ : ℕ × ℕ ↦ μ₀)
  let P_ξ' : Measure (MarkedConfig d) := poissonConfigMeasure lam' (markedLebesgueMeasure d)
  let P : Measure (MarkedConfig d × ((ℕ × ℕ) → ℝ)) := P_ξ'.prod P_T
  let p : ℝ := (lam : ℝ) / (lam' : ℝ)
  have hp0 : 0 < p := div_pos hlam (hlam.trans hlt)
  have hp1 : p < 1 :=
    (div_lt_one (show (0 : ℝ) < lam' from hlam.trans hlt)).mpr (by exact_mod_cast hlt)
  let N : (MarkedConfig d × ((ℕ × ℕ) → ℝ)) → Measure (MarkedPoint d) :=
    fun q ↦ (thinConfig p q.1 q.2).toMeasure
  have hN_meas : Measurable N := PointConfig.measurable_toMeasure.comp (measurable_thinConfig p)
  have hL : ∀ f : MarkedPoint d → ℝ≥0∞, Measurable f →
      P.laplaceFunctional N f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
          ∂(lam • markedLebesgueMeasure d)) : ℝ≥0∞) := by
    intro f hf
    let g_f : MarkedPoint d → ℝ≥0∞ := fun x ↦ thinTestTransform p (f x)
    have hgf_meas : Measurable g_f := (measurable_thinTestTransform p).comp hf
    have hslice (ξ' : MarkedConfig d) :
        ∫⁻ T : (ℕ × ℕ) → ℝ, (ENNReal.expNeg (∫⁻ x, f x ∂(thinConfig p ξ' T).toMeasure) : ℝ≥0∞)
            ∂P_T =
          (ENNReal.expNeg (∫⁻ x, g_f x ∂ξ'.toMeasure) : ℝ≥0∞) := by
      let a : (ℕ × ℕ) → ((ℕ × ℕ) → ℝ) → ℝ≥0∞ := fun idx T ↦
        match ptOfShellRank d idx ξ' with
        | none => 0
        | some x => if T idx < p then f x else 0
      let b : (ℕ × ℕ) → ℝ≥0∞ := fun idx ↦
        match ptOfShellRank d idx ξ' with
        | none => 0
        | some x => g_f x
      let s : ℕ → Finset (ℕ × ℕ) := fun n ↦ Finset.range n ×ˢ Finset.range n
      have hs_mono : Monotone s := fun m n hmn ↦
        Finset.product_subset_product (Finset.range_mono hmn) (Finset.range_mono hmn)
      have ha_tsum (T : (ℕ × ℕ) → ℝ) :
          ∫⁻ x, f x ∂(thinConfig p ξ' T).toMeasure = ∑' idx : ℕ × ℕ, a idx T :=
        lintegral_thinConfig_toMeasure_eq_tsum p ξ' T hf
      have hb_tsum : ∫⁻ x, g_f x ∂ξ'.toMeasure = ∑' idx : ℕ × ℕ, b idx :=
        lintegral_toMeasure_eq_tsum_ptOfShellRank ξ' hgf_meas
      have htsum_eq_iSup {φ : (ℕ × ℕ) → ℝ≥0∞} :
          (∑' idx : ℕ × ℕ, φ idx) = ⨆ n : ℕ, ∑ idx ∈ s n, φ idx := by
        rw [tsum_eq_iSup_sum]
        refine le_antisymm (iSup_le fun F ↦ ?_)
          (iSup_le fun n ↦ le_iSup (fun K ↦ ∑ i ∈ K, φ i) (s n))
        let n : ℕ := max (F.sup Prod.fst + 1) (F.sup Prod.snd + 1)
        refine le_trans (Finset.sum_le_sum_of_subset fun idx hidx ↦ ?_)
          (le_iSup (fun m ↦ ∑ i ∈ s m, φ i) n)
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := Prod.fst) hidx)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))),
           Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hidx)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))⟩
      let seq : ℕ → ((ℕ × ℕ) → ℝ) → ℝ≥0∞ := fun n T ↦
        (ENNReal.expNeg (∑ idx ∈ s n, a idx T) : ℝ≥0∞)
      have hseq_meas (n : ℕ) : Measurable (seq n) := by
        refine measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (Finset.measurable_sum _ fun idx _ ↦ ?_))
        dsimp only [a]
        cases ptOfShellRank d idx ξ' with
        | none => exact measurable_const
        | some x =>
          exact measurable_const.ite
            (measurableSet_lt (measurable_pi_apply idx) measurable_const) measurable_const
      have hseq_anti : ∀ᵐ T ∂P_T, Antitone fun n ↦ seq n T :=
        Eventually.of_forall fun T m n hmn ↦ ENNReal.coe_le_coe.mpr
          (ENNReal.antitone_expNeg (Finset.sum_le_sum_of_subset (hs_mono hmn)))
      have hseq_0 : ∫⁻ T, seq 0 T ∂P_T ≠ ∞ := by
        have hs0 : s 0 = ∅ := by simp [s]
        simp only [seq, hs0, Finset.sum_empty, ENNReal.expNeg_zero, ENNReal.coe_one,
          lintegral_const, measure_univ, one_mul]
        exact ENNReal.one_ne_top
      have hseq_tendsto : ∀ᵐ T ∂P_T, Tendsto (fun n ↦ seq n T) atTop
          (nhds (ENNReal.expNeg (∫⁻ x, f x ∂(thinConfig p ξ' T).toMeasure) : ℝ≥0∞)) :=
        Eventually.of_forall fun T ↦ by
          rw [ha_tsum T, htsum_eq_iSup]
          have h1 : Tendsto (fun n ↦ ∑ idx ∈ s n, a idx T) atTop
              (nhds (⨆ n, ∑ idx ∈ s n, a idx T)) :=
            tendsto_atTop_iSup fun m n hmn ↦ Finset.sum_le_sum_of_subset (hs_mono hmn)
          exact (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp h1
      have hlim_lhs := lintegral_tendsto_of_tendsto_of_antitone
        (fun n ↦ (hseq_meas n).aemeasurable) hseq_anti hseq_0 hseq_tendsto
      have hseq_prod (n : ℕ) (T : (ℕ × ℕ) → ℝ) :
          seq n T = ∏ idx ∈ s n, (ENNReal.expNeg (a idx T) : ℝ≥0∞) := by
        simp only [seq, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      have hsingle (idx : ℕ × ℕ) :
          ∫⁻ T, (ENNReal.expNeg (a idx T) : ℝ≥0∞) ∂P_T = (ENNReal.expNeg (b idx) : ℝ≥0∞) := by
        dsimp only [a, b]
        cases ptOfShellRank d idx ξ' with
        | none => simp [ENNReal.expNeg_zero]
        | some x =>
          let φ : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.expNeg (if t < p then f x else 0) : ℝ≥0∞)
          have hφ : Measurable φ := measurable_coe_nnreal_ennreal.comp
            (ENNReal.measurable_expNeg.comp
              (measurable_const.ite measurableSet_Iio measurable_const))
          have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ μ₀) idx
          have hcomp : ∫⁻ T : (ℕ × ℕ) → ℝ, φ (T idx) ∂P_T = ∫⁻ t : ℝ, φ t ∂μ₀ :=
            hmp.lintegral_comp hφ
          change ∫⁻ T : (ℕ × ℕ) → ℝ, φ (T idx) ∂P_T = (ENNReal.expNeg (g_f x) : ℝ≥0∞)
          rw [hcomp]
          dsimp only [φ]
          rw [lintegral_expNeg_ite_Ioo hp0 hp1 (f x)]
          exact (expNeg_thinTestTransform hp0 hp1 (f x)).symm
      have hseq_eval (n : ℕ) :
          ∫⁻ T, seq n T ∂P_T = (ENNReal.expNeg (∑ idx ∈ s n, b idx) : ℝ≥0∞) := by
        have hcomp_meas (idx : ℕ × ℕ) :
            Measurable (fun T : (ℕ × ℕ) → ℝ ↦ (ENNReal.expNeg (a idx T) : ℝ≥0∞)) := by
          dsimp only [a]
          cases ptOfShellRank d idx ξ' with
          | none =>
            dsimp only
            exact measurable_const
          | some x =>
            dsimp only
            exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (measurable_const.ite (measurableSet_lt (measurable_pi_apply idx) measurable_const)
                measurable_const))
        have hind_coord : iIndepFun (fun idx (T : (ℕ × ℕ) → ℝ) ↦ T idx) P_T :=
          iIndepFun_infinitePi (P := fun _ ↦ μ₀) (X := fun _ t ↦ t) (fun _ ↦ measurable_id)
        let innerFn : (ℕ × ℕ) → ℝ → ℝ≥0∞ := fun idx t ↦
          (ENNReal.expNeg (match ptOfShellRank d idx ξ' with
            | none => 0 | some x => if t < p then f x else 0) : ℝ≥0∞)
        have hinner_meas (idx : ℕ × ℕ) : Measurable (innerFn idx) := by
          dsimp only [innerFn]
          cases ptOfShellRank d idx ξ' with
          | none =>
            dsimp only
            exact measurable_const
          | some x =>
            dsimp only
            exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (measurable_const.ite measurableSet_Iio measurable_const))
        have hind_exp : iIndepFun (fun idx (T : (ℕ × ℕ) → ℝ) ↦ (ENNReal.expNeg (a idx T) : ℝ≥0∞))
            P_T := by
          simpa only [Function.comp_def, innerFn, a] using hind_coord.comp innerFn hinner_meas
        calc ∫⁻ T, seq n T ∂P_T
            = ∫⁻ T, ∏ idx ∈ s n, (ENNReal.expNeg (a idx T) : ℝ≥0∞) ∂P_T :=
                lintegral_congr (hseq_prod n)
          _ = ∏ idx ∈ s n, ∫⁻ T, (ENNReal.expNeg (a idx T) : ℝ≥0∞) ∂P_T :=
                lintegral_prod_eq_prod_lintegral_of_indepFun (s n) _ hind_exp hcomp_meas
          _ = ∏ idx ∈ s n, (ENNReal.expNeg (b idx) : ℝ≥0∞) :=
                Finset.prod_congr rfl fun idx _ ↦ hsingle idx
          _ = (ENNReal.expNeg (∑ idx ∈ s n, b idx) : ℝ≥0∞) := by
                rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      have hlim_rhs : Tendsto (fun n ↦ (ENNReal.expNeg (∑ idx ∈ s n, b idx) : ℝ≥0∞)) atTop
          (nhds (ENNReal.expNeg (∫⁻ x, g_f x ∂ξ'.toMeasure) : ℝ≥0∞)) := by
        rw [hb_tsum, htsum_eq_iSup]
        exact (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (tendsto_atTop_iSup fun m n hmn ↦ Finset.sum_le_sum_of_subset (hs_mono hmn))
      simp_rw [hseq_eval] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    have hlap_meas : Measurable fun q : MarkedConfig d × ((ℕ × ℕ) → ℝ) ↦
        (ENNReal.expNeg (∫⁻ x, f x ∂N q) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((Measure.measurable_lintegral hf).comp hN_meas))
    rw [Measure.laplaceFunctional_def, lintegral_prod _ hlap_meas.aemeasurable]
    calc ∫⁻ ξ', ∫⁻ T, (ENNReal.expNeg (∫⁻ x, f x ∂(thinConfig p ξ' T).toMeasure) : ℝ≥0∞)
            ∂P_T ∂P_ξ'
        = ∫⁻ ξ', (ENNReal.expNeg (∫⁻ x, g_f x ∂ξ'.toMeasure) : ℝ≥0∞) ∂P_ξ' :=
            lintegral_congr hslice
      _ = P_ξ'.laplaceFunctional PointConfig.toMeasure g_f :=
            (Measure.laplaceFunctional_def P_ξ' PointConfig.toMeasure g_f).symm
      _ = (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (g_f x) : ℝ≥0∞)
            ∂(lam' • markedLebesgueMeasure d)) : ℝ≥0∞) :=
            (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam'
              (markedLebesgueMeasure d)).laplaceFunctional_eq_expNeg hgf_meas
      _ = (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
            ∂(lam • markedLebesgueMeasure d)) : ℝ≥0∞) := by
            congr 2
            have hg_eq : (fun x ↦ 1 - (ENNReal.expNeg (g_f x) : ℝ≥0∞)) =
                fun x ↦ ENNReal.ofReal p * (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) :=
              funext fun x ↦ one_sub_expNeg_thinTestTransform hp0 hp1 (f x)
            have hp_lam : (lam' : ℝ≥0∞) * ENNReal.ofReal p = (lam : ℝ≥0∞) := by
              rw [ENNReal.ofReal_eq_coe_nnreal hp0.le, ← ENNReal.coe_mul]
              congr 1
              ext
              simp only [NNReal.coe_mul, p]
              exact mul_div_cancel₀ (lam : ℝ) (NNReal.coe_ne_zero.mpr (hlam.trans hlt).ne')
            have hm_sub : Measurable fun x : MarkedPoint d ↦
                1 - (ENNReal.expNeg (f x) : ℝ≥0∞) :=
              measurable_const.sub (measurable_coe_nnreal_ennreal.comp
                (ENNReal.measurable_expNeg.comp hf))
            rw [hg_eq, lintegral_smul_measure, lintegral_const_mul _ hm_sub,
              lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul,
              ← mul_assoc, hp_lam]
  have hprm : IsPoissonRandomMeasure P N (lam • markedLebesgueMeasure d) :=
    isPoissonRandomMeasure_of_laplaceFunctional hN_meas hL
  have hprm_target :=
    isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (markedLebesgueMeasure d)
  have hpush := congrArg (fun M : Measure (Measure (MarkedPoint d)) ↦ M.map PointConfig.ofMeasure)
    (hprm.map_eq hprm_target)
  rw [Measure.map_map PointConfig.measurable_ofMeasure hN_meas,
    Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure] at hpush
  have hid1 : PointConfig.ofMeasure ∘ N = fun q : MarkedConfig d × ((ℕ × ℕ) → ℝ) ↦
      thinConfig p q.1 q.2 := funext fun q ↦ PointConfig.ofMeasure_toMeasure (thinConfig p q.1 q.2)
  have hid2 : (PointConfig.ofMeasure ∘ PointConfig.toMeasure : MarkedConfig d → MarkedConfig d) =
      id := funext fun ξ ↦ PointConfig.ofMeasure_toMeasure ξ
  rw [hid1, hid2, Measure.map_id] at hpush
  exact hpush

end Papers.arxiv_2311_04023
