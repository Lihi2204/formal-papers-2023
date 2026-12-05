module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Cographs
public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.GraphonBlockGlue
public import Papers.arxiv_2306_04278.IntensityFixedPoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Compact
import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.DenseGraphLimits.Separation.Inverse

/-!
# Proposition 1.13: Self-Similarity and Characterization of `W^{rec}_p`

This module formalizes Proposition 1.13 (`prop:self_similarity_graphs`) of Valentin Féray and
Kelvin Rivera-Lopez, *The permuton limit of random recursive separable permutations*
(`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms:

1. **Invariance of `W^{rec}_p` (`recCographonLawMeas_isFixedPt`)**: via the sequence
   thinning-splitting identity on `ΩSeq`, shows that `recCographonLawMeas p` is a fixed point of
   `graphonBlockGlueLaw p`.
2. **Uniqueness via moments and Stone–Weierstrass (`eq_recCographonLawMeas_of_isFixedPt`,
   `prop_self_similarity_graphs`)**: proves that every probability measure on `GraphonSpaceI`
   invariant under `graphonBlockGlueLaw p` has the same expected homomorphism densities
   `E[t(F, W)]` by strong induction on `|V(F)|`, extends equality to all continuous functions via
   Stone–Weierstrass on the compact space `GraphonSpaceI`, and concludes uniqueness.

## Main declarations

* `Papers.«arxiv-2306.04278».recCographonLawMeas_isFixedPt`:
  invariance `graphonBlockGlueLaw p (recCographonLawMeas p) = recCographonLawMeas p`.
* `Papers.«arxiv-2306.04278».eq_recCographonLawMeas_of_isFixedPt`,
  `Papers.«arxiv-2306.04278».prop_self_similarity_graphs`:
  Proposition 1.13 (invariance and distributional uniqueness of `W^{rec}_p` for `p : unitInterval`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Fixed-Point Invariance of `W^{rec}_p` -/

private lemma recFirstIdx_thinning {u₁ u₂ : ℕ → ℝ} {x₁ y₁ x₂ y₂ : ℝ}
    {P : ℕ → Prop} {c : ℕ → ℕ}
    (hc_pos : ∀ j, 1 ≤ j → P j → 1 ≤ c j)
    (hc_mono : ∀ ⦃j₁ j₂⦄, 1 ≤ j₁ → P j₁ → 1 ≤ j₂ → P j₂ → j₁ < j₂ → c j₁ < c j₂)
    (hc_ex : ∀ m : ℕ, 1 ≤ m → ∃ j : ℕ, 1 ≤ j ∧ P j ∧ c j = m)
    (hmem : ∀ j, 1 ≤ j → (u₁ j ∈ recInterval x₁ y₁ ↔ P j ∧ u₂ (c j) ∈ recInterval x₂ y₂))
    (n : ℕ) : recFirstIdx u₁ x₁ y₁ = n ↔ 1 ≤ n ∧ P n ∧ recFirstIdx u₂ x₂ y₂ = c n := by
  refine ⟨fun hn ↦ ?_, fun ⟨hn1, hPn, hm⟩ ↦ ?_⟩
  · obtain ⟨hn1, hnu, hprev⟩ := (recFirstIdx_eq_coe_iff u₁ x₁ y₁ n).mp hn
    obtain ⟨hPn, hn2⟩ := (hmem n hn1).mp hnu
    refine ⟨hn1, hPn, (recFirstIdx_eq_coe_iff u₂ x₂ y₂ (c n)).mpr
      ⟨hc_pos n hn1 hPn, hn2, fun m' hm'1 hm'lt hm'mem ↦ ?_⟩⟩
    obtain ⟨k, hk1, hPk, hck⟩ := hc_ex m' hm'1
    have hkn : k < n := by
      by_contra hnk; rw [not_lt] at hnk
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · omega
      · have := hc_mono hn1 hPn hk1 hPk hlt; omega
    exact hprev k hk1 hkn ((hmem k hk1).mpr ⟨hPk, hck ▸ hm'mem⟩)
  · obtain ⟨_, hm2, hmprev⟩ := (recFirstIdx_eq_coe_iff u₂ x₂ y₂ (c n)).mp hm
    refine (recFirstIdx_eq_coe_iff u₁ x₁ y₁ n).mpr ⟨hn1, (hmem n hn1).mpr ⟨hPn, hm2⟩, ?_⟩
    intro k hk1 hkn hkmem
    obtain ⟨hPk, hk2⟩ := (hmem k hk1).mp hkmem
    exact hmprev (c k) (hc_pos k hk1 hPk) (hc_mono hk1 hPk hn1 hPn hkn) hk2

private lemma recRel_thinning_gt {ω₁ ω₂ : ΩSeq} {x₁ y₁ x₂ y₂ : ℝ}
    {P : ℕ → Prop} {c : ℕ → ℕ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1)
    (hyx₁ : y₁ < x₁) (hyx₂ : y₂ < x₂)
    (hc_pos : ∀ j, 1 ≤ j → P j → 1 ≤ c j)
    (hc_mono : ∀ ⦃j₁ j₂⦄, 1 ≤ j₁ → P j₁ → 1 ≤ j₂ → P j₂ → j₁ < j₂ → c j₁ < c j₂)
    (hc_ex : ∀ m : ℕ, 1 ≤ m → ∃ j : ℕ, 1 ≤ j ∧ P j ∧ c j = m)
    (hmem : ∀ j, 1 ≤ j →
      (ω₁.1 j ∈ recInterval x₁ y₁ ↔ P j ∧ ω₂.1 (c j) ∈ recInterval x₂ y₂))
    (hsign : ∀ j, 1 ≤ j → P j → ω₁.2 j = ω₂.2 (c j)) :
    recRel ω₁.1 ω₁.2 x₁ y₁ ↔ recRel ω₂.1 ω₂.2 x₂ y₂ := by
  have hidx := recFirstIdx_thinning hc_pos hc_mono hc_ex hmem
  rw [recRel_def, recRel_def]
  refine ⟨fun ⟨_, _, n, hn, hd⟩ ↦ ?_, fun ⟨_, _, m, hm, hd⟩ ↦ ?_⟩
  · obtain ⟨hn1, hPn, hcn⟩ := (hidx n).mp hn
    rcases hd with ⟨hlt, _⟩ | ⟨_, hf⟩
    · exact absurd hyx₁ hlt.asymm
    · exact ⟨hx₂, hy₂, c n, hcn, Or.inr ⟨hyx₂, (hsign n hn1 hPn) ▸ hf⟩⟩
  · obtain ⟨n, hn1, hPn, hcn⟩ := hc_ex m (recFirstIdx_eq_coe_iff _ _ _ _ |>.mp hm).1
    rcases hd with ⟨hlt, _⟩ | ⟨_, hf⟩
    · exact absurd hyx₂ hlt.asymm
    · exact ⟨hx₁, hy₁, n, (hidx n).mpr ⟨hn1, hPn, hcn.symm ▸ hm⟩,
        Or.inr ⟨hyx₁, by rw [hsign n hn1 hPn, hcn, hf]⟩⟩

private lemma recGraphon_prependSeq_tailSplitSeq {u : ℝ} (hu0 : 0 < u) (hu1_lt : u < 1)
    (b : Bool)
    {z : ℕ → Bool} (hcL : Tendsto (cL z) atTop atTop) (hcR : Tendsto (cR z) atTop atTop)
    {ωL ωR : ΩSeq} (hωL : ∀ m ≥ 1, ωL.1 m ∈ Set.Ioo (0 : ℝ) 1)
    (hωR : ∀ m ≥ 1, ωR.1 m ∈ Set.Ioo (0 : ℝ) 1) :
    recGraphonClass (prependSeq u b (tailSplitSeq u z ωL ωR)).1
        (prependSeq u b (tailSplitSeq u z ωL ωR)).2 =
      graphonBlockGlueOnSpace ⟨u, hu0.le, hu1_lt.le⟩ (if b then 0 else 1)
        (recGraphonClass ωL.1 ωL.2) (recGraphonClass ωR.1 ωR.2) := by
  let uI : unitInterval := ⟨u, hu0.le, hu1_lt.le⟩
  let ω' := prependSeq u b (tailSplitSeq u z ωL ωR)
  have hu1 : 0 < 1 - u := sub_pos.mpr hu1_lt
  rw [recGraphonClass_def, recGraphonClass_def, recGraphonClass_def,
    graphonBlockGlueOnSpace_mk, TauCeti.DenseGraphLimits.graphonSpace_mk_eq_mk_iff,
    TauCeti.DenseGraphLimits.cutDist_eq_zero_iff_forall_homDensity_eq_cross]
  intro k F _
  refine TauCeti.DenseGraphLimits.homDensity_congr_ae F ?_
  have h1 : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      (p.1 : ℝ) ≠ u ∧ (p.2 : ℝ) ≠ u ∧ p.1 ≠ p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae
      (by simpa [Subtype.ext_iff] using (volume : Measure I).ae_ne uI)).and
      ((Measure.quasiMeasurePreserving_snd.ae
        (by simpa [Subtype.ext_iff] using (volume : Measure I).ae_ne uI)).and
        (by
          have hm : MeasurableSet {p : I × I | p.1 = p.2} :=
            (isClosed_eq continuous_fst continuous_snd).measurableSet
          rw [ae_iff, show {p : I × I | ¬ p.1 ≠ p.2} = {p : I × I | p.1 = p.2} from by ext; simp,
            Measure.prod_apply hm]
          refine (lintegral_eq_zero_iff'
            (measurable_measure_prodMk_left hm).aemeasurable).mpr
            (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [show Prod.mk t ⁻¹' {p : I × I | p.1 = p.2} = {t} from by ext; simp [eq_comm],
            measure_singleton]; rfl))
  filter_upwards [h1] with p hp
  rcases p with ⟨x, y⟩
  obtain ⟨hxu, hyu, hxy⟩ := hp
  dsimp only at hxu hyu hxy ⊢
  wlog hlt : x < y generalizing x y
  · have hlt' : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    rw [TauCeti.DenseGraphLimits.Graphon.symm _ x y,
      TauCeti.DenseGraphLimits.Graphon.symm _ x y]
    exact this y x hyu hxu hxy.symm hlt'
  have hxy_r : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hlt
  rw [recGraphon_apply, graphonBlockGlue_apply]
  have hnot_yx : ¬ (y < x) := hlt.not_gt
  rcases lt_or_gt_of_ne hxu with hxu_lt | hxu_gt <;> rcases lt_or_gt_of_ne hyu with hyu_lt | hyu_gt
  · have hx_le : (x : ℝ) ≤ ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := hxu_lt.le
    have hy_le : (y : ℝ) ≤ ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := hyu_lt.le
    have hu0' : 0 < ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := hu0
    classical simp only [hlt, hnot_yx, true_and, false_and, or_false]
    rw [dite_eq_left hx_le, dite_eq_left hy_le, dite_eq_left hu0']
    have hx' : (x : ℝ) / u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg x.2.1 hu0.le, (div_le_one hu0).mpr hxu_lt.le⟩
    have hy' : (y : ℝ) / u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg y.2.1 hu0.le, (div_le_one hu0).mpr hyu_lt.le⟩
    have hlt' : (⟨(x : ℝ) / u, hx'⟩ : I) < ⟨(y : ℝ) / u, hy'⟩ :=
      Subtype.coe_lt_coe.mpr ((div_lt_div_iff_of_pos_right hu0).mpr hxy_r)
    rw [recGraphon_apply]
    classical simp only [hlt', hlt'.not_gt, true_and, false_and, or_false]
    have hiff : recRel ω'.1 ω'.2 (y : ℝ) (x : ℝ) ↔
        recRel ωL.1 ωL.2 ((y : ℝ) / u) ((x : ℝ) / u) := by
      refine recRel_thinning_gt y.2 x.2 hy' hx' hxy_r ((div_lt_div_iff_of_pos_right hu0).mpr hxy_r)
        (P := fun j ↦ 2 ≤ j ∧ z (j - 1) = true) (c := fun j ↦ cL z (j - 1))
        (fun _ _ h ↦ one_le_countBool (by omega) h.2)
        (fun _ _ _ hj₁ _ hj₂ h ↦
          strictMonoOn_countBool true z ⟨by omega, hj₁.2⟩ ⟨by omega, hj₂.2⟩ (by omega))
        (fun _ hm ↦ let ⟨k, ⟨hk1, hzk, hck⟩, _⟩ := exists_unique_countBool_eq hcL hm
          ⟨k + 1, by omega, ⟨by omega, by simpa using hzk⟩, by simpa using hck⟩)
        (fun j hj ↦ ?_) (fun j _ ⟨hj2, hzj⟩ ↦ by
          simp [ω', tailSplitSeq_def, show j ≠ 0 by omega, show j ≠ 1 by omega,
            show j - 1 ≠ 0 by omega, hzj])
      rw [recInterval_def, recInterval_def, min_eq_right hxy_r.le, max_eq_left hxy_r.le,
        min_eq_right ((div_lt_div_iff_of_pos_right hu0).mpr hxy_r).le,
        max_eq_left ((div_lt_div_iff_of_pos_right hu0).mpr hxy_r).le, Set.mem_Ioc, Set.mem_Ioc]
      by_cases hj1 : j = 1
      · subst hj1
        simp only [ω', prependSeq_fst_apply, one_ne_zero, ↓reduceIte,
          show ¬ (2 ≤ (1 : ℕ)) by omega, false_and, iff_false]
        exact fun ⟨_, hle⟩ ↦ absurd (hyu_lt.trans_le' hle) (lt_irrefl u)
      · have hj2 : 2 ≤ j := by omega
        simp only [ω', prependSeq_fst_apply, tailSplitSeq_def, splitSeq_fst_apply,
          show j ≠ 0 by omega, hj1, show j - 1 ≠ 0 by omega, ↓reduceIte]
        cases hzj : z (j - 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, hj2, true_and, false_and, iff_false]
          exact fun ⟨_, _⟩ ↦ by
            linarith [mul_pos hu1 (hωR _ (one_le_countBool (by omega) hzj)).1]
        · simp only [↓reduceIte, hj2, true_and]
          rw [div_lt_iff₀ hu0, le_div_iff₀ hu0, mul_comm u (ωL.1 _)]
    dsimp only [ω'] at hiff
    by_cases hc : recRel ωL.1 ωL.2 ((y : ℝ) / u) ((x : ℝ) / u)
    · classical simp [hiff.mpr hc, hc]
    · classical simp [mt hiff.mp hc, hc]
  · have hx_le : (x : ℝ) ≤ ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := hxu_lt.le
    have hy_nle : ¬ (y : ℝ) ≤ ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := not_le.mpr hyu_gt
    classical simp only [hlt, hnot_yx, true_and, false_and, or_false]
    rw [dite_eq_left hx_le, dite_eq_right hy_nle]
    have hidx : recFirstIdx ω'.1 (y : ℝ) (x : ℝ) = 1 := (recFirstIdx_eq_coe_iff _ _ _ _).mpr
      ⟨le_rfl, by
        rw [recInterval_def, min_eq_right hxy_r.le, max_eq_left hxy_r.le, Set.mem_Ioc]
        simp only [ω', prependSeq_fst_apply, one_ne_zero, ↓reduceIte]
        exact ⟨hxu_lt, hyu_gt.le⟩, fun _ _ hlt ↦ absurd hlt (by omega)⟩
    have hiff : recRel ω'.1 ω'.2 (y : ℝ) (x : ℝ) ↔ b = false := by
      rw [recRel_def]
      refine ⟨fun ⟨_, _, n, hn, hdir⟩ ↦ ?_, fun hb ↦
        ⟨y.2, x.2, 1, hidx, Or.inr ⟨hxy_r, by simpa [ω'] using hb⟩⟩⟩
      rcases hdir with ⟨hlt', _⟩ | ⟨_, hf⟩
      · exact absurd hxy_r hlt'.asymm
      · have hn1 : n = 1 := (ENat.natCast_inj.mp (hidx.symm.trans hn)).symm
        subst hn1; simpa [ω'] using hf
    dsimp only [ω'] at hiff
    cases b <;> classical simp [hiff]
  · exfalso; linarith
  · have hx_nle : ¬ (x : ℝ) ≤ ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := not_le.mpr hxu_gt
    have hy_nle : ¬ (y : ℝ) ≤ ((⟨u, hu0.le, hu1_lt.le⟩ : I) : ℝ) := not_le.mpr hyu_gt
    classical simp only [hlt, hnot_yx, true_and, false_and, or_false]
    rw [dite_eq_right hx_nle, dite_eq_right hy_nle]
    have hx' : ((x : ℝ) - u) / (1 - u) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hxu_gt.le) hu1.le, (div_le_one hu1).mpr (by linarith [x.2.2])⟩
    have hy' : ((y : ℝ) - u) / (1 - u) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hyu_gt.le) hu1.le, (div_le_one hu1).mpr (by linarith [y.2.2])⟩
    have hxy' : ((x : ℝ) - u) / (1 - u) < ((y : ℝ) - u) / (1 - u) :=
      (div_lt_div_iff_of_pos_right hu1).mpr (by linarith)
    have hlt' : (⟨((x : ℝ) - u) / (1 - u), hx'⟩ : I) < ⟨((y : ℝ) - u) / (1 - u), hy'⟩ :=
      Subtype.coe_lt_coe.mpr hxy'
    rw [recGraphon_apply]
    classical simp only [hlt', hlt'.not_gt, true_and, false_and, or_false]
    have hiff : recRel ω'.1 ω'.2 (y : ℝ) (x : ℝ) ↔
        recRel ωR.1 ωR.2 (((y : ℝ) - u) / (1 - u)) (((x : ℝ) - u) / (1 - u)) := by
      refine recRel_thinning_gt y.2 x.2 hy' hx' hxy_r hxy'
        (P := fun j ↦ 2 ≤ j ∧ z (j - 1) = false) (c := fun j ↦ cR z (j - 1))
        (fun _ _ h ↦ one_le_countBool (by omega) h.2)
        (fun _ _ _ hj₁ _ hj₂ h ↦
          strictMonoOn_countBool false z ⟨by omega, hj₁.2⟩ ⟨by omega, hj₂.2⟩ (by omega))
        (fun _ hm ↦ let ⟨k, ⟨hk1, hzk, hck⟩, _⟩ := exists_unique_countBool_eq hcR hm
          ⟨k + 1, by omega, ⟨by omega, by simpa using hzk⟩, by simpa using hck⟩)
        (fun j hj ↦ ?_) (fun j _ ⟨_, hzj⟩ ↦ by
          simp [ω', tailSplitSeq_def, show j ≠ 0 by omega, show j ≠ 1 by omega,
            show j - 1 ≠ 0 by omega, hzj])
      rw [recInterval_def, recInterval_def, min_eq_right hxy_r.le, max_eq_left hxy_r.le,
        min_eq_right hxy'.le, max_eq_left hxy'.le, Set.mem_Ioc, Set.mem_Ioc]
      by_cases hj1 : j = 1
      · subst hj1
        simp only [ω', prependSeq_fst_apply, one_ne_zero, ↓reduceIte,
          show ¬ (2 ≤ (1 : ℕ)) by omega, false_and, iff_false]
        exact fun ⟨hlt', _⟩ ↦ absurd (hxu_gt.trans hlt') (lt_irrefl u)
      · have hj2 : 2 ≤ j := by omega
        simp only [ω', prependSeq_fst_apply, tailSplitSeq_def, splitSeq_fst_apply,
          show j ≠ 0 by omega, hj1, show j - 1 ≠ 0 by omega, ↓reduceIte]
        cases hzj : z (j - 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, hj2, true_and]
          rw [div_lt_iff₀ hu1, le_div_iff₀ hu1]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        · simp only [↓reduceIte, hj2, Bool.true_eq_false, true_and, false_and, iff_false]
          exact fun ⟨_, _⟩ ↦ by
            linarith [mul_lt_of_lt_one_right hu0 (hωL _ (one_le_countBool (by omega) hzj)).2]
    dsimp only [ω'] at hiff
    by_cases hc : recRel ωR.1 ωR.2 (((y : ℝ) - u) / (1 - u)) (((x : ℝ) - u) / (1 - u))
    · classical simp [hiff.mpr hc, hc]
    · classical simp [mt hiff.mp hc, hc]

private lemma ae_mem_Ioo_recProbMeasure (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p), ∀ m ≥ 1, ω.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_goodEvent p).mono fun _ hω m hm ↦ ((goodEvent_def _).mp hω).1 m hm

/-- **Proposition 1.13 (`prop:self_similarity_graphs`, part 1)**: the law `recCographonLawMeas p`
of `W^{rec}_p` is a fixed point of `graphonBlockGlueLaw p` for every `p : unitInterval`. -/
theorem recCographonLawMeas_isFixedPt (p : unitInterval) :
    graphonBlockGlueLaw p (recCographonLawMeas p) = recCographonLawMeas p := by
  let g₀ : ΩSeq → TauCeti.DenseGraphLimits.GraphonSpaceI := fun ω ↦ recGraphonClass ω.1 ω.2
  have hg₀ : Measurable g₀ := measurable_recGraphonClass
  let μBI : Measure (Bool × I) := (bernoulliMeasure true false p).prod (volume : Measure I)
  let μUSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  let μAll := μBI.prod (μUSeq.prod ((recProbMeasure p).prod (recProbMeasure p)))
  let Split : (Bool × I) × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) → (Bool × I) × ΩSeq := fun q ↦
    (q.1, tailSplitSeq (q.1.2 : ℝ) (zOf (q.1.2 : ℝ) q.2.1) q.2.2.1 q.2.2.2)
  let G : (Bool × I) × ((ℕ → ℝ) × (ΩSeq × ΩSeq)) → TauCeti.DenseGraphLimits.GraphonSpaceI :=
    fun q ↦ g₀ (prependSeq (q.1.2 : ℝ) q.1.1 (Split q).2)
  have hSplit_eq : Split = fun q ↦ (q.1, splitSeq (fun x ↦ (q.1.2 : ℝ) * x)
      (fun x ↦ (q.1.2 : ℝ) + (1 - (q.1.2 : ℝ)) * x) _root_.id
      (zOf (q.1.2 : ℝ) q.2.1) q.2.2.1 q.2.2.2) :=
    funext fun q ↦ congrArg (q.1, ·) (tailSplitSeq_def _ _ _ _)
  have hSplit_meas : Measurable Split := by
    rw [hSplit_eq]
    exact measurable_fst.prodMk ((measurable_splitSeq (fL := fun u x ↦ u * x)
      (fR := fun u x ↦ u + (1 - u) * x) (by fun_prop) (by fun_prop) _root_.id).comp
      (((continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_zOf.comp ((continuous_subtype_val.measurable.comp
          (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd)))
  have hLHS : μAll.map G = recCographonLawMeas p := by
    have hm1 : Measurable (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) :=
      (continuous_subtype_val.measurable.comp measurable_snd).prodMk measurable_fst
    have hbv : μBI.map (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) =
        unitUniformMeasure.prod (bernoulliMeasure true false p) := by
      rw [show (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) =
          Prod.swap ∘ Prod.map (_root_.id : Bool → Bool) Subtype.val from rfl,
        ← Measure.map_map measurable_swap (measurable_id.prodMap continuous_subtype_val.measurable),
        ← Measure.map_prod_map _ _ measurable_id continuous_subtype_val.measurable,
        Measure.map_id, unitInterval.measurePreserving_coe.map_eq, ← unitUniformMeasure_def,
        Measure.prod_swap]
    have hm_sw : Measurable (Prod.map (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1))
        (_root_.id : ΩSeq → ΩSeq)) := hm1.prodMap measurable_id
    have h1 := Measure.map_map (μ := μBI.prod (recProbMeasure p))
      (hg₀.comp measurable_prependSeq) hm_sw
    rw [← Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id, hbv,
      ← Measure.map_map hg₀ measurable_prependSeq, map_prependSeq_eq_recProbMeasure p] at h1
    let g_pre : (Bool × I) × ΩSeq → TauCeti.DenseGraphLimits.GraphonSpaceI :=
      fun q ↦ g₀ (prependSeq (q.1.2 : ℝ) q.1.1 q.2)
    have hg_pre : Measurable g_pre :=
      hg₀.comp (measurable_prependSeq.comp (((continuous_subtype_val.measurable.comp
        (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd))
    rw [show G = g_pre ∘ Split from rfl, ← Measure.map_map hg_pre hSplit_meas,
      show μAll.map Split = μBI.prod (recProbMeasure p) from by
        rw [hSplit_eq]
        exact map_prod_zOf_splitSeq μBI Prod.snd measurable_snd (q := p)
          (fL := fun u x ↦ u * x) (fR := fun u x ↦ u + (1 - u) * x) (by fun_prop) (by fun_prop)
          _root_.id unitUniformMeasure_split Measure.map_id,
      show g_pre = (g₀ ∘ fun q : (ℝ × Bool) × ΩSeq ↦ prependSeq q.1.1 q.1.2 q.2) ∘
          Prod.map (fun bv : Bool × I ↦ ((bv.2 : ℝ), bv.1)) (_root_.id : ΩSeq → ΩSeq) from rfl,
      ← h1, recCographonLawMeas_def]
  have hae_G : G =ᵐ[μAll]
      fun q ↦ graphonBlockGlueOnSpace q.1.2 (if q.1.1 then 0 else 1) (g₀ q.2.2.1) (g₀ q.2.2.2) := by
    have hv_ae : ∀ᵐ bv : Bool × I ∂μBI, (bv.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo_unitInterval
    have hωL_ae : ∀ᵐ q ∂μAll, ∀ m ≥ 1, q.2.2.1.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioo_recProbMeasure p)))
    have hωR_ae : ∀ᵐ q ∂μAll, ∀ m ≥ 1, q.2.2.2.1 m ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_Ioo_recProbMeasure p)))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv_ae,
      ae_tendsto_cL_cR_zOf μBI Prod.snd measurable_snd hv_ae (p := p) (q := p), hωL_ae, hωR_ae]
      with q hqv ⟨hqcL, hqcR⟩ hωL hωR
    exact recGraphon_prependSeq_tailSplitSeq hqv.1 hqv.2 q.1.1 hqcL hqcR hωL hωR
  have hRHS : μAll.map (fun q ↦
        graphonBlockGlueOnSpace q.1.2 (if q.1.1 then 0 else 1) (g₀ q.2.2.1) (g₀ q.2.2.2)) =
      graphonBlockGlueLaw p (recCographonLawMeas p) := by
    let mapBI : Bool × I → I × I := fun q ↦ (q.2, if q.1 then 0 else 1)
    let fBool : Bool → I := fun b ↦ if b then 0 else 1
    have hfBool : Measurable fBool := measurable_from_top
    have hmapBI_meas : Measurable mapBI := measurable_snd.prodMk (hfBool.comp measurable_fst)
    have hbern_map : (bernoulliMeasure true false p).map fBool =
        bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p) := by
      rw [ProbabilityTheory.map_bernoulliMeasure, ProbabilityTheory.bernoulliMeasure_def,
        ProbabilityTheory.bernoulliMeasure_def, unitInterval.symm_symm, add_comm]
      rfl
    have hBI_eq : μBI.map mapBI =
        (volume : Measure I).prod (bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p)) := by
      rw [show mapBI = Prod.swap ∘ Prod.map fBool (_root_.id : I → I) from rfl,
        ← Measure.map_map measurable_swap (hfBool.prodMap measurable_id),
        ← Measure.map_prod_map _ _ hfBool measurable_id, Measure.map_id, hbern_map,
        Measure.prod_swap]
    let mapG : (ℕ → ℝ) × (ΩSeq × ΩSeq) →
        TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI :=
      fun t ↦ (g₀ t.2.1, g₀ t.2.2)
    have hmapG_meas : Measurable mapG :=
      (hg₀.comp (measurable_fst.comp measurable_snd)).prodMk
        (hg₀.comp (measurable_snd.comp measurable_snd))
    have hPP_eq : (μUSeq.prod ((recProbMeasure p).prod (recProbMeasure p))).map mapG =
        (recCographonLawMeas p).prod (recCographonLawMeas p) := by
      rw [show mapG = Prod.map g₀ g₀ ∘ Prod.snd from rfl,
        ← Measure.map_map (hg₀.prodMap hg₀) measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, ← Measure.map_prod_map _ _ hg₀ hg₀, recCographonLawMeas_def]
    have hglue_meas : Measurable (fun q : (I × I) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
        graphonBlockGlueOnSpace q.1.1 q.1.2 q.2.1 q.2.2) :=
      continuous_graphonBlockGlueOnSpace.measurable
    rw [graphonBlockGlueLaw_def, ← hBI_eq, ← hPP_eq,
      Measure.map_prod_map _ _ hmapBI_meas hmapG_meas,
      Measure.map_map hglue_meas (hmapBI_meas.prodMap hmapG_meas)]
    rfl
  exact hRHS.symm.trans ((Measure.map_congr hae_G.symm).trans hLHS)

/-! ### 2. Uniqueness Characterization and Proposition 1.13 -/

private lemma homDensityOnSpace_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (φ : F₁ ≃g F₂) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    TauCeti.DenseGraphLimits.homDensityOnSpace F₂ W =
      TauCeti.DenseGraphLimits.homDensityOnSpace F₁ W := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk W
  simp only [TauCeti.DenseGraphLimits.homDensityOnSpace_mk]
  exact TauCeti.DenseGraphLimits.homDensity_eq_of_iso φ W

private lemma integrable_homDensityOnSpace {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI)
    [IsFiniteMeasure P] :
    Integrable (TauCeti.DenseGraphLimits.homDensityOnSpace F) P :=
  Integrable.of_bound
    (TauCeti.DenseGraphLimits.continuous_homDensityOnSpace F).measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun W ↦ by
      rw [Real.norm_of_nonneg (TauCeti.DenseGraphLimits.homDensityOnSpace_nonneg F W)]
      exact TauCeti.DenseGraphLimits.homDensityOnSpace_le_one F W)

private lemma integral_pow_unitInterval (k : ℕ) :
    ∫ u : I, (u : ℝ) ^ k ∂volume = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  have heq : ∫ u : I, (u : ℝ) ^ k ∂volume = ∫ x : ℝ, x ^ k ∂unitUniformMeasure := by
    rw [unitUniformMeasure_def, ← unitInterval.measurePreserving_coe.map_eq,
      integral_map unitInterval.measurableEmbedding_coe.measurable.aemeasurable (by fun_prop)]
  rw [heq, integral_unitUniformMeasure, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, one_div, Nat.cast_add_one]

private lemma integral_one_sub_pow_unitInterval (k : ℕ) :
    ∫ u : I, (1 - (u : ℝ)) ^ k ∂volume = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  have heq : ∫ u : I, (1 - (u : ℝ)) ^ k ∂volume =
      ∫ x : ℝ, (1 - x) ^ k ∂unitUniformMeasure := by
    rw [unitUniformMeasure_def, ← unitInterval.measurePreserving_coe.map_eq,
      integral_map unitInterval.measurableEmbedding_coe.measurable.aemeasurable (by fun_prop)]
  rw [heq]
  conv_lhs => rw [← Permuton.unitUniformMeasure_map_one_sub]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [sub_sub_cancel]
  rw [integral_unitUniformMeasure, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, one_div, Nat.cast_add_one]

private lemma integral_homDensityOnSpace_graphonBlockGlueLaw (p : unitInterval)
    (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI) [IsProbabilityMeasure P]
    {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂(graphonBlockGlueLaw p P) =
      ∑ A : Finset (Fin k),
        (∫ u : I, (u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card) ∂volume) *
          (∫ s : I, (s : ℝ) ^ (crossEdges F A).card
            ∂bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p)) *
          (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁ ∂P) *
          (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce (A : Set (Fin k))ᶜ) W₂ ∂P) := by
  let μS : Measure I := bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p)
  let μUS : Measure (I × I) := (volume : Measure I).prod μS
  let μPP : Measure (TauCeti.DenseGraphLimits.GraphonSpaceI ×
      TauCeti.DenseGraphLimits.GraphonSpaceI) := P.prod P
  have hint_each : ∀ A : Finset (Fin k),
      Integrable (fun q : (I × I) ×
          (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
        (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) *
          (q.1.2 : ℝ) ^ (crossEdges F A).card *
          TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) q.2.1 *
          TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) q.2.2)
        (μUS.prod μPP) := fun A ↦ by
    have hcont : Continuous fun q : (I × I) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
        (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) *
          (q.1.2 : ℝ) ^ (crossEdges F A).card *
          TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) q.2.1 *
          TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) q.2.2 :=
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).pow _).mul
        ((continuous_const.sub (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).pow _)).mul
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).pow _)).mul
        ((TauCeti.DenseGraphLimits.continuous_homDensityOnSpace _).comp
          (continuous_fst.comp continuous_snd)) |>.mul
        ((TauCeti.DenseGraphLimits.continuous_homDensityOnSpace _).comp
          (continuous_snd.comp continuous_snd))
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun q ↦ ?_)
    have h1 : 0 ≤ (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) :=
      mul_nonneg (pow_nonneg q.1.1.2.1 _) (pow_nonneg (unitInterval.one_sub_nonneg q.1.1) _)
    have h1b : (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg q.1.1.2.1 _)
        (pow_le_one₀ (unitInterval.one_sub_nonneg _) (by linarith [q.1.1.2.1]))).trans
        (pow_le_one₀ q.1.1.2.1 q.1.1.2.2)
    have h2 : 0 ≤ (q.1.2 : ℝ) ^ (crossEdges F A).card := pow_nonneg q.1.2.2.1 _
    have h2b : (q.1.2 : ℝ) ^ (crossEdges F A).card ≤ 1 := pow_le_one₀ q.1.2.2.1 q.1.2.2.2
    have h3 := TauCeti.DenseGraphLimits.homDensityOnSpace_nonneg
      (F.induce (A : Set (Fin k))) q.2.1
    have h3b := TauCeti.DenseGraphLimits.homDensityOnSpace_le_one
      (F.induce (A : Set (Fin k))) q.2.1
    have h4 := TauCeti.DenseGraphLimits.homDensityOnSpace_nonneg
      (F.induce (A : Set (Fin k))ᶜ) q.2.2
    have h4b := TauCeti.DenseGraphLimits.homDensityOnSpace_le_one
      (F.induce (A : Set (Fin k))ᶜ) q.2.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4)]
    have h12 : (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) *
        (q.1.2 : ℝ) ^ (crossEdges F A).card ≤ 1 :=
      (mul_le_of_le_one_right h1 h2b).trans h1b
    have h123 : (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) *
        (q.1.2 : ℝ) ^ (crossEdges F A).card *
        TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) q.2.1 ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg h1 h2) h3b).trans h12
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg h1 h2) h3) h4b).trans h123
  rw [graphonBlockGlueLaw_def,
    integral_map continuous_graphonBlockGlueOnSpace.measurable.aemeasurable
      (TauCeti.DenseGraphLimits.continuous_homDensityOnSpace F).measurable.aestronglyMeasurable]
  simp_rw [homDensityOnSpace_graphonBlockGlueOnSpace]
  rw [integral_finsetSum Finset.univ fun A _ ↦ hint_each A]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  let f1 : I × I → ℝ := fun q ↦
    (q.1 : ℝ) ^ A.card * (1 - (q.1 : ℝ)) ^ (k - A.card) * (q.2 : ℝ) ^ (crossEdges F A).card
  let f2 : TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI → ℝ :=
    fun q ↦ TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) q.1 *
      TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) q.2
  have heq_mul : (fun q : (I × I) ×
        (TauCeti.DenseGraphLimits.GraphonSpaceI × TauCeti.DenseGraphLimits.GraphonSpaceI) ↦
      (q.1.1 : ℝ) ^ A.card * (1 - (q.1.1 : ℝ)) ^ (k - A.card) *
        (q.1.2 : ℝ) ^ (crossEdges F A).card *
        TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) q.2.1 *
        TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) q.2.2) =
      fun q ↦ f1 q.1 * f2 q.2 := by ext q; dsimp [f1, f2]; ring
  rw [heq_mul, integral_prod_mul (μ := μUS) (ν := μPP) f1 f2]
  have hf1_eq : ∫ q : I × I, f1 q ∂μUS =
      (∫ u : I, (u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card) ∂volume) *
        (∫ s : I, (s : ℝ) ^ (crossEdges F A).card ∂μS) :=
    integral_prod_mul (μ := (volume : Measure I)) (ν := μS)
      (fun u : I ↦ (u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card))
      (fun s : I ↦ (s : ℝ) ^ (crossEdges F A).card)
  have hf2_eq : ∫ q, f2 q ∂μPP =
      (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁ ∂P) *
        (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
          (F.induce (A : Set (Fin k))ᶜ) W₂ ∂P) :=
    integral_prod_mul (μ := P) (ν := P)
      (TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))))
      (TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ))
  rw [hf1_eq, hf2_eq]; ring

private lemma integral_homDensityOnSpace_eq_of_isFixedPt {p : unitInterval}
    {P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI} [IsProbabilityMeasure P]
    (hP : graphonBlockGlueLaw p P = P) :
    ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂P =
        ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂(recCographonLawMeas p) := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
  intro F hFdec
  by_cases hk1 : k ≤ 1
  · have : Subsingleton (Fin k) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hF_bot : F = ⊥ := Subsingleton.elim F ⊥
    subst hF_bot
    have hdec : hFdec =
        (by clear hFdec; infer_instance : DecidableRel (⊥ : SimpleGraph (Fin k)).Adj) :=
      Subsingleton.elim _ _
    subst hdec
    simp [TauCeti.DenseGraphLimits.homDensityOnSpace_bot, probReal_univ]
  · have hk2 : 2 ≤ k := by omega
    have hQ := recCographonLawMeas_isFixedPt p
    have hP_exp := integral_homDensityOnSpace_graphonBlockGlueLaw p P F
    rw [hP] at hP_exp
    have hQ_exp := integral_homDensityOnSpace_graphonBlockGlueLaw p (recCographonLawMeas p) F
    rw [hQ] at hQ_exp
    let μS : Measure I := bernoulliMeasure (1 : I) (0 : I) (unitInterval.symm p)
    let coeff : Finset (Fin k) → ℝ := fun A ↦
      (∫ u : I, (u : ℝ) ^ A.card * (1 - (u : ℝ)) ^ (k - A.card) ∂volume) *
        (∫ s : I, (s : ℝ) ^ (crossEdges F A).card ∂μS)
    have hc_empty : coeff ∅ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [coeff, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, crossEdges_empty,
        integral_const, probReal_univ, smul_eq_mul, mul_one]
      exact integral_one_sub_pow_unitInterval k
    have hc_univ : coeff Finset.univ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [coeff, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one,
        crossEdges_univ, Finset.card_empty, integral_const, probReal_univ, smul_eq_mul]
      exact integral_pow_unitInterval k
    have hne_eu : (∅ : Finset (Fin k)) ≠ Finset.univ := by
      intro h
      have h0 : (⟨0, by omega⟩ : Fin k) ∈ (∅ : Finset (Fin k)) := h ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ h0
    have hind_empty : ∀ M : Measure TauCeti.DenseGraphLimits.GraphonSpaceI,
        [IsProbabilityMeasure M] →
        (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce ((∅ : Finset (Fin k)) : Set (Fin k))) W₁ ∂M) = 1 ∧
        (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce ((∅ : Finset (Fin k)) : Set (Fin k))ᶜ) W₂ ∂M) =
          ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂M := fun M _ ↦ by
      have : IsEmpty {i : Fin k // i ∈ ((∅ : Finset (Fin k)) : Set (Fin k))} :=
        ⟨fun x ↦ absurd x.2 (by simp)⟩
      have h1 : (F.induce ((∅ : Finset (Fin k)) : Set (Fin k))) = ⊥ := Subsingleton.elim _ ⊥
      let e : {i : Fin k // i ∉ (∅ : Finset (Fin k))} ≃ Fin k :=
        { toFun := Subtype.val, invFun := fun i ↦ ⟨i, by simp⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have h2 : ∀ W, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce ((∅ : Finset (Fin k)) : Set (Fin k))ᶜ) W =
          TauCeti.DenseGraphLimits.homDensityOnSpace F W := fun W ↦
        (homDensityOnSpace_eq_of_iso { toEquiv := e, map_rel_iff' := Iff.rfl } W).symm
      simp [h1, TauCeti.DenseGraphLimits.homDensityOnSpace_bot, h2, probReal_univ]
    have hind_univ : ∀ M : Measure TauCeti.DenseGraphLimits.GraphonSpaceI,
        [IsProbabilityMeasure M] →
        (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))) W₁ ∂M) =
          (∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂M) ∧
        (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))ᶜ) W₂ ∂M) = 1 :=
        fun M _ ↦ by
      let e : {i : Fin k // i ∈ (Finset.univ : Finset (Fin k))} ≃ Fin k :=
        { toFun := Subtype.val, invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have h1 : ∀ W, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))) W =
          TauCeti.DenseGraphLimits.homDensityOnSpace F W := fun W ↦
        (homDensityOnSpace_eq_of_iso { toEquiv := e, map_rel_iff' := Iff.rfl } W).symm
      have : IsEmpty {i : Fin k // i ∉ (Finset.univ : Finset (Fin k))} :=
        ⟨fun x ↦ absurd (Finset.mem_univ x.1) x.2⟩
      have h2 : (F.induce ((Finset.univ : Finset (Fin k)) : Set (Fin k))ᶜ) = ⊥ :=
        Subsingleton.elim _ ⊥
      simp [h1, h2, TauCeti.DenseGraphLimits.homDensityOnSpace_bot, probReal_univ]
    have hsplit_sum : ∀ (M : Measure TauCeti.DenseGraphLimits.GraphonSpaceI)
        [IsProbabilityMeasure M],
        (∑ A : Finset (Fin k), coeff A *
          (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁ ∂M) *
          (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce (A : Set (Fin k))ᶜ) W₂ ∂M)) =
          (2 * ((k + 1 : ℕ) : ℝ)⁻¹) *
            (∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂M) +
          ∑ A ∈ Finset.univ.filter (fun A ↦ A ≠ ∅ ∧ A ≠ Finset.univ), coeff A *
            (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace
              (F.induce (A : Set (Fin k))) W₁ ∂M) *
            (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
              (F.induce (A : Set (Fin k))ᶜ) W₂ ∂M) := fun M _ ↦ by
      classical
      let f : Finset (Fin k) → ℝ := fun A ↦ coeff A *
        (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁ ∂M) *
        (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) W₂ ∂M)
      have hdisj : Disjoint ({∅, Finset.univ} : Finset (Finset (Fin k)))
          (Finset.univ.filter fun A ↦ A ≠ ∅ ∧ A ≠ Finset.univ) := by
        rw [Finset.disjoint_left]; intro A h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
        tauto
      have hunion : ({∅, Finset.univ} : Finset (Finset (Fin k))) ∪
          (Finset.univ.filter fun A ↦ A ≠ ∅ ∧ A ≠ Finset.univ) = Finset.univ := by
        ext A; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      change ∑ A : Finset (Fin k), f A = _
      conv_lhs => rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hne_eu]
      have hf0 : f ∅ = ((k + 1 : ℕ) : ℝ)⁻¹ *
          ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂M := by
        simp only [f, hc_empty, (hind_empty M).1, (hind_empty M).2, mul_one]
      have hf1 : f Finset.univ = ((k + 1 : ℕ) : ℝ)⁻¹ *
          ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂M := by
        simp only [f, hc_univ, (hind_univ M).1, (hind_univ M).2, mul_one]
      rw [hf0, hf1]; dsimp only [f]; ring
    have hmid : ∑ A ∈ Finset.univ.filter (fun A ↦ A ≠ ∅ ∧ A ≠ Finset.univ), coeff A *
          (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁ ∂P) *
          (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce (A : Set (Fin k))ᶜ) W₂ ∂P) =
        ∑ A ∈ Finset.univ.filter (fun A ↦ A ≠ ∅ ∧ A ≠ Finset.univ), coeff A *
          (∫ W₁, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))) W₁
            ∂(recCographonLawMeas p)) *
          (∫ W₂, TauCeti.DenseGraphLimits.homDensityOnSpace (F.induce (A : Set (Fin k))ᶜ) W₂
            ∂(recCographonLawMeas p)) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      obtain ⟨_, hA_ne, hA_nu⟩ := Finset.mem_filter.mp hA
      have hA_pos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA_ne)
      have hA_lt : A.card < k := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hA_nu)
      have hcA_lt : k - A.card < k := by omega
      let eL : {i : Fin k // i ∈ (A : Set (Fin k))} ≃ Fin A.card :=
        Fintype.equivFinOfCardEq (by simp)
      let FL : SimpleGraph (Fin A.card) := (F.induce (A : Set (Fin k))).comap eL.symm
      have heqL : ∀ W, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce (A : Set (Fin k))) W =
          TauCeti.DenseGraphLimits.homDensityOnSpace FL W := fun W ↦
        (homDensityOnSpace_eq_of_iso
          { toEquiv := eL, map_rel_iff' := fun {a b} ↦ by simp [FL] } W).symm
      have hcardR : Fintype.card {i : Fin k // i ∉ (A : Set (Fin k))} = k - A.card := by
        simp
      let eR : {i : Fin k // i ∉ (A : Set (Fin k))} ≃ Fin (k - A.card) :=
        Fintype.equivFinOfCardEq hcardR
      let FR : SimpleGraph (Fin (k - A.card)) := (F.induce (A : Set (Fin k))ᶜ).comap eR.symm
      have heqR : ∀ W, TauCeti.DenseGraphLimits.homDensityOnSpace
            (F.induce (A : Set (Fin k))ᶜ) W =
          TauCeti.DenseGraphLimits.homDensityOnSpace FR W := fun W ↦
        (homDensityOnSpace_eq_of_iso
          { toEquiv := eR, map_rel_iff' := fun {a b} ↦ by simp [FR] } W).symm
      have ihL := ih A.card hA_lt FL
      have ihR := ih (k - A.card) hcA_lt FR
      simp_rw [heqL, heqR, ihL, ihR]
    have hP_sub : (1 - 2 * ((k + 1 : ℕ) : ℝ)⁻¹) *
          ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂P =
        (1 - 2 * ((k + 1 : ℕ) : ℝ)⁻¹) *
          ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂(recCographonLawMeas p) := by
      have h1 : ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂P =
          (2 * ((k + 1 : ℕ) : ℝ)⁻¹) *
            ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂P + _ :=
        hP_exp.trans (hsplit_sum P)
      have h2 : ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂(recCographonLawMeas p) =
          (2 * ((k + 1 : ℕ) : ℝ)⁻¹) *
            ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂(recCographonLawMeas p) + _ :=
        hQ_exp.trans (hsplit_sum (recCographonLawMeas p))
      linarith
    have hcoeff_pos : 0 < 1 - 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [sub_pos, mul_inv_lt_iff₀ hk1_pos]; push_cast; linarith
    exact mul_left_cancel₀ hcoeff_pos.ne' hP_sub

private structure GraphPolyTerm where
  coeff : ℝ
  numVerts : ℕ
  graph : SimpleGraph (Fin numVerts)
  decAdj : DecidableRel graph.Adj

private def termDensity (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : ℝ :=
  TauCeti.DenseGraphLimits.homDensityOnSpace F W

private lemma termDensity_eq_of_subsingleton (k : ℕ) (F : SimpleGraph (Fin k))
    (d₁ d₂ : DecidableRel F.Adj) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    @termDensity k F d₁ W = @termDensity k F d₂ W := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

private lemma continuous_termDensity (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    Continuous (termDensity k F) :=
  TauCeti.DenseGraphLimits.continuous_homDensityOnSpace F

private lemma integrable_termDensity (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI) [IsFiniteMeasure P] :
    Integrable (termDensity k F) P :=
  integrable_homDensityOnSpace F P

private lemma termDensity_mul (k₁ k₂ : ℕ) (F₁ : SimpleGraph (Fin k₁)) [DecidableRel F₁.Adj]
    (F₂ : SimpleGraph (Fin k₂)) [DecidableRel F₂.Adj]
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    @termDensity (k₁ + k₂) ((F₁ ⊕g F₂).map finSumFinEquiv.toEmbedding) (Classical.decRel _) W =
      termDensity k₁ F₁ W * termDensity k₂ F₂ W := by
  simp only [termDensity]
  convert (TauCeti.DenseGraphLimits.homDensityOnSpace_map_embedding
    (F₁ ⊕g F₂) finSumFinEquiv.toEmbedding W).trans
    (TauCeti.DenseGraphLimits.homDensityOnSpace_sum F₁ F₂ W)

private def homDensityListEval (L : List GraphPolyTerm)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : ℝ :=
  (L.map fun t ↦ t.coeff * @termDensity t.numVerts t.graph t.decAdj W).sum

private lemma continuous_homDensityListEval (L : List GraphPolyTerm) :
    Continuous (homDensityListEval L) := by
  induction L with
  | nil =>
    rw [show homDensityListEval [] = fun _ ↦ 0 from funext fun _ ↦ by simp [homDensityListEval]]
    exact continuous_const
  | cons hd tl ih =>
    rw [show homDensityListEval (hd :: tl) = fun W ↦
        hd.coeff * @termDensity hd.numVerts hd.graph hd.decAdj W + homDensityListEval tl W from
      funext fun W ↦ by simp [homDensityListEval]]
    exact (continuous_const.mul
      (@continuous_termDensity hd.numVerts hd.graph hd.decAdj)).add ih

private lemma homDensityListEval_append (L₁ L₂ : List GraphPolyTerm)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    homDensityListEval (L₁ ++ L₂) W = homDensityListEval L₁ W + homDensityListEval L₂ W := by
  simp only [homDensityListEval, List.map_append, List.sum_append]

private abbrev homDensityMulTerm (t₁ t₂ : GraphPolyTerm) : GraphPolyTerm :=
  ⟨t₁.coeff * t₂.coeff, t₁.numVerts + t₂.numVerts,
    (@SimpleGraph.sum (Fin t₁.numVerts) (Fin t₂.numVerts) t₁.graph t₂.graph).map
      finSumFinEquiv.toEmbedding,
    Classical.decRel _⟩

private lemma homDensityListEval_mul_term (t₁ : GraphPolyTerm)
    (L₂ : List GraphPolyTerm) (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    homDensityListEval (L₂.map (homDensityMulTerm t₁)) W =
      (t₁.coeff * @termDensity t₁.numVerts t₁.graph t₁.decAdj W) *
        homDensityListEval L₂ W := by
  induction L₂ with
  | nil => simp [homDensityListEval]
  | cons hd tl ih =>
    simp only [homDensityListEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, @termDensity_mul t₁.numVerts hd.numVerts t₁.graph t₁.decAdj hd.graph hd.decAdj W]
    ring

private lemma homDensityListEval_flatMap (L₁ L₂ : List GraphPolyTerm)
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    homDensityListEval (L₁.flatMap fun t₁ ↦ L₂.map (homDensityMulTerm t₁)) W =
      homDensityListEval L₁ W * homDensityListEval L₂ W := by
  induction L₁ with
  | nil => simp [homDensityListEval]
  | cons hd tl ih =>
    rw [List.flatMap_cons, homDensityListEval_append, homDensityListEval_mul_term, ih]
    simp only [homDensityListEval, List.map_cons, List.sum_cons]; ring

private def homDensitySubalgebra :
    Subalgebra ℝ C(TauCeti.DenseGraphLimits.GraphonSpaceI, ℝ) where
  carrier := {f | ∃ L : List GraphPolyTerm, ∀ W, f W = homDensityListEval L W}
  mul_mem' := by
    rintro _ _ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    exact ⟨L₁.flatMap fun t₁ ↦ L₂.map (homDensityMulTerm t₁), fun W ↦ by
      rw [ContinuousMap.mul_apply, h₁ W, h₂ W, homDensityListEval_flatMap]⟩
  add_mem' := by
    rintro _ _ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    exact ⟨L₁ ++ L₂, fun W ↦ by rw [ContinuousMap.add_apply, h₁ W, h₂ W, homDensityListEval_append]⟩
  algebraMap_mem' r := ⟨[⟨r, 0, ⊥, inferInstance⟩], fun W ↦ by
    simp only [homDensityListEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [termDensity_eq_of_subsingleton 0 (⊥ : SimpleGraph (Fin 0)) _ inferInstance W]
    change r = r * TauCeti.DenseGraphLimits.homDensityOnSpace (⊥ : SimpleGraph (Fin 0)) W
    rw [TauCeti.DenseGraphLimits.homDensityOnSpace_bot, mul_one]⟩

private lemma integral_homDensityListEval_eq (L : List GraphPolyTerm)
    {P Q : Measure TauCeti.DenseGraphLimits.GraphonSpaceI}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂P =
        ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂Q) :
    ∫ W, homDensityListEval L W ∂P = ∫ W, homDensityListEval L W ∂Q := by
  induction L with
  | nil => simp [homDensityListEval]
  | cons hd tl ih =>
    simp only [homDensityListEval, List.map_cons, List.sum_cons]
    have hintP1 : Integrable
        (fun W ↦ hd.coeff * @termDensity hd.numVerts hd.graph hd.decAdj W) P :=
      (@integrable_termDensity hd.numVerts hd.graph hd.decAdj P _).const_mul hd.coeff
    have hintQ1 : Integrable
        (fun W ↦ hd.coeff * @termDensity hd.numVerts hd.graph hd.decAdj W) Q :=
      (@integrable_termDensity hd.numVerts hd.graph hd.decAdj Q _).const_mul hd.coeff
    have hintP2 : Integrable (fun W ↦ (tl.map fun t ↦
        t.coeff * @termDensity t.numVerts t.graph t.decAdj W).sum) P := by
      change Integrable (homDensityListEval tl) P
      exact (continuous_homDensityListEval tl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintQ2 : Integrable (fun W ↦ (tl.map fun t ↦
        t.coeff * @termDensity t.numVerts t.graph t.decAdj W).sum) Q := by
      change Integrable (homDensityListEval tl) Q
      exact (continuous_homDensityListEval tl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hintP1 hintP2, integral_add hintQ1 hintQ2,
      integral_const_mul, integral_const_mul]
    have hhd : ∫ W, @termDensity hd.numVerts hd.graph hd.decAdj W ∂P =
        ∫ W, @termDensity hd.numVerts hd.graph hd.decAdj W ∂Q :=
      @h hd.numVerts hd.graph hd.decAdj
    have htl : (∫ W, (tl.map fun t ↦ t.coeff * @termDensity t.numVerts t.graph t.decAdj W).sum ∂P) =
        ∫ W, (tl.map fun t ↦ t.coeff * @termDensity t.numVerts t.graph t.decAdj W).sum ∂Q := ih
    rw [hhd, htl]

/-- **Proposition 1.13 (`prop:self_similarity_graphs`, part 2)**: every probability measure `P` on
`GraphonSpaceI` invariant under `graphonBlockGlueLaw p` coincides with `recCographonLawMeas p`. -/
theorem eq_recCographonLawMeas_of_isFixedPt (p : unitInterval)
    {P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI} [IsProbabilityMeasure P]
    (hP : graphonBlockGlueLaw p P = P) :
    P = recCographonLawMeas p := by
  have hmoms : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂P =
        ∫ W, TauCeti.DenseGraphLimits.homDensityOnSpace F W ∂(recCographonLawMeas p) :=
    integral_homDensityOnSpace_eq_of_isFixedPt hP
  have hsep : homDensitySubalgebra.SeparatesPoints := by
    intro W₁ W₂ hne
    have hne_all : ¬ ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        TauCeti.DenseGraphLimits.homDensityOnSpace F W₁ =
          TauCeti.DenseGraphLimits.homDensityOnSpace F W₂ :=
      mt (TauCeti.DenseGraphLimits.graphonSpace_ext_homDensity W₁ W₂).mpr hne
    simp only [not_forall] at hne_all
    obtain ⟨n, F, hinst, hF⟩ := hne_all
    let f : C(TauCeti.DenseGraphLimits.GraphonSpaceI, ℝ) :=
      ⟨@termDensity n F hinst, @continuous_termDensity n F hinst⟩
    refine ⟨⇑f, ⟨f, ⟨[⟨1, n, F, hinst⟩], fun W ↦ by simp [f, homDensityListEval]⟩, rfl⟩, hF⟩
  have hdense : homDensitySubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints homDensitySubalgebra hsep
  have hint_alg : ∀ g ∈ homDensitySubalgebra,
      ∫ W, g W ∂P = ∫ W, g W ∂(recCographonLawMeas p) := by
    rintro g ⟨L, hL⟩
    have hg : (fun W ↦ g W) = homDensityListEval L := funext hL
    rw [hg]
    exact integral_homDensityListEval_eq L hmoms
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let fc : C(TauCeti.DenseGraphLimits.GraphonSpaceI, ℝ) := f.toContinuousMap
  have hclosure : fc ∈ closure (homDensitySubalgebra : Set
      C(TauCeti.DenseGraphLimits.GraphonSpaceI, ℝ)) := by
    have : fc ∈ (homDensitySubalgebra.topologicalClosure :
        Set C(TauCeti.DenseGraphLimits.GraphonSpaceI, ℝ)) := by
      rw [hdense]; trivial
    exact this
  have h_eq : ∫ W, fc W ∂P = ∫ W, fc W ∂(recCographonLawMeas p) := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hclosure (ε / 2) (half_pos hε)
    have hpt : ∀ W, |fc W - g W| ≤ ε / 2 := fun W ↦ by
      simpa [Real.dist_eq] using
        (ContinuousMap.dist_apply_le_dist (f := fc) (g := g) W).trans hfg.le
    have hfcP : Integrable (fun W ↦ fc W) P :=
      fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgP : Integrable (fun W ↦ g W) P :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfcQ : Integrable (fun W ↦ fc W) (recCographonLawMeas p) :=
      fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgQ : Integrable (fun W ↦ g W) (recCographonLawMeas p) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hP_diff : |∫ W, fc W ∂P - ∫ W, g W ∂P| ≤ ε / 2 := by
      rw [← integral_sub hfcP hgP]
      calc |∫ W, (fc W - g W) ∂P|
          ≤ ∫ W, |fc W - g W| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _W, (ε / 2) ∂P :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall hpt)
        _ = ε / 2 := by simp [probReal_univ]
    have hQ_diff : |∫ W, fc W ∂(recCographonLawMeas p) - ∫ W, g W ∂(recCographonLawMeas p)| ≤
        ε / 2 := by
      rw [← integral_sub hfcQ hgQ]
      calc |∫ W, (fc W - g W) ∂(recCographonLawMeas p)|
          ≤ ∫ W, |fc W - g W| ∂(recCographonLawMeas p) := abs_integral_le_integral_abs
        _ ≤ ∫ _W, (ε / 2) ∂(recCographonLawMeas p) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall hpt)
        _ = ε / 2 := by simp [probReal_univ]
    rw [hint_alg g hg_mem] at hP_diff
    rw [abs_sub_comm] at hQ_diff
    rw [Real.dist_eq]
    have htri := abs_sub_le (∫ W, fc W ∂P) (∫ W, g W ∂(recCographonLawMeas p))
      (∫ W, fc W ∂(recCographonLawMeas p))
    linarith
  exact h_eq

/-- **Proposition 1.13 (`prop:self_similarity_graphs`)**: for every `p : unitInterval`,
`recCographonLawMeas p` is the unique probability measure on `GraphonSpaceI` invariant under the
block-gluing law `graphonBlockGlueLaw p`. -/
theorem prop_self_similarity_graphs (p : unitInterval) :
    graphonBlockGlueLaw p (recCographonLawMeas p) = recCographonLawMeas p ∧
      ∀ (P : Measure TauCeti.DenseGraphLimits.GraphonSpaceI) [IsProbabilityMeasure P],
        graphonBlockGlueLaw p P = P → P = recCographonLawMeas p :=
  ⟨recCographonLawMeas_isFixedPt p, fun _ _ hP ↦ eq_recCographonLawMeas_of_isFixedPt p hP⟩

end Papers.arxiv_2306_04278
