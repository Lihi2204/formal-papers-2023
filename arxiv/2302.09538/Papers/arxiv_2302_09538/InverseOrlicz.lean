module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09538.Conditions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Inverse-Defined Orlicz Functions, Complementary `Δ₂`, and Log-Power Concavity

Reusable infrastructure for constructing finite-valued Orlicz functions from prescribed concave
inverses, verifying `Φ* ∈ Δ₂` from sub-power scaling of `Φ⁻¹`, gluing concave branches across
`u = 1` via common linear upper supports, and proving concavity and sharpness for log-power
profiles under standard Lean axioms.

## Main declarations

* **Complementary `Δ₂`**: `satisfiesPaperDelta2_youngComplement_of_inv_mul_le`,
  `satisfiesPaperDelta2_youngComplement_of_inv_mul_rpow_le`.
* **Inverse concavity & builder**: `concaveOn_inv_orliczFun`, `concaveOn_Ioi_of_youngInv_eq`,
  `strictMonoOn_of_concaveOn_tendsto_atTop`, `orliczFunOfInv`, `inv_orliczFunOfInv`,
  `orliczFunOfInv_apply_self`, `apply_orliczFunOfInv`.
* **Piecewise concavity & log-power profiles**: `concaveOn_Ici_of_piecewise_one`,
  `concaveOn_Ici_one_rpow_log_neg`, `rpow_log_neg_le_tangent_one`, `tendsto_rpow_log_neg_atTop`,
  `not_concaveOn_Ioi_one_rpow_log_neg`, `not_concaveOn_Ici_one_rpow_log_neg`,
  `not_concaveOn_Ioi_zero_of_eqOn_Ici_one_rpow_log_neg`, `continuousOn_Icc_zero_one_rpow_log_pos`,
  `concaveOn_Icc_zero_one_rpow_log_pos`, `rpow_log_pos_le_tangent_one`, `piecewiseLogPowerInv`,
  `piecewiseLogPowerOrliczFun`, `satisfiesPaperDelta2_youngComplement_piecewiseLogPowerOrliczFun`.

## Source correspondence

Corresponds to `main.tex`, Sections 1–2: Orlicz inverses,
`Φ* ∈ Δ₂`, and the piecewise log-power inverse profiles in Examples 1 and 3 (`lines 535–591`).

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section ComplementaryDelta2

/-- If `Φ⁻¹(2 B y) ≤ B Φ⁻¹(y)` for all `y ≥ 0` with `B > 1`, then
`youngComplement (ofRealYoung Φ)` satisfies `SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_of_inv_mul_le (Φ : MusielakOrliczSeq.OrliczFun)
    {B : ℝ} (hB : 1 < B) (hinv : ∀ y : ℝ, 0 ≤ y → Φ.inv (2 * B * y) ≤ B * Φ.inv y) :
    SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hΦ_mul : ∀ u : ℝ, 0 ≤ u → 2 * B * Φ u ≤ Φ (B * u) := fun u hu ↦ by
    rw [← Φ.inv_le_iff (mul_nonneg (by positivity) (Φ.nonneg hu)) (mul_nonneg hB0.le hu)]
    exact (hinv (Φ u) (Φ.nonneg hu)).trans_eq (by rw [Φ.inv_apply hu])
  rw [satisfiesPaperDelta2_youngComplement_iff (isYoungFunction_ofRealYoung Φ),
    satisfiesDelta2_iff]
  set Bnn : ℝ≥0 := ⟨B, hB0.le⟩
  have hBnn0 : Bnn ≠ 0 := (show (0 : ℝ≥0) < Bnn from hB0).ne'
  refine ⟨2 * Bnn, fun s ↦ ?_⟩
  rw [youngComplement_apply, youngComplement_apply]
  refine iSup_le fun t ↦ ?_
  set u : ℝ≥0 := t / Bnn
  have htu : Bnn * u = t := mul_comm Bnn u ▸ div_mul_cancel₀ t hBnn0
  have hterm1 : (t : ℝ≥0∞) * ((2 * s : ℝ≥0) : ℝ≥0∞) =
      ((2 * Bnn : ℝ≥0) : ℝ≥0∞) * ((u : ℝ≥0∞) * (s : ℝ≥0∞)) := by rw [← htu]; push_cast; ring
  have hterm2 : ((2 * Bnn : ℝ≥0) : ℝ≥0∞) * ofRealYoung Φ u ≤ ofRealYoung Φ t := by
    rw [ofRealYoung_apply, ofRealYoung_apply, ← htu,
      show ((2 * Bnn : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * B) by
        rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hΦ_mul (u : ℝ) u.coe_nonneg)
  refine (tsub_le_tsub hterm1.le hterm2).trans ?_
  rw [← ENNReal.mul_sub fun _ _ ↦ ENNReal.coe_ne_top]
  exact mul_le_mul_of_nonneg_left
    (le_iSup (fun w : ℝ≥0 ↦ (w : ℝ≥0∞) * (s : ℝ≥0∞) - ofRealYoung Φ w) u) zero_le

/-- If `Φ⁻¹(k y) ≤ k ^ (1 / p) Φ⁻¹(y)` for all `k ≥ 1`, `y ≥ 0` with `1 < p`, then
`youngComplement (ofRealYoung Φ)` satisfies `SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_of_inv_mul_rpow_le (Φ : MusielakOrliczSeq.OrliczFun)
    {p : ℝ} (hp : 1 < p)
    (hinv : ∀ k y : ℝ, 1 ≤ k → 0 ≤ y → Φ.inv (k * y) ≤ k ^ (1 / p) * Φ.inv y) :
    SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.2 hp
  set B : ℝ := (2 : ℝ) ^ (1 / (p - 1))
  refine satisfiesPaperDelta2_youngComplement_of_inv_mul_le Φ
    (Real.one_lt_rpow one_lt_two (one_div_pos.2 hp1)) fun y hy ↦ ?_
  have hpow : (2 * B) ^ (1 / p) = B := by
    rw [show (2 : ℝ) * B = (2 : ℝ) ^ (1 + 1 / (p - 1)) by
      rw [Real.rpow_add two_pos, Real.rpow_one], ← Real.rpow_mul zero_le_two]
    congr 1; field_simp [hp0.ne', hp1.ne']; ring
  have hB1 : 1 < B := Real.one_lt_rpow one_lt_two (one_div_pos.2 hp1)
  exact (hinv (2 * B) y (by linarith) hy).trans_eq (by rw [hpow])

end ComplementaryDelta2

section InverseOrliczBuilder

/-- The monotone inverse `Φ.inv` of any finite-valued Orlicz function is concave on `[0, ∞)`. -/
theorem concaveOn_inv_orliczFun (Φ : MusielakOrliczSeq.OrliczFun) :
    ConcaveOn ℝ (Set.Ici 0) Φ.inv := by
  refine ⟨convex_Ici 0, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rw [Φ.le_inv_iff (add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂))
    (add_nonneg (mul_nonneg ha (Φ.inv_nonneg y₁)) (mul_nonneg hb (Φ.inv_nonneg y₂)))]
  exact (Φ.convex_comb_le ha hb hab (Φ.inv_nonneg y₁) (Φ.inv_nonneg y₂)).trans_eq
    (by rw [Φ.apply_inv hy₁, Φ.apply_inv hy₂])

/-- If `Φ₀` is a Young function whose generalized inverse on `(0, ∞)` equals `ENNReal.ofReal ∘ φ`,
then `φ` is necessarily concave on `(0, ∞)`. -/
theorem concaveOn_Ioi_of_youngInv_eq {Φ₀ : ℝ≥0 → ℝ≥0∞} (hΦ₀ : IsYoungFunction Φ₀) {φ : ℝ → ℝ}
    (hφ : ∀ y : ℝ, 0 < y → youngInv Φ₀ (ENNReal.ofReal y) = ENNReal.ofReal (φ y)) :
    ConcaveOn ℝ (Set.Ioi 0) φ := by
  have hpos : ∀ y : ℝ, 0 < y → 0 < φ y := fun y hy ↦ ENNReal.ofReal_pos.1 <|
    hφ y hy ▸ youngInv_pos_of_pos hΦ₀ (ENNReal.ofReal_pos.2 hy)
  have hu_le : ∀ y : ℝ, (hy : 0 < y) → Φ₀ ⟨φ y, (hpos y hy).le⟩ ≤ ENNReal.ofReal y := fun y hy ↦ by
    have hto : (youngInv Φ₀ (ENNReal.ofReal y)).toNNReal = ⟨φ y, (hpos y hy).le⟩ := by
      rw [hφ y hy, ENNReal.ofReal_eq_coe_nnreal (hpos y hy).le, ENNReal.toNNReal_coe]; rfl
    simpa [hto] using apply_youngInv_le hΦ₀ (ENNReal.ofReal y)
  refine ⟨convex_Ioi 0, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hy_comb : 0 < a * y₁ + b * y₂ := by
    simpa only [Set.mem_Ioi, smul_eq_mul] using (convex_Ioi (0 : ℝ)) hy₁ hy₂ ha hb hab
  simp only [smul_eq_mul]
  set u₁ : ℝ≥0 := ⟨φ y₁, (hpos y₁ hy₁).le⟩; set u₂ : ℝ≥0 := ⟨φ y₂, (hpos y₂ hy₂).le⟩
  set a' : ℝ≥0 := ⟨a, ha⟩; set b' : ℝ≥0 := ⟨b, hb⟩
  have hΦ_comb : Φ₀ (a' * u₁ + b' * u₂) ≤ ENNReal.ofReal (a * y₁ + b * y₂) :=
    (hΦ₀.convex_le (Subtype.ext hab : a' + b' = 1)).trans <|
      (add_le_add (mul_le_mul_of_nonneg_left (hu_le y₁ hy₁) zero_le)
        (mul_le_mul_of_nonneg_left (hu_le y₂ hy₂) zero_le)).trans_eq <| by
        rw [ENNReal.ofReal_add (mul_nonneg ha hy₁.out.le) (mul_nonneg hb hy₂.out.le),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
          ENNReal.ofReal_eq_coe_nnreal ha, ENNReal.ofReal_eq_coe_nnreal hb]; rfl
  have hle_inv : ((a' * u₁ + b' * u₂ : ℝ≥0) : ℝ≥0∞) ≤
      youngInv Φ₀ (ENNReal.ofReal (a * y₁ + b * y₂)) :=
    le_iInf₂ fun w hw ↦ ENNReal.coe_le_coe.2 <| not_lt.1 fun hlt ↦
      ((hΦ₀.monotone hlt.le).trans hΦ_comb).not_gt hw
  rw [hφ _ hy_comb, show ((a' * u₁ + b' * u₂ : ℝ≥0) : ℝ≥0∞) =
    ENNReal.ofReal (a * φ y₁ + b * φ y₂) by
      rw [ENNReal.ofReal_eq_coe_nnreal
        (add_nonneg (mul_nonneg ha (hpos y₁ hy₁).le) (mul_nonneg hb (hpos y₂ hy₂).le))]; rfl]
    at hle_inv
  exact (ENNReal.ofReal_le_ofReal_iff (hpos _ hy_comb).le).1 hle_inv

/-- Any concave function on `[0, ∞)` diverging to `+∞` at `+∞` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_of_concaveOn_tendsto_atTop {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) : StrictMonoOn φ (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.1 htop (max (φ x) (φ y) + 1)
  set z : ℝ := max (y + 1) M
  have hyz : y < z := (lt_add_one y).trans_le (le_max_left _ _)
  have hφz : φ y + 1 ≤ φ z := by linarith [le_max_right (φ x) (φ y), hM z (le_max_right _ _)]
  have hzx : 0 < z - x := sub_pos.2 (hxy.trans hyz)
  set b : ℝ := (y - x) / (z - x); set a : ℝ := (z - y) / (z - x)
  have hb0 : 0 < b := div_pos (sub_pos.2 hxy) hzx; have ha0 : 0 < a := div_pos (sub_pos.2 hyz) hzx
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hzx.ne']; ring
  have hle := hconc.2 hx (hy.trans hyz.le) ha0.le hb0.le hab
  simp only [smul_eq_mul, show a * x + b * z = y by dsimp [a, b]; field_simp [hzx.ne']; ring] at hle
  by_contra! hyx
  exact (lt_of_eq_of_lt (by rw [← add_mul, hab, one_mul] : φ y = a * φ y + b * φ y)
    (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hyx ha0.le)
      (mul_lt_mul_of_pos_left (by linarith) hb0))).not_ge hle

private lemma exists_eq_of_concave_inv_hyp {φ : ℝ → ℝ} (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (htop : Tendsto φ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ y ≥ 0, φ y = t := by
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.1 htop t
  obtain ⟨y, hy, hφy⟩ := intermediate_value_Icc (le_max_left 0 M) (hcont.mono Icc_subset_Ici_self)
    ⟨by rw [h0 0 le_rfl]; exact ht, hM _ (le_max_right 0 M)⟩
  exact ⟨y, hy.1, hφy⟩

private def rawInvFun (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else sInf {y : ℝ | 0 ≤ y ∧ t ≤ φ y}

private lemma rawInvFun_apply_self {φ : ℝ → ℝ} (h0 : ∀ y ≤ 0, φ y = 0)
    (hconc : ConcaveOn ℝ (Set.Ici 0) φ) (htop : Tendsto φ atTop atTop) {y : ℝ} (hy : 0 ≤ y) :
    rawInvFun φ (φ y) = y := by
  have hsm := strictMonoOn_of_concaveOn_tendsto_atTop hconc htop
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [rawInvFun, h0 0 le_rfl]
  · have hφpos : 0 < φ y := by simpa [h0 0 le_rfl] using hsm (le_refl 0) hy hypos
    rw [rawInvFun, ite_eq_right_iff.2 fun hle ↦ (hφpos.not_ge hle).elim]
    exact le_antisymm (csInf_le ⟨0, fun _ hz ↦ hz.1⟩ ⟨hy, le_rfl⟩)
      (le_csInf ⟨y, hy, le_rfl⟩ fun z ⟨hz0, hyz⟩ ↦ not_lt.1 fun hlt ↦ (hsm hz0 hy hlt).not_ge hyz)

private lemma apply_rawInvFun {φ : ℝ → ℝ} (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) {t : ℝ} (ht : 0 ≤ t) : φ (rawInvFun φ t) = t := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_of_concave_inv_hyp h0 hcont htop ht
  exact congrArg φ (rawInvFun_apply_self h0 hconc htop hy)

private lemma rawInvFun_nonneg {φ : ℝ → ℝ} (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (htop : Tendsto φ atTop atTop) (t : ℝ) :
    0 ≤ rawInvFun φ t := by
  dsimp [rawInvFun]; split_ifs with ht
  · exact le_rfl
  · obtain ⟨y, hy, hφy⟩ := exists_eq_of_concave_inv_hyp h0 hcont htop (not_le.1 ht).le
    exact le_csInf ⟨y, hy, hφy.ge⟩ fun _ hz ↦ hz.1

private lemma rawInvFun_pos {φ : ℝ → ℝ} (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) {t : ℝ} (ht : 0 < t) : 0 < rawInvFun φ t :=
  lt_of_le_of_ne (rawInvFun_nonneg h0 hcont htop t) fun hEq ↦
    ht.ne' <| (apply_rawInvFun h0 hcont hconc htop ht.le).symm.trans (by rw [← hEq, h0 0 le_rfl])

/-- Construct a bundled `MusielakOrliczSeq.OrliczFun` from a prescribed inverse `φ : ℝ → ℝ`
vanishing on `(-∞, 0]`, continuous and concave on `[0, ∞)`, and diverging to `+∞` at `+∞`. -/
def orliczFunOfInv (φ : ℝ → ℝ) (h0 : ∀ y ≤ 0, φ y = 0) (hcont : ContinuousOn φ (Set.Ici 0))
    (hconc : ConcaveOn ℝ (Set.Ici 0) φ) (htop : Tendsto φ atTop atTop) :
    MusielakOrliczSeq.OrliczFun where
  toFun := rawInvFun φ
  map_zero' := by simp [rawInvFun]
  pos_of_pos' := rawInvFun_pos h0 hcont hconc htop
  convexOn' := by
    have hsm := strictMonoOn_of_concaveOn_tendsto_atTop hconc htop
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have hy₁ := rawInvFun_nonneg h0 hcont htop t₁; have hy₂ := rawInvFun_nonneg h0 hcont htop t₂
    have hφ_comb : a * t₁ + b * t₂ ≤ φ (a * rawInvFun φ t₁ + b * rawInvFun φ t₂) := by
      simpa only [smul_eq_mul, apply_rawInvFun h0 hcont hconc htop ht₁,
        apply_rawInvFun h0 hcont hconc htop ht₂] using hconc.2 hy₁ hy₂ ha hb hab
    by_contra! hlt
    have hlt' := hsm (add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂))
      (rawInvFun_nonneg h0 hcont htop _) hlt
    rw [apply_rawInvFun h0 hcont hconc htop (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂))]
      at hlt'
    exact hlt'.not_ge hφ_comb
  continuousOn' := by
    have hsm := strictMonoOn_of_concaveOn_tendsto_atTop hconc htop
    have hsm_f : StrictMonoOn (rawInvFun φ) (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦
      not_le.1 fun hge ↦ hlt.not_ge <| by
        have h := hsm.monotoneOn (rawInvFun_nonneg h0 hcont htop t₂)
          (rawInvFun_nonneg h0 hcont htop t₁) hge
        rwa [apply_rawInvFun h0 hcont hconc htop ht₂, apply_rawInvFun h0 hcont hconc htop ht₁] at h
    intro t ht
    have hφ_nn : ∀ y ≥ 0, 0 ≤ φ y := fun y hy ↦ by
      simpa [h0 0 le_rfl] using hsm.monotoneOn le_rfl hy hy
    have hright : ContinuousWithinAt (rawInvFun φ) (Set.Ici t) t :=
      hsm_f.continuousWithinAt_right_of_surjOn
        (Filter.mem_of_superset self_mem_nhdsWithin (Ici_subset_Ici.2 ht)) fun y hy ↦
        let hy0 := (rawInvFun_nonneg h0 hcont htop t).trans hy.le
        ⟨φ y, hφ_nn y hy0, rawInvFun_apply_self h0 hconc htop hy0⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · exact hright
    · have hleft : ContinuousWithinAt (rawInvFun φ) (Set.Iic t) t :=
        hsm_f.continuousWithinAt_left_of_exists_between
          (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds htpos)) fun b hb ↦
          ⟨φ (max 0 b), hφ_nn _ (le_max_left 0 b), by
            rw [rawInvFun_apply_self h0 hconc htop (le_max_left 0 b)]
            exact ⟨le_max_right 0 b, max_lt (rawInvFun_pos h0 hcont hconc htop htpos) hb⟩⟩
      exact (continuousAt_iff_continuous_left'_right'.2
        ⟨hleft.mono Iio_subset_Iic_self, hright.mono Ioi_subset_Ici_self⟩).continuousWithinAt

/-- Function-level definitional formula for `orliczFunOfInv`. -/
theorem orliczFunOfInv_def (φ : ℝ → ℝ) (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) : ⇑(orliczFunOfInv φ h0 hcont hconc htop) =
      fun t : ℝ ↦ if t ≤ 0 then 0 else sInf {y : ℝ | 0 ≤ y ∧ t ≤ φ y} := by rfl

/-- Pointwise definitional formula for `orliczFunOfInv`. -/
theorem orliczFunOfInv_apply (φ : ℝ → ℝ) (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) (t : ℝ) : orliczFunOfInv φ h0 hcont hconc htop t =
      if t ≤ 0 then 0 else sInf {y : ℝ | 0 ≤ y ∧ t ≤ φ y} := by rfl

/-- Evaluating `orliczFunOfInv φ ...` at `φ y` recovers `y` for all `y ≥ 0`. -/
@[simp] theorem orliczFunOfInv_apply_self (φ : ℝ → ℝ) (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) {y : ℝ} (hy : 0 ≤ y) :
    orliczFunOfInv φ h0 hcont hconc htop (φ y) = y := rawInvFun_apply_self h0 hconc htop hy

/-- Evaluating `φ` at `orliczFunOfInv φ ... t` recovers `t` for all `t ≥ 0`. -/
theorem apply_orliczFunOfInv (φ : ℝ → ℝ) (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    φ (orliczFunOfInv φ h0 hcont hconc htop t) = t := apply_rawInvFun h0 hcont hconc htop ht

/-- The monotone inverse `(orliczFunOfInv φ ...).inv` equals `φ` identically on `ℝ`. -/
@[simp, grind =] theorem inv_orliczFunOfInv (φ : ℝ → ℝ) (h0 : ∀ y ≤ 0, φ y = 0)
    (hcont : ContinuousOn φ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) φ)
    (htop : Tendsto φ atTop atTop) (y : ℝ) :
    (orliczFunOfInv φ h0 hcont hconc htop).inv y = φ y := by
  set Φ := orliczFunOfInv φ h0 hcont hconc htop
  rcases le_or_gt y 0 with hy | hy
  · rw [Φ.inv_of_nonpos hy, h0 y hy]
  · have hφ_nn : 0 ≤ φ y := by
      simpa [h0 0 le_rfl] using
        (strictMonoOn_of_concaveOn_tendsto_atTop hconc htop).monotoneOn le_rfl hy.le hy.le
    exact (congrArg Φ.inv (orliczFunOfInv_apply_self φ h0 hcont hconc htop hy.le)).symm.trans
      (Φ.inv_apply hφ_nn)

end InverseOrliczBuilder

section PiecewiseConcavity

private lemma concave_comb_piecewise_ordered {f f₁ f₂ : ℝ → ℝ} {m : ℝ}
    (hf₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = f₁ u) (hf₂ : ∀ u ∈ Set.Ici (1 : ℝ), f u = f₂ u)
    (hc₁ : ConcaveOn ℝ (Set.Icc 0 1) f₁) (hc₂ : ConcaveOn ℝ (Set.Ici 1) f₂)
    (hm₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, f₁ u ≤ f₁ 1 + m * (u - 1))
    (hm₂ : ∀ u ∈ Set.Ici (1 : ℝ), f₂ u ≤ f₂ 1 + m * (u - 1))
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * f x + b * f y ≤ f (a * x + b * y) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hf1_eq₁ : f 1 = f₁ 1 := hf₁ 1 ⟨zero_le_one, le_rfl⟩
  have hf1_eq₂ : f 1 = f₂ 1 := hf₂ 1 le_rfl
  rcases le_or_gt y 1 with hy1 | hy1
  · have hx_m : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, hxy.trans hy1⟩
    have hy_m : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy, hy1⟩
    have hz_m : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [smul_eq_mul] using (convex_Icc (0 : ℝ) 1) hx_m hy_m ha hb hab
    rw [hf₁ x hx_m, hf₁ y hy_m, hf₁ _ hz_m]
    simpa only [smul_eq_mul] using hc₁.2 hx_m hy_m ha hb hab
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hz_m : a * x + b * y ∈ Set.Ici (1 : ℝ) := by
        simpa only [smul_eq_mul] using (convex_Ici (1 : ℝ)) hx1 hy1.le ha hb hab
      rw [hf₂ x hx1, hf₂ y hy1.le, hf₂ _ hz_m]
      simpa only [smul_eq_mul] using hc₂.2 hx1 hy1.le ha hb hab
    · have hyx : 0 < y - x := sub_pos.2 (hx1.trans hy1)
      set θ : ℝ := (y - 1) / (y - x)
      have hθ0 : 0 < θ := div_pos (sub_pos.2 hy1) hyx
      have h1θ : 0 < 1 - θ := (show 1 - θ = (1 - x) / (y - x) by
        dsimp [θ]; field_simp [hyx.ne']; ring) ▸ div_pos (sub_pos.2 hx1) hyx
      have hθ_comb : θ * x + (1 - θ) * y = 1 := by dsimp [θ]; field_simp [hyx.ne']; ring
      have hfx_le : f x ≤ f 1 + m * (x - 1) :=
        (hf₁ x ⟨hx, hx1.le⟩).trans_le ((hm₁ x ⟨hx, hx1.le⟩).trans_eq (by rw [← hf1_eq₁]))
      have hfy_le : f y ≤ f 1 + m * (y - 1) :=
        (hf₂ y hy1.le).trans_le ((hm₂ y hy1.le).trans_eq (by rw [← hf1_eq₂]))
      have hf1_ge : θ * f x + (1 - θ) * f y ≤ f 1 := by
        have hsum : θ * (f 1 + m * (x - 1)) + (1 - θ) * (f 1 + m * (y - 1)) = f 1 := by
          rw [show θ * (f 1 + m * (x - 1)) + (1 - θ) * (f 1 + m * (y - 1)) =
            f 1 + m * ((θ * x + (1 - θ) * y) - 1) by ring, hθ_comb, sub_self, mul_zero, add_zero]
        linarith [mul_le_mul_of_nonneg_left hfx_le hθ0.le,
          mul_le_mul_of_nonneg_left hfy_le h1θ.le]
      set z : ℝ := a * x + b * y
      rcases le_total z 1 with hz1 | hz1
      · have ha_eq : 1 - b = a := by linarith
        have hb_le : b ≤ 1 - θ := by
          have hbz : b * (y - x) = z - x := by dsimp [z]; rw [← ha_eq]; ring
          have hθz : (1 - θ) * (y - x) = 1 - x := by
            rw [show (1 - θ) * (y - x) = (θ * x + (1 - θ) * y) - x by ring, hθ_comb]
          nlinarith
        set β : ℝ := b / (1 - θ)
        have hβ0 : 0 ≤ β := div_nonneg hb h1θ.le
        have hα0 : 0 ≤ 1 - β := sub_nonneg.2 ((div_le_one h1θ).2 hb_le)
        have hβ_mul : β * (1 - θ) = b := div_mul_cancel₀ b h1θ.ne'
        have hz_eq : (1 - β) * x + β * 1 = z := by
          calc (1 - β) * x + β * 1 = (1 - β) * x + β * (θ * x + (1 - θ) * y) := by rw [hθ_comb]
            _ = (1 - β * (1 - θ)) * x + (β * (1 - θ)) * y := by ring
            _ = z := by dsimp [z]; rw [hβ_mul, ha_eq]
        have hc := hc₁.2 ⟨hx, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hα0 hβ0 (sub_add_cancel 1 β)
        simp only [smul_eq_mul, hz_eq] at hc
        rw [← hf₁ x ⟨hx, hx1.le⟩, ← hf1_eq₁,
          ← hf₁ z ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy), hz1⟩] at hc
        have hcomb_f : a * f x + b * f y = (1 - β) * f x + β * (θ * f x + (1 - θ) * f y) := by
          rw [← ha_eq, ← hβ_mul]; ring
        linarith [mul_le_mul_of_nonneg_left hf1_ge hβ0]
      · have hb_eq : 1 - a = b := by linarith
        have ha_le : a ≤ θ := by
          have haz : a * (y - x) = y - z := by dsimp [z]; rw [← hb_eq]; ring
          have hθz : θ * (y - x) = y - 1 := div_mul_cancel₀ (y - 1) hyx.ne'
          nlinarith
        set α : ℝ := a / θ
        have hα0 : 0 ≤ α := div_nonneg ha hθ0.le
        have hβ0 : 0 ≤ 1 - α := sub_nonneg.2 ((div_le_one hθ0).2 ha_le)
        have hα_mul : α * θ = a := div_mul_cancel₀ a hθ0.ne'
        have hz_eq : α * 1 + (1 - α) * y = z := by
          calc α * 1 + (1 - α) * y = α * (θ * x + (1 - θ) * y) + (1 - α) * y := by rw [hθ_comb]
            _ = (α * θ) * x + (1 - α * θ) * y := by ring
            _ = z := by dsimp [z]; rw [hα_mul, hb_eq]
        have hc := hc₂.2 le_rfl hy1.le hα0 hβ0 (add_sub_cancel α 1)
        simp only [smul_eq_mul, hz_eq] at hc
        rw [← hf1_eq₂, ← hf₂ y hy1.le, ← hf₂ z hz1] at hc
        have hcomb_f : a * f x + b * f y = α * (θ * f x + (1 - θ) * f y) + (1 - α) * f y := by
          rw [← hb_eq, ← hα_mul]; ring
        linarith [mul_le_mul_of_nonneg_left hf1_ge hα0]

/-- Gluing criterion for concavity on `[0, ∞)` across `u = 1` via a common supporting slope `m` at
`u = 1`. -/
theorem concaveOn_Ici_of_piecewise_one {f f₁ f₂ : ℝ → ℝ} {m : ℝ}
    (hf₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = f₁ u) (hf₂ : ∀ u ∈ Set.Ici (1 : ℝ), f u = f₂ u)
    (hc₁ : ConcaveOn ℝ (Set.Icc 0 1) f₁) (hc₂ : ConcaveOn ℝ (Set.Ici 1) f₂)
    (hm₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, f₁ u ≤ f₁ 1 + m * (u - 1))
    (hm₂ : ∀ u ∈ Set.Ici (1 : ℝ), f₂ u ≤ f₂ 1 + m * (u - 1)) :
    ConcaveOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact concave_comb_piecewise_ordered hf₁ hf₂ hc₁ hc₂ hm₁ hm₂ hx hxy ha hb hab
  · simpa only [add_comm] using concave_comb_piecewise_ordered hf₁ hf₂ hc₁ hc₂ hm₁ hm₂
      hy hyx hb ha (add_comm b a ▸ hab)

end PiecewiseConcavity

section LogPowerProfiles

private lemma rpow_neg_anti {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb : 0 ≤ b) :
    y ^ (-b) ≤ x ^ (-b) := by
  rw [Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx b) (Real.rpow_le_rpow hx.le hxy hb)

private def affineLogPow (p s α u : ℝ) : ℝ := u ^ p * (1 + s * Real.log u) ^ α

private lemma rpow_log_neg_eq (r b : ℝ) :
    (fun u : ℝ ↦ u ^ r * (1 + Real.log u) ^ (-b)) = affineLogPow r 1 (-b) := by
  ext u; simp [affineLogPow]

private lemma hasDerivAt_affineLogPow {p s α u : ℝ} (hu : 0 < u) (ht : 0 < 1 + s * Real.log u) :
    HasDerivAt (affineLogPow p s α)
      (p * affineLogPow (p - 1) s α u + s * α * affineLogPow (p - 1) s (α - 1) u) u := by
  have h1 := Real.hasDerivAt_rpow_const (x := u) (p := p) (Or.inl hu.ne')
  have hlog : HasDerivAt (fun x : ℝ ↦ 1 + s * Real.log x) (s * u⁻¹) u := by
    simpa using ((Real.hasDerivAt_log hu.ne').const_mul s).const_add 1
  refine (h1.mul (hlog.rpow_const (p := α) (Or.inl ht.ne'))).congr_deriv ?_
  have hur : u ^ p * u⁻¹ = u ^ (p - 1) := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]; ring_nf
  dsimp [affineLogPow]
  rw [show p * u ^ (p - 1) * (1 + s * Real.log u) ^ α +
        u ^ p * (s * u⁻¹ * α * (1 + s * Real.log u) ^ (α - 1)) =
      p * (u ^ (p - 1) * (1 + s * Real.log u) ^ α) +
        s * α * ((u ^ p * u⁻¹) * (1 + s * Real.log u) ^ (α - 1)) by ring, hur]

private def affineLogPowDeriv1 (r s α u : ℝ) : ℝ :=
  r * affineLogPow (r - 1) s α u + s * α * affineLogPow (r - 1) s (α - 1) u

private def affineLogPowDeriv2 (r s α u : ℝ) : ℝ :=
  u ^ (r - 2) * (1 + s * Real.log u) ^ (α - 2) *
    (r * (r - 1) * (1 + s * Real.log u) ^ 2 + s * α * (2 * r - 1) * (1 + s * Real.log u) +
      s ^ 2 * α * (α - 1))

private lemma hasDerivAt_affineLogPowDeriv1 {r s α u : ℝ} (hu : 0 < u)
    (ht : 0 < 1 + s * Real.log u) :
    HasDerivAt (affineLogPowDeriv1 r s α) (affineLogPowDeriv2 r s α u) u := by
  have hd1 := (hasDerivAt_affineLogPow (p := r - 1) (s := s) (α := α) hu ht).const_mul r
  have hd2 := (hasDerivAt_affineLogPow (p := r - 1) (s := s) (α := α - 1) hu ht).const_mul (s * α)
  refine (hd1.add hd2).congr_deriv ?_
  set t : ℝ := 1 + s * Real.log u
  have ht2 : t ^ α = t ^ (α - 2) * t ^ 2 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring
  have ht1 : t ^ (α - 1) = t ^ (α - 2) * t := by rw [← Real.rpow_add_one ht.ne']; congr 1; ring
  dsimp [affineLogPowDeriv2, affineLogPow]
  change r * ((r - 1) * (u ^ (r - 1 - 1) * t ^ α) + s * α * (u ^ (r - 1 - 1) * t ^ (α - 1))) +
      s * α * ((r - 1) * (u ^ (r - 1 - 1) * t ^ (α - 1)) +
        s * (α - 1) * (u ^ (r - 1 - 1) * t ^ (α - 1 - 1))) =
    u ^ (r - 2) * t ^ (α - 2) *
      (r * (r - 1) * t ^ 2 + s * α * (2 * r - 1) * t + s ^ 2 * α * (α - 1))
  rw [show r - 1 - 1 = r - 2 by ring, show α - 1 - 1 = α - 2 by ring, ht2, ht1]; ring

/-- Concavity of `u ↦ u ^ r * (1 + log u) ^ (-b)` on `[1, ∞)` for `0 < r < 1` and
`0 ≤ b ≤ √(1 - r) - (1 - r)`. -/
theorem concaveOn_Ici_one_rpow_log_neg {r b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb0 : 0 ≤ b)
    (hb : b ≤ Real.sqrt (1 - r) - (1 - r)) :
    ConcaveOn ℝ (Set.Ici 1) (fun u ↦ u ^ r * (1 + Real.log u) ^ (-b)) := by
  rw [rpow_log_neg_eq]
  have hcont : ContinuousOn (affineLogPow r 1 (-b)) (Set.Ici 1) := fun u hu ↦
    ((Real.continuousAt_rpow_const u r (Or.inl (zero_lt_one.trans_le hu).ne')).mul
      ((continuousAt_const.add (continuousAt_const.mul
        (Real.continuousAt_log (zero_lt_one.trans_le hu).ne'))).rpow_const
          (Or.inl (by dsimp; linarith [Real.log_nonneg hu])))).continuousWithinAt
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 1)
    (f' := affineLogPowDeriv1 r 1 (-b)) (f'' := affineLogPowDeriv2 r 1 (-b)) hcont
    (fun u hu ↦ by
      rw [interior_Ici] at hu
      exact (hasDerivAt_affineLogPow (zero_lt_one.trans hu)
        (by linarith [Real.log_pos hu])).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Ici] at hu
      exact (hasDerivAt_affineLogPowDeriv1 (zero_lt_one.trans hu)
        (by linarith [Real.log_pos hu])).hasDerivWithinAt) fun u hu ↦ ?_
  rw [interior_Ici] at hu
  set t : ℝ := 1 + 1 * Real.log u
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [Real.log_pos hu]
  have hsqrt_le : Real.sqrt (1 - r) ≤ 1 - r / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hQ1 : (b + (1 - r)) ^ 2 - (1 - r) ≤ 0 := by
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ b + (1 - r))
      (by linarith : b + (1 - r) ≤ Real.sqrt (1 - r)) 2
    rw [Real.sq_sqrt (by linarith)] at hsq; linarith
  have hlin : 2 * r * (r - 1) - b * (2 * r - 1) ≤ 0 := by
    rcases le_or_gt (1 / 2 : ℝ) r with hr_half | hr_half <;> nlinarith
  have hquad : r * (r - 1) * t ^ 2 + 1 * (-b) * (2 * r - 1) * t +
      1 ^ 2 * (-b) * (-b - 1) ≤ 0 := by
    have hid : r * (r - 1) * t ^ 2 + 1 * (-b) * (2 * r - 1) * t + 1 ^ 2 * (-b) * (-b - 1) =
        ((b + (1 - r)) ^ 2 - (1 - r)) + (2 * r * (r - 1) - b * (2 * r - 1)) * (t - 1) +
          r * (r - 1) * (t - 1) ^ 2 := by ring
    linarith [mul_nonpos_of_nonpos_of_nonneg hlin (sub_nonneg.2 ht1),
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith : r * (r - 1) ≤ 0) (sq_nonneg (t - 1))]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
      (Real.rpow_nonneg (zero_lt_one.trans_le ht1).le _)) hquad

/-- Upper tangent-line bound at `u = 1` for `u ↦ u ^ r * (1 + log u) ^ (-b)` on `[1, ∞)`. -/
theorem rpow_log_neg_le_tangent_one {r b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb0 : 0 ≤ b)
    (hb : b ≤ Real.sqrt (1 - r) - (1 - r)) (u : ℝ) (hu : 1 ≤ u) :
    u ^ r * (1 + Real.log u) ^ (-b) ≤ 1 + (r - b) * (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hu1
  · simp
  · have hd : HasDerivAt (fun x : ℝ ↦ x ^ r * (1 + Real.log x) ^ (-b)) (r - b) 1 := by
      rw [rpow_log_neg_eq]
      exact (hasDerivAt_affineLogPow (p := r) (s := 1) (α := -b) zero_lt_one
        (by norm_num [Real.log_one])).congr_deriv (by simp [affineLogPow]; ring)
    have hsl := (concaveOn_Ici_one_rpow_log_neg hr0 hr1 hb0 hb).slope_le_of_hasDerivAt
      le_rfl hu hu1 hd
    rw [slope_def_field] at hsl; simp only [Real.one_rpow, Real.log_one, add_zero, one_mul] at hsl
    linarith [(div_le_iff₀ (sub_pos.2 hu1)).1 hsl]

/-- Divergence to `+∞` at `+∞` of `u ↦ u ^ r * (1 + log u) ^ (-b)` for `0 < r` and `0 ≤ b`. -/
theorem tendsto_rpow_log_neg_atTop {r b : ℝ} (hr0 : 0 < r) (hb0 : 0 ≤ b) :
    Tendsto (fun u : ℝ ↦ u ^ r * (1 + Real.log u) ^ (-b)) atTop atTop := by
  set s : ℝ := min 1 (r / (2 * (b + 1)))
  have hs0 : 0 < s := lt_min zero_lt_one (div_pos hr0 (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hbs : b * s ≤ r / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hb0).trans
    (by rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (by linarith : 0 < r - b * s))
    |>.const_mul_atTop' (Real.rpow_pos_of_pos (inv_pos.2 hs0) (-b)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu; have hlog_nn := Real.log_nonneg hu
  have hlog_bound : 1 + Real.log u ≤ s⁻¹ * u ^ s := (le_inv_mul_iff₀ hs0).2
    ((by nlinarith : s * (1 + Real.log u) ≤ Real.log u * s + 1).trans
      (Real.rpow_def_of_pos hu0 s ▸ Real.add_one_le_exp (Real.log u * s)))
  have hrpow_ge := rpow_neg_anti (by linarith : 0 < 1 + Real.log u) hlog_bound hb0
  have hrew : u ^ r * (s⁻¹ * u ^ s) ^ (-b) = (s⁻¹) ^ (-b) * u ^ (r - b * s) := by
    rw [Real.mul_rpow (inv_nonneg.2 hs0.le) (Real.rpow_nonneg hu0.le s), ← Real.rpow_mul hu0.le,
      show u ^ r * ((s⁻¹) ^ (-b) * u ^ (s * -b)) = (s⁻¹) ^ (-b) * (u ^ r * u ^ (s * -b)) by ring,
      ← Real.rpow_add hu0]
    congr 2; ring
  exact hrew.symm.trans_le (mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg hu0.le r))

/-- Sharpness of concavity on `(1, ∞)`: if `b > √(1 - r) - (1 - r)` (`r < 1`), then
`u ↦ u ^ r * (1 + log u) ^ (-b)` is not concave on `(1, ∞)`. -/
theorem not_concaveOn_Ioi_one_rpow_log_neg {r b : ℝ} (hr1 : r < 1)
    (hb : Real.sqrt (1 - r) - (1 - r) < b) :
    ¬ ConcaveOn ℝ (Set.Ioi 1) (fun u ↦ u ^ r * (1 + Real.log u) ^ (-b)) := by
  rw [rpow_log_neg_eq]; intro hconc
  set g : ℝ → ℝ := affineLogPow r 1 (-b); set g₁ : ℝ → ℝ := affineLogPowDeriv1 r 1 (-b)
  have hd2 : HasDerivAt g₁ (affineLogPowDeriv2 r 1 (-b) 1) 1 :=
    hasDerivAt_affineLogPowDeriv1 zero_lt_one (by norm_num [Real.log_one])
  have hg2_one : 0 < affineLogPowDeriv2 r 1 (-b) 1 := by
    have hsq := pow_lt_pow_left₀ (by linarith : Real.sqrt (1 - r) < b + (1 - r))
      (Real.sqrt_pos.2 (sub_pos.2 hr1)).le (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (sub_pos.2 hr1).le] at hsq
    have hid : affineLogPowDeriv2 r 1 (-b) 1 = (b + (1 - r)) ^ 2 - (1 - r) := by
      simp [affineLogPowDeriv2, Real.log_one]; ring
    linarith
  obtain ⟨t, htsl, ht0⟩ := ((hd2.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds hg2_one)).and self_mem_nhdsWithin).exists
  have hu1 : 1 < 1 + t := by linarith [ht0]
  have hg1_lt : g₁ 1 < g₁ (1 + t) := by
    have ht0' : 0 < t := ht0
    have hpos := mul_pos ht0' (by simpa [smul_eq_mul] using htsl)
    rw [← mul_assoc, mul_inv_cancel₀ ht0'.ne', one_mul, sub_pos] at hpos; exact hpos
  obtain ⟨x, hxlt, hx⟩ := ((hd2.continuousAt.continuousWithinAt.eventually
    (Iio_mem_nhds hg1_lt)).and (Ioo_mem_nhdsGT hu1)).exists
  have hd_gt : ∀ z : ℝ, 1 < z → HasDerivAt g (g₁ z) z := fun z hz ↦
    hasDerivAt_affineLogPow (zero_lt_one.trans hz) (by linarith [Real.log_pos hz])
  have hsl1 := hconc.slope_le_of_hasDerivAt hx.1 hu1 hx.2 (hd_gt x hx.1)
  have hsl2 := hconc.le_slope_of_hasDerivAt hx.1 hu1 hx.2 (hd_gt (1 + t) hu1)
  have hxlt' : g₁ x < g₁ (1 + t) := hxlt
  exact hxlt'.not_ge (hsl2.trans hsl1)

/-- Sharpness of concavity on `[1, ∞)`: if `b > √(1 - r) - (1 - r)` (`r < 1`), then
`u ↦ u ^ r * (1 + log u) ^ (-b)` is not concave on `[1, ∞)`. -/
theorem not_concaveOn_Ici_one_rpow_log_neg {r b : ℝ} (hr1 : r < 1)
    (hb : Real.sqrt (1 - r) - (1 - r) < b) :
    ¬ ConcaveOn ℝ (Set.Ici 1) (fun u ↦ u ^ r * (1 + Real.log u) ^ (-b)) :=
  fun h ↦ not_concaveOn_Ioi_one_rpow_log_neg hr1 hb (h.subset Ioi_subset_Ici_self (convex_Ioi 1))

/-- Any function `f : ℝ → ℝ` agreeing with `u ^ r * (1 + log u) ^ (-b)` on `[1, ∞)` fails to be
concave on `(0, ∞)` whenever `r < 1` and `b > √(1 - r) - (1 - r)`. -/
theorem not_concaveOn_Ioi_zero_of_eqOn_Ici_one_rpow_log_neg {r b : ℝ} (hr1 : r < 1)
    (hb : Real.sqrt (1 - r) - (1 - r) < b) {f : ℝ → ℝ}
    (hf : ∀ u : ℝ, 1 ≤ u → f u = u ^ r * (1 + Real.log u) ^ (-b)) :
    ¬ ConcaveOn ℝ (Set.Ioi 0) f := fun hconc ↦
  not_concaveOn_Ici_one_rpow_log_neg hr1 hb ⟨convex_Ici 1, fun x hx y hy a c ha hc hac ↦ by
    have hz1 : 1 ≤ a * x + c * y := by
      simpa only [Set.mem_Ici, smul_eq_mul] using (convex_Ici (1 : ℝ)) hx hy ha hc hac
    simpa only [smul_eq_mul, hf x hx, hf y hy, hf (a * x + c * y) hz1] using
      hconc.2 (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy) ha hc hac⟩

/-- Continuity on `[0, 1]` of `u ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * log u) ^ a` for `0 < r`,
`0 ≤ c`, and `0 ≤ a`. -/
theorem continuousOn_Icc_zero_one_rpow_log_pos {r c a : ℝ} (hr0 : 0 < r) (hc0 : 0 ≤ c)
    (ha0 : 0 ≤ a) : ContinuousOn
      (fun u : ℝ ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * Real.log u) ^ a) (Set.Icc 0 1) := by
  set h : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * Real.log u) ^ a
  have htend_pow : ∀ {s : ℝ}, 0 < s → Tendsto (fun x : ℝ ↦ x ^ s) (𝓝 0) (𝓝 0) := fun hs ↦ by
    simpa [Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).continuousAt (x := 0)).tendsto
  intro u hu; rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have htend : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) := by
      rw [show h 0 = 0 by simp [h]]
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · refine ((htend_pow hr0).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx using by simp [h, not_le.2 hx.out]
      · have hr_div : 0 < r / a := div_pos hr0 ha_pos
        have hbase : Tendsto (fun x : ℝ ↦ x ^ (r / a) - c * (Real.log x * x ^ (r / a)))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using ((htend_pow hr_div).mono_left nhdsWithin_le_nhds).sub
            ((tendsto_log_mul_rpow_nhdsGT_zero hr_div).const_mul c)
        refine ((htend_pow ha_pos).comp hbase).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        have ht_nn : 0 ≤ 1 - c * Real.log x := by
          linarith [mul_nonpos_of_nonneg_of_nonpos hc0 (Real.log_nonpos hx.1.le hx.2.le)]
        change (x ^ (r / a) - c * (Real.log x * x ^ (r / a))) ^ a = h x
        rw [show x ^ (r / a) - c * (Real.log x * x ^ (r / a)) =
            x ^ (r / a) * (1 - c * Real.log x) by ring,
          Real.mul_rpow (Real.rpow_nonneg hx.1.le _) ht_nn, ← Real.rpow_mul hx.1.le,
          div_mul_cancel₀ r ha_pos.ne']; simp [h, not_le.2 hx.1]
    exact (continuousWithinAt_insert_self.2 htend).mono fun x hx ↦ hx.1.eq_or_lt.imp Eq.symm id
  · have ht0 : 0 < 1 - c * Real.log u := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hc0 (Real.log_nonpos hu0.le hu.2)]
    have hcont_pos : ContinuousAt (fun x : ℝ ↦ x ^ r * (1 - c * Real.log x) ^ a) u :=
      (Real.continuousAt_rpow_const u r (Or.inl hu0.ne')).mul
        ((continuousAt_const.sub (continuousAt_const.mul
          (Real.continuousAt_log hu0.ne'))).rpow_const (Or.inl ht0.ne'))
    have hev : (fun x : ℝ ↦ x ^ r * (1 - c * Real.log x) ^ a) =ᶠ[𝓝 u] h := by
      filter_upwards [Ioi_mem_nhds hu0] with x hx using by simp [h, not_le.2 hx]
    exact (hcont_pos.congr hev).continuousWithinAt

/-- Concavity on `[0, 1]` of `u ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * log u) ^ a` when
`0 < r < 1`, `1 ≤ c`, `0 ≤ a`, and `c * a ≤ r`. -/
theorem concaveOn_Icc_zero_one_rpow_log_pos {r c a : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 1 ≤ c)
    (ha0 : 0 ≤ a) (hca : c * a ≤ r) : ConcaveOn ℝ (Set.Icc 0 1)
      (fun u ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * Real.log u) ^ a) := by
  set h : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * Real.log u) ^ a
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have ha1 : a < 1 := (by nlinarith : a ≤ r).trans_lt hr1
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := affineLogPowDeriv1 r (-c) a) (f'' := affineLogPowDeriv2 r (-c) a)
    (continuousOn_Icc_zero_one_rpow_log_pos hr0 hc0 ha0) ?_ ?_ ?_
  · intro u hu; rw [interior_Icc] at hu
    have hd := hasDerivAt_affineLogPow (p := r) (s := -c) (α := a) hu.1
      (by nlinarith [Real.log_neg hu.1 hu.2])
    have hev : affineLogPow r (-c) a =ᶠ[𝓝 u] h := by
      filter_upwards [Ioi_mem_nhds hu.1] with x hx
      simp [affineLogPow, h, not_le.2 hx, sub_eq_add_neg, neg_mul]
    exact (hd.congr_of_eventuallyEq hev.symm).hasDerivWithinAt
  · intro u hu; rw [interior_Icc] at hu
    exact (hasDerivAt_affineLogPowDeriv1 hu.1
      (by nlinarith [Real.log_neg hu.1 hu.2])).hasDerivWithinAt
  · intro u hu; rw [interior_Icc] at hu
    set t : ℝ := 1 + (-c) * Real.log u
    have ht0 : 0 < t := by dsimp [t]; nlinarith [Real.log_neg hu.1 hu.2]
    have hP_nonpos : r * (r - 1) * t ^ 2 + (-c) * a * (2 * r - 1) * t +
        (-c) ^ 2 * a * (a - 1) ≤ 0 := by
      rcases le_or_gt (1 / 2 : ℝ) r with hr_half | hr_half
      · have h1 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith : r * (r - 1) ≤ 0) (sq_nonneg t)
        have h2 : (-c) * a * (2 * r - 1) * t ≤ 0 := by
          rw [show (-c) * a * (2 * r - 1) * t = -((c * a) * ((2 * r - 1) * t)) by ring, neg_nonpos]
          exact mul_nonneg (mul_nonneg hc0 ha0) (mul_nonneg (by linarith) ht0.le)
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sq_nonneg (-c)) ha0) (by linarith : a - 1 ≤ 0)]
      · have hid : 4 * r * (1 - r) *
            (r * (r - 1) * t ^ 2 + (-c) * a * (2 * r - 1) * t + (-c) ^ 2 * a * (a - 1)) =
            -(2 * r * (1 - r) * t - c * a * (1 - 2 * r)) ^ 2 +
              c ^ 2 * a * (a - 4 * r * (1 - r)) := by ring
        refine nonpos_of_mul_nonpos_right ?_ (by nlinarith : 0 < 4 * r * (1 - r)); rw [hid]
        linarith [sq_nonneg (2 * r * (1 - r) * t - c * a * (1 - 2 * r)),
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg c) ha0)
            (by nlinarith : a - 4 * r * (1 - r) ≤ 0)]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg ht0.le _)) hP_nonpos

/-- Upper tangent-line bound at `u = 1` for
`u ↦ if u ≤ 0 then 0 else u ^ r * (1 - c * log u) ^ a` on `[0, 1]`. -/
theorem rpow_log_pos_le_tangent_one {r c a : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 1 ≤ c)
    (ha0 : 0 ≤ a) (hca : c * a ≤ r) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (if u ≤ 0 then 0 else u ^ r * (1 - c * Real.log u) ^ a) ≤ 1 + (r - c * a) * (u - 1) := by
  set h : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x ^ r * (1 - c * Real.log x) ^ a
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · norm_num
  · have hd0 := hasDerivAt_affineLogPow (p := r) (s := -c) (α := a) zero_lt_one (by simp)
    have hev : affineLogPow r (-c) a =ᶠ[𝓝 1] h := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
      simp [affineLogPow, h, not_le.2 hx, sub_eq_add_neg, neg_mul]
    have hd : HasDerivAt h (r - c * a) 1 :=
      (hd0.congr_of_eventuallyEq hev.symm).congr_deriv (by simp [affineLogPow]; ring)
    have hsl := (concaveOn_Icc_zero_one_rpow_log_pos hr0 hr1 hc ha0 hca).le_slope_of_hasDerivAt
      hu ⟨zero_le_one, le_rfl⟩ hu1 hd
    rw [slope_def_field] at hsl; change r - c * a ≤ (h 1 - h u) / (1 - u) at hsl
    rw [show h 1 = 1 by norm_num [h]] at hsl; linarith [(le_div_iff₀ (sub_pos.2 hu1)).1 hsl]

/-- Unified two-branch logarithmic-power inverse profile: `0` on `(-∞, 0]`,
`u ^ r₁ * (1 - c * log u) ^ a` on `(0, 1]`, and `u ^ r₂ * (1 + log u) ^ (-b)` on `(1, ∞)`. -/
def piecewiseLogPowerInv (r₁ c a r₂ b u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if u ≤ 1 then u ^ r₁ * (1 - c * Real.log u) ^ a else u ^ r₂ * (1 + Real.log u) ^ (-b)

/-- Function-level definitional formula for `piecewiseLogPowerInv`. -/
theorem piecewiseLogPowerInv_def (r₁ c a r₂ b : ℝ) :
    piecewiseLogPowerInv r₁ c a r₂ b = fun u : ℝ ↦ if u ≤ 0 then 0
      else if u ≤ 1 then u ^ r₁ * (1 - c * Real.log u) ^ a
      else u ^ r₂ * (1 + Real.log u) ^ (-b) := by rfl

/-- Pointwise definitional formula for `piecewiseLogPowerInv`. -/
theorem piecewiseLogPowerInv_apply (r₁ c a r₂ b u : ℝ) :
    piecewiseLogPowerInv r₁ c a r₂ b u = if u ≤ 0 then 0
      else if u ≤ 1 then u ^ r₁ * (1 - c * Real.log u) ^ a
      else u ^ r₂ * (1 + Real.log u) ^ (-b) := by rfl

/-- On `(-∞, 0]`, `piecewiseLogPowerInv` vanishes. -/
theorem piecewiseLogPowerInv_of_nonpos (r₁ c a r₂ b : ℝ) {u : ℝ} (hu : u ≤ 0) :
    piecewiseLogPowerInv r₁ c a r₂ b u = 0 := ite_eq_left_iff.2 fun h ↦ (h hu).elim

/-- At `0`, `piecewiseLogPowerInv` evaluates to `0`. -/
@[simp] theorem piecewiseLogPowerInv_zero (r₁ c a r₂ b : ℝ) :
    piecewiseLogPowerInv r₁ c a r₂ b 0 = 0 := piecewiseLogPowerInv_of_nonpos r₁ c a r₂ b le_rfl

/-- At `1`, `piecewiseLogPowerInv` evaluates to `1`. -/
@[simp] theorem piecewiseLogPowerInv_one (r₁ c a r₂ b : ℝ) :
    piecewiseLogPowerInv r₁ c a r₂ b 1 = 1 := by norm_num [piecewiseLogPowerInv]

/-- On `(0, 1]`, `piecewiseLogPowerInv` equals `u ^ r₁ * (1 - c * log u) ^ a`. -/
theorem piecewiseLogPowerInv_of_Ioc (r₁ c a r₂ b : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    piecewiseLogPowerInv r₁ c a r₂ b u = u ^ r₁ * (1 - c * Real.log u) ^ a := by
  simp [piecewiseLogPowerInv, not_le.2 hu0, hu1]

/-- On `[1, ∞)`, `piecewiseLogPowerInv` equals `u ^ r₂ * (1 + log u) ^ (-b)`. -/
theorem piecewiseLogPowerInv_of_ge_one (r₁ c a r₂ b : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    piecewiseLogPowerInv r₁ c a r₂ b u = u ^ r₂ * (1 + Real.log u) ^ (-b) := by
  rcases eq_or_lt_of_le hu with rfl | hu1
  · norm_num [piecewiseLogPowerInv]
  · simp [piecewiseLogPowerInv, not_le.2 (zero_lt_one.trans hu1), not_le.2 hu1]

private lemma continuousOn_piecewiseLogPowerInv {r₁ c a r₂ b : ℝ} (hr₁0 : 0 < r₁) (hc0 : 0 ≤ c)
    (ha0 : 0 ≤ a) : ContinuousOn (piecewiseLogPowerInv r₁ c a r₂ b) (Set.Ici 0) := by
  have hc1 : ContinuousOn (piecewiseLogPowerInv r₁ c a r₂ b) (Set.Icc 0 1) :=
    (continuousOn_Icc_zero_one_rpow_log_pos hr₁0 hc0 ha0).congr fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0 <;> simp [piecewiseLogPowerInv, *, not_le.2, hu.2]
  have hc2 : ContinuousOn (piecewiseLogPowerInv r₁ c a r₂ b) (Set.Ici 1) :=
    (ContinuousOn.congr (f := fun u : ℝ ↦ u ^ r₂ * (1 + Real.log u) ^ (-b)) (fun u hu ↦
      ((Real.continuousAt_rpow_const u r₂ (Or.inl (zero_lt_one.trans_le hu).ne')).mul
        ((continuousAt_const.add (Real.continuousAt_log (zero_lt_one.trans_le hu).ne')).rpow_const
          (Or.inl (by dsimp; linarith [Real.log_nonneg hu])))).continuousWithinAt)
      fun u hu ↦ piecewiseLogPowerInv_of_ge_one r₁ c a r₂ b hu)
  intro u hu; rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · refine (hc1 u ⟨hu, hu1.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu1)]
      with x hx0 hx1 using ⟨hx0, hx1.le⟩
  · exact (continuousAt_iff_continuous_left'_right'.2
      ⟨(hc1 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩),
       (hc2 1 le_rfl).mono Ioi_subset_Ici_self⟩).continuousWithinAt
  · exact (hc2 u hu1.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hu1))

/-- Sub-power scaling `φ(k y) ≤ k ^ r₁ φ(y)` (`k ≥ 1`, `y ≥ 0`) for `piecewiseLogPowerInv` when
`r₂ ≤ r₁`, `0 ≤ c`, `0 ≤ a`, `0 ≤ b`. -/
theorem piecewiseLogPowerInv_mul_le {r₁ c a r₂ b : ℝ} (hc0 : 0 ≤ c) (ha0 : 0 ≤ a)
    (hr₂₁ : r₂ ≤ r₁) (hb0 : 0 ≤ b) {k y : ℝ} (hk : 1 ≤ k) (hy : 0 ≤ y) :
    piecewiseLogPowerInv r₁ c a r₂ b (k * y) ≤ k ^ r₁ * piecewiseLogPowerInv r₁ c a r₂ b y := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  rcases eq_or_lt_of_le hy with rfl | hy0
  · simp
  · have hky0 : 0 < k * y := mul_pos hk0 hy0
    have hlow : ∀ z w : ℝ, 0 < z → z ≤ w → w ≤ 1 → piecewiseLogPowerInv r₁ c a r₂ b w ≤
        (w / z) ^ r₁ * piecewiseLogPowerInv r₁ c a r₂ b z := fun z w hz hzw hw1 ↦ by
      have hw0 : 0 < w := hz.trans_le hzw
      rw [piecewiseLogPowerInv_of_Ioc _ _ _ _ _ hw0 hw1,
        piecewiseLogPowerInv_of_Ioc _ _ _ _ _ hz (hzw.trans hw1)]
      have ht_w : 0 ≤ 1 - c * Real.log w := by
        linarith [mul_nonpos_of_nonneg_of_nonpos hc0 (Real.log_nonpos hw0.le hw1)]
      have ht_le : 1 - c * Real.log w ≤ 1 - c * Real.log z := by
        nlinarith [Real.log_le_log hz hzw]
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_w ht_le ha0)
        (Real.rpow_nonneg hw0.le r₁)).trans_eq ?_
      rw [← mul_assoc, ← Real.mul_rpow (div_nonneg hw0.le hz.le) hz.le, div_mul_cancel₀ w hz.ne']
    have hhigh : ∀ z w : ℝ, 1 ≤ z → z ≤ w → piecewiseLogPowerInv r₁ c a r₂ b w ≤
        (w / z) ^ r₁ * piecewiseLogPowerInv r₁ c a r₂ b z := fun z w hz1 hzw ↦ by
      have hz0 : 0 < z := zero_lt_one.trans_le hz1; have hw0 : 0 < w := hz0.trans_le hzw
      rw [piecewiseLogPowerInv_of_ge_one _ _ _ _ _ (hz1.trans hzw),
        piecewiseLogPowerInv_of_ge_one _ _ _ _ _ hz1]
      have hlog_z := Real.log_nonneg hz1; have hlog_le := Real.log_le_log hz0 hzw
      have hpow := rpow_neg_anti (by linarith : 0 < 1 + Real.log z)
        (by linarith : 1 + Real.log z ≤ 1 + Real.log w) hb0
      have hexp := Real.rpow_le_rpow_of_exponent_le ((one_le_div hz0).2 hzw) hr₂₁
      have hrw : w ^ r₂ = (w / z) ^ r₂ * z ^ r₂ := by
        rw [← Real.mul_rpow (div_nonneg hw0.le hz0.le) hz0.le, div_mul_cancel₀ w hz0.ne']
      exact (hrw ▸ mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hz0.le r₂)) hpow
        (Real.rpow_nonneg (by linarith) _) (mul_nonneg
          (Real.rpow_nonneg (div_nonneg hw0.le hz0.le) r₁) (Real.rpow_nonneg hz0.le r₂))).trans_eq
        (by ring)
    have hdiv_ky : k * y / y = k := mul_div_cancel_right₀ k hy0.ne'
    rcases le_or_gt (k * y) 1 with hky1 | hky1
    · simpa [hdiv_ky] using hlow y (k * y) hy0 (le_mul_of_one_le_left hy0.le hk) hky1
    · rcases le_or_gt 1 y with hy1 | hy1
      · simpa [hdiv_ky] using hhigh y (k * y) hy1 (le_mul_of_one_le_left hy0.le hk)
      · have h1 := hlow y 1 hy0 hy1.le le_rfl; have h2 := hhigh 1 (k * y) le_rfl hky1.le
        simp only [piecewiseLogPowerInv_one, mul_one, div_one] at h1 h2
        refine h2.trans ((le_mul_of_one_le_right (Real.rpow_nonneg hky0.le r₁) h1).trans_eq ?_)
        rw [← mul_assoc, ← Real.mul_rpow hky0.le (div_nonneg zero_le_one hy0.le)]
        congr 2; field_simp [hy0.ne']

/-- Bundled `OrliczFun` whose monotone inverse is `piecewiseLogPowerInv r₁ c a r₂ b`. -/
def piecewiseLogPowerOrliczFun {r₁ c a r₂ b : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hc : 1 ≤ c)
    (ha0 : 0 ≤ a) (hca : c * a ≤ r₁) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hb0 : 0 ≤ b)
    (hb : b ≤ Real.sqrt (1 - r₂) - (1 - r₂)) (hslope : r₂ - b ≤ r₁ - c * a) :
    MusielakOrliczSeq.OrliczFun :=
  orliczFunOfInv (piecewiseLogPowerInv r₁ c a r₂ b)
    (fun _ hy ↦ piecewiseLogPowerInv_of_nonpos r₁ c a r₂ b hy)
    (continuousOn_piecewiseLogPowerInv hr₁0 (zero_le_one.trans hc) ha0)
    (concaveOn_Ici_of_piecewise_one
      (f₁ := fun u ↦ if u ≤ 0 then 0 else u ^ r₁ * (1 - c * Real.log u) ^ a)
      (f₂ := fun u ↦ u ^ r₂ * (1 + Real.log u) ^ (-b)) (m := r₁ - c * a)
      (fun u hu ↦ by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0 <;>
          simp [piecewiseLogPowerInv, *, not_le.2, hu.2])
      (fun u hu ↦ piecewiseLogPowerInv_of_ge_one r₁ c a r₂ b hu)
      (concaveOn_Icc_zero_one_rpow_log_pos hr₁0 hr₁1 hc ha0 hca)
      (concaveOn_Ici_one_rpow_log_neg hr₂0 hr₂1 hb0 hb)
      (fun u hu ↦ by
        have h := rpow_log_pos_le_tangent_one hr₁0 hr₁1 hc ha0 hca hu; norm_num at h ⊢; exact h)
      fun u hu ↦ by
        have h := rpow_log_neg_le_tangent_one hr₂0 hr₂1 hb0 hb u hu
        have hmul := mul_le_mul_of_nonneg_right hslope (sub_nonneg.2 hu)
        norm_num; linarith)
    ((tendsto_rpow_log_neg_atTop hr₂0 hb0).congr' <| by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact (piecewiseLogPowerInv_of_ge_one r₁ c a r₂ b hu).symm)

/-- The inverse of `piecewiseLogPowerOrliczFun` is `piecewiseLogPowerInv`. -/
@[simp, grind =] theorem inv_piecewiseLogPowerOrliczFun {r₁ c a r₂ b : ℝ} (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hc : 1 ≤ c) (ha0 : 0 ≤ a) (hca : c * a ≤ r₁) (hr₂0 : 0 < r₂)
    (hr₂1 : r₂ < 1) (hb0 : 0 ≤ b) (hb : b ≤ Real.sqrt (1 - r₂) - (1 - r₂))
    (hslope : r₂ - b ≤ r₁ - c * a) (y : ℝ) :
    (piecewiseLogPowerOrliczFun hr₁0 hr₁1 hc ha0 hca hr₂0 hr₂1 hb0 hb hslope).inv y =
      piecewiseLogPowerInv r₁ c a r₂ b y := inv_orliczFunOfInv _ _ _ _ _ y

/-- Evaluating `piecewiseLogPowerOrliczFun` at `piecewiseLogPowerInv ... y` recovers `y` (`y ≥ 0`).
-/
@[simp] theorem piecewiseLogPowerOrliczFun_apply_inv {r₁ c a r₂ b : ℝ} (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hc : 1 ≤ c) (ha0 : 0 ≤ a) (hca : c * a ≤ r₁) (hr₂0 : 0 < r₂)
    (hr₂1 : r₂ < 1) (hb0 : 0 ≤ b) (hb : b ≤ Real.sqrt (1 - r₂) - (1 - r₂))
    (hslope : r₂ - b ≤ r₁ - c * a) {y : ℝ} (hy : 0 ≤ y) :
    piecewiseLogPowerOrliczFun hr₁0 hr₁1 hc ha0 hca hr₂0 hr₂1 hb0 hb hslope
      (piecewiseLogPowerInv r₁ c a r₂ b y) = y := orliczFunOfInv_apply_self _ _ _ _ _ hy

/-- Whenever `r₂ ≤ r₁`, the Young complement of `piecewiseLogPowerOrliczFun` satisfies
`SatisfiesPaperDelta2`. -/
theorem satisfiesPaperDelta2_youngComplement_piecewiseLogPowerOrliczFun {r₁ c a r₂ b : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hc : 1 ≤ c) (ha0 : 0 ≤ a) (hca : c * a ≤ r₁)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hb0 : 0 ≤ b) (hb : b ≤ Real.sqrt (1 - r₂) - (1 - r₂))
    (hslope : r₂ - b ≤ r₁ - c * a) (hr₂₁ : r₂ ≤ r₁) :
    SatisfiesPaperDelta2 (youngComplement (ofRealYoung
      (piecewiseLogPowerOrliczFun hr₁0 hr₁1 hc ha0 hca hr₂0 hr₂1 hb0 hb hslope))) := by
  refine satisfiesPaperDelta2_youngComplement_of_inv_mul_rpow_le _ ((one_lt_div hr₁0).2 hr₁1)
    fun k y hk hy ↦ ?_
  rw [inv_piecewiseLogPowerOrliczFun, inv_piecewiseLogPowerOrliczFun, one_div_one_div]
  exact piecewiseLogPowerInv_mul_le (zero_le_one.trans hc) ha0 hr₂₁ hb0 hk hy

end LogPowerProfiles

end Papers.arxiv_2302_09538
