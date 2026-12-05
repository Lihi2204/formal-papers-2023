module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, "Integral means of
   solutions of the one-dimensional Poisson equation with Robin boundary conditions",
   arXiv:2312.12535v1, https://arxiv.org/abs/2312.12535, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128706. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Polarization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Semicontinuity.Defs
import PaperLib.MeasureTheory.Function.SymmetricRearrangement
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Function.DecreasingRearrangement

/-!
# Decreasing and Symmetric Decreasing Rearrangements on Subsets of `ℝ`

One-dimensional decreasing rearrangement `f*`, symmetric decreasing rearrangement `f#`,
equidistribution (`IsRearrangementOn`), canonical real-valued rearrangement `robinSDR` on
`[-π, π]`, and fundamental monotonicity, right-continuity, lower semicontinuity, and
equidistribution properties on measurable subsets `X ⊆ ℝ`, formalized from `arXiv:2312.12535v1`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.12535».decrRearrOn`, `Papers.«arxiv-2312.12535».symmRearrOn`,
  `Papers.«arxiv-2312.12535».IsRearrangementOn`, `Papers.«arxiv-2312.12535».robinSDR`.
* `Papers.«arxiv-2312.12535».decrRearrOn_eq_toEReal`,
  `Papers.«arxiv-2312.12535».coe_robinSDR_eq_symmRearrOn`,
  `Papers.«arxiv-2312.12535».coe_robinSDR_zero_eq_symmRearrOn`.
* `Papers.«arxiv-2312.12535».antitoneOn_decrRearrOn`,
  `Papers.«arxiv-2312.12535».continuousWithinAt_decrRearrOn`,
  `Papers.«arxiv-2312.12535».tendsto_decrRearrOn_volume`,
  `Papers.«arxiv-2312.12535».tendsto_decrRearrOn_atTop`,
  `Papers.«arxiv-2312.12535».symmRearrOn_even`,
  `Papers.«arxiv-2312.12535».symmRearrOn_le_of_abs_le`,
  `Papers.«arxiv-2312.12535».lowerSemicontinuousOn_symmRearrOn`,
  `Papers.«arxiv-2312.12535».tendsto_symmRearrOn_half_volume`,
  `Papers.«arxiv-2312.12535».isRearrangementOn_decrRearrOn`,
  `Papers.«arxiv-2312.12535».isRearrangementOn_symmRearrOn`.

## Source correspondence

* `arXiv:2312.12535v1`, Section 2.2 (`\label{sdr}` and `\label{idiotitessdr}`).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Real

/-! ### Decreasing and symmetric decreasing rearrangements on subsets of `ℝ` -/

/-- One-dimensional decreasing rearrangement `f* : [0, λ(X)] → EReal` of `f : ℝ → EReal` on `X`,
guarded at `t ≤ 0` by `essSup` and for `ENNReal.ofReal t ≥ volume X` by `essInf`. -/
def decrRearrOn (X : Set ℝ) (f : ℝ → EReal) (t : ℝ) : EReal :=
  if t ≤ 0 then essSup f (volume.restrict X)
  else if ENNReal.ofReal t < volume X then
    sInf {u : EReal | ∃ s : ℝ, u = (s : EReal) ∧
      volume {x ∈ X | (s : EReal) < f x} ≤ ENNReal.ofReal t}
  else essInf f (volume.restrict X)

theorem decrRearrOn_def : decrRearrOn = fun X f t ↦ if t ≤ 0 then essSup f (volume.restrict X)
    else if ENNReal.ofReal t < volume X then sInf {u : EReal | ∃ s : ℝ, u = (s : EReal) ∧
      volume {x ∈ X | (s : EReal) < f x} ≤ ENNReal.ofReal t}
    else essInf f (volume.restrict X) := by rfl

@[simp, grind =] theorem decrRearrOn_zero (X : Set ℝ) (f : ℝ → EReal) : decrRearrOn X f 0 =
    essSup f (volume.restrict X) := by simp [decrRearrOn]

theorem decrRearrOn_of_nonpos (X : Set ℝ) (f : ℝ → EReal) {t : ℝ} (ht : t ≤ 0) : decrRearrOn X f
    t = essSup f (volume.restrict X) := by simp [decrRearrOn, ht]

@[simp, grind =] theorem decrRearrOn_of_lt_volume {X : Set ℝ} (f : ℝ → EReal) {t : ℝ} (ht0 : 0 <
    t) (htX : ENNReal.ofReal t < volume X) : decrRearrOn X f t = sInf {u : EReal | ∃ s : ℝ, u =
    (s : EReal) ∧ volume {x ∈ X | (s : EReal) < f x} ≤ ENNReal.ofReal t} := by
  simp [decrRearrOn, ht0.not_ge, htX]

theorem decrRearrOn_of_volume_le {X : Set ℝ} (f : ℝ → EReal) {t : ℝ} (ht0 : 0 < t) (htX : volume
    X ≤ ENNReal.ofReal t) : decrRearrOn X f t = essInf f (volume.restrict X) := by
  simp [decrRearrOn, ht0.not_ge, htX.not_gt]

@[simp, grind =] theorem decrRearrOn_of_volume_eq {X : Set ℝ} (f : ℝ → EReal) {t : ℝ} (ht0 : 0 <
    t) (htX : ENNReal.ofReal t = volume X) : decrRearrOn X f t = essInf f (volume.restrict X) :=
    decrRearrOn_of_volume_le f ht0 htX.ge

/-- Symmetric decreasing rearrangement `f#(t) = f*(2 |t|)` on `[-λ(X)/2, λ(X)/2]`. -/
def symmRearrOn (X : Set ℝ) (f : ℝ → EReal) (t : ℝ) : EReal := decrRearrOn X f (2 * |t|)

theorem symmRearrOn_def : symmRearrOn = fun X f t ↦ decrRearrOn X f (2 * |t|) := by rfl

@[simp, grind =] theorem symmRearrOn_apply (X : Set ℝ) (f : ℝ → EReal) (t : ℝ) : symmRearrOn X f
    t = decrRearrOn X f (2 * |t|) := by rfl

/-- Equidistribution (rearrangement equivalence) of `f` on `X` and `g` on `Y`. -/
def IsRearrangementOn (X : Set ℝ) (f : ℝ → EReal) (Y : Set ℝ) (g : ℝ → EReal) : Prop :=
  volume X = volume Y ∧
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ volume X → decrRearrOn X f t = decrRearrOn Y g t

theorem isRearrangementOn_def : IsRearrangementOn = fun X f Y g ↦ volume X = volume Y ∧
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ volume X → decrRearrOn X f t = decrRearrOn Y g t := by rfl

@[simp, grind =] theorem isRearrangementOn_iff (X : Set ℝ) (f : ℝ → EReal) (Y : Set ℝ) (g : ℝ →
    EReal) : IsRearrangementOn X f Y g ↔ volume X = volume Y ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t
    ≤ volume X → decrRearrOn X f t = decrRearrOn Y g t := by rfl

theorem isRearrangementOn_iff_symmRearrOn (X : Set ℝ) (f : ℝ → EReal) (Y : Set ℝ) (g : ℝ → EReal)
    : IsRearrangementOn X f Y g ↔ volume X = volume Y ∧ ∀ t : ℝ, ENNReal.ofReal (2 * |t|) ≤
    volume X → symmRearrOn X f t = symmRearrOn Y g t := by
  rw [isRearrangementOn_iff]; refine and_congr_right fun _ ↦
    ⟨fun h t ht ↦ h (2 * |t|) (by positivity) ht, fun h t ht0 htX ↦ ?_⟩
  have habs : 2 * |t / 2| = t := by rw [abs_of_nonneg (by linarith)]; ring
  simpa only [symmRearrOn_apply, habs] using h (t / 2) (by rwa [habs])

theorem IsRearrangementOn.refl (X : Set ℝ) (f : ℝ → EReal) : IsRearrangementOn X f X f := ⟨rfl,
    fun _ _ _ ↦ rfl⟩

@[symm] theorem IsRearrangementOn.symm {X Y : Set ℝ} {f g : ℝ → EReal} (h : IsRearrangementOn X f
    Y g) : IsRearrangementOn Y g X f := ⟨h.1.symm, fun t ht0 htY ↦ (h.2 t ht0 (htY.trans_eq
    h.1.symm)).symm⟩

@[trans] theorem IsRearrangementOn.trans {X Y Z : Set ℝ} {f g k : ℝ → EReal} (hXY :
    IsRearrangementOn X f Y g) (hYZ : IsRearrangementOn Y g Z k) : IsRearrangementOn X f Z k :=
    ⟨hXY.1.trans hYZ.1, fun t ht0 htX ↦ (hXY.2 t ht0 htX).trans (hYZ.2 t ht0 (htX.trans_eq
    hXY.1))⟩

private lemma volume_superlevel_eq_restrict {X : Set ℝ} (hX : MeasurableSet X) (f : ℝ → EReal) (s
    : ℝ) : volume {x ∈ X | (s : EReal) < f x} = (volume.restrict X) {x | (s : EReal) < f x} := by
  rw [Measure.restrict_apply' hX]; congr 1; ext x; simp [and_comm]

theorem decrRearrOn_congr_ae {X : Set ℝ} (hX : MeasurableSet X) {f g : ℝ → EReal} (hfg : f
    =ᵐ[volume.restrict X] g) : decrRearrOn X f = decrRearrOn X g := by
  ext t; have hm (s : ℝ) : volume {x ∈ X | (s : EReal) < f x} = volume {x ∈ X | (s : EReal) < g x}
      := by rw [volume_superlevel_eq_restrict hX, volume_superlevel_eq_restrict hX]
            exact measure_congr (hfg.mono fun x hx ↦ by simp [hx])
  simp only [decrRearrOn_def, essSup_congr_ae hfg, essInf_congr_ae hfg, hm]

theorem symmRearrOn_congr_ae {X : Set ℝ} (hX : MeasurableSet X) {f g : ℝ → EReal} (hfg : f
    =ᵐ[volume.restrict X] g) : symmRearrOn X f = symmRearrOn X g := by
  ext t; rw [symmRearrOn_apply, symmRearrOn_apply, decrRearrOn_congr_ae hX hfg]

/-! ### Canonical real-valued symmetric decreasing rearrangement on `[-π, π]` and bridges -/

/-- Real-valued symmetric decreasing rearrangement on `[-π, π]` via `realSchwarzRearr`. -/
def robinSDR (f : ℝ → ℝ) : ℝ → ℝ := realSchwarzRearr ((Icc (-π) π).indicator f)

theorem robinSDR_def : robinSDR = fun f ↦ realSchwarzRearr ((Icc (-π) π).indicator f) := by rfl

@[simp, grind =] theorem robinSDR_apply (f : ℝ → ℝ) (y : ℝ) : robinSDR f y = realSchwarzRearr
    ((Icc (-π) π).indicator f) y := by rfl

theorem robinSDR_nonneg (f : ℝ → ℝ) (y : ℝ) : 0 ≤ robinSDR f y := realSchwarzRearr_nonneg _ y

theorem robinSDR_even (f : ℝ → ℝ) (y : ℝ) : robinSDR f (-y) = robinSDR f y :=
    realSchwarzRearr_even _ y

theorem Integrable.robinSDR {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) : Integrable
    (Papers.arxiv_2312_12535.robinSDR f) volume := (hf.integrable_indicator
    measurableSet_Icc).realSchwarzRearr

theorem IntegrableOn.robinSDR {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) :
    IntegrableOn (Papers.arxiv_2312_12535.robinSDR f) (Icc (-π) π) volume :=
    (Integrable.robinSDR hf).integrableOn

private lemma ofReal_indicator_Icc (f : ℝ → ℝ) : (fun z ↦ ENNReal.ofReal ((Icc (-π) π).indicator
    f z)) = (Icc (-π) π).indicator (fun z ↦ ENNReal.ofReal (f z)) := by
  ext z; by_cases hz : z ∈ Icc (-π) π <;> simp [hz]

theorem robinSDR_eq_zero_of_notMem_Ioo (f : ℝ → ℝ) {y : ℝ} (hy : y ∉ Ioo (-π) π) : robinSDR f y =
    0 := by
  have hsymm : symmetrizedBall (volume : Measure ℝ) (Icc (-π) π) = Ioo (-π) π := by
    rw [symmetrizedBall_eq_ball_of_measure_ball_eq volume
      (by rw [Real.ball_eq_Ioo, Real.volume_Ioo, Real.volume_Icc]; ring_nf),
      Real.ball_eq_Ioo, zero_sub, zero_add]
  rw [robinSDR_apply, realSchwarzRearr_apply, ofReal_indicator_Icc, ← symmDecreasingRearr_def,
    symmDecreasingRearr_eq_zero_of_notMem volume _ (by rwa [hsymm]),
    ENNReal.toReal_zero]

theorem robinSDR_eq_zero_of_pi_le_abs (f : ℝ → ℝ) {y : ℝ} (hy : π ≤ |y|) : robinSDR f y = 0 :=
    robinSDR_eq_zero_of_notMem_Ioo f fun hmem ↦ (abs_lt.mpr hmem).not_ge hy

theorem robinSDR_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Icc (-π) π)] g) : robinSDR f
    = robinSDR g := by
  funext y; rw [robinSDR_apply, robinSDR_apply]; refine congr_fun (realSchwarzRearr_congr_ae ?_) y
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hfg] with x hx
  by_cases hx_mem : x ∈ Icc (-π) π <;> simp [hx_mem, hx]

private lemma schwarzRearrangement_indicator_Icc_eq (F : ℝ → ℝ≥0∞) (y : ℝ) :
    TauCeti.schwarzRearrangement volume ((Icc (-π) π).indicator F) y = (volume.restrict (Icc (-π)
    π)).decreasingRearrangement F (2 * |y|) := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [← symmDecreasingRearr_def,
    lt_symmDecreasingRearr_iff_restrict volume measurableSet_Icc.nullMeasurableSet,
    Measure.lt_decreasingRearrangement_iff, Real.norm_eq_abs]
  have hvol : volume (ball (0 : ℝ) |y|) = ENNReal.ofReal (2 * |y|) := by
    rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hy_pos
    · simp [← hy0]
    · rw [Real.ball_eq_Ioo, Real.volume_Ioo]; ring_nf
  rw [hvol]

private lemma coe_ennreal_eq_coe_toReal {d : ℝ≥0∞} (hd : d ≠ ⊤) : (d : EReal) = (d.toReal :
    EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hd]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma volume_Icc_pi : volume (Icc (-π) π) = ENNReal.ofReal (2 * π) := by
  rw [Real.volume_Icc]; ring_nf

theorem decrRearrOn_eq_toEReal {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {t : ℝ}
    (ht : t ∈ Ioo 0 (2 * π)) : decrRearrOn (Icc (-π) π) (fun x ↦ (f x : EReal)) t =
    (((volume.restrict (Icc (-π) π)).decreasingRearrangement (fun x ↦ ENNReal.ofReal (f x)) t) :
    EReal) := by
  let S := Icc (-π) π; let g : ℝ → ℝ := fun x ↦ max (f x) 0
  have hfg : (fun x ↦ (f x : EReal)) =ᵐ[volume.restrict S] fun x ↦ (g x : EReal) :=
    hf_nn.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx; simp [g, max_eq_left hx]
  have hF_eq : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ENNReal.ofReal (g x) := by ext x; simp [g]
  have htS : ENNReal.ofReal t < volume S :=
    volume_Icc_pi ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ht.2
  rw [decrRearrOn_congr_ae measurableSet_Icc hfg, hF_eq, decrRearrOn_of_lt_volume _ ht.1 htS]
  let d := (volume.restrict S).decreasingRearrangement (fun x ↦ ENNReal.ofReal (g x)) t
  have hmem_iff : ∀ s : ℝ, volume {x ∈ S | (s : EReal) < (g x : EReal)} ≤ ENNReal.ofReal t ↔
      0 ≤ s ∧ d ≤ ENNReal.ofReal s := fun s ↦ by
    rcases lt_or_ge s 0 with hs_neg | hs_nn
    · have hsub : S ⊆ {x ∈ S | (s : EReal) < (g x : EReal)} := fun x hx ↦
        ⟨hx, EReal.coe_lt_coe_iff.mpr (hs_neg.trans_le (le_max_right _ _))⟩
      exact ⟨fun hle ↦ absurd (htS.trans_le ((measure_mono hsub).trans hle)) (lt_irrefl _),
        fun ⟨h0, _⟩ ↦ absurd h0 hs_neg.not_ge⟩
    · have hset : volume {x ∈ S | (s : EReal) < (g x : EReal)} =
          (volume.restrict S) {x | ENNReal.ofReal s < ENNReal.ofReal (g x)} := by
        rw [Measure.restrict_apply' measurableSet_Icc]; congr 1; ext x
        simp only [mem_ofPred_eq, mem_inter_iff, EReal.coe_lt_coe_iff]
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_nn, and_comm]
      rw [hset, ← Measure.decreasingRearrangement_le_iff]; exact ⟨fun h ↦ ⟨hs_nn, h⟩, fun h ↦ h.2⟩
  rcases eq_or_ne d ⊤ with hd_top | hd_fin
  · rw [show {u : EReal | ∃ s : ℝ, u = (s : EReal) ∧
        volume {x ∈ S | (s : EReal) < (g x : EReal)} ≤ ENNReal.ofReal t} = ∅ from
      eq_empty_of_forall_notMem fun _ ⟨s, _, hle⟩ ↦ ENNReal.ofReal_ne_top
        (top_le_iff.mp (hd_top ▸ ((hmem_iff s).mp hle).2)), sInf_empty]
    change ⊤ = (d : EReal); rw [hd_top, EReal.coe_ennreal_top]
  · change _ = (d : EReal); rw [coe_ennreal_eq_coe_toReal hd_fin]
    refine le_antisymm (sInf_le ⟨d.toReal, rfl, (hmem_iff d.toReal).mpr
      ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hd_fin).ge⟩⟩) (le_sInf ?_)
    rintro u ⟨s, rfl, hle⟩; obtain ⟨hs_nn, hds⟩ := (hmem_iff s).mp hle
    exact EReal.coe_le_coe_iff.mpr ((ENNReal.le_ofReal_iff_toReal_le hd_fin hs_nn).mp hds)

theorem coe_robinSDR_eq_symmRearrOn {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) (hf_nn
    : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {y : ℝ} (hy : y ∈ Ioo (-π) π) (hy0 : y ≠ 0) :
    (robinSDR f y : EReal) = symmRearrOn (Icc (-π) π) (fun x ↦ (f x : EReal)) y := by
  have habs : 2 * |y| ∈ Ioo 0 (2 * π) := ⟨by positivity, by have := abs_lt.mpr hy; linarith⟩
  rw [symmRearrOn_apply, decrRearrOn_eq_toEReal hf_nn habs, robinSDR_apply,
    realSchwarzRearr_apply]
  have hfin := schwarzRearrangement_ofReal_ne_top_of_ne_zero (hf.integrable_indicator
    measurableSet_Icc) hy0
  rw [ofReal_indicator_Icc, schwarzRearrangement_indicator_Icc_eq] at hfin ⊢
  exact (coe_ennreal_eq_coe_toReal hfin).symm

theorem toReal_symmRearrOn_eq_robinSDR {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) {y : ℝ} (hy : y ∈ Ioo (-π) π) (hy0 : y ≠ 0) :
    (symmRearrOn (Icc (-π) π) (fun x ↦ (f x : EReal)) y).toReal = robinSDR f y := by
  rw [← coe_robinSDR_eq_symmRearrOn hf hf_nn hy hy0, EReal.toReal_coe]

private lemma essSup_coe_eq_coe_essSup_ofReal {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π)
    π)] f) : essSup (fun x ↦ (f x : EReal)) (volume.restrict (Icc (-π) π)) = ((essSup (fun x ↦
    ENNReal.ofReal (f x)) (volume.restrict (Icc (-π) π)) : ℝ≥0∞) : EReal) := by
  let μ := volume.restrict (Icc (-π) π)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne' <| by
    simpa [μ, Measure.restrict_apply_univ, Real.volume_Icc] using
      congr_arg (fun ν : Measure ℝ ↦ ν univ) h0
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hae : (fun x ↦ (f x : EReal)) =ᵐ[μ] fun x ↦ (F x : EReal) := hf_nn.mono fun x hx ↦ by
    simp only [Pi.zero_apply] at hx; change (f x : EReal) = (ENNReal.ofReal (f x) : EReal)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hx]
  rw [essSup_congr_ae hae]
  refine le_antisymm (essSup_le_of_ae_le _ ((ae_le_essSup (f := F) (μ := μ)).mono fun _ hx ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx)) ?_
  have h0 : (0 : EReal) ≤ essSup (fun x ↦ (F x : EReal)) μ := by
    rw [← essSup_const (0 : EReal) hμ_ne]
    exact essSup_mono_ae (Filter.Eventually.of_forall fun x ↦ EReal.coe_ennreal_nonneg (F x))
  lift essSup (fun x ↦ (F x : EReal)) μ to ℝ≥0∞ using h0 with c hc
  refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (essSup_le_of_ae_le c ?_)
  filter_upwards [ae_le_essSup (f := fun x ↦ (F x : EReal)) (μ := μ)] with x hx
  rw [← hc] at hx; exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hx

theorem coe_robinSDR_zero_eq_symmRearrOn_of_essSup_ne_top {f : ℝ → ℝ} (hf_nn : 0
    ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hbdd : essSup (fun x ↦ ENNReal.ofReal (f x))
    (volume.restrict (Icc (-π) π)) ≠ ⊤) : (robinSDR f 0 : EReal) = symmRearrOn (Icc (-π) π) (fun
    x ↦ (f x : EReal)) 0 := by
  rw [symmRearrOn_apply, abs_zero, mul_zero, decrRearrOn_zero,
    essSup_coe_eq_coe_essSup_ofReal hf_nn,
    robinSDR_apply, realSchwarzRearr_apply, ofReal_indicator_Icc,
    schwarzRearrangement_indicator_Icc_eq, abs_zero, mul_zero,
    Measure.decreasingRearrangement_zero]
  exact (coe_ennreal_eq_coe_toReal hbdd).symm

theorem coe_robinSDR_zero_eq_symmRearrOn {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)]
    f) (hbdd : BddAbove (f '' Icc (-π) π)) : (robinSDR f 0 : EReal) = symmRearrOn (Icc (-π) π)
    (fun x ↦ (f x : EReal)) 0 := by
  obtain ⟨M, hM⟩ := hbdd
  refine coe_robinSDR_zero_eq_symmRearrOn_of_essSup_ne_top hf_nn (ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (essSup_le_of_ae_le (ENNReal.ofReal M) ?_))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact ENNReal.ofReal_le_ofReal (hM ⟨x, hx, rfl⟩)

/-! ### Fundamental properties of `decrRearrOn` and `symmRearrOn` -/
private lemma ereal_le_iff_forall_le_coe {u v : EReal} : u ≤ v ↔ ∀ s : ℝ, v ≤ (s : EReal) → u ≤
    (s : EReal) := by
  refine ⟨fun huv s hvs ↦ huv.trans hvs, fun h ↦ ?_⟩; cases v with
  | top => exact le_top
  | coe r => exact h r le_rfl
  | bot =>
    refine le_bot_iff.mpr ?_; cases u with
    | bot => rfl
    | coe a => exact absurd (h (a - 1) bot_le) (EReal.coe_lt_coe_iff.mpr (by linarith)).not_ge
    | top => exact absurd (h 0 bot_le) (EReal.coe_lt_top 0).not_ge

private lemma exists_real_between {a b : EReal} (h : a < b) : ∃ s : ℝ, a < (s : EReal) ∧ (s :
    EReal) < b := by
  obtain ⟨c, ha, hb⟩ := exists_between h; cases c with
  | bot => exact absurd ha not_lt_bot
  | top => exact absurd hb not_top_lt
  | coe s => exact ⟨s, ha, hb⟩

private lemma superlevel_measure_right_cont {X : Set ℝ} (hX : MeasurableSet X) {f : ℝ → EReal}
    (hf : AEMeasurable f (volume.restrict X)) (s : ℝ) : (⨆ n : ℕ, volume {x ∈ X | (((s + 1 / ((n
    : ℝ) + 1)) : ℝ) : EReal) < f x}) = volume {x ∈ X | (s : EReal) < f x} := by
  let μ := volume.restrict X; let g := hf.mk f
  have hvol : ∀ r : ℝ, volume {x ∈ X | (r : EReal) < f x} =
      μ {x | (r : EReal) < g x} := fun r ↦ by
    rw [volume_superlevel_eq_restrict hX]
    exact measure_congr (hf.ae_eq_mk.mono fun x hx ↦ by simp [g, hx])
  simp_rw [hvol]; let A : ℕ → Set ℝ := fun n ↦ {x | (((s + 1 / ((n : ℝ) + 1)) : ℝ) : EReal) < g x}
  have hmono : Monotone A := fun m n hmn x hx ↦ (EReal.coe_le_coe_iff.mpr (by gcongr)).trans_lt hx
  have hunion : (⋃ n : ℕ, A n) = {x | (s : EReal) < g x} := by
    ext x; simp only [A, mem_iUnion, mem_ofPred_eq]; refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hn
    · cases gx : g x with
      | bot => exact absurd (gx ▸ hx) not_lt_bot | top => exact ⟨0, EReal.coe_lt_top _⟩
      | coe r =>
        rw [gx, EReal.coe_lt_coe_iff] at hx; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r - s))
        refine ⟨n, EReal.coe_lt_coe_iff.mpr ?_⟩; have hpos : 0 < r - s := sub_pos.mpr hx
        have hn0 := (div_lt_iff₀ hpos).mp hn
        linarith [show 1 / ((n : ℝ) + 1) < r - s by
          rw [div_lt_iff₀ (by positivity)]; nlinarith]
  rw [← hunion, hmono.measure_iUnion]

/-- Superlevel-measure upper-bound characterization `f*(t) ≤ s` for `0 ≤ t < λ(X)`. -/
theorem decrRearrOn_le_coe_iff {X : Set ℝ} (hX : MeasurableSet X) {f : ℝ → EReal} (hf :
    AEMeasurable f (volume.restrict X)) {t : ℝ} (ht0 : 0 ≤ t) (htX : ENNReal.ofReal t < volume X)
    (s : ℝ) : decrRearrOn X f t ≤ (s : EReal) ↔ volume {x ∈ X | (s : EReal) < f x} ≤
    ENNReal.ofReal t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [decrRearrOn_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
      volume_superlevel_eq_restrict hX]
    refine ⟨fun hle ↦ measure_mono_null (fun x (hx : (s : EReal) < f x) ↦ hle.trans_lt hx)
      (meas_essSup_lt (μ := volume.restrict X) (f := f)),
      fun h0 ↦ essSup_le_of_ae_le (s : EReal) ?_⟩
    rw [Filter.EventuallyLE, ae_iff]; simpa only [not_le] using h0
  · rw [decrRearrOn_of_lt_volume f ht_pos htX]
    refine ⟨fun hle ↦ ?_, fun hvol ↦ sInf_le ⟨s, rfl, hvol⟩⟩
    rw [← superlevel_measure_right_cont hX hf s]; refine iSup_le fun n ↦ ?_
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt := hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : s < s + 1 / ((n : ℝ) + 1)))
    obtain ⟨u, ⟨r, rfl, hr⟩, hru⟩ := sInf_lt_iff.mp hlt
    have hrs : r < s + 1 / ((n : ℝ) + 1) := EReal.coe_lt_coe_iff.mp hru
    have hsub : {x ∈ X | (((s + 1 / ((n : ℝ) + 1)) : ℝ) : EReal) < f x} ⊆ {x ∈ X | (r : EReal)
        < f x} := fun x hx ↦ ⟨hx.1, (EReal.coe_lt_coe_iff.mpr hrs).trans hx.2⟩
    exact (measure_mono hsub).trans hr

/-- Strict superlevel-measure characterization `s < f*(t)` for `0 ≤ t < λ(X)`. -/
theorem coe_lt_decrRearrOn_iff {X : Set ℝ} (hX : MeasurableSet X) {f : ℝ → EReal} (hf :
    AEMeasurable f (volume.restrict X)) {t : ℝ} (ht0 : 0 ≤ t) (htX : ENNReal.ofReal t < volume X)
    (s : ℝ) : (s : EReal) < decrRearrOn X f t ↔ ENNReal.ofReal t < volume {x ∈ X | (s : EReal) <
    f x} := by rw [← not_le, decrRearrOn_le_coe_iff hX hf ht0 htX, not_le]

private lemma essInf_le_decrRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X) (f
    : ℝ → EReal) {t : ℝ} (ht0 : 0 ≤ t) : essInf f (volume.restrict X) ≤ decrRearrOn X f t := by
  let μ := volume.restrict X; rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [decrRearrOn_zero]; have hμ : μ ≠ 0 := fun h0 ↦ hX_pos.ne' <| by
      simpa [μ, Measure.restrict_apply_univ] using congr_arg (fun ν : Measure ℝ ↦ ν univ) h0
    have _ : (ae μ).NeBot := ae_neBot.mpr hμ
    obtain ⟨_, hle⟩ :=
      ((ae_essInf_le (f := f) (μ := μ)).and (ae_le_essSup (f := f) (μ := μ))).exists
    exact hle.1.trans hle.2
  · by_cases htX : ENNReal.ofReal t < volume X
    · rw [decrRearrOn_of_lt_volume f ht_pos htX]; refine le_sInf ?_
      rintro u ⟨s, rfl, hle⟩; by_contra hlt; push Not at hlt
      have hae : ∀ᵐ x ∂μ, (s : EReal) < f x :=
        (ae_essInf_le (f := f) (μ := μ)).mono fun _ hx ↦ hlt.trans_le hx
      rw [volume_superlevel_eq_restrict hX, measure_congr (ae_eq_univ.mpr hae),
        Measure.restrict_apply_univ] at hle
      exact (htX.trans_le hle).false
    · rw [decrRearrOn_of_volume_le f ht_pos (le_of_not_gt htX)]

theorem antitoneOn_decrRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X) {f : ℝ
    → EReal} (hf : AEMeasurable f (volume.restrict X)) : AntitoneOn (decrRearrOn X f) {t : ℝ | 0
    ≤ t ∧ ENNReal.ofReal t ≤ volume X} := by
  rintro t₁ ⟨ht₁0, _⟩ t₂ ⟨_, ht₂X⟩ ht₁₂; rcases lt_or_eq_of_le ht₂X with ht₂_lt | ht₂_eq
  · have ht₁_lt := (ENNReal.ofReal_le_ofReal ht₁₂).trans_lt ht₂_lt
    refine ereal_le_iff_forall_le_coe.mpr fun s hs ↦
      (decrRearrOn_le_coe_iff hX hf (ht₁0.trans ht₁₂) ht₂_lt s).mpr
        (((decrRearrOn_le_coe_iff hX hf ht₁0 ht₁_lt s).mp hs).trans
          (ENNReal.ofReal_le_ofReal ht₁₂))
  · have ht₂_pos : 0 < t₂ := lt_of_not_ge fun hnp ↦
      hX_pos.ne (by rwa [ENNReal.ofReal_of_nonpos hnp] at ht₂_eq)
    rw [decrRearrOn_of_volume_eq f ht₂_pos ht₂_eq]; exact essInf_le_decrRearrOn hX hX_pos f ht₁0

theorem continuousWithinAt_decrRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X)
    {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) {t : ℝ} (ht0 : 0 ≤ t) (htX :
    ENNReal.ofReal t < volume X) : ContinuousWithinAt (decrRearrOn X f) (Ici t) t := by
  have hanti := antitoneOn_decrRearrOn hX hX_pos hf
  have hopen_X : {u : ℝ | ENNReal.ofReal u < volume X} ∈ 𝓝 t :=
    (isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds htX
  rw [ContinuousWithinAt, tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨s, hbc, hct⟩ := exists_real_between hb
    have hopen_s : {u : ℝ | ENNReal.ofReal u < volume {x ∈ X | (s : EReal) < f x}} ∈ 𝓝 t :=
      (isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds
        ((coe_lt_decrRearrOn_iff hX hf ht0 htX s).mp hct)
    filter_upwards [nhdsWithin_le_nhds hopen_X, nhdsWithin_le_nhds hopen_s, self_mem_nhdsWithin]
      with u huX hus hut
    exact hbc.trans ((coe_lt_decrRearrOn_iff hX hf (ht0.trans hut) huX s).mpr hus)
  · filter_upwards [nhdsWithin_le_nhds hopen_X, self_mem_nhdsWithin] with u huX hut
    exact (hanti ⟨ht0, htX.le⟩ ⟨ht0.trans hut, huX.le⟩ hut).trans_lt hb

/-- Characterization of `essInf f < s` on a finite-measure subset `X ⊆ ℝ`. -/
theorem essInf_lt_coe_iff {X : Set ℝ} (hX : MeasurableSet X) (hX_fin : volume X < ⊤) {f : ℝ →
    EReal} (hf : AEMeasurable f (volume.restrict X)) (s : ℝ) : essInf f (volume.restrict X) < (s
    : EReal) ↔ ∃ r : ℝ, r < s ∧ volume {x ∈ X | (r : EReal) < f x} < volume X := by
  let μ := volume.restrict X; refine ⟨fun hlt ↦ ?_, fun ⟨r, hrs, hvol⟩ ↦ ?_⟩
  · obtain ⟨r, hinf_c, hcs⟩ := exists_real_between hlt
    refine ⟨r, EReal.coe_lt_coe_iff.mp hcs, lt_of_le_of_ne (measure_mono fun x hx ↦ hx.1) ?_⟩
    intro heq
    have hadd := measure_add_measure_compl₀ (μ := μ)
      (s := {x | (r : EReal) < f x}) (hf.nullMeasurable measurableSet_Ioi)
    rw [Measure.restrict_apply_univ, ← volume_superlevel_eq_restrict hX, heq] at hadd
    have hnull : μ {x | (r : EReal) < f x}ᶜ = 0 :=
      (ENNReal.add_right_inj hX_fin.ne).mp (by simpa using hadd)
    have hae : (fun _ ↦ (r : EReal)) ≤ᵐ[μ] f := by
      rw [Filter.EventuallyLE, ae_iff]; exact measure_mono_null (t := {x | (r : EReal) < f x}ᶜ)
        (fun x (hx : ¬ (r : EReal) ≤ f x) (hgt : (r : EReal) < f x) ↦ hx hgt.le) hnull
    exact (hinf_c.trans_le (le_essInf_of_ae_le (r : EReal) hae)).false
  · by_contra hge; push Not at hge
    have hae : ∀ᵐ x ∂μ, (r : EReal) < f x := (ae_essInf_le (f := f) (μ := μ)).mono fun _ hx ↦
      (EReal.coe_lt_coe_iff.mpr hrs).trans_le (hge.trans hx)
    rw [volume_superlevel_eq_restrict hX, measure_congr (ae_eq_univ.mpr hae),
      Measure.restrict_apply_univ] at hvol
    exact hvol.false

theorem tendsto_decrRearrOn_volume {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X)
    (hX_fin : volume X < ⊤) {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) : Tendsto
    (decrRearrOn X f) (𝓝[<] (volume X).toReal) (𝓝 (decrRearrOn X f (volume X).toReal)) := by
  let L := (volume X).toReal; have hL_pos : 0 < L := ENNReal.toReal_pos hX_pos.ne' hX_fin.ne
  have hofL : ENNReal.ofReal L = volume X := ENNReal.ofReal_toReal hX_fin.ne
  rw [decrRearrOn_of_volume_eq f hL_pos hofL, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hL_pos)] with t ht0
    exact hb.trans_le (essInf_le_decrRearrOn hX hX_pos f ht0.le)
  · obtain ⟨s, hinf_c, hcb⟩ := exists_real_between hb
    obtain ⟨r, hrs, hvol_lt⟩ := (essInf_lt_coe_iff hX hX_fin hf s).mp hinf_c
    have ht₀_lt : (volume {x ∈ X | (r : EReal) < f x}).toReal < L :=
      (ENNReal.toReal_lt_toReal (hvol_lt.trans hX_fin).ne hX_fin.ne).mpr hvol_lt
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
    have htX : ENNReal.ofReal t < volume X :=
      hofL ▸ (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr ht.2
    have hle : decrRearrOn X f t ≤ (r : EReal) := by
      rw [decrRearrOn_le_coe_iff hX hf (ENNReal.toReal_nonneg.trans ht.1.le) htX,
        ← ENNReal.ofReal_toReal (hvol_lt.trans hX_fin).ne]; exact ENNReal.ofReal_le_ofReal ht.1.le
    exact (hle.trans_lt (EReal.coe_lt_coe_iff.mpr hrs)).trans hcb

theorem tendsto_decrRearrOn_atTop {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X)
    (hX_top : volume X = ⊤) {f : ℝ → EReal} (hf_fin : ∀ t : ℝ, essInf f (volume.restrict X) < (t
    : EReal) → volume {x ∈ X | (t : EReal) < f x} < ⊤) : Tendsto (decrRearrOn X f) atTop (𝓝
    (essInf f (volume.restrict X))) := by
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht0
    exact hb.trans_le (essInf_le_decrRearrOn hX hX_pos f ht0)
  · obtain ⟨s, hinf_c, hcb⟩ := exists_real_between hb; have hfin := hf_fin s hinf_c
    filter_upwards [Filter.eventually_ge_atTop
      (max 1 (volume {x ∈ X | (s : EReal) < f x}).toReal)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
    have htX : ENNReal.ofReal t < volume X := hX_top ▸ ENNReal.ofReal_lt_top
    have hvol : volume {x ∈ X | (s : EReal) < f x} ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans ht)
    rw [decrRearrOn_of_lt_volume f ht_pos htX]; exact lt_of_le_of_lt (sInf_le ⟨s, rfl, hvol⟩) hcb

theorem symmRearrOn_even (X : Set ℝ) (f : ℝ → EReal) (t : ℝ) : symmRearrOn X f (-t) = symmRearrOn
    X f t := by simp [symmRearrOn_apply]

theorem symmRearrOn_le_of_abs_le {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X) {f :
    ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) {x y : ℝ} (hxy : |x| ≤ |y|) (hyX :
    ENNReal.ofReal (2 * |y|) ≤ volume X) : symmRearrOn X f y ≤ symmRearrOn X f x :=
  antitoneOn_decrRearrOn hX hX_pos hf ⟨by positivity,
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hyX⟩ ⟨by positivity, hyX⟩ (by linarith)

theorem lowerSemicontinuousOn_symmRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume
    X) {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) : LowerSemicontinuousOn
    (symmRearrOn X f) {t : ℝ | ENNReal.ofReal (2 * |t|) ≤ volume X} := by
  let Z := {t : ℝ | ENNReal.ofReal (2 * |t|) ≤ volume X}
  have hcont : Continuous (fun t : ℝ ↦ ENNReal.ofReal (2 * |t|)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_abs)
  have hreal : ∀ s : ℝ, ∃ u : Set ℝ, IsOpen u ∧
      Z ∩ symmRearrOn X f ⁻¹' Ioi (s : EReal) = Z ∩ u := fun s ↦ by
    by_cases hinf : (s : EReal) < essInf f (volume.restrict X)
    · refine ⟨univ, isOpen_univ, ?_⟩
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_univ, and_true,
        and_iff_left_iff_imp]
      exact fun _ ↦ hinf.trans_le (essInf_le_decrRearrOn hX hX_pos f (by positivity))
    · push Not at hinf
      refine ⟨{t | ENNReal.ofReal (2 * |t|) < volume {x ∈ X | (s : EReal) < f x}} ∩
        {t | ENNReal.ofReal (2 * |t|) < volume X},
        (isOpen_lt hcont continuous_const).inter (isOpen_lt hcont continuous_const), ?_⟩
      ext t; simp only [Z, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]
      refine ⟨fun ⟨htZ, hgt⟩ ↦ ⟨htZ, ?_⟩, fun ⟨htZ, hm, hlt_X⟩ ↦
        ⟨htZ, (coe_lt_decrRearrOn_iff hX hf (by positivity) hlt_X s).mpr hm⟩⟩
      rcases lt_or_eq_of_le htZ with hlt_X | heq_X
      · exact ⟨(coe_lt_decrRearrOn_iff hX hf (by positivity) hlt_X s).mp hgt, hlt_X⟩
      · have ht_pos : 0 < 2 * |t| := lt_of_not_ge fun hnp ↦
          hX_pos.ne (by rwa [ENNReal.ofReal_of_nonpos hnp] at heq_X)
        rw [symmRearrOn_apply, decrRearrOn_of_volume_eq f ht_pos heq_X] at hgt
        exact absurd (hgt.trans_le hinf) (lt_irrefl _)
  rw [lowerSemicontinuousOn_iff_preimage_Ioi]; intro b; cases b with
  | top => exact ⟨∅, isOpen_empty, by simp⟩ | coe s => exact hreal s
  | bot =>
    choose u hu_open hu_eq using hreal; refine ⟨⋃ s : ℝ, u s, isOpen_iUnion hu_open, ?_⟩
    have hbot : Ioi (⊥ : EReal) = ⋃ s : ℝ, Ioi (s : EReal) := by
      ext v; simp only [mem_Ioi, mem_iUnion]; cases v with
      | bot => simp
      | top => exact ⟨fun _ ↦ ⟨0, EReal.coe_lt_top 0⟩, fun _ ↦ bot_lt_top⟩
      | coe r => exact ⟨fun _ ↦ ⟨r - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩,
        fun _ ↦ EReal.bot_lt_coe r⟩
    rw [hbot, preimage_iUnion, inter_iUnion, inter_iUnion]; exact iUnion_congr hu_eq

theorem tendsto_symmRearrOn_half_volume {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume
    X) (hX_fin : volume X < ⊤) {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) :
    Tendsto (symmRearrOn X f) (𝓝[<] ((volume X).toReal / 2)) (𝓝 (symmRearrOn X f ((volume
    X).toReal / 2))) := by
  let L := (volume X).toReal; have hL_pos : 0 < L := ENNReal.toReal_pos hX_pos.ne' hX_fin.ne
  rw [show symmRearrOn X f (L / 2) = decrRearrOn X f L by
    rw [symmRearrOn_apply, abs_of_pos (half_pos hL_pos)]; ring_nf]
  have hmap : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[<] (L / 2)) (𝓝[<] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id
      simpa [mul_div_cancel₀ L two_ne_zero] using
        (hcont.tendsto (L / 2)).mono_left (nhdsWithin_le_nhds (s := Iio (L / 2)))
    · filter_upwards [self_mem_nhdsWithin] with t ht; rw [mem_Iio] at ht ⊢; linarith
  refine ((tendsto_decrRearrOn_volume hX hX_pos hX_fin hf).comp hmap).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (half_pos hL_pos)] with t ht
  simp [Function.comp_apply, symmRearrOn_apply, abs_of_pos ht.1]

theorem symmRearrOn_zero_eq_decrRearrOn_zero (X : Set ℝ) (f : ℝ → EReal) : symmRearrOn X f 0 =
    decrRearrOn X f 0 := by simp [symmRearrOn_apply]

private lemma measurable_decrRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X)
    {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) : Measurable (decrRearrOn X f) :=
    by
  let g : ℝ → EReal := fun t ↦ if t < 0 then ⊤
    else if ENNReal.ofReal t ≤ volume X then decrRearrOn X f t else ⊥
  have hg_anti : Antitone g := fun t₁ t₂ ht₁₂ ↦ by
    dsimp only [g]; by_cases h1 : t₁ < 0
    · simp only [h1, ↓reduceIte]; exact le_top
    · have h2 : ¬ t₂ < 0 := fun h ↦ h1 (ht₁₂.trans_lt h)
      simp only [h1, h2, ↓reduceIte]; by_cases h4 : ENNReal.ofReal t₂ ≤ volume X
      · have h3 := (ENNReal.ofReal_le_ofReal ht₁₂).trans h4; simp only [h3, h4, ↓reduceIte]
        exact antitoneOn_decrRearrOn hX hX_pos hf ⟨not_lt.mp h1, h3⟩ ⟨not_lt.mp h2, h4⟩ ht₁₂
      · simp only [h4, ↓reduceIte]; exact bot_le
  have heq : decrRearrOn X f = fun t ↦ if t ≤ 0 then essSup f (volume.restrict X)
      else if ENNReal.ofReal t ≤ volume X then g t else essInf f (volume.restrict X) := by
    ext t; by_cases ht0 : t ≤ 0
    · simp [ht0, decrRearrOn_of_nonpos X f ht0]
    · have ht_pos : 0 < t := lt_of_not_ge ht0; by_cases htX : ENNReal.ofReal t ≤ volume X
      · simp [ht0, htX, g, ht_pos.not_gt]
      · simp [ht0, htX, decrRearrOn_of_volume_le f ht_pos (not_le.mp htX).le]
  rw [heq]; exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite (measurableSet_le ENNReal.continuous_ofReal.measurable measurable_const)
      hg_anti.measurable measurable_const)

private lemma isRearrangementOn_of_superlevel_eq {X Y : Set ℝ} (hX : MeasurableSet X) (hY :
    MeasurableSet Y) (hX_pos : 0 < volume X) (hvol : volume X = volume Y) {f g : ℝ → EReal} (hf :
    AEMeasurable f (volume.restrict X)) (hg : AEMeasurable g (volume.restrict Y)) (hlevel : ∀ s :
    ℝ, volume {x ∈ X | (s : EReal) < f x} = volume {y ∈ Y | (s : EReal) < g y}) :
    IsRearrangementOn X f Y g := by
  refine ⟨hvol, fun t ht0 htX ↦ ?_⟩; rcases lt_or_eq_of_le htX with ht_lt | ht_eq
  · have ht_ltY : ENNReal.ofReal t < volume Y := hvol ▸ ht_lt
    refine le_antisymm (ereal_le_iff_forall_le_coe.mpr fun s hs ↦ ?_)
      (ereal_le_iff_forall_le_coe.mpr fun s hs ↦ ?_)
    · exact (decrRearrOn_le_coe_iff hX hf ht0 ht_lt s).mpr
        (hlevel s ▸ (decrRearrOn_le_coe_iff hY hg ht0 ht_ltY s).mp hs)
    · exact (decrRearrOn_le_coe_iff hY hg ht0 ht_ltY s).mpr
        (hlevel s ▸ (decrRearrOn_le_coe_iff hX hf ht0 ht_lt s).mp hs)
  · have ht_pos : 0 < t := lt_of_not_ge fun hnp ↦
      hX_pos.ne (by rwa [ENNReal.ofReal_of_nonpos hnp] at ht_eq)
    have hX_fin : volume X < ⊤ := ht_eq ▸ ENNReal.ofReal_lt_top
    have hY_fin : volume Y < ⊤ := hvol ▸ hX_fin
    rw [decrRearrOn_of_volume_eq f ht_pos ht_eq,
      decrRearrOn_of_volume_eq g ht_pos (ht_eq.trans hvol)]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      obtain ⟨s, hc1, hc2⟩ := exists_real_between ‹_›
    · obtain ⟨r, hrs, hmr⟩ := (essInf_lt_coe_iff hX hX_fin hf s).mp hc1
      rw [hlevel r, hvol] at hmr
      exact (hc2.trans ((essInf_lt_coe_iff hY hY_fin hg s).mpr ⟨r, hrs, hmr⟩)).false
    · obtain ⟨r, hrs, hmr⟩ := (essInf_lt_coe_iff hY hY_fin hg s).mp hc1
      rw [← hlevel r, ← hvol] at hmr
      exact (hc2.trans ((essInf_lt_coe_iff hX hX_fin hf s).mpr ⟨r, hrs, hmr⟩)).false

private lemma decrRearrOn_domain_vol_and_superlevel {X : Set ℝ} (hX : MeasurableSet X) {f : ℝ →
    EReal} (hf : AEMeasurable f (volume.restrict X)) : volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤
    volume X} = volume X ∧ ∀ s : ℝ, volume {t : ℝ | (0 ≤ t ∧ ENNReal.ofReal t ≤ volume X) ∧ (s :
    EReal) < decrRearrOn X f t} = volume {x ∈ X | (s : EReal) < f x} := by
  set Y := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ volume X}; refine ⟨?_, fun s ↦ ?_⟩
  · rcases eq_or_lt_of_le (le_top : volume X ≤ ⊤) with htop | hfin
    · rw [show Y = Ici 0 by ext t; dsimp only [Y]; simp [htop], Real.volume_Ici, htop]
    · have hset : Y = Icc 0 (volume X).toReal := by
        ext t; dsimp only [Y]; simp only [mem_ofPred_eq, mem_Icc]
        exact and_congr_right fun _ ↦ by
          conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
          exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
      rw [hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hfin.ne]
  · set m := volume {x ∈ X | (s : EReal) < f x}
    have hm_le : m ≤ volume X := measure_mono fun x hx ↦ hx.1
    set Y₀ := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < volume X}
    have hdiff_null : volume (Y \ Y₀) = 0 := by
      refine measure_mono_null (t := {0, (volume X).toReal}) (fun t ht ↦ ?_)
        ((Set.toFinite _).measure_zero volume)
      simp only [Y, Y₀, Set.mem_sdiff, mem_ofPred_eq, not_and_or, not_lt] at ht
      rcases ht.2 with ht0 | htX
      · exact Or.inl (le_antisymm ht0 ht.1.1)
      · have heq := le_antisymm ht.1.2 htX
        have hfin : volume X ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
        rw [← ENNReal.ofReal_toReal hfin] at heq; have h1 := ENNReal.toReal_ofReal ht.1.1
        rw [heq, ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at h1; exact Or.inr h1.symm
    have hae : ({t ∈ Y | (s : EReal) < decrRearrOn X f t} : Set ℝ) =ᵐ[volume]
        {t ∈ Y₀ | ENNReal.ofReal t < m} := by
      refine ae_eq_set.mpr ⟨measure_mono_null (t := Y \ Y₀) (fun t ht ↦ ⟨ht.1.1, fun htY₀ ↦
        ht.2 ⟨htY₀, (coe_lt_decrRearrOn_iff hX hf htY₀.1.le htY₀.2 s).mp ht.1.2⟩⟩) hdiff_null,
        measure_mono_null (t := ∅) (fun t ht ↦ ht.2 ⟨⟨ht.1.1.1.le, ht.1.1.2.le⟩,
          (coe_lt_decrRearrOn_iff hX hf ht.1.1.1.le ht.1.1.2 s).mpr ht.1.2⟩) measure_empty⟩
    change volume {t ∈ Y | (s : EReal) < decrRearrOn X f t} = m; rw [measure_congr hae]
    rcases eq_or_lt_of_le (le_top : m ≤ ⊤) with hm_top | hm_fin
    · have hX_top : volume X = ⊤ := top_le_iff.mp (hm_top ▸ hm_le)
      rw [show {t ∈ Y₀ | ENNReal.ofReal t < m} = Ioi 0 by ext t; dsimp only [Y₀]; simp [hm_top,
        hX_top], Real.volume_Ioi, hm_top]
    · have hset : {t ∈ Y₀ | ENNReal.ofReal t < m} = Ioo 0 m.toReal := by
        ext t; dsimp only [Y₀]; simp only [mem_ofPred_eq, mem_Ioo]
        refine ⟨fun ⟨⟨ht0, _⟩, hlt⟩ ↦ ⟨ht0, ?_⟩, fun ⟨ht0, hlt⟩ ↦ ?_⟩
        · rw [← ENNReal.ofReal_toReal hm_fin.ne] at hlt
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hlt
        · have hlt' : ENNReal.ofReal t < m := by
            rw [← ENNReal.ofReal_toReal hm_fin.ne]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr hlt
          exact ⟨⟨ht0, hlt'.trans_le hm_le⟩, hlt'⟩
      rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hm_fin.ne]

theorem isRearrangementOn_decrRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X)
    {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) : IsRearrangementOn X f {t : ℝ | 0
    ≤ t ∧ ENNReal.ofReal t ≤ volume X} (decrRearrOn X f) := by
  obtain ⟨hvol, hsup⟩ := decrRearrOn_domain_vol_and_superlevel hX hf
  have hY_meas : MeasurableSet {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ volume X} :=
    measurableSet_Ici.inter
      (measurableSet_le ENNReal.continuous_ofReal.measurable measurable_const)
  exact isRearrangementOn_of_superlevel_eq hX hY_meas hX_pos hvol.symm hf
    (measurable_decrRearrOn hX hX_pos hf).aemeasurable fun s ↦ (hsup s).symm

private lemma volume_preimage_two_mul_abs {B : Set ℝ} (hB : B ⊆ Ici 0) : volume ((fun t : ℝ ↦ 2 *
    |t|) ⁻¹' B) = volume B := by
  set S := (fun t : ℝ ↦ 2 * |t|) ⁻¹' B
  have hsplit : volume S = volume (S ∩ Ici 0) + volume (S ∩ Iio 0) :=
    (measure_inter_add_sdiff₀ S measurableSet_Ici.nullMeasurableSet).symm.trans
      (by congr 2; ext t; simp [Set.mem_sdiff])
  have hpos : S ∩ Ici 0 = (fun t : ℝ ↦ 2 * t) ⁻¹' B := by
    ext t; simp only [S, mem_inter_iff, mem_preimage, mem_Ici]
    refine ⟨fun ⟨ht, ht0⟩ ↦ by rwa [abs_of_nonneg ht0] at ht, fun ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by have := mem_Ici.mp (hB ht); linarith
    exact ⟨by rwa [abs_of_nonneg ht0], ht0⟩
  have hneg : S ∩ Iio 0 = (fun t : ℝ ↦ (-1 : ℝ) * t) ⁻¹' ((S ∩ Ici 0) \ {0}) := by
    ext t; simp only [S, mem_inter_iff, mem_preimage, mem_Iio, Set.mem_sdiff, mem_Ici,
      mem_singleton_iff, neg_one_mul, abs_neg]
    exact ⟨fun ⟨ht, ht0⟩ ↦ ⟨⟨ht, by linarith⟩, by linarith⟩, fun ⟨⟨ht, ht0⟩, hne⟩ ↦ ⟨ht,
      lt_of_le_of_ne (by linarith) (neg_ne_zero.mp hne)⟩⟩
  have hvol_neg : volume (S ∩ Iio 0) = volume (S ∩ Ici 0) := by
    rw [hneg, Real.volume_preimage_mul_left (by norm_num), abs_of_neg (by norm_num), inv_neg,
      inv_one, neg_neg, ENNReal.ofReal_one, one_mul, measure_sdiff_null (measure_singleton 0)]
  rw [hsplit, hvol_neg, hpos, Real.volume_preimage_mul_left two_ne_zero, abs_of_pos (by norm_num),
    ← two_mul, ← mul_assoc]
  rw [show (2 : ℝ≥0∞) * ENNReal.ofReal 2⁻¹ = 1 by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num, one_mul]

theorem isRearrangementOn_symmRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0 < volume X)
    {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) : IsRearrangementOn X f {t : ℝ |
    ENNReal.ofReal (2 * |t|) ≤ volume X} (symmRearrOn X f) := by
  obtain ⟨hY_vol, hsup⟩ := decrRearrOn_domain_vol_and_superlevel hX hf
  let Y := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ volume X}
  set Z := {t : ℝ | ENNReal.ofReal (2 * |t|) ≤ volume X}
  have hZY : Z = (fun t : ℝ ↦ 2 * |t|) ⁻¹' Y :=
    Set.ext fun t ↦ ⟨fun h ↦ ⟨by positivity, h⟩, fun h ↦ h.2⟩
  have hZ_meas : MeasurableSet Z := measurableSet_le
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_abs)).measurable
      measurable_const
  have hZ_vol : volume Z = volume X :=
    (hZY ▸ volume_preimage_two_mul_abs (fun u (ht : u ∈ Y) ↦ ht.1)).trans hY_vol
  refine isRearrangementOn_of_superlevel_eq hX hZ_meas hX_pos hZ_vol.symm hf
    ((measurable_decrRearrOn hX hX_pos hf).comp
      (continuous_const.mul continuous_abs).measurable).aemeasurable fun s ↦ ?_
  have hpre : {t ∈ Z | (s : EReal) < symmRearrOn X f t} =
      (fun t : ℝ ↦ 2 * |t|) ⁻¹' {u ∈ Y | (s : EReal) < decrRearrOn X f u} := by
    ext t; simp [hZY, symmRearrOn_apply]
  have hsubY : {u ∈ Y | (s : EReal) < decrRearrOn X f u} ⊆ Ici 0 := fun u hu ↦ hu.1.1
  rw [hpre, volume_preimage_two_mul_abs hsubY]; dsimp only [Y]; exact (hsup s).symm

theorem isRearrangementOn_decrRearrOn_symmRearrOn {X : Set ℝ} (hX : MeasurableSet X) (hX_pos : 0
    < volume X) {f : ℝ → EReal} (hf : AEMeasurable f (volume.restrict X)) : IsRearrangementOn {t
    : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ volume X} (decrRearrOn X f) {t : ℝ | ENNReal.ofReal (2 *
    |t|) ≤ volume X} (symmRearrOn X f) :=
  (isRearrangementOn_decrRearrOn hX hX_pos hf).symm.trans
    (isRearrangementOn_symmRearrOn hX hX_pos hf)

end Papers.arxiv_2312_12535

end
