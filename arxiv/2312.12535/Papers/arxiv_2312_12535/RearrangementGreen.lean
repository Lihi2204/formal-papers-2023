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
public import Papers.arxiv_2312_12535.Rearrangement
public import Papers.arxiv_2312_12535.RobinProblem
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Symmetric Decreasing Rearrangement of the Robin Green's Function and Polarization

Explicit piecewise-linear formula and sharp comparisons for the symmetric decreasing rearrangement
`G#(x₀, y)` of the 1D Robin Green's function on `[-π, π]`, together with origin-directed
two-point polarization `robinPolarize b f` on `[-π, π]` and its fixed-point characterizations for
the Robin Green's function, formalized from `arXiv:2312.12535v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.12535».greenRobinSDR`,
  `Papers.«arxiv-2312.12535».greenRobin_polygon_chain`,
  `Papers.«arxiv-2312.12535».greenRobinSDR_piecewise_of_nonneg`,
  `Papers.«arxiv-2312.12535».greenRobinSDR_knots_of_pos`,
  `Papers.«arxiv-2312.12535».eqOn_greenRobinSDR_robinSDR`,
  `Papers.«arxiv-2312.12535».greenRobinSDR_le_zero`,
  `Papers.«arxiv-2312.12535».greenRobinSDR_eq_zero_iff`,
  `Papers.«arxiv-2312.12535».supportMeasure`,
  `Papers.«arxiv-2312.12535».greenRobinSDR_mul_robinSDR_le`,
  `Papers.«arxiv-2312.12535».erratum1_greensdr_unbounded_at_zero`.
* `Papers.«arxiv-2312.12535».robinPolarize`,
  `Papers.«arxiv-2312.12535».robinSDR_robinPolarize`,
  `Papers.«arxiv-2312.12535».greenRobin_gt_reflect_of_pos`,
  `Papers.«arxiv-2312.12535».greenRobin_gt_reflect_of_neg`,
  `Papers.«arxiv-2312.12535».robinPolarize_greenRobin_zero`,
  `Papers.«arxiv-2312.12535».greenRobin_polarize_ae_eq_iff_of_pos`,
  `Papers.«arxiv-2312.12535».greenRobin_polarize_eq_iff_of_pos`,
  `Papers.«arxiv-2312.12535».greenRobin_polarize_ae_eq_iff_of_neg`,
  `Papers.«arxiv-2312.12535».greenRobin_polarize_eq_iff_of_neg`.

## Source correspondence

* `arXiv:2312.12535v1`, Section 2.2 (`\label{greensdr}`, `\label{sdr of green}`,
  `\label{sdr epi f}`, `\label{polygonikh green}`) and Section 3 (`\label{polar}`,
  `\label{paradeigma}`).
-/

public noncomputable section

namespace Papers.arxiv_2312_12535

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Real

private lemma volume_superlevel_eq_restrict {X : Set ℝ} (hX : MeasurableSet X) (f : ℝ → EReal)
    (s : ℝ) : volume {x ∈ X | (s : EReal) < f x} =
    (volume.restrict X) {x | (s : EReal) < f x} := by
  rw [Measure.restrict_apply' hX]; congr 1; ext x; simp [and_comm]

private lemma ofReal_indicator_Icc (f : ℝ → ℝ) : (fun z ↦ ENNReal.ofReal ((Icc (-π) π).indicator
    f z)) = (Icc (-π) π).indicator (fun z ↦ ENNReal.ofReal (f z)) := by
  ext z; by_cases hz : z ∈ Icc (-π) π <;> simp [hz]

private lemma volume_Icc_pi : volume (Icc (-π) π) = ENNReal.ofReal (2 * π) := by
  rw [Real.volume_Icc]; ring_nf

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

private lemma exists_real_between {a b : EReal} (h : a < b) :
    ∃ s : ℝ, a < (s : EReal) ∧ (s : EReal) < b := by
  obtain ⟨c, ha, hb⟩ := exists_between h; cases c with
  | bot => exact absurd ha not_lt_bot
  | top => exact absurd hb not_top_lt
  | coe s => exact ⟨s, ha, hb⟩

/-! ### Symmetric decreasing rearrangement of Green's function and sharp comparisons -/

/-- Symmetric decreasing rearrangement `G#(x₀, y)` of `z ↦ G(x₀, z)` on `[-π, π]`. -/
def greenRobinSDR (α x₀ y : ℝ) : ℝ := (symmRearrOn (Icc (-π) π) (fun z ↦ (greenRobin α x₀ z :
    EReal)) y).toReal

theorem greenRobinSDR_def : greenRobinSDR = fun α x₀ y ↦ (symmRearrOn (Icc (-π) π) (fun z ↦
    (greenRobin α x₀ z : EReal)) y).toReal := by rfl

@[simp, grind =] theorem greenRobinSDR_apply (α x₀ y : ℝ) : greenRobinSDR α x₀ y = (symmRearrOn
    (Icc (-π) π) (fun z ↦ (greenRobin α x₀ z : EReal)) y).toReal := by rfl

theorem greenRobinSDR_even (α x₀ y : ℝ) : greenRobinSDR α x₀ (-y) = greenRobinSDR α x₀ y := by
  simp [greenRobinSDR_apply, symmRearrOn_apply]

private lemma decrRearrOn_Icc_comp_neg (R : ℝ) (f : ℝ → EReal) (t : ℝ) : decrRearrOn (Icc (-R) R)
    (fun z ↦ f (-z)) t = decrRearrOn (Icc (-R) R) f t := by
  have hvol (P : ℝ → Prop) :
      volume {z ∈ Icc (-R) R | P (-z)} = volume {z ∈ Icc (-R) R | P z} := by
    have hset : {z ∈ Icc (-R) R | P (-z)} =
        (fun z : ℝ ↦ (-1 : ℝ) * z) ⁻¹' {z ∈ Icc (-R) R | P z} := by
      ext z; simp only [mem_ofPred_eq, mem_preimage, mem_Icc, neg_one_mul]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by linarith, by linarith⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by linarith, by linarith⟩, hp⟩⟩
    rw [hset, Real.volume_preimage_mul_left (by norm_num)]; norm_num
  have hres (P : ℝ → Prop) : (volume.restrict (Icc (-R) R)) {z | P (-z)} =
      (volume.restrict (Icc (-R) R)) {z | P z} := by
    rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
    rw [Set.inter_comm, Set.inter_comm {z | P z}]; exact hvol P
  have hsup_le (g : ℝ → EReal) : essSup (fun z ↦ g (-z)) (volume.restrict (Icc (-R) R)) ≤
      essSup g (volume.restrict (Icc (-R) R)) := essSup_le_of_ae_le _ <| by
    rw [Filter.EventuallyLE, ae_iff]; change (volume.restrict (Icc (-R) R)) {z | ¬ g (-z) ≤ _} = 0
    rw [hres (fun z ↦ ¬ g z ≤ essSup g _)]; exact ae_iff.mp (ae_le_essSup (f := g))
  have hsup : essSup (fun z ↦ f (-z)) (volume.restrict (Icc (-R) R)) =
      essSup f (volume.restrict (Icc (-R) R)) :=
    le_antisymm (hsup_le f) (by simpa only [neg_neg] using hsup_le (fun z ↦ f (-z)))
  have hinf_ge (g : ℝ → EReal) : essInf g (volume.restrict (Icc (-R) R)) ≤
      essInf (fun z ↦ g (-z)) (volume.restrict (Icc (-R) R)) := le_essInf_of_ae_le _ <| by
    rw [Filter.EventuallyLE, ae_iff]; change (volume.restrict (Icc (-R) R)) {z | ¬ _ ≤ g (-z)} = 0
    rw [hres (fun z ↦ ¬ essInf g _ ≤ g z)]; exact ae_iff.mp (ae_essInf_le (f := g))
  have hinf : essInf (fun z ↦ f (-z)) (volume.restrict (Icc (-R) R)) =
      essInf f (volume.restrict (Icc (-R) R)) :=
    le_antisymm (by simpa only [neg_neg] using hinf_ge (fun z ↦ f (-z))) (hinf_ge f)
  simp only [decrRearrOn_def, hsup, hinf, fun s : ℝ ↦ hvol (fun z ↦ (s : EReal) < f z)]

theorem greenRobinSDR_neg_left (α x₀ y : ℝ) : greenRobinSDR α (-x₀) y = greenRobinSDR α x₀ y :=
    by
  simp only [greenRobinSDR_apply, symmRearrOn_apply]
  let F : ℝ → EReal := fun z ↦ (greenRobin α x₀ z : EReal)
  have hfn : (fun z : ℝ ↦ (greenRobin α (-x₀) z : EReal)) = fun z ↦ F (-z) := by
    ext z; dsimp only [F]; rw [← greenRobin_neg_neg α x₀ (-z), neg_neg]
  rw [hfn, decrRearrOn_Icc_comp_neg π F]

private lemma greenRobin_of_le {α x₀ z : ℝ} (hz : z ≤ x₀) : greenRobin α x₀ z = greenRobin α x₀
    x₀ - (1 - robinConst α * x₀) / 2 * (x₀ - z) := by
  rw [greenRobin_apply, greenRobin_apply, abs_of_nonneg (sub_nonneg.mpr hz), sub_self, abs_zero]
  ring

private lemma greenRobin_of_ge {α x₀ z : ℝ} (hz : x₀ ≤ z) : greenRobin α x₀ z = greenRobin α x₀
    x₀ - (1 + robinConst α * x₀) / 2 * (z - x₀) := by
  rw [greenRobin_apply, greenRobin_apply, abs_of_nonpos (sub_nonpos.mpr hz), sub_self, abs_zero]
  ring

private lemma greenRobin_of_le_neg_pi {α x₀ z : ℝ} (hx₀ : -π ≤ x₀) (hz : z ≤ x₀) :
    greenRobin α x₀ z = greenRobin α x₀ (-π) + (1 - robinConst α * x₀) / 2 * (z + π) := by
  rw [greenRobin_of_le hz, greenRobin_of_le hx₀]; ring

/-- Strict ordering of nodal and boundary values of `greenRobin` for `α > 0` and `x₀ ∈ (0, π]`.
-/
theorem greenRobin_polygon_chain {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ioc 0 π) : 0 < greenRobin α
    x₀ (-π) ∧ greenRobin α x₀ (-π) < greenRobin α 0 (-π) ∧ greenRobin α 0 (-π) = greenRobin α 0 π
    ∧ greenRobin α 0 π < greenRobin α x₀ π ∧ greenRobin α x₀ π ≤ greenRobin α x₀ x₀ ∧ (x₀ < π →
    greenRobin α x₀ π < greenRobin α x₀ x₀) ∧ greenRobin α x₀ x₀ < greenRobin α 0 0 := by
  have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα; have hpi := Real.pi_pos
  have hx₀_pos : 0 < x₀ := hx₀.1
  refine ⟨greenRobin_pos hα ⟨by linarith, hx₀.2⟩ ⟨le_rfl, by linarith⟩, ?_, ?_, ?_, ?_,
    fun hlt ↦ ?_, ?_⟩
  · rw [greenRobin_apply, greenRobin_apply, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; nlinarith
  · rw [greenRobin_apply, greenRobin_apply]; simp [abs_neg]
  · rw [greenRobin_apply, greenRobin_apply, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith [hx₀.2])]; nlinarith
  · rw [greenRobin_of_ge hx₀.2]
    linarith [mul_nonneg (by positivity : 0 ≤ (1 + robinConst α * x₀) / 2) (sub_nonneg.mpr hx₀.2)]
  · rw [greenRobin_of_ge hx₀.2]
    linarith [mul_pos (by positivity : 0 < (1 + robinConst α * x₀) / 2) (sub_pos.mpr hlt)]
  · rw [greenRobin_apply, greenRobin_zero_zero, sub_self, abs_zero]
    linarith [show 0 < robinConst α * x₀ ^ 2 by positivity]

private lemma symmRearrOn_greenRobin_of_nonneg {α x₀ y : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Icc 0 π) (hy : y ∈ Icc (-π) π) :
    symmRearrOn (Icc (-π) π) (fun z ↦ (greenRobin α x₀ z : EReal)) y =
      ((if |y| ≤ (π - x₀) / (1 - robinConst α * x₀) then
        greenRobin α x₀ x₀ - (1 - robinConst α ^ 2 * x₀ ^ 2) / 2 * |y|
      else greenRobin α x₀ (-π) + (1 - robinConst α * x₀) * (π - |y|) : ℝ) : EReal) := by
  set S := Icc (-π) π; have hS_meas : MeasurableSet S := measurableSet_Icc; let c := robinConst α
  have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα; have hpi := Real.pi_pos
  have h1m : 0 < 1 - c * x₀ := by dsimp only [c]; nlinarith [hx₀.2]
  have h1p : 0 < 1 + c * x₀ := by dsimp only [c]; nlinarith [hx₀.1]
  have h1sq : 0 < 1 - c ^ 2 * x₀ ^ 2 :=
    (show 1 - c ^ 2 * x₀ ^ 2 = (1 - c * x₀) * (1 + c * x₀) by ring) ▸ mul_pos h1m h1p
  let M := greenRobin α x₀ x₀; let P := greenRobin α x₀ π; let m := greenRobin α x₀ (-π)
  have hM_sub_P : M - P = (1 + c * x₀) / 2 * (π - x₀) :=
    (by dsimp only [M, P, c]; rw [greenRobin_of_ge hx₀.2]; ring)
  have hM_sub_m : M - m = (1 - c * x₀) / 2 * (x₀ + π) :=
    (by dsimp only [M, m, c]; rw [greenRobin_of_le (by linarith [hx₀.1] : -π ≤ x₀)]; ring)
  have hP_sub_m : P - m = x₀ * (1 - c * π) := by linarith [hM_sub_P, hM_sub_m]
  have hm_le_P : m ≤ P :=
    by linarith [hP_sub_m, mul_nonneg hx₀.1 (show 0 ≤ 1 - c * π by linarith)]
  let w := (π - x₀) / (1 - c * x₀); have hy_abs : |y| ≤ π := abs_le.mpr hy
  have hf_meas : AEMeasurable (fun z ↦ (greenRobin α x₀ z : EReal)) (volume.restrict S) :=
    (EReal.continuous_coe_iff.mpr
      ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id))).aemeasurable
  have hg_le_M : ∀ z, greenRobin α x₀ z ≤ M := fun z ↦ by
    rcases le_total z x₀ with hz | hz <;> dsimp only [M, c] at h1m h1p ⊢
    · rw [greenRobin_of_le hz]; nlinarith [h1m, sub_nonneg.mpr hz]
    · rw [greenRobin_of_ge hz]; nlinarith [h1p, sub_nonneg.mpr hz]
  rw [symmRearrOn_apply]; rcases lt_or_eq_of_le hy_abs with hy_lt | hy_eq
  · have ht_lt : ENNReal.ofReal (2 * |y|) < volume S :=
      volume_Icc_pi ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    set r : ℝ := if |y| ≤ w then M - (1 - c ^ 2 * x₀ ^ 2) / 2 * |y|
      else m + (1 - c * x₀) * (π - |y|)
    have hupper :
        decrRearrOn S (fun z ↦ (greenRobin α x₀ z : EReal)) (2 * |y|) ≤ (r : EReal) := by
      rw [decrRearrOn_le_coe_iff hS_meas hf_meas (by positivity) ht_lt]; by_cases hyw : |y| ≤ w
      · have hr_val : r = M - (1 - c ^ 2 * x₀ ^ 2) / 2 * |y| := by simp only [r, hyw, ↓reduceIte]
        rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hy_pos
        · have hrM : r = M := by rw [hr_val, ← hy0]; ring
          rw [show {z ∈ S | (r : EReal) < (greenRobin α x₀ z : EReal)} = ∅ from
            eq_empty_of_forall_notMem fun z hz ↦ (EReal.coe_lt_coe_iff.mp hz.2).not_ge
              (hrM ▸ hg_le_M z), measure_empty]; exact zero_le
        · let a := x₀ - 2 * (M - r) / (1 - c * x₀); let b := x₀ + 2 * (M - r) / (1 + c * x₀)
          have hMr_pos : 0 < M - r := by rw [hr_val]; nlinarith
          have hsub : {z ∈ S | (r : EReal) < (greenRobin α x₀ z : EReal)} ⊆ Ioo a b := by
            rintro z ⟨_, hrz⟩; rw [EReal.coe_lt_coe_iff] at hrz; rcases le_or_gt z x₀ with hz | hz
            · rw [greenRobin_of_le hz] at hrz; change r < M - (1 - c * x₀) / 2 * (x₀ - z) at hrz
              have ha_lt : a < z := by
                dsimp only [a]; rw [sub_lt_comm, lt_div_iff₀ h1m]
                linarith [show (x₀ - z) * (1 - c * x₀) = 2 * ((1 - c * x₀) / 2 * (x₀ - z)) by
                  ring]
              exact ⟨ha_lt, hz.trans_lt
                (by dsimp only [b]; linarith [div_pos (by linarith : 0 < 2 * (M - r)) h1p])⟩
            · rw [greenRobin_of_ge hz.le] at hrz
              change r < M - (1 + c * x₀) / 2 * (z - x₀) at hrz; have hb_gt : z < b := by
                dsimp only [b]; rw [← sub_lt_iff_lt_add', lt_div_iff₀ h1p]
                linarith [show (z - x₀) * (1 + c * x₀) = 2 * ((1 + c * x₀) / 2 * (z - x₀)) by
                  ring]
              exact ⟨(by dsimp only [a]; linarith [div_pos (by linarith : 0 < 2 * (M - r)) h1m] :
                a < x₀).trans hz, hb_gt⟩
          have hba : b - a = 2 * |y| := by
            dsimp only [a, b]; rw [show 2 * (M - r) / (1 - c * x₀) = (1 + c * x₀) * |y| by
              rw [div_eq_iff h1m.ne', hr_val]; ring, show 2 * (M - r) / (1 + c * x₀) =
              (1 - c * x₀) * |y| by rw [div_eq_iff h1p.ne', hr_val]; ring]; ring
          exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioo, hba])
      · have hr_val : r = m + (1 - c * x₀) * (π - |y|) := by simp only [r, hyw, ↓reduceIte]
        have hrm : 2 * (r - m) / (1 - c * x₀) = 2 * (π - |y|) := by
          rw [div_eq_iff h1m.ne', hr_val]; ring
        let a := -π + 2 * (r - m) / (1 - c * x₀); have ha_lt_x0 : a < x₀ := by
          have hw_mul := (div_lt_iff₀ h1m).mp (not_le.mp hyw); dsimp only [a]; rw [hrm]
          linarith [abs_nonneg y, mul_nonneg (mul_nonneg hc.le hx₀.1) (abs_nonneg y),
            show |y| * (1 - c * x₀) + c * x₀ * |y| = |y| by ring]
        have hsub : {z ∈ S | (r : EReal) < (greenRobin α x₀ z : EReal)} ⊆ Ioc a π := by
          rintro z ⟨hzS, hrz⟩; rw [EReal.coe_lt_coe_iff] at hrz; refine ⟨?_, hzS.2⟩
          rcases le_or_gt z x₀ with hz | hz
          · rw [greenRobin_of_le_neg_pi (by linarith [hx₀.1]) hz] at hrz
            dsimp only [a]; rw [← lt_sub_iff_add_lt', div_lt_iff₀ h1m]
            linarith [show (z - -π) * (1 - c * x₀) = 2 * ((1 - c * x₀) / 2 * (z + π)) by ring]
          · exact ha_lt_x0.trans hz
        exact (measure_mono hsub).trans_eq
          (by rw [Real.volume_Ioc, show π - a = 2 * |y| by dsimp only [a]; rw [hrm]; ring])
    refine le_antisymm hupper (ereal_le_iff_forall_le_coe.mpr fun s hs ↦ ?_)
    by_contra hlt; have hsr : s < r := EReal.coe_lt_coe_iff.mp (not_le.mp hlt)
    have hvol_le := (decrRearrOn_le_coe_iff hS_meas hf_meas (by positivity) ht_lt s).mp hs
    by_cases hyw : |y| < w
    · have hr_val : r = M - (1 - c ^ 2 * x₀ ^ 2) / 2 * |y| := by simp only [r, hyw.le, ↓reduceIte]
      have hPr : P < r := by
        have h2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ h1m).mp hyw) h1p; rw [hr_val]
        linarith [hM_sub_P, show (1 - c ^ 2 * x₀ ^ 2) * |y| =
          (1 + c * x₀) * (|y| * (1 - c * x₀)) by ring]
      let s' := max s ((P + r) / 2); have hs_le : s ≤ s' := le_max_left _ _
      have hPs' : P < s' := (by linarith : P < (P + r) / 2).trans_le (le_max_right _ _)
      have hs'r : s' < r := max_lt hsr (by linarith)
      let a' := x₀ - 2 * (M - s') / (1 - c * x₀); let b' := x₀ + 2 * (M - s') / (1 + c * x₀)
      have hb'_le : b' ≤ π := by
        dsimp only [b']; rw [← le_sub_iff_add_le', div_le_iff₀ h1p]
        linarith [hPs', show (π - x₀) * (1 + c * x₀) = 2 * (M - P) by rw [hM_sub_P]; ring]
      have ha'_ge : -π ≤ a' := by
        dsimp only [a']; rw [le_sub_comm, div_le_iff₀ h1m]
        linarith [hPs', hm_le_P, show (x₀ - -π) * (1 - c * x₀) = 2 * (M - m) by
          rw [hM_sub_m]; ring]
      have hsup : Ioo a' b' ⊆ {z ∈ S | (s : EReal) < (greenRobin α x₀ z : EReal)} := by
        intro z hz; refine ⟨⟨ha'_ge.trans hz.1.le, hz.2.le.trans hb'_le⟩,
          EReal.coe_lt_coe_iff.mpr (hs_le.trans_lt ?_)⟩
        rcases le_total z x₀ with hzx | hzx
        · rw [greenRobin_of_le hzx]; change s' < M - (1 - c * x₀) / 2 * (x₀ - z)
          have h1 : x₀ - z < 2 * (M - s') / (1 - c * x₀) :=
            (by dsimp only [a'] at hz; linarith [hz.1])
          rw [lt_div_iff₀ h1m] at h1
          linarith [show (x₀ - z) * (1 - c * x₀) = 2 * ((1 - c * x₀) / 2 * (x₀ - z)) by ring]
        · rw [greenRobin_of_ge hzx]; change s' < M - (1 + c * x₀) / 2 * (z - x₀)
          have h1 : z - x₀ < 2 * (M - s') / (1 + c * x₀) := by
            dsimp only [b'] at hz; linarith [hz.2]
          rw [lt_div_iff₀ h1p] at h1
          linarith [show (z - x₀) * (1 + c * x₀) = 2 * ((1 + c * x₀) / 2 * (z - x₀)) by ring]
      have hba' : 2 * |y| < b' - a' := by
        have hba_eq : b' - a' = 4 * (M - s') / (1 - c ^ 2 * x₀ ^ 2) := by
          dsimp only [a', b']
          rw [show (x₀ + 2 * (M - s') / (1 + c * x₀)) - (x₀ - 2 * (M - s') / (1 - c * x₀)) =
            2 * (M - s') / (1 + c * x₀) + 2 * (M - s') / (1 - c * x₀) by ring,
            div_add_div _ _ h1p.ne' h1m.ne']; congr 1 <;> ring
        rw [hba_eq, lt_div_iff₀ h1sq]; rw [hr_val] at hs'r
        linarith [show 2 * |y| * (1 - c ^ 2 * x₀ ^ 2) = 4 * ((1 - c ^ 2 * x₀ ^ 2) / 2 * |y|) by
          ring]
      have hlt_vol : ENNReal.ofReal (2 * |y|) < volume (Ioo a' b') := Real.volume_Ioo ▸
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [abs_nonneg y])).mpr hba'
      exact (hlt_vol.trans_le ((measure_mono hsup).trans hvol_le)).false
    · have hw_le : w ≤ |y| := not_lt.mp hyw; have hr_val : r = m + (1 - c * x₀) * (π - |y|) := by
        dsimp only [r]; split_ifs with heq
        · rw [le_antisymm heq hw_le]
          dsimp only [w]; rw [show (1 - c ^ 2 * x₀ ^ 2) / 2 * ((π - x₀) / (1 - c * x₀)) =
            (1 + c * x₀) / 2 * (π - x₀) by field_simp [h1m.ne']; ring, show (1 - c * x₀) * (π -
            (π - x₀) / (1 - c * x₀)) = x₀ * (1 - c * π) by field_simp [h1m.ne']; ring]
          linarith [hM_sub_P, hP_sub_m]
        · rfl
      have hmr : m < r := by rw [hr_val]; linarith [mul_pos h1m (sub_pos.mpr hy_lt)]
      have hrP : r ≤ P := by
        have hw_mul := (div_le_iff₀ h1m).mp hw_le; rw [hr_val]
        linarith [hP_sub_m, show (1 - c * x₀) * (π - |y|) - x₀ * (1 - c * π) =
          (π - x₀) - |y| * (1 - c * x₀) by ring]
      let s' := max s ((m + r) / 2); have hs_le : s ≤ s' := le_max_left _ _
      have hms' : m < s' := (by linarith : m < (m + r) / 2).trans_le (le_max_right _ _)
      have hs'r : s' < r := max_lt hsr (by linarith); let a' := -π + 2 * (s' - m) / (1 - c * x₀)
      have ha'_ge : -π ≤ a' := by
        dsimp only [a']; linarith [div_pos (by linarith : 0 < 2 * (s' - m)) h1m]
      have hsup : Ioc a' π ⊆ {z ∈ S | (s : EReal) < (greenRobin α x₀ z : EReal)} := by
        intro z hz
        refine ⟨⟨ha'_ge.trans hz.1.le, hz.2⟩, EReal.coe_lt_coe_iff.mpr (hs_le.trans_lt ?_)⟩
        rcases le_total z x₀ with hzx | hzx
        · rw [greenRobin_of_le_neg_pi (by linarith [hx₀.1]) hzx]
          have h1 : 2 * (s' - m) / (1 - c * x₀) < z + π :=
            (by dsimp only [a'] at hz; linarith [hz.1])
          rw [div_lt_iff₀ h1m] at h1
          linarith [show (z + π) * (1 - c * x₀) = 2 * ((1 - c * x₀) / 2 * (z + π)) by ring]
        · rw [greenRobin_of_ge hzx]; change s' < M - (1 + c * x₀) / 2 * (z - x₀)
          have hle_z : (1 + c * x₀) / 2 * (z - x₀) ≤ (1 + c * x₀) / 2 * (π - x₀) :=
            mul_le_mul_of_nonneg_left (by linarith [hz.2]) (by positivity)
          linarith [hM_sub_P, hs'r, hrP]
      have hpia' : 2 * |y| < π - a' := by
        have h1 : 2 * (s' - m) / (1 - c * x₀) < 2 * (π - |y|) := by
          rw [div_lt_iff₀ h1m]; rw [hr_val] at hs'r
          linarith [show 2 * (π - |y|) * (1 - c * x₀) = 2 * ((1 - c * x₀) * (π - |y|)) by ring]
        dsimp only [a']; linarith
      have hlt_vol : ENNReal.ofReal (2 * |y|) < volume (Ioc a' π) := Real.volume_Ioc ▸
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [abs_nonneg y])).mpr hpia'
      exact (hlt_vol.trans_le ((measure_mono hsup).trans hvol_le)).false
  · rw [hy_eq, decrRearrOn_of_volume_eq _ (by positivity) volume_Icc_pi.symm]
    have hbranch : (if π ≤ w then M - (1 - c ^ 2 * x₀ ^ 2) / 2 * π
        else m + (1 - c * x₀) * (π - π)) = m := by
      split_ifs with hpw
      · have hx0_zero : x₀ = 0 := by have := (le_div_iff₀ h1m).mp hpw; nlinarith [hx₀.1]
        subst hx0_zero; dsimp only [M, m]; rw [greenRobin_apply, greenRobin_apply]; simp; ring
      · ring
    rw [hbranch]; have hge_m : ∀ z ∈ S, m ≤ greenRobin α x₀ z := fun z hz ↦ by
      rcases le_total z x₀ with hzx | hzx
      · rw [greenRobin_of_le hzx]
        linarith [hM_sub_m, mul_nonneg (by positivity : 0 ≤ (1 - c * x₀) / 2)
          (by linarith [hz.1] : 0 ≤ z + π)]
      · rw [greenRobin_of_ge hzx]; have hle1 := mul_le_mul_of_nonneg_left
          (by linarith [hz.2] : z - x₀ ≤ π - x₀) (by positivity : 0 ≤ (1 + c * x₀) / 2)
        linarith [hM_sub_P, hm_le_P]
    refine le_antisymm ?_ (le_essInf_of_ae_le _ ((ae_restrict_mem hS_meas).mono
      fun z hz ↦ EReal.coe_le_coe_iff.mpr (hge_m z hz)))
    by_contra hlt; obtain ⟨s, hmu, hue⟩ := exists_real_between (not_le.mp hlt)
    have hms : m < s := EReal.coe_lt_coe_iff.mp hmu; let r := (m + s) / 2
    have hmr : 0 < r - m := (by dsimp only [r]; linarith)
    have hrs : r < s := (by dsimp only [r]; linarith)
    let δ := min π ((r - m) / (1 - c * x₀)); have hδ_pos : 0 < δ := lt_min hpi (div_pos hmr h1m)
    have hsub : {z ∈ S | (r : EReal) < (greenRobin α x₀ z : EReal)} ⊆ Ioc (-π + δ) π := by
      rintro z ⟨hzS, hrz⟩; rw [EReal.coe_lt_coe_iff] at hrz; refine ⟨?_, hzS.2⟩
      by_contra hle; push Not at hle
      have hzx : z ≤ x₀ := by linarith [min_le_left π ((r - m) / (1 - c * x₀)), hx₀.1]
      rw [greenRobin_of_le_neg_pi (by linarith [hx₀.1]) hzx] at hrz
      have h1 : (z + π) * (1 - c * x₀) ≤ r - m :=
        (le_div_iff₀ h1m).mp ((by linarith : z + π ≤ δ).trans (min_le_right _ _))
      linarith [show (z + π) * (1 - c * x₀) = 2 * ((1 - c * x₀) / 2 * (z + π)) by ring]
    have hvol_lt : volume {z ∈ S | (r : EReal) < (greenRobin α x₀ z : EReal)} < volume S :=
      (measure_mono hsub).trans_lt (by
        rw [Real.volume_Ioc, show S = Icc (-π) π from rfl, volume_Icc_pi]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    exact (hue.trans ((essInf_lt_coe_iff hS_meas (volume_Icc_pi ▸ ENNReal.ofReal_lt_top)
      hf_meas s).mpr ⟨r, hrs, hvol_lt⟩)).false

/-- Explicit piecewise-linear formula for `greenRobinSDR α x₀` on `[-π, π]` when `x₀ ∈ [0, π]`.
-/
theorem greenRobinSDR_piecewise_of_nonneg {α x₀ y : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc 0 π)
    (hy : y ∈ Icc (-π) π) :
    greenRobinSDR α x₀ y = if |y| ≤ (π - x₀) / (1 - robinConst α * x₀) then
        greenRobin α x₀ x₀ - (1 - robinConst α ^ 2 * x₀ ^ 2) / 2 * |y|
      else greenRobin α x₀ (-π) + (1 - robinConst α * x₀) * (π - |y|) := by
  rw [greenRobinSDR_apply, symmRearrOn_greenRobin_of_nonneg hα hx₀ hy, EReal.toReal_coe]

/-- Knot and level-matching properties of `greenRobinSDR α x₀` for `x₀ ∈ (0, π]`. -/
theorem greenRobinSDR_knots_of_pos {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ioc 0 π) :
    let c := robinConst α; let y₀ := (c * x₀ * π + π - 2 * x₀) / (c * x₀ - 1)
    let y₁ := (y₀ - π) / 2
    y₀ ∈ Ioc (-π) π ∧ greenRobin α x₀ y₀ = greenRobin α x₀ π ∧
      y₁ ∈ Ioc (-π) 0 ∧ greenRobinSDR α x₀ (-π) = greenRobin α x₀ (-π) ∧
      greenRobinSDR α x₀ y₁ = greenRobin α x₀ π ∧
      greenRobinSDR α x₀ 0 = greenRobin α x₀ x₀ := by
  have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα; have hpi := Real.pi_pos
  let c := robinConst α; have h1m : 0 < 1 - c * x₀ := by dsimp only [c]; nlinarith [hx₀.2]
  have hcm1 : c * x₀ - 1 ≠ 0 := by linarith
  let y₀ := (c * x₀ * π + π - 2 * x₀) / (c * x₀ - 1); let y₁ := (y₀ - π) / 2
  have hy₀_alt : y₀ = (2 * x₀ - c * x₀ * π - π) / (1 - c * x₀) :=
    (by dsimp only [y₀]; rw [div_eq_div_iff hcm1 h1m.ne']; ring)
  have hy₁_eq : y₁ = -(π - x₀) / (1 - c * x₀) := by
    dsimp only [y₁]; rw [hy₀_alt, div_sub' h1m.ne', div_div,
      div_eq_div_iff (mul_ne_zero h1m.ne' two_ne_zero) h1m.ne']; ring
  have hy₀_gt : -π < y₀ := by
    have hdiff : y₀ - (-π) = 2 * x₀ * (1 - c * π) / (1 - c * x₀) :=
      (by rw [hy₀_alt, div_sub' h1m.ne']; congr 1; ring)
    have hnum : 0 < 2 * x₀ * (1 - c * π) := mul_pos (by linarith [hx₀.1]) (by linarith)
    linarith [div_pos hnum h1m]
  have hx₀_sub_y₀ : x₀ - y₀ = (1 + c * x₀) * (π - x₀) / (1 - c * x₀) :=
    (by rw [hy₀_alt, sub_div' h1m.ne']; congr 1; ring)
  have hy₀_le_x₀ : y₀ ≤ x₀ := by linarith [hx₀_sub_y₀, div_nonneg (mul_nonneg
    (by linarith [mul_pos hc hx₀.1] : 0 ≤ 1 + c * x₀) (sub_nonneg.mpr hx₀.2)) h1m.le]
  have hy₀_mem : y₀ ∈ Ioc (-π) π := ⟨hy₀_gt, hy₀_le_x₀.trans hx₀.2⟩
  have hy₁_mem : y₁ ∈ Ioc (-π) 0 :=
    ⟨by dsimp only [y₁]; linarith, by dsimp only [y₁]; linarith [hy₀_mem.2]⟩
  refine ⟨hy₀_mem, ?_, hy₁_mem, ?_, ?_, ?_⟩
  · rw [greenRobin_of_le hy₀_le_x₀, greenRobin_of_ge hx₀.2, hx₀_sub_y₀,
      show (1 - robinConst α * x₀) / 2 * ((1 + c * x₀) * (π - x₀) / (1 - c * x₀)) =
      (1 + robinConst α * x₀) / 2 * (π - x₀) by
      dsimp only [c] at h1m ⊢; rw [mul_div_assoc', div_eq_iff h1m.ne']; ring]
  · rw [greenRobinSDR_piecewise_of_nonneg hα ⟨hx₀.1.le, hx₀.2⟩ ⟨le_rfl, by linarith⟩, abs_neg,
      abs_of_pos hpi]; split_ifs with hle
    · exfalso; have := (le_div_iff₀ h1m).mp hle; nlinarith [hx₀.1]
    · ring
  · rw [greenRobinSDR_piecewise_of_nonneg hα ⟨hx₀.1.le, hx₀.2⟩
      ⟨hy₁_mem.1.le, hy₁_mem.2.trans hpi.le⟩]
    have habs : |y₁| = (π - x₀) / (1 - robinConst α * x₀) :=
      (by rw [abs_of_nonpos hy₁_mem.2, hy₁_eq]; dsimp only [c]; ring)
    rw [habs, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, greenRobin_of_ge hx₀.2]
    rw [show (1 - robinConst α ^ 2 * x₀ ^ 2) / 2 * ((π - x₀) / (1 - robinConst α * x₀)) =
      (1 + robinConst α * x₀) / 2 * (π - x₀) by
      dsimp only [c] at h1m; rw [mul_div_assoc', div_eq_iff h1m.ne']; ring]
  · rw [greenRobinSDR_piecewise_of_nonneg hα ⟨hx₀.1.le, hx₀.2⟩ ⟨by linarith, hpi.le⟩, abs_zero,
      ite_eq_left_iff.mpr fun h ↦ (h (div_nonneg (sub_nonneg.mpr hx₀.2) h1m.le)).elim]; ring

theorem greenRobinSDR_zero_left {α y : ℝ} (hα : 0 < α) (hy : y ∈ Icc (-π) π) : greenRobinSDR α 0
    y = greenRobin α 0 y := by
  rw [greenRobinSDR_piecewise_of_nonneg hα ⟨le_rfl, Real.pi_pos.le⟩ hy]
  simp only [mul_zero, sub_zero, div_one, sq, zero_mul, abs_le.mpr hy, ↓reduceIte,
    greenRobin_apply, zero_sub, abs_neg]; ring

theorem eqOn_greenRobinSDR_robinSDR {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) : EqOn
    (greenRobinSDR α x₀) (robinSDR (greenRobin α x₀)) (Ioo (-π) π) := by
  have hcont : ContinuousOn (greenRobin α x₀) (Icc (-π) π) :=
    ((continuous_greenRobin α).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hint : IntegrableOn (greenRobin α x₀) (Icc (-π) π) volume := hcont.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] greenRobin α x₀ :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ (greenRobin_pos hα hx₀ hz).le
  intro y hy; rcases eq_or_ne y 0 with rfl | hy0
  · rw [greenRobinSDR_apply,
      ← coe_robinSDR_zero_eq_symmRearrOn hnn (isCompact_Icc.bddAbove_image hcont),
      EReal.toReal_coe]
  · exact toReal_symmRearrOn_eq_robinSDR hint hnn hy hy0

theorem greenRobinSDR_ae_eq_robinSDR {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) :
    greenRobinSDR α x₀ =ᵐ[volume.restrict (Icc (-π) π)] robinSDR (greenRobin α x₀) := by
  have hnull : volume (Icc (-π) π \ Ioo (-π) π) = 0 := by
    refine measure_mono_null (t := {-π, π}) (fun y hy ↦ ?_) ((Set.toFinite _).measure_zero volume)
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, not_and_or, not_lt] at hy
    exact hy.2.imp (fun h ↦ le_antisymm h hy.1.1) (fun h ↦ le_antisymm hy.1.2 h)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy_not hy_mem
  exact eqOn_greenRobinSDR_robinSDR hα hx₀ (by by_contra h; exact hy_not ⟨hy_mem, h⟩)

theorem greenRobinSDR_pos {α x₀ y : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) (hy : y ∈ Icc (-π) π)
    : 0 < greenRobinSDR α x₀ y := by
  wlog hx₀_nn : 0 ≤ x₀ generalizing x₀
  · rw [← greenRobinSDR_neg_left]
    exact this ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ (by linarith)
  have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα
  have h1m : 0 < 1 - robinConst α * x₀ := by nlinarith [hx₀.2]
  rw [greenRobinSDR_piecewise_of_nonneg hα ⟨hx₀_nn, hx₀.2⟩ hy]; split_ifs with hle
  · have hP : greenRobin α x₀ π ≤
        greenRobin α x₀ x₀ - (1 - robinConst α ^ 2 * x₀ ^ 2) / 2 * |y| := by
      have hmul_le : (1 - robinConst α * x₀) * |y| ≤ π - x₀ := by
        have := (le_div_iff₀ h1m).mp hle; linarith
      have hmul := mul_le_mul_of_nonneg_left hmul_le (by nlinarith : 0 ≤ 1 + robinConst α * x₀)
      rw [greenRobin_of_ge hx₀.2]; linarith [show (1 - robinConst α ^ 2 * x₀ ^ 2) * |y| =
        (1 + robinConst α * x₀) * ((1 - robinConst α * x₀) * |y|) by ring]
    exact (greenRobin_pos hα hx₀ ⟨by linarith [Real.pi_pos], le_rfl⟩).trans_le hP
  · have hm := greenRobin_pos hα hx₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hy_abs : |y| ≤ π := abs_le.mpr hy; nlinarith

/-- Strict kernel comparison `G#(x₀, y) < G(0, y)` on `[-π, π]` whenever `x₀ ≠ 0`. -/
theorem greenRobinSDR_lt_zero_of_ne {α x₀ y : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) (hne : x₀ ≠
    0) (hy : y ∈ Icc (-π) π) : greenRobinSDR α x₀ y < greenRobin α 0 y := by
  wlog hx₀_pos : 0 < x₀ generalizing x₀
  · rw [← greenRobinSDR_neg_left]; exact this ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
      (neg_ne_zero.mpr hne) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hx₀_pos) hne))
  have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα; let c := robinConst α
  have h1m : 0 < 1 - c * x₀ := by dsimp only [c]; nlinarith [hx₀.2]
  have hy_abs : |y| ≤ π := abs_le.mpr hy
  have hG0 : greenRobin α 0 y = 1 / (2 * c) - |y| / 2 :=
    (by dsimp only [c]; rw [greenRobin_apply]; simp [abs_neg]; ring)
  rw [greenRobinSDR_piecewise_of_nonneg hα ⟨hx₀_pos.le, hx₀.2⟩ hy, hG0]; split_ifs with hle
  · rw [show greenRobin α x₀ x₀ = 1 / (2 * c) - c * x₀ ^ 2 / 2 by
      dsimp only [c]; rw [greenRobin_apply, sub_self, abs_zero]; ring]
    have h1cy : 0 < 1 - c * |y| := by dsimp only [c]; nlinarith
    linarith [mul_pos (by positivity : 0 < c * x₀ ^ 2) h1cy, show (1 / (2 * c) - |y| / 2) -
      (1 / (2 * c) - c * x₀ ^ 2 / 2 - (1 - c ^ 2 * x₀ ^ 2) / 2 * |y|) =
      c * x₀ ^ 2 * (1 - c * |y|) / 2 by ring]
  · have hw_lt : (π - x₀) / (1 - c * x₀) < |y| := not_le.mp hle
    have hv_pos : 0 < (1 - c * x₀) * |y| - (π - x₀) :=
      (by have := (div_lt_iff₀ h1m).mp hw_lt; linarith)
    rw [show greenRobin α x₀ (-π) = 1 / (2 * c) + c * π * x₀ / 2 - (x₀ + π) / 2 by
      dsimp only [c]; rw [greenRobin_apply, abs_of_nonneg (by linarith [Real.pi_pos])]; ring]
    have hcx0 : 0 ≤ c * x₀ * (π - |y|) :=
      mul_nonneg (mul_nonneg hc.le hx₀_pos.le) (sub_nonneg.mpr hy_abs)
    linarith [show 2 * ((1 / (2 * c) - |y| / 2) - ((1 / (2 * c) + c * π * x₀ / 2 - (x₀ + π) / 2) +
      (1 - c * x₀) * (π - |y|))) = ((1 - c * x₀) * |y| - (π - x₀)) + c * x₀ * (π - |y|) by ring]

/-- Sharp Green's kernel rearrangement inequality `G#(x₀, y) ≤ G(0, y)` on `[-π, π]`. -/
theorem greenRobinSDR_le_zero {α x₀ y : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) (hy : y ∈ Icc
    (-π) π) : greenRobinSDR α x₀ y ≤ greenRobin α 0 y := by
  rcases eq_or_ne x₀ 0 with rfl | hne
  · exact (greenRobinSDR_zero_left hα hy).le
  · exact (greenRobinSDR_lt_zero_of_ne hα hx₀ hne hy).le

theorem exists_greenRobinSDR_eq_zero_iff {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) : (∃ y ∈
    Icc (-π) π, greenRobinSDR α x₀ y = greenRobin α 0 y) ↔ x₀ = 0 := by
  refine ⟨fun ⟨y, hy, heq⟩ ↦ by_contra fun hne ↦
    (greenRobinSDR_lt_zero_of_ne hα hx₀ hne hy).ne heq, ?_⟩
  rintro rfl; have h0 : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  exact ⟨0, h0, greenRobinSDR_zero_left hα h0⟩

theorem greenRobinSDR_eq_zero_iff {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) : (∀ y ∈ Icc
    (-π) π, greenRobinSDR α x₀ y = greenRobin α 0 y) ↔ x₀ = 0 := by
  refine ⟨fun hall ↦ ?_, fun h0 y hy ↦ by rw [h0]; exact greenRobinSDR_zero_left hα hy⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  exact (exists_greenRobinSDR_eq_zero_iff hα hx₀).mp ⟨0, h0_mem, hall 0 h0_mem⟩

theorem forall_greenRobinSDR_eq_zero_iff_exists {α x₀ : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Icc (-π) π) :
    (∀ y ∈ Icc (-π) π, greenRobinSDR α x₀ y = greenRobin α 0 y) ↔ (∃ y ∈ Icc (-π) π,
    greenRobinSDR α x₀ y = greenRobin α 0 y) := by
  rw [greenRobinSDR_eq_zero_iff hα hx₀, exists_greenRobinSDR_eq_zero_iff hα hx₀]

/-- Lebesgue measure `λ_f` of the support `{y ∈ [-π, π] | f y ≠ 0}` on `[-π, π]`. -/
def supportMeasure (f : ℝ → ℝ) : ℝ := volume.real {y ∈ Icc (-π) π | f y ≠ 0}

theorem supportMeasure_def : supportMeasure = fun f ↦ volume.real {y ∈ Icc (-π) π | f y ≠ 0} :=
    by rfl

@[simp, grind =] theorem supportMeasure_apply (f : ℝ → ℝ) : supportMeasure f = volume.real {y ∈
    Icc (-π) π | f y ≠ 0} := by rfl

theorem supportMeasure_mem_Ioc {f : ℝ → ℝ} (hf_ne : ¬ f =ᵐ[volume.restrict (Icc (-π) π)] 0) :
    supportMeasure f ∈ Ioc 0 (2 * π) := by
  let S := Icc (-π) π; let N := {y ∈ S | f y ≠ 0}
  have hle : volume N ≤ ENNReal.ofReal (2 * π) := volume_Icc_pi ▸ measure_mono fun y hy ↦ hy.1
  have hfin : volume N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hpos : 0 < volume N := pos_iff_ne_zero.mpr fun h0 ↦ hf_ne <| by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc]
    convert h0 using 2; ext y; exact and_comm
  rw [supportMeasure_apply, measureReal_def]; exact ⟨ENNReal.toReal_pos hpos.ne' hfin,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

theorem symmRearrOn_pos_of_mem_Ioo_supportMeasure {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π)
    volume) (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hf_ne : ¬ f =ᵐ[volume.restrict (Icc
    (-π) π)] 0) {y : ℝ} (hy : y ∈ Ioo (-(supportMeasure f / 2)) (supportMeasure f / 2)) : (0 :
    EReal) < symmRearrOn (Icc (-π) π) (fun z ↦ (f z : EReal)) y := by
  let S := Icc (-π) π; let μ := volume.restrict S
  have hlam := supportMeasure_mem_Ioc hf_ne; let g : ℝ → ℝ := fun z ↦ max (f z) 0
  have hfg : (fun z ↦ (f z : EReal)) =ᵐ[μ] fun z ↦ (g z : EReal) :=
    hf_nn.mono fun z hz ↦ by simp only [Pi.zero_apply] at hz; simp [g, max_eq_left hz]
  have hg_meas : AEMeasurable (fun z ↦ (g z : EReal)) μ :=
    (EReal.continuous_coe_iff.mpr (continuous_max.comp
      (continuous_id.prodMk continuous_const))).measurable.comp_aemeasurable hf.aemeasurable
  have hvol_eq : volume {z ∈ S | (0 : EReal) < (g z : EReal)} = ENNReal.ofReal (supportMeasure f)
      := by
    have h1 : volume {z ∈ S | (0 : EReal) < (g z : EReal)} = volume {z ∈ S | f z ≠ 0} := by
      rw [← EReal.coe_zero, volume_superlevel_eq_restrict measurableSet_Icc]
      have h2 : volume {z ∈ S | f z ≠ 0} = μ {z | f z ≠ 0} := by
        rw [Measure.restrict_apply' measurableSet_Icc]; congr 1; ext z; simp [S, and_comm]
      rw [h2]; refine measure_congr (hf_nn.mono fun z hz ↦ ?_); simp only [Pi.zero_apply] at hz
      simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff, g, max_eq_left hz]
      exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hz h.symm⟩
    have hfin : volume {y ∈ S | f y ≠ 0} ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_Icc_pi ▸ ENNReal.ofReal_ne_top) (measure_mono fun z hz ↦ hz.1)
    rw [h1, supportMeasure_apply, measureReal_def, ENNReal.ofReal_toReal hfin]
  have habs_lt : 2 * |y| < supportMeasure f := by have := abs_lt.mpr hy; linarith
  have htS := volume_Icc_pi ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (habs_lt.trans_le hlam.2); rw [symmRearrOn_congr_ae measurableSet_Icc hfg, symmRearrOn_apply]
  exact (coe_lt_decrRearrOn_iff measurableSet_Icc hg_meas (by positivity) htS 0).mpr
    (hvol_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hlam.1).mpr habs_lt)

theorem robinSDR_pos_of_mem_Ioo_supportMeasure {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π)
    volume) (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hf_ne : ¬ f =ᵐ[volume.restrict (Icc
    (-π) π)] 0) {y : ℝ} (hy : y ∈ Ioo (-(supportMeasure f / 2)) (supportMeasure f / 2)) (hy0 : y
    ≠ 0) : 0 < robinSDR f y := by
  have hlam := supportMeasure_mem_Ioc hf_ne
  have hy_pi : y ∈ Ioo (-π) π := ⟨by linarith [hy.1, hlam.2], by linarith [hy.2, hlam.2]⟩
  exact EReal.coe_lt_coe_iff.mp ((coe_robinSDR_eq_symmRearrOn hf hf_nn hy_pi hy0).symm ▸
    symmRearrOn_pos_of_mem_Ioo_supportMeasure hf hf_nn hf_ne hy)

theorem robinSDR_pos_of_mem_Ioo_supportMeasure_of_essSup_ne_top {f : ℝ → ℝ} (hf : IntegrableOn f
    (Icc (-π) π) volume) (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f) (hf_ne : ¬ f
    =ᵐ[volume.restrict (Icc (-π) π)] 0) (hbdd : essSup (fun z ↦ ENNReal.ofReal (f z))
    (volume.restrict (Icc (-π) π)) ≠ ⊤) {y : ℝ} (hy : y ∈ Ioo (-(supportMeasure f / 2))
    (supportMeasure f / 2)) : 0 < robinSDR f y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact EReal.coe_lt_coe_iff.mp ((coe_robinSDR_zero_eq_symmRearrOn_of_essSup_ne_top hf_nn
      hbdd).symm ▸ symmRearrOn_pos_of_mem_Ioo_supportMeasure hf hf_nn hf_ne hy)
  · exact robinSDR_pos_of_mem_Ioo_supportMeasure hf hf_nn hf_ne hy hy0

/-- Repaired product comparison `0 < G#(x₀, y) f#(y) ≤ G(0, y) f#(y)` on `(-λ_f / 2, λ_f / 2) \
{0}` with equality characterization `x₀ = 0`. -/
private lemma greenRobinSDR_mul_comparison_of_pos {α x₀ : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Icc (-π) π) {U : Set ℝ} (hU_sub : U ⊆ Icc (-π) π) {y₀ : ℝ} (hy₀ : y₀ ∈ U)
    (hpt : ∀ y ∈ U, 0 < robinSDR f y) :
    (∀ y ∈ U, 0 < greenRobinSDR α x₀ y * robinSDR f y ∧
        greenRobinSDR α x₀ y * robinSDR f y ≤ greenRobin α 0 y * robinSDR f y) ∧
      ((∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y) ↔
        (∃ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y)) ∧
      ((∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y) ↔
        x₀ = 0) := by
  have hall_iff : (∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y)
      ↔ x₀ = 0 := ⟨fun hall ↦ (exists_greenRobinSDR_eq_zero_iff hα hx₀).mp
        ⟨y₀, hU_sub hy₀, mul_right_cancel₀ (hpt y₀ hy₀).ne' (hall y₀ hy₀)⟩,
      fun h0 y hy ↦ by rw [h0, greenRobinSDR_zero_left hα (hU_sub hy)]⟩
  have hex_iff : (∃ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y)
      ↔ x₀ = 0 := ⟨fun ⟨y, hy, heq⟩ ↦ (exists_greenRobinSDR_eq_zero_iff hα hx₀).mp
        ⟨y, hU_sub hy, mul_right_cancel₀ (hpt y hy).ne' heq⟩,
      fun h0 ↦ ⟨y₀, hy₀, by rw [h0, greenRobinSDR_zero_left hα (hU_sub hy₀)]⟩⟩
  exact ⟨fun y hy ↦ ⟨mul_pos (greenRobinSDR_pos hα hx₀ (hU_sub hy)) (hpt y hy),
    mul_le_mul_of_nonneg_right (greenRobinSDR_le_zero hα hx₀ (hU_sub hy)) (hpt y hy).le⟩,
    by rw [hall_iff, hex_iff], hall_iff⟩

theorem greenRobinSDR_mul_robinSDR_le {α x₀ : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Icc (-π) π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hf_ne : ¬ f =ᵐ[volume.restrict (Icc (-π) π)] 0) :
    let U := Ioo (-(supportMeasure f / 2)) (supportMeasure f / 2) \ {0}
    (∀ y ∈ U, 0 < greenRobinSDR α x₀ y * robinSDR f y ∧
        greenRobinSDR α x₀ y * robinSDR f y ≤ greenRobin α 0 y * robinSDR f y) ∧
      ((∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y) ↔
        (∃ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y)) ∧
      ((∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y) ↔
        x₀ = 0) := by
  have hlam := supportMeasure_mem_Ioc hf_ne
  exact greenRobinSDR_mul_comparison_of_pos hα hx₀
    (fun y hy ↦ ⟨by linarith [hy.1.1, hlam.2], by linarith [hy.1.2, hlam.2]⟩)
    (y₀ := supportMeasure f / 4) ⟨⟨by linarith [hlam.1], by linarith [hlam.1]⟩,
      fun h0 ↦ by rw [mem_singleton_iff] at h0; linarith [hlam.1]⟩
    fun y hy ↦ robinSDR_pos_of_mem_Ioo_supportMeasure hf hf_nn hf_ne hy.1 hy.2

/-- Full-interval product comparison on `(-λ_f / 2, λ_f / 2)` when `essSup` is finite. -/
theorem greenRobinSDR_mul_robinSDR_le_of_essSup_ne_top {α x₀ : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Icc (-π) π) (hf : IntegrableOn f (Icc (-π) π) volume)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Icc (-π) π)] f)
    (hf_ne : ¬ f =ᵐ[volume.restrict (Icc (-π) π)] 0)
    (hbdd : essSup (fun z ↦ ENNReal.ofReal (f z)) (volume.restrict (Icc (-π) π)) ≠ ⊤) :
    let U := Ioo (-(supportMeasure f / 2)) (supportMeasure f / 2)
    (∀ y ∈ U, 0 < greenRobinSDR α x₀ y * robinSDR f y ∧
        greenRobinSDR α x₀ y * robinSDR f y ≤ greenRobin α 0 y * robinSDR f y) ∧
      ((∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y) ↔
        (∃ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y)) ∧
      ((∀ y ∈ U, greenRobinSDR α x₀ y * robinSDR f y = greenRobin α 0 y * robinSDR f y) ↔
        x₀ = 0) := by
  have hlam := supportMeasure_mem_Ioc hf_ne
  exact greenRobinSDR_mul_comparison_of_pos hα hx₀
    (fun y hy ↦ ⟨by linarith [hy.1, hlam.2], by linarith [hy.2, hlam.2]⟩)
    (y₀ := 0) ⟨by linarith [hlam.1], by linarith [hlam.1]⟩
    fun y hy ↦ robinSDR_pos_of_mem_Ioo_supportMeasure_of_essSup_ne_top hf hf_nn hf_ne hbdd hy

/-- Counterexample `f(y) = |y|^{-1/2}`, `α = 1`, `x₀ = π` witnessing that when `f ∈ L¹[-π, π]` is
unbounded near `0`, `f#(0) = +∞` and both extended-real products equal `+∞` at `y = 0` despite
`x₀ ≠ 0`. -/
theorem erratum1_greensdr_unbounded_at_zero :
    let f : ℝ → ℝ := fun y ↦ |y| ^ (-(1 / 2 : ℝ))
    (0 : ℝ) < 1 ∧ π ∈ Icc (-π) π ∧ π ≠ 0 ∧ (∀ y, 0 ≤ f y) ∧ IntegrableOn f (Icc (-π) π) volume ∧
      ¬ f =ᵐ[volume.restrict (Icc (-π) π)] 0 ∧
      (0 : ℝ) ∈ Ioo (-(supportMeasure f / 2)) (supportMeasure f / 2) ∧
      (greenRobinSDR 1 π 0 : EReal) * symmRearrOn (Icc (-π) π) (fun z ↦ (f z : EReal)) 0 = ⊤ ∧
      (greenRobin 1 0 0 : EReal) * symmRearrOn (Icc (-π) π) (fun z ↦ (f z : EReal)) 0 = ⊤ := by
  let f : ℝ → ℝ := fun y ↦ |y| ^ (-(1 / 2 : ℝ)); have hpi := Real.pi_pos
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ Real.rpow_nonneg (abs_nonneg y) _
  have hrpow := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
    (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hf_int_pos : IntegrableOn f (Icc 0 π) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hpi.le).mp hrpow).congr_fun
      (fun y hy ↦ by dsimp [f]; rw [abs_of_nonneg hy.1]) measurableSet_Icc
  have hf_int_neg : IntegrableOn f (Icc (-π) 0) volume :=
    ((((measurePreserving_reflectAt 0).integrable_comp_emb (measurableEmbedding_reflectAt 0)).2
      (hf_int_pos.integrable_indicator measurableSet_Icc)).integrableOn).congr_fun
      (fun y hy ↦ by
        have hny : -y ∈ Icc 0 π := ⟨neg_nonneg.mpr hy.2, neg_le.mp hy.1⟩
        simp [f, reflectAt_apply, indicator_of_mem hny]) measurableSet_Icc
  have hf_int : IntegrableOn f (Icc (-π) π) volume :=
    (Icc_union_Icc_eq_Icc (by linarith : -π ≤ 0) hpi.le) ▸ (hf_int_neg.union hf_int_pos)
  have hf_ne : ¬ f =ᵐ[volume.restrict (Icc (-π) π)] 0 := fun h0 ↦ by
    have hsub : Ioo 0 π ⊆ {y | f y ≠ 0} ∩ Icc (-π) π := fun y hy ↦
      ⟨(Real.rpow_pos_of_pos (abs_pos.mpr hy.1.ne') _).ne', ⟨by linarith [hy.1], hy.2.le⟩⟩
    have hnull : volume (Ioo 0 π) = 0 := measure_mono_null hsub
      (by rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc] at h0)
    exact (by simp [Real.volume_Ioo, hpi] : 0 < volume (Ioo 0 π)).ne' hnull
  have hlam := supportMeasure_mem_Ioc hf_ne
  have htop : symmRearrOn (Icc (-π) π) (fun z ↦ (f z : EReal)) 0 = ⊤ := by
    rw [symmRearrOn_apply, abs_zero, mul_zero, decrRearrOn_zero, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_; cases u with
    | bot => exact bot_le
    | top => exact absurd hu (lt_irrefl _)
    | coe s =>
      let M := max s 1; let δ := min π (M ^ (-2 : ℝ))
      have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hδ : 0 < δ := lt_min hpi (Real.rpow_pos_of_pos hM _)
      have hsub : Ioo 0 δ ⊆ {z ∈ Icc (-π) π | (s : EReal) < (f z : EReal)} := fun z hz ↦
        ⟨⟨by linarith [hz.1], hz.2.le.trans (min_le_left _ _)⟩, EReal.coe_lt_coe_iff.mpr <|
          (le_max_left s 1).trans_lt <| by
          have hstep := Real.rpow_lt_rpow_of_neg hz.1 (hz.2.trans_le (min_le_right _ _))
            (by norm_num : -(1 / 2 : ℝ) < 0)
          dsimp [f]; rw [abs_of_pos hz.1]
          rwa [← Real.rpow_mul hM.le, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by norm_num,
            Real.rpow_one] at hstep⟩
      have hpos :=
        (by simp [Real.volume_Ioo, hδ] : 0 < volume (Ioo 0 δ)).trans_le (measure_mono hsub)
      have hlt_s : (s : EReal) < decrRearrOn (Icc (-π) π) (fun z ↦ (f z : EReal)) 0 :=
        (coe_lt_decrRearrOn_iff measurableSet_Icc ((EReal.continuous_coe_iff.mpr
          continuous_id).measurable.comp_aemeasurable hf_int.aemeasurable) le_rfl (by
          rw [ENNReal.ofReal_zero, volume_Icc_pi]; exact ENNReal.ofReal_pos.mpr (by positivity))
          s).mpr (by rwa [ENNReal.ofReal_zero])
      rw [decrRearrOn_zero] at hlt_s; exact hlt_s.le
  have hG1 := greenRobinSDR_pos zero_lt_one ⟨by linarith, le_rfl⟩ ⟨by linarith, hpi.le⟩
  have hG0 := greenRobin_pos zero_lt_one ⟨by linarith, hpi.le⟩ ⟨by linarith, hpi.le⟩
  exact ⟨zero_lt_one, ⟨by linarith, le_rfl⟩, hpi.ne', hf_nn, hf_int, hf_ne,
    ⟨by linarith [hlam.1], by linarith [hlam.1]⟩,
    by rw [htop, EReal.coe_mul_top_of_pos hG1], by rw [htop, EReal.coe_mul_top_of_pos hG0]⟩

/-! ### Polarization on `[-π, π]`, strict kernel dominance, and Green's fixed points -/

/-- Origin-directed two-point polarization on `[-π, π]` via `polarizeZero`. -/
def robinPolarize (b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := polarizeZero b ((Icc (-π) π).indicator f)

theorem robinPolarize_def : robinPolarize = fun b f ↦ polarizeZero b ((Icc (-π) π).indicator f)
    := by rfl

@[simp, grind =] theorem robinPolarize_apply (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : robinPolarize b f x =
    polarizeZero b ((Icc (-π) π).indicator f) x := by rfl

theorem robinPolarize_eq_zero_of_notMem {b x : ℝ} (hb : b ∈ Icc (-π) π) {f : ℝ → ℝ} (hf : ∀ y, 0
    ≤ f y) (hx : x ∉ Icc (-π) π) : robinPolarize b f x = 0 :=
    polarizeZero_indicator_Icc_eq_zero_of_notMem hb hf hx

theorem robinPolarize_of_pos_mem_Ico {b x : ℝ} (hb : b ∈ Ioo 0 π) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hx : x ∈ Ico (-π) (2 * b - π)) : robinPolarize b f x = f x :=
    polarizeZero_indicator_Icc_of_pos_mem_Ico hb hf hx

theorem robinPolarize_of_pos_mem_Icc_left {b x : ℝ} (hb : b ∈ Ioo 0 π) {f : ℝ → ℝ} (hx : x ∈ Icc
    (2 * b - π) b) : robinPolarize b f x = max (f x) (f (2 * b - x)) :=
    polarizeZero_indicator_Icc_of_pos_mem_Icc_left hb hx

theorem robinPolarize_of_pos_mem_Icc_right {b x : ℝ} (hb : b ∈ Ioo 0 π) {f : ℝ → ℝ} (hx : x ∈ Icc
    b π) : robinPolarize b f x = min (f x) (f (2 * b - x)) :=
    polarizeZero_indicator_Icc_of_pos_mem_Icc_right hb hx

theorem robinPolarize_of_neg_mem_Icc_left {b x : ℝ} (hb : b ∈ Ioo (-π) 0) {f : ℝ → ℝ} (hx : x ∈
    Icc (-π) b) : robinPolarize b f x = min (f x) (f (2 * b - x)) :=
    polarizeZero_indicator_Icc_of_neg_mem_Icc_left hb hx

theorem robinPolarize_of_neg_mem_Icc_right {b x : ℝ} (hb : b ∈ Ioo (-π) 0) {f : ℝ → ℝ} (hx : x ∈
    Icc b (2 * b + π)) : robinPolarize b f x = max (f x) (f (2 * b - x)) :=
    polarizeZero_indicator_Icc_of_neg_mem_Icc_right hb hx

theorem robinPolarize_of_neg_mem_Ioc {b x : ℝ} (hb : b ∈ Ioo (-π) 0) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f
    y) (hx : x ∈ Ioc (2 * b + π) π) : robinPolarize b f x = f x :=
    polarizeZero_indicator_Icc_of_neg_mem_Ioc hb hf hx

theorem Integrable.robinPolarize {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) (b : ℝ) :
    Integrable (Papers.arxiv_2312_12535.robinPolarize b f) volume := (hf.integrable_indicator
    measurableSet_Icc).polarizeZero b

theorem IntegrableOn.robinPolarize {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-π) π) volume) (b : ℝ)
    : IntegrableOn (Papers.arxiv_2312_12535.robinPolarize b f) (Icc (-π) π) volume :=
    (Integrable.robinPolarize hf b).integrableOn

theorem robinPolarize_congr_ae (b : ℝ) {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Icc (-π) π)] g)
    : robinPolarize b f =ᵐ[volume] robinPolarize b g := by
  refine polarizeZero_congr_ae b ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hfg] with x hx
  by_cases hx_mem : x ∈ Icc (-π) π <;> simp [hx_mem, hx]

/-- Rearrangement invariance of `robinPolarize` for a.e.-measurable functions on `[-π, π]`. -/
theorem robinSDR_robinPolarize {b : ℝ} (hb : b ∈ Icc (-π) π) {f : ℝ → ℝ} (hf : AEMeasurable f
    (volume.restrict (Icc (-π) π))) : robinSDR (robinPolarize b f) = robinSDR f := by
  have hind : (fun x ↦ ENNReal.ofReal ((Icc (-π) π).indicator
      (robinPolarize b f) x)) = fun x ↦ ENNReal.ofReal (robinPolarize b f x) := by
    ext x; by_cases hx : x ∈ Icc (-π) π
    · simp [hx]
    · simp only [indicator_of_notMem hx, ENNReal.ofReal_zero]
      rw [robinPolarize_apply, MeasureTheory.ENNReal.ofReal_polarizeZero, ofReal_indicator_Icc,
        polarizeZero_indicator_Icc_eq_zero_of_notMem hb (fun _ ↦ zero_le) hx]
  ext y; rw [robinSDR_apply, realSchwarzRearr_apply, hind,
    ← realSchwarzRearr_apply, robinPolarize_def,
    realSchwarzRearr_polarizeZero b
      ((aemeasurable_indicator_iff measurableSet_Icc).mpr hf), ← robinSDR_apply]

/-- Strict reflection dominance `G(x, 2b - y) < G(x, y)` for `b ∈ (0, π)`, `x ∈ [-π, b]`, `y ∈
[2b - π, b)`. -/
theorem greenRobin_gt_reflect_of_pos {α b x y : ℝ} (hα : 0 < α) (hb : b ∈ Ioo 0 π) (hx : x ∈ Icc
    (-π) b) (hy : y ∈ Ico (2 * b - π) b) : greenRobin α x (2 * b - y) < greenRobin α x y := by
  have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα; let c := robinConst α
  rw [greenRobin_apply, greenRobin_apply,
    abs_of_nonpos (by linarith [hx.2, hy.2] : x - (2 * b - y) ≤ 0)]
  rcases le_or_gt x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h1 : 0 < 1 + c * x := by dsimp only [c]; nlinarith [hx.1]
    linarith [mul_pos (sub_pos.mpr hy.2) h1, show (-(1 / 2) * c * x * y - (1 / 2) * -(x - y) +
      1 / (2 * c)) - (-(1 / 2) * c * x * (2 * b - y) - (1 / 2) * -(x - (2 * b - y)) +
      1 / (2 * c)) = (b - y) * (1 + c * x) by ring]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx.le)]
    have h2 : 0 < 1 + c * y := by dsimp only [c]; nlinarith [hy.1, hb.1]
    linarith [mul_nonneg (sub_nonneg.mpr hx.2) h2.le, mul_pos (sub_pos.mpr hyx) (mul_pos hc hb.1),
      show (-(1 / 2) * c * x * y - (1 / 2) * (x - y) + 1 / (2 * c)) -
        (-(1 / 2) * c * x * (2 * b - y) - (1 / 2) * -(x - (2 * b - y)) + 1 / (2 * c)) =
        (b - x) * (1 + c * y) + (x - y) * (c * b) by ring]

/-- Strict reflection dominance `G(x, 2b - y) < G(x, y)` for `b ∈ (-π, 0)`, `x ∈ [b, π]`, `y ∈
(b, 2b + π]`. -/
theorem greenRobin_gt_reflect_of_neg {α b x y : ℝ} (hα : 0 < α) (hb : b ∈ Ioo (-π) 0) (hx : x ∈
    Icc b π) (hy : y ∈ Ioc b (2 * b + π)) : greenRobin α x (2 * b - y) < greenRobin α x y := by
  have h := greenRobin_gt_reflect_of_pos hα (b := -b) (x := -x) (y := -y)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rwa [show 2 * -b - -y = -(2 * b - y) by ring, greenRobin_neg_neg, greenRobin_neg_neg] at h

/-- `G(0, ·)` supported on `[-π, π]` is fixed by `robinPolarize b` for every `b : ℝ`. -/
private lemma indicator_greenRobin_neg_eq (α x₀ x : ℝ) :
    (Icc (-π) π).indicator (greenRobin α (-x₀)) (-x) =
      (Icc (-π) π).indicator (greenRobin α x₀) x := by
  by_cases hx : x ∈ Icc (-π) π
  · have hnx : -x ∈ Icc (-π) π := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [indicator_of_mem hnx, indicator_of_mem hx, greenRobin_neg_neg]
  · rw [indicator_of_notMem (fun hm ↦ hx ⟨by linarith [hm.2], by linarith [hm.1]⟩),
      indicator_of_notMem hx]

theorem robinPolarize_greenRobin_zero {α : ℝ} (hα : 0 < α) (b : ℝ) : robinPolarize b (greenRobin
    α 0) = (Icc (-π) π).indicator (greenRobin α 0) := by
  refine polarizeZero_eq_self_of_even_antitoneOn (fun x ↦ ?_) (fun x hx y hy hxy ↦ ?_) b
  · simpa only [neg_zero] using indicator_greenRobin_neg_eq α 0 x
  · have hx0 : 0 ≤ x := mem_Ici.mp hx; have hy0 : 0 ≤ y := mem_Ici.mp hy
    by_cases hym : y ∈ Icc (-π) π
    · have hxm : x ∈ Icc (-π) π := ⟨by linarith [Real.pi_pos], hxy.trans hym.2⟩
      rw [indicator_of_mem hxm, indicator_of_mem hym, greenRobin_apply, greenRobin_apply]
      simp [abs_of_nonneg hx0, abs_of_nonneg hy0]; linarith
    · rw [indicator_of_notMem hym]; exact indicator_nonneg
        (fun z hz ↦ (greenRobin_pos hα ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ hz).le) x

private lemma greenRobin_polarize_fixed_of_pos {α x₀ h : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ioc 0 π) (hh
    : h ∈ Iio 0 ∪ Ici x₀) : robinPolarize h (greenRobin α x₀) = (Icc (-π) π).indicator
    (greenRobin α x₀) := by
  have hpi := Real.pi_pos; let S := Icc (-π) π; let g := S.indicator (greenRobin α x₀)
  have hg_nn (y) : 0 ≤ g y :=
    indicator_nonneg (fun z hz ↦ (greenRobin_pos hα ⟨by linarith [hx₀.1, hpi], hx₀.2⟩ hz).le) y
  ext y; rw [robinPolarize_apply]; rcases hh with hh_neg | hh_ge
  · rw [mem_Iio] at hh_neg; rw [polarizeZero_of_neg hh_neg]; rcases le_or_gt h y with hhy | hyh
    · rw [polarizeRight_of_ge g hhy, max_eq_left_iff]; by_cases href : reflectAt h y ∈ S
      · rw [reflectAt_apply] at href ⊢; rcases eq_or_lt_of_le hhy with rfl | hlt
        · rw [show 2 * h - h = h by ring]
        · have hy_mem : y ∈ S := ⟨by linarith [href.1, hlt], by linarith [href.1, hh_neg]⟩
          dsimp only [g]; rw [indicator_of_mem href, indicator_of_mem hy_mem]
          exact (greenRobin_gt_reflect_of_neg hα ⟨by linarith [href.1, hlt], hh_neg⟩
            ⟨by linarith [hh_neg, hx₀.1], hx₀.2⟩ ⟨hlt, by linarith [href.1]⟩).le
      · dsimp only [g]; rw [indicator_of_notMem href]; exact hg_nn y
    · rw [polarizeRight_of_lt g hyh, min_eq_left_iff]; by_cases hym : y ∈ S
      · have href_mem : reflectAt h y ∈ S := by
          rw [reflectAt_apply]; exact ⟨by linarith [hym.1, hyh], by linarith [hym.1, hh_neg]⟩
        rw [reflectAt_apply] at href_mem ⊢; dsimp only [g]
        rw [indicator_of_mem hym, indicator_of_mem href_mem]
        have hlt := greenRobin_gt_reflect_of_neg hα ⟨lt_of_le_of_lt hym.1 hyh, hh_neg⟩
          ⟨by linarith [hh_neg, hx₀.1], hx₀.2⟩ (y := 2 * h - y) ⟨by linarith, by linarith [hym.1]⟩
        rw [show 2 * h - (2 * h - y) = y by ring] at hlt; exact hlt.le
      · dsimp only [g]; rw [indicator_of_notMem hym]; exact hg_nn _
  · rw [mem_Ici] at hh_ge; have hh_pos : 0 < h := hx₀.1.trans_le hh_ge
    rw [polarizeZero_of_pos hh_pos]; rcases le_or_gt y h with hyh | hhy
    · rw [polarizeLeft_of_le g hyh, max_eq_left_iff]; by_cases href : reflectAt h y ∈ S
      · rw [reflectAt_apply] at href ⊢; rcases eq_or_lt_of_le hyh with rfl | hlt
        · rw [show 2 * y - y = y by ring]
        · have hh_lt : h < π := lt_of_lt_of_le (by linarith [hlt]) href.2
          dsimp only [g]; rw [indicator_of_mem href,
            indicator_of_mem (⟨by linarith [href.2, hh_pos], hyh.trans hh_lt.le⟩ : y ∈ S)]
          exact (greenRobin_gt_reflect_of_pos hα ⟨hh_pos, hh_lt⟩
            ⟨by linarith [hx₀.1, hpi], hh_ge⟩ ⟨by linarith [href.2], hlt⟩).le
      · dsimp only [g]; rw [indicator_of_notMem href]; exact hg_nn y
    · rw [polarizeLeft_of_gt g hhy, min_eq_left_iff]; by_cases hym : y ∈ S
      · have hh_lt : h < π := hhy.trans_le hym.2; have href_mem : reflectAt h y ∈ S :=
          by rw [reflectAt_apply]; exact ⟨by linarith [hym.2, hh_pos], by linarith [hhy, hh_lt]⟩
        rw [reflectAt_apply] at href_mem ⊢
        dsimp only [g]; rw [indicator_of_mem hym, indicator_of_mem href_mem]
        have hlt := greenRobin_gt_reflect_of_pos hα ⟨hh_pos, hh_lt⟩
          ⟨by linarith [hx₀.1, hpi], hh_ge⟩ (y := 2 * h - y) ⟨by linarith [hym.2], by linarith⟩
        rw [show 2 * h - (2 * h - y) = y by ring] at hlt; exact hlt.le
      · dsimp only [g]; rw [indicator_of_notMem hym]; exact hg_nn _

private lemma greenRobin_polarize_not_ae_of_pos_between {α x₀ h : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ioc
    0 π) (hh : h ∈ Ioo 0 x₀) : ¬ robinPolarize h (greenRobin α x₀) =ᵐ[volume] (Icc (-π)
    π).indicator (greenRobin α x₀) := by
  intro hae; let δ := min (x₀ - h) h; have hδ : 0 < δ := lt_min (sub_pos.mpr hh.2) hh.1
  have hsub : Ioo h (h + δ) ⊆ {y | robinPolarize h (greenRobin α x₀) y ≠
      (Icc (-π) π).indicator (greenRobin α x₀) y} := by
    intro y hy
    have hy_le_x0 : y < x₀ := hy.2.trans_le (by dsimp only [δ]; linarith [min_le_left (x₀ - h) h])
    have hy_mem : y ∈ Icc h π := ⟨hy.1.le, hy_le_x0.le.trans hx₀.2⟩
    have hy_S : y ∈ Icc (-π) π := ⟨by linarith [hh.1, hy.1, Real.pi_pos], hy_mem.2⟩
    have hlt_G : greenRobin α x₀ (2 * h - y) < greenRobin α x₀ y := by
      have hc := robinConst_pos hα; have hcpi := robinConst_mul_pi_lt_one hα
      rw [greenRobin_of_le (by linarith [hy.1, hy_le_x0]), greenRobin_of_le hy_le_x0.le]
      nlinarith [hy.1, show 0 < 1 - robinConst α * x₀ by nlinarith [hx₀.2]]
    rw [mem_ofPred_eq, robinPolarize_of_pos_mem_Icc_right ⟨hh.1, hh.2.trans_le hx₀.2⟩ hy_mem,
      indicator_of_mem hy_S, min_eq_right hlt_G.le]; exact hlt_G.ne
  exact (by simp [Real.volume_Ioo, hδ] : 0 < volume (Ioo h (h + δ))).ne'
    (measure_mono_null hsub (ae_iff.mp hae))

/-- Fixed-point characterization of `robinPolarize h (greenRobin α x₀)` for `x₀ ∈ (0, π]` (both
pointwise and a.e.). -/
theorem greenRobin_polarize_ae_eq_iff_of_pos {α x₀ h : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ioc 0 π) (hh0
    : h ≠ 0) : robinPolarize h (greenRobin α x₀) =ᵐ[volume] (Icc (-π) π).indicator (greenRobin α
    x₀) ↔ h ∈ Iio 0 ∪ Ici x₀ := by
  refine ⟨fun hae ↦ ?_, fun hm ↦ (greenRobin_polarize_fixed_of_pos hα hx₀ hm).eventuallyEq⟩
  rcases lt_or_gt_of_ne hh0 with hlt | hgt
  · exact Or.inl hlt
  · by_contra hnot; simp only [mem_union, mem_Iio, mem_Ici, not_or, not_lt, not_le] at hnot
    exact greenRobin_polarize_not_ae_of_pos_between hα hx₀ ⟨hgt, hnot.2⟩ hae

theorem greenRobin_polarize_eq_iff_of_pos {α x₀ h : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ioc 0 π) (hh0 : h
    ≠ 0) : robinPolarize h (greenRobin α x₀) = (Icc (-π) π).indicator (greenRobin α x₀) ↔ h ∈ Iio
    0 ∪ Ici x₀ :=
  ⟨fun heq ↦ (greenRobin_polarize_ae_eq_iff_of_pos hα hx₀ hh0).mp heq.eventuallyEq,
    greenRobin_polarize_fixed_of_pos hα hx₀⟩

private lemma robinPolarize_greenRobin_neg_symm (α x₀ h x : ℝ) : robinPolarize (-h) (greenRobin α
    (-x₀)) (-x) = robinPolarize h (greenRobin α x₀) x := by
  have hind : (Icc (-π) π).indicator (greenRobin α (-x₀)) =
      fun y ↦ (Icc (-π) π).indicator (greenRobin α x₀) (-y) :=
    funext fun y ↦ by simpa only [neg_neg] using indicator_greenRobin_neg_eq α x₀ (-y)
  rw [robinPolarize_apply, robinPolarize_apply, hind, polarizeZero_neg]

/-- Fixed-point characterization of `robinPolarize h (greenRobin α x₀)` for `x₀ ∈ [-π, 0)` (both
pointwise and a.e.). -/
theorem greenRobin_polarize_ae_eq_iff_of_neg {α x₀ h : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ico (-π) 0)
    (hh0 : h ≠ 0) : robinPolarize h (greenRobin α x₀) =ᵐ[volume] (Icc (-π) π).indicator
    (greenRobin α x₀) ↔ h ∈ Iic x₀ ∪ Ioi 0 := by
  have hx₀' : -x₀ ∈ Ioc 0 π := ⟨neg_pos.mpr hx₀.2, neg_le.mp hx₀.1⟩
  have hneg_mem : (-h ∈ Iio 0 ∪ Ici (-x₀)) ↔ h ∈ Iic x₀ ∪ Ioi 0 := by
    simp only [mem_union, mem_Iio, mem_Ici, mem_Iic, mem_Ioi]; constructor <;>
      rintro (h1 | h2) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith);
        exact Or.inr (by linarith); exact Or.inl (by linarith)]
  rw [← hneg_mem, ← greenRobin_polarize_ae_eq_iff_of_pos hα hx₀' (neg_ne_zero.mpr hh0)]
  have hmp := ((by ext x; simp [reflectAt_apply] : reflectAt 0 = fun x : ℝ ↦ -x) ▸
    measurePreserving_reflectAt 0).quasiMeasurePreserving
  have hind_neg := indicator_greenRobin_neg_eq α x₀
  refine ⟨fun hae ↦ (hmp.ae_eq_comp hae).mono fun x hx ↦ ?_,
    fun hae ↦ (hmp.ae_eq_comp hae).mono fun x hx ↦ ?_⟩
  · simp only [Function.comp_apply] at hx
    rw [← neg_neg x, robinPolarize_greenRobin_neg_symm, hind_neg]; exact hx
  · simp only [Function.comp_apply] at hx; rwa [robinPolarize_greenRobin_neg_symm, hind_neg] at hx

theorem greenRobin_polarize_eq_iff_of_neg {α x₀ h : ℝ} (hα : 0 < α) (hx₀ : x₀ ∈ Ico (-π) 0) (hh0
    : h ≠ 0) : robinPolarize h (greenRobin α x₀) = (Icc (-π) π).indicator (greenRobin α x₀) ↔ h ∈
    Iic x₀ ∪ Ioi 0 := by
  refine ⟨fun heq ↦ (greenRobin_polarize_ae_eq_iff_of_neg hα hx₀ hh0).mp heq.eventuallyEq,
    fun hm ↦ ?_⟩
  have hx₀' : -x₀ ∈ Ioc 0 π := ⟨neg_pos.mpr hx₀.2, neg_le.mp hx₀.1⟩
  have hneg_m : -h ∈ Iio 0 ∪ Ici (-x₀) := hm.elim
    (fun h1 ↦ Or.inr (mem_Ici.mpr (by linarith [mem_Iic.mp h1])))
    (fun h2 ↦ Or.inl (mem_Iio.mpr (by linarith [mem_Ioi.mp h2])))
  have hfix := greenRobin_polarize_fixed_of_pos hα hx₀' hneg_m; ext x
  have hx := congr_fun hfix (-x)
  rwa [robinPolarize_greenRobin_neg_symm, indicator_greenRobin_neg_eq] at hx

end Papers.arxiv_2312_12535

end
