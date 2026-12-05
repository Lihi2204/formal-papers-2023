module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.MovingAverageTail.Asymptotics
public import PaperLib.Probability.ExtremeValue.MovingAverageTail.Basic
public import PaperLib.Probability.ExtremeValue.MultivariateRegularVariation.LinearTransform
public import Papers.arxiv_2301_10113.ModelAssumptions
public import Papers.arxiv_2301_10113.SpectralLimit

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Moving Average Example and Extremal Functional (Example 1 and Section 7)

Formalizes Example 1, Example 1 Continued (repaired extremal index),
Lemma 6, and the Section 7 spectral-measure and extremal-functional lemma of
Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*
(`arXiv:2301.10113v1`).
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory
  ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Moving Average Field, Truncated Approximations, Weights, and `2t`-Dependence -/

section MovingAverageDefs
variable {Ω : Type*} {d : ℕ}
section Defs
variable (ψ : (Fin d → ℤ) → ℝ)
/-- Infinite moving average field `Z_v = ∑' u, ψ u * ξ (v - u)` on `ℤ^d` (Eq. (6)). -/
def movingAverageField (ξ : (Fin d → ℤ) → Ω → ℝ) (v : Fin d → ℤ) (ω : Ω) : ℝ :=
  ∑' u : Fin d → ℤ, ψ u * ξ (v - u) ω
@[simp] lemma movingAverageField_apply (ξ : (Fin d → ℤ) → Ω → ℝ) (v : Fin d → ℤ) (ω : Ω) :
    movingAverageField ψ ξ v ω = ∑' u : Fin d → ℤ, ψ u * ξ (v - u) ω := by rfl
lemma movingAverageField_def (ξ : (Fin d → ℤ) → Ω → ℝ) (v : Fin d → ℤ) (ω : Ω) :
    movingAverageField ψ ξ v ω = ∑' u : Fin d → ℤ, ψ u * ξ (v - u) ω := by rfl
/-- Finite-range truncated moving average `Z_v^t = ∑_{u ∈ B_0^{(t)}} ψ u * ξ (v - u)`. -/
def movingAverageApprox (ξ : (Fin d → ℤ) → Ω → ℝ) (t : ℕ) (v : Fin d → ℤ) (ω : Ω) : ℝ :=
  ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, ψ u * ξ (v - u) ω
@[simp] lemma movingAverageApprox_apply (ξ : (Fin d → ℤ) → Ω → ℝ) (t : ℕ) (v : Fin d → ℤ) (ω : Ω) :
    movingAverageApprox ψ ξ t v ω =
      ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, ψ u * ξ (v - u) ω := by rfl
lemma movingAverageApprox_def (ξ : (Fin d → ℤ) → Ω → ℝ) (t : ℕ) (v : Fin d → ℤ) (ω : Ω) :
    movingAverageApprox ψ ξ t v ω =
      ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, ψ u * ξ (v - u) ω := by rfl
/-- Truncated moving-average weight `ψ_u · 1_{u ∈ B_0^{(t)}}`. -/
def maTruncWeight (t : ℕ) (u : Fin d → ℤ) : ℝ :=
  if u ∈ latticeCube (0 : Fin d → ℤ) t then ψ u else 0
lemma maTruncWeight_def (t : ℕ) (u : Fin d → ℤ) :
    maTruncWeight ψ t u = if u ∈ latticeCube (0 : Fin d → ℤ) t then ψ u else 0 := by rfl
/-- Total `ℓ^α` weight `‖ψ‖_α^α = ∑' u, |ψ u| ^ α` (Eq. `eq:normpsi`). -/
def psiAlphaNorm (α : ℝ) : ℝ := ∑' u : Fin d → ℤ, |ψ u| ^ α
lemma psiAlphaNorm_def (α : ℝ) : psiAlphaNorm ψ α = ∑' u : Fin d → ℤ, |ψ u| ^ α := by rfl
lemma psiAlphaNorm_nonneg (α : ℝ) : 0 ≤ psiAlphaNorm ψ α :=
  tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
/-- Right-tail weight `∑' u, (p_ξ (ψ_u)_+^α + (1 - p_ξ) (ψ_u)_-^α)`. -/
def psiRightWeight (α p_ξ : ℝ) : ℝ :=
  ∑' u : Fin d → ℤ, (p_ξ * (max (ψ u) 0) ^ α + (1 - p_ξ) * (max (-ψ u) 0) ^ α)
lemma psiRightWeight_def (α p_ξ : ℝ) : psiRightWeight ψ α p_ξ =
    ∑' u : Fin d → ℤ, (p_ξ * (max (ψ u) 0) ^ α + (1 - p_ξ) * (max (-ψ u) 0) ^ α) := by rfl
/-- Left-tail weight `∑' u, ((1 - p_ξ) (ψ_u)_+^α + p_ξ (ψ_u)_-^α)`. -/
def psiLeftWeight (α p_ξ : ℝ) : ℝ :=
  ∑' u : Fin d → ℤ, ((1 - p_ξ) * (max (ψ u) 0) ^ α + p_ξ * (max (-ψ u) 0) ^ α)
lemma psiLeftWeight_def (α p_ξ : ℝ) : psiLeftWeight ψ α p_ξ =
    ∑' u : Fin d → ℤ, ((1 - p_ξ) * (max (ψ u) 0) ^ α + p_ξ * (max (-ψ u) 0) ^ α) := by rfl
lemma psiLeftWeight_nonneg (α : ℝ) {p_ξ : ℝ} (hp : p_ξ ∈ Set.Icc 0 1) :
    0 ≤ psiLeftWeight ψ α p_ξ := tsum_nonneg fun _ ↦ add_nonneg
  (mul_nonneg (sub_nonneg.mpr hp.2) (Real.rpow_nonneg (le_max_right _ _) α))
  (mul_nonneg hp.1 (Real.rpow_nonneg (le_max_right _ _) α))
/-- Truncated right-tail weight on `B_0^{(t)}`. -/
def psiRightWeightTrunc (α p_ξ : ℝ) (t : ℕ) : ℝ :=
  ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, (p_ξ * (max (ψ u) 0) ^ α + (1 - p_ξ) * (max (-ψ u) 0) ^ α)
lemma psiRightWeightTrunc_def (α p_ξ : ℝ) (t : ℕ) : psiRightWeightTrunc ψ α p_ξ t =
    ∑ u ∈ latticeCube (0 : Fin d → ℤ) t,
      (p_ξ * (max (ψ u) 0) ^ α + (1 - p_ξ) * (max (-ψ u) 0) ^ α) := by rfl
/-- Truncated left-tail weight on `B_0^{(t)}`. -/
def psiLeftWeightTrunc (α p_ξ : ℝ) (t : ℕ) : ℝ :=
  ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, ((1 - p_ξ) * (max (ψ u) 0) ^ α + p_ξ * (max (-ψ u) 0) ^ α)
lemma psiLeftWeightTrunc_def (α p_ξ : ℝ) (t : ℕ) : psiLeftWeightTrunc ψ α p_ξ t =
    ∑ u ∈ latticeCube (0 : Fin d → ℤ) t,
      ((1 - p_ξ) * (max (ψ u) 0) ^ α + p_ξ * (max (-ψ u) 0) ^ α) := by rfl
/-- Tail-balance parameter `p = psiRightWeight ψ α p_ξ / psiAlphaNorm ψ α` of Lemma 6. -/
def maTailBalance (α p_ξ : ℝ) : ℝ := psiRightWeight ψ α p_ξ / psiAlphaNorm ψ α
lemma maTailBalance_def (α p_ξ : ℝ) :
    maTailBalance ψ α p_ξ = psiRightWeight ψ α p_ξ / psiAlphaNorm ψ α := by rfl
/-- Right-tail truncation ratio `C_t^+` for shifted approximating index `t + t₀`. -/
def maCplus (α p_ξ : ℝ) (t₀ t : ℕ) : ℝ :=
  psiRightWeightTrunc ψ α p_ξ (t + t₀) / psiRightWeight ψ α p_ξ
lemma maCplus_def (α p_ξ : ℝ) (t₀ t : ℕ) : maCplus ψ α p_ξ t₀ t =
    psiRightWeightTrunc ψ α p_ξ (t + t₀) / psiRightWeight ψ α p_ξ := by rfl
/-- Left-tail truncation ratio `C_t^-` for shifted index `t + t₀` (`1` when `p = 1`). -/
def maCminus (α p_ξ : ℝ) (t₀ t : ℕ) : ℝ :=
  if psiLeftWeight ψ α p_ξ = 0 then 1
  else psiLeftWeightTrunc ψ α p_ξ (t + t₀) / psiLeftWeight ψ α p_ξ
lemma maCminus_def (α p_ξ : ℝ) (t₀ t : ℕ) : maCminus ψ α p_ξ t₀ t =
    if psiLeftWeight ψ α p_ξ = 0 then 1
    else psiLeftWeightTrunc ψ α p_ξ (t + t₀) / psiLeftWeight ψ α p_ξ := by rfl
end Defs

private lemma meas_eval (u : Fin d → ℤ) : Measurable (fun x : (Fin d → ℤ) → ℝ ↦ x u) :=
  measurable_pi_apply u
private lemma neg_mem_latticeCube_add {t m : ℕ} {u : Fin d → ℤ}
    (hu : u ∈ latticeCube (0 : Fin d → ℤ) t) : -u ∈ latticeCube (0 : Fin d → ℤ) (t + m) :=
  mem_latticeCube_iff.mpr fun l ↦ by
    have := mem_latticeCube_iff.mp hu l; simp only [Pi.zero_apply, sub_zero, Pi.neg_apply,
      abs_neg] at this ⊢; omega
private lemma ennreal_tsum_ofReal_lt_top_iff {ι : Type*} {f : ι → ℝ} (hf : ∀ u, 0 ≤ f u) :
    (∑' u, ENNReal.ofReal (f u)) < ⊤ ↔ Summable f :=
  ⟨fun hlt ↦ summable_of_sum_le hf (c := (∑' u, ENNReal.ofReal (f u)).toReal) fun s ↦ by
      have h := ENNReal.toReal_mono hlt.ne (sum_le_tsum s)
      rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
        Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (hf _)] at h,
    fun hs ↦ by rw [← ENNReal.ofReal_tsum_of_nonneg hf hs]; exact ENNReal.ofReal_lt_top⟩
private lemma abs_rpow_eq_pos_add_neg (x : ℝ) {α : ℝ} (hα : 0 < α) :
    |x| ^ α = (max x 0) ^ α + (max (-x) 0) ^ α := by
  rcases le_total 0 x with hx | hx <;>
    simp [abs_of_nonneg, abs_of_nonpos, hx, neg_nonpos.mpr, neg_nonneg.mpr, Real.zero_rpow hα.ne']
private lemma maTruncWeight_of_mem {ψ : (Fin d → ℤ) → ℝ} {t : ℕ} {u : Fin d → ℤ}
    (hu : u ∈ latticeCube (0 : Fin d → ℤ) t) : maTruncWeight ψ t u = ψ u := by
  simp only [maTruncWeight_def, hu, ↓reduceIte]
private lemma maTruncWeight_of_notMem {ψ : (Fin d → ℤ) → ℝ} {t : ℕ} {u : Fin d → ℤ}
    (hu : u ∉ latticeCube (0 : Fin d → ℤ) t) : maTruncWeight ψ t u = 0 := by
  simp only [maTruncWeight_def, hu, ↓reduceIte]
private lemma tsum_eq_sum_latticeCube {t : ℕ} {f g : (Fin d → ℤ) → ℝ}
    (h0 : ∀ u ∉ latticeCube (0 : Fin d → ℤ) t, f u = 0)
    (h1 : ∀ u ∈ latticeCube (0 : Fin d → ℤ) t, f u = g u) :
    ∑' u, f u = ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, g u :=
  (tsum_eq_sum h0).trans (Finset.sum_congr rfl h1)

/-- Partial sums over exhausting cubes `latticeCube 0 t` converge to the `tsum`. -/
lemma tendsto_sum_latticeCube_tsum {f : (Fin d → ℤ) → ℝ} (hf : Summable f) :
    Tendsto (fun t : ℕ ↦ ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, f u) atTop (𝓝 (∑' u, f u)) :=
  hf.hasSum.comp <| tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup fun u ↦ Finset.univ.sup fun l ↦ (u l).natAbs, fun _ ht u hu ↦
      mem_latticeCube_iff.mpr fun l ↦ by
        simpa using Int.ofNat_le.mpr (le_trans (Finset.le_sup (f := fun l' ↦ (u l').natAbs)
          (Finset.mem_univ l)) ((Finset.le_sup (f := fun u' ↦ Finset.univ.sup fun l' ↦
            (u' l').natAbs) hu).trans ht))⟩

section WeightProps
variable {ψ : (Fin d → ℤ) → ℝ} {α p_ξ : ℝ}
private lemma summable_psiRightTerm (hα : 0 < α) (hp : p_ξ ∈ Set.Icc 0 1)
    (hψα : Summable (fun u ↦ |ψ u| ^ α)) :
    Summable (fun u ↦ p_ξ * (max (ψ u) 0) ^ α + (1 - p_ξ) * (max (-ψ u) 0) ^ α) :=
  hψα.of_norm_bounded fun u ↦ by
    have h1 := Real.rpow_nonneg (le_max_right (ψ u) 0) α
    have h2 := Real.rpow_nonneg (le_max_right (-ψ u) 0) α
    rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hp.1 h1) (mul_nonneg (sub_nonneg.mpr hp.2) h2)),
      abs_rpow_eq_pos_add_neg (ψ u) hα]; nlinarith [hp.1, hp.2]
private lemma summable_psiLeftTerm (hα : 0 < α) (hp : p_ξ ∈ Set.Icc 0 1)
    (hψα : Summable (fun u ↦ |ψ u| ^ α)) :
    Summable (fun u ↦ (1 - p_ξ) * (max (ψ u) 0) ^ α + p_ξ * (max (-ψ u) 0) ^ α) := by
  simpa only [sub_sub_cancel] using
    summable_psiRightTerm hα ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩ hψα
lemma psiRightWeight_add_psiLeftWeight (hα : 0 < α) (hp : p_ξ ∈ Set.Icc 0 1)
    (hψα : Summable (fun u ↦ |ψ u| ^ α)) :
    psiRightWeight ψ α p_ξ + psiLeftWeight ψ α p_ξ = psiAlphaNorm ψ α := by
  rw [psiRightWeight_def, psiLeftWeight_def, psiAlphaNorm_def,
    ← (summable_psiRightTerm hα hp hψα).tsum_add (summable_psiLeftTerm hα hp hψα)]
  congr 1; ext u; rw [abs_rpow_eq_pos_add_neg (ψ u) hα]; ring
lemma maTailBalance_mem_Ioc (hα : 0 < α) (hp : p_ξ ∈ Set.Icc 0 1)
    (hψα : Summable (fun u ↦ |ψ u| ^ α)) (hpos : 0 < psiRightWeight ψ α p_ξ) :
    maTailBalance ψ α p_ξ ∈ Set.Ioc 0 1 := by
  have hN : 0 < psiAlphaNorm ψ α := by
    linarith [psiRightWeight_add_psiLeftWeight hα hp hψα, psiLeftWeight_nonneg ψ α hp]
  exact ⟨div_pos hpos hN, (div_le_one hN).mpr (by
    linarith [psiRightWeight_add_psiLeftWeight hα hp hψα, psiLeftWeight_nonneg ψ α hp])⟩
/-- Existence of a truncation threshold `t₀` making both `psiRightWeightTrunc` and (when `p < 1`)
`psiLeftWeightTrunc` strictly positive for all `t + t₀`. -/
lemma exists_maTruncShift (hα : 0 < α) (hp : p_ξ ∈ Set.Icc 0 1)
    (hψα : Summable (fun u ↦ |ψ u| ^ α)) (hpos : 0 < psiRightWeight ψ α p_ξ) :
    ∃ t₀ : ℕ, (∀ t, 0 < psiRightWeightTrunc ψ α p_ξ (t + t₀)) ∧
      (0 < psiLeftWeight ψ α p_ξ → ∀ t, 0 < psiLeftWeightTrunc ψ α p_ξ (t + t₀)) := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((tendsto_sum_latticeCube_tsum (summable_psiRightTerm hα hp hψα)).eventually (lt_mem_nhds hpos))
  by_cases hL : 0 < psiLeftWeight ψ α p_ξ
  · obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
      ((tendsto_sum_latticeCube_tsum (summable_psiLeftTerm hα hp hψα)).eventually (lt_mem_nhds hL))
    exact ⟨max t₁ t₂, fun _ ↦ ht₁ _ (by omega), fun _ _ ↦ ht₂ _ (by omega)⟩
  · exact ⟨t₁, fun _ ↦ ht₁ _ (Nat.le_add_left _ _), fun h ↦ (hL h).elim⟩
end WeightProps

lemma measurable_movingAverageApprox [MeasurableSpace Ω] {ψ : (Fin d → ℤ) → ℝ}
    {ξ : (Fin d → ℤ) → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u)) (t : ℕ) (v : Fin d → ℤ) :
    Measurable (movingAverageApprox ψ ξ t v) :=
  Finset.measurable_sum _ fun u _ ↦ (hξ (v - u)).const_mul (ψ u)
private lemma measurable_maApproxMap (ψ : (Fin d → ℤ) → ℝ) (t : ℕ) :
    Measurable (fun (x : (Fin d → ℤ) → ℝ) v ↦ ∑ u ∈ latticeCube 0 t, ψ u * x (v - u)) :=
  measurable_pi_iff.mpr fun v ↦ Finset.measurable_sum _ fun u _ ↦ (meas_eval (v - u)).const_mul _
private lemma identDistrib_comp_aemeasurable [MeasurableSpace Ω] {P : Measure Ω}
    {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂] {X Y : Ω → E₁}
    (hXY : IdentDistrib X Y P P) {F : E₁ → E₂} (hF : AEMeasurable F (P.map Y)) :
    IdentDistrib (F ∘ X) (F ∘ Y) P P :=
  ⟨(hXY.map_eq ▸ hF).comp_aemeasurable hXY.aemeasurable_fst,
    hF.comp_aemeasurable hXY.aemeasurable_snd, by
    rw [← AEMeasurable.map_map_of_aemeasurable (hXY.map_eq ▸ hF) hXY.aemeasurable_fst,
      ← AEMeasurable.map_map_of_aemeasurable hF hXY.aemeasurable_snd, hXY.map_eq]⟩
/-- Every i.i.d. random field on `ℤ^d` is strictly stationary. -/
theorem isStationaryField_iid [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P) :
    IsStationaryField P ξ := by
  refine isStationaryField_iff.mpr ⟨fun v ↦ (hξ_meas v).aemeasurable,
    (isMeasurePreservingAddAction_fieldShift_iff _).mpr fun h ↦ ⟨measurable_fieldShift d h, ?_⟩⟩
  have hlaw : fieldLaw P ξ = Measure.infinitePi (fun _ : Fin d → ℤ ↦ P.map (ξ 0)) := by
    rw [fieldLaw_def, show fieldMap ξ = fun ω i ↦ ξ i ω from funext fun _ ↦ fieldMap_def _ _,
      hξ_indep.map_fun_eq_infinitePi_map hξ_meas]; congr 1; exact funext fun u ↦ (hξ_ident u).map_eq
  have : ∀ _ : Fin d → ℤ, IsProbabilityMeasure (P.map (ξ 0)) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  rw [hlaw]; exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective h)
/-- Truncated moving average fields `(Z_v^t)` of an i.i.d. innovation field are stationary. -/
theorem isStationaryField_movingAverageApprox [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ψ : (Fin d → ℤ) → ℝ) {ξ : (Fin d → ℤ) → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_indep : iIndepFun ξ P)
    (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P) (t : ℕ) :
    IsStationaryField P (movingAverageApprox ψ ξ t) := by
  refine isStationaryField_iff_identDistrib_shift.mpr
    ⟨fun v ↦ (measurable_movingAverageApprox hξ_meas t v).aemeasurable, fun h ↦ ?_⟩
  convert ((isStationaryField_iid hξ_meas hξ_indep hξ_ident).identDistrib_fieldMap_shift
    h).comp (measurable_maApproxMap ψ t) using 1 <;>
    (funext ω v; simp only [Function.comp_apply, fieldMap_apply, movingAverageApprox_apply])
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_sub_right_comm]

section InfiniteStationarity
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ψ : (Fin d → ℤ) → ℝ} {ξ : (Fin d → ℤ) → Ω → ℝ} {α : ℝ}
  (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P)
  (hξ_abs_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < |ξ 0 ω|}) (-α))
  (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
include hξ_ident hξ_abs_rv hψ
private lemma ae_summable_movingAverage (v : Fin d → ℤ) :
    ∀ᵐ ω ∂P, Summable (fun u : Fin d → ℤ ↦ ψ u * ξ (v - u) ω) :=
  ae_summable_linearSeries_of_regularlyVarying (u₀ := v)
    (fun u ↦ (hξ_ident (v - u)).trans (hξ_ident (v - v)).symm)
    (by simpa [sub_self] using hξ_abs_rv) hψ
private lemma aemeasurable_maMap (hξ_meas : ∀ u, Measurable (ξ u)) :
    AEMeasurable (fun (x : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) ↦ ∑' u, ψ u * x (v - u))
      (fieldLaw P ξ) := by
  refine aemeasurable_pi_iff.mpr fun v ↦ aemeasurable_of_tendsto_metrizable_ae atTop
    (fun t ↦ (Finset.measurable_sum (latticeCube 0 t) fun u _ ↦
      (meas_eval (v - u)).const_mul (ψ u)).aemeasurable) ?_
  have hg : Measurable (fun x : (Fin d → ℤ) → ℝ ↦
      ∑' u : Fin d → ℤ, ENNReal.ofReal |ψ u * x (v - u)|) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun u _ ↦
      (continuous_abs.measurable.comp ((meas_eval (v - u)).const_mul _)).ennreal_ofReal
  have hae : ∀ᵐ x ∂(fieldLaw P ξ), (∑' u : Fin d → ℤ, ENNReal.ofReal |ψ u * x (v - u)|) < ⊤ := by
    rw [fieldLaw_def, ae_map_iff (measurable_fieldMap hξ_meas).aemeasurable
      (measurableSet_lt hg measurable_const)]
    exact (ae_summable_mul_of_regularlyVarying (u₀ := v)
      (fun u ↦ (hξ_ident (v - u)).trans (hξ_ident (v - v)).symm)
      (by simpa [sub_self] using hξ_abs_rv) hψ).mono fun _ hω ↦
        (ennreal_tsum_ofReal_lt_top_iff fun _ ↦ abs_nonneg _).mpr
          (by simpa [fieldMap_apply] using hω)
  exact hae.mono fun _ hx ↦ tendsto_sum_latticeCube_tsum
    ((ennreal_tsum_ofReal_lt_top_iff fun _ ↦ abs_nonneg _).mp hx).of_abs
/-- Almost-everywhere measurability of `movingAverageField ψ ξ v`. -/
lemma aemeasurable_movingAverageField (hξ_meas : ∀ u, Measurable (ξ u)) (v : Fin d → ℤ) :
    AEMeasurable (movingAverageField ψ ξ v) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun t ↦ (measurable_movingAverageApprox hξ_meas t v).aemeasurable)
    ((ae_summable_movingAverage hξ_ident hξ_abs_rv hψ v).mono fun _ ↦ tendsto_sum_latticeCube_tsum)
/-- The infinite moving average field `(Z_v)` is strictly stationary. -/
theorem isStationaryField_movingAverageField (hξ_meas : ∀ u, Measurable (ξ u))
    (hξ_indep : iIndepFun ξ P) : IsStationaryField P (movingAverageField ψ ξ) := by
  refine isStationaryField_iff_identDistrib_shift.mpr
    ⟨fun v ↦ aemeasurable_movingAverageField hξ_ident hξ_abs_rv hψ hξ_meas v, fun h ↦ ?_⟩
  convert identDistrib_comp_aemeasurable
    ((isStationaryField_iid hξ_meas hξ_indep hξ_ident).identDistrib_fieldMap_shift h)
    (fieldLaw_def P ξ ▸ aemeasurable_maMap hξ_ident hξ_abs_rv hψ hξ_meas) using 1 <;>
    (funext ω v; simp only [Function.comp_apply, fieldMap_apply, movingAverageField_apply])
  congr 1; exact funext fun _ ↦ by rw [add_sub_right_comm]
/-- Joint shift-invariance of `(Z_v, Z_v^t)` across lattice sites `v ∈ ℤ^d`. -/
theorem identDistrib_movingAverage_pair (hξ_meas : ∀ u, Measurable (ξ u))
    (hξ_indep : iIndepFun ξ P) (t : ℕ) (v : Fin d → ℤ) :
    IdentDistrib (fun ω ↦ (movingAverageField ψ ξ v ω, movingAverageApprox ψ ξ t v ω))
      (fun ω ↦ (movingAverageField ψ ξ 0 ω, movingAverageApprox ψ ξ t 0 ω)) P P := by
  have hF0 : AEMeasurable (fun x : (Fin d → ℤ) → ℝ ↦
      (∑' u, ψ u * x (0 - u), ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, ψ u * x (0 - u)))
      (P.map (fieldMap ξ)) := fieldLaw_def P ξ ▸ ((measurable_pi_apply 0).comp_aemeasurable
    (aemeasurable_maMap hξ_ident hξ_abs_rv hψ hξ_meas)).prodMk
    ((measurable_pi_apply 0).comp (measurable_maApproxMap ψ t)).aemeasurable
  convert identDistrib_comp_aemeasurable
    ((isStationaryField_iid hξ_meas hξ_indep hξ_ident).identDistrib_fieldMap_shift v) hF0 using 1
  · funext ω
    refine Prod.ext ?_ (Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [zero_sub, neg_add_eq_sub])
    simp only [Function.comp_apply, movingAverageField_apply, zero_sub, neg_add_eq_sub]
  · funext ω; simp [fieldMap_apply]
/-- Independence of `Y` from `(Z, (Z^{t + t₀})_{t : ℕ})` inherited from independence of `Y` and `ξ`.
-/
theorem indepFun_movingAverage_of_indepFun_iid {Y : (Fin d → ℤ) → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hYξ : IndepFun (fieldMap Y) (fieldMap ξ) P) (t₀ : ℕ) :
    IndepFun (fieldMap Y) (fun ω ↦
      (fieldMap (movingAverageField ψ ξ) ω,
        fun t : ℕ ↦ fieldMap (movingAverageApprox ψ ξ (t + t₀)) ω)) P := by
  let F : ((Fin d → ℤ) → ℝ) → ((Fin d → ℤ) → ℝ) × (ℕ → (Fin d → ℤ) → ℝ) := fun x ↦
    (fun v ↦ ∑' u, ψ u * x (v - u), fun t v ↦ ∑ u ∈ latticeCube 0 (t + t₀), ψ u * x (v - u))
  have hF : AEMeasurable F (P.map (fieldMap ξ)) := fieldLaw_def P ξ ▸
    (aemeasurable_maMap hξ_ident hξ_abs_rv hψ hξ_meas).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_maApproxMap ψ (t + t₀)).aemeasurable
  rw [show (fun ω ↦ (fieldMap (movingAverageField ψ ξ) ω,
      fun t : ℕ ↦ fieldMap (movingAverageApprox ψ ξ (t + t₀)) ω)) = F ∘ fieldMap ξ from
    funext fun _ ↦ Prod.ext (funext fun _ ↦ by simp [F, fieldMap_apply])
      (funext fun _ ↦ funext fun _ ↦ by simp [F, fieldMap_apply])]
  exact (hYξ.comp measurable_id hF.measurable_mk).congr EventuallyEq.rfl
    ((MeasurePreserving.quasiMeasurePreserving ⟨measurable_fieldMap hξ_meas, rfl⟩).ae_eq_comp
      hF.ae_eq_mk).symm
end InfiniteStationarity

/-- Each truncated moving average `movingAverageApprox ψ ξ t` is `2 * t`-dependent. -/
theorem isMDependentField_movingAverageApprox [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : (Fin d → ℤ) → ℝ) {ξ : (Fin d → ℤ) → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_indep : iIndepFun ξ P) (t : ℕ) :
    IsMDependentField P (movingAverageApprox ψ ξ t) (2 * t) := by
  rw [isMDependentField_iff]; intro A B hsep
  let ext (S : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
    {w | ∃ v ∈ S, ∃ u ∈ latticeCube (0 : Fin d → ℤ) t, w = v - u}
  have hdisj : Disjoint (ext A) (ext B) := Set.disjoint_left.mpr fun _ ⟨v₁, hv₁, u₁, hu₁, h1⟩
      ⟨v₂, hv₂, u₂, hu₂, h2⟩ ↦ by
    obtain ⟨l, hl⟩ := areCoordSeparated_iff.mp hsep v₁ hv₁ v₂ hv₂
    have hb₁ := mem_latticeCube_iff.mp hu₁ l; have hb₂ := mem_latticeCube_iff.mp hu₂ l
    have hEq := congrFun (h1.symm.trans h2) l
    simp only [Pi.zero_apply, sub_zero, Pi.sub_apply] at hb₁ hb₂ hEq
    have hR : |(v₂ l - v₁ l : ℝ)| ≤ ((2 * t : ℕ) : ℝ) := by
      exact_mod_cast (show |v₂ l - v₁ l| ≤ (2 * t : ℤ) by
        rw [show v₂ l - v₁ l = u₂ l - u₁ l by omega]; exact (abs_sub _ _).trans (by omega))
    linarith
  have hle (S : Set (Fin d → ℤ)) :
      fieldSigma (movingAverageApprox ψ ξ t) S ≤ fieldSigma ξ (ext S) :=
    fieldSigma_def _ _ ▸ iSup₂_le fun v hv ↦ Measurable.comap_le <| Finset.measurable_sum _
      fun u hu ↦ (measurable_coord_fieldSigma (R := ξ) (A := ext S) ⟨v, hv, u, hu, rfl⟩).const_mul _
  exact indep_of_indep_of_le (indep_iSup_of_disjoint (fun u ↦ (hξ_meas u).comap_le) hξ_indep hdisj)
    (fieldSigma_def ξ (ext A) ▸ hle A) (fieldSigma_def ξ (ext B) ▸ hle B)
end MovingAverageDefs

/-! ### 2. Tail Asymptotics and Lemma 6 -/

section LemmaMA1
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma iid_tail_ratios {ξ₀ : Ω → ℝ} (hξ₀ : Measurable ξ₀) {α p_ξ : ℝ}
    (hξ_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ξ₀ ω}) (-α))
    (hξ_bal : HasTailBalance P ξ₀ p_ξ) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < |ξ₀ ω|}) (-α) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | x < ξ₀ ω} / P.real {ω | x < |ξ₀ ω|}) atTop (𝓝 p_ξ) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | ξ₀ ω < -x} / P.real {ω | x < |ξ₀ ω|}) atTop
        (𝓝 (1 - p_ξ)) := by
  have habs_rv := isRegularlyVarying_abs_tail hξ₀.aemeasurable hξ_rv hξ_bal.mem_Ioc hξ_bal.tendsto
  have hpos : Tendsto (fun x : ℝ ↦ P.real {ω | x < ξ₀ ω} / P.real {ω | x < |ξ₀ ω|})
      atTop (𝓝 p_ξ) := by
    have hinv := (tendsto_abs_tail_div_rightTail hξ₀.aemeasurable hξ_rv hξ_bal.mem_Ioc
      hξ_bal.tendsto).inv₀ (inv_ne_zero hξ_bal.pos.ne')
    rw [inv_inv] at hinv; exact hinv.congr fun _ ↦ inv_div _ _
  have hneg := hξ_bal.tendsto.mul hpos; rw [div_mul_cancel₀ _ hξ_bal.pos.ne'] at hneg
  exact ⟨habs_rv, hpos, hneg.congr' (hξ_rv.eventually_pos.mono fun _ hx ↦
    div_mul_div_cancel₀ hx.ne')⟩
private lemma isRegularlyVarying_of_ratio_pos {f g : ℝ → ℝ} {ρ c : ℝ} (hc : 0 < c)
    (hg : Asymptotics.IsRegularlyVarying g ρ) (hlim : Tendsto (fun x ↦ f x / g x) atTop (𝓝 c)) :
    Asymptotics.IsRegularlyVarying f ρ := by
  have hmul := hg.mul (Asymptotics.IsSlowlyVarying.of_tendsto_nhds hc hlim).isRegularlyVarying
  rw [add_zero] at hmul
  exact hmul.congr (hg.eventually_ne_zero.mono fun _ hx ↦ mul_div_cancel₀ _ hx)

section MAFieldTail
variable {ψ : (Fin d → ℤ) → ℝ} {ξ : (Fin d → ℤ) → Ω → ℝ}
  (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_indep : iIndepFun ξ P)
  (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P) {α p_ξ : ℝ}
  (hξ_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ξ 0 ω}) (-α))
  (hξ_bal : HasTailBalance P (ξ 0) p_ξ)
include hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal

/-- Right-tail, left-tail, and two-sided tail ratios of `Z_0` relative to `|ξ_0|` (Eq. (14)). -/
theorem tendsto_movingAverageField_tail_div
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ)) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < movingAverageField ψ ξ 0 ω} / P.real {ω | x < |ξ 0 ω|})
        atTop (𝓝 (psiRightWeight ψ α p_ξ)) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | movingAverageField ψ ξ 0 ω < -x} / P.real {ω | x < |ξ 0 ω|})
        atTop (𝓝 (psiLeftWeight ψ α p_ξ)) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | x < |movingAverageField ψ ξ 0 ω|} / P.real {ω | x < |ξ 0 ω|})
        atTop (𝓝 (psiAlphaNorm ψ α)) := by
  obtain ⟨habs_rv, hpos, _⟩ := iid_tail_ratios (hξ_meas 0) hξ_rv hξ_bal
  simpa only [movingAverageField_apply, zero_sub, neg_zero, psiRightWeight_def, psiLeftWeight_def,
    psiAlphaNorm_def] using tendsto_infiniteLinear_tail_div (u₀ := (0 : Fin d → ℤ))
      (hξ_indep.precomp neg_injective) (fun u ↦ by simpa using hξ_ident (-u))
      (by simpa using habs_rv) (by simpa using hpos) hψ

/-- Right-tail, left-tail, and two-sided tail ratios of `Z_0^t` relative to `|ξ_0|` (Eq. (14)). -/
theorem tendsto_movingAverageApprox_tail_div (ψ : (Fin d → ℤ) → ℝ) (hα : 0 < α) (t : ℕ) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < movingAverageApprox ψ ξ t 0 ω} / P.real {ω | x < |ξ 0 ω|})
        atTop (𝓝 (psiRightWeightTrunc ψ α p_ξ t)) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | movingAverageApprox ψ ξ t 0 ω < -x} /
          P.real {ω | x < |ξ 0 ω|}) atTop (𝓝 (psiLeftWeightTrunc ψ α p_ξ t)) ∧
      Tendsto (fun x : ℝ ↦ P.real {ω | x < |movingAverageApprox ψ ξ t 0 ω|} /
          P.real {ω | x < |ξ 0 ω|}) atTop
        (𝓝 (∑ u ∈ latticeCube (0 : Fin d → ℤ) t, |ψ u| ^ α)) := by
  have hδ0 : 0 < min (α / 2) 1 := lt_min (half_pos hα) zero_lt_one
  have hW (c₁ c₂ : ℝ) : ∑' u, (c₁ * (max (maTruncWeight ψ t u) 0) ^ α +
        c₂ * (max (-maTruncWeight ψ t u) 0) ^ α) =
      ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, (c₁ * (max (ψ u) 0) ^ α + c₂ * (max (-ψ u) 0) ^ α) :=
    tsum_eq_sum_latticeCube (fun _ hu ↦ by simp [maTruncWeight_def, hu, Real.zero_rpow hα.ne'])
      (fun _ hu ↦ by simp [maTruncWeight_def, hu])
  have hZ (ω : Ω) : movingAverageField (maTruncWeight ψ t) ξ 0 ω = movingAverageApprox ψ ξ t 0 ω :=
    tsum_eq_sum_latticeCube (fun _ hu ↦ by simp [maTruncWeight_def, hu])
      (fun _ hu ↦ by simp [maTruncWeight_def, hu])
  have hA : psiAlphaNorm (maTruncWeight ψ t) α = ∑ u ∈ latticeCube (0 : Fin d → ℤ) t, |ψ u| ^ α :=
    tsum_eq_sum_latticeCube (fun _ hu ↦ by simp [maTruncWeight_def, hu, Real.zero_rpow hα.ne'])
      (fun _ hu ↦ by simp [maTruncWeight_def, hu])
  simpa only [hZ, psiRightWeight_def, psiLeftWeight_def, psiRightWeightTrunc_def,
    psiLeftWeightTrunc_def, hW, hA] using tendsto_movingAverageField_tail_div
      (ψ := maTruncWeight ψ t) hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal ⟨min (α / 2) 1, hδ0,
        (min_le_left _ _).trans_lt (half_lt_self hα), min_le_right _ _,
        summable_of_ne_finset_zero (s := latticeCube (0 : Fin d → ℤ) t) fun _ hu ↦ by
          simp [maTruncWeight_def, hu, Real.zero_rpow hδ0.ne']⟩

/-- Tail balance (Eq. (2)) of `Z_0 = movingAverageField ψ ξ 0` with parameter
`p = maTailBalance ψ α p_ξ` (first claim of Lemma 6 `\label{lem:MA1}`). -/
theorem hasTailBalance_movingAverageField
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
    (hpos : 0 < psiRightWeight ψ α p_ξ) :
    HasTailBalance P (movingAverageField ψ ξ 0) (maTailBalance ψ α p_ξ) := by
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ; have hα : 0 < α := hδ0.trans hδα
  have hψα : Summable (fun u ↦ |ψ u| ^ α) := summable_abs_rpow_of_le hδ0 hδα.le hψδ
  have hp_icc : p_ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ_bal.pos.le, hξ_bal.le_one⟩
  have hsum := psiRightWeight_add_psiLeftWeight hα hp_icc hψα
  have hN : 0 < psiAlphaNorm ψ α := by linarith [psiLeftWeight_nonneg ψ α hp_icc]
  obtain ⟨habs_rv, _, _⟩ := iid_tail_ratios (hξ_meas 0) hξ_rv hξ_bal
  obtain ⟨hZ_R, hZ_L, _⟩ := tendsto_movingAverageField_tail_div hξ_meas hξ_indep hξ_ident
    hξ_rv hξ_bal ⟨δ, hδ0, hδα, hδ1, hψδ⟩
  refine hasTailBalance_iff.mpr ⟨maTailBalance_mem_Ioc hα hp_icc hψα hpos, ?_⟩
  have hdiv := hZ_L.div hZ_R hpos.ne'
  rw [show psiLeftWeight ψ α p_ξ / psiRightWeight ψ α p_ξ =
      (1 - maTailBalance ψ α p_ξ) / maTailBalance ψ α p_ξ by
    rw [maTailBalance_def]; field_simp [hpos.ne', hN.ne']; linarith] at hdiv
  exact hdiv.congr' (habs_rv.eventually_pos.mono fun _ hx ↦ div_div_div_cancel_right₀ hx.ne' _ _)
end MAFieldTail

private lemma liminf_joint_tail_one_of_approx {Z : Ω → ℝ} {Zt : ℕ → Ω → ℝ} {α W : ℝ} (hα : 0 < α)
    (hW : 0 < W) {absXi : Ω → ℝ}
    (habs_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < |absXi ω|}) (-α))
    (hZ_tail : Tendsto (fun x : ℝ ↦ P.real {ω | x < Z ω} / P.real {ω | x < |absXi ω|})
      atTop (𝓝 W))
    {R : ℕ → ℝ} (hR_nn : ∀ t, 0 ≤ R t) (hR_lim : Tendsto R atTop (𝓝 0))
    (hR_zero : ∀ t, R t = 0 → ∀ᵐ ω ∂P, Zt t ω = Z ω)
    (hdiff : ∀ t, Tendsto (fun x : ℝ ↦ P.real {ω | x < |Z ω - Zt t ω|} /
      P.real {ω | x < |absXi ω|}) atTop (𝓝 (R t))) :
    liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
      P.real {ω | x < Zt t ω ∧ x < Z ω} / P.real {ω | x < Z ω}) atTop) atTop = 1 := by
  have hZ_rv := isRegularlyVarying_of_ratio_pos hW habs_rv hZ_tail
  let q (t : ℕ) (x : ℝ) : ℝ := P.real {ω | x < Zt t ω ∧ x < Z ω} / P.real {ω | x < Z ω}
  have hqb (t : ℕ) (x : ℝ) : 0 ≤ q t x ∧ q t x ≤ 1 := ⟨div_nonneg measureReal_nonneg
    measureReal_nonneg, if h0 : P.real {ω | x < Z ω} = 0 then by simp [q, h0]
    else (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))).mpr
      (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top P _))⟩
  let lb (t : ℕ) : ℝ := (1 + (R t) ^ (1 / (2 * α))) ^ (-α) - Real.sqrt (R t) / W
  have hlb_le (t : ℕ) : lb t ≤ liminf (q t) atTop := by
    by_cases hRt : R t = 0
    · have h1 : Tendsto (q t) atTop (𝓝 1) := tendsto_const_nhds.congr'
        (hZ_rv.eventually_pos.mono fun x hx ↦ by
          have hEq : P.real {ω | x < Zt t ω ∧ x < Z ω} = P.real {ω | x < Z ω} := by
            simp_rw [measureReal_def]; congr 1
            exact measure_congr (eventuallyEqSet_iff.mpr
              ((hR_zero t hRt).mono fun _ hω ↦ by simp [hω]))
          simp [q, hEq, hx.ne'])
      rw [h1.liminf_eq]; dsimp only [lb]
      rw [hRt, Real.zero_rpow (by positivity), add_zero, Real.one_rpow, Real.sqrt_zero, zero_div,
        sub_zero]
    · have hRt_pos : 0 < R t := lt_of_le_of_ne (hR_nn t) (Ne.symm hRt)
      set dt : ℝ := (R t) ^ (1 / (2 * α)); have hdt_pos : 0 < dt := Real.rpow_pos_of_pos hRt_pos _
      have h2_lim : Tendsto (fun x : ℝ ↦ P.real {ω | dt * x < |Z ω - Zt t ω|} /
          P.real {ω | x < Z ω}) atTop (𝓝 (Real.sqrt (R t) / W)) := by
        have hmul := (((hdiff t).comp (tendsto_id.const_mul_atTop hdt_pos)).mul
          (habs_rv.tendsto_div hdt_pos)).mul (hZ_tail.inv₀ hW.ne')
        rw [show R t * dt ^ (-α) * W⁻¹ = Real.sqrt (R t) / W by
          rw [show dt ^ (-α) = (R t) ^ (-(1 / 2 : ℝ)) by
            dsimp only [dt]; rw [← Real.rpow_mul hRt_pos.le]; congr 1; field_simp [hα.ne'],
            Real.sqrt_eq_rpow, div_eq_mul_inv]
          congr 1; nth_rw 1 [← Real.rpow_one (R t)]; rw [← Real.rpow_add hRt_pos]; norm_num] at hmul
        exact hmul.congr' ((((tendsto_id.const_mul_atTop hdt_pos).eventually
          habs_rv.eventually_pos).and (habs_rv.eventually_pos.and hZ_rv.eventually_pos)).mono
          fun _ ⟨h1, h2, h3⟩ ↦ by dsimp only [Function.comp_apply, id_eq] at h1 ⊢
                                  field_simp [h1.ne', h2.ne', h3.ne'])
      have hsub_lim := (hZ_rv.tendsto_div (by linarith : 0 < 1 + dt)).sub h2_lim
      rw [show lb t = (1 + dt) ^ (-α) - Real.sqrt (R t) / W from rfl, ← hsub_lim.liminf_eq]
      refine liminf_le_liminf ?_ hsub_lim.isBoundedUnder_ge
        (isBoundedUnder_of ⟨1, fun _ ↦ (hqb t _).2⟩).isCoboundedUnder_ge
      filter_upwards [eventually_gt_atTop (0 : ℝ), hZ_rv.eventually_pos] with x hx hZx
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ hZx.le
      have hinc : {ω | (1 + dt) * x < Z ω} ⊆
          {ω | x < Zt t ω ∧ x < Z ω} ∪ {ω | dt * x < |Z ω - Zt t ω|} := fun ω hω ↦
        if hd : dt * x < |Z ω - Zt t ω| then Or.inr hd else Or.inl
          ⟨by linarith [not_lt.mp hd, le_abs_self (Z ω - Zt t ω), show (1 + dt) * x < Z ω from hω],
            by nlinarith [show (1 + dt) * x < Z ω from hω]⟩
      linarith [(measureReal_mono hinc (measure_ne_top P _)).trans (measureReal_union_le _ _)]
  have hlb_lim : Tendsto lb atTop (𝓝 1) := by
    have hdt := (Real.continuous_rpow_const
      (by positivity : (0 : ℝ) ≤ 1 / (2 * α))).continuousAt.tendsto.comp hR_lim
    rw [Real.zero_rpow (by positivity : (1 : ℝ) / (2 * α) ≠ 0)] at hdt
    have h1 : Tendsto (fun t ↦ 1 + (R t) ^ (1 / (2 * α))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdt
    have hpow : Tendsto (fun t ↦ (1 + (R t) ^ (1 / (2 * α))) ^ (-α)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h1
    have hsq : Tendsto (fun t ↦ Real.sqrt (R t) / W) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, zero_div] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hR_lim).div_const W
    simpa only [sub_zero] using hpow.sub hsq
  have hli1 (t : ℕ) : liminf (q t) atTop ≤ 1 := liminf_le_of_le
    (isBoundedUnder_of ⟨0, fun _ ↦ (hqb t _).1⟩) fun _ hb ↦
      let ⟨x, hx⟩ := hb.exists; hx.trans (hqb t x).2
  have hli0 (t : ℕ) : 0 ≤ liminf (q t) atTop := le_liminf_of_le
    (isBoundedUnder_of ⟨1, fun _ ↦ (hqb t _).2⟩).isCoboundedUnder_ge
    (Eventually.of_forall fun _ ↦ (hqb t _).1)
  exact le_antisymm (liminf_le_of_le (isBoundedUnder_of ⟨0, hli0⟩) fun _ hb ↦
    let ⟨t, ht⟩ := hb.exists; ht.trans (hli1 t)) <| hlb_lim.liminf_eq ▸
    liminf_le_liminf (Eventually.of_forall hlb_le) hlb_lim.isBoundedUnder_ge
      (isBoundedUnder_of ⟨1, hli1⟩).isCoboundedUnder_ge

section MAFieldTail2
variable {ψ : (Fin d → ℤ) → ℝ} {ξ : (Fin d → ℤ) → Ω → ℝ}
  (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_indep : iIndepFun ξ P)
  (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P) {α p_ξ : ℝ}
  (hξ_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ξ 0 ω}) (-α))
  (hξ_bal : HasTailBalance P (ξ 0) p_ξ)
  (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
  (hpos : 0 < psiRightWeight ψ α p_ξ)
include hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal hψ hpos

private lemma liminf_joint_movingAverage (t₀ : ℕ) :
    liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
      P.real {ω | x < movingAverageApprox ψ ξ (t + t₀) 0 ω ∧ x < movingAverageField ψ ξ 0 ω} /
      P.real {ω | x < movingAverageField ψ ξ 0 ω}) atTop) atTop = 1 ∧
    (0 < psiLeftWeight ψ α p_ξ → liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
      P.real {ω | movingAverageApprox ψ ξ (t + t₀) 0 ω < -x ∧ movingAverageField ψ ξ 0 ω < -x} /
      P.real {ω | movingAverageField ψ ξ 0 ω < -x}) atTop) atTop = 1) := by
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ; have hα : 0 < α := hδ0.trans hδα
  have hψα : Summable (fun u ↦ |ψ u| ^ α) := summable_abs_rpow_of_le hδ0 hδα.le hψδ
  obtain ⟨habs_rv, _, _⟩ := iid_tail_ratios (hξ_meas 0) hξ_rv hξ_bal
  obtain ⟨hZ_R, hZ_L, _⟩ := tendsto_movingAverageField_tail_div hξ_meas hξ_indep hξ_ident
    hξ_rv hξ_bal ⟨δ, hδ0, hδα, hδ1, hψδ⟩
  let ψrem (t : ℕ) (u : Fin d → ℤ) : ℝ := if u ∈ latticeCube 0 (t + t₀) then 0 else ψ u
  let R (t : ℕ) : ℝ := ∑' u : Fin d → ℤ, |ψrem t u| ^ α
  have hR_sum (t : ℕ) : Summable (fun u ↦ |ψrem t u| ^ α) :=
    hψα.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α) fun u ↦ by
      dsimp only [ψrem]; split_ifs <;> simp [Real.zero_rpow hα.ne', Real.rpow_nonneg]
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    have h : Tendsto (fun t ↦ psiAlphaNorm ψ α - ∑ u ∈ latticeCube (0 : Fin d → ℤ) (t + t₀),
        |ψ u| ^ α) atTop (𝓝 0) := by
      simpa [psiAlphaNorm_def] using (tendsto_const_nhds (x := psiAlphaNorm ψ α)).sub
        ((tendsto_sum_latticeCube_tsum hψα).comp (tendsto_add_atTop_nat t₀))
    refine h.congr fun t ↦ ?_
    have h1 : Summable (fun u ↦ |maTruncWeight ψ (t + t₀) u| ^ α) :=
      summable_of_ne_finset_zero (s := latticeCube 0 (t + t₀)) fun _ hu ↦ by
        rw [maTruncWeight_of_notMem hu, abs_zero, Real.zero_rpow hα.ne']
    have h1_eq : ∑' u, |maTruncWeight ψ (t + t₀) u| ^ α =
        ∑ u ∈ latticeCube (0 : Fin d → ℤ) (t + t₀), |ψ u| ^ α :=
      tsum_eq_sum_latticeCube (fun _ hu ↦ by rw [maTruncWeight_of_notMem hu, abs_zero,
        Real.zero_rpow hα.ne']) (fun _ hu ↦ by rw [maTruncWeight_of_mem hu])
    have hadd : ∑' u, |ψ u| ^ α = (∑ u ∈ latticeCube 0 (t + t₀), |ψ u| ^ α) + R t := by
      rw [← h1_eq, ← h1.tsum_add (hR_sum t)]; congr 1; ext u; dsimp only [ψrem]
      rw [maTruncWeight_def]; split_ifs <;> simp [Real.zero_rpow hα.ne']
    rw [psiAlphaNorm_def, hadd, add_sub_cancel_left]
  have hR_zero (t : ℕ) (hRt : R t = 0) :
      ∀ᵐ ω ∂P, movingAverageApprox ψ ξ (t + t₀) 0 ω = movingAverageField ψ ξ 0 ω :=
    Eventually.of_forall fun ω ↦ by
      rw [movingAverageField_apply, movingAverageApprox_apply,
        tsum_eq_sum (s := latticeCube (0 : Fin d → ℤ) (t + t₀)) fun u hu ↦ by
          have hle := (hR_sum t).le_tsum u fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) α
          change |ψrem t u| ^ α ≤ R t at hle; simp only [ψrem, hRt, hu, ↓reduceIte] at hle
          simp [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hα.ne').mp
            (le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) α)))]]
  have hdiff (t : ℕ) : Tendsto (fun x : ℝ ↦ P.real {ω | x < |movingAverageField ψ ξ 0 ω -
      movingAverageApprox ψ ξ (t + t₀) 0 ω|} / P.real {ω | x < |ξ 0 ω|}) atTop (𝓝 (R t)) := by
    have hae_diff : ∀ᵐ ω ∂P, movingAverageField ψ ξ 0 ω - movingAverageApprox ψ ξ (t + t₀) 0 ω =
        movingAverageField (ψrem t) ξ 0 ω :=
      (ae_summable_movingAverage hξ_ident habs_rv ⟨δ, hδ0, hδα, hδ1, hψδ⟩ 0).mono fun ω hs ↦ by
        let f₁ (u : Fin d → ℤ) : ℝ := maTruncWeight ψ (t + t₀) u * ξ (0 - u) ω
        have hf₁ : Summable f₁ := summable_of_ne_finset_zero (s := latticeCube 0 (t + t₀))
          fun _ hu ↦ by dsimp only [f₁]; rw [maTruncWeight_of_notMem hu, zero_mul]
        have hsp (u : Fin d → ℤ) : ψ u * ξ (0 - u) ω = f₁ u + ψrem t u * ξ (0 - u) ω := by
          dsimp only [f₁, ψrem]; rw [maTruncWeight_def]; split_ifs <;> ring
        have hZ1 : ∑' u, f₁ u = movingAverageApprox ψ ξ (t + t₀) 0 ω :=
          tsum_eq_sum_latticeCube (fun _ hu ↦ by dsimp only [f₁]; rw [maTruncWeight_of_notMem hu,
            zero_mul]) (fun _ hu ↦ by dsimp only [f₁]; rw [maTruncWeight_of_mem hu])
        rw [movingAverageField_apply, show (fun u ↦ ψ u * ξ (0 - u) ω) = _ from funext hsp,
          hf₁.tsum_add ((hs.sub hf₁).congr fun u ↦ by linarith [hsp u]), hZ1,
          add_sub_cancel_left]; rfl
    refine (tendsto_movingAverageField_tail_div (ψ := ψrem t) hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal
      ⟨δ, hδ0, hδα, hδ1, hψδ.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) δ) fun u ↦ by
        dsimp only [ψrem]; split_ifs <;> simp [Real.zero_rpow hδ0.ne', Real.rpow_nonneg]⟩).2.2.congr
      fun x ↦ by
        congr 1; simp_rw [measureReal_def]; congr 1
        exact measure_congr (eventuallyEqSet_iff.mpr (hae_diff.mono fun _ hω ↦ by
          simp only [Set.mem_ofPred_eq, hω]))
  have hR_nn (t : ℕ) : 0 ≤ R t := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  refine ⟨liminf_joint_tail_one_of_approx (Z := movingAverageField ψ ξ 0)
      (Zt := fun t ↦ movingAverageApprox ψ ξ (t + t₀) 0) hα hpos habs_rv hZ_R hR_nn hR_lim
      hR_zero hdiff, fun hLp ↦ by
    simpa only [lt_neg] using liminf_joint_tail_one_of_approx
      (Z := fun ω ↦ -movingAverageField ψ ξ 0 ω)
      (Zt := fun t ω ↦ -movingAverageApprox ψ ξ (t + t₀) 0 ω) hα hLp habs_rv
      (by simpa [lt_neg] using hZ_L) hR_nn hR_lim
      (fun t hRt ↦ (hR_zero t hRt).mono fun _ hω ↦ congrArg Neg.neg hω)
      (fun t ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hdiff t)⟩

/-- Lemma 6: under i.i.d. regularly varying innovations `(ξ_v)` of index
`α > 0` with tail balance `p_ξ ∈ (0, 1]`, weights satisfying `∑ |ψ_u|^δ < ∞` for some
`δ ∈ (0, α) ∩ (0, 1]`, and `0 < psiRightWeight ψ α p_ξ`, the moving average `(Z_v)` and shifted
approximating fields `(Z_v^{t + t₀})` satisfy tail balance with `p = maTailBalance ψ α p_ξ`,
`2(t + t₀)`-dependence, and conditions `(iv)`–`(v)` of Assumption 2. -/
theorem lem_MA1 {t₀ : ℕ}
    (ht₀_R : ∀ t, 0 < psiRightWeightTrunc ψ α p_ξ (t + t₀))
    (ht₀_L : 0 < psiLeftWeight ψ α p_ξ → ∀ t, 0 < psiLeftWeightTrunc ψ α p_ξ (t + t₀)) :
    HasTailBalance P (movingAverageField ψ ξ 0) (maTailBalance ψ α p_ξ) ∧
    (∀ t, IsMDependentField P (movingAverageApprox ψ ξ (t + t₀)) (2 * (t + t₀))) ∧
    (∀ t, 0 < maCplus ψ α p_ξ t₀ t) ∧ (∀ t, 0 < maCminus ψ α p_ξ t₀ t) ∧
    (∀ t, Tendsto (fun x : ℝ ↦ P.real {ω | x < movingAverageApprox ψ ξ (t + t₀) 0 ω} /
      P.real {ω | x < movingAverageField ψ ξ 0 ω}) atTop (𝓝 (maCplus ψ α p_ξ t₀ t))) ∧
    (maTailBalance ψ α p_ξ < 1 → ∀ t, Tendsto (fun x : ℝ ↦
      P.real {ω | movingAverageApprox ψ ξ (t + t₀) 0 ω < -x} /
      P.real {ω | movingAverageField ψ ξ 0 ω < -x}) atTop (𝓝 (maCminus ψ α p_ξ t₀ t))) ∧
    (maTailBalance ψ α p_ξ = 1 → ∀ t, Tendsto (fun x : ℝ ↦
      P.real {ω | movingAverageApprox ψ ξ (t + t₀) 0 ω < -x} /
      P.real {ω | x < movingAverageField ψ ξ 0 ω}) atTop (𝓝 0)) ∧
    Tendsto (maCplus ψ α p_ξ t₀) atTop (𝓝 1) ∧ Tendsto (maCminus ψ α p_ξ t₀) atTop (𝓝 1) ∧
    liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
      P.real {ω | x < movingAverageApprox ψ ξ (t + t₀) 0 ω ∧ x < movingAverageField ψ ξ 0 ω} /
      P.real {ω | x < movingAverageField ψ ξ 0 ω}) atTop) atTop = 1 ∧
    (maTailBalance ψ α p_ξ < 1 → liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
      P.real {ω | movingAverageApprox ψ ξ (t + t₀) 0 ω < -x ∧ movingAverageField ψ ξ 0 ω < -x} /
      P.real {ω | movingAverageField ψ ξ 0 ω < -x}) atTop) atTop = 1) := by
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ; have hα : 0 < α := hδ0.trans hδα
  have hψα : Summable (fun u ↦ |ψ u| ^ α) := summable_abs_rpow_of_le hδ0 hδα.le hψδ
  have hp_icc : p_ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ_bal.pos.le, hξ_bal.le_one⟩
  have hsum := psiRightWeight_add_psiLeftWeight hα hp_icc hψα
  have hN : 0 < psiAlphaNorm ψ α := by linarith [psiLeftWeight_nonneg ψ α hp_icc]
  obtain ⟨habs_rv, _, _⟩ := iid_tail_ratios (hξ_meas 0) hξ_rv hξ_bal
  obtain ⟨hZ_R, hZ_L, _⟩ := tendsto_movingAverageField_tail_div hξ_meas hξ_indep hξ_ident
    hξ_rv hξ_bal ⟨δ, hδ0, hδα, hδ1, hψδ⟩
  have hZt (t : ℕ) := tendsto_movingAverageApprox_tail_div hξ_meas hξ_indep hξ_ident hξ_rv
    hξ_bal ψ hα (t + t₀)
  have hLt_iff : maTailBalance ψ α p_ξ < 1 ↔ 0 < psiLeftWeight ψ α p_ξ := by
    rw [maTailBalance_def, div_lt_one hN]; constructor <;> intro h <;> linarith
  have hEq1_iff : maTailBalance ψ α p_ξ = 1 ↔ psiLeftWeight ψ α p_ξ = 0 := by
    rw [maTailBalance_def, div_eq_one_iff_eq hN.ne']; constructor <;> intro h <;> linarith
  have hratio {f g : ℝ → ℝ} {a b : ℝ} (hb : b ≠ 0)
      (hf : Tendsto (fun x ↦ f x / P.real {ω | x < |ξ 0 ω|}) atTop (𝓝 a))
      (hg : Tendsto (fun x ↦ g x / P.real {ω | x < |ξ 0 ω|}) atTop (𝓝 b)) :
      Tendsto (fun x ↦ f x / g x) atTop (𝓝 (a / b)) :=
    (hf.div hg hb).congr'
      (habs_rv.eventually_pos.mono fun _ hx ↦ div_div_div_cancel_right₀ hx.ne' _ _)
  obtain ⟨hJ_R, hJ_L⟩ := liminf_joint_movingAverage hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal
    ⟨δ, hδ0, hδα, hδ1, hψδ⟩ hpos t₀
  refine ⟨hasTailBalance_movingAverageField hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal
      ⟨δ, hδ0, hδα, hδ1, hψδ⟩ hpos,
    fun t ↦ isMDependentField_movingAverageApprox ψ hξ_meas hξ_indep (t + t₀),
    fun t ↦ div_pos (ht₀_R t) hpos, fun t ↦ by
      rw [maCminus_def]; split_ifs with h0
      · exact zero_lt_one
      · have hLp := lt_of_le_of_ne (psiLeftWeight_nonneg ψ α hp_icc) (Ne.symm h0)
        exact div_pos (ht₀_L hLp t) hLp,
    fun t ↦ hratio hpos.ne' (hZt t).1 hZ_R, fun hp1 t ↦ by
      have hLp := hLt_iff.mp hp1
      rw [maCminus_def, ite_eq_right_iff.mpr fun h0 ↦ (hLp.ne' h0).elim]
      exact hratio hLp.ne' (hZt t).2.1 hZ_L,
    fun hp1 t ↦ by
      have hnn (v : Fin d → ℤ) : 0 ≤ (1 - p_ξ) * (max (ψ v) 0) ^ α + p_ξ * (max (-ψ v) 0) ^ α :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hp_icc.2) (Real.rpow_nonneg (le_max_right _ _) α))
          (mul_nonneg hp_icc.1 (Real.rpow_nonneg (le_max_right _ _) α))
      have hLt0 : psiLeftWeightTrunc ψ α p_ξ (t + t₀) = 0 := Finset.sum_eq_zero fun u _ ↦
        le_antisymm (by simpa [← psiLeftWeight_def, hEq1_iff.mp hp1] using
          (summable_psiLeftTerm hα hp_icc hψα).le_tsum u fun v _ ↦ hnn v) (hnn u)
      simpa [hLt0] using hratio hpos.ne' (hZt t).2.1 hZ_R,
    by
      have h1 := ((tendsto_sum_latticeCube_tsum (summable_psiRightTerm hα hp_icc hψα)).comp
        (tendsto_add_atTop_nat t₀)).div_const (psiRightWeight ψ α p_ξ)
      rw [← psiRightWeight_def, div_self hpos.ne'] at h1
      exact h1.congr fun t ↦ by simp only [Function.comp_def, maCplus_def, psiRightWeightTrunc_def],
    by by_cases h0 : psiLeftWeight ψ α p_ξ = 0
       · exact tendsto_const_nhds.congr fun _ ↦ by simp only [maCminus_def, h0, ↓reduceIte]
       · have h1 := ((tendsto_sum_latticeCube_tsum (summable_psiLeftTerm hα hp_icc hψα)).comp
           (tendsto_add_atTop_nat t₀)).div_const (psiLeftWeight ψ α p_ξ)
         rw [← psiLeftWeight_def, div_self h0] at h1
         exact h1.congr fun t ↦ by
           simp only [Function.comp_def, maCminus_def, h0, ↓reduceIte, psiLeftWeightTrunc_def],
    hJ_R, fun hp1 ↦ hJ_L (hLt_iff.mp hp1)⟩
end MAFieldTail2
end LemmaMA1

/-! ### 3. Spectral Measure, Multivariate Regular Variation, and Assumption 2 -/

section SpectralAndAssumptions
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
/-- Finite-block linear transformation matrix `A_{v, w} = ψ_{v - w} 1_{v - w ∈ B_0^{(t)}}`
mapping `(ξ_w)_{w ∈ B_0^{(t + m)}}` to `(Z_v^t)_{v ∈ B_0^{(m)}}`. -/
def maBlockMatrix (ψ : (Fin d → ℤ) → ℝ) (t m : ℕ)
    (v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m})
    (w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)}) : ℝ :=
  maTruncWeight ψ t (v.1 - w.1)
lemma maBlockMatrix_def (ψ : (Fin d → ℤ) → ℝ) (t m : ℕ)
    (v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m})
    (w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)}) :
    maBlockMatrix ψ t m v w = maTruncWeight ψ t (v.1 - w.1) := by rfl
/-- Explicit atomic spectral measure `Θ^{t, m}` of `(Z_v^t)_{v ∈ B_0^{(m)}}` on `CubeSphere d m`
(Section 7, Eq. (16)). -/
def maSpectralMeasure (ψ : (Fin d → ℤ) → ℝ) (α p_ξ : ℝ) (t m : ℕ) : Measure (CubeSphere d m) :=
  linearSpectralMeasure (maBlockMatrix ψ t m) α p_ξ
lemma maSpectralMeasure_def (ψ : (Fin d → ℤ) → ℝ) (α p_ξ : ℝ) (t m : ℕ) :
    maSpectralMeasure ψ α p_ξ t m = linearSpectralMeasure (maBlockMatrix ψ t m) α p_ξ := by rfl
omit [MeasurableSpace Ω] in
private lemma movingAverageApprox_eq_linearBlock (ψ : (Fin d → ℤ) → ℝ) (ξ : (Fin d → ℤ) → Ω → ℝ)
    (t m : ℕ) (v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m}) (ω : Ω) :
    movingAverageApprox ψ ξ t v.1 ω =
      ∑ w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)},
        maBlockMatrix ψ t m v w * ξ w.1 ω := by
  simp_rw [maBlockMatrix_def]; rw [movingAverageApprox_apply]
  conv_rhs =>
    rw [Finset.sum_coe_sort (latticeCube (0 : Fin d → ℤ) (t + m))
      (fun w ↦ maTruncWeight ψ t (v.1 - w) * ξ w ω),
      ← Finset.sum_filter_of_ne (p := fun w ↦ v.1 - w ∈ latticeCube (0 : Fin d → ℤ) t)
        fun _ _ hne ↦ by by_contra h; exact hne (by simp [maTruncWeight_def, h])]
  exact Finset.sum_nbij' (fun u ↦ v.1 - u) (fun w ↦ v.1 - w) (fun u hu ↦ Finset.mem_filter.mpr
    ⟨mem_latticeCube_iff.mpr fun l ↦ by
      have hv := mem_latticeCube_iff.mp v.2 l; have hul := mem_latticeCube_iff.mp hu l
      simp only [Pi.zero_apply, sub_zero, Pi.sub_apply] at hv hul ⊢
      exact (abs_sub (v.1 l) (u l)).trans (by push_cast; omega), by simpa using hu⟩)
    (fun _ hw ↦ (Finset.mem_filter.mp hw).2) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun u hu ↦ by simp [maTruncWeight_def, hu])
private lemma exists_nonzero_col_maBlockMatrix {ψ : (Fin d → ℤ) → ℝ} {α p_ξ : ℝ} (hα : 0 < α)
    {t : ℕ} (ht : 0 < psiRightWeightTrunc ψ α p_ξ t) (m : ℕ) :
    ∃ w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)},
      (fun v ↦ maBlockMatrix ψ t m v w) ≠ 0 := by
  obtain ⟨u, hu, hψu⟩ : ∃ u ∈ latticeCube (0 : Fin d → ℤ) t, ψ u ≠ 0 := by
    by_contra! hzero
    linarith [show psiRightWeightTrunc ψ α p_ξ t = 0 from
      Finset.sum_eq_zero fun u hu ↦ by simp [hzero u hu, Real.zero_rpow hα.ne']]
  exact ⟨⟨-u, neg_mem_latticeCube_add hu⟩, fun h0 ↦ hψu <| by
    simpa [maBlockMatrix_def, maTruncWeight_def, hu] using congrFun h0 ⟨0, zero_mem_latticeCube m⟩⟩

/-- Multivariate regular variation of the truncated moving average field `(Z_v^t)` with explicit
atomic spectral measure `maSpectralMeasure ψ α p_ξ t` (Section 7, L1365–1403). -/
theorem isRegularlyVaryingField_movingAverageApprox {ψ : (Fin d → ℤ) → ℝ}
    {ξ : (Fin d → ℤ) → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_indep : iIndepFun ξ P)
    (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P) {α p_ξ : ℝ} (hα : 0 < α)
    (hξ_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ξ 0 ω}) (-α))
    (hξ_bal : HasTailBalance P (ξ 0) p_ξ) {t : ℕ}
    (ht : 0 < psiRightWeightTrunc ψ α p_ξ t) :
    IsRegularlyVaryingField P (movingAverageApprox ψ ξ t) α (maSpectralMeasure ψ α p_ξ t) := by
  obtain ⟨habs_rv, hpos, hneg⟩ := iid_tail_ratios (hξ_meas 0) hξ_rv hξ_bal
  rw [isRegularlyVaryingField_iff]; intro m; rw [maSpectralMeasure_def]
  convert isPiMultivariateRegularlyVarying_linear_iid
    (κ := {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)})
    (ξ := fun w ↦ ξ w.1) (u₀ := ⟨0, zero_mem_latticeCube (t + m)⟩)
    (hξ_indep.precomp Subtype.val_injective) (fun u v ↦ (hξ_ident u.1).trans (hξ_ident v.1).symm)
    hα ⟨hξ_bal.pos.le, hξ_bal.le_one⟩ habs_rv hpos hneg (maBlockMatrix ψ t m)
    (exists_nonzero_col_maBlockMatrix hα ht m) using 1
  exact funext fun ω ↦ funext fun v ↦ movingAverageApprox_eq_linearBlock ψ ξ t m v ω

/-- Full verification of Assumption 2 (`SatisfiesSVFieldAssumptions`) for the stochastic volatility
field `(Y_v Z_v)` with moving-average volatility `(Z_v)` and shifted approximating fields
`(Z_v^{t + t₀})` (Example 1 and Section 7). -/
theorem satisfiesSVFieldAssumptions_movingAverage [NeZero d] {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ} (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (lo : LinearOrder (Fin d → ℤ)) {Y ξ : (Fin d → ℤ) → Ω → ℝ} {ψ : (Fin d → ℤ) → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_indep : iIndepFun ξ P)
    (hξ_ident : ∀ u, IdentDistrib (ξ u) (ξ 0) P P) {α p_ξ : ℝ}
    (hξ_rv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < ξ 0 ω}) (-α))
    (hξ_bal : HasTailBalance P (ξ 0) p_ξ)
    (hψ : ∃ δ : ℝ, 0 < δ ∧ δ < α ∧ δ ≤ 1 ∧ Summable (fun u ↦ |ψ u| ^ δ))
    (hpos : 0 < psiRightWeight ψ α p_ξ) {t₀ : ℕ}
    (ht₀_R : ∀ t, 0 < psiRightWeightTrunc ψ α p_ξ (t + t₀))
    (ht₀_L : 0 < psiLeftWeight ψ α p_ξ → ∀ t, 0 < psiLeftWeightTrunc ψ α p_ξ (t + t₀))
    (hY_stat : IsStationaryField P Y) (hYξ : IndepFun (fieldMap Y) (fieldMap ξ) P)
    (hY_mom : ∃ γ > α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) :
    SatisfiesSVFieldAssumptions P D t_seq lo Y (movingAverageField ψ ξ)
      (fun t ↦ movingAverageApprox ψ ξ (t + t₀)) α (maTailBalance ψ α p_ξ)
      (fun t ↦ maSpectralMeasure ψ α p_ξ (t + t₀))
      (maCplus ψ α p_ξ t₀) (maCminus ψ α p_ξ t₀) := by
  obtain ⟨δ, hδ0, hδα, hδ1, hψδ⟩ := hψ; have hα : 0 < α := hδ0.trans hδα
  obtain ⟨habs_rv, _, _⟩ := iid_tail_ratios (hξ_meas 0) hξ_rv hξ_bal
  obtain ⟨hbal, hmdep, hCp_pos, hCm_pos, hR_rat, hL_rat, hL_eq1, hCp_lim, hCm_lim,
    hJ_R, hJ_L⟩ := lem_MA1 hξ_meas hξ_indep hξ_ident hξ_rv hξ_bal ⟨δ, hδ0, hδα, hδ1, hψδ⟩
      hpos ht₀_R ht₀_L
  refine
    { stationary_Z := isStationaryField_movingAverageField hξ_ident habs_rv
        ⟨δ, hδ0, hδα, hδ1, hψδ⟩ hξ_meas hξ_indep, tailBalance_Z := hbal
      stationary_Zt := fun t ↦ isStationaryField_movingAverageApprox ψ hξ_meas hξ_indep hξ_ident
        (t + t₀)
      identDistrib_pair := fun t v ↦ identDistrib_movingAverage_pair hξ_ident habs_rv
        ⟨δ, hδ0, hδα, hδ1, hψδ⟩ hξ_meas hξ_indep (t + t₀) v
      regularlyVarying_Zt := fun t ↦ isRegularlyVaryingField_movingAverageApprox hξ_meas hξ_indep
        hξ_ident hα hξ_rv hξ_bal (ht₀_R t)
      mixing_Zt := fun t ↦ (hmdep t).exists_mixingScale D (isBoxApproxGeometry_iff.mp hgeom).2.2.2.1
      antiClustering_Zt := fun t ↦ ?_
      pos_Cplus := hCp_pos, pos_Cminus := hCm_pos, tendsto_rightTail_ratio := hR_rat
      tendsto_leftTail_ratio_of_lt_one := hL_rat, tendsto_leftTail_ratio_of_eq_one := hL_eq1
      tendsto_Cplus := hCp_lim, tendsto_Cminus := hCm_lim
      liminf_joint_rightTail := hJ_R, liminf_joint_leftTail := hJ_L
      stationary_Y := hY_stat, exists_moment_Y := hY_mom
      indep_Y := indepFun_movingAverage_of_indepFun_iid hξ_ident habs_rv ⟨δ, hδ0, hδα, hδ1, hψδ⟩
        hξ_meas hYξ t₀ }
  obtain ⟨ht_R, _, ht_A⟩ := tendsto_movingAverageApprox_tail_div hξ_meas hξ_indep hξ_ident hξ_rv
    hξ_bal ψ hα (t + t₀)
  have hZt_rv := isRegularlyVarying_of_ratio_pos (ht₀_R t) habs_rv ht_R
  have hanti : Antitone (fun x : ℝ ↦ P.real {ω | x < movingAverageApprox ψ ξ (t + t₀) 0 ω}) :=
    fun _ _ hxy ↦ measureReal_mono (fun _ h ↦ hxy.trans_lt h) (measure_ne_top P _)
  obtain ⟨a_t, ha_top, ha_1⟩ := exists_normingSeq_of_isRegularlyVarying hanti hα hZt_rv
    hgeom.tendsto_card_atTop
  refine ⟨a_t, ha_1, (hmdep t).satisfiesAntiClustering
    (isStationaryField_movingAverageApprox ψ hξ_meas hξ_indep hξ_ident (t + t₀)) hgeom lo
    fun s hs ↦ ?_⟩
  have hmul : Tendsto (fun n ↦ ((D n).card : ℝ) *
      P.real {ω | s * a_t n < |movingAverageApprox ψ ξ (t + t₀) 0 ω|}) atTop
      (𝓝 (((∑ u ∈ latticeCube (0 : Fin d → ℤ) (t + t₀), |ψ u| ^ α) /
        psiRightWeightTrunc ψ α p_ξ (t + t₀)) * s ^ (-α))) :=
    (((ht_A.div ht_R (ht₀_R t).ne').congr'
        (habs_rv.eventually_pos.mono fun _ hx ↦ div_div_div_cancel_right₀ hx.ne' _ _)
      |>.comp (ha_top.atTop_mul_const hs)).mul
      ((tendsto_mul_tail_of_isRegularlyVarying hanti hZt_rv hgeom.tendsto_card_atTop ha_1).2 s hs))
      |>.congr' (((ha_top.atTop_mul_const hs).eventually hZt_rv.eventually_pos).mono fun _ hn ↦ by
        dsimp only [Function.comp_apply] at hn ⊢; rw [mul_comm s]; field_simp [hn.ne'])
  exact ⟨_ + 1, (hmul.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le⟩
end SpectralAndAssumptions

/-! ### 4. Extremal Functional, Section 7 Lemma, and Example 1 Continued -/

section ExtremalFunctional
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
/-- Sign-separated supremum cluster weight
`p_ξ * ⨆_v (y_v ψ_v)_+^α + (1 - p_ξ) * ⨆_v (y_v ψ_v)_-^α` arising from telescoping
`maSpectralMeasure`. -/
def maSupCluster (ψ : (Fin d → ℤ) → ℝ) (α p_ξ : ℝ) (y : (Fin d → ℤ) → ℝ) : ℝ :=
  p_ξ * (⨆ v : Fin d → ℤ, (max (y v * ψ v) 0) ^ α) +
    (1 - p_ξ) * (⨆ v : Fin d → ℤ, (max (-(y v * ψ v)) 0) ^ α)
lemma maSupCluster_def (ψ : (Fin d → ℤ) → ℝ) (α p_ξ : ℝ) (y : (Fin d → ℤ) → ℝ) :
    maSupCluster ψ α p_ξ y = p_ξ * (⨆ v : Fin d → ℤ, (max (y v * ψ v) 0) ^ α) +
      (1 - p_ξ) * (⨆ v : Fin d → ℤ, (max (-(y v * ψ v)) 0) ^ α) := by rfl
/-- Truncated supremum cluster weight on `B_0^{(r)}`. -/
def maTruncSupCluster (ψ : (Fin d → ℤ) → ℝ) (α p_ξ : ℝ) (r : ℕ) (y : (Fin d → ℤ) → ℝ) : ℝ :=
  p_ξ * nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) r) (fun v ↦ (max (y v * ψ v) 0) ^ α) +
    (1 - p_ξ) * nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) r)
      (fun v ↦ (max (-(y v * ψ v)) 0) ^ α)
lemma maTruncSupCluster_def (ψ : (Fin d → ℤ) → ℝ) (α p_ξ : ℝ) (r : ℕ) (y : (Fin d → ℤ) → ℝ) :
    maTruncSupCluster ψ α p_ξ r y =
      p_ξ * nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) r) (fun v ↦ (max (y v * ψ v) 0) ^ α) +
      (1 - p_ξ) * nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) r)
        (fun v ↦ (max (-(y v * ψ v)) 0) ^ α) := by rfl
/-- Extremal functional `η((y_v))` for the moving-average volatility model (Section 7 Lemma,
repaired for sign-changing `y_v ψ_v` when `p_ξ ∈ (0, 1)`). -/
def maExtremalFunctional (P_Y : Measure ((Fin d → ℤ) → ℝ)) (ψ : (Fin d → ℤ) → ℝ)
    (α p_ξ : ℝ) (y : (Fin d → ℤ) → ℝ) : ℝ :=
  (psiRightWeight ψ α p_ξ)⁻¹ * P_Y[maSupCluster ψ α p_ξ | strictFieldInvariantSigma d] y
lemma maExtremalFunctional_def (P_Y : Measure ((Fin d → ℤ) → ℝ)) (ψ : (Fin d → ℤ) → ℝ)
    (α p_ξ : ℝ) (y : (Fin d → ℤ) → ℝ) :
    maExtremalFunctional P_Y ψ α p_ξ y =
      (psiRightWeight ψ α p_ξ)⁻¹ * P_Y[maSupCluster ψ α p_ξ | strictFieldInvariantSigma d] y := by
  rfl

private lemma mul_linear_comb (a b c d e : ℝ) :
    a * (b * c + d * e) = b * (a * c) + d * (a * e) := by ring
private lemma le_nonnegFinsetMax {ι : Type*} (S : Finset ι) (f : ι → ℝ) {v : ι} (hv : v ∈ S) :
    f v ≤ nonnegFinsetMax S f := by
  rw [nonnegFinsetMax_def]; split_ifs with hS
  · exact le_trans (Finset.le_sup' f hv) (le_max_left _ _)
  · exact (hS ⟨v, hv⟩).elim
private lemma nonnegFinsetMax_congr {ι : Type*} {S : Finset ι} {f g : ι → ℝ}
    (h : ∀ v ∈ S, f v = g v) : nonnegFinsetMax S f = nonnegFinsetMax S g :=
  le_antisymm ((nonnegFinsetMax_le_iff (nonnegFinsetMax_nonneg S g)).mpr fun v hv ↦
      h v hv ▸ le_nonnegFinsetMax S g hv)
    ((nonnegFinsetMax_le_iff (nonnegFinsetMax_nonneg S f)).mpr fun v hv ↦
      (h v hv).symm ▸ le_nonnegFinsetMax S f hv)
private lemma max_mul_zero_rpow {c x α : ℝ} (hc : 0 < c) :
    (max (c * x) 0) ^ α = c ^ α * (max x 0) ^ α := by
  rw [show max (c * x) 0 = max (c * x) (c * 0) by rw [mul_zero],
    ← mul_max_of_nonneg _ _ hc.le, Real.mul_rpow hc.le (le_max_right _ _)]
private lemma measurable_nonnegFinsetMax {α_sp ι : Type*} [MeasurableSpace α_sp] (S : Finset ι)
    {f : ι → α_sp → ℝ} (hf : ∀ v ∈ S, Measurable (f v)) :
    Measurable (fun x ↦ nonnegFinsetMax S fun v ↦ f v x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [nonnegFinsetMax_empty] using measurable_const
  | @insert v₀ S _ ih =>
    simp_rw [nonnegFinsetMax_insert]
    exact ((hf v₀ (Finset.mem_insert_self v₀ S)).max measurable_const).max
      (ih fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))
private lemma condExp_finset_sum_ae {α_sp ι : Type*} {m₀ m_sp : MeasurableSpace α_sp}
    {μ : @Measure α_sp m_sp} (S : Finset ι) {f : ι → α_sp → ℝ}
    (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ ∧
      μ[fun x ↦ ∑ i ∈ S, f i x | m₀] =ᵐ[μ] fun x ↦ ∑ i ∈ S, μ[f i | m₀] x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_zero _ _ _, by
      change μ[(0 : α_sp → ℝ) | m₀] =ᵐ[μ] (0 : α_sp → ℝ); rw [condExp_zero]⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hih⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨by simp_rw [Finset.sum_insert ha]; exact hfa.add hfs, ?_⟩
    filter_upwards [condExp_add hfa hfs m₀, hih] with x hx1 hx2
    simp only [Finset.sum_insert ha, Pi.add_apply] at hx1 ⊢
    change μ[f a + fun x ↦ ∑ i ∈ s, f i x | m₀] x = _; rw [hx1, hx2]
private lemma nonnegFinsetMax_rpow {ι : Type*} (S : Finset ι) (f : ι → ℝ) {α : ℝ} (hα : 0 < α) :
    (nonnegFinsetMax S f) ^ α = nonnegFinsetMax S (fun v ↦ (max (f v) 0) ^ α) := by
  refine le_antisymm ?_ ((nonnegFinsetMax_le_iff
    (Real.rpow_nonneg (nonnegFinsetMax_nonneg S f) α)).mpr fun v hv ↦ Real.rpow_le_rpow
      (le_max_right _ _) (max_le (le_nonnegFinsetMax S f hv) (nonnegFinsetMax_nonneg S f)) hα.le)
  rw [nonnegFinsetMax_def]; split_ifs with hS
  · rcases le_total (S.sup' hS f) 0 with hle | hge
    · rw [max_eq_right hle, Real.zero_rpow hα.ne']; exact nonnegFinsetMax_nonneg _ _
    · obtain ⟨v, hv, hfv⟩ := Finset.exists_mem_eq_sup' hS f
      rw [max_eq_left hge, show (S.sup' hS f) ^ α = (max (f v) 0) ^ α by
        rw [hfv, max_eq_left (hfv ▸ hge)]]
      exact le_nonnegFinsetMax S (fun u ↦ (max (f u) 0) ^ α) hv
  · rw [Real.zero_rpow hα.ne']; exact nonnegFinsetMax_nonneg _ _
private lemma nonnegFinsetMax_const_mul {ι : Type*} (S : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) : nonnegFinsetMax S (fun v ↦ c * f v) = c * nonnegFinsetMax S f := by
  refine le_antisymm ((nonnegFinsetMax_le_iff (mul_nonneg hc (nonnegFinsetMax_nonneg S f))).mpr
    fun v hv ↦ mul_le_mul_of_nonneg_left (le_nonnegFinsetMax S f hv) hc) ?_
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp [nonnegFinsetMax_nonneg]
  · rw [← le_div_iff₀' hcp, nonnegFinsetMax_le_iff (div_nonneg (nonnegFinsetMax_nonneg _ _) hc)]
    exact fun v hv ↦ (le_div_iff₀' hcp).mpr (le_nonnegFinsetMax S (fun v ↦ c * f v) hv)

/-- Telescoping identity along any linear order `lo` on a finite set `S` for a nonnegative
function `h`: `∑_{u ∈ S} (h u - max_{z ∈ S, u < z} h z)_+ = max_{u ∈ S} h u`. -/
lemma sum_max_sub_future_eq_nonnegFinsetMax {ι : Type*} (lo : LinearOrder ι) (S : Finset ι)
    {h : ι → ℝ} (hh : ∀ u, 0 ≤ h u) :
    ∑ u ∈ S, max (h u - nonnegFinsetMax (S.filter fun z ↦ lo.lt u z) h) 0 =
      nonnegFinsetMax S h := by
  classical
  induction hcard : S.card generalizing S with
  | zero => rw [Finset.card_eq_zero.mp hcard]; simp [nonnegFinsetMax_empty]
  | succ n ih =>
    let _ : LinearOrder ι := lo
    obtain ⟨u₀, hu₀, hmin⟩ := S.exists_min_image id (Finset.card_pos.mp (by omega))
    let S' : Finset ι := S.erase u₀
    have hfilt₀ : S.filter (fun z ↦ lo.lt u₀ z) = S' := by
      ext z; simp only [Finset.mem_filter, S', Finset.mem_erase]
      exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨(ne_of_lt hlt).symm, hz⟩,
        fun ⟨hne, hz⟩ ↦ ⟨hz, lt_of_le_of_ne (hmin z hz) hne.symm⟩⟩
    have hfilt' : ∀ u ∈ S', S.filter (fun z ↦ lo.lt u z) = S'.filter (fun z ↦ lo.lt u z) := by
      intro u hu; ext z; simp only [Finset.mem_filter, S', Finset.mem_erase] at hu ⊢
      exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨⟨fun hzu ↦ not_lt_of_ge (hmin u hu.2) (hzu ▸ hlt), hz⟩, hlt⟩,
        fun ⟨⟨_, hz⟩, hlt⟩ ↦ ⟨hz, hlt⟩⟩
    rw [← Finset.add_sum_erase S _ hu₀, hfilt₀,
      Finset.sum_congr rfl fun u hu ↦ by rw [hfilt' u hu],
      ih S' (by rw [Finset.card_erase_of_mem hu₀, hcard]; omega),
      show max (h u₀ - nonnegFinsetMax S' h) 0 + nonnegFinsetMax S' h =
          max (h u₀) (nonnegFinsetMax S' h) by
        rcases le_total (h u₀) (nonnegFinsetMax S' h) with h1 | h1 <;>
          simp [sub_nonpos.mpr, sub_nonneg.mpr, h1],
      show S = insert u₀ S' from (Finset.insert_erase hu₀).symm,
      nonnegFinsetMax_insert, max_eq_left (hh u₀)]

private lemma norm_rpow_mul_unitSphereProj_rpow {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ}
    (hα : 0 < α) (c : ι → ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (v : ι) :
    ‖c‖ ^ α * (max ((unitSphereProj ι (s • c)).1 v) 0) ^ α = (max (s * c v) 0) ^ α := by
  by_cases hc : c = 0
  · subst hc; simp [Real.zero_rpow hα.ne']
  · have hsc : s • c ≠ 0 := by rcases hs with rfl | rfl <;> simpa using hc
    have hnorm : ‖s • c‖ = ‖c‖ := by rcases hs with rfl | rfl <;> simp
    have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [unitSphereProj_of_ne_zero hsc, hnorm]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [max_mul_zero_rpow (inv_pos.mpr hp), Real.inv_rpow hp.le,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp α).ne', one_mul]
private lemma norm_rpow_mul_spectralClusterIntegrand {m : ℕ} (lo : LinearOrder (Fin d → ℤ))
    {α : ℝ} (hα : 0 < α) (y c : (Fin d → ℤ) → ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ‖fun v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m} ↦ c v.1‖ ^ α *
        spectralClusterIntegrand lo m α y (unitSphereProj _ (s • fun v ↦ c v.1)) =
      max ((max (s * (y 0 * c 0)) 0) ^ α - nonnegFinsetMax (futureLocalBox lo m 0)
        (fun v ↦ (max (s * (y v * c v)) 0) ^ α)) 0 := by
  set cv : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m} → ℝ := fun v ↦ c v.1
  by_cases hc : cv = 0
  · have hcv (v : Fin d → ℤ) (hv : v ∈ latticeCube (0 : Fin d → ℤ) m) : c v = 0 :=
      congrFun hc ⟨v, hv⟩
    rw [hc, norm_zero, Real.zero_rpow hα.ne', zero_mul, hcv 0 (zero_mem_latticeCube m), mul_zero,
      mul_zero, max_self, Real.zero_rpow hα.ne', show nonnegFinsetMax (futureLocalBox lo m 0)
        (fun v ↦ (max (s * (y v * c v)) 0) ^ α) = 0 from le_antisymm
          ((nonnegFinsetMax_le_iff le_rfl).mpr fun v hv ↦ by
            simp [hcv v (mem_futureLocalBox_iff.mp hv).1, Real.zero_rpow hα.ne'])
          (nonnegFinsetMax_nonneg _ _), sub_self, max_self]
  · have hsc : s • cv ≠ 0 := by rcases hs with rfl | rfl <;> simpa using hc
    have hnorm : ‖s • cv‖ = ‖cv‖ := by rcases hs with rfl | rfl <;> simp
    have hp : 0 < ‖cv‖ := norm_pos_iff.mpr hc; have hcp : 0 < ‖cv‖ ^ α := Real.rpow_pos_of_pos hp α
    have hproj (v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m}) :
        (unitSphereProj _ (s • cv)).1 v = ‖cv‖⁻¹ * (s * c v.1) := by
      rw [unitSphereProj_of_ne_zero hsc, hnorm]; simp [cv]
    have hsc_rpow (a b : ℝ) : (max (a * (‖cv‖⁻¹ * (s * b))) 0) ^ α =
        (‖cv‖ ^ α)⁻¹ * (max (s * (a * b)) 0) ^ α := by
      rw [show a * (‖cv‖⁻¹ * (s * b)) = ‖cv‖⁻¹ * (s * (a * b)) by ring,
        max_mul_zero_rpow (inv_pos.mpr hp), Real.inv_rpow hp.le]
    rw [spectralClusterIntegrand_def, hproj, hsc_rpow, weightedSpectralTerm_def,
      nonnegFinsetMax_rpow _ _ hα, show nonnegFinsetMax (futureLocalBox lo m 0) (fun v ↦
        (max (y v * sphereExtend (unitSphereProj _ (s • cv)) v) 0) ^ α) =
      (‖cv‖ ^ α)⁻¹ * nonnegFinsetMax (futureLocalBox lo m 0)
        (fun v ↦ (max (s * (y v * c v)) 0) ^ α) by
      rw [← nonnegFinsetMax_const_mul _ (inv_nonneg.mpr hcp.le)]
      exact nonnegFinsetMax_congr fun v hv ↦ by
        rw [sphereExtend_of_mem _ (mem_futureLocalBox_iff.mp hv).1, hproj, hsc_rpow], ← mul_sub]
    set a : ℝ := _ - _
    rw [show max ((‖cv‖ ^ α)⁻¹ * a) 0 = max ((‖cv‖ ^ α)⁻¹ * a) ((‖cv‖ ^ α)⁻¹ * 0) by rw [mul_zero],
      ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hcp.le), ← mul_assoc, mul_inv_cancel₀ hcp.ne',
      one_mul]
private lemma integral_maSpectralMeasure_zero {ψ : (Fin d → ℤ) → ℝ} {α p_ξ : ℝ} (hα : 0 < α)
    (hp : p_ξ ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : 0 < psiRightWeightTrunc ψ α p_ξ t) (m : ℕ) :
    ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(maSpectralMeasure ψ α p_ξ t m) =
      (∑ w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)},
        ‖fun v ↦ maBlockMatrix ψ t m v w‖ ^ α)⁻¹ * psiRightWeightTrunc ψ α p_ξ t := by
  have : Nonempty {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m} :=
    ⟨⟨0, zero_mem_latticeCube m⟩⟩
  rw [maSpectralMeasure_def, integral_linearSpectralMeasure
    (exists_nonzero_col_maBlockMatrix hα ht m) α hp]; congr 1
  trans ∑ w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)},
      (p_ξ * (max (maTruncWeight ψ t (-w.1)) 0) ^ α +
        (1 - p_ξ) * (max (-maTruncWeight ψ t (-w.1)) 0) ^ α)
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    set c := fun v ↦ maBlockMatrix ψ t m v w
    have h1 := norm_rpow_mul_unitSphereProj_rpow hα c (Or.inl rfl) ⟨0, zero_mem_latticeCube m⟩
    have h2 := norm_rpow_mul_unitSphereProj_rpow hα c (Or.inr rfl) ⟨0, zero_mem_latticeCube m⟩
    simp only [one_smul, neg_one_smul, one_mul, neg_one_mul] at h1 h2
    rw [mul_linear_comb, h1, h2]; simp [c, maBlockMatrix_def]
  · rw [Finset.sum_coe_sort (latticeCube (0 : Fin d → ℤ) (t + m))
        (fun w ↦ p_ξ * (max (maTruncWeight ψ t (-w)) 0) ^ α +
          (1 - p_ξ) * (max (-maTruncWeight ψ t (-w)) 0) ^ α),
      ← Finset.sum_filter_of_ne (p := fun w ↦ -w ∈ latticeCube (0 : Fin d → ℤ) t)
        fun _ _ hne ↦ by by_contra h; exact hne (by simp [maTruncWeight_def, h,
          Real.zero_rpow hα.ne']), psiRightWeightTrunc_def]
    exact (Finset.sum_nbij' (fun u ↦ -u) (fun w ↦ -w)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨neg_mem_latticeCube_add hu, by simpa using hu⟩)
      (fun _ hw ↦ (Finset.mem_filter.mp hw).2) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun u hu ↦ by simp [maTruncWeight_def, hu])).symm
private lemma tendsto_nonnegFinsetMax_latticeCube_ciSup {f : (Fin d → ℤ) → ℝ}
    (hf_nn : ∀ v, 0 ≤ f v) (hf_bdd : BddAbove (Set.range f)) :
    Tendsto (fun t : ℕ ↦ nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) t) f)
      atTop (𝓝 (⨆ v : Fin d → ℤ, f v)) := by
  set M : ℝ := ⨆ v : Fin d → ℤ, f v; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨v₀, hv₀⟩ := exists_lt_of_lt_ciSup (show M - ε < M by linarith)
  refine ⟨Finset.univ.sup fun l ↦ (v₀ l).natAbs, fun t ht ↦ ?_⟩
  have hle : nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) t) f ≤ M := (nonnegFinsetMax_le_iff
    (le_trans (hf_nn 0) (le_ciSup hf_bdd 0))).mpr fun v _ ↦ le_ciSup hf_bdd v
  have hge := le_nonnegFinsetMax (latticeCube (0 : Fin d → ℤ) t) f (mem_latticeCube_iff.mpr fun l ↦
    by simpa using Int.ofNat_le.mpr (le_trans (Finset.le_sup (f := fun l' ↦ (v₀ l').natAbs)
      (Finset.mem_univ l)) ht))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

section EtaLimit
variable {Y : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y)
  {ψ : (Fin d → ℤ) → ℝ} {α γ p_ξ : ℝ} (hα : 0 < α) (hαγ : α < γ)
  (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) (hp : p_ξ ∈ Set.Icc (0 : ℝ) 1)
include hY hα hαγ hYγ hp

private lemma etaField_maSpectralMeasure_ae_eq (lo : LinearOrder (Fin d → ℤ))
    (hlo : IsTranslationInvariantLinearOrder lo) {t m : ℕ}
    (ht : 0 < psiRightWeightTrunc ψ α p_ξ t) (hm : 2 * t ≤ m) :
    etaField P Y lo m α (maSpectralMeasure ψ α p_ξ t m) =ᵐ[fieldLaw P Y]
      fun y ↦ (psiRightWeightTrunc ψ α p_ξ t)⁻¹ *
        (fieldLaw P Y)[maTruncSupCluster ψ α p_ξ t | strictFieldInvariantSigma d] y := by
  have : IsProbabilityMeasure (fieldLaw P Y) := hY.isProbabilityMeasure_fieldLaw
  have hA := exists_nonzero_col_maBlockMatrix hα ht m
  have : IsProbabilityMeasure (maSpectralMeasure ψ α p_ξ t m) :=
    isProbabilityMeasure_linearSpectralMeasure hA α hp
  set W : ℝ := ∑ w : {w : Fin d → ℤ // w ∈ latticeCube (0 : Fin d → ℤ) (t + m)},
    ‖fun v ↦ maBlockMatrix ψ t m v w‖ ^ α
  have hW_pos : 0 < W := let ⟨w₀, hw₀⟩ := hA; Finset.sum_pos'
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) α)
    ⟨w₀, Finset.mem_univ w₀, Real.rpow_pos_of_pos (norm_pos_iff.mpr hw₀) α⟩
  have hint0 : Integrable (fun y : (Fin d → ℤ) → ℝ ↦ |y 0| ^ α) (fieldLaw P Y) :=
    fieldLaw_def P Y ▸ (integrable_map_measure ((continuous_abs.measurable.comp
      (meas_eval 0)).pow_const α).aestronglyMeasurable hY.aemeasurable_fieldMap).mpr (by
        simpa [Function.comp_def, fieldMap_apply] using
          integrable_abs_rpow_of_integrable_rpow (hY.aemeasurable 0) hα hαγ hYγ)
  let termSign (s : ℝ) (w : Fin d → ℤ) (y : (Fin d → ℤ) → ℝ) : ℝ :=
    max ((max (s * (y 0 * maTruncWeight ψ t (-w))) 0) ^ α - nonnegFinsetMax (futureLocalBox lo m 0)
      (fun v ↦ (max (s * (y v * maTruncWeight ψ t (v - w))) 0) ^ α)) 0
  let termW (w : Fin d → ℤ) (y : (Fin d → ℤ) → ℝ) : ℝ :=
    p_ξ * termSign 1 w y + (1 - p_ξ) * termSign (-1) w y
  have hmom_eq : spectralClusterMoment lo m α (maSpectralMeasure ψ α p_ξ t m) =
      W⁻¹ • fun y ↦ ∑ w ∈ latticeCube (0 : Fin d → ℤ) (t + m), termW w y := funext fun y ↦ by
    rw [spectralClusterMoment_def, maSpectralMeasure_def, integral_linearSpectralMeasure hA α hp,
      Pi.smul_apply, smul_eq_mul, ← Finset.sum_coe_sort (latticeCube 0 (t + m)) (fun w ↦ termW w y)]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h1 := norm_rpow_mul_spectralClusterIntegrand (m := m) lo hα y
      (fun v ↦ maTruncWeight ψ t (v - w.1)) (s := 1) (Or.inl rfl)
    have h2 := norm_rpow_mul_spectralClusterIntegrand (m := m) lo hα y
      (fun v ↦ maTruncWeight ψ t (v - w.1)) (s := -1) (Or.inr rfl)
    simp only [one_smul, neg_one_smul, zero_sub] at h1 h2
    rw [mul_linear_comb]; simp only [maBlockMatrix_def, termW, termSign, h1, h2]
  have hint_termW (w : Fin d → ℤ) : Integrable (termW w) (fieldLaw P Y) := by
    have hintS (s : ℝ) (hs : s = 1 ∨ s = -1) : Integrable (termSign s w) (fieldLaw P Y) := by
      have hm_at (v : Fin d → ℤ) : Measurable (fun y : (Fin d → ℤ) → ℝ ↦
          (max (s * (y v * maTruncWeight ψ t (v - w))) 0) ^ α) :=
        ((((meas_eval v).mul_const _).const_mul s).max measurable_const).pow_const α
      refine (hint0.const_mul (|maTruncWeight ψ t (-w)| ^ α)).mono' (((by simpa using hm_at 0 :
          Measurable fun y : (Fin d → ℤ) → ℝ ↦ (max (s * (y 0 * maTruncWeight ψ t (-w))) 0) ^ α).sub
          (measurable_nonnegFinsetMax _ fun v _ ↦ hm_at v)).max
            measurable_const).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine (max_le (sub_le_self _ (nonnegFinsetMax_nonneg _ _)) (Real.rpow_nonneg
        (le_max_right _ _) α)).trans <| (Real.rpow_le_rpow (le_max_right _ _) (max_le
          (le_abs_self _) (abs_nonneg _)) hα.le).trans_eq ?_
      rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
    exact ((hintS 1 (Or.inl rfl)).const_mul p_ξ).add ((hintS (-1) (Or.inr rfl)).const_mul (1 - p_ξ))
  have htele (y' : (Fin d → ℤ) → ℝ) :
      ∑ w ∈ latticeCube (0 : Fin d → ℤ) (t + m), termW w (fieldShift d (-w) y') =
        maTruncSupCluster ψ α p_ξ t y' := by
    have hsign_tele (s : ℝ) : ∑ w ∈ latticeCube (0 : Fin d → ℤ) (t + m),
        termSign s w (fieldShift d (-w) y') =
          nonnegFinsetMax (latticeCube 0 t) (fun u ↦ (max (s * (y' u * ψ u)) 0) ^ α) := by
      rw [← sum_max_sub_future_eq_nonnegFinsetMax lo (latticeCube 0 t)
        (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) α),
        ← Finset.sum_filter_of_ne (p := fun w ↦ -w ∈ latticeCube (0 : Fin d → ℤ) t)
          fun _ _ hne ↦ by
            by_contra hnw; apply hne
            simp only [termSign, maTruncWeight_of_notMem hnw, mul_zero, max_self,
              Real.zero_rpow hα.ne', zero_sub]
            exact max_eq_right (neg_nonpos.mpr (nonnegFinsetMax_nonneg _ _))]
      refine Finset.sum_nbij' (fun w ↦ -w) (fun u ↦ -u) (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨neg_mem_latticeCube_add hu, by simpa using hu⟩)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun w hw ↦ ?_
      have hnw : -w ∈ latticeCube (0 : Fin d → ℤ) t := (Finset.mem_filter.mp hw).2
      simp only [termSign, fieldShift_apply, zero_add, maTruncWeight_of_mem hnw]
      congr 2; refine le_antisymm ((nonnegFinsetMax_le_iff (nonnegFinsetMax_nonneg _ _)).mpr
        fun v hv ↦ ?_) ((nonnegFinsetMax_le_iff (nonnegFinsetMax_nonneg _ _)).mpr fun z hz ↦ ?_)
      · rw [show v - w = v + -w from sub_eq_add_neg v w]
        by_cases hvw : v + -w ∈ latticeCube (0 : Fin d → ℤ) t
        · rw [maTruncWeight_of_mem hvw]
          exact le_nonnegFinsetMax _ (fun u ↦ (max (s * (y' u * ψ u)) 0) ^ α) (Finset.mem_filter.mpr
            ⟨hvw, by simpa using hlo.lt_add_right (-w) (mem_futureLocalBox_iff.mp hv).2⟩)
        · simp only [maTruncWeight_of_notMem hvw, mul_zero, max_self, Real.zero_rpow hα.ne']
          exact nonnegFinsetMax_nonneg _ _
      · obtain ⟨hzC, hlt⟩ := Finset.mem_filter.mp hz
        have hv_mem : z - (-w) ∈ futureLocalBox lo m 0 :=
          mem_futureLocalBox_iff.mpr ⟨mem_latticeCube_iff.mpr fun l ↦ by
            have hzl := mem_latticeCube_iff.mp hzC l; have hwl := mem_latticeCube_iff.mp hnw l
            simp only [Pi.zero_apply, sub_zero, Pi.sub_apply] at hzl hwl ⊢
            exact (abs_sub (z l) ((-w) l)).trans (by omega), hlo.lt_iff_zero_lt_sub.mp hlt⟩
        simpa only [sub_neg_eq_add, add_neg_cancel_right, add_sub_cancel_right,
          maTruncWeight_of_mem hzC] using le_nonnegFinsetMax (futureLocalBox lo m 0)
            (fun v ↦ (max (s * (y' (v + -w) * maTruncWeight ψ t (v - w))) 0) ^ α) hv_mem
    simp_rw [termW, Finset.sum_add_distrib, ← Finset.mul_sum, hsign_tele 1, hsign_tele (-1)]
    simp [maTruncSupCluster_def]
  filter_upwards [hmom_eq ▸ condExp_smul (μ := fieldLaw P Y) W⁻¹
      (fun y' ↦ ∑ w ∈ latticeCube (0 : Fin d → ℤ) (t + m), termW w y')
      (strictFieldInvariantSigma d),
    (condExp_finset_sum_ae (μ := fieldLaw P Y) (m₀ := strictFieldInvariantSigma d)
      (latticeCube 0 (t + m)) fun w _ ↦ hint_termW w).2,
    (condExp_finset_sum_ae (μ := fieldLaw P Y) (m₀ := strictFieldInvariantSigma d)
      (latticeCube 0 (t + m)) (f := fun w y' ↦ termW w (fieldShift d (-w) y')) fun w _ ↦
        (hY.isMeasurePreservingAddAction.measurePreserving (-w)).integrable_comp_of_integrable
          (hint_termW w)).2,
    ae_all_iff.mpr fun w ↦ (condExp_comp_fieldShift_strictFieldInvariantSigma
      hY.isMeasurePreservingAddAction (hint_termW w) (-w)).symm] with y hy1 hy2 hy3 hy4
  simp only [Pi.smul_apply, smul_eq_mul] at hy1
  rw [etaField_def, hy1, hy2, Finset.sum_congr rfl fun w _ ↦ hy4 w, ← hy3,
    show (fun y' ↦ ∑ w ∈ latticeCube (0 : Fin d → ℤ) (t + m),
      termW w (fieldShift d (-w) y')) = maTruncSupCluster ψ α p_ξ t from funext htele,
    integral_maSpectralMeasure_zero hα hp ht m]
  change (W⁻¹ * _) / (W⁻¹ * _) = _; field_simp [hW_pos.ne', ht.ne']

private lemma integrable_maSupCluster (hψα : Summable (fun u ↦ |ψ u| ^ α)) :
    Integrable (maSupCluster ψ α p_ξ) (fieldLaw P Y) ∧
      (∀ t, Integrable (maTruncSupCluster ψ α p_ξ t) (fieldLaw P Y)) ∧
      (∀ t, maTruncSupCluster ψ α p_ξ t ≤ᵐ[fieldLaw P Y] maSupCluster ψ α p_ξ) ∧
      (∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun t : ℕ ↦ maTruncSupCluster ψ α p_ξ t y)
        atTop (𝓝 (maSupCluster ψ α p_ξ y))) := by
  have : IsProbabilityMeasure (fieldLaw P Y) := hY.isProbabilityMeasure_fieldLaw
  have hYα := integrable_abs_rpow_of_integrable_rpow (hY.aemeasurable 0) hα hαγ hYγ
  let dom (y : (Fin d → ℤ) → ℝ) : ℝ≥0∞ := ∑' v : Fin d → ℤ, ENNReal.ofReal (|y v| ^ α * |ψ v| ^ α)
  have hm_abs (v : Fin d → ℤ) : Measurable (fun y : (Fin d → ℤ) → ℝ ↦ ENNReal.ofReal (|y v| ^ α)) :=
    ((continuous_abs.measurable.comp (meas_eval v)).pow_const α).ennreal_ofReal
  have hdom_term (v : Fin d → ℤ) :
      Measurable (fun y : (Fin d → ℤ) → ℝ ↦ ENNReal.ofReal (|y v| ^ α * |ψ v| ^ α)) :=
    (((continuous_abs.measurable.comp (meas_eval v)).pow_const α).mul_const _).ennreal_ofReal
  have hdom_lt : ∫⁻ y, dom y ∂(fieldLaw P Y) < ⊤ := by
    dsimp only [dom]; rw [lintegral_tsum fun v ↦ (hdom_term v).aemeasurable]
    have hterm (v : Fin d → ℤ) : ∫⁻ y, ENNReal.ofReal (|y v| ^ α * |ψ v| ^ α) ∂(fieldLaw P Y) =
        ENNReal.ofReal (|ψ v| ^ α) * ∫⁻ ω, ENNReal.ofReal (|Y 0 ω| ^ α) ∂P := by
      rw [show (fun y : (Fin d → ℤ) → ℝ ↦ ENNReal.ofReal (|y v| ^ α * |ψ v| ^ α)) =
        fun y ↦ ENNReal.ofReal (|ψ v| ^ α) * ENNReal.ofReal (|y v| ^ α) from funext fun _ ↦ by
          rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) α)],
        lintegral_const_mul _ (hm_abs v), fieldLaw_def,
        lintegral_map' (hm_abs v).aemeasurable hY.aemeasurable_fieldMap]
      congr 1; simp_rw [fieldMap_apply]
      exact ((hY.identDistrib_zero v).comp
        ((continuous_abs.measurable.pow_const α).ennreal_ofReal)).lintegral_eq
    simp_rw [hterm, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α) hψα]
      exact ENNReal.ofReal_lt_top) ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)).mp hYα.2)
  have hae_sum : ∀ᵐ y ∂(fieldLaw P Y), Summable (fun v : Fin d → ℤ ↦ |y v| ^ α * |ψ v| ^ α) :=
    (ae_lt_top (by simp_rw [dom, tsum_eq_iSup_sum]; exact Measurable.iSup fun s ↦
      Finset.measurable_sum s fun v _ ↦ hdom_term v) hdom_lt.ne).mono fun _ hy ↦
        (ennreal_tsum_ofReal_lt_top_iff fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α)
          (Real.rpow_nonneg (abs_nonneg _) α)).mp hy
  have hbdd {y : (Fin d → ℤ) → ℝ} (hs : Summable (fun v ↦ |y v| ^ α * |ψ v| ^ α)) (s : ℝ)
      (hsa : |s| = 1) : BddAbove (Set.range fun v ↦ (max (s * (y v * ψ v)) 0) ^ α) ∧
        (⨆ v : Fin d → ℤ, (max (s * (y v * ψ v)) 0) ^ α) ≤ ∑' v, |y v| ^ α * |ψ v| ^ α := by
    have hle (v : Fin d → ℤ) : (max (s * (y v * ψ v)) 0) ^ α ≤ ∑' u, |y u| ^ α * |ψ u| ^ α :=
      ((Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hα.le).trans_eq
        (by rw [abs_mul, hsa, one_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])).trans
        (hs.le_tsum v fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α) (Real.rpow_nonneg (abs_nonneg _) α))
    exact ⟨⟨_, mem_upperBounds.mpr <| by rintro _ ⟨v, rfl⟩; exact hle v⟩, ciSup_le hle⟩
  have hmeas_trunc (t : ℕ) : Measurable (maTruncSupCluster ψ α p_ξ t) :=
    ((measurable_nonnegFinsetMax _ fun v _ ↦ (((meas_eval v).mul_const _).max
      measurable_const).pow_const α).const_mul _).add ((measurable_nonnegFinsetMax _ fun v _ ↦
        ((((meas_eval v).mul_const _).neg).max measurable_const).pow_const α).const_mul _)
  have hae_lim : ∀ᵐ y ∂(fieldLaw P Y),
      Tendsto (fun t : ℕ ↦ maTruncSupCluster ψ α p_ξ t y) atTop (𝓝 (maSupCluster ψ α p_ξ y)) :=
    hae_sum.mono fun _ hs ↦
      ((tendsto_nonnegFinsetMax_latticeCube_ciSup (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) α)
        (by simpa only [one_mul] using (hbdd hs 1 abs_one).1)).const_mul p_ξ).add
        ((tendsto_nonnegFinsetMax_latticeCube_ciSup (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) α)
          (by simpa only [neg_one_mul] using (hbdd hs (-1) (by simp)).1)).const_mul (1 - p_ξ))
  have hae_le (t : ℕ) : maTruncSupCluster ψ α p_ξ t ≤ᵐ[fieldLaw P Y] maSupCluster ψ α p_ξ :=
    hae_sum.mono fun _ hs ↦
      have h1 := by simpa only [one_mul] using (hbdd hs 1 abs_one).1
      have h2 := by simpa only [neg_one_mul] using (hbdd hs (-1) (by simp)).1
      add_le_add (mul_le_mul_of_nonneg_left ((nonnegFinsetMax_le_iff (le_trans
          (Real.rpow_nonneg (le_max_right _ _) α) (le_ciSup h1 0))).mpr fun v _ ↦ le_ciSup h1 v)
          hp.1) (mul_le_mul_of_nonneg_left ((nonnegFinsetMax_le_iff (le_trans
          (Real.rpow_nonneg (le_max_right _ _) α) (le_ciSup h2 0))).mpr fun v _ ↦ le_ciSup h2 v)
          (sub_nonneg.mpr hp.2))
  have hint_sup : Integrable (maSupCluster ψ α p_ξ) (fieldLaw P Y) := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun t ↦ (hmeas_trunc t).aestronglyMeasurable)
      hae_lim, lt_of_le_of_lt (lintegral_mono_ae (hae_sum.mono fun y hs ↦ ?_)) hdom_lt⟩
    have hb1 := by simpa only [one_mul] using hbdd hs 1 abs_one
    have hb2 := by simpa only [neg_one_mul] using hbdd hs (-1) (by simp)
    dsimp only [maSupCluster]
    rw [Real.eNorm_eq_ofReal (add_nonneg (mul_nonneg hp.1 (le_trans (Real.rpow_nonneg
        (le_max_right _ _) α) (le_ciSup hb1.1 0))) (mul_nonneg (sub_nonneg.mpr hp.2)
          (le_trans (Real.rpow_nonneg (le_max_right _ _) α) (le_ciSup hb2.1 0)))),
      show dom y = ENNReal.ofReal (∑' v, |y v| ^ α * |ψ v| ^ α) from (ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α)
          (Real.rpow_nonneg (abs_nonneg _) α)) hs).symm]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hp.1, hp.2, hb1.2, hb2.2])
  exact ⟨hint_sup, fun t ↦ hint_sup.mono' (hmeas_trunc t).aestronglyMeasurable
    ((hae_le t).mono fun y hy ↦ by
      dsimp only [maTruncSupCluster] at hy ⊢
      rwa [Real.norm_of_nonneg (add_nonneg (mul_nonneg hp.1 (nonnegFinsetMax_nonneg _ _))
        (mul_nonneg (sub_nonneg.mpr hp.2) (nonnegFinsetMax_nonneg _ _)))]), hae_le, hae_lim⟩

/-- Section 7 Lemma (repaired for sign-changing `y_v ψ_v`): the iterated limit
`lim_{t → ∞} lim_{m → ∞} η^{t + t₀, m}(y)` equals `maExtremalFunctional (fieldLaw P Y) ψ α p_ξ y`
for `(fieldLaw P Y)`-a.e. `y`. -/
theorem lem_movingAverage_etaLimit (lo : LinearOrder (Fin d → ℤ))
    (hlo : IsTranslationInvariantLinearOrder lo) (hψα : Summable (fun u ↦ |ψ u| ^ α))
    (hpos : 0 < psiRightWeight ψ α p_ξ) {t₀ : ℕ}
    (ht₀_R : ∀ t, 0 < psiRightWeightTrunc ψ α p_ξ (t + t₀)) :
    ∀ᵐ y ∂(fieldLaw P Y),
      Tendsto (fun t : ℕ ↦ limUnder atTop fun m : ℕ ↦
          etaField P Y lo m α (maSpectralMeasure ψ α p_ξ (t + t₀) m) y)
        atTop (𝓝 (maExtremalFunctional (fieldLaw P Y) ψ α p_ξ y)) := by
  have : IsProbabilityMeasure (fieldLaw P Y) := hY.isProbabilityMeasure_fieldLaw
  obtain ⟨hint_sup, hint_trunc, hae_le, hae_lim⟩ :=
    integrable_maSupCluster hY hα hαγ hYγ hp hψα
  have hae_m : ∀ᵐ y ∂(fieldLaw P Y), ∀ t m : ℕ, 2 * (t + t₀) ≤ m →
      etaField P Y lo m α (maSpectralMeasure ψ α p_ξ (t + t₀) m) y =
        (psiRightWeightTrunc ψ α p_ξ (t + t₀))⁻¹ *
          (fieldLaw P Y)[maTruncSupCluster ψ α p_ξ (t + t₀) | strictFieldInvariantSigma d] y :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun m ↦ if hm : 2 * (t + t₀) ≤ m then
      (etaField_maSpectralMeasure_ae_eq hY hα hαγ hYγ hp lo hlo (ht₀_R t) hm).mono fun _ hy _ ↦ hy
    else Eventually.of_forall fun _ h ↦ (hm h).elim
  have hdiff_lim : ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun t : ℕ ↦ (fieldLaw P Y)[fun y' ↦
      maSupCluster ψ α p_ξ y' - maTruncSupCluster ψ α p_ξ (t + t₀) y' |
        strictFieldInvariantSigma d] y) atTop (𝓝 0) :=
    ae_tendsto_condExp_zero_of_antitone (strictFieldInvariantSigma_le d)
      (fun t ↦ hint_sup.sub (hint_trunc (t + t₀)))
      (fun t ↦ (hae_le (t + t₀)).mono fun _ hy ↦ sub_nonneg.mpr hy)
      (fun t ↦ Eventually.of_forall fun _ ↦ sub_le_sub_left (add_le_add
        (mul_le_mul_of_nonneg_left (nonnegFinsetMax_mono (latticeCube_mono (by omega)) _) hp.1)
        (mul_le_mul_of_nonneg_left (nonnegFinsetMax_mono (latticeCube_mono (by omega)) _)
          (sub_nonneg.mpr hp.2))) _)
      (hae_lim.mono fun y' hy' ↦ by
        simpa only [Function.comp_def, sub_self] using
          (tendsto_const_nhds (x := maSupCluster ψ α p_ξ y')).sub
            (hy'.comp (tendsto_add_atTop_nat t₀)))
  filter_upwards [hae_m, hdiff_lim, ae_all_iff.mpr fun t ↦
      condExp_sub (μ := fieldLaw P Y) hint_sup (hint_trunc (t + t₀))
        (strictFieldInvariantSigma d)] with y hym hdl hsub
  simp_rw [show ∀ t : ℕ, limUnder atTop (fun m : ℕ ↦
      etaField P Y lo m α (maSpectralMeasure ψ α p_ξ (t + t₀) m) y) =
      (psiRightWeightTrunc ψ α p_ξ (t + t₀))⁻¹ *
        (fieldLaw P Y)[maTruncSupCluster ψ α p_ξ (t + t₀) | strictFieldInvariantSigma d] y from
    fun t ↦ (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2 * (t + t₀), fun m hm ↦
      (hym t m hm).symm⟩)).limUnder_eq]
  refine (((tendsto_sum_latticeCube_tsum (summable_psiRightTerm hα hp hψα)).comp
      (tendsto_add_atTop_nat t₀)).inv₀ hpos.ne').mul ?_
  have h0 : Tendsto (fun t : ℕ ↦ (fieldLaw P Y)[maSupCluster ψ α p_ξ |
      strictFieldInvariantSigma d] y - (fieldLaw P Y)[fun y' ↦ maSupCluster ψ α p_ξ y' -
        maTruncSupCluster ψ α p_ξ (t + t₀) y' | strictFieldInvariantSigma d] y) atTop
      (𝓝 ((fieldLaw P Y)[maSupCluster ψ α p_ξ | strictFieldInvariantSigma d] y)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x :=
      (fieldLaw P Y)[maSupCluster ψ α p_ξ | strictFieldInvariantSigma d] y)).sub hdl
  exact h0.congr fun t ↦ by
    have hs : (fieldLaw P Y)[fun y' ↦ maSupCluster ψ α p_ξ y' -
        maTruncSupCluster ψ α p_ξ (t + t₀) y' | strictFieldInvariantSigma d] y =
      (fieldLaw P Y)[maSupCluster ψ α p_ξ | strictFieldInvariantSigma d] y -
        (fieldLaw P Y)[maTruncSupCluster ψ α p_ξ (t + t₀) | strictFieldInvariantSigma d] y := hsub t
    linarith

/-- Example 1 Continued (ergodic case): when `Y` is ergodic, `maExtremalFunctional` collapses
a.e. to the constant
`(psiRightWeight ψ α p_ξ)⁻¹ * 𝔼[p_ξ ⨆_v (Y_v ψ_v)_+^α + (1 - p_ξ) ⨆_v (Y_v ψ_v)_-^α]`. -/
theorem movingAverage_ergodic_eta_eq (herg : IsErgodicField P Y)
    (hψα : Summable (fun u ↦ |ψ u| ^ α)) :
    maExtremalFunctional (fieldLaw P Y) ψ α p_ξ =ᵐ[fieldLaw P Y] fun _ ↦
      (psiRightWeight ψ α p_ξ)⁻¹ * ∫ ω, (p_ξ * (⨆ v : Fin d → ℤ, (max (Y v ω * ψ v) 0) ^ α) +
        (1 - p_ξ) * (⨆ v : Fin d → ℤ, (max (-(Y v ω * ψ v)) 0) ^ α)) ∂P := by
  have : IsProbabilityMeasure (fieldLaw P Y) := hY.isProbabilityMeasure_fieldLaw
  have hint := (integrable_maSupCluster hY hα hαγ hYγ hp hψα).1
  have hint_eq : ∫ y, maSupCluster ψ α p_ξ y ∂(fieldLaw P Y) =
      ∫ ω, (p_ξ * (⨆ v : Fin d → ℤ, (max (Y v ω * ψ v) 0) ^ α) +
        (1 - p_ξ) * (⨆ v : Fin d → ℤ, (max (-(Y v ω * ψ v)) 0) ^ α)) ∂P := by
    rw [fieldLaw_def, integral_map hY.aemeasurable_fieldMap
      (fieldLaw_def P Y ▸ hint.aestronglyMeasurable)]
    congr 1; exact funext fun _ ↦ by simp [maSupCluster_def, fieldMap_apply]
  exact (condExp_strictFieldInvariantSigma_ae_eq_integral (fieldLaw P Y)
    (isErgodicField_iff.mp herg) hint).mono fun _ hy ↦ by rw [maExtremalFunctional_def, hy, hint_eq]
end EtaLimit

/-- When `p_ξ = 1`, `maSupCluster` coincides with `⨆ v, (max (y v * ψ v) 0) ^ α`. -/
lemma maSupCluster_one (ψ : (Fin d → ℤ) → ℝ) (α : ℝ) (y : (Fin d → ℤ) → ℝ) :
    maSupCluster ψ α 1 y = ⨆ v : Fin d → ℤ, (max (y v * ψ v) 0) ^ α := by
  simp [maSupCluster_def]

/-- Counterexample showing that pulling `p_ξ · + (1 - p_ξ) ·` inside `⨆_v` in the Section 7 Lemma
and Example 1 Continued strictly underestimates the extremal functional when `p_ξ ∈ (0, 1)` and
`y_v ψ_v` changes sign: for `d = 1`, `α = 1`, `p_ξ = 1 / 2`, `ψ = 1_{0} - 1_{1}`, and `y ≡ 1`,
`maSupCluster ψ 1 (1 / 2) y / psiRightWeight ψ 1 (1 / 2) = 1`, whereas the printed formula
evaluates to `1 / 2`. -/
theorem counterexample_maSupCluster_sign_flip :
    let ψ : (Fin 1 → ℤ) → ℝ := fun u ↦ if u = 0 then 1 else if u = fun _ ↦ 1 then -1 else 0
    let y : (Fin 1 → ℤ) → ℝ := fun _ ↦ 1
    psiRightWeight ψ 1 (1 / 2) = 1 ∧
      maSupCluster ψ 1 (1 / 2) y / psiRightWeight ψ 1 (1 / 2) = 1 ∧
      (⨆ v : Fin 1 → ℤ, ((1 / 2 : ℝ) * (max (y v * ψ v) 0) ^ (1 : ℝ) +
        (1 - 1 / 2) * (max (-(y v * ψ v)) 0) ^ (1 : ℝ))) / psiRightWeight ψ 1 (1 / 2) = 1 / 2 := by
  intro ψ y
  have hne01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; simp at this
  have hW : psiRightWeight ψ 1 (1 / 2) = 1 := by
    rw [psiRightWeight_def, tsum_eq_sum (s := ({(0 : Fin 1 → ℤ), (fun _ ↦ 1)} : Finset _))]
    · rw [Finset.sum_pair hne01]; simp [ψ, hne01.symm]
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [ψ, hu.1, hu.2]
  have hsup {f : (Fin 1 → ℤ) → ℝ} {c : ℝ} {v₀ : Fin 1 → ℤ} (hle : ∀ v, f v ≤ c)
      (heq : f v₀ = c) : (⨆ v, f v) = c := le_antisymm (ciSup_le hle)
    (heq ▸ le_ciSup ⟨c, mem_upperBounds.mpr <| by rintro _ ⟨v, rfl⟩; exact hle v⟩ v₀)
  exact ⟨hW, by rw [maSupCluster_def, hsup (c := (1 : ℝ)) (v₀ := 0) (fun v ↦ by
        dsimp only [y, ψ]; split_ifs <;> norm_num) (by simp [y, ψ]),
      hsup (c := (1 : ℝ)) (v₀ := fun _ ↦ 1) (fun v ↦ by
        dsimp only [y, ψ]; split_ifs <;> norm_num) (by simp [y, ψ, hne01.symm]), hW]; norm_num,
    by rw [hsup (c := (1 / 2 : ℝ)) (v₀ := 0) (fun v ↦ by
        dsimp only [y, ψ]; split_ifs <;> norm_num) (by simp [y, ψ]), hW, div_one]⟩
end ExtremalFunctional

/-- Example 1 Continued (repaired extremal index formula): dividing the ergodic extremal functional
by the Breiman tail factor `𝔼[(Y_0)_+^α] + ((1 - p) / p) * 𝔼[(Y_0)_-^α]` (where
`p = maTailBalance ψ α p_ξ`) yields the repaired extremal index
`θ = 𝔼[p_ξ ⨆_v (Y_v ψ_v)_+^α + (1 - p_ξ) ⨆_v (Y_v ψ_v)_-^α] /`
`(‖ψ‖_α^α * (p * 𝔼[(Y_0)_+^α] + (1 - p) * 𝔼[(Y_0)_-^α]))`. -/
theorem movingAverage_ergodic_extremalIndex_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {Y : (Fin d → ℤ) → Ω → ℝ} {ψ : (Fin d → ℤ) → ℝ} {α p_ξ : ℝ} (hα : 0 < α)
    (hp : p_ξ ∈ Set.Icc (0 : ℝ) 1) (hψα : Summable (fun u ↦ |ψ u| ^ α))
    (hpos : 0 < psiRightWeight ψ α p_ξ) :
    let p := maTailBalance ψ α p_ξ
    let etaConst := (psiRightWeight ψ α p_ξ)⁻¹ *
      ∫ ω, (p_ξ * (⨆ v : Fin d → ℤ, (max (Y v ω * ψ v) 0) ^ α) +
        (1 - p_ξ) * (⨆ v : Fin d → ℤ, (max (-(Y v ω * ψ v)) 0) ^ α)) ∂P
    let breimanFactor := (∫ ω, (max (Y 0 ω) 0) ^ α ∂P) +
      ((1 - p) / p) * (∫ ω, (max (-Y 0 ω) 0) ^ α ∂P)
    etaConst / breimanFactor =
      (∫ ω, (p_ξ * (⨆ v : Fin d → ℤ, (max (Y v ω * ψ v) 0) ^ α) +
        (1 - p_ξ) * (⨆ v : Fin d → ℤ, (max (-(Y v ω * ψ v)) 0) ^ α)) ∂P) /
      (psiAlphaNorm ψ α * (p * (∫ ω, (max (Y 0 ω) 0) ^ α ∂P) +
        (1 - p) * (∫ ω, (max (-Y 0 ω) 0) ^ α ∂P))) := by
  intro p etaConst breimanFactor
  have hN : 0 < psiAlphaNorm ψ α := by
    linarith [psiRightWeight_add_psiLeftWeight hα hp hψα, psiLeftWeight_nonneg ψ α hp]
  have hp_pos : 0 < p := div_pos hpos hN
  dsimp only [etaConst, breimanFactor]
  rw [inv_mul_eq_div, div_div, show psiRightWeight ψ α p_ξ = p * psiAlphaNorm ψ α by
    dsimp only [p]; rw [maTailBalance_def, div_mul_cancel₀ _ hN.ne']]
  congr 1; field_simp [hp_pos.ne']

end Papers.arxiv_2301_10113
