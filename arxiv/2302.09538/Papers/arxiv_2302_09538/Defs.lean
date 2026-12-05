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

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import PaperLib.MeasureTheory.Function.OrliczSpace
public import PaperLib.MeasureTheory.Function.OrliczWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generalized Young Inverses, Global `Δ₂`, and Central Morrey–Orlicz Spaces

Foundational definitions and structural API for Burtseva and Maligranda's paper *A new result on
boundedness of the Riesz potential in central Morrey–Orlicz spaces* (`arXiv:2302.09538`, formalized
in Lean with standard Lean axioms).

## Main declarations

* **Generalized Young inverses**: `youngInv`, `youngInv_def`, `monotone_youngInv`, `youngInv_top`,
  `youngInv_le_of_lt`, `le_of_lt_youngInv`, `youngInv_lt_top_of_ne_top`, `youngInv_pos_of_pos`,
  `apply_youngInv_le`, `le_youngInv_apply`, `youngInv_apply_eq`, `youngInv_ofRealYoung`,
  `youngInv_powerYoung`, `youngInv_mul_le`, `mul_youngInv_le_youngInv_mul`,
  `le_youngInv_mul_youngInv_youngComplement`, `youngInv_mul_youngInv_youngComplement_le_two_mul`.
* **Global `Δ₂`-condition**: `SatisfiesPaperDelta2`, `satisfiesPaperDelta2_iff`,
  `satisfiesPaperDelta2_iff_satisfiesDelta2`, `satisfiesPaperDelta2_youngComplement_iff`,
  `satisfiesPaperDelta2_powerYoung`, `not_satisfiesPaperDelta2_expYoung`,
  `not_satisfiesPaperDelta2_barrierYoung`.
* **Central Morrey–Orlicz spaces**: `centralMorreyBallMeasure`, `centralMorreyBallENorm`,
  `centralMorreyOrliczENorm`, `MemCentralMorreyOrlicz`, threshold characterizations,
  homogeneity/triangle/congruence/monotonicity properties, `λ = 0` identification
  (`memCentralMorreyOrlicz_zero_lam_iff`), and `powerYoung p` identification.

## Source correspondence

Corresponds to `main.tex`, Section 1 (`sec:central`, generalized
inverse, `Δ₂`-condition, and strong central Morrey–Orlicz spaces `M^{Φ,λ}(0)`). Weak spaces and
Lemma 1 live in `Papers.arxiv_2302_09538.WeakAndLemmaOne`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section YoungInverse

/-- The right-continuous generalized inverse of a Young function `Φ : ℝ≥0 → ℝ≥0∞`,
`youngInv Φ v = ⨅ (u : ℝ≥0) (_ : v < Φ u), (u : ℝ≥0∞)`. -/
def youngInv (Φ : ℝ≥0 → ℝ≥0∞) (v : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (u : ℝ≥0) (_ : v < Φ u), (u : ℝ≥0∞)

/-- Definitional unfolding of `youngInv`. -/
theorem youngInv_def (Φ : ℝ≥0 → ℝ≥0∞) (v : ℝ≥0∞) :
    youngInv Φ v = ⨅ (u : ℝ≥0) (_ : v < Φ u), (u : ℝ≥0∞) := rfl

/-- For any profile `Φ : ℝ≥0 → ℝ≥0∞`, `youngInv Φ` is monotone increasing on `ℝ≥0∞`. -/
theorem monotone_youngInv (Φ : ℝ≥0 → ℝ≥0∞) : Monotone (youngInv Φ) :=
  fun _ _ huv ↦ le_iInf₂ fun u hu ↦ iInf₂_le u (huv.trans_lt hu)

/-- At `∞`, the generalized inverse evaluates to `∞`. -/
@[simp]
theorem youngInv_top (Φ : ℝ≥0 → ℝ≥0∞) : youngInv Φ ∞ = ∞ := by
  simp [youngInv_def]

/-- Upper bound: if `v < Φ u`, then `youngInv Φ v ≤ u`. -/
theorem youngInv_le_of_lt {Φ : ℝ≥0 → ℝ≥0∞} {v : ℝ≥0∞} {u : ℝ≥0} (h : v < Φ u) :
    youngInv Φ v ≤ (u : ℝ≥0∞) :=
  iInf₂_le u h

/-- Strict lower-bound elimination: if `(u : ℝ≥0∞) < youngInv Φ v`, then `Φ u ≤ v`. -/
theorem le_of_lt_youngInv {Φ : ℝ≥0 → ℝ≥0∞} {v : ℝ≥0∞} {u : ℝ≥0}
    (h : (u : ℝ≥0∞) < youngInv Φ v) : Φ u ≤ v :=
  not_lt.1 fun hlt ↦ (youngInv_le_of_lt hlt).not_gt h

/-- For a Young function `Φ`, `youngInv Φ v` is finite whenever `v ≠ ∞`. -/
theorem youngInv_lt_top_of_ne_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {v : ℝ≥0∞}
    (hv : v ≠ ∞) : youngInv Φ v < ∞ := by
  obtain ⟨u, hu⟩ := (hΦ.tendsto_atTop.eventually (Ioi_mem_nhds (lt_top_iff_ne_top.2 hv))).exists
  exact (youngInv_le_of_lt hu).trans_lt ENNReal.coe_lt_top

/-- For a Young function `Φ` and any `v : ℝ≥0`, `youngInv Φ v < ∞`. -/
theorem youngInv_coe_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (v : ℝ≥0) :
    youngInv Φ v < ∞ :=
  youngInv_lt_top_of_ne_top hΦ ENNReal.coe_ne_top

/-- For a Young function `Φ` and any `v > 0`, `youngInv Φ v > 0`. -/
theorem youngInv_pos_of_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {v : ℝ≥0∞}
    (hv : 0 < v) : 0 < youngInv Φ v := by
  rcases eq_or_ne v ∞ with rfl | hv_top
  · simp
  · obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
    rcases eq_or_ne (Φ x₁) 0 with h0 | hpos
    · have hle : (x₁ : ℝ≥0∞) ≤ youngInv Φ v := by
        refine le_iInf₂ fun u hu ↦ ENNReal.coe_le_coe.2 ?_
        by_contra hlt
        push Not at hlt
        exact ((hΦ.monotone hlt.le).trans_eq h0).not_gt (hv.trans hu)
      exact (ENNReal.coe_pos.2 hx₁_pos).trans_le hle
    · lift Φ x₁ to ℝ≥0 using hx₁_lt.ne with M hM
      lift v to ℝ≥0 using hv_top with v₀
      have hv₀ : 0 < v₀ := ENNReal.coe_pos.1 hv
      have hM0 : 0 < M := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hpos)
      set θ : ℝ≥0 := min 1 (v₀ / M)
      have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos hv₀ hM0)
      have hθ1 : θ ≤ 1 := min_le_left 1 (v₀ / M)
      have hΦ_le : Φ (θ * x₁) ≤ (v₀ : ℝ≥0∞) := by
        refine (hΦ.map_mul_le hθ1 x₁).trans ?_
        rw [← hM, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        exact (mul_le_mul_of_nonneg_right (min_le_right 1 _) zero_le).trans_eq
          (div_mul_cancel₀ v₀ hM0.ne')
      have hle : ((θ * x₁ : ℝ≥0) : ℝ≥0∞) ≤ youngInv Φ v₀ := by
        refine le_iInf₂ fun u hu ↦ ENNReal.coe_le_coe.2 ?_
        by_contra hlt
        push Not at hlt
        exact ((hΦ.monotone hlt.le).trans hΦ_le).not_gt hu
      exact (ENNReal.coe_pos.2 (mul_pos hθ0 hx₁_pos)).trans_le hle

/-- Left-continuity yields `Φ ((youngInv Φ v).toNNReal) ≤ v` for any Young function `Φ`. -/
theorem apply_youngInv_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (v : ℝ≥0∞) :
    Φ (youngInv Φ v).toNNReal ≤ v := by
  rcases eq_or_ne v ∞ with rfl | hv_top
  · exact le_top
  · have hfin := youngInv_lt_top_of_ne_top hΦ hv_top
    set y : ℝ≥0 := (youngInv Φ v).toNNReal
    have hy_coe : (y : ℝ≥0∞) = youngInv Φ v := ENNReal.coe_toNNReal hfin.ne
    rcases eq_or_ne y 0 with hy0 | hy0
    · rw [hy0, hΦ.map_zero]; exact zero_le
    · have hy_pos : 0 < y := pos_iff_ne_zero.2 hy0
      set uSeq : ℕ → ℝ≥0 := fun k ↦ y * (1 + 1 / ((k : ℝ≥0) + 1))⁻¹
      have hu_lt : ∀ k : ℕ, uSeq k < y := fun k ↦ by
        have h1 : (1 : ℝ≥0) < 1 + 1 / ((k : ℝ≥0) + 1) :=
          lt_add_of_pos_right 1 (by positivity)
        simpa [uSeq] using mul_lt_of_lt_one_right hy_pos (inv_lt_one_of_one_lt₀ h1)
      have hu_le : ∀ k : ℕ, Φ (uSeq k) ≤ v := fun k ↦
        le_of_lt_youngInv (hy_coe ▸ ENNReal.coe_lt_coe.2 (hu_lt k))
      have htend_u : Tendsto uSeq atTop (𝓝[≤] y) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ≥0) + 1))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).inv₀ (by norm_num)
        have hlim : Tendsto uSeq atTop (𝓝 y) := by
          simpa [uSeq] using tendsto_const_nhds.mul hinv
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k ↦ (hu_lt k).le)
      exact isClosed_Iic.mem_of_tendsto ((hΦ.continuousWithinAt_Iic y).tendsto.comp htend_u)
        (Eventually.of_forall hu_le)

/-- For any monotone `Φ : ℝ≥0 → ℝ≥0∞`, `u ≤ youngInv Φ (Φ u)`. -/
theorem le_youngInv_apply {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ) (u : ℝ≥0) :
    (u : ℝ≥0∞) ≤ youngInv Φ (Φ u) :=
  le_iInf₂ fun _ hw ↦ ENNReal.coe_le_coe.2 (not_lt.1 fun h ↦ hw.not_ge (hΦ h.le))

/-- At points where `0 < Φ u < ∞`, `youngInv Φ (Φ u) = u`. -/
theorem youngInv_apply_eq {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {u : ℝ≥0}
    (hpos : 0 < Φ u) (hfin : Φ u < ∞) : youngInv Φ (Φ u) = (u : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_youngInv_apply hΦ.monotone u)
  have hu0 : 0 < u := pos_iff_ne_zero.2 fun h ↦ by simp [h, hΦ.map_zero] at hpos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hlt_u : u < u + ε := lt_add_of_pos_right u hε
  have hlt_Φ : Φ u < Φ (u + ε) := by
    have hθ : u / (u + ε) < 1 := (div_lt_one (hu0.trans hlt_u)).2 hlt_u
    have hsc := hΦ.map_mul_le hθ.le (u + ε)
    rw [div_mul_cancel₀ u (hu0.trans hlt_u).ne'] at hsc
    rcases eq_or_ne (Φ (u + ε)) ∞ with htop' | hfin'
    · exact htop' ▸ hfin
    · have hpos' : Φ (u + ε) ≠ 0 := (hpos.trans_le (hΦ.monotone hlt_u.le)).ne'
      have hmul_lt : ((u / (u + ε) : ℝ≥0) : ℝ≥0∞) * Φ (u + ε) < 1 * Φ (u + ε) :=
        ENNReal.mul_lt_mul_left hpos' hfin' (ENNReal.coe_lt_one_iff.2 hθ)
      rw [one_mul] at hmul_lt
      exact hsc.trans_lt hmul_lt
  exact (youngInv_le_of_lt hlt_Φ).trans_eq (ENNReal.coe_add u ε)

/-- Bridge between `youngInv (ofRealYoung Ψ)` and `MusielakOrliczSeq.OrliczFun.inv`. -/
theorem youngInv_ofRealYoung (Ψ : MusielakOrliczSeq.OrliczFun) (v : ℝ) :
    youngInv (MeasureTheory.ofRealYoung Ψ) (ENNReal.ofReal v) = ENNReal.ofReal (Ψ.inv v) := by
  rcases le_or_gt v 0 with hv | hv
  · rw [ENNReal.ofReal_eq_zero.2 hv, Ψ.inv_of_nonpos hv, ENNReal.ofReal_zero]
    refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hpos : (0 : ℝ≥0∞) < ofRealYoung Ψ ε := by
      rw [ofRealYoung_apply]
      exact ENNReal.ofReal_pos.2 (Ψ.pos_of_pos hε)
    exact youngInv_le_of_lt hpos
  · set y : ℝ≥0 := ⟨Ψ.inv v, Ψ.inv_nonneg v⟩
    have hy_eq : (y : ℝ≥0∞) = ENNReal.ofReal (Ψ.inv v) :=
      (ENNReal.ofReal_eq_coe_nnreal (Ψ.inv_nonneg v)).symm
    rw [← hy_eq]
    have hlt_iff : ∀ u : ℝ≥0,
        ENNReal.ofReal v < ofRealYoung Ψ u ↔ y < u := fun u ↦ by
      have hu_pos_of : ENNReal.ofReal v < ofRealYoung Ψ u → 0 < (u : ℝ) := fun h ↦ by
        by_contra! hu_le
        have hu0 : (u : ℝ) = 0 := le_antisymm hu_le u.coe_nonneg
        rw [ofRealYoung_apply, hu0, Ψ.map_zero, ENNReal.ofReal_zero] at h
        exact (not_lt.2 zero_le) h
      constructor
      · intro hvu
        have hposu := hu_pos_of hvu
        rw [ofRealYoung_apply, ENNReal.ofReal_lt_ofReal_iff (Ψ.pos_of_pos hposu)] at hvu
        rw [← Ψ.apply_inv hv.le] at hvu
        by_contra! huy
        exact hvu.not_ge (Ψ.monotoneOn u.coe_nonneg (Ψ.inv_nonneg v) huy)
      · intro hyu
        have hy_pos : 0 < (y : ℝ) := by
          by_contra! hy0
          have hy_eq0 : Ψ.inv v = 0 := le_antisymm hy0 (Ψ.inv_nonneg v)
          have hv0 := Ψ.apply_inv hv.le
          rw [hy_eq0, Ψ.map_zero] at hv0
          exact hv.not_ge hv0.ge
        have hposu : 0 < (u : ℝ) := hy_pos.trans hyu
        rw [ofRealYoung_apply, ENNReal.ofReal_lt_ofReal_iff (Ψ.pos_of_pos hposu)]
        calc v = Ψ (y : ℝ) := (Ψ.apply_inv hv.le).symm
          _ < Ψ (u : ℝ) := Ψ.strictMonoOn (Ψ.inv_nonneg v) u.coe_nonneg hyu
    refine le_antisymm ?_ (le_iInf₂ fun u hu ↦ ENNReal.coe_le_coe.2 ((hlt_iff u).1 hu).le)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt' : ENNReal.ofReal v < ofRealYoung Ψ (y + ε) :=
      (hlt_iff (y + ε)).2 (lt_add_of_pos_right y hε)
    exact (youngInv_le_of_lt hlt').trans_eq (ENNReal.coe_add y ε)

/-- Coercion version of `youngInv_ofRealYoung` at nonnegative `v : ℝ≥0`. -/
theorem youngInv_ofRealYoung_coe (Ψ : MusielakOrliczSeq.OrliczFun) (v : ℝ≥0) :
    youngInv (MeasureTheory.ofRealYoung Ψ) (v : ℝ≥0∞) =
      ENNReal.ofReal (Ψ.inv (v : ℝ)) := by
  simpa using youngInv_ofRealYoung Ψ (v : ℝ)

/-- Explicit generalized inverse of `powerYoung p` (`1 ≤ p`):
`youngInv (powerYoung p) v = v ^ (1 / p)`. -/
theorem youngInv_powerYoung {p : ℝ} (hp : 1 ≤ p) (v : ℝ≥0∞) :
    youngInv (powerYoung p) v = v ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne v ∞ with rfl | hv_top
  · simp [hp0]
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
      refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hlt' : (0 : ℝ≥0∞) < powerYoung p ε := by
        rw [powerYoung_apply]
        exact ENNReal.rpow_pos (ENNReal.coe_pos.2 hε) ENNReal.coe_ne_top
      exact youngInv_le_of_lt hlt'
    · lift v to ℝ≥0 using hv_top with v₀
      have hlt_iff : ∀ u : ℝ≥0, (v₀ : ℝ≥0∞) < powerYoung p u ↔ v₀ ^ (1 / p) < u := fun u ↦ by
        rw [powerYoung_apply, ← ENNReal.coe_rpow_of_nonneg _ hp0.le, ENNReal.coe_lt_coe]
        constructor
        · intro hvu
          calc v₀ ^ (1 / p) < (u ^ p) ^ (1 / p) := NNReal.rpow_lt_rpow hvu (one_div_pos.2 hp0)
            _ = u := by rw [← NNReal.rpow_mul, mul_one_div_cancel hp0.ne', NNReal.rpow_one]
        · intro hvu
          calc v₀ = (v₀ ^ (1 / p)) ^ p := by
                rw [← NNReal.rpow_mul, one_div_mul_cancel hp0.ne', NNReal.rpow_one]
            _ < u ^ p := NNReal.rpow_lt_rpow hvu hp0
      rw [← ENNReal.coe_rpow_of_nonneg _ (one_div_pos.2 hp0).le]
      refine le_antisymm ?_ (le_iInf₂ fun u hu ↦ ENNReal.coe_le_coe.2 ((hlt_iff u).1 hu).le)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      exact (youngInv_le_of_lt ((hlt_iff (v₀ ^ (1 / p) + ε)).2
        (lt_add_of_pos_right _ hε))).trans_eq (ENNReal.coe_add _ ε)

/-- Sub-homogeneous scaling for `youngInv`: `youngInv Φ (c * v) ≤ c * youngInv Φ v` for `1 ≤ c`. -/
theorem youngInv_mul_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {c : ℝ≥0∞} (hc : 1 ≤ c)
    (v : ℝ≥0∞) : youngInv Φ (c * v) ≤ c * youngInv Φ v := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  rcases eq_or_ne v ∞ with rfl | hv_top
  · simp [ENNReal.mul_top hc0]
  · rcases eq_or_ne c ∞ with rfl | hc_top
    · rcases eq_or_ne v 0 with rfl | hv0
      · rw [mul_zero]
        rcases eq_or_ne (youngInv Φ 0) 0 with h0 | h0
        · rw [h0, mul_zero]
        · rw [ENNReal.top_mul h0]
          exact le_top
      · rw [ENNReal.top_mul (youngInv_pos_of_pos hΦ (pos_iff_ne_zero.2 hv0)).ne']
        exact le_top
    · lift c to ℝ≥0 using hc_top with c₀
      have hc₀_ge1 : 1 ≤ c₀ := ENNReal.coe_le_coe.1 hc
      have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀_ge1
      rw [← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hc₀_pos.ne') ENNReal.coe_ne_top]
      refine le_iInf₂ fun u hu ↦ ?_
      rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hc₀_pos.ne') ENNReal.coe_ne_top]
      have hΦ_scale : (c₀ : ℝ≥0∞) * Φ u ≤ Φ (c₀ * u) := by
        have hsc := hΦ.map_mul_le (inv_le_one_of_one_le₀ hc₀_ge1) (c₀ * u)
        rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul] at hsc
        refine (mul_le_mul_of_nonneg_left hsc zero_le).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hc₀_pos.ne', ENNReal.coe_one, one_mul]
      have hlt : (c₀ : ℝ≥0∞) * v < Φ (c₀ * u) :=
        (ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 hc₀_pos.ne')
          ENNReal.coe_ne_top hu).trans_le hΦ_scale
      exact (youngInv_le_of_lt hlt).trans_eq (ENNReal.coe_mul c₀ u)

/-- Super-homogeneous lower scaling for `youngInv`: `θ * youngInv Φ v ≤ youngInv Φ (θ * v)` for
`0 < θ ≤ 1`. -/
theorem mul_youngInv_le_youngInv_mul {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {θ : ℝ≥0∞}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (v : ℝ≥0∞) :
    θ * youngInv Φ v ≤ youngInv Φ (θ * v) := by
  have hθ_top : θ ≠ ∞ := (hθ1.trans_lt ENNReal.one_lt_top).ne
  have hinv_ge1 : 1 ≤ θ⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by simpa using hθ1)
  have h := youngInv_mul_le hΦ hinv_ge1 (θ * v)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hθ0.ne' hθ_top, one_mul] at h
  exact (ENNReal.mul_le_iff_le_inv hθ0.ne' hθ_top).2 h

/-- Lower Young–complement inverse product bound:
`v ≤ youngInv Φ v * youngInv (youngComplement Φ) v`. -/
theorem le_youngInv_mul_youngInv_youngComplement_ennreal {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (v : ℝ≥0∞) :
    v ≤ youngInv Φ v * youngInv (youngComplement Φ) v := by
  rcases eq_or_ne v ∞ with rfl | hv_top
  · simp
  · lift v to ℝ≥0 using hv_top with u
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hb_fin : youngInv (youngComplement Φ) u < ∞ :=
        youngInv_coe_lt_top hΦ.youngComplement u
      lift youngInv (youngComplement Φ) u to ℝ≥0 using hb_fin.ne with b₀ hb₀
      have hca : ∀ c : ℝ≥0, youngInv Φ u < (c : ℝ≥0∞) →
          (u : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (b₀ : ℝ≥0∞) := by
        intro c hc
        have hc_pos : 0 < c := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hc)
        have hc' : (⨅ w : ℝ≥0, ⨅ (_ : (u : ℝ≥0∞) < Φ w), (w : ℝ≥0∞)) < c := hc
        simp only [iInf_lt_iff, exists_prop] at hc'
        obtain ⟨w, hwu, hwc⟩ := hc'
        have hwc' : w < c := ENNReal.coe_lt_coe.1 hwc
        have hw_pos : 0 < w := pos_iff_ne_zero.2 fun h ↦ by
          rw [h, hΦ.map_zero] at hwu
          exact zero_le.not_gt hwu
        have hcomp_le : youngComplement Φ (u / c) ≤ (u : ℝ≥0∞) := by
          rw [youngComplement_apply, iSup_le_iff]
          intro t
          rcases le_total t c with htc | hct
          · refine tsub_le_self.trans ?_
            rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
            exact (mul_le_mul_of_nonneg_right htc zero_le).trans_eq (mul_div_cancel₀ u hc_pos.ne')
          · have hwt : w / t ≤ 1 := div_le_one_of_le₀ (hwc'.le.trans hct) zero_le
            have hsc := hΦ.map_mul_le hwt t
            rw [div_mul_cancel₀ w (hw_pos.trans_le (hwc'.le.trans hct)).ne'] at hsc
            have hle_Φt : (t : ℝ≥0∞) * ((u / c : ℝ≥0) : ℝ≥0∞) ≤ Φ t := by
              have h1 : t * (u / c) ≤ (t / w) * u := by
                rw [mul_div_assoc', div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_left zero_le hw_pos hwc'.le
              calc (t : ℝ≥0∞) * ((u / c : ℝ≥0) : ℝ≥0∞)
                  = ((t * (u / c) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm
                _ ≤ (((t / w) * u : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h1
                _ = ((t / w : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) := ENNReal.coe_mul _ _
                _ ≤ ((t / w : ℝ≥0) : ℝ≥0∞) * Φ w := mul_le_mul_of_nonneg_left hwu.le zero_le
                _ ≤ ((t / w : ℝ≥0) : ℝ≥0∞) * (((w / t : ℝ≥0) : ℝ≥0∞) * Φ t) :=
                    mul_le_mul_of_nonneg_left hsc zero_le
                _ = Φ t := by
                    rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_div_comm, mul_comm t w,
                      div_self (mul_pos hw_pos (hw_pos.trans_le (hwc'.le.trans hct))).ne',
                      ENNReal.coe_one, one_mul]
            simp [tsub_eq_zero_of_le hle_Φt]
        have huc_le_b : ((u / c : ℝ≥0) : ℝ≥0∞) ≤ (b₀ : ℝ≥0∞) := by
          rw [hb₀]
          refine le_iInf₂ fun r hr ↦ ENNReal.coe_le_coe.2 ?_
          by_contra hlt
          push Not at hlt
          exact ((monotone_youngComplement Φ hlt.le).trans hcomp_le).not_gt hr
        rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
        exact (div_le_iff₀ hc_pos).1 (ENNReal.coe_le_coe.1 huc_le_b) |>.trans_eq (mul_comm _ _)
      have ha_fin : youngInv Φ u < ∞ := youngInv_coe_lt_top hΦ u
      lift youngInv Φ u to ℝ≥0 using ha_fin.ne with a₀ ha₀
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set δ : ℝ≥0 := if b₀ = 0 then 1 else min 1 (ε / b₀)
      have hδ0 : 0 < δ := by
        dsimp [δ]
        split_ifs with hb0
        · exact zero_lt_one
        · exact lt_min zero_lt_one (div_pos hε (pos_iff_ne_zero.2 hb0))
      have hδb : (δ : ℝ≥0∞) * (b₀ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
        dsimp [δ]
        split_ifs with hb0
        · simp [hb0]
        · rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
          exact (mul_le_mul_of_nonneg_right (min_le_right 1 _) zero_le).trans_eq
            (div_mul_cancel₀ _ hb0)
      have hc_lt : (a₀ : ℝ≥0∞) < ((a₀ + δ : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe]
        exact lt_add_of_pos_right a₀ hδ0
      calc (u : ℝ≥0∞) ≤ ((a₀ + δ : ℝ≥0) : ℝ≥0∞) * (b₀ : ℝ≥0∞) := hca (a₀ + δ) (ha₀ ▸ hc_lt)
        _ = (a₀ : ℝ≥0∞) * (b₀ : ℝ≥0∞) + (δ : ℝ≥0∞) * (b₀ : ℝ≥0∞) := by push_cast; ring
        _ ≤ (a₀ : ℝ≥0∞) * (b₀ : ℝ≥0∞) + (ε : ℝ≥0∞) := add_le_add_right hδb _

/-- Lower Young–complement inverse product bound on `ℝ≥0`. -/
theorem le_youngInv_mul_youngInv_youngComplement {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (u : ℝ≥0) : (u : ℝ≥0∞) ≤ youngInv Φ u * youngInv (youngComplement Φ) u :=
  le_youngInv_mul_youngInv_youngComplement_ennreal hΦ (u : ℝ≥0∞)

/-- Upper Young–complement inverse product bound on `ℝ≥0∞`. -/
theorem youngInv_mul_youngInv_youngComplement_le_two_mul_ennreal {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (v : ℝ≥0∞) :
    youngInv Φ v * youngInv (youngComplement Φ) v ≤ 2 * v := by
  rcases eq_or_ne v ∞ with rfl | hv_top
  · simp
  · have ha_fin : youngInv Φ v < ∞ := youngInv_lt_top_of_ne_top hΦ hv_top
    have hb_fin : youngInv (youngComplement Φ) v < ∞ :=
      youngInv_lt_top_of_ne_top hΦ.youngComplement hv_top
    have ha_coe := ENNReal.coe_toNNReal ha_fin.ne
    have hb_coe := ENNReal.coe_toNNReal hb_fin.ne
    calc youngInv Φ v * youngInv (youngComplement Φ) v
        = ((youngInv Φ v).toNNReal : ℝ≥0∞) *
            ((youngInv (youngComplement Φ) v).toNNReal : ℝ≥0∞) := by rw [ha_coe, hb_coe]
      _ ≤ Φ (youngInv Φ v).toNNReal +
            youngComplement Φ (youngInv (youngComplement Φ) v).toNNReal :=
          mul_le_add_youngComplement Φ _ _
      _ ≤ v + v := add_le_add (apply_youngInv_le hΦ v) (apply_youngInv_le hΦ.youngComplement v)
      _ = 2 * v := (two_mul v).symm

/-- Upper Young–complement inverse product bound on `ℝ≥0`. -/
theorem youngInv_mul_youngInv_youngComplement_le_two_mul {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (u : ℝ≥0) : youngInv Φ u * youngInv (youngComplement Φ) u ≤ 2 * (u : ℝ≥0∞) :=
  youngInv_mul_youngInv_youngComplement_le_two_mul_ennreal hΦ (u : ℝ≥0∞)

end YoungInverse

section Delta2Condition

/-- The paper's global `Δ₂`-condition for `Φ : ℝ≥0 → ℝ≥0∞`: `0 < Φ u < ∞` for all `u > 0`, and
there exists `D > 1` with `Φ (2 * u) ≤ D * Φ u` for all `u > 0`. -/
def SatisfiesPaperDelta2 (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  (∀ u : ℝ≥0, 0 < u → 0 < Φ u ∧ Φ u < ∞) ∧
    ∃ D : ℝ≥0, 1 < D ∧ ∀ u : ℝ≥0, 0 < u → Φ (2 * u) ≤ (D : ℝ≥0∞) * Φ u

/-- Equivalence unfolding of `SatisfiesPaperDelta2`. -/
@[simp, grind =]
theorem satisfiesPaperDelta2_iff {Φ : ℝ≥0 → ℝ≥0∞} :
    SatisfiesPaperDelta2 Φ ↔
      (∀ u : ℝ≥0, 0 < u → 0 < Φ u ∧ Φ u < ∞) ∧
        ∃ D : ℝ≥0, 1 < D ∧ ∀ u : ℝ≥0, 0 < u → Φ (2 * u) ≤ (D : ℝ≥0∞) * Φ u :=
  Iff.rfl

/-- Strict positivity on `(0, ∞)` from `SatisfiesPaperDelta2`. -/
theorem SatisfiesPaperDelta2.pos_of_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΔ : SatisfiesPaperDelta2 Φ)
    {u : ℝ≥0} (hu : 0 < u) : 0 < Φ u :=
  (hΔ.1 u hu).1

/-- Finiteness on `(0, ∞)` from `SatisfiesPaperDelta2`. -/
theorem SatisfiesPaperDelta2.lt_top_of_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΔ : SatisfiesPaperDelta2 Φ)
    {u : ℝ≥0} (hu : 0 < u) : Φ u < ∞ :=
  (hΔ.1 u hu).2

/-- Doubling estimate from `SatisfiesPaperDelta2`. -/
theorem SatisfiesPaperDelta2.exists_two_mul_le {Φ : ℝ≥0 → ℝ≥0∞} (hΔ : SatisfiesPaperDelta2 Φ) :
    ∃ D : ℝ≥0, 1 < D ∧ ∀ u : ℝ≥0, 0 < u → Φ (2 * u) ≤ (D : ℝ≥0∞) * Φ u :=
  hΔ.2

/-- Any profile satisfying `SatisfiesPaperDelta2` and `Φ 0 = 0` satisfies `SatisfiesDelta2`. -/
theorem SatisfiesPaperDelta2.satisfiesDelta2_of_map_zero {Φ : ℝ≥0 → ℝ≥0∞}
    (hΔ : SatisfiesPaperDelta2 Φ) (h0 : Φ 0 = 0) : SatisfiesDelta2 Φ := by
  obtain ⟨D, _, hD⟩ := hΔ.2
  rw [satisfiesDelta2_iff]
  refine ⟨D, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp [h0]
  · exact hD t (pos_iff_ne_zero.2 ht)

private lemma satisfiesDelta2_pow_two_mul_aux {Φ : ℝ≥0 → ℝ≥0∞} {K : ℝ≥0}
    (hK : ∀ t : ℝ≥0, Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t) (m : ℕ) (t : ℝ≥0) :
    Φ (2 ^ m * t) ≤ ((K ^ m : ℝ≥0) : ℝ≥0∞) * Φ t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, mul_assoc, pow_succ, ENNReal.coe_mul, mul_assoc]
      exact (ih (2 * t)).trans (mul_le_mul_of_nonneg_left (hK t) zero_le)

/-- For any Young function `Φ`, `SatisfiesPaperDelta2 Φ ↔ SatisfiesDelta2 Φ`. -/
theorem satisfiesPaperDelta2_iff_satisfiesDelta2 {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    SatisfiesPaperDelta2 Φ ↔ SatisfiesDelta2 Φ := by
  refine ⟨fun hΔ ↦ hΔ.satisfiesDelta2_of_map_zero hΦ.map_zero, fun hΔ ↦ ?_⟩
  rw [satisfiesDelta2_iff] at hΔ
  obtain ⟨K, hK⟩ := hΔ
  refine ⟨fun u hu ↦ ⟨?_, ?_⟩, ?_⟩
  · by_contra hle
    have hu0 : Φ u = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
    obtain ⟨m, hm⟩ := exists_nat_ge (x₂ / u)
    have hx₂_le : x₂ ≤ 2 ^ m * u := (div_le_iff₀ hu).1
      (hm.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
    have h0 : Φ x₂ ≤ 0 := by
      refine (hΦ.monotone hx₂_le).trans ((satisfiesDelta2_pow_two_mul_aux hK m u).trans_eq ?_)
      rw [hu0, mul_zero]
    exact hx₂.not_ge h0
  · obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
    obtain ⟨m, hm⟩ := exists_nat_ge (u / x₁)
    have hu_le : u ≤ 2 ^ m * x₁ := (div_le_iff₀ hx₁_pos).1
      (hm.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
    exact ((hΦ.monotone hu_le).trans (satisfiesDelta2_pow_two_mul_aux hK m x₁)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hx₁_lt)
  · refine ⟨max 2 K, one_lt_two.trans_le (le_max_left 2 K), fun u _ ↦ ?_⟩
    exact (hK u).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 (le_max_right 2 K)) zero_le)

/-- Equivalence between `SatisfiesPaperDelta2 (youngComplement Φ)` and
`SatisfiesDelta2 (youngComplement Φ)` for any Young function `Φ`. -/
theorem satisfiesPaperDelta2_youngComplement_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    SatisfiesPaperDelta2 (youngComplement Φ) ↔ SatisfiesDelta2 (youngComplement Φ) :=
  satisfiesPaperDelta2_iff_satisfiesDelta2 hΦ.youngComplement

/-- Positive non-vacuity witness: `powerYoung p` satisfies `SatisfiesPaperDelta2` for `1 ≤ p`. -/
theorem satisfiesPaperDelta2_powerYoung {p : ℝ} (hp : 1 ≤ p) :
    SatisfiesPaperDelta2 (powerYoung p) :=
  (satisfiesPaperDelta2_iff_satisfiesDelta2 (isYoungFunction_powerYoung hp)).2
    (satisfiesDelta2_powerYoung (zero_le_one.trans hp))

/-- Negative witness: `expYoung` fails `SatisfiesPaperDelta2`. -/
theorem not_satisfiesPaperDelta2_expYoung : ¬ SatisfiesPaperDelta2 expYoung :=
  fun h ↦ not_satisfiesDelta2_expYoung
    ((satisfiesPaperDelta2_iff_satisfiesDelta2 isYoungFunction_expYoung).1 h)

/-- Negative witness: `barrierYoung` fails `SatisfiesPaperDelta2`. -/
theorem not_satisfiesPaperDelta2_barrierYoung : ¬ SatisfiesPaperDelta2 barrierYoung :=
  fun h ↦ by simpa using (h.lt_top_of_pos (show (0 : ℝ≥0) < 2 by norm_num))

end Delta2Condition

section CentralMorreyOrlicz

/-- Weighted Lebesgue measure `|B_r| ^ (-λ) • volume.restrict B_r` on `EuclideanSpace ℝ (Fin n)`
for central Morrey–Orlicz spaces. -/
def centralMorreyBallMeasure (n : ℕ) (lam r : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam)) •
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)

/-- Definitional unfolding of `centralMorreyBallMeasure`. -/
theorem centralMorreyBallMeasure_def (n : ℕ) (lam r : ℝ) :
    centralMorreyBallMeasure n lam r =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam)) •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := rfl

/-- When `r ≤ 0`, `centralMorreyBallMeasure` vanishes. -/
@[simp]
theorem centralMorreyBallMeasure_of_nonpos (n : ℕ) (lam : ℝ) {r : ℝ} (hr : r ≤ 0) :
    centralMorreyBallMeasure n lam r = 0 := by
  simp [centralMorreyBallMeasure_def, Metric.ball_eq_empty.2 hr]

/-- At `λ = 0`, `centralMorreyBallMeasure n 0 r` is `volume.restrict (ball 0 r)`. -/
@[simp]
theorem centralMorreyBallMeasure_zero (n : ℕ) (r : ℝ) :
    centralMorreyBallMeasure n 0 r =
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
  simp [centralMorreyBallMeasure_def]

/-- Every `centralMorreyBallMeasure n lam r` is a finite measure. -/
instance isFiniteMeasure_centralMorreyBallMeasure (n : ℕ) (lam r : ℝ) :
    IsFiniteMeasure (centralMorreyBallMeasure n lam r) where
  measure_univ_lt_top := by
    rcases le_or_gt r 0 with hr | hr
    · simp [hr]
    · have hv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
        (Metric.measure_ball_pos volume 0 hr).ne'
      have hv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ∞ :=
        measure_ball_lt_top.ne
      rw [centralMorreyBallMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero hv0 hv_top))
        measure_ball_lt_top

/-- Central Morrey–Orlicz ball seminorm `‖f‖_{Φ, λ, B_r}` on `EuclideanSpace ℝ (Fin n)`. -/
def centralMorreyBallENorm {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : ℝ≥0∞ :=
  eLuxemburgNorm Φ f (centralMorreyBallMeasure n lam r)

/-- Definitional unfolding of `centralMorreyBallENorm`. -/
theorem centralMorreyBallENorm_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyBallENorm Φ lam r f = eLuxemburgNorm Φ f (centralMorreyBallMeasure n lam r) := rfl

/-- When `r ≤ 0`, `centralMorreyBallENorm Φ lam r f = 0`. -/
@[simp]
theorem centralMorreyBallENorm_of_nonpos {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) {r : ℝ} (hr : r ≤ 0) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyBallENorm Φ lam r f = 0 := by
  simp [centralMorreyBallENorm_def, hr]

/-- The ball seminorm of the zero function vanishes whenever `Φ 0 = 0`. -/
@[simp]
theorem centralMorreyBallENorm_zero_of_map_zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Φ 0 = 0) (lam r : ℝ) :
    centralMorreyBallENorm Φ lam r (0 : EuclideanSpace ℝ (Fin n) → E) = 0 :=
  eLuxemburgNorm_zero_of_map_zero hΦ _

/-- Negation invariance of `centralMorreyBallENorm`. -/
@[simp]
theorem centralMorreyBallENorm_neg {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyBallENorm Φ lam r (-f) = centralMorreyBallENorm Φ lam r f :=
  eLuxemburgNorm_neg Φ f _

/-- Scalar homogeneity of `centralMorreyBallENorm` whenever `Φ 0 = 0`. -/
theorem centralMorreyBallENorm_const_smul_of_map_zero {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0)
    (lam r : ℝ) (k : 𝕜) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyBallENorm Φ lam r (k • f) = ‖k‖ₑ * centralMorreyBallENorm Φ lam r f :=
  eLuxemburgNorm_const_smul_of_map_zero hΦ0 k f _

/-- Scalar homogeneity of `centralMorreyBallENorm` for a Young function `Φ`. -/
theorem centralMorreyBallENorm_const_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (lam r : ℝ) (k : 𝕜) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyBallENorm Φ lam r (k • f) = ‖k‖ₑ * centralMorreyBallENorm Φ lam r f :=
  eLuxemburgNorm_const_smul hΦ k f _

/-- Almost-everywhere `nnnorm` congruence invariance of `centralMorreyBallENorm`. -/
theorem centralMorreyBallENorm_congr_nnnorm_ae {n : ℕ} {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), ‖f x‖₊ = ‖g x‖₊) :
    centralMorreyBallENorm Φ lam r f = centralMorreyBallENorm Φ lam r g :=
  eLuxemburgNorm_congr_nnnorm_ae (Measure.ae_smul_measure hfg _)

/-- Almost-everywhere congruence invariance of `centralMorreyBallENorm`. -/
theorem centralMorreyBallENorm_congr_ae {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam r : ℝ} {f g : EuclideanSpace ℝ (Fin n) → E}
    (hfg : f =ᵐ[volume.restrict (Metric.ball 0 r)] g) :
    centralMorreyBallENorm Φ lam r f = centralMorreyBallENorm Φ lam r g :=
  centralMorreyBallENorm_congr_nnnorm_ae (hfg.mono fun _ h ↦ by rw [h])

/-- Almost-everywhere monotonicity of `centralMorreyBallENorm` for monotone `Φ`. -/
theorem centralMorreyBallENorm_mono_ae {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ) {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), ‖f x‖₊ ≤ ‖g x‖₊) :
    centralMorreyBallENorm Φ lam r f ≤ centralMorreyBallENorm Φ lam r g :=
  eLuxemburgNorm_mono_ae hΦ (Measure.ae_smul_measure hfg _)

/-- Triangle inequality for `centralMorreyBallENorm`. -/
theorem centralMorreyBallENorm_add_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r)))
    (hg : AEStronglyMeasurable g (volume.restrict (Metric.ball 0 r))) :
    centralMorreyBallENorm Φ lam r (f + g) ≤
      centralMorreyBallENorm Φ lam r f + centralMorreyBallENorm Φ lam r g :=
  eLuxemburgNorm_add_le hΦ (hf.smul_measure _) (hg.smul_measure _)

/-- Threshold characterization of `centralMorreyBallENorm`. -/
theorem centralMorreyBallENorm_le_coe_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r)))
    {c : ℝ≥0} (hc : 0 < c) :
    centralMorreyBallENorm Φ lam r f ≤ (c : ℝ≥0∞) ↔
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
        ∫⁻ x in Metric.ball 0 r, Φ (‖f x‖₊ / c) ≤ 1 := by
  rw [centralMorreyBallENorm_def, centralMorreyBallMeasure_def,
    eLuxemburgNorm_le_coe_iff hΦ (hf.smul_measure _) hc, lintegral_smul_measure, smul_eq_mul]

/-- Unit-ball characterization of `centralMorreyBallENorm`. -/
theorem centralMorreyBallENorm_le_one_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r))) :
    centralMorreyBallENorm Φ lam r f ≤ 1 ↔
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
        ∫⁻ x in Metric.ball 0 r, Φ ‖f x‖₊ ≤ 1 := by
  simpa using centralMorreyBallENorm_le_coe_iff hΦ hf zero_lt_one

/-- Modular attainment at the ball Luxemburg norm when `0 < centralMorreyBallENorm < ∞`. -/
theorem lintegral_div_centralMorreyBallENorm_le_one {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r)))
    (h0 : centralMorreyBallENorm Φ lam r f ≠ 0)
    (htop : centralMorreyBallENorm Φ lam r f ≠ ∞) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
      ∫⁻ x in Metric.ball 0 r, Φ (‖f x‖₊ / (centralMorreyBallENorm Φ lam r f).toNNReal) ≤ 1 :=
  (centralMorreyBallENorm_le_coe_iff hΦ hf (ENNReal.toNNReal_pos h0 htop)).1
    (ENNReal.coe_toNNReal htop).symm.le

/-- Nullity characterization of `centralMorreyBallENorm` for `r > 0`. -/
theorem centralMorreyBallENorm_eq_zero_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r))) :
    centralMorreyBallENorm Φ lam r f = 0 ↔
      ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), ‖f x‖ = 0 := by
  have hv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 hr).ne'
  have hv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hc0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hv0) hv_top).ne'
  rw [centralMorreyBallENorm_def, centralMorreyBallMeasure_def,
    eLuxemburgNorm_eq_zero_iff hΦ (hf.smul_measure _), Measure.ae_ennreal_smul_measure_iff hc0]

/-- Exact `Lᵖ` identification of `centralMorreyBallENorm (powerYoung p)` for `1 ≤ p`. -/
theorem centralMorreyBallENorm_powerYoung {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (lam r : ℝ) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r))) :
    centralMorreyBallENorm (powerYoung p) lam r f =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam / p) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 r)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_top : (ENNReal.ofReal p) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [centralMorreyBallENorm_def, centralMorreyBallMeasure_def,
    eLuxemburgNorm_powerYoung hp (hf.smul_measure _)]
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  · have hv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 hr).ne'
    have hv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ∞ :=
      measure_ball_lt_top.ne
    have hc0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hv0) hv_top).ne'
    rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, neg_mul, ← div_eq_mul_inv, neg_div]

/-- Global central Morrey–Orlicz seminorm `‖f‖_{M^{Φ,λ}(0)} = ⨆ r > 0, ‖f‖_{Φ, λ, B_r}`. -/
def centralMorreyOrliczENorm {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), centralMorreyBallENorm Φ lam r f

/-- Definitional unfolding of `centralMorreyOrliczENorm`. -/
theorem centralMorreyOrliczENorm_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyOrliczENorm Φ lam f = ⨆ (r : ℝ) (_ : 0 < r), centralMorreyBallENorm Φ lam r f :=
  rfl

/-- Every ball seminorm is bounded by the global central Morrey–Orlicz seminorm (`r > 0`). -/
theorem centralMorreyBallENorm_le_centralMorreyOrliczENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyBallENorm Φ lam r f ≤ centralMorreyOrliczENorm Φ lam f :=
  le_iSup₂ (f := fun r (_ : 0 < r) ↦ centralMorreyBallENorm Φ lam r f) r hr

/-- Characterization of upper bounds on `centralMorreyOrliczENorm`. -/
theorem centralMorreyOrliczENorm_le_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E} {a : ℝ≥0∞} :
    centralMorreyOrliczENorm Φ lam f ≤ a ↔ ∀ r > 0, centralMorreyBallENorm Φ lam r f ≤ a := by
  rw [centralMorreyOrliczENorm_def, iSup₂_le_iff]

/-- The global central Morrey–Orlicz seminorm of `0` vanishes whenever `Φ 0 = 0`. -/
@[simp]
theorem centralMorreyOrliczENorm_zero_of_map_zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Φ 0 = 0) (lam : ℝ) :
    centralMorreyOrliczENorm Φ lam (0 : EuclideanSpace ℝ (Fin n) → E) = 0 := by
  simp [centralMorreyOrliczENorm_def, hΦ]

/-- Negation invariance of `centralMorreyOrliczENorm`. -/
@[simp]
theorem centralMorreyOrliczENorm_neg {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyOrliczENorm Φ lam (-f) = centralMorreyOrliczENorm Φ lam f := by
  simp [centralMorreyOrliczENorm_def]

/-- Scalar homogeneity of `centralMorreyOrliczENorm` whenever `Φ 0 = 0`. -/
theorem centralMorreyOrliczENorm_const_smul_of_map_zero {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0)
    (lam : ℝ) (k : 𝕜) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyOrliczENorm Φ lam (k • f) = ‖k‖ₑ * centralMorreyOrliczENorm Φ lam f := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [centralMorreyOrliczENorm_zero_of_map_zero hΦ0]
  · simp_rw [centralMorreyOrliczENorm_def, centralMorreyBallENorm_const_smul_of_map_zero hΦ0]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    by_cases hr : 0 < r <;> simp [hr]

/-- Scalar homogeneity of `centralMorreyOrliczENorm` for a Young function `Φ`. -/
theorem centralMorreyOrliczENorm_const_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (lam : ℝ) (k : 𝕜) (f : EuclideanSpace ℝ (Fin n) → E) :
    centralMorreyOrliczENorm Φ lam (k • f) = ‖k‖ₑ * centralMorreyOrliczENorm Φ lam f :=
  centralMorreyOrliczENorm_const_smul_of_map_zero hΦ.map_zero lam k f

/-- Almost-everywhere `nnnorm` congruence invariance of `centralMorreyOrliczENorm`. -/
theorem centralMorreyOrliczENorm_congr_nnnorm_ae {n : ℕ} {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂volume, ‖f x‖₊ = ‖g x‖₊) :
    centralMorreyOrliczENorm Φ lam f = centralMorreyOrliczENorm Φ lam g := by
  simp_rw [centralMorreyOrliczENorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦
    centralMorreyBallENorm_congr_nnnorm_ae (ae_restrict_of_ae hfg)

/-- Almost-everywhere congruence invariance of `centralMorreyOrliczENorm`. -/
theorem centralMorreyOrliczENorm_congr_ae {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f g : EuclideanSpace ℝ (Fin n) → E} (hfg : f =ᵐ[volume] g) :
    centralMorreyOrliczENorm Φ lam f = centralMorreyOrliczENorm Φ lam g :=
  centralMorreyOrliczENorm_congr_nnnorm_ae (hfg.mono fun _ h ↦ by rw [h])

/-- Almost-everywhere monotonicity of `centralMorreyOrliczENorm` for monotone `Φ`. -/
theorem centralMorreyOrliczENorm_mono_ae {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ) {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂volume, ‖f x‖₊ ≤ ‖g x‖₊) :
    centralMorreyOrliczENorm Φ lam f ≤ centralMorreyOrliczENorm Φ lam g :=
  iSup₂_mono fun _ _ ↦ centralMorreyBallENorm_mono_ae hΦ (ae_restrict_of_ae hfg)

/-- Triangle inequality for `centralMorreyOrliczENorm`. -/
theorem centralMorreyOrliczENorm_add_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    centralMorreyOrliczENorm Φ lam (f + g) ≤
      centralMorreyOrliczENorm Φ lam f + centralMorreyOrliczENorm Φ lam g :=
  centralMorreyOrliczENorm_le_iff.2 fun _ hr ↦
    (centralMorreyBallENorm_add_le hΦ hf.restrict hg.restrict).trans
      (add_le_add (centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ lam hr f)
        (centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ lam hr g))

/-- Nullity characterization of `centralMorreyOrliczENorm`. -/
theorem centralMorreyOrliczENorm_eq_zero_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    centralMorreyOrliczENorm Φ lam f = 0 ↔ ∀ᵐ x ∂volume, ‖f x‖ = 0 := by
  constructor
  · intro h0
    have hball : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball 0 ((k : ℝ) + 1))), ‖f x‖ = 0 :=
      fun k ↦ (centralMorreyBallENorm_eq_zero_iff hΦ (by positivity) hf.restrict).1
        (nonpos_iff_eq_zero.1 ((centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ lam
          (by positivity) f).trans_eq h0))
    have hUnion :
        (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 (hk.trans (by linarith))⟩
    have hnull : volume {x | ‖f x‖ ≠ 0} = 0 := by
      have hsub : {x | ‖f x‖ ≠ 0} ⊆ ⋃ k : ℕ, Metric.ball 0 ((k : ℝ) + 1) ∩ {x | ‖f x‖ ≠ 0} :=
        fun x hx ↦ by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hUnion ▸ mem_univ x)
          exact mem_iUnion.2 ⟨k, hk, hx⟩
      refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
      refine (tsum_eq_zero_iff.2 fun k ↦ ?_).le
      rw [inter_comm, ← Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet]
      exact ae_iff.1 (hball k)
    exact ae_iff.2 hnull
  · intro hae
    refine nonpos_iff_eq_zero.1 (centralMorreyOrliczENorm_le_iff.2 fun _ hr ↦ ?_)
    exact ((centralMorreyBallENorm_eq_zero_iff hΦ hr hf.restrict).2
      (ae_restrict_of_ae hae)).le

/-- At `λ = 0`, `centralMorreyOrliczENorm Φ 0 f` equals `eLuxemburgNorm Φ f volume`. -/
theorem centralMorreyOrliczENorm_zero_lam {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) :
    centralMorreyOrliczENorm Φ 0 f = eLuxemburgNorm Φ f volume := by
  refine le_antisymm (centralMorreyOrliczENorm_le_iff.2 fun r _ ↦ ?_) ?_
  · rw [centralMorreyBallENorm_def, centralMorreyBallMeasure_zero n r, eLuxemburgNorm_def,
      eLuxemburgNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hle ↦ iInf₂_le_of_le c hc <| iInf_le _ <|
      (setLIntegral_le_lintegral _ _).trans hle
  · rcases eq_or_ne (centralMorreyOrliczENorm Φ 0 f) ∞ with htop | hfin
    · simp [htop]
    · rcases eq_or_ne (centralMorreyOrliczENorm Φ 0 f) 0 with h0 | h0
      · rw [h0, nonpos_iff_eq_zero, eLuxemburgNorm_eq_zero_iff hΦ hf]
        exact (centralMorreyOrliczENorm_eq_zero_iff hΦ hf).1 h0
      · set c : ℝ≥0 := (centralMorreyOrliczENorm Φ 0 f).toNNReal
        have hc0 : 0 < c := ENNReal.toNNReal_pos h0 hfin
        have hc_eq : (c : ℝ≥0∞) = centralMorreyOrliczENorm Φ 0 f := ENNReal.coe_toNNReal hfin
        rw [← hc_eq, eLuxemburgNorm_le_coe_iff hΦ hf hc0]
        have hball : ∀ k : ℕ,
            ∫⁻ x in Metric.ball 0 ((k : ℝ) + 1), Φ (‖f x‖₊ / c) ≤ 1 := fun k ↦ by
          have hk := (centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ 0
            (by positivity : (0 : ℝ) < (k : ℝ) + 1) f).trans_eq hc_eq.symm
          have hk' := (centralMorreyBallENorm_le_coe_iff hΦ hf.restrict hc0).1 hk
          simpa using hk'
        let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k ↦
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)).indicator
            (fun y ↦ Φ (‖f y‖₊ / c))
        have hseq : ∀ k : ℕ, AEMeasurable (g k) volume := fun k ↦
          (hΦ.measurable.comp_aemeasurable
            (hf.nnNorm.aemeasurable.div_const c)).indicator measurableSet_ball
        have hmono : ∀ x, Monotone (fun k : ℕ ↦ g k x) := fun x a b hab ↦ by
          by_cases ha : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((a : ℝ) + 1)
          · have hb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((b : ℝ) + 1) :=
              Metric.ball_subset_ball (by gcongr) ha
            simp [g, ha, hb]
          · simp [g, ha]
        have hsup : ∀ x, (⨆ k : ℕ, g k x) = Φ (‖f x‖₊ / c) := fun x ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
          have hx₀ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k₀ : ℝ) + 1) :=
            mem_ball_zero_iff.2 (hk₀.trans (by linarith))
          refine le_antisymm (iSup_le fun k ↦ indicator_le' (fun _ _ ↦ le_rfl)
            (fun _ _ ↦ zero_le) _) ?_
          exact (le_iSup (fun k : ℕ ↦ g k x) k₀).trans_eq' (by simp [g, hx₀])
        have hmct := lintegral_iSup' hseq (Eventually.of_forall hmono)
        simp_rw [hsup] at hmct
        refine hmct ▸ iSup_le fun k ↦ ?_
        simpa [g, lintegral_indicator measurableSet_ball] using hball k

/-- Exact `Lᵖ` identification of `centralMorreyOrliczENorm (powerYoung p)` for `1 ≤ p`. -/
theorem centralMorreyOrliczENorm_powerYoung {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) :
    centralMorreyOrliczENorm (powerYoung p) lam f =
      ⨆ (r : ℝ) (_ : 0 < r),
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam / p) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 r)) := by
  simp_rw [centralMorreyOrliczENorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦
    centralMorreyBallENorm_powerYoung hp lam r hf.restrict

/-- Membership in the central Morrey–Orlicz space `M^{Φ, λ}(0)`: locally integrable functions on
`ℝ^n` with finite `centralMorreyOrliczENorm Φ lam f`. -/
def MemCentralMorreyOrlicz {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  LocallyIntegrable f volume ∧ centralMorreyOrliczENorm Φ lam f < ∞

/-- Equivalence unfolding of `MemCentralMorreyOrlicz`. -/
@[simp, grind =]
theorem memCentralMorreyOrlicz_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E} :
    MemCentralMorreyOrlicz Φ lam f ↔
      LocallyIntegrable f volume ∧ centralMorreyOrliczENorm Φ lam f < ∞ :=
  Iff.rfl

/-- Every function in `M^{Φ, λ}(0)` is locally integrable. -/
theorem MemCentralMorreyOrlicz.locallyIntegrable {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz Φ lam f) : LocallyIntegrable f volume :=
  hf.1

/-- Every function in `M^{Φ, λ}(0)` is `volume`-a.e. strongly measurable. -/
theorem MemCentralMorreyOrlicz.aestronglyMeasurable {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz Φ lam f) : AEStronglyMeasurable f volume :=
  hf.1.aestronglyMeasurable

/-- Every function in `M^{Φ, λ}(0)` has finite central Morrey–Orlicz seminorm. -/
theorem MemCentralMorreyOrlicz.centralMorreyOrliczENorm_lt_top {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz Φ lam f) : centralMorreyOrliczENorm Φ lam f < ∞ :=
  hf.2

/-- The zero function belongs to `M^{Φ, λ}(0)` for any Young function `Φ`. -/
theorem MemCentralMorreyOrlicz.zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ) :
    MemCentralMorreyOrlicz Φ lam (0 : EuclideanSpace ℝ (Fin n) → E) :=
  ⟨locallyIntegrable_zero, by simp [centralMorreyOrliczENorm_zero_of_map_zero hΦ.map_zero]⟩

/-- Closure of `M^{Φ, λ}(0)` under addition. -/
theorem MemCentralMorreyOrlicz.add {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → E} (hf : MemCentralMorreyOrlicz Φ lam f)
    (hg : MemCentralMorreyOrlicz Φ lam g) : MemCentralMorreyOrlicz Φ lam (f + g) :=
  ⟨hf.1.add hg.1,
    (centralMorreyOrliczENorm_add_le hΦ hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Closure of `M^{Φ, λ}(0)` under negation. -/
theorem MemCentralMorreyOrlicz.neg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz Φ lam f) : MemCentralMorreyOrlicz Φ lam (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Closure of `M^{Φ, λ}(0)` under subtraction. -/
theorem MemCentralMorreyOrlicz.sub {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → E} (hf : MemCentralMorreyOrlicz Φ lam f)
    (hg : MemCentralMorreyOrlicz Φ lam g) : MemCentralMorreyOrlicz Φ lam (f - g) :=
  ⟨hf.1.sub hg.1, by
    simpa only [sub_eq_add_neg] using
      (centralMorreyOrliczENorm_add_le hΦ hf.aestronglyMeasurable
        hg.aestronglyMeasurable.neg).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, by simpa using hg.2⟩)⟩

/-- Closure of `M^{Φ, λ}(0)` under scalar multiplication. -/
theorem MemCentralMorreyOrlicz.const_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {lam : ℝ} (k : 𝕜) {f : EuclideanSpace ℝ (Fin n) → E} (hf : MemCentralMorreyOrlicz Φ lam f) :
    MemCentralMorreyOrlicz Φ lam (k • f) :=
  ⟨hf.1.smul k,
    (centralMorreyOrliczENorm_const_smul hΦ lam k f).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

/-- Almost-everywhere invariance of `MemCentralMorreyOrlicz`. -/
theorem MemCentralMorreyOrlicz.congr_ae {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemCentralMorreyOrlicz Φ lam f) (hfg : f =ᵐ[volume] g) :
    MemCentralMorreyOrlicz Φ lam g :=
  ⟨hf.1.congr hfg, (centralMorreyOrliczENorm_congr_ae hfg.symm).trans_lt hf.2⟩

/-- Almost-everywhere domination in `MemCentralMorreyOrlicz` for monotone `Φ`. -/
theorem MemCentralMorreyOrlicz.mono_ae {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ) {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hg : MemCentralMorreyOrlicz Φ lam g) (hf_meas : AEStronglyMeasurable f volume)
    (hfg : ∀ᵐ x ∂volume, ‖f x‖₊ ≤ ‖g x‖₊) :
    MemCentralMorreyOrlicz Φ lam f :=
  ⟨hg.1.mono_eNorm hf_meas (hfg.mono fun _ h ↦ ENNReal.coe_le_coe.2 h),
    (centralMorreyOrliczENorm_mono_ae hΦ hfg).trans_lt hg.2⟩

private lemma exists_pos_and_coe_le_young {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    ∃ x₂ r : ℝ≥0, 0 < x₂ ∧ 0 < r ∧ (r : ℝ≥0∞) ≤ Φ x₂ := by
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  have hx₂_pos : 0 < x₂ := by
    by_contra! hle
    exact lt_irrefl 0 ((nonpos_iff_eq_zero.1 hle ▸ hΦ.map_zero) ▸ hx₂)
  rcases eq_or_ne (Φ x₂) ∞ with htop | hfin
  · exact ⟨x₂, 1, hx₂_pos, zero_lt_one, htop ▸ le_top⟩
  · lift Φ x₂ to ℝ≥0 using hfin with r hr
    exact ⟨x₂, r, hx₂_pos, ENNReal.coe_pos.1 hx₂, hr.le⟩

/-- At `λ = 0`, membership in `M^{Φ, 0}(0)` coincides with membership in `L^Φ(ℝ^n)`. -/
theorem memCentralMorreyOrlicz_zero_lam_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : EuclideanSpace ℝ (Fin n) → E} :
    MemCentralMorreyOrlicz Φ 0 f ↔ MemOrlicz Φ f volume := by
  constructor
  · rintro ⟨hf_loc, hfin⟩
    rw [memOrlicz_iff]
    refine ⟨hf_loc.aestronglyMeasurable, ?_⟩
    rwa [← centralMorreyOrliczENorm_zero_lam hΦ hf_loc.aestronglyMeasurable]
  · intro hmem
    rw [memOrlicz_iff] at hmem
    obtain ⟨hf_meas, hfin⟩ := hmem
    have hcm_lt : centralMorreyOrliczENorm Φ 0 f < ∞ := by
      rwa [centralMorreyOrliczENorm_zero_lam hΦ hf_meas]
    refine ⟨?_, hcm_lt⟩
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨x₂, r₀, hx₂_pos, hr₀_pos, hr₀_le⟩ := exists_pos_and_coe_le_young hΦ
    have hc_lt : eLuxemburgNorm Φ f volume < ∞ := hfin
    lift eLuxemburgNorm Φ f volume to ℝ≥0 using hc_lt.ne with c hc
    set c' : ℝ≥0 := max 1 c
    have hc'0 : 0 < c' := zero_lt_one.trans_le (le_max_left 1 c)
    have hint : ∫⁻ x, Φ (‖f x‖₊ / c') ≤ 1 :=
      (eLuxemburgNorm_le_coe_iff hΦ hf_meas hc'0).1
        (hc.symm.le.trans (ENNReal.coe_le_coe.2 (le_max_right 1 c)))
    have hpt : ∀ x, ‖f x‖ₑ ≤ (c' : ℝ≥0∞) * (((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / c') +
        (x₂ : ℝ≥0∞)) := fun x ↦ by
      have hdiv : ((‖f x‖₊ / c' : ℝ≥0) : ℝ≥0∞) ≤
          ((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / c') + (x₂ : ℝ≥0∞) := by
        rcases le_total (‖f x‖₊ / c') x₂ with hle | hge
        · exact (ENNReal.coe_le_coe.2 hle).trans le_add_self
        · have hy0 : 0 < ‖f x‖₊ / c' := hx₂_pos.trans_le hge
          have hsc : Φ x₂ ≤ ((x₂ / (‖f x‖₊ / c') : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / c') := by
            simpa [div_mul_cancel₀ x₂ hy0.ne'] using
              hΦ.map_mul_le (div_le_one_of_le₀ hge hy0.le) (‖f x‖₊ / c')
          have h2 : ((‖f x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) * (r₀ : ℝ≥0∞) ≤
              ((‖f x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) *
                (((x₂ / (‖f x‖₊ / c') : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / c')) :=
            mul_le_mul_of_nonneg_left (hr₀_le.trans hsc) zero_le
          have hcancel : (‖f x‖₊ / c' / x₂ : ℝ≥0) * (x₂ / (‖f x‖₊ / c')) = 1 := by
            rw [div_mul_div_cancel₀ hx₂_pos.ne', div_self hy0.ne']
          rw [← ENNReal.coe_mul, ← mul_assoc, ← ENNReal.coe_mul, hcancel, ENNReal.coe_one,
            one_mul] at h2
          have h3 : ((‖f x‖₊ / c' : ℝ≥0) : ℝ≥0∞) ≤
              ((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * (((‖f x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) *
                (r₀ : ℝ≥0∞)) := by
            rw [← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
              show x₂ / r₀ * (‖f x‖₊ / c' / x₂) * r₀ = ‖f x‖₊ / c' by
                field_simp [hx₂_pos.ne', hr₀_pos.ne']]
          exact (h3.trans (mul_le_mul_of_nonneg_left h2 zero_le)).trans le_self_add
      calc ‖f x‖ₑ = (c' : ℝ≥0∞) * ((‖f x‖₊ / c' : ℝ≥0) : ℝ≥0∞) := by
            rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, mul_div_cancel₀ _ hc'0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiv zero_le
    refine IntegrableOn.mono_set ?_ hKR
    refine ⟨hf_meas.restrict, ?_⟩
    have hm1 : AEMeasurable (fun x ↦ Φ (‖f x‖₊ / c')) (volume.restrict (Metric.ball 0 R)) :=
      hΦ.measurable.comp_aemeasurable (hf_meas.restrict.nnNorm.aemeasurable.div_const c')
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((setLIntegral_le_lintegral _ _).trans hint |>.trans_lt ENNReal.one_lt_top),
        ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top⟩)

/-- Negative witness: constant nonzero function on `ℝ^n` (`n > 0`) does not lie in
`M^{t ↦ t, 0}(0)`. -/
theorem not_memCentralMorreyOrlicz_powerYoung_one_const {n : ℕ} (hn : 0 < n) :
    ¬ MemCentralMorreyOrlicz (powerYoung 1) 0 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [memCentralMorreyOrlicz_zero_lam_iff (isYoungFunction_powerYoung le_rfl),
    memOrlicz_iff_orliczModular_lt_top (isYoungFunction_powerYoung le_rfl)
      (satisfiesDelta2_powerYoung zero_le_one)]
  rintro ⟨_, hlt⟩
  simp only [orliczModular_def, nnNorm_one, powerYoung_apply, ENNReal.coe_one, ENNReal.rpow_one,
    lintegral_const, one_mul] at hlt
  have hv0 : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin n))) = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
    set R : ℝ := max 1 (M / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal + 1)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
        volume (univ : Set (EuclideanSpace ℝ (Fin n))) := measure_mono (subset_univ _)
    have hpow : (M : ℝ≥0∞) ≤ (ENNReal.ofReal R) ^ n *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      have h1 : (M : ℝ≥0∞) ≤ ENNReal.ofReal R *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        have hpos_v : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
          ENNReal.toReal_pos hv0.ne' hv_top
        rw [← ENNReal.ofReal_toReal hv_top, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul hR0.le,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR0.le ENNReal.toReal_nonneg)]
        have hleR : (M : ℝ) / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤ R :=
          (lt_add_one _).le.trans (le_max_right _ _)
        exact (div_le_iff₀ hpos_v).1 hleR
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      simpa using pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 hR1) hn
    refine (hpow.trans_eq ?_).trans hball
    have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 hR0
    simpa [finrank_euclideanSpace_fin, ENNReal.ofReal_pow hR0.le] using hhaar.symm
  exact hlt.ne huniv

end CentralMorreyOrlicz

end Papers.arxiv_2302_09538
