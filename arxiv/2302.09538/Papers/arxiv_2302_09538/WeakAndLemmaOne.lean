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

public import Papers.arxiv_2302_09538.Defs
public import TauCeti.MeasureTheory.Integral.RieszPotential

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weak Central Morrey–Orlicz Spaces, Ball Estimates, and the Real Riesz Potential

This module formalizes the distribution function, weak Luxemburg quasi-seminorms, weak central
Morrey–Orlicz spaces `WM^{Φ, λ}(0)`, the ball and Orlicz–Hölder estimates of Lemma 1, and the
real-valued Riesz potential `I_α` together with its bridge to `TauCeti.rieszPotential` (formalized
in Lean with standard Lean axioms).

## Main declarations

* **Distribution function and weak Luxemburg quasi-seminorm**: `distFun`, `distFun_def`,
  `distFun_apply`, `distFun_zero`, `distFun_neg`, `distFun_const_smul`,
  `distFun_congr_nnnorm_ae`, `distFun_mono_ae`, `distFun_add_le`, `weakLuxemburgNorm`,
  `weakLuxemburgNorm_def`, `weakLuxemburgNorm_zero`, `weakLuxemburgNorm_const_smul`,
  `weakLuxemburgNorm_le_coe_iff`, `weakLuxemburgNorm_le_one_iff`, `weakLuxemburgNorm_add_le`,
  `weakLuxemburgNorm_le_eLuxemburgNorm`, `weakLuxemburgNorm_powerYoung`.
* **Weak central Morrey–Orlicz spaces**: `weakCentralMorreyBallENorm`,
  `weakCentralMorreyBallENorm_powerYoung`, `weakCentralMorreyOrliczENorm`,
  `weakCentralMorreyOrliczENorm_zero_lam`, `weakCentralMorreyOrliczENorm_powerYoung`,
  `MemWeakCentralMorreyOrlicz`, `memWeakCentralMorreyOrlicz_zero_lam_iff`,
  `not_memWeakCentralMorreyOrlicz_zero_lam_const_one`, and
  `MemCentralMorreyOrlicz.memWeakCentralMorreyOrlicz`.
* **Ball estimates (Lemma 1)**: `centralMorreyBallENorm_indicator_one`, `lemma1_i`, `lemma1_ii`,
  `lemma1_ii_self`, `lemma1_iii_ball`, `lemma1_iii_global`.
* **Real Riesz potential bridge**: `rieszPotentialReal`, `rieszPotentialReal_def`,
  `enorm_rieszPotentialReal_le`, `rieszPotentialReal_nonneg`,
  `rieszPotentialReal_eq_toReal_rieszPotential`, `rieszPotentialReal_const_smul`,
  `rieszPotentialReal_congr_ae`, `stronglyMeasurable_rieszPotentialReal`,
  `aestronglyMeasurable_rieszPotentialReal`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (weak central Morrey–Orlicz
spaces `WM^{Φ, λ}(0)` and Lemma 1) and Section 2 (definition of the Riesz potential `I_α`).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section DistributionAndWeakLuxemburg

variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- The distribution function `d(f, u) = μ {x | u < ‖f x‖₊}` on `ℝ≥0`. -/
def distFun (f : α → E) (μ : Measure α) (u : ℝ≥0) : ℝ≥0∞ :=
  μ {x | u < ‖f x‖₊}

/-- Definitional unfolding of `distFun`. -/
theorem distFun_def (f : α → E) (μ : Measure α) :
    distFun f μ = fun u : ℝ≥0 ↦ μ {x | u < ‖f x‖₊} := rfl

/-- Pointwise evaluation of `distFun`. -/
@[simp, grind =]
theorem distFun_apply (f : α → E) (μ : Measure α) (u : ℝ≥0) :
    distFun f μ u = μ {x | u < ‖f x‖₊} := rfl

/-- The distribution function of the zero map vanishes identically. -/
theorem distFun_zero (μ : Measure α) (u : ℝ≥0) :
    distFun (0 : α → E) μ u = 0 := by
  simp

/-- The distribution function vanishes on the zero measure. -/
theorem distFun_zero_measure (f : α → E) (u : ℝ≥0) :
    distFun f (0 : Measure α) u = 0 := rfl

/-- Negation invariance of `distFun`. -/
theorem distFun_neg (f : α → E) (μ : Measure α) (u : ℝ≥0) :
    distFun (-f) μ u = distFun f μ u := by
  simp

/-- Scaling property of `distFun` for nonzero scalars `k`. -/
theorem distFun_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] {k : 𝕜} (hk : k ≠ 0)
    (f : α → E) (μ : Measure α) (u : ℝ≥0) :
    distFun (k • f) μ u = distFun f μ (u / ‖k‖₊) := by
  have hk0 : 0 < ‖k‖₊ := nnNorm_pos.2 hk
  simp only [distFun_apply]
  congr 1
  ext x
  simp only [mem_ofPred_eq, Pi.smul_apply, nnNorm_smul]
  exact (div_lt_iff₀' hk0).symm

/-- Almost-everywhere `nnnorm` congruence invariance of `distFun`. -/
theorem distFun_congr_nnnorm_ae {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) (u : ℝ≥0) :
    distFun f μ u = distFun g μ u := by
  simp only [distFun_apply]
  exact measure_congr (hfg.mono fun x hx ↦ by simp only [mem_ofPred_eq]; rw [hx])

/-- Almost-everywhere congruence invariance of `distFun`. -/
theorem distFun_congr_ae {f g : α → E} {μ : Measure α} (hfg : f =ᵐ[μ] g) (u : ℝ≥0) :
    distFun f μ u = distFun g μ u :=
  distFun_congr_nnnorm_ae (hfg.mono fun _ h ↦ by rw [h]) u

/-- Almost-everywhere monotonicity of `distFun`. -/
theorem distFun_mono_ae {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) (u : ℝ≥0) :
    distFun f μ u ≤ distFun g μ u := by
  simp only [distFun_apply]
  exact measure_mono_ae (hfg.mono fun _ hx hux ↦ lt_of_lt_of_le hux hx)

/-- Antitonicity of `distFun f μ` in the level `u`. -/
theorem antitone_distFun (f : α → E) (μ : Measure α) : Antitone (distFun f μ) :=
  fun _ _ huv ↦ measure_mono fun _ hx ↦ huv.trans_lt hx

/-- Shifted subadditivity of the distribution function:
`d(f + g, u₁ + u₂) ≤ d(f, u₁) + d(g, u₂)`. -/
theorem distFun_add_le (f g : α → E) (μ : Measure α) (u₁ u₂ : ℝ≥0) :
    distFun (f + g) μ (u₁ + u₂) ≤ distFun f μ u₁ + distFun g μ u₂ := by
  simp only [distFun_apply]
  refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, Pi.add_apply] at hx
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
  exact hx.not_ge ((nnNorm_add_le (f x) (g x)).trans (add_le_add hnot.1 hnot.2))

/-- The weak Luxemburg quasi-seminorm
`⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∀ u > 0, Φ (u / c) * distFun f μ u ≤ 1), (c : ℝ≥0∞)`. -/
def weakLuxemburgNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∀ u : ℝ≥0, 0 < u → Φ (u / c) * distFun f μ u ≤ 1), (c : ℝ≥0∞)

/-- Definitional unfolding of `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    weakLuxemburgNorm Φ f μ =
      ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∀ u : ℝ≥0, 0 < u → Φ (u / c) * distFun f μ u ≤ 1),
        (c : ℝ≥0∞) := rfl

/-- The weak Luxemburg quasi-seminorm of the zero function vanishes unconditionally. -/
@[simp, grind =]
theorem weakLuxemburgNorm_zero (Φ : ℝ≥0 → ℝ≥0∞) (μ : Measure α) :
    weakLuxemburgNorm Φ (0 : α → E) μ = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, weakLuxemburgNorm_def]
    exact iInf₂_le_of_le c hc (iInf_le _ fun u _ ↦ by simp)

/-- The weak Luxemburg quasi-seminorm vanishes identically on the zero measure. -/
@[simp]
theorem weakLuxemburgNorm_zero_measure (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) :
    weakLuxemburgNorm Φ f (0 : Measure α) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, weakLuxemburgNorm_def]
    exact iInf₂_le_of_le c hc (iInf_le _ fun u _ ↦ by simp)

/-- Negation invariance of `weakLuxemburgNorm`. -/
@[simp, grind =]
theorem weakLuxemburgNorm_neg (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    weakLuxemburgNorm Φ (-f) μ = weakLuxemburgNorm Φ f μ := by
  simp [weakLuxemburgNorm_def]

/-- Scalar homogeneity of `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    (Φ : ℝ≥0 → ℝ≥0∞) (k : 𝕜) (f : α → E) (μ : Measure α) :
    weakLuxemburgNorm Φ (k • f) μ = ‖k‖ₑ * weakLuxemburgNorm Φ f μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hscale : ∀ (k' : 𝕜) (hk' : k' ≠ 0) (g : α → E),
        weakLuxemburgNorm Φ (k' • g) μ ≤ ‖k'‖ₑ * weakLuxemburgNorm Φ g μ := fun k' hk' g ↦ by
      have hk'0 : 0 < ‖k'‖₊ := nnNorm_pos.2 hk'
      have hke0 : ‖k'‖ₑ ≠ 0 := eNorm_ne_zero.2 hk'
      rw [← ENNReal.inv_mul_le_iff hke0 eNorm_ne_top, weakLuxemburgNorm_def, weakLuxemburgNorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hcond ↦ ?_
      have hcond' : ∀ u : ℝ≥0, 0 < u → Φ (u / (‖k'‖₊ * c)) * distFun (k' • g) μ u ≤ 1 := by
        intro u hu
        rw [distFun_const_smul hk' g μ u, ← div_div]
        exact hcond (u / ‖k'‖₊) (div_pos hu hk'0)
      exact (mul_le_mul_of_nonneg_left
        (iInf₂_le_of_le (‖k'‖₊ * c) (mul_pos hk'0 hc) (iInf_le _ hcond')) zero_le).trans_eq (by
          rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
            ENNReal.inv_mul_cancel hke0 eNorm_ne_top, one_mul])
    refine le_antisymm (hscale k hk f) ?_
    exact (inv_smul_smul₀ hk f ▸ mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_ne_zero hk) (k • f)) zero_le).trans_eq
      (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk, eNorm_one, one_mul])

/-- Almost-everywhere `nnnorm` congruence invariance of `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_congr_nnnorm_ae {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E₁} {g : α → E₂}
    {μ : Measure α} (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) :
    weakLuxemburgNorm Φ f μ = weakLuxemburgNorm Φ g μ := by
  have hdist : ∀ u : ℝ≥0, distFun f μ u = distFun g μ u := distFun_congr_nnnorm_ae hfg
  simp_rw [weakLuxemburgNorm_def, hdist]

/-- Almost-everywhere congruence invariance of `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {f g : α → E} {μ : Measure α}
    (hfg : f =ᵐ[μ] g) : weakLuxemburgNorm Φ f μ = weakLuxemburgNorm Φ g μ :=
  weakLuxemburgNorm_congr_nnnorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere monotonicity of `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_mono_ae {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    weakLuxemburgNorm Φ f μ ≤ weakLuxemburgNorm Φ g μ :=
  le_iInf₂ fun c hc ↦ le_iInf fun hg ↦ iInf₂_le_of_le c hc <| iInf_le _ fun u hu ↦
    (mul_le_mul_of_nonneg_left (distFun_mono_ae hfg u) zero_le).trans (hg u hu)

/-- Threshold characterization for `weakLuxemburgNorm` using left-continuity of `Φ`. -/
theorem weakLuxemburgNorm_le_coe_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (f : α → E) (μ : Measure α) {c : ℝ≥0} (hc : 0 < c) :
    weakLuxemburgNorm Φ f μ ≤ (c : ℝ≥0∞) ↔
      ∀ u : ℝ≥0, 0 < u → Φ (u / c) * distFun f μ u ≤ 1 := by
  refine ⟨fun hle u hu ↦ ?_, fun hcond ↦ iInf₂_le_of_le c hc (iInf_le _ hcond)⟩
  set cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n : ℕ, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hseq_le : ∀ n : ℕ, Φ (u / cSeq n) * distFun f μ u ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    simp only [weakLuxemburgNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_cond, hdc⟩ := hlt
    exact (mul_le_mul_of_nonneg_right
      (hΦ.monotone (div_le_div_of_nonneg_left zero_le hd0 (ENNReal.coe_le_coe.1 hdc.le)))
      zero_le).trans (hd_cond u hu)
  have htend_c : Tendsto cSeq atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (c * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [cSeq] using h1
  have hmem : ∀ n : ℕ, u / cSeq n ≤ u / c := fun n ↦
    div_le_div_of_nonneg_left zero_le hc (hc_lt n).le
  have htend_within : Tendsto (fun n : ℕ ↦ u / cSeq n) atTop (𝓝[≤] (u / c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div htend_c hc.ne') (Eventually.of_forall hmem)
  have htend_Φ : Tendsto (fun n : ℕ ↦ Φ (u / cSeq n)) atTop (𝓝 (Φ (u / c))) :=
    (hΦ.continuousWithinAt_Iic (u / c)).tendsto.comp htend_within
  rcases eq_or_ne (distFun f μ u) ∞ with htop | hfin
  · rcases eq_or_ne (Φ (u / c)) 0 with hΦ0 | hΦ0
    · simp [hΦ0]
    · obtain ⟨n, hn⟩ := (htend_Φ.eventually (Ioi_mem_nhds (pos_iff_ne_zero.2 hΦ0))).exists
      have hbad := hseq_le n
      rw [htop, ENNReal.mul_top hn.ne'] at hbad
      exact absurd hbad (not_le.2 ENNReal.one_lt_top)
  · exact isClosed_Iic.mem_of_tendsto (ENNReal.Tendsto.mul_const htend_Φ (Or.inr hfin))
      (Eventually.of_forall hseq_le)

/-- Unit-ball characterization for `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_le_one_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (f : α → E) (μ : Measure α) :
    weakLuxemburgNorm Φ f μ ≤ 1 ↔ ∀ u : ℝ≥0, 0 < u → Φ u * distFun f μ u ≤ 1 := by
  simpa using weakLuxemburgNorm_le_coe_iff hΦ f μ zero_lt_one

/-- Nullity characterization of `weakLuxemburgNorm`. -/
theorem weakLuxemburgNorm_eq_zero_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (f : α → E) (μ : Measure α) :
    weakLuxemburgNorm Φ f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0 := by
  constructor
  · intro h0
    have hdist0 : ∀ u : ℝ≥0, 0 < u → distFun f μ u = 0 := fun u hu ↦ by
      refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      rw [zero_add]
      obtain ⟨t, htM, ht0⟩ := ((ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop ε⁻¹).and
        (eventually_gt_atTop (0 : ℝ≥0))).exists
      have hc : 0 < u / t := div_pos hu ht0
      have hcond := (weakLuxemburgNorm_le_coe_iff hΦ f μ hc).1 (h0 ▸ zero_le) u hu
      rw [div_div_cancel₀ hu.ne'] at hcond
      have hmul : ((ε⁻¹ : ℝ≥0) : ℝ≥0∞) * distFun f μ u ≤ 1 :=
        (mul_le_mul_of_nonneg_right htM.le zero_le).trans hcond
      have hle_inv : distFun f μ u ≤ ((ε⁻¹ : ℝ≥0) : ℝ≥0∞)⁻¹ :=
        ENNReal.le_inv_iff_mul_le.2 (by simpa [mul_comm] using hmul)
      simpa [ENNReal.coe_inv hε.ne'] using hle_inv
    have hnull : μ {x | ‖f x‖ ≠ 0} = 0 := by
      have hsub : {x | ‖f x‖ ≠ 0} ⊆ ⋃ n : ℕ, {x | 1 / ((n : ℝ≥0) + 1) < ‖f x‖₊} := fun x hx ↦ by
        have hx_pos : (0 : ℝ) < ‖f x‖ := (norm_nonneg (f x)).lt_of_ne' hx
        have hx0 : 0 < ‖f x‖₊ := NNReal.coe_pos.1 hx_pos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
        exact mem_iUnion.2 ⟨n, hn⟩
      refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
      refine (tsum_eq_zero_iff.2 fun n ↦ ?_).le
      simpa [distFun_apply] using hdist0 (1 / ((n : ℝ≥0) + 1)) (by positivity)
    exact ae_iff.2 hnull
  · intro hae
    refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
    rw [zero_add, weakLuxemburgNorm_le_coe_iff hΦ f μ hc]
    intro u hu
    have hle : distFun f μ u ≤ 0 := by
      rw [distFun_apply, ← ae_iff.1 hae]
      refine measure_mono fun x hx ↦ ?_
      change u < ‖f x‖₊ at hx
      change ‖f x‖ ≠ 0
      exact ne_of_gt (NNReal.coe_pos.2 (hu.trans hx))
    rw [nonpos_iff_eq_zero.1 hle, mul_zero]
    exact zero_le_one

/-- Quasi-triangle inequality for `weakLuxemburgNorm` with factor `2`. -/
theorem weakLuxemburgNorm_add_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (f g : α → E) (μ : Measure α) :
    weakLuxemburgNorm Φ (f + g) μ ≤ 2 * (weakLuxemburgNorm Φ f μ + weakLuxemburgNorm Φ g μ) := by
  have hzero : ∀ {u v : α → E}, weakLuxemburgNorm Φ u μ = 0 →
      weakLuxemburgNorm Φ (u + v) μ = weakLuxemburgNorm Φ v μ := by
    intro u v hu0
    refine weakLuxemburgNorm_congr_nnnorm_ae ?_
    filter_upwards [(weakLuxemburgNorm_eq_zero_iff hΦ u μ).1 hu0] with x hx
    ext
    simp only [Pi.add_apply, coe_nnNorm]
    exact le_antisymm ((norm_add_le _ _).trans_eq (by rw [hx, zero_add]))
      (by simpa [hx] using norm_sub_le (u x + v x) (u x))
  rcases eq_or_ne (weakLuxemburgNorm Φ f μ) ∞ with hftop | hffin
  · simp [hftop]
  rcases eq_or_ne (weakLuxemburgNorm Φ g μ) ∞ with hgtop | hgfin
  · simp [hgtop]
  rcases eq_or_ne (weakLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · rw [hf0, zero_add, hzero hf0]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  rcases eq_or_ne (weakLuxemburgNorm Φ g μ) 0 with hg0 | hg0
  · rw [hg0, add_zero, add_comm f g, hzero hg0]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  lift weakLuxemburgNorm Φ f μ to ℝ≥0 using hffin with a ha
  lift weakLuxemburgNorm Φ g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  have hc0 : 0 < 2 * (a + b) := mul_pos two_pos hab0
  have hcond_f := (weakLuxemburgNorm_le_coe_iff hΦ f μ ha0).1 ha.symm.le
  have hcond_g := (weakLuxemburgNorm_le_coe_iff hΦ g μ hb0).1 hb.symm.le
  rw [← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
    weakLuxemburgNorm_le_coe_iff hΦ (f + g) μ hc0]
  intro u hu
  set u₁ : ℝ≥0 := (a / (a + b)) * u
  set u₂ : ℝ≥0 := (b / (a + b)) * u
  have hu₁ : 0 < u₁ := mul_pos (div_pos ha0 hab0) hu
  have hu₂ : 0 < u₂ := mul_pos (div_pos hb0 hab0) hu
  have hu_sum : u₁ + u₂ = u := by
    dsimp [u₁, u₂]
    rw [← add_mul, ← add_div, div_self hab0.ne', one_mul]
  have hu₁_div : u₁ / a = u / (a + b) := by
    dsimp [u₁]
    rw [div_mul_eq_mul_div, div_div, mul_comm (a + b) a, ← div_div, mul_div_cancel_left₀ _ ha0.ne']
  have hu₂_div : u₂ / b = u / (a + b) := by
    dsimp [u₂]
    rw [div_mul_eq_mul_div, div_div, mul_comm (a + b) b, ← div_div, mul_div_cancel_left₀ _ hb0.ne']
  have hhalf_le : (2⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ one_le_two
  have hΦ_half : Φ (u / (2 * (a + b))) ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Φ (u / (a + b)) := by
    rw [show u / (2 * (a + b)) = 2⁻¹ * (u / (a + b)) by
      rw [div_mul_eq_div_div_swap, div_eq_inv_mul]]
    exact hΦ.map_mul_le hhalf_le _
  have hdist : distFun (f + g) μ u ≤ distFun f μ u₁ + distFun g μ u₂ :=
    hu_sum ▸ distFun_add_le f g μ u₁ u₂
  calc Φ (u / (2 * (a + b))) * distFun (f + g) μ u
      ≤ (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Φ (u / (a + b))) * (distFun f μ u₁ + distFun g μ u₂) :=
        mul_le_mul' hΦ_half hdist
    _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
          (Φ (u₁ / a) * distFun f μ u₁ + Φ (u₂ / b) * distFun g μ u₂) := by
        rw [hu₁_div, hu₂_div, mul_assoc, mul_add]
    _ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcond_f u₁ hu₁) (hcond_g u₂ hu₂)) zero_le
    _ = 1 := by
        rw [one_add_one_eq_two, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Weak Luxemburg quasi-seminorm is dominated by the Luxemburg seminorm (via Markov's
inequality). -/
theorem weakLuxemburgNorm_le_eLuxemburgNorm {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    weakLuxemburgNorm Φ f μ ≤ eLuxemburgNorm Φ f μ := by
  rw [weakLuxemburgNorm_def, eLuxemburgNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hmod ↦ iInf₂_le_of_le c hc <| iInf_le _ fun u _ ↦ ?_
  have hmeas : AEMeasurable (fun x ↦ Φ (‖f x‖₊ / c)) μ :=
    hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const c)
  have hsub : {x | u < ‖f x‖₊} ⊆ {x | Φ (u / c) ≤ Φ (‖f x‖₊ / c)} := fun x (hx : u < ‖f x‖₊) ↦
    hΦ.monotone (div_le_div_of_nonneg_right hx.le zero_le)
  calc Φ (u / c) * distFun f μ u
      ≤ Φ (u / c) * μ {x | Φ (u / c) ≤ Φ (‖f x‖₊ / c)} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ ≤ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ := mul_meas_ge_le_lintegral₀ hmeas (Φ (u / c))
    _ ≤ 1 := hmod

/-- Exact power-case identification of `weakLuxemburgNorm (powerYoung p)` for `1 ≤ p`. -/
theorem weakLuxemburgNorm_powerYoung {p : ℝ} (hp : 1 ≤ p) (f : α → E) (μ : Measure α) :
    weakLuxemburgNorm (powerYoung p) f μ =
      ⨆ (u : ℝ≥0), (u : ℝ≥0∞) * distFun f μ u ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set S : ℝ≥0∞ := ⨆ (u : ℝ≥0), (u : ℝ≥0∞) * distFun f μ u ^ p⁻¹
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      ((∀ u : ℝ≥0, 0 < u → powerYoung p (u / c) * distFun f μ u ≤ 1) ↔ S ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hcp0 : (c : ℝ≥0∞) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc) ENNReal.coe_ne_top).ne'
    have hcp_top : (c : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
    have hterm : ∀ {u : ℝ≥0}, 0 < u →
        (powerYoung p (u / c) * distFun f μ u ≤ 1 ↔
          (u : ℝ≥0∞) * distFun f μ u ^ p⁻¹ ≤ (c : ℝ≥0∞)) := by
      intro u hu
      have hu0 : (u : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hu.ne'
      have h1 : powerYoung p (u / c) * distFun f μ u ≤ 1 ↔
          (u : ℝ≥0∞) ^ p * distFun f μ u ≤ (c : ℝ≥0∞) ^ p := by
        rw [powerYoung_apply, ENNReal.coe_div hc.ne', ENNReal.div_rpow_of_nonneg _ _ hp0.le,
          div_eq_mul_inv, mul_comm ((u : ℝ≥0∞) ^ p), mul_assoc,
          ENNReal.inv_mul_le_iff hcp0 hcp_top, mul_one]
      have h2 : (u : ℝ≥0∞) ^ p * distFun f μ u ≤ (c : ℝ≥0∞) ^ p ↔
          distFun f μ u ≤ ((c : ℝ≥0∞) / (u : ℝ≥0∞)) ^ p := by
        rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.rpow_pos (ENNReal.coe_pos.2 hu) ENNReal.coe_ne_top).ne')
          (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)), mul_comm]
      have h3 : distFun f μ u ≤ ((c : ℝ≥0∞) / (u : ℝ≥0∞)) ^ p ↔
          distFun f μ u ^ p⁻¹ ≤ (c : ℝ≥0∞) / (u : ℝ≥0∞) :=
        (ENNReal.rpow_inv_le_iff hp0).symm
      have h4 : distFun f μ u ^ p⁻¹ ≤ (c : ℝ≥0∞) / (u : ℝ≥0∞) ↔
          (u : ℝ≥0∞) * distFun f μ u ^ p⁻¹ ≤ (c : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hu0) (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact h1.trans (h2.trans (h3.trans h4))
    simp only [S, iSup_le_iff]
    refine ⟨fun h u ↦ ?_, fun h u hu ↦ (hterm hu).2 (h u)⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hterm (pos_iff_ne_zero.2 hu)).1 (h u (pos_iff_ne_zero.2 hu))
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_) ?_
  · have hc : 0 < S.toNNReal + ε := add_pos_of_nonneg_of_pos zero_le hε
    rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add,
      weakLuxemburgNorm_le_coe_iff (isYoungFunction_powerYoung hp) f μ hc]
    exact (hcond hc).2 <|
      (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add
  · refine iSup_le fun u ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
      have hc : 0 < (weakLuxemburgNorm (powerYoung p) f μ).toNNReal + ε :=
        add_pos_of_nonneg_of_pos zero_le hε
      rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
      have hle : weakLuxemburgNorm (powerYoung p) f μ ≤
          (((weakLuxemburgNorm (powerYoung p) f μ).toNNReal + ε : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal hlt.ne]
        exact le_self_add
      have hS := (hcond hc).1
        ((weakLuxemburgNorm_le_coe_iff (isYoungFunction_powerYoung hp) f μ hc).1 hle)
      exact (le_iSup (fun v : ℝ≥0 ↦ (v : ℝ≥0∞) * distFun f μ v ^ p⁻¹) u).trans hS

end DistributionAndWeakLuxemburg

section WeakCentralMorreyOrlicz

/-- Weak central Morrey–Orlicz ball quasi-seminorm `‖f‖_{Φ, λ, B_r, ∞}` on
`EuclideanSpace ℝ (Fin n)`. -/
def weakCentralMorreyBallENorm {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : ℝ≥0∞ :=
  weakLuxemburgNorm Φ f (centralMorreyBallMeasure n lam r)

/-- Definitional unfolding of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r f =
      weakLuxemburgNorm Φ f (centralMorreyBallMeasure n lam r) := rfl

/-- When `r ≤ 0`, `weakCentralMorreyBallENorm Φ lam r f = 0`. -/
@[simp]
theorem weakCentralMorreyBallENorm_of_nonpos {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) {r : ℝ} (hr : r ≤ 0) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r f = 0 := by
  simp [weakCentralMorreyBallENorm_def, hr]

/-- The weak ball quasi-seminorm of `0` vanishes unconditionally. -/
@[simp]
theorem weakCentralMorreyBallENorm_zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) :
    weakCentralMorreyBallENorm Φ lam r (0 : EuclideanSpace ℝ (Fin n) → E) = 0 :=
  weakLuxemburgNorm_zero Φ _

/-- Negation invariance of `weakCentralMorreyBallENorm`. -/
@[simp]
theorem weakCentralMorreyBallENorm_neg {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r (-f) = weakCentralMorreyBallENorm Φ lam r f :=
  weakLuxemburgNorm_neg Φ f _

/-- Scalar homogeneity of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_const_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (Φ : ℝ≥0 → ℝ≥0∞)
    (lam r : ℝ) (k : 𝕜) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r (k • f) = ‖k‖ₑ * weakCentralMorreyBallENorm Φ lam r f :=
  weakLuxemburgNorm_const_smul Φ k f _

/-- Almost-everywhere `nnnorm` congruence invariance of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_congr_nnnorm_ae {n : ℕ} {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), ‖f x‖₊ = ‖g x‖₊) :
    weakCentralMorreyBallENorm Φ lam r f = weakCentralMorreyBallENorm Φ lam r g :=
  weakLuxemburgNorm_congr_nnnorm_ae (Measure.ae_smul_measure hfg _)

/-- Almost-everywhere congruence invariance of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_congr_ae {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam r : ℝ} {f g : EuclideanSpace ℝ (Fin n) → E}
    (hfg : f =ᵐ[volume.restrict (Metric.ball 0 r)] g) :
    weakCentralMorreyBallENorm Φ lam r f = weakCentralMorreyBallENorm Φ lam r g :=
  weakCentralMorreyBallENorm_congr_nnnorm_ae (hfg.mono fun _ h ↦ by rw [h])

/-- Almost-everywhere monotonicity of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_mono_ae {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), ‖f x‖₊ ≤ ‖g x‖₊) :
    weakCentralMorreyBallENorm Φ lam r f ≤ weakCentralMorreyBallENorm Φ lam r g :=
  weakLuxemburgNorm_mono_ae (Measure.ae_smul_measure hfg _)

/-- On positive levels `u > 0`, the restricted-ball distribution function agrees with the
distribution function of `χ_{B_r} f`. -/
theorem distFun_restrict_ball_eq_indicator {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin n) → E) (r : ℝ) {u : ℝ≥0} (hu : 0 < u) :
    distFun f (volume.restrict (Metric.ball 0 r)) u =
      distFun ((Metric.ball 0 r).indicator f) volume u := by
  rw [distFun_apply, distFun_apply, Measure.restrict_apply' measurableSet_ball]
  congr 1
  ext x
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  · simp [hx]
  · simp [hx, hu.not_gt]

/-- Threshold characterization of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_le_coe_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    (f : EuclideanSpace ℝ (Fin n) → E) {c : ℝ≥0} (hc : 0 < c) :
    weakCentralMorreyBallENorm Φ lam r f ≤ (c : ℝ≥0∞) ↔
      ∀ u : ℝ≥0, 0 < u →
        Φ (u / c) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
          distFun f (volume.restrict (Metric.ball 0 r)) u) ≤ 1 := by
  rw [weakCentralMorreyBallENorm_def, weakLuxemburgNorm_le_coe_iff hΦ]
  · simp_rw [distFun_apply, centralMorreyBallMeasure_def, smul_apply, smul_eq_mul]
  · exact hc

/-- Unit-ball characterization of `weakCentralMorreyBallENorm`. -/
theorem weakCentralMorreyBallENorm_le_one_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r f ≤ 1 ↔
      ∀ u : ℝ≥0, 0 < u →
        Φ u * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
          distFun f (volume.restrict (Metric.ball 0 r)) u) ≤ 1 := by
  simpa using weakCentralMorreyBallENorm_le_coe_iff hΦ f zero_lt_one

/-- Quasi-triangle inequality for `weakCentralMorreyBallENorm` with factor `2`. -/
theorem weakCentralMorreyBallENorm_add_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ}
    (f g : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r (f + g) ≤
      2 * (weakCentralMorreyBallENorm Φ lam r f + weakCentralMorreyBallENorm Φ lam r g) :=
  weakLuxemburgNorm_add_le hΦ f g _

/-- Nullity characterization of `weakCentralMorreyBallENorm` for `r > 0`. -/
theorem weakCentralMorreyBallENorm_eq_zero_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r f = 0 ↔
      ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), ‖f x‖ = 0 := by
  have hv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 hr).ne'
  have hv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hc0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hv0) hv_top).ne'
  rw [weakCentralMorreyBallENorm_def, centralMorreyBallMeasure_def,
    weakLuxemburgNorm_eq_zero_iff hΦ, Measure.ae_ennreal_smul_measure_iff hc0]

/-- Weak ball quasi-seminorm is dominated by the strong ball seminorm. -/
theorem weakCentralMorreyBallENorm_le_centralMorreyBallENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam r : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r))) :
    weakCentralMorreyBallENorm Φ lam r f ≤ centralMorreyBallENorm Φ lam r f :=
  weakLuxemburgNorm_le_eLuxemburgNorm hΦ (hf.smul_measure _)

/-- Exact power-case identification of `weakCentralMorreyBallENorm (powerYoung p)` for `1 ≤ p`. -/
theorem weakCentralMorreyBallENorm_powerYoung {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (lam r : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm (powerYoung p) lam r f =
      ⨆ (u : ℝ≥0), (u : ℝ≥0∞) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
          distFun f (volume.restrict (Metric.ball 0 r)) u) ^ p⁻¹ := by
  rw [weakCentralMorreyBallENorm_def, weakLuxemburgNorm_powerYoung hp]
  refine iSup_congr fun u ↦ ?_
  simp only [distFun_apply, centralMorreyBallMeasure_def, smul_apply, smul_eq_mul]

/-- Global weak central Morrey–Orlicz quasi-seminorm
`‖f‖_{WM^{Φ, λ}(0)} = ⨆ r > 0, ‖f‖_{Φ, λ, B_r, ∞}`. -/
def weakCentralMorreyOrliczENorm {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), weakCentralMorreyBallENorm Φ lam r f

/-- Definitional unfolding of `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_def {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm Φ lam f =
      ⨆ (r : ℝ) (_ : 0 < r), weakCentralMorreyBallENorm Φ lam r f := rfl

/-- Every weak ball quasi-seminorm is bounded by `weakCentralMorreyOrliczENorm` (`r > 0`). -/
theorem weakCentralMorreyBallENorm_le_weakCentralMorreyOrliczENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyBallENorm Φ lam r f ≤ weakCentralMorreyOrliczENorm Φ lam f :=
  le_iSup₂ (f := fun r (_ : 0 < r) ↦ weakCentralMorreyBallENorm Φ lam r f) r hr

/-- Characterization of upper bounds on `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_le_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E} {a : ℝ≥0∞} :
    weakCentralMorreyOrliczENorm Φ lam f ≤ a ↔
      ∀ r > 0, weakCentralMorreyBallENorm Φ lam r f ≤ a := by
  rw [weakCentralMorreyOrliczENorm_def, iSup₂_le_iff]

/-- The global weak central Morrey–Orlicz quasi-seminorm of `0` vanishes unconditionally. -/
@[simp]
theorem weakCentralMorreyOrliczENorm_zero {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) :
    weakCentralMorreyOrliczENorm Φ lam (0 : EuclideanSpace ℝ (Fin n) → E) = 0 := by
  simp [weakCentralMorreyOrliczENorm_def]

/-- Negation invariance of `weakCentralMorreyOrliczENorm`. -/
@[simp]
theorem weakCentralMorreyOrliczENorm_neg {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm Φ lam (-f) = weakCentralMorreyOrliczENorm Φ lam f := by
  simp [weakCentralMorreyOrliczENorm_def]

/-- Scalar homogeneity of `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_const_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (Φ : ℝ≥0 → ℝ≥0∞)
    (lam : ℝ) (k : 𝕜) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm Φ lam (k • f) =
      ‖k‖ₑ * weakCentralMorreyOrliczENorm Φ lam f := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp_rw [weakCentralMorreyOrliczENorm_def, weakCentralMorreyBallENorm_const_smul]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    by_cases hr : 0 < r <;> simp [hr]

/-- Almost-everywhere `nnnorm` congruence invariance of `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_congr_nnnorm_ae {n : ℕ} {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂volume, ‖f x‖₊ = ‖g x‖₊) :
    weakCentralMorreyOrliczENorm Φ lam f = weakCentralMorreyOrliczENorm Φ lam g := by
  simp_rw [weakCentralMorreyOrliczENorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦
    weakCentralMorreyBallENorm_congr_nnnorm_ae (ae_restrict_of_ae hfg)

/-- Almost-everywhere congruence invariance of `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_congr_ae {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f g : EuclideanSpace ℝ (Fin n) → E} (hfg : f =ᵐ[volume] g) :
    weakCentralMorreyOrliczENorm Φ lam f = weakCentralMorreyOrliczENorm Φ lam g :=
  weakCentralMorreyOrliczENorm_congr_nnnorm_ae (hfg.mono fun _ h ↦ by rw [h])

/-- Almost-everywhere monotonicity of `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_mono_ae {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hfg : ∀ᵐ x ∂volume, ‖f x‖₊ ≤ ‖g x‖₊) :
    weakCentralMorreyOrliczENorm Φ lam f ≤ weakCentralMorreyOrliczENorm Φ lam g :=
  iSup₂_mono fun _ _ ↦ weakCentralMorreyBallENorm_mono_ae (ae_restrict_of_ae hfg)

/-- Quasi-triangle inequality for `weakCentralMorreyOrliczENorm` with factor `2`. -/
theorem weakCentralMorreyOrliczENorm_add_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    (f g : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm Φ lam (f + g) ≤
      2 * (weakCentralMorreyOrliczENorm Φ lam f + weakCentralMorreyOrliczENorm Φ lam g) :=
  weakCentralMorreyOrliczENorm_le_iff.2 fun _ hr ↦
    (weakCentralMorreyBallENorm_add_le hΦ f g).trans <|
      mul_le_mul_of_nonneg_left
        (add_le_add (weakCentralMorreyBallENorm_le_weakCentralMorreyOrliczENorm Φ lam hr f)
          (weakCentralMorreyBallENorm_le_weakCentralMorreyOrliczENorm Φ lam hr g))
        zero_le

/-- Nullity characterization of `weakCentralMorreyOrliczENorm`. -/
theorem weakCentralMorreyOrliczENorm_eq_zero_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm Φ lam f = 0 ↔ ∀ᵐ x ∂volume, ‖f x‖ = 0 := by
  constructor
  · intro h0
    have hball : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball 0 ((k : ℝ) + 1))), ‖f x‖ = 0 :=
      fun k ↦ (weakCentralMorreyBallENorm_eq_zero_iff hΦ (by positivity) f).1
        (nonpos_iff_eq_zero.1 ((weakCentralMorreyBallENorm_le_weakCentralMorreyOrliczENorm Φ lam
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
    refine nonpos_iff_eq_zero.1 (weakCentralMorreyOrliczENorm_le_iff.2 fun _ hr ↦ ?_)
    exact ((weakCentralMorreyBallENorm_eq_zero_iff hΦ hr f).2 (ae_restrict_of_ae hae)).le

/-- The global weak central Morrey–Orlicz quasi-seminorm is bounded by the strong one. -/
theorem weakCentralMorreyOrliczENorm_le_centralMorreyOrliczENorm {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    weakCentralMorreyOrliczENorm Φ lam f ≤ centralMorreyOrliczENorm Φ lam f :=
  iSup₂_mono fun _ _ ↦ weakCentralMorreyBallENorm_le_centralMorreyBallENorm hΦ lam _ hf.restrict

private lemma distFun_volume_eq_iSup_ball {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin n) → E) (u : ℝ≥0) :
    distFun f volume u =
      ⨆ k : ℕ, distFun f (volume.restrict (Metric.ball 0 ((k : ℝ) + 1))) u := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := {x | u < ‖f x‖₊}
  have hs_eq : (⋃ k : ℕ, s ∩ Metric.ball 0 ((k : ℝ) + 1)) = s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨_, hxs, _⟩; exact hxs
    · intro hxs
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, hxs, hk.trans (by linarith)⟩
  have hmono :
      Monotone (fun k : ℕ ↦ s ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) :=
    fun _ _ hmn ↦ inter_subset_inter_right s (Metric.ball_subset_ball (by gcongr))
  rw [distFun_apply]
  change volume s = _
  rw [← hs_eq, hmono.measure_iUnion]
  refine iSup_congr fun k ↦ ?_
  rw [distFun_apply, Measure.restrict_apply' measurableSet_ball]

/-- At `λ = 0`, `weakCentralMorreyOrliczENorm Φ 0 f` equals `weakLuxemburgNorm Φ f volume`. -/
theorem weakCentralMorreyOrliczENorm_zero_lam {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm Φ 0 f = weakLuxemburgNorm Φ f volume := by
  refine le_antisymm (weakCentralMorreyOrliczENorm_le_iff.2 fun r _ ↦ ?_) ?_
  · rw [weakCentralMorreyBallENorm_def, centralMorreyBallMeasure_zero n r,
      weakLuxemburgNorm_def, weakLuxemburgNorm_def]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hcond ↦ iInf₂_le_of_le c hc <| iInf_le _ fun u hu ↦ ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) (hcond u hu)
    simpa [distFun_apply] using
      Measure.restrict_apply_le (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) _
  · rcases eq_or_ne (weakCentralMorreyOrliczENorm Φ 0 f) ∞ with htop | hfin
    · simp [htop]
    · rcases eq_or_ne (weakCentralMorreyOrliczENorm Φ 0 f) 0 with h0 | h0
      · rw [h0, nonpos_iff_eq_zero, weakLuxemburgNorm_eq_zero_iff hΦ]
        exact (weakCentralMorreyOrliczENorm_eq_zero_iff hΦ f).1 h0
      · set c : ℝ≥0 := (weakCentralMorreyOrliczENorm Φ 0 f).toNNReal
        have hc0 : 0 < c := ENNReal.toNNReal_pos h0 hfin
        have hc_eq : (c : ℝ≥0∞) = weakCentralMorreyOrliczENorm Φ 0 f := ENNReal.coe_toNNReal hfin
        rw [← hc_eq, weakLuxemburgNorm_le_coe_iff hΦ f volume hc0]
        intro u hu
        have hball : ∀ k : ℕ,
            Φ (u / c) * distFun f (volume.restrict (Metric.ball 0 ((k : ℝ) + 1))) u ≤ 1 := by
          intro k
          have hk := (weakCentralMorreyBallENorm_le_weakCentralMorreyOrliczENorm Φ 0
            (by positivity : (0 : ℝ) < (k : ℝ) + 1) f).trans_eq hc_eq.symm
          have hk' := (weakCentralMorreyBallENorm_le_coe_iff hΦ f hc0).1 hk u hu
          simpa using hk'
        rw [distFun_volume_eq_iSup_ball f u, ENNReal.mul_iSup]
        exact iSup_le hball

/-- Exact power-case identification of `weakCentralMorreyOrliczENorm (powerYoung p)` for
`1 ≤ p`. -/
theorem weakCentralMorreyOrliczENorm_powerYoung {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    weakCentralMorreyOrliczENorm (powerYoung p) lam f =
      ⨆ (r : ℝ) (_ : 0 < r), ⨆ (u : ℝ≥0), (u : ℝ≥0∞) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
          distFun f (volume.restrict (Metric.ball 0 r)) u) ^ p⁻¹ := by
  simp_rw [weakCentralMorreyOrliczENorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ weakCentralMorreyBallENorm_powerYoung hp lam r f

/-- Membership in the weak central Morrey–Orlicz space `WM^{Φ, λ}(0)`: locally integrable
functions on `ℝ^n` with finite `weakCentralMorreyOrliczENorm Φ lam f`. Note that
`LocallyIntegrable f volume` is explicitly included per `main.tex:90` and (unlike the strong space
`M^{Φ, λ}(0)`) is not automatic from finite `weakCentralMorreyOrliczENorm` alone (for example,
`|x|^{-n}` at `Φ(u) = u` and `λ = 0`). -/
def MemWeakCentralMorreyOrlicz {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  LocallyIntegrable f volume ∧ weakCentralMorreyOrliczENorm Φ lam f < ∞

/-- Equivalence unfolding of `MemWeakCentralMorreyOrlicz`. -/
@[simp, grind =]
theorem memWeakCentralMorreyOrlicz_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E} :
    MemWeakCentralMorreyOrlicz Φ lam f ↔
      LocallyIntegrable f volume ∧ weakCentralMorreyOrliczENorm Φ lam f < ∞ :=
  Iff.rfl

/-- At `λ = 0`, membership in `WM^{Φ, 0}(0)` coincides with local integrability and finite
weak Luxemburg quasi-seminorm `weakLuxemburgNorm Φ f volume < ∞`. -/
theorem memWeakCentralMorreyOrlicz_zero_lam_iff {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : EuclideanSpace ℝ (Fin n) → E} :
    MemWeakCentralMorreyOrlicz Φ 0 f ↔
      LocallyIntegrable f volume ∧ weakLuxemburgNorm Φ f volume < ∞ := by
  rw [memWeakCentralMorreyOrlicz_iff, weakCentralMorreyOrliczENorm_zero_lam hΦ]

/-- Every function in `WM^{Φ, λ}(0)` is locally integrable. -/
theorem MemWeakCentralMorreyOrlicz.locallyIntegrable {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : MemWeakCentralMorreyOrlicz Φ lam f) :
    LocallyIntegrable f volume :=
  hf.1

/-- Every function in `WM^{Φ, λ}(0)` is `volume`-a.e. strongly measurable. -/
theorem MemWeakCentralMorreyOrlicz.aestronglyMeasurable {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : MemWeakCentralMorreyOrlicz Φ lam f) :
    AEStronglyMeasurable f volume :=
  hf.1.aestronglyMeasurable

/-- Every function in `WM^{Φ, λ}(0)` has finite weak central Morrey–Orlicz quasi-seminorm. -/
theorem MemWeakCentralMorreyOrlicz.weakCentralMorreyOrliczENorm_lt_top {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : MemWeakCentralMorreyOrlicz Φ lam f) :
    weakCentralMorreyOrliczENorm Φ lam f < ∞ :=
  hf.2

/-- The zero function belongs to `WM^{Φ, λ}(0)`. -/
theorem MemWeakCentralMorreyOrlicz.zero {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (lam : ℝ) :
    MemWeakCentralMorreyOrlicz Φ lam (0 : EuclideanSpace ℝ (Fin n) → E) :=
  ⟨locallyIntegrable_zero, by simp⟩

/-- Closure of `WM^{Φ, λ}(0)` under addition. -/
theorem MemWeakCentralMorreyOrlicz.add {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → E} (hf : MemWeakCentralMorreyOrlicz Φ lam f)
    (hg : MemWeakCentralMorreyOrlicz Φ lam g) : MemWeakCentralMorreyOrlicz Φ lam (f + g) :=
  ⟨hf.1.add hg.1,
    (weakCentralMorreyOrliczENorm_add_le hΦ f g).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩))⟩

/-- Closure of `WM^{Φ, λ}(0)` under negation. -/
theorem MemWeakCentralMorreyOrlicz.neg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemWeakCentralMorreyOrlicz Φ lam f) : MemWeakCentralMorreyOrlicz Φ lam (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Closure of `WM^{Φ, λ}(0)` under subtraction. -/
theorem MemWeakCentralMorreyOrlicz.sub {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → E} (hf : MemWeakCentralMorreyOrlicz Φ lam f)
    (hg : MemWeakCentralMorreyOrlicz Φ lam g) : MemWeakCentralMorreyOrlicz Φ lam (f - g) :=
  ⟨hf.1.sub hg.1, by
    simpa only [sub_eq_add_neg] using
      (weakCentralMorreyOrliczENorm_add_le hΦ f (-g)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
          (ENNReal.add_lt_top.2 ⟨hf.2, by simpa using hg.2⟩))⟩

/-- Closure of `WM^{Φ, λ}(0)` under scalar multiplication. -/
theorem MemWeakCentralMorreyOrlicz.const_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞}
    {lam : ℝ} (k : 𝕜) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemWeakCentralMorreyOrlicz Φ lam f) :
    MemWeakCentralMorreyOrlicz Φ lam (k • f) :=
  ⟨hf.1.smul k,
    (weakCentralMorreyOrliczENorm_const_smul Φ lam k f).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

/-- Almost-everywhere invariance of `MemWeakCentralMorreyOrlicz`. -/
theorem MemWeakCentralMorreyOrlicz.congr_ae {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ} {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemWeakCentralMorreyOrlicz Φ lam f) (hfg : f =ᵐ[volume] g) :
    MemWeakCentralMorreyOrlicz Φ lam g :=
  ⟨hf.1.congr hfg, (weakCentralMorreyOrliczENorm_congr_ae hfg.symm).trans_lt hf.2⟩

/-- Almost-everywhere domination in `MemWeakCentralMorreyOrlicz`. -/
theorem MemWeakCentralMorreyOrlicz.mono_ae {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E₁} {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hg : MemWeakCentralMorreyOrlicz Φ lam g) (hf_meas : AEStronglyMeasurable f volume)
    (hfg : ∀ᵐ x ∂volume, ‖f x‖₊ ≤ ‖g x‖₊) :
    MemWeakCentralMorreyOrlicz Φ lam f :=
  ⟨hg.1.mono_eNorm hf_meas (hfg.mono fun _ h ↦ ENNReal.coe_le_coe.2 h),
    (weakCentralMorreyOrliczENorm_mono_ae hfg).trans_lt hg.2⟩

private lemma volume_euclideanSpace_eq_top {n : ℕ} (hn : 0 < n) :
    volume (univ : Set (EuclideanSpace ℝ (Fin n))) = ∞ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hv0 : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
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

/-- Negative witness: for `n > 0` and any Young function `Φ` strictly positive on `(0, ∞)`
(in particular `ofRealYoung Ψ` for any `Ψ : MusielakOrliczSeq.OrliczFun`), the constant function
`1` on `ℝ^n` does not belong to `WM^{Φ, 0}(0)`. -/
theorem not_memWeakCentralMorreyOrlicz_zero_lam_const_one {n : ℕ} (hn : 0 < n)
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hpos : ∀ t : ℝ≥0, 0 < t → 0 < Φ t) :
    ¬ MemWeakCentralMorreyOrlicz Φ 0 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) := by
  rintro ⟨_, hlt⟩
  rw [weakCentralMorreyOrliczENorm_zero_lam hΦ] at hlt
  have hlt_top : weakLuxemburgNorm Φ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) volume ≠ ∞ :=
    hlt.ne
  set c : ℝ≥0 :=
    max 1 (weakLuxemburgNorm Φ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) volume).toNNReal
  have hc0 : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hle : weakLuxemburgNorm Φ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) volume ≤
      (c : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hlt_top]
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)
  have hcond := (weakLuxemburgNorm_le_coe_iff hΦ _ volume hc0).1 hle
  set u : ℝ≥0 := 1 / 2
  have hu0 : 0 < u := by norm_num
  have hu1 : u < 1 := by norm_num
  have hΦ_pos : 0 < Φ (u / c) := hpos (u / c) (div_pos hu0 hc0)
  have hdist : distFun (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) volume u = ∞ := by
    have hset : {x : EuclideanSpace ℝ (Fin n) | u < ‖(1 : ℝ)‖₊} = univ :=
      eq_univ_of_forall fun _ ↦ by simpa using hu1
    rw [distFun_apply, hset, volume_euclideanSpace_eq_top hn]
  have hbad := hcond u hu0
  rw [hdist, ENNReal.mul_top hΦ_pos.ne'] at hbad
  exact absurd hbad (not_le.2 ENNReal.one_lt_top)

/-- Every function in `M^{Φ, λ}(0)` lies in `WM^{Φ, λ}(0)`. -/
theorem MemCentralMorreyOrlicz.memWeakCentralMorreyOrlicz {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : MemCentralMorreyOrlicz Φ lam f) :
    MemWeakCentralMorreyOrlicz Φ lam f :=
  ⟨hf.locallyIntegrable,
    (weakCentralMorreyOrliczENorm_le_centralMorreyOrliczENorm hΦ lam
      hf.aestronglyMeasurable).trans_lt hf.centralMorreyOrliczENorm_lt_top⟩

end WeakCentralMorreyOrlicz

section LemmaOne

/-- Exact central Morrey–Orlicz ball seminorm of the indicator `S.indicator 1` on `B_r` whenever
`|B_r ∩ S| > 0`. -/
theorem centralMorreyBallENorm_indicator_one {n : ℕ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (lam : ℝ) {r : ℝ} (hr : 0 < r) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : NullMeasurableSet S volume)
    (hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ S)) :
    centralMorreyBallENorm Φ lam r (S.indicator (fun _ ↦ (1 : ℝ))) =
      (youngInv Φ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam /
        volume (Metric.ball 0 r ∩ S)))⁻¹ := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r
  set V : ℝ≥0∞ := volume B
  set m : ℝ≥0∞ := volume (B ∩ S)
  set w : ℝ≥0∞ := V ^ lam / m
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
  have hV_top : V < ∞ := measure_ball_lt_top
  have hm_top : m < ∞ := (measure_mono inter_subset_left).trans_lt hV_top
  have hVlam_pos : 0 < V ^ lam := ENNReal.rpow_pos hV_pos hV_top.ne
  have hVlam_top : V ^ lam < ∞ :=
    lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top.ne)
  have hw_pos : 0 < w := ENNReal.div_pos hVlam_pos.ne' hm_top.ne
  have hw_top : w ≠ ∞ := ENNReal.div_ne_top hVlam_top.ne hpos.ne'
  have hy_pos : 0 < youngInv Φ w := youngInv_pos_of_pos hΦ hw_pos
  have hy_top : youngInv Φ w < ∞ := youngInv_lt_top_of_ne_top hΦ hw_top
  set y : ℝ≥0 := (youngInv Φ w).toNNReal
  have hy0 : 0 < y := ENNReal.toNNReal_pos hy_pos.ne' hy_top.ne
  have hy_coe : (y : ℝ≥0∞) = youngInv Φ w := ENNReal.coe_toNNReal hy_top.ne
  have hf_meas : AEStronglyMeasurable (S.indicator (fun _ ↦ (1 : ℝ))) (volume.restrict B) :=
    aestronglyMeasurable_const.indicator₀ (hS.mono Measure.restrict_le_self)
  have hmod_eq : ∀ c : ℝ≥0,
      V ^ (-lam) * ∫⁻ x in B, Φ (‖S.indicator (fun _ ↦ (1 : ℝ)) x‖₊ / c) =
        Φ c⁻¹ / w := by
    intro c
    have hpt : (fun x ↦ Φ (‖S.indicator (fun _ ↦ (1 : ℝ)) x‖₊ / c)) =
        S.indicator (fun _ ↦ Φ c⁻¹) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx, hΦ.map_zero, one_div]
    have hm_eq : (volume.restrict B) S = m := by
      rw [Measure.restrict_apply₀ (hS.mono Measure.restrict_le_self), inter_comm]
    have hw_inv : w⁻¹ = m * (V ^ lam)⁻¹ := by
      dsimp [w]
      rw [ENNReal.inv_div (Or.inl hm_top.ne) (Or.inl hpos.ne'), div_eq_mul_inv]
    rw [hpt, lintegral_indicator₀ (hS.mono Measure.restrict_le_self), setLIntegral_const, hm_eq,
      ENNReal.rpow_neg, div_eq_mul_inv, hw_inv]
    ring
  have hle_iff : ∀ c : ℝ≥0, 0 < c →
      (centralMorreyBallENorm Φ lam r (S.indicator (fun _ ↦ (1 : ℝ))) ≤ (c : ℝ≥0∞) ↔
        Φ c⁻¹ ≤ w) := by
    intro c hc
    rw [centralMorreyBallENorm_le_coe_iff hΦ hf_meas hc, hmod_eq c]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hw_pos.ne') (Or.inl hw_top)).trans (by rw [one_mul])
  refine le_antisymm ?_ ?_
  · rw [← hy_coe, ← ENNReal.coe_inv hy0.ne']
    exact (hle_iff y⁻¹ (inv_pos.2 hy0)).2 (by simpa using apply_youngInv_le hΦ w)
  · rw [centralMorreyBallENorm_def, eLuxemburgNorm_def]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hmod ↦ ?_
    have hc_le : Φ c⁻¹ ≤ w := by
      have hmod' : V ^ (-lam) * ∫⁻ x in B, Φ (‖S.indicator (fun _ ↦ (1 : ℝ)) x‖₊ / c) ≤ 1 := by
        simpa [centralMorreyBallMeasure_def, lintegral_smul_measure, smul_eq_mul] using hmod
      rw [hmod_eq c] at hmod'
      exact (ENNReal.div_le_iff_le_mul (Or.inl hw_pos.ne') (Or.inl hw_top)).1 hmod' |>.trans
        (one_mul w).le
    have hcinv_le : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ youngInv Φ w := by
      rw [youngInv_def]
      refine le_iInf₂ fun u hu ↦ ENNReal.coe_le_coe.2 ?_
      by_contra hlt
      push Not at hlt
      exact ((hΦ.monotone hlt.le).trans hc_le).not_gt hu
    have hcy : c⁻¹ ≤ y := ENNReal.coe_le_coe.1 (hcinv_le.trans_eq hy_coe.symm)
    rw [← hy_coe, ← ENNReal.coe_inv hy0.ne', ENNReal.coe_le_coe]
    exact inv_le_of_inv_le₀ hc hcy

/-- Orlicz–Hölder inequality on a centered Euclidean ball `B_r` with Morrey weight `|B_r| ^ λ`. -/
theorem lemma1_i {n : ℕ} {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → E₁}
    {g : EuclideanSpace ℝ (Fin n) → E₂}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r)))
    (hg : AEStronglyMeasurable g (volume.restrict (Metric.ball 0 r))) :
    ∫⁻ x in Metric.ball 0 r, ‖f x‖ₑ * ‖g x‖ₑ ≤
      2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam *
        centralMorreyBallENorm Φ lam r f *
        centralMorreyBallENorm (youngComplement Φ) lam r g := by
  set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
  have hV_top : V < ∞ := measure_ball_lt_top
  have hVlam_pos : 0 < V ^ lam := ENNReal.rpow_pos hV_pos hV_top.ne
  have hVlam_top : V ^ lam < ∞ :=
    lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top.ne)
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ
    (μ := centralMorreyBallMeasure n lam r) (hf.smul_measure _) (hg.smul_measure _)
  rw [← centralMorreyBallENorm_def, ← centralMorreyBallENorm_def, centralMorreyBallMeasure_def,
    lintegral_smul_measure, smul_eq_mul, ENNReal.rpow_neg] at hholder
  have hmul := (ENNReal.inv_mul_le_iff hVlam_pos.ne' hVlam_top.ne).1 hholder
  refine hmul.trans_eq ?_
  ring

/-- Central Morrey–Orlicz ball estimate on `B_r` for the indicator of an intersecting ball
`B(x₀, r₀)`. -/
theorem lemma1_ii {n : ℕ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ) {r r₀ : ℝ}
    (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin n))
    (hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball x₀ r₀).Nonempty) :
    centralMorreyBallENorm (youngComplement Φ) lam r
        ((Metric.ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))) ≤
      (volume (Metric.ball 0 r ∩ Metric.ball x₀ r₀) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam) *
        youngInv Φ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam /
          volume (Metric.ball 0 r ∩ Metric.ball x₀ r₀)) := by
  set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
  set m : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball x₀ r₀)
  set w : ℝ≥0∞ := V ^ lam / m
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
  have hV_top : V < ∞ := measure_ball_lt_top
  have hm_pos : 0 < m := (isOpen_ball.inter isOpen_ball).measure_pos volume hne
  have hm_top : m < ∞ := (measure_mono inter_subset_left).trans_lt hV_top
  have hVlam_pos : 0 < V ^ lam := ENNReal.rpow_pos hV_pos hV_top.ne
  have hVlam_top : V ^ lam < ∞ :=
    lt_top_iff_ne_top.2 (ENNReal.rpow_ne_top_of_ne_zero hV_pos.ne' hV_top.ne)
  have hw_pos : 0 < w := ENNReal.div_pos hVlam_pos.ne' hm_top.ne
  have hw_top : w ≠ ∞ := ENNReal.div_ne_top hVlam_top.ne hm_pos.ne'
  have hb_pos : 0 < youngInv (youngComplement Φ) w :=
    youngInv_pos_of_pos hΦ.youngComplement hw_pos
  have hb_top : youngInv (youngComplement Φ) w ≠ ∞ :=
    (youngInv_lt_top_of_ne_top hΦ.youngComplement hw_top).ne
  rw [centralMorreyBallENorm_indicator_one hΦ.youngComplement lam hr
    measurableSet_ball.nullMeasurableSet hm_pos]
  have hprod := le_youngInv_mul_youngInv_youngComplement_ennreal hΦ w
  have hw_inv : w⁻¹ = m / V ^ lam := ENNReal.inv_div (Or.inl hm_top.ne) (Or.inl hm_pos.ne')
  rw [← hw_inv]
  calc (youngInv (youngComplement Φ) w)⁻¹
      = (w⁻¹ * w) * (youngInv (youngComplement Φ) w)⁻¹ := by
        rw [ENNReal.inv_mul_cancel hw_pos.ne' hw_top, one_mul]
    _ ≤ (w⁻¹ * (youngInv Φ w * youngInv (youngComplement Φ) w)) *
          (youngInv (youngComplement Φ) w)⁻¹ := by gcongr
    _ = w⁻¹ * youngInv Φ w *
          (youngInv (youngComplement Φ) w * (youngInv (youngComplement Φ) w)⁻¹) := by ring
    _ = w⁻¹ * youngInv Φ w := by
        rw [ENNReal.mul_inv_cancel hb_pos.ne' hb_top, mul_one]

/-- Self-ball specialization of the complementary indicator estimate on `B_r`. -/
theorem lemma1_ii_self {n : ℕ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ) {r : ℝ}
    (hr : 0 < r) :
    centralMorreyBallENorm (youngComplement Φ) lam r
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ (1 : ℝ))) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (1 - lam) *
        youngInv Φ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (lam - 1)) := by
  set V : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
  have hV_pos : 0 < V := Metric.measure_ball_pos volume 0 hr
  have hV_top : V < ∞ := measure_ball_lt_top
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball 0 r).Nonempty :=
    ⟨0, mem_ball_self hr, mem_ball_self hr⟩
  have hle := lemma1_ii hΦ lam hr 0 hne
  have h1 : V / V ^ lam = V ^ (1 - lam) := by
    rw [div_eq_mul_inv, ← ENNReal.rpow_neg]
    nth_rw 1 [← ENNReal.rpow_one V]
    rw [← ENNReal.rpow_add 1 (-lam) hV_pos.ne' hV_top.ne, sub_eq_add_neg]
  have h2 : V ^ lam / V = V ^ (lam - 1) := by
    rw [div_eq_mul_inv, ← ENNReal.rpow_neg_one,
      ← ENNReal.rpow_add lam (-1) hV_pos.ne' hV_top.ne, sub_eq_add_neg]
  rw [inter_self] at hle
  change _ ≤ V / V ^ lam * youngInv Φ (V ^ lam / V) at hle
  rwa [h1, h2] at hle

/-- Ball norm of the centered indicator `χ_{B_t}` on `B_r`. -/
theorem lemma1_iii_ball {n : ℕ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (lam : ℝ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    centralMorreyBallENorm Φ lam r
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t).indicator (fun _ ↦ (1 : ℝ))) =
      (youngInv Φ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ lam /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball 0 t)))⁻¹ :=
  centralMorreyBallENorm_indicator_one hΦ lam hr measurableSet_ball.nullMeasurableSet
    ((isOpen_ball.inter isOpen_ball).measure_pos volume
      ⟨(0 : EuclideanSpace ℝ (Fin n)), mem_ball_self hr, mem_ball_self ht⟩)

/-- Exact global central Morrey–Orlicz seminorm of the centered ball indicator `χ_{B_t}` for
`0 ≤ λ ≤ 1` and `t > 0`. -/
theorem lemma1_iii_global {n : ℕ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {t : ℝ} (ht : 0 < t) :
    centralMorreyOrliczENorm Φ lam
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t).indicator (fun _ ↦ (1 : ℝ))) =
      (youngInv Φ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t) ^ (lam - 1)))⁻¹ := by
  set Vt : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t)
  have hVt_pos : 0 < Vt := Metric.measure_ball_pos volume 0 ht
  have hVt_top : Vt < ∞ := measure_ball_lt_top
  have hVt_eq : Vt ^ lam / Vt = Vt ^ (lam - 1) := by
    rw [div_eq_mul_inv, ← ENNReal.rpow_neg_one,
      ← ENNReal.rpow_add lam (-1) hVt_pos.ne' hVt_top.ne, sub_eq_add_neg]
  refine le_antisymm ?_ ?_
  · rw [centralMorreyOrliczENorm_le_iff]
    intro r hr
    rw [lemma1_iii_ball hΦ lam ht hr]
    refine ENNReal.inv_le_inv.2 (monotone_youngInv Φ ?_)
    set Vr : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
    have hVr_top : Vr < ∞ := measure_ball_lt_top
    rcases le_total r t with hrt | htr
    · have hinter : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball 0 t =
          Metric.ball 0 r := inter_eq_left.2 (Metric.ball_subset_ball hrt)
      have hVr_eq : Vr ^ lam / Vr = Vr ^ (lam - 1) := by
        rw [div_eq_mul_inv, ← ENNReal.rpow_neg_one,
          ← ENNReal.rpow_add lam (-1) hVr_pos.ne' hVr_top.ne, sub_eq_add_neg]
      rw [hinter]
      change Vt ^ (lam - 1) ≤ Vr ^ lam / Vr
      rw [hVr_eq, ← neg_sub 1 lam, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2
        (ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball hrt)) (sub_nonneg.2 hlam1))
    · have hinter : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ Metric.ball 0 t =
          Metric.ball 0 t := inter_eq_right.2 (Metric.ball_subset_ball htr)
      rw [hinter, ← hVt_eq]
      exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
        (measure_mono (Metric.ball_subset_ball htr)) hlam0) Vt
  · have hball := centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ lam ht
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) t).indicator (fun _ ↦ (1 : ℝ)))
    rw [lemma1_iii_ball hΦ lam ht ht, inter_self] at hball
    change (youngInv Φ (Vt ^ lam / Vt))⁻¹ ≤ _ at hball
    rwa [hVt_eq] at hball

end LemmaOne

section RieszPotentialBridge

/-- The real-valued Riesz potential
`I_α f (x) = ∫ y, ‖x - y‖ ^ (α - n) * f y` on `EuclideanSpace ℝ (Fin n)`. -/
def rieszPotentialReal {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, ‖x - y‖ ^ (α - n) * f y

/-- Definitional unfolding of `rieszPotentialReal`. -/
theorem rieszPotentialReal_def {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal α f x = ∫ y, ‖x - y‖ ^ (α - n) * f y := rfl

/-- The Riesz potential of the zero function vanishes. -/
@[simp]
theorem rieszPotentialReal_zero {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal α (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  simp [rieszPotentialReal_def]

/-- The real Riesz potential commutes with negation. -/
@[simp]
theorem rieszPotentialReal_neg {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal α (-f) x = -rieszPotentialReal α f x := by
  simp [rieszPotentialReal_def, integral_neg]

/-- Domination of `‖rieszPotentialReal α f x‖ₑ` by `TauCeti.rieszPotential volume α f x`. -/
theorem enorm_rieszPotentialReal_le {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖rieszPotentialReal α f x‖ₑ ≤ TauCeti.rieszPotential volume α f x := by
  have h := TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential
    (volume : Measure (EuclideanSpace ℝ (Fin n))) α f x
  simpa [rieszPotentialReal_def, finrank_euclideanSpace_fin, smul_eq_mul] using h

/-- Nonnegativity of `rieszPotentialReal` for almost everywhere nonnegative `f`. -/
theorem rieszPotentialReal_nonneg {n : ℕ} (α : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ᵐ y ∂volume, 0 ≤ f y) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rieszPotentialReal α f x := by
  rw [rieszPotentialReal_def]
  exact integral_nonneg_of_ae
    (hf.mono fun y hy ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy)

/-- Exact identification `rieszPotentialReal α f x = (TauCeti.rieszPotential volume α f x).toReal`
for a.e. strongly measurable, a.e. nonnegative `f`. -/
theorem rieszPotentialReal_eq_toReal_rieszPotential {n : ℕ} (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume)
    (hf_nn : ∀ᵐ y ∂volume, 0 ≤ f y) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal α f x = (TauCeti.rieszPotential volume α f x).toReal := by
  rw [rieszPotentialReal_def, TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
  have hk_meas : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (α - n) := by fun_prop
  have hg_meas : AEStronglyMeasurable (fun y ↦ ‖x - y‖ ^ (α - n) * f y) volume :=
    hk_meas.aestronglyMeasurable.mul hf
  have hg_nn : 0 ≤ᵐ[volume] fun y ↦ ‖x - y‖ ^ (α - n) * f y :=
    hf_nn.mono fun y hy ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas]
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnt
  · have hn0 : n = 0 := by
      simpa [finrank_euclideanSpace_fin] using (Module.finrank_zero_of_subsingleton (R := ℝ)
        (M := EuclideanSpace ℝ (Fin n)))
    subst hn0
    have hxy : ∀ y : EuclideanSpace ℝ (Fin 0), x - y = 0 := fun y ↦ Subsingleton.elim _ _
    rcases lt_trichotomy α 0 with hα | rfl | hα
    · simp only [hxy, norm_zero, eNorm_zero, Nat.cast_zero, sub_zero, Real.zero_rpow hα.ne,
        zero_mul, ENNReal.ofReal_zero, lintegral_zero, ENNReal.toReal_zero,
        ENNReal.zero_rpow_of_neg hα]
      have hconst : ∀ y : EuclideanSpace ℝ (Fin 0), ∞ * ‖f y‖ₑ = ∞ * ‖f 0‖ₑ := fun y ↦ by
        rw [Subsingleton.elim y 0]
      have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) ≠ 0 := by
        have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ :=
          eq_univ_of_forall fun y ↦ by
            rw [Subsingleton.elim y 0]
            exact mem_ball_self zero_lt_one
        rw [← hball]
        exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      simp_rw [hconst, lintegral_const]
      rcases eq_or_ne ‖f 0‖ₑ 0 with h0 | h0
      · simp [h0]
      · simp [ENNReal.top_mul h0, huniv]
    · have hae : (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ ((0 : ℝ) - (0 : ℕ)) * f y)) =ᵐ[volume]
          fun y ↦ ‖x - y‖ₑ ^ ((0 : ℝ) - (0 : ℕ)) * ‖f y‖ₑ :=
        hf_nn.mono fun y hy ↦ by
          simp [hxy, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
      rw [lintegral_congr_ae hae]
    · simp [hxy, Real.zero_rpow hα.ne', ENNReal.zero_rpow_of_pos hα]
  · have hae_ne : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ x := by
      rw [ae_iff]
      simp [measure_singleton x]
    have hae : (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (α - n) * f y)) =ᵐ[volume]
        fun y ↦ ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ := by
      filter_upwards [hae_ne, hf_nn] with y hyx hy_nn
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← ENNReal.ofReal_rpow_of_pos hpos,
        ofReal_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy_nn]
    rw [lintegral_congr_ae hae]

/-- Scalar homogeneity of `rieszPotentialReal`. -/
theorem rieszPotentialReal_const_smul {n : ℕ} (α : ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal α (c • f) x = c * rieszPotentialReal α f x := by
  simp only [rieszPotentialReal_def, Pi.smul_apply, smul_eq_mul]
  have hfn : (fun y ↦ ‖x - y‖ ^ (α - n) * (c * f y)) =
      fun y ↦ c * (‖x - y‖ ^ (α - n) * f y) := by
    ext y; ring
  rw [hfn, integral_const_mul]

/-- Almost-everywhere congruence invariance of `rieszPotentialReal`. -/
theorem rieszPotentialReal_congr_ae {n : ℕ} (α : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : f =ᵐ[volume] g) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialReal α f x = rieszPotentialReal α g x := by
  rw [rieszPotentialReal_def, rieszPotentialReal_def]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Strong measurability of `rieszPotentialReal α f` for a.e. strongly measurable `f`. -/
theorem stronglyMeasurable_rieszPotentialReal {n : ℕ} (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (rieszPotentialReal α f) := by
  have heq : rieszPotentialReal α f = rieszPotentialReal α (hf.mk f) :=
    funext fun x ↦ rieszPotentialReal_congr_ae α hf.ae_eq_mk x
  have hdef : rieszPotentialReal α (hf.mk f) = fun x ↦ ∫ y, ‖x - y‖ ^ (α - n) * hf.mk f y :=
    funext (rieszPotentialReal_def α (hf.mk f))
  rw [heq, hdef]
  have hk : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - p.1‖ ^ (α - n) := by
    fun_prop
  have hprod : StronglyMeasurable
      (Function.uncurry fun (y x : EuclideanSpace ℝ (Fin n)) ↦
        ‖x - y‖ ^ (α - n) * hf.mk f y) :=
    hk.stronglyMeasurable.mul (hf.stronglyMeasurable_mk.comp_measurable measurable_fst)
  exact StronglyMeasurable.integral_prod_left (μ := volume) hprod

/-- Almost-everywhere strong measurability of `rieszPotentialReal α f`. -/
theorem aestronglyMeasurable_rieszPotentialReal {n : ℕ} (α : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (rieszPotentialReal α f) volume :=
  (stronglyMeasurable_rieszPotentialReal α hf).aestronglyMeasurable

end RieszPotentialBridge

end Papers.arxiv_2302_09538
