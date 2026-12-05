module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.Defs
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Virtual Rate and Single-Letter Kernels for $Q^{(1)}$

This module formalizes the virtual-message rate $R'$ and the factored single-letter Markov
kernels $p_{X|V}$, $p_{Z|X}$, $p_{Y|Z,V}$, $p_{X,Z|V}$, $p_{X,Z,Y|V}$, $p_{Z|V}$, and
$p_{Y|V}$ from Section IV-A of `arXiv:2305.13116v1`, together with their exact joint
reconstruction, marginal, and mutual-information identities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

section VirtualRate

/-- Virtual message rate $R'$ from Section IV-A: $0$ if $I_p(Z; V) = 0$, and otherwise
$\max(I_p(Z; V)/\log 2 - \varepsilon/2,\; \frac{1}{2} I_p(Z; V)/\log 2) \in
(I_p(Z; V)/\log 2 - \varepsilon, I_p(Z; V)/\log 2) \cap (0, \infty)$. -/
def virtualRate {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (ε : ℝ) : ℝ :=
  if mutualInfoRV slZ slV p = 0 then 0
  else max ((mutualInfoRV slZ slV p).toReal / Real.log 2 - ε / 2)
    (((mutualInfoRV slZ slV p).toReal / Real.log 2) / 2)

theorem virtualRate_def {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (ε : ℝ) :
    virtualRate p ε = if mutualInfoRV slZ slV p = 0 then 0
      else max ((mutualInfoRV slZ slV p).toReal / Real.log 2 - ε / 2)
        (((mutualInfoRV slZ slV p).toReal / Real.log 2) / 2) := (rfl)

theorem virtualRate_nonneg {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) (ε : ℝ) :
    0 ≤ virtualRate p ε := by
  rw [virtualRate_def]; split_ifs
  · exact le_rfl
  · exact le_max_of_le_right
      (div_nonneg (div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two)) (by norm_num))

theorem virtualRate_eq_zero_of_eq_zero {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝒱] {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)}
    (h0 : mutualInfoRV slZ slV p = 0) (ε : ℝ) : virtualRate p ε = 0 := by
  rw [virtualRate_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

theorem virtualRate_pos {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)}
    (h0 : mutualInfoRV slZ slV p ≠ 0) (hfin : mutualInfoRV slZ slV p ≠ ∞) (ε : ℝ) :
    0 < virtualRate p ε := by
  rw [virtualRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  exact lt_max_of_lt_right
    (div_pos (div_pos (ENNReal.toReal_pos h0 hfin) (Real.log_pos one_lt_two)) (by norm_num))

theorem virtualRate_lt {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)}
    (h0 : mutualInfoRV slZ slV p ≠ 0) (hfin : mutualInfoRV slZ slV p ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    virtualRate p ε < (mutualInfoRV slZ slV p).toReal / Real.log 2 := by
  rw [virtualRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hpos := div_pos (ENNReal.toReal_pos h0 hfin) (Real.log_pos one_lt_two)
  exact max_lt (by linarith) (by linarith)

theorem virtualRate_add_half_ge {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝒱] {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} {ε : ℝ} (hε : 0 < ε) :
    (mutualInfoRV slZ slV p).toReal ≤ (virtualRate p ε + ε / 2) * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [virtualRate_def]; split_ifs with h0
  · simp only [h0, ENNReal.toReal_zero, zero_add]; exact mul_nonneg (by linarith) hlog.le
  · have hle := le_max_left ((mutualInfoRV slZ slV p).toReal / Real.log 2 - ε / 2)
      (((mutualInfoRV slZ slV p).toReal / Real.log 2) / 2)
    calc (mutualInfoRV slZ slV p).toReal
        = (mutualInfoRV slZ slV p).toReal / Real.log 2 * Real.log 2 :=
          (div_mul_cancel₀ _ hlog.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog.le

section RateBounds

private lemma mutualInfoRV_swap_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (X : Ω → α) (Z : Ω → β) (V : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hV : AEMeasurable V P) :
    mutualInfoRV (fun q ↦ (X q, Z q)) V P = mutualInfoRV (fun q ↦ (Z q, X q)) V P :=
  le_antisymm
    (mutualInfoRV_comp_le (g := id) (hZ.prodMk hX) hV measurable_swap measurable_id)
    (mutualInfoRV_comp_le (g := id) (hX.prodMk hZ) hV measurable_swap measurable_id)

theorem mutualInfoRV_XZ_V_eq {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] {pXZ : Measure (𝓧 × 𝓩)}
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) :
    have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
    have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
    have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
    mutualInfoRV (fun q ↦ (slX q, slZ q)) slV p = mutualInfoRV slX slV p ∧
      mutualInfoRV slX slV p = mutualInfoRV slZ slV p + condMutualInfoRV slX slV slZ p := by
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  have h0 : condMutualInfoRV slZ slV slX p = 0 :=
    (condIndepFun_slZ_slV_slX_iff_condMutualInfoRV_eq_zero p).mp hp.markov_ZXV
  have h1 := mutualInfoRV_prod_left_eq_add (P := p) measurable_slX.aemeasurable
    measurable_slV.aemeasurable measurable_slZ.aemeasurable
  have h2 := mutualInfoRV_prod_left_eq_add (P := p) measurable_slZ.aemeasurable
    measurable_slV.aemeasurable measurable_slX.aemeasurable
  rw [h0, add_zero, ← mutualInfoRV_swap_pair slX slZ slV p measurable_slX.aemeasurable
    measurable_slZ.aemeasurable measurable_slV.aemeasurable, h1] at h2
  exact ⟨h1.trans h2, h2.symm⟩

theorem mutualInfoRV_XZ_V_ne_top {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] {pXZ : Measure (𝓧 × 𝓩)}
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) {R : ℝ}
    (hR_mi : have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
      have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
      condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (R * Real.log 2)) :
    mutualInfoRV (fun q ↦ (slX q, slZ q)) slV p ≠ ∞ := by
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  obtain ⟨hxz, hx⟩ := mutualInfoRV_XZ_V_eq hp; rw [hxz, hx]
  exact ENNReal.add_ne_top.mpr ⟨hp.mutualInfo_ZV_ne_top,
    (lt_of_le_of_lt hR_mi ENNReal.ofReal_lt_top).ne⟩

theorem toReal_mutualInfoRV_XZ_V_le {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] {pXZ : Measure (𝓧 × 𝓩)}
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hR_mi : have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
      have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
      condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (R * Real.log 2)) :
    (mutualInfoRV (fun q ↦ (slX q, slZ q)) slV p).toReal + (ε / 2) * Real.log 2 ≤
      ((R + ε) + virtualRate p ε) * Real.log 2 := by
  have : Nonempty 𝓧 := ⟨(nonempty_of_isProbabilityMeasure p).some.1⟩
  have : Nonempty 𝓩 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.1⟩
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  obtain ⟨hxz, hx⟩ := mutualInfoRV_XZ_V_eq hp
  have hc_ne_top : condMutualInfoRV slX slV slZ p ≠ ∞ :=
    (lt_of_le_of_lt hR_mi ENNReal.ofReal_lt_top).ne
  have hc_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR_mi
  rw [ENNReal.toReal_ofReal (mul_nonneg hR (Real.log_nonneg one_le_two))] at hc_le
  have hzv_le := virtualRate_add_half_ge (p := p) hε
  rw [hxz, hx, ENNReal.toReal_add hp.mutualInfo_ZV_ne_top hc_ne_top]; linarith

theorem mutualInfoRV_YV_ne_top {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] {pXZ : Measure (𝓧 × 𝓩)}
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} (hp : InSingleLetterDomainD pXZ 𝒱 p) {R Rc : ℝ}
    (hRc_mi : mutualInfoRV slY slV p ≤
      ENNReal.ofReal ((R + Rc) * Real.log 2) + mutualInfoRV slZ slV p) :
    mutualInfoRV slY slV p ≠ ∞ :=
  (lt_of_le_of_lt hRc_mi (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, hp.mutualInfo_ZV_ne_top.lt_top⟩)).ne

theorem toReal_mutualInfoRV_YV_le {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] {pXZ : Measure (𝓧 × 𝓩)}
    {𝒱 : Type*} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} (hp : InSingleLetterDomainD pXZ 𝒱 p) {R Rc ε : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hε : 0 < ε)
    (hRc_mi : mutualInfoRV slY slV p ≤
      ENNReal.ofReal ((R + Rc) * Real.log 2) + mutualInfoRV slZ slV p) :
    (mutualInfoRV slY slV p).toReal + (ε / 2) * Real.log 2 ≤
      ((R + ε) + virtualRate p ε + Rc) * Real.log 2 := by
  have htop : ENNReal.ofReal ((R + Rc) * Real.log 2) + mutualInfoRV slZ slV p ≠ ∞ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hp.mutualInfo_ZV_ne_top.lt_top⟩).ne
  have h1 := ENNReal.toReal_mono htop hRc_mi
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp.mutualInfo_ZV_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hR hRc) (Real.log_nonneg one_le_two))] at h1
  have hzv_le := virtualRate_add_half_ge (p := p) hε; linarith

end RateBounds

end VirtualRate

section SingleLetterKernels

section AtomicKernels
variable {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]

/-- Regular conditional distribution of $X$ given $V$ under $p$. -/
def slKernelX_V [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] : Kernel 𝒱 𝓧 := condDistrib slX slV p

theorem slKernelX_V_def [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelX_V p = condDistrib slX slV p := (rfl)

instance instIsMarkovKernel_slKernelX_V [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelX_V p) := by rw [slKernelX_V_def]; infer_instance

/-- Regular conditional distribution of $Z$ given $X$ under $p$. -/
def slKernelZ_X [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] : Kernel 𝓧 𝓩 := condDistrib slZ slX p

theorem slKernelZ_X_def [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelZ_X p = condDistrib slZ slX p := (rfl)

instance instIsMarkovKernel_slKernelZ_X [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelZ_X p) := by rw [slKernelZ_X_def]; infer_instance

/-- Regular conditional distribution of $Y$ given $(Z, V)$ under $p$. -/
def slKernelY_ZV [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] : Kernel (𝓩 × 𝒱) 𝓧 :=
  condDistrib slY (fun q ↦ (slZ q, slV q)) p

theorem slKernelY_ZV_def [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelY_ZV p = condDistrib slY (fun q ↦ (slZ q, slV q)) p := (rfl)

instance instIsMarkovKernel_slKernelY_ZV [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelY_ZV p) := by rw [slKernelY_ZV_def]; infer_instance
end AtomicKernels

variable {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩] [MeasurableSpace 𝒱]

/-- Single-letter factored kernel of $(X, Z)$ given $V$: sample $X \sim p_{X|V}(\cdot|v)$ and then
$Z \sim p_{Z|X}(\cdot|X)$. -/
def slKernelXZ_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] : Kernel 𝒱 (𝓧 × 𝓩) :=
  slKernelX_V p ⊗ₖ (slKernelZ_X p).comap Prod.snd measurable_snd

theorem slKernelXZ_V_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelXZ_V p = slKernelX_V p ⊗ₖ (slKernelZ_X p).comap Prod.snd measurable_snd := (rfl)

instance instIsMarkovKernel_slKernelXZ_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelXZ_V p) := by rw [slKernelXZ_V_def]; infer_instance

@[simp] theorem slKernelXZ_V_apply (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (v : 𝒱) :
    slKernelXZ_V p v = (slKernelX_V p v) ⊗ₘ (slKernelZ_X p) := by
  rw [slKernelXZ_V_def, Kernel.compProd_apply_eq_compProd_sectR]; congr 1

/-- Single-letter factored kernel of $(X, Z, Y)$ given $V$: sample $(X, Z) \sim p_{X,Z|V}(\cdot|v)$
using `slKernelXZ_V`, then sample $Y \sim p_{Y|Z,V}(\cdot|Z, v)$. -/
def slKernelXYZ_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    Kernel 𝒱 (𝓧 × 𝓩 × 𝓧) :=
  (slKernelXZ_V p ⊗ₖ (slKernelY_ZV p).comap (fun q : 𝒱 × 𝓧 × 𝓩 ↦ (q.2.2, q.1))
    (measurable_snd.snd.prodMk measurable_fst)).map MeasurableEquiv.prodAssoc

theorem slKernelXYZ_V_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelXYZ_V p =
      (slKernelXZ_V p ⊗ₖ (slKernelY_ZV p).comap (fun q : 𝒱 × 𝓧 × 𝓩 ↦ (q.2.2, q.1))
        (measurable_snd.snd.prodMk measurable_fst)).map MeasurableEquiv.prodAssoc := (rfl)

instance instIsMarkovKernel_slKernelXYZ_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelXYZ_V p) := by
  rw [slKernelXYZ_V_def]; exact Kernel.IsMarkovKernel.map _ MeasurableEquiv.prodAssoc.measurable

@[simp] theorem slKernelXYZ_V_apply (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (v : 𝒱) : slKernelXYZ_V p v =
      ((slKernelXZ_V p v) ⊗ₘ ((slKernelY_ZV p).comap (fun xz : 𝓧 × 𝓩 ↦ (xz.2, v))
        (measurable_snd.prodMk measurable_const))).map MeasurableEquiv.prodAssoc := by
  rw [slKernelXYZ_V_def, Kernel.map_apply _ MeasurableEquiv.prodAssoc.measurable,
    Kernel.compProd_apply_eq_compProd_sectR]; congr 2

/-- Single-letter marginal kernel of $Z$ given $V$. -/
def slKernelZ_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] : Kernel 𝒱 𝓩 :=
  (slKernelXYZ_V p).map (fun xzy ↦ xzy.2.1)

theorem slKernelZ_V_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelZ_V p = (slKernelXYZ_V p).map (fun xzy ↦ xzy.2.1) := (rfl)

instance instIsMarkovKernel_slKernelZ_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelZ_V p) := by
  rw [slKernelZ_V_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem slKernelZ_V_apply (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (v : 𝒱) :
    slKernelZ_V p v = (slKernelXYZ_V p v).map (fun xzy ↦ xzy.2.1) := by
  rw [slKernelZ_V_def, Kernel.map_apply _ (by fun_prop)]

/-- Single-letter marginal kernel of $Y$ given $V$. -/
def slKernelY_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] : Kernel 𝒱 𝓧 :=
  (slKernelXYZ_V p).map (fun xzy ↦ xzy.2.2)

theorem slKernelY_V_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelY_V p = (slKernelXYZ_V p).map (fun xzy ↦ xzy.2.2) := (rfl)

instance instIsMarkovKernel_slKernelY_V (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    IsMarkovKernel (slKernelY_V p) := by
  rw [slKernelY_V_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem slKernelY_V_apply (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (v : 𝒱) :
    slKernelY_V p v = (slKernelXYZ_V p v).map (fun xzy ↦ xzy.2.2) := by
  rw [slKernelY_V_def, Kernel.map_apply _ (by fun_prop)]

theorem slKernelXYZ_V_map_XZ (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    (slKernelXYZ_V p).map (fun xzy ↦ (xzy.1, xzy.2.1)) = slKernelXZ_V p := by
  ext v s hs
  rw [Kernel.map_apply _ (by fun_prop), slKernelXYZ_V_apply,
    Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
    show ((fun xzy : 𝓧 × 𝓩 × 𝓧 ↦ (xzy.1, xzy.2.1)) ∘ MeasurableEquiv.prodAssoc) = Prod.fst from rfl,
    ← Measure.fst, Measure.fst_compProd]

theorem slKernelZ_V_eq_comp (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] :
    slKernelZ_V p = slKernelZ_X p ∘ₖ slKernelX_V p := by
  ext v s hs
  have hcomp : (fun xzy : 𝓧 × 𝓩 × 𝓧 ↦ xzy.2.1) = Prod.snd ∘ fun xzy ↦ (xzy.1, xzy.2.1) := rfl
  rw [slKernelZ_V_apply, hcomp, ← Measure.map_map measurable_snd (by fun_prop),
    ← Kernel.map_apply _ (by fun_prop), slKernelXYZ_V_map_XZ, slKernelXZ_V_apply,
    ← Measure.snd, Measure.snd_compProd, Kernel.comp_apply' _ _ _ hs,
    Measure.bind_apply hs (slKernelZ_X p).aemeasurable]

theorem slKernelZ_V_apply_eq_bind (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (v : 𝒱) :
    slKernelZ_V p v = slKernelZ_X p ∘ₘ slKernelX_V p v := by
  rw [slKernelZ_V_eq_comp, Kernel.comp_apply]

section JointReconstruction

/-- Pushforward of `μ ⊗ₘ κ.comap φ` along `Prod.map φ id` equals `(μ.map φ) ⊗ₘ κ`. -/
theorem map_prodMap_compProd_comap_id {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel β γ)
    [IsSFiniteKernel κ] {φ : α → β} (hφ : Measurable φ) :
    (μ ⊗ₘ (κ.comap φ hφ)).map (Prod.map φ id) = (μ.map φ) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hφ.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply ((hφ.prodMap measurable_id) hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hφ]
  exact lintegral_congr fun a ↦ by rw [Kernel.comap_apply]; rfl

private lemma compProd_compProd_eq_map {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {P : Measure Ω} (μ : Measure A)
    (κ₁ : Kernel A B) (κ₂ : Kernel (A × B) C)
    {f : Ω → A} {g : Ω → B} {h : Ω → C} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (heq : P.map (fun q ↦ ((f q, g q), h q)) = (μ ⊗ₘ κ₁) ⊗ₘ κ₂) :
    μ ⊗ₘ (κ₁ ⊗ₖ κ₂) = P.map (fun q ↦ (f q, (g q, h q))) := by
  have h1 := congrArg (Measure.map MeasurableEquiv.prodAssoc)
    (Measure.compProd_assoc (μ := μ) (κ := κ₁) (η := κ₂))
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
    MeasurableEquiv.prodAssoc.symm.measurable] at h1
  have hid : (MeasurableEquiv.prodAssoc ∘ MeasurableEquiv.prodAssoc.symm :
      A × B × C → A × B × C) = id := funext fun _ ↦ rfl
  rw [hid, Measure.map_id, ← heq,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hf.prodMk hg).prodMk hh)] at h1
  exact h1.trans (congrArg (Measure.map · P) (by funext q; rfl))

theorem map_slV_compProd_slKernelXZ_V {pXZ : Measure (𝓧 × 𝓩)}
    [StandardBorelSpace 𝒱] {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) :
    (p.map slV) ⊗ₘ slKernelXZ_V p = p.map (fun q ↦ (slV q, (slX q, slZ q))) := by
  have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
  have hVX : (p.map slV) ⊗ₘ slKernelX_V p = p.map (fun q ↦ (slV q, slX q)) :=
    compProd_map_condDistrib measurable_slV.aemeasurable measurable_slX.aemeasurable
  have hXV_Z := (condDistrib_ae_eq_iff_measure_eq_compProd
    (measurable_slX.prodMk measurable_slV).aemeasurable measurable_slZ.aemeasurable _).mp
    ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
      measurable_slZ measurable_slV measurable_slX).mp hp.markov_ZXV.symm)
  rw [← slKernelZ_X_def] at hXV_Z
  rw [slKernelXZ_V_def]
  refine compProd_compProd_eq_map _ _ _ measurable_slV measurable_slX measurable_slZ ?_
  have hmapL : p.map (fun q ↦ ((slV q, slX q), slZ q)) =
      (p.map (fun q ↦ ((slX q, slV q), slZ q))).map (Prod.map Prod.swap id) := by
    rw [Measure.map_map (measurable_swap.prodMap measurable_id) (by fun_prop)]; rfl
  have hmapR : (p.map (fun q ↦ (slX q, slV q))).map Prod.swap = (p.map slV) ⊗ₘ slKernelX_V p := by
    rw [hVX, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [hmapL, hXV_Z]
  exact (map_prodMap_compProd_comap_id _ ((slKernelZ_X p).comap Prod.snd measurable_snd)
    measurable_swap).trans (hmapR ▸ rfl)

theorem map_slV_compProd_slKernelXYZ_V {pXZ : Measure (𝓧 × 𝓩)}
    [StandardBorelSpace 𝒱] {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) :
    (p.map slV) ⊗ₘ slKernelXYZ_V p = p.map (fun q ↦ (slV q, (slX q, slZ q, slY q))) := by
  have hZVX_Y := (condDistrib_ae_eq_iff_measure_eq_compProd
    ((measurable_slZ.prodMk measurable_slV).prodMk measurable_slX).aemeasurable
    measurable_slY.aemeasurable _).mp
    ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_slY measurable_slX
      (measurable_slZ.prodMk measurable_slV)).mp hp.markov_XZVY)
  rw [← slKernelY_ZV_def] at hZVX_Y
  let φ : (𝓩 × 𝒱) × 𝓧 → 𝒱 × 𝓧 × 𝓩 := fun q ↦ (q.1.2, (q.2, q.1.1))
  have hφ : Measurable φ := by fun_prop
  have hVXZ_Y : p.map (fun q ↦ ((slV q, (slX q, slZ q)), slY q)) =
      ((p.map slV) ⊗ₘ slKernelXZ_V p) ⊗ₘ ((slKernelY_ZV p).comap
        (fun q : 𝒱 × 𝓧 × 𝓩 ↦ (q.2.2, q.1)) (measurable_snd.snd.prodMk measurable_fst)) := by
    have hmapL : p.map (fun q ↦ ((slV q, (slX q, slZ q)), slY q)) =
        (p.map (fun q ↦ (((slZ q, slV q), slX q), slY q))).map (Prod.map φ id) := by
      rw [Measure.map_map (hφ.prodMap measurable_id) (by fun_prop)]; rfl
    have hmapR : (p.map (fun q ↦ ((slZ q, slV q), slX q))).map φ =
        (p.map slV) ⊗ₘ slKernelXZ_V p := by
      rw [map_slV_compProd_slKernelXZ_V hp, Measure.map_map hφ (by fun_prop)]; rfl
    rw [hmapL, hZVX_Y]
    exact (map_prodMap_compProd_comap_id _ ((slKernelY_ZV p).comap
      (fun q : 𝒱 × 𝓧 × 𝓩 ↦ (q.2.2, q.1)) (measurable_snd.snd.prodMk measurable_fst))
      hφ).trans (hmapR ▸ rfl)
  have h1 := compProd_compProd_eq_map _ _ _ measurable_slV
    (measurable_slX.prodMk measurable_slZ) measurable_slY hVXZ_Y
  rw [slKernelXYZ_V_def, Measure.compProd_map MeasurableEquiv.prodAssoc.measurable, h1,
    Measure.map_map (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable) (by fun_prop)]
  rfl

theorem slKernelXZ_V_comp_slV {pXZ : Measure (𝓧 × 𝓩)} [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) : slKernelXZ_V p ∘ₘ (p.map slV) = pXZ := by
  rw [← Measure.snd_compProd, map_slV_compProd_slKernelXZ_V hp, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)]
  exact hp.map_XZ

theorem slKernelY_V_comp_slV {pXZ : Measure (𝓧 × 𝓩)} [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) : slKernelY_V p ∘ₘ (p.map slV) = pXZ.fst := by
  rw [← Measure.snd_compProd, slKernelY_V_def, Measure.compProd_map (by fun_prop),
    map_slV_compProd_slKernelXYZ_V hp, Measure.snd,
    Measure.map_map measurable_snd (measurable_id.prodMap (by fun_prop)),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact hp.map_Y

theorem slKernelZ_V_comp_slV {pXZ : Measure (𝓧 × 𝓩)} [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) : slKernelZ_V p ∘ₘ (p.map slV) = p.map slZ := by
  rw [← Measure.snd_compProd, slKernelZ_V_def, Measure.compProd_map (by fun_prop),
    map_slV_compProd_slKernelXYZ_V hp, Measure.snd,
    Measure.map_map measurable_snd (measurable_id.prodMap (by fun_prop)),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem mutualInfo_compProd_slKernelXZ_V {pXZ : Measure (𝓧 × 𝓩)} [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) :
    mutualInfo ((p.map slV) ⊗ₘ slKernelXZ_V p) =
      mutualInfoRV (fun q ↦ (slX q, slZ q)) slV p := by
  rw [map_slV_compProd_slKernelXZ_V hp, ← mutualInfoRV_def,
    mutualInfoRV_comm measurable_slV.aemeasurable
      (measurable_slX.prodMk measurable_slZ).aemeasurable]

theorem mutualInfo_compProd_slKernelY_V {pXZ : Measure (𝓧 × 𝓩)} [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) :
    mutualInfo ((p.map slV) ⊗ₘ slKernelY_V p) = mutualInfoRV slY slV p := by
  have hcomp : (p.map slV) ⊗ₘ slKernelY_V p = p.map (fun q ↦ (slV q, slY q)) := by
    rw [slKernelY_V_def, Measure.compProd_map (by fun_prop),
      map_slV_compProd_slKernelXYZ_V hp, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hcomp, ← mutualInfoRV_def,
    mutualInfoRV_comm measurable_slV.aemeasurable measurable_slY.aemeasurable]

theorem mutualInfo_compProd_slKernelZ_V {pXZ : Measure (𝓧 × 𝓩)} [StandardBorelSpace 𝒱]
    {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) :
    mutualInfo ((p.map slV) ⊗ₘ slKernelZ_V p) = mutualInfoRV slZ slV p := by
  have hcomp : (p.map slV) ⊗ₘ slKernelZ_V p = p.map (fun q ↦ (slV q, slZ q)) := by
    rw [slKernelZ_V_def, Measure.compProd_map (by fun_prop),
      map_slV_compProd_slKernelXYZ_V hp, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hcomp, ← mutualInfoRV_def,
    mutualInfoRV_comm measurable_slV.aemeasurable measurable_slZ.aemeasurable]

end JointReconstruction

end SingleLetterKernels

end Papers.arxiv_2305_13116
