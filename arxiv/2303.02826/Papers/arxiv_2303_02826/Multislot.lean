module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02826.Defs

import PaperLib.Probability.Independence.HsuRobbins
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multislot Change-Point Models, Delay Lower Bounds, and Complete Convergence

Multislot post-change periodic density families, multislot Kullback–Leibler information numbers,
the Mixture Periodic Shiryaev (MPS) statistic and stopping rule, exponential prior tail-rate and
finite-entropy conditions, strong laws of large numbers for i.p.i.d. and multislot log-likelihood
ratios, universal first-order asymptotic detection-delay lower bounds, and Hsu–Robbins complete
convergence series under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_02826.multislotDensity`, `Papers.arxiv_2303_02826.multislotKLDiv`,
  `Papers.arxiv_2303_02826.HasPosFiniteFirstMomentLLR`,
  `Papers.arxiv_2303_02826.HasPosFiniteSecondMomentLLR`: multislot periodic densities, active-slot
  KL divergence `I_S`, and positive finite first/second LLR moment conditions.
* `Papers.arxiv_2303_02826.IsSlotMixingPMF`, `Papers.arxiv_2303_02826.mpsStat`,
  `Papers.arxiv_2303_02826.mpsStoppingTime`,
  `Papers.arxiv_2303_02826.isObsStoppingTime_mpsStoppingTime`: candidate-slot mixing PMFs and the
  Mixture Periodic Shiryaev statistic and stopping time.
* `Papers.arxiv_2303_02826.HasPriorTailRate`, `Papers.arxiv_2303_02826.HasFinitePriorEntropy`,
  `Papers.arxiv_2303_02826.hasFinitePriorEntropy_of_hasPriorTailRate_pos`,
  `Papers.arxiv_2303_02826.hasPriorTailRate_geomPrior`,
  `Papers.arxiv_2303_02826.tsum_geomPrior_abs_log`: prior tail-rate and entropy conditions and
  closed-form geometric-prior specialization.
* `Papers.arxiv_2303_02826.tendsto_periodicLLR_avg_ae`,
  `Papers.arxiv_2303_02826.tendsto_multislotLLR_avg_ae`,
  `Papers.arxiv_2303_02826.periodic_avgDetectionDelay_lower_bound`,
  `Papers.arxiv_2303_02826.multislot_condDetectionDelay_lower_bound`: strong law and universal
  first-order detection-delay lower bounds.
* `Papers.arxiv_2303_02826.multislotCompleteConvGamma`,
  `Papers.arxiv_2303_02826.multislotCompleteConvGamma_add_period`,
  `Papers.arxiv_2303_02826.multislotCompleteConvGamma_lt_top`,
  `Papers.arxiv_2303_02826.summable_prior_mul_multislotCompleteConvGamma`: `T`-periodicity and
  prior-weighted finiteness of the multislot Hsu–Robbins complete-convergence series.

## Source correspondence & errata

* `arXiv:2303.02826v1`, Section 4 (`main.tex:1018-1386`):
  `\eqref{eq:finitemeancond}`–`\eqref{eq:Calpha}`,
  `\eqref{eq:ShirMixstat}`–`\eqref{eq:Shirmixturestop}`, `(A1)`–`(A2)` (`main.tex:1171-1193`),
   (`main.tex:1204-1209`),
   (`main.tex:1214-1225`), and
  (`main.tex:1242-1380`).
* Source discrepancies: In  (`main.tex:1214-1222`, `arXiv:2303.02826v1`),
  positivity `0 < I_S` requires nonempty `S` (since `I_∅ = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology
open scoped ENNReal NNReal

section MultislotModel
variable {T : ℕ} {𝒳 : Type*}

/-- Post-change `T`-periodic density family `g_S`: `g i` on `i ∈ S` and `f i` on `i ∉ S`. -/
def multislotDensity (f g : Fin T → 𝒳 → ℝ) (S : Finset (Fin T)) (i : Fin T) : 𝒳 → ℝ :=
  if i ∈ S then g i else f i
/-- Definitional unfolding of `multislotDensity`. -/
theorem multislotDensity_def (f g : Fin T → 𝒳 → ℝ) (S : Finset (Fin T)) (i : Fin T) :
    multislotDensity f g S i = if i ∈ S then g i else f i := rfl
/-- On an active slot `i ∈ S`, `multislotDensity f g S i = g i`. -/
@[simp, grind =] theorem multislotDensity_of_mem (f g : Fin T → 𝒳 → ℝ) {S : Finset (Fin T)}
    {i : Fin T} (hi : i ∈ S) : multislotDensity f g S i = g i := ite_eq_left hi
/-- On an inactive slot `i ∉ S`, `multislotDensity f g S i = f i`. -/
@[simp, grind =] theorem multislotDensity_of_notMem (f g : Fin T → 𝒳 → ℝ) {S : Finset (Fin T)}
    {i : Fin T} (hi : i ∉ S) : multislotDensity f g S i = f i := ite_eq_right hi
/-- When all slots are active (`S = Finset.univ`), `multislotDensity f g Finset.univ = g`. -/
@[simp] theorem multislotDensity_univ (f g : Fin T → 𝒳 → ℝ) :
    multislotDensity f g Finset.univ = g := by ext i x; simp [multislotDensity]

variable [MeasurableSpace 𝒳]

/-- Slotwise `IsDensity` preservation for `multislotDensity`. -/
theorem IsDensity.multislotDensity {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) (S : Finset (Fin T)) (i : Fin T) :
    IsDensity μ (Papers.arxiv_2303_02826.multislotDensity f g S i) := by
  by_cases hi : i ∈ S <;> [simpa [hi] using hg i; simpa [hi] using hf i]
/-- Slotwise `IsPosDensity` preservation for `multislotDensity`. -/
theorem IsPosDensity.multislotDensity {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i)) (S : Finset (Fin T))
    (i : Fin T) : IsPosDensity μ (Papers.arxiv_2303_02826.multislotDensity f g S i) := by
  by_cases hi : i ∈ S <;> [simpa [hi] using hg i; simpa [hi] using hf i]
/-- Multislot KL information number `I_S = periodicKLDiv μ (multislotDensity f g S) f`. -/
noncomputable def multislotKLDiv (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (S : Finset (Fin T)) : ℝ≥0∞ := periodicKLDiv μ (multislotDensity f g S) f
/-- Definitional unfolding of `multislotKLDiv`. -/
theorem multislotKLDiv_def (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (S : Finset (Fin T)) :
    multislotKLDiv μ f g S = periodicKLDiv μ (multislotDensity f g S) f := rfl
/-- At `S = Finset.univ`, `multislotKLDiv` coincides with `periodicKLDiv μ g f`. -/
@[simp] theorem multislotKLDiv_univ (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) :
    multislotKLDiv μ f g Finset.univ = periodicKLDiv μ g f := by simp [multislotKLDiv]
/-- Active-slot sum representation `I_S = (∑ i ∈ S, D(g_i ‖ f_i)) / T`. -/
theorem multislotKLDiv_eq_sum_mem {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (S : Finset (Fin T)) : multislotKLDiv μ f g S =
      (∑ i ∈ S, klDiv (densityMeasure μ (g i)) (densityMeasure μ (f i))) / (T : ℝ≥0∞) := by
  rw [multislotKLDiv_def, periodicKLDiv_def, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact congrArg (· / (T : ℝ≥0∞)) (Finset.sum_congr rfl fun i hi ↦ by simp [hi])
  · intro i _ hi; let _ := (hf i).isProbabilityMeasure_densityMeasure; simp [hi, klDiv_self]
/-- Positive finite first-moment condition on slotwise log-likelihood ratios under `g i`. -/
def HasPosFiniteFirstMomentLLR (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) : Prop :=
  ∀ i : Fin T, Integrable (fun x ↦ |Real.log (g i x / f i x)|) (densityMeasure μ (g i)) ∧
    0 < ∫ x, |Real.log (g i x / f i x)| ∂densityMeasure μ (g i)
/-- Definitional unfolding of `HasPosFiniteFirstMomentLLR`. -/
theorem hasPosFiniteFirstMomentLLR_def (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) :
    HasPosFiniteFirstMomentLLR μ f g = (∀ i : Fin T, Integrable
      (fun x ↦ |Real.log (g i x / f i x)|) (densityMeasure μ (g i)) ∧
      0 < ∫ x, |Real.log (g i x / f i x)| ∂densityMeasure μ (g i)) := rfl
/-- Characterization of `HasPosFiniteFirstMomentLLR`. -/
@[simp, grind =] theorem hasPosFiniteFirstMomentLLR_iff {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} :
    HasPosFiniteFirstMomentLLR μ f g ↔ ∀ i : Fin T, Integrable
      (fun x ↦ |Real.log (g i x / f i x)|) (densityMeasure μ (g i)) ∧
      0 < ∫ x, |Real.log (g i x / f i x)| ∂densityMeasure μ (g i) := Iff.rfl
/-- Positive finite second-moment condition on slotwise log-likelihood ratios under `g i`. -/
def HasPosFiniteSecondMomentLLR (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) : Prop :=
  ∀ i : Fin T, MemLp (fun x ↦ Real.log (g i x / f i x)) 2 (densityMeasure μ (g i)) ∧
    0 < ∫ x, (Real.log (g i x / f i x)) ^ 2 ∂densityMeasure μ (g i)
/-- Definitional unfolding of `HasPosFiniteSecondMomentLLR`. -/
theorem hasPosFiniteSecondMomentLLR_def (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) :
    HasPosFiniteSecondMomentLLR μ f g = (∀ i : Fin T,
      MemLp (fun x ↦ Real.log (g i x / f i x)) 2 (densityMeasure μ (g i)) ∧
      0 < ∫ x, (Real.log (g i x / f i x)) ^ 2 ∂densityMeasure μ (g i)) := rfl
/-- Characterization of `HasPosFiniteSecondMomentLLR`. -/
@[simp, grind =] theorem hasPosFiniteSecondMomentLLR_iff {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} :
    HasPosFiniteSecondMomentLLR μ f g ↔ ∀ i : Fin T,
      MemLp (fun x ↦ Real.log (g i x / f i x)) 2 (densityMeasure μ (g i)) ∧
      0 < ∫ x, (Real.log (g i x / f i x)) ^ 2 ∂densityMeasure μ (g i) := Iff.rfl
/-- Positive finite second moment implies positive finite first moment for slotwise LLRs. -/
theorem HasPosFiniteSecondMomentLLR.hasPosFiniteFirstMomentLLR {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hg : ∀ i, IsDensity μ (g i))
    (hV1 : HasPosFiniteSecondMomentLLR μ f g) : HasPosFiniteFirstMomentLLR μ f g := fun i ↦ by
  let _ := (hg i).isProbabilityMeasure_densityMeasure; obtain ⟨hL2, hsq⟩ := hV1 i
  have hint := memLp_one_iff_integrable.mp (hL2.mono_exponent (by norm_num))
  exact ⟨hint.norm, (integral_nonneg fun _ ↦ abs_nonneg _).lt_of_ne' fun heq ↦ hsq.ne'
    (integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      hint.norm).mp heq).mono fun _ hx ↦ by simp [abs_eq_zero.mp hx]))⟩
/-- Under positive densities and `HasPosFiniteFirstMomentLLR`, `multislotKLDiv` is finite. -/
theorem multislotKLDiv_ne_top [NeZero T] {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hM1 : HasPosFiniteFirstMomentLLR μ f g) (S : Finset (Fin T)) :
    multislotKLDiv μ f g S ≠ ⊤ := by
  rw [multislotKLDiv_def,
    periodicKLDiv_ne_top_iff_integrable (fun i ↦ IsPosDensity.multislotDensity hf hg S i) hf]
  intro i; by_cases hi : i ∈ S
  · simp only [multislotDensity_of_mem f g hi]
    exact (hM1 i).1.mono (((hg i).measurable.div (hf i).measurable).log).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp)
  · simp only [multislotDensity_of_notMem f g hi]
    exact (integrable_zero _ _ _).congr (Eventually.of_forall fun x ↦ by
      change (0 : ℝ) = Real.log (f i x / f i x); rw [div_self ((hf i).pos x).ne', Real.log_one])
/-- On nonempty `S`, positive densities and `HasPosFiniteFirstMomentLLR` give `0 < I_S`. -/
theorem multislotKLDiv_pos {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hM1 : HasPosFiniteFirstMomentLLR μ f g) {S : Finset (Fin T)} (hS : S.Nonempty) :
    0 < multislotKLDiv μ f g S := by
  obtain ⟨i₀, hi₀⟩ := hS; rw [multislotKLDiv_eq_sum_mem (fun i ↦ (hf i).isDensity) S]
  refine ENNReal.div_pos (ne_of_gt (lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun _ _ ↦ zero_le) hi₀))) (ENNReal.natCast_ne_top T)
  let _ := (hg i₀).isDensity.isProbabilityMeasure_densityMeasure
  let _ := (hf i₀).isDensity.isProbabilityMeasure_densityMeasure
  rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff]; intro heq
  have hrn1 : (densityMeasure μ (g i₀)).rnDeriv (densityMeasure μ (f i₀))
      =ᵐ[densityMeasure μ (f i₀)] 1 := heq ▸ Measure.rnDeriv_self _
  have hf1 := hrn1.mp ((rnDeriv_densityMeasure_ae_eq (hg i₀) (hf i₀)).mono
    fun _ h2 h1 ↦ h2.symm.trans h1)
  refine (hM1 i₀).2.ne' (integral_eq_zero_of_ae ?_)
  filter_upwards [((hg i₀).absolutelyContinuous_densityMeasure (hf i₀)).ae_le hf1] with x hx
  have hdiv : g i₀ x / f i₀ x = 1 := by
    simpa [ENNReal.toReal_ofReal (div_pos ((hg i₀).pos x) ((hf i₀).pos x)).le] using
      congrArg ENNReal.toReal hx
  simp [hdiv]

end MultislotModel

section MPSAlgorithm
variable {T : ℕ}

/-- Mixing probability mass function `p` supported on a family `𝒮` of candidate slot subsets. -/
def IsSlotMixingPMF (𝒮 : Finset (Finset (Fin T))) (p : Finset (Fin T) → ℝ) : Prop :=
  (∀ S ∈ 𝒮, 0 ≤ p S) ∧ ∑ S ∈ 𝒮, p S = 1
/-- Definitional unfolding of `IsSlotMixingPMF`. -/
theorem isSlotMixingPMF_def (𝒮 : Finset (Finset (Fin T))) (p : Finset (Fin T) → ℝ) :
    IsSlotMixingPMF 𝒮 p = ((∀ S ∈ 𝒮, 0 ≤ p S) ∧ ∑ S ∈ 𝒮, p S = 1) := rfl
/-- Characterization of `IsSlotMixingPMF`. -/
@[simp, grind =] theorem isSlotMixingPMF_iff {𝒮 : Finset (Finset (Fin T))}
    {p : Finset (Fin T) → ℝ} : IsSlotMixingPMF 𝒮 p ↔ (∀ S ∈ 𝒮, 0 ≤ p S) ∧ ∑ S ∈ 𝒮, p S = 1 :=
  Iff.rfl

variable [NeZero T] {𝒳 : Type*}

/-- Mixture Periodic Shiryaev (MPS) statistic `R_n`. -/
noncomputable def mpsStat (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (𝒮 : Finset (Finset (Fin T)))
    (p : Finset (Fin T) → ℝ) (n : ℕ) (ω : ℕ → 𝒳) : ℝ :=
  (1 / priorTail π n) * ∑ k ∈ Finset.Icc 1 n, π k * ∑ S ∈ 𝒮, p S *
    ∏ i ∈ Finset.Icc k n, (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))
/-- Definitional unfolding of `mpsStat`. -/
theorem mpsStat_def (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (𝒮 : Finset (Finset (Fin T)))
    (p : Finset (Fin T) → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    mpsStat f g π 𝒮 p n ω = (1 / priorTail π n) * ∑ k ∈ Finset.Icc 1 n, π k * ∑ S ∈ 𝒮, p S *
      ∏ i ∈ Finset.Icc k n, (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)) :=
  rfl
/-- Representation of `mpsStat` as a `p`-mixture of per-subset periodic Shiryaev statistics. -/
theorem mpsStat_eq_sum_slots (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (𝒮 : Finset (Finset (Fin T)))
    (p : Finset (Fin T) → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    mpsStat f g π 𝒮 p n ω = ∑ S ∈ 𝒮, p S * ((1 / priorTail π n) * ∑ k ∈ Finset.Icc 1 n, π k *
      ∏ i ∈ Finset.Icc k n,
        (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) := by
  simp only [mpsStat_def, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Mixture Periodic Shiryaev (MPS) stopping time `τ_{mps} = inf {n ≥ 1 : R_n > A}` in `ℕ∞`. -/
noncomputable def mpsStoppingTime (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (𝒮 : Finset (Finset (Fin T)))
    (p : Finset (Fin T) → ℝ) (A : ℝ) (ω : ℕ → 𝒳) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A < mpsStat f g π 𝒮 p n ω})
/-- Definitional unfolding of `mpsStoppingTime`. -/
theorem mpsStoppingTime_def (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) (𝒮 : Finset (Finset (Fin T)))
    (p : Finset (Fin T) → ℝ) (A : ℝ) (ω : ℕ → 𝒳) : mpsStoppingTime f g π 𝒮 p A ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A < mpsStat f g π 𝒮 p n ω}) := rfl

/-- Filtration measurability of `mpsStat` at observation time `n`. -/
theorem measurable_mpsStat [MeasurableSpace 𝒳] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (π : ℕ → ℝ)
    (𝒮 : Finset (Finset (Fin T))) (p : Finset (Fin T) → ℝ) (n : ℕ) :
    Measurable[obsFiltration 𝒳 n] (mpsStat f g π 𝒮 p n) := by
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 n
  refine measurable_const.mul (Finset.measurable_sum _ fun k hk ↦ measurable_const.mul
    (Finset.measurable_sum _ fun S _ ↦ measurable_const.mul
      (Finset.measurable_prod _ fun i hi ↦ ?_)))
  have hev := measurable_eval_obsFiltration (𝒳 := 𝒳)
    ((Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2
  have hm : Measurable (multislotDensity f g S (slotIdx T i)) := by
    by_cases h : slotIdx T i ∈ S <;> [simpa [h] using hg _; simpa [h] using hf _]
  exact (hm.comp hev).div ((hf _).comp hev)

private lemma sInf_natCast_image_le_iff {P : ℕ → Prop} {m : ℕ} (h1 : ∀ n, P n → 1 ≤ n) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) ≤ (m : ℕ∞) ↔ ∃ k ∈ Finset.Icc 1 m, P k := by
  refine ⟨fun hle ↦ ?_, fun ⟨k, hk, hkP⟩ ↦
    (sInf_le (Set.mem_image_of_mem _ hkP)).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)⟩
  by_contra hne; push Not at hne
  refine absurd (Nat.cast_le.mp ((le_sInf (a := ((m + 1 : ℕ) : ℕ∞)) ?_).trans hle)) (by omega)
  rintro _ ⟨k, hkP, rfl⟩; exact Nat.cast_le.mpr (by
    by_contra hkm; exact hne k (Finset.mem_Icc.mpr ⟨h1 k hkP, by omega⟩) hkP)

/-- Any positive-integer hitting time of adapted events is an observation stopping time. -/
theorem isObsStoppingTime_sInf_event [MeasurableSpace 𝒳] {P : ℕ → (ℕ → 𝒳) → Prop}
    (hP : ∀ k ≥ 1, MeasurableSet[obsFiltration 𝒳 k] {ω | P k ω}) :
    IsObsStoppingTime (fun ω ↦ sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ P n ω})) := by
  refine ⟨fun m ↦ ?_, fun _ ↦ le_sInf (by rintro _ ⟨k, ⟨hk1, _⟩, rfl⟩; exact Nat.cast_le.mpr hk1)⟩
  change MeasurableSet[obsFiltration 𝒳 m]
    {ω | sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ P n ω}) ≤ (m : ℕ∞)}
  rw [show {ω | sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ P n ω}) ≤ (m : ℕ∞)} =
      ⋃ k ∈ Finset.Icc 1 m, {ω | P k ω} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      sInf_natCast_image_le_iff (P := fun n ↦ 1 ≤ n ∧ P n ω) (fun _ h ↦ h.1)]
    exact ⟨fun ⟨k, hk, _, hA⟩ ↦ ⟨k, hk, hA⟩,
      fun ⟨k, hk, hA⟩ ↦ ⟨k, hk, (Finset.mem_Icc.mp hk).1, hA⟩⟩]
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
  exact Finset.measurableSet_biUnion _ fun k hk ↦
    ((obsFiltration 𝒳).mono (Finset.mem_Icc.mp hk).2) _ (hP k (Finset.mem_Icc.mp hk).1)

/-- For measurable `f, g`, `mpsStoppingTime` is an observation stopping time. -/
theorem isObsStoppingTime_mpsStoppingTime [MeasurableSpace 𝒳] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (π : ℕ → ℝ)
    (𝒮 : Finset (Finset (Fin T))) (p : Finset (Fin T) → ℝ) (A : ℝ) :
    IsObsStoppingTime (mpsStoppingTime f g π 𝒮 p A) :=
  isObsStoppingTime_sInf_event fun k _ ↦ by
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 k
    exact measurableSet_lt measurable_const (measurable_mpsStat hf hg π 𝒮 p k)

end MPSAlgorithm

section PriorConditions

/-- Exponential prior tail-rate condition: `0 ≤ d`, `0 < priorTail π n`, and
`log (priorTail π n) / n → -d` as `n → ∞`. -/
def HasPriorTailRate (π : ℕ → ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧ (∀ n, 0 < priorTail π n) ∧
    Tendsto (fun n : ℕ ↦ Real.log (priorTail π n) / (n : ℝ)) atTop (nhds (-d))
/-- Definitional unfolding of `HasPriorTailRate`. -/
theorem hasPriorTailRate_def (π : ℕ → ℝ) (d : ℝ) :
    HasPriorTailRate π d = (0 ≤ d ∧ (∀ n, 0 < priorTail π n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (priorTail π n) / (n : ℝ)) atTop (nhds (-d))) := rfl
/-- Characterization of `HasPriorTailRate`. -/
@[simp, grind =] theorem hasPriorTailRate_iff {π : ℕ → ℝ} {d : ℝ} :
    HasPriorTailRate π d ↔ 0 ≤ d ∧ (∀ n, 0 < priorTail π n) ∧
      Tendsto (fun n : ℕ ↦ Real.log (priorTail π n) / (n : ℝ)) atTop (nhds (-d)) := Iff.rfl
/-- Finite prior-entropy condition: summability of `n ↦ π (n + 1) * |log (π (n + 1))|`. -/
def HasFinitePriorEntropy (π : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ ↦ π (n + 1) * |Real.log (π (n + 1))|)
/-- Definitional unfolding of `HasFinitePriorEntropy`. -/
theorem hasFinitePriorEntropy_def (π : ℕ → ℝ) :
    HasFinitePriorEntropy π = Summable (fun n : ℕ ↦ π (n + 1) * |Real.log (π (n + 1))|) := rfl
/-- Characterization of `HasFinitePriorEntropy`. -/
@[simp, grind =] theorem hasFinitePriorEntropy_iff {π : ℕ → ℝ} :
    HasFinitePriorEntropy π ↔ Summable (fun n : ℕ ↦ π (n + 1) * |Real.log (π (n + 1))|) := Iff.rfl

/-- Every change-point prior tail `priorTail π n` is bounded above by `1`. -/
theorem priorTail_le_one {π : ℕ → ℝ} (hπ : IsChangePrior π) (n : ℕ) : priorTail π n ≤ 1 :=
  (antitone_nat_of_succ_le (fun m ↦ by
    linarith [priorTail_sub_succ hπ m, hπ.nonneg (n := m + 1) (by omega)])
    (Nat.zero_le n)).trans_eq (priorTail_zero hπ)

/-- Under `IsChangePrior π` and `HasPriorTailRate π d` with `0 < d`, `HasFinitePriorEntropy π`
holds automatically. -/
theorem hasFinitePriorEntropy_of_hasPriorTailRate_pos {π : ℕ → ℝ} {d : ℝ}
    (hπ : IsChangePrior π) (hd : HasPriorTailRate π d) (hd_pos : 0 < d) :
    HasFinitePriorEntropy π := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hd.2.2.eventually (Iio_mem_nhds (by linarith : -d < -(d / 2))))
  let M : ℕ := max N₀ 1; rw [hasFinitePriorEntropy_iff, ← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hπ.nonneg (by omega)) (abs_nonneg _))
    (fun k ↦ ?_) (((summable_nat_add_iff M).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith : -(d / 4) < 0)))).mul_left 2)
  set n := k + M
  have htail : priorTail π n ≤ Real.exp (-(d / 2) * (n : ℝ)) :=
    (Real.exp_log (hd.2.1 n)) ▸ Real.exp_le_exp.mpr ((div_lt_iff₀ (Nat.cast_pos.mpr
      (by omega))).mp (hN₀ n ((le_max_left _ _).trans (Nat.le_add_left M k)))).le
  have hπ_le : π (n + 1) ≤ priorTail π n := by
    linarith [priorTail_sub_succ hπ n, priorTail_nonneg hπ (n + 1)]
  have hmul : π (n + 1) * |Real.log (π (n + 1))| ≤ 2 * Real.sqrt (π (n + 1)) := by
    rcases (hπ.nonneg (n := n + 1) (by omega)).eq_or_lt with h0 | hp
    · simp [← h0]
    · set t := Real.sqrt (π (n + 1)); have ht : 0 < t := Real.sqrt_pos.mpr hp
      rw [abs_of_nonpos (Real.log_nonpos hp.le (hπ_le.trans (priorTail_le_one hπ n))),
        ← Real.sq_sqrt hp.le, Real.log_pow, show -(((2 : ℕ) : ℝ) * Real.log t) = 2 * Real.log t⁻¹ by
          rw [Real.log_inv]; push_cast; ring]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht)] :
        2 * Real.log t⁻¹ ≤ 2 * t⁻¹) (sq_nonneg t)).trans_eq (by field_simp [ht.ne'])
  exact (hmul.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hπ_le.trans htail))
    (by positivity))).trans_eq (by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 2; ring)

/-- Geometric prior `geomPrior ρ` (`0 < ρ < 1`) has tail rate `|log (1 - ρ)|`. -/
theorem hasPriorTailRate_geomPrior {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasPriorTailRate (geomPrior ρ) |Real.log (1 - ρ)| := by
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨abs_nonneg _, fun n ↦ by rw [priorTail_geomPrior hρ₀ hρ₁]; exact pow_pos h1ρ n, ?_⟩
  rw [abs_of_neg (Real.log_neg h1ρ (by linarith)), neg_neg]
  exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
    rw [priorTail_geomPrior hρ₀ hρ₁, Real.log_pow,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Closed-form prior entropy and `HasFinitePriorEntropy` for `geomPrior ρ` (`0 < ρ < 1`). -/
theorem tsum_geomPrior_abs_log {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasFinitePriorEntropy (geomPrior ρ) ∧
      (∑' n : ℕ, geomPrior ρ (n + 1) * |Real.log (geomPrior ρ (n + 1))|) =
        ((1 - ρ) / ρ) * Real.log (1 / (1 - ρ)) + Real.log (1 / ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hs1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := 1 - ρ)
    (by rw [Real.norm_of_nonneg h1ρ.le]; linarith)
  have hs2 : HasSum (fun n : ℕ ↦ (1 - ρ) ^ n * ρ) 1 := by
    simpa only [geomPrior_succ] using (isChangePrior_geomPrior hρ₀ hρ₁).hasSum
  have hs : HasSum (fun n : ℕ ↦ geomPrior ρ (n + 1) * |Real.log (geomPrior ρ (n + 1))|)
      (((1 - ρ) / ρ) * Real.log (1 / (1 - ρ)) + Real.log (1 / ρ)) := by
    convert (hs1.mul_left (ρ * Real.log (1 / (1 - ρ)))).add
      (hs2.mul_left (Real.log (1 / ρ))) using 1
    · ext n; rw [geomPrior_succ]
      have hlp : Real.log ((1 - ρ) ^ n * ρ) = (n : ℝ) * Real.log (1 - ρ) + Real.log ρ := by
        rw [Real.log_mul (pow_pos h1ρ n).ne' hρ₀.ne', Real.log_pow]
      have hle0 : Real.log ((1 - ρ) ^ n * ρ) ≤ 0 := by
        rw [hlp]; linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
          (Real.log_neg h1ρ (by linarith)).le, Real.log_neg hρ₀ hρ₁]
      rw [abs_of_nonpos hle0, hlp, one_div, Real.log_inv, one_div, Real.log_inv]; ring
    · field_simp [hρ₀.ne']; ring
  exact ⟨hs.summable, hs.tsum_eq⟩

end PriorConditions

section MultislotSLLN
variable {T : ℕ} [NeZero T] {𝒳 : Type*}

private def residueCount (T n : ℕ) (r : Fin T) : ℕ := (n + (T - 1 - r.1)) / T

private lemma lt_residueCount_iff {n q : ℕ} {r : Fin T} :
    q < residueCount T n r ↔ r.1 + q * T < n := by
  have hT := NeZero.pos T; have hr := r.2; rw [residueCount]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    by_contra hge; have := Nat.div_add_mod (n + (T - 1 - r.1)) T
    have := Nat.mod_lt (n + (T - 1 - r.1)) hT; have := Nat.mul_le_mul_left T (not_lt.mp hge)
    have := Nat.mul_comm q T; omega⟩
  have : (q + 1) * T ≤ n + (T - 1 - r.1) :=
    (Nat.mul_le_mul_right T (Nat.succ_le_of_lt h)).trans (Nat.div_mul_le_self _ T)
  have : (q + 1) * T = q * T + T := by ring
  omega

private lemma slotIdx_add_mul_period {k : ℕ} (hk : 1 ≤ k) :
    ∀ q : ℕ, slotIdx T (k + q * T) = slotIdx T k
  | 0 => by simp
  | q + 1 => by rw [show k + (q + 1) * T = (k + q * T) + T by ring, slotIdx_add_period T (by omega),
      slotIdx_add_mul_period hk q]

private lemma slotIdx_shift_bijective {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (fun r : Fin T ↦ slotIdx T (k + r.1)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq ↦ Fin.ext
    ((Nat.ModEq.add_left_cancel' (k - 1) (by
      simpa only [Nat.ModEq, slotIdx_val, show k + r₁.1 - 1 = k - 1 + r₁.1 by omega,
        show k + r₂.1 - 1 = k - 1 + r₂.1 by omega] using
        congrArg Fin.val heq)).eq_of_lt_of_lt r₁.2 r₂.2), rfl⟩

private lemma sum_Ico_eq_sum_residueCount {M : Type*} [AddCommMonoid M] (h : ℕ → M) (k n : ℕ) :
    ∑ i ∈ Finset.Ico k (k + n), h i =
      ∑ r : Fin T, ∑ q ∈ Finset.range (residueCount T n r), h (k + r.1 + q * T) := by
  have hT := NeZero.pos T
  rw [Finset.sum_sigma' Finset.univ (fun r ↦ Finset.range (residueCount T n r))
    (fun r q ↦ h (k + r.1 + q * T))]
  refine Finset.sum_nbij' (fun i : ℕ ↦ (⟨⟨(i - k) % T, Nat.mod_lt _ hT⟩, (i - k) / T⟩ :
      Σ _ : Fin T, ℕ)) (fun p : Σ _ : Fin T, ℕ ↦ k + p.1.1 + p.2 * T) ?_ ?_ ?_ ?_ ?_
  · intro i hi; obtain ⟨hik, _⟩ := Finset.mem_Ico.mp hi
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range, lt_residueCount_iff]
    have := Nat.div_add_mod (i - k) T; have := Nat.mul_comm ((i - k) / T) T; omega
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range,
      lt_residueCount_iff] at hp; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi; obtain ⟨hik, _⟩ := Finset.mem_Ico.mp hi; dsimp only
    have := Nat.div_add_mod (i - k) T; have := Nat.mul_comm ((i - k) / T) T; omega
  · intro p _; ext <;> dsimp only
    · rw [show k + p.1.1 + p.2 * T - k = T * p.2 + p.1.1 by rw [Nat.mul_comm]; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]
    · rw [show k + p.1.1 + p.2 * T - k = p.1.1 + p.2 * T by omega,
        Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt p.1.2, zero_add]
  · intro i hi; obtain ⟨hik, _⟩ := Finset.mem_Ico.mp hi; dsimp only
    have := Nat.div_add_mod (i - k) T; have := Nat.mul_comm ((i - k) / T) T
    exact congrArg h (by omega)

/-- Post-change observations along a fixed period residue `k + r + q * T` are i.i.d. -/
theorem iIndepFun_residue_eval [MeasurableSpace 𝒳] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) {k : ℕ} (hk : 1 ≤ k) (r : Fin T) :
    iIndepFun (fun q (ω : ℕ → 𝒳) ↦ ω (k + r.1 + q * T)) (changePointLaw μ f g k) ∧
      ∀ q : ℕ, HasLaw (fun ω : ℕ → 𝒳 ↦ ω (k + r.1 + q * T))
        (densityMeasure μ (g (slotIdx T (k + r.1)))) (changePointLaw μ f g k) := by
  let fac : ℕ → Measure 𝒳 := fun n ↦ if n = 0 then densityMeasure μ (f 0)
    else if n < k then densityMeasure μ (f (slotIdx T n)) else densityMeasure μ (g (slotIdx T n))
  let _ : ∀ n, IsProbabilityMeasure (fac n) := fun n ↦ by
    dsimp only [fac]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
      exact (hf _).isProbabilityMeasure_densityMeasure;
      exact (hg _).isProbabilityMeasure_densityMeasure]
  rw [changePointLaw_def]
  refine ⟨(TauCeti.Probability.iIndepFun_eval_infinitePi fac).precomp fun _ _ h ↦
      Nat.eq_of_mul_eq_mul_right (NeZero.pos T) (Nat.add_left_cancel h), fun q ↦ ?_⟩
  rw [← show fac (k + r.1 + q * T) = densityMeasure μ (g (slotIdx T (k + r.1))) by
    dsimp only [fac]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
      slotIdx_add_mul_period (T := T) (by omega) q]]
  exact (measurePreserving_eval_infinitePi fac (k + r.1 + q * T)).hasLaw

private lemma abs_residueCount_div_sub_inv_le {n : ℕ} (hn : 1 ≤ n) (r : Fin T) :
    |(residueCount T n r : ℝ) / (n : ℝ) - 1 / (T : ℝ)| ≤ 1 / (n : ℝ) := by
  have hT := NeZero.pos T; have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := Nat.div_add_mod (n + (T - 1 - r.1)) T; have := Nat.mod_lt (n + (T - 1 - r.1)) hT
  have := r.2; have := Nat.mul_comm ((n + (T - 1 - r.1)) / T) T
  have hlo : (n : ℝ) ≤ (residueCount T n r : ℝ) * T + T := by
    exact_mod_cast (show n ≤ residueCount T n r * T + T by rw [residueCount]; omega)
  have hhi : (residueCount T n r : ℝ) * T ≤ (n : ℝ) + T := by
    exact_mod_cast (show residueCount T n r * T ≤ n + T by rw [residueCount]; omega)
  rw [div_sub_div _ _ hn0.ne' hT0.ne', abs_div, abs_of_pos (mul_pos hn0 hT0),
     div_le_div_iff₀ (mul_pos hn0 hT0) hn0]
  nlinarith [abs_le.mpr (⟨by linarith, by linarith⟩ :
    -((T : ℝ)) ≤ (residueCount T n r : ℝ) * T - (n : ℝ) * 1 ∧
      (residueCount T n r : ℝ) * T - (n : ℝ) * 1 ≤ T)]

private lemma residueCount_le_self (n : ℕ) (r : Fin T) : residueCount T n r ≤ n := by
  have hT1 := NeZero.pos T; have := r.2; have := Nat.div_mul_le_self (n + (T - 1 - r.1)) T
  by_contra hgt
  have : (n + 1) * T ≤ residueCount T n r * T :=
    Nat.mul_le_mul_right T (Nat.succ_le_of_lt (not_le.mp hgt))
  have : (n + 1) * T = n * T + T := by ring
  have : n ≤ n * T := by simpa using Nat.mul_le_mul_left n hT1
  rw [residueCount] at *; omega

private lemma toReal_periodicKLDiv_eq_sum_shift [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hfin : periodicKLDiv μ g f ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (periodicKLDiv μ g f).toReal = ∑ r : Fin T, (1 / (T : ℝ)) *
      ∫ x, Real.log (g (slotIdx T (k + r.1)) x / f (slotIdx T (k + r.1)) x)
        ∂densityMeasure μ (g (slotIdx T (k + r.1))) := by
  rw [toReal_periodicKLDiv_eq_sum_integral_densityMeasure hg hf hfin, div_eq_inv_mul, one_div,
    Finset.mul_sum]
  exact (Finset.sum_bijective (fun r : Fin T ↦ slotIdx T (k + r.1))
    (slotIdx_shift_bijective (T := T) hk) (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm

/-- Strong law of large numbers for i.p.i.d. log-likelihood ratios starting at `k ≥ 1`. -/
theorem tendsto_periodicLLR_avg_ae [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hfin : periodicKLDiv μ g f ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂changePointLaw μ f g k, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Ico k (k + n),
      Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)))
      atTop (nhds (periodicKLDiv μ g f).toReal) := by
  let P := changePointLaw μ f g k
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) k
  have hint_slot := (periodicKLDiv_ne_top_iff_integrable hg hf).mp hfin
  let llr (j : Fin T) (x : 𝒳) : ℝ := Real.log (g j x / f j x)
  have hm (j : Fin T) : Measurable (llr j) := ((hg j).measurable.div (hf j).measurable).log
  let Y (r : Fin T) (q : ℕ) (ω : ℕ → 𝒳) : ℝ := llr (slotIdx T (k + r.1)) (ω (k + r.1 + q * T))
  have hslln (r : Fin T) : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ q ∈ Finset.range m, Y r q ω) / (m : ℝ))
      atTop (nhds (∫ x, llr (slotIdx T (k + r.1)) x
        ∂densityMeasure μ (g (slotIdx T (k + r.1))))) := by
    obtain ⟨hind, hlaw⟩ := iIndepFun_residue_eval (fun i ↦ (hf i).isDensity)
      (fun i ↦ (hg i).isDensity) hk r
    have hmean : ∫ ω, Y r 0 ω ∂P =
        ∫ x, llr (slotIdx T (k + r.1)) x ∂densityMeasure μ (g (slotIdx T (k + r.1))) :=
      (hlaw 0).integral_comp (hm (slotIdx T (k + r.1))).aestronglyMeasurable
    simpa only [← hmean, div_eq_inv_mul] using ProbabilityTheory.strong_law_ae_real (μ := P) (Y r)
      ((hlaw 0).integrable_comp (hint_slot _))
      (fun _ _ hij ↦ (Kernel.iIndepFun.comp hind (fun _ ↦ llr _) (fun _ ↦ hm _)).indepFun hij)
      fun q ↦ (IdentDistrib.mk (hlaw q).aemeasurable (hlaw 0).aemeasurable
        ((hlaw q).map_eq.trans (hlaw 0).map_eq.symm)).comp (hm _)
  have hfreq (r : Fin T) :
      Tendsto (fun n : ℕ ↦ (residueCount T n r : ℝ) / (n : ℝ)) atTop (nhds (1 / (T : ℝ))) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hε
      ⟨N + 1, fun n hn ↦ by
        rw [Real.dist_eq]; exact (abs_residueCount_div_sub_inv_le (by omega) r).trans_lt
          ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)).trans_lt hN)⟩
  have hrc (r : Fin T) : Tendsto (fun n : ℕ ↦ residueCount T n r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun q ↦ match q with
      | 0 => ⟨0, fun _ _ ↦ Nat.zero_le _⟩
      | q + 1 => ⟨r.1 + q * T + 1, fun _ _ ↦ Nat.succ_le_of_lt (lt_residueCount_iff.mpr (by omega))⟩
  filter_upwards [ae_all_iff.mpr hslln] with ω hω
  rw [toReal_periodicKLDiv_eq_sum_shift hf hg hfin hk]
  refine (tendsto_finsetSum Finset.univ fun r _ ↦
    (hfreq r).mul ((hω r).comp (hrc r))).congr' (eventually_atTop.mpr ⟨T + 1, fun n hn ↦ ?_⟩)
  dsimp only [Function.comp_def]
  rw [sum_Ico_eq_sum_residueCount (T := T) (fun i ↦ llr (slotIdx T i) (ω i)) k n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc_ne : (residueCount T n r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lt_residueCount_iff.mpr (by have := r.2; omega)))
  rw [Finset.sum_congr rfl fun q _ ↦ show Y r q ω =
    llr (slotIdx T (k + r.1 + q * T)) (ω (k + r.1 + q * T)) by
      dsimp only [Y]; rw [slotIdx_add_mul_period (T := T) (by omega) q]]
  field_simp [hc_ne]

/-- Almost-sure convergence of the post-change multislot log-likelihood-ratio sample average to
`I_S = (multislotKLDiv μ f g S).toReal` under `changePointLaw μ f (multislotDensity f g S) k`. -/
theorem tendsto_multislotLLR_avg_ae [MeasurableSpace 𝒳] {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hM1 : HasPosFiniteFirstMomentLLR μ f g) (S : Finset (Fin T)) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂changePointLaw μ f (multislotDensity f g S) k,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Ico k (k + n),
        Real.log (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)))
        atTop (nhds (multislotKLDiv μ f g S).toReal) :=
  tendsto_periodicLLR_avg_ae hf (fun i ↦ IsPosDensity.multislotDensity hf hg S i)
    (multislotKLDiv_ne_top hf hg hM1 S) hk

end MultislotSLLN

section DetectionDelayLowerBound
variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma measurableSet_stoppingTime_eq_obsFiltration {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) {m : ℕ} (_ : 1 ≤ m) :
    MeasurableSet[obsFiltration 𝒳 m] {ω | τ ω = (m : ℕ∞)} := by
  rw [show {ω | τ ω = (m : ℕ∞)} = {ω | τ ω ≤ (m : ℕ∞)} \ {ω | τ ω ≤ ((m - 1 : ℕ) : ℕ∞)} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; cases τ ω <;> [simp; (norm_cast; omega)]]
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
  exact (hτ.isStoppingTime m).diff (((obsFiltration 𝒳).mono (Nat.sub_le m 1)) _
    (hτ.isStoppingTime (m - 1)))

/-- Pre-change stopping probability before `M + 1` is bounded by `α / priorTail π M`. -/
theorem preChangeLaw_lt_le_div_priorTail {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ}
    (hπ : IsChangePrior π) {M : ℕ} (hTail : 0 < priorTail π M) {α : ℝ} {τ : (ℕ → 𝒳) → ℕ∞}
    (hFA : falseAlarmProb μ f π τ ≤ ENNReal.ofReal α) :
    preChangeLaw μ f {ω | τ ω < ((M + 1 : ℕ) : ℕ∞)} ≤ ENNReal.ofReal (α / priorTail π M) := by
  have hmul : ENNReal.ofReal (priorTail π M) * preChangeLaw μ f {ω | τ ω < ((M + 1 : ℕ) : ℕ∞)} ≤
      falseAlarmProb μ f π τ := by
    rw [falseAlarmProb_def, priorTail_def, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ hπ.nonneg (by omega)) (hπ.summable.comp_injective fun _ _ h ↦ by omega),
      ← ENNReal.tsum_mul_right]
    refine (tsum_le_tsum fun r ↦ ?_).trans (tsum_comp_le_tsum_of_injective (f := (· + M))
      (fun _ _ h ↦ Nat.add_right_cancel h)
      (fun j : ℕ ↦ ENNReal.ofReal (π (j + 1)) * preChangeLaw μ f {ω | τ ω < ((j + 1 : ℕ) : ℕ∞)}))
    rw [show M + 1 + r = (r + M) + 1 by omega]
    exact mul_le_mul_of_nonneg_left (measure_mono fun ω hω ↦
      lt_of_lt_of_le (show τ ω < _ from hω) (Nat.cast_le.mpr (by omega))) zero_le
  rcases le_or_gt α 0 with hα0 | _
  · have h0 := (hmul.trans hFA).trans_eq (ENNReal.ofReal_of_nonpos hα0)
    rw [nonpos_iff_eq_zero, mul_eq_zero] at h0
    rw [h0.resolve_left (ENNReal.ofReal_pos.mpr hTail).ne']; exact zero_le
  · rw [ENNReal.ofReal_div_of_pos hTail]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hTail).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hmul.trans hFA)

private lemma eventually_Ioo_nhdsGT {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), α ∈ Ioo 0 b :=
  eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Iio_mem_nhds hb) fun _ h1 h0 ↦ ⟨h0, h1⟩)

private lemma tendsto_abs_log_nhdsGT :
    Tendsto (fun α : ℝ ↦ |Real.log α|) (nhdsWithin 0 (Ioi 0)) atTop :=
  (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
    ((eventually_Ioo_nhdsGT zero_lt_one).mono fun _ h ↦ (abs_of_neg (Real.log_neg h.1 h.2)).symm)

private lemma tendsto_measure_max_llr_gt_zero {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hpos : 0 < periodicKLDiv μ g f) (hfin : periodicKLDiv μ g f ≠ ⊤)
    {ν : ℕ} (hν : 1 ≤ ν) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ changePointLaw μ f g ν
      {ω | ∃ m ∈ Finset.Ico ν (ν + N), ((periodicKLDiv μ g f).toReal + η) * (N : ℝ) <
        ∑ i ∈ Finset.Icc ν m, Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))})
      atTop (nhds 0) := by
  let P := changePointLaw μ f g ν
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) ν
  set I := (periodicKLDiv μ g f).toReal; have hI_pos : 0 < I := ENNReal.toReal_pos hpos.ne' hfin
  let Z (i : ℕ) (ω : ℕ → 𝒳) : ℝ := Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))
  let E (N : ℕ) : Set (ℕ → 𝒳) :=
    {ω | ∃ m ∈ Finset.Ico ν (ν + N), (I + η) * (N : ℝ) < ∑ i ∈ Finset.Icc ν m, Z i ω}
  have hE_m (N : ℕ) : MeasurableSet (E N) := by
    rw [show E N = ⋃ m ∈ Finset.Ico ν (ν + N),
      {ω | (I + η) * (N : ℝ) < ∑ i ∈ Finset.Icc ν m, Z i ω} by ext ω; simp [E]]
    exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ ↦ (((hg _).measurable.comp (measurable_pi_apply i)).div
        ((hf _).measurable.comp (measurable_pi_apply i))).log)
  have hae : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ (E N).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω) atTop (nhds 0) := by
    filter_upwards [tendsto_periodicLLR_avg_ae hf hg hfin hν] with ω hω
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hω.eventually (Iio_mem_nhds (by linarith : I < I + η / 2)))
    let M := max M₀ 1; let B : ℝ := ∑ n ∈ Finset.Ico 1 M, |∑ i ∈ Finset.Ico ν (ν + n), Z i ω|
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / (η / 2))
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ 1) fun N hN ↦ ?_
    have hnot : ω ∉ E N := by
      rintro ⟨m, hm, hgt⟩; obtain ⟨hνm, hmN⟩ := Finset.mem_Ico.mp hm
      set n := m + 1 - ν; have hn1 : 1 ≤ n := by omega
      rw [show Finset.Icc ν m = Finset.Ico ν (ν + n) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega] at hgt
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr ((le_max_right _ _).trans hN)
      rcases lt_or_ge n M with hltM | hgeM
      · have hleB : ∑ i ∈ Finset.Ico ν (ν + n), Z i ω ≤ B := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun k ↦ |∑ i ∈ Finset.Ico ν (ν + k), Z i ω|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_Ico.mpr ⟨hn1, hltM⟩))
        nlinarith [(div_lt_iff₀ (half_pos hη)).mp
          (hN₁.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hN)))]
      · have := (inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn1)).mp
          (by simpa only [one_div] using hM₀ n ((le_max_left _ _).trans hgeM))
        nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n ≤ N by omega))
          (show 0 ≤ I + η / 2 by linarith)]
    simp [hnot]
  simpa only [lintegral_indicator_one (hE_m _), lintegral_const, zero_mul] using
    tendsto_lintegral_of_dominated_convergence (F := fun N ↦ (E N).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞))
      (f := fun _ ↦ 0) (bound := fun _ ↦ 1) (fun N ↦ measurable_const.indicator (hE_m N))
      (fun N ↦ Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ E N <;> simp [h]) (by simp) hae

/-- Universal first-order asymptotic lower bound on `avgDetectionDelay` across all stopping times in
`falseAlarmClass μ f π α` as `α → 0⁺`. -/
theorem periodic_avgDetectionDelay_lower_bound {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hpos : 0 < periodicKLDiv μ g f) (hfin : periodicKLDiv μ g f ≠ ⊤) {π : ℕ → ℝ} {d : ℝ}
    (hπ : IsChangePrior π) (hA1 : HasPriorTailRate π d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      ENNReal.ofReal ((1 - ε) * (|Real.log α| / ((periodicKLDiv μ g f).toReal + d))) ≤
        ⨅ τ ∈ falseAlarmClass μ f π α, avgDetectionDelay μ f g π τ := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact Eventually.of_forall fun _ ↦ by
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (div_nonneg (abs_nonneg _) (add_nonneg ENNReal.toReal_nonneg hA1.1)))]; exact zero_le
  set I := (periodicKLDiv μ g f).toReal
  have hI_pos : 0 < I := ENNReal.toReal_pos hpos.ne' hfin
  have hId_pos : 0 < I + d := by linarith [hA1.1]
  set δ := ε / 5 with hδ_def; have hδ_pos : 0 < δ := by positivity
  set η := δ * (I + d) / 2 with hη_def; have hη_pos : 0 < η := by positivity
  obtain ⟨K, hK_sum⟩ : ∃ K : ℕ, 1 - δ ≤ ∑ k ∈ Finset.range K, π (k + 1) :=
    let ⟨K, hK⟩ := eventually_atTop.mp (hπ.hasSum.tendsto_sum_nat.eventually
      (Ioi_mem_nhds (by linarith : 1 - δ < 1))); ⟨K, (hK K le_rfl).le⟩
  let N (α : ℝ) : ℕ := ⌊(1 - 2 * δ) * (|Real.log α| / (I + d))⌋₊
  have hα_Ioo := eventually_Ioo_nhdsGT zero_lt_one
  have hN_atTop : Tendsto N (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.congr (fun α ↦ show ((1 - 2 * δ) / (I + d)) *
      |Real.log α| = (1 - 2 * δ) * (|Real.log α| / (I + d)) by ring)
      (tendsto_abs_log_nhdsGT.const_mul_atTop (div_pos (by linarith [hδ_def]) hId_pos)))
  let P_k (k : ℕ) := changePointLaw μ f g (k + 1)
  let Z (i : ℕ) (ω : ℕ → 𝒳) : ℝ := Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))
  let E₃ (k M : ℕ) : Set (ℕ → 𝒳) := {ω | ∃ m ∈ Finset.Ico (k + 1) (k + 1 + M),
    (I + η) * (M : ℝ) < ∑ i ∈ Finset.Icc (k + 1) m, Z i ω}
  have hstep_bound (k M : ℕ) {α : ℝ} (hα : 0 < α) {τ : (ℕ → 𝒳) → ℕ∞}
      (hτ_mem : τ ∈ falseAlarmClass μ f π α) :
      P_k k {ω | τ ω < ((k + 1 + M : ℕ) : ℕ∞)} ≤
        ENNReal.ofReal (Real.exp ((I + η) * (M : ℝ)) * (α / priorTail π (k + M))) +
          P_k k (E₃ k M) := by
    obtain ⟨hτ, hFA⟩ := hτ_mem
    let A (m : ℕ) : Set (ℕ → 𝒳) :=
      {ω | τ ω = (m : ℕ∞)} ∩ {ω | ∑ i ∈ Finset.Icc (k + 1) m, Z i ω ≤ (I + η) * (M : ℝ)}
    have hsub : {ω | τ ω < ((k + 1 + M : ℕ) : ℕ∞)} ⊆
        (⋃ m ∈ Finset.Ico 1 (k + 1 + M), A m) ∪ E₃ k M := fun ω hω ↦ by
      have h1 := hτ.one_le ω; change τ ω < _ at hω
      lift τ ω to ℕ using (lt_of_lt_of_le hω le_top).ne with m hm
      have hm_lt : m < k + 1 + M := Nat.cast_lt.mp hω
      have hm1 : 1 ≤ m := Nat.cast_le.mp h1
      rcases le_or_gt (∑ i ∈ Finset.Icc (k + 1) m, Z i ω) ((I + η) * (M : ℝ)) with hle | hgt
      · exact Or.inl (Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hm1, hm_lt⟩) ⟨hm.symm, hle⟩)
      · refine Or.inr ⟨m, Finset.mem_Ico.mpr ⟨?_, hm_lt⟩, hgt⟩
        by_contra hlt; rw [Finset.Icc_eq_empty_of_lt (not_le.mp hlt), Finset.sum_empty] at hgt
        linarith [mul_nonneg (show 0 ≤ I + η by linarith) (Nat.cast_nonneg M)]
    have hPinf := preChangeLaw_lt_le_div_priorTail hπ (hA1.2.1 (k + M)) hFA
    rw [show k + M + 1 = k + 1 + M by omega] at hPinf
    have hA_le (m : ℕ) (hm : m ∈ Finset.Ico 1 (k + 1 + M)) :
        P_k k (A m) ≤ ENNReal.ofReal (Real.exp ((I + η) * (M : ℝ))) *
          preChangeLaw μ f {ω | τ ω = (m : ℕ∞)} := by
      have hm1 := (Finset.mem_Ico.mp hm).1
      have hAm : MeasurableSet[obsFiltration 𝒳 m] (A m) := by
        let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
        refine (measurableSet_stoppingTime_eq_obsFiltration hτ hm1).inter
          (measurableSet_le (Finset.measurable_sum _ fun i hi ↦ ?_) measurable_const)
        have hev := measurable_eval_obsFiltration (𝒳 := 𝒳)
          (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ i) (Finset.mem_Icc.mp hi).2
        exact (((hg _).measurable.comp hev).div ((hf _).measurable.comp hev)).log
      rw [changePointLaw_apply_eq_setLIntegral_preChangeLaw hf hg (Nat.succ_pos k) hAm]
      refine (setLIntegral_mono' (((obsFiltration 𝒳).le m) _ hAm) fun ω hω ↦ ?_).trans
        ((by simp : ∫⁻ _ in A m, ENNReal.ofReal (Real.exp ((I + η) * (M : ℝ))) ∂preChangeLaw μ f =
          ENNReal.ofReal (Real.exp ((I + η) * (M : ℝ))) * preChangeLaw μ f (A m)).trans_le
          (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le))
      refine ENNReal.ofReal_le_ofReal ((show ∏ i ∈ Finset.Icc (k + 1) m,
        (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)) =
          Real.exp (∑ i ∈ Finset.Icc (k + 1) m, Z i ω) by
            rw [Real.exp_sum]; exact Finset.prod_congr rfl fun _ _ ↦
              (Real.exp_log (div_pos ((hg _).pos _) ((hf _).pos _))).symm) ▸
        Real.exp_le_exp.mpr hω.2)
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add ?_ le_rfl)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hA_le).trans ?_)
    rw [← Finset.mul_sum, ← measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦
        Set.disjoint_left.mpr fun ω h1 h2 ↦
          hne (Nat.cast_injective ((show τ ω = (m₁ : ℕ∞) from h1).symm.trans h2)))
      (fun m hm ↦ ((obsFiltration 𝒳).le m) _ (measurableSet_stoppingTime_eq_obsFiltration hτ
        (Finset.mem_Ico.mp hm).1))]
    refine mul_le_mul_of_nonneg_left ((measure_mono fun ω hω ↦ ?_).trans hPinf) zero_le
    obtain ⟨m, hm, hτm⟩ := Set.mem_iUnion₂.mp hω
    change τ ω < _; rw [hτm]; exact Nat.cast_lt.mpr (Finset.mem_Ico.mp hm).2
  have hk_ev (k : ℕ) : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      ENNReal.ofReal (Real.exp ((I + η) * (N α : ℝ)) * (α / priorTail π (k + N α))) +
        P_k k (E₃ k (N α)) ≤ ENNReal.ofReal δ := by
    have ht1 : Tendsto (fun α : ℝ ↦
        ENNReal.ofReal (Real.exp ((I + η) * (N α : ℝ)) * (α / priorTail π (k + N α))))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      rw [← ENNReal.ofReal_zero]; refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      have hexp : Tendsto (fun α : ℝ ↦ Real.exp ((d + η) * (k : ℝ) - δ * |Real.log α|))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa only [Function.comp_def, sub_eq_add_neg] using
          Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot
            (Filter.tendsto_neg_atTop_atBot.comp (tendsto_abs_log_nhdsGT.const_mul_atTop hδ_pos)))
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
        (hA1.2.2.eventually (Ioi_mem_nhds (show -(d + η) < -d by linarith)))
      refine squeeze_zero'
        (hα_Ioo.mono fun α hα ↦ mul_nonneg (Real.exp_pos _).le (div_nonneg hα.1.le (hA1.2.1 _).le))
        ((hα_Ioo.and (hN_atTop.eventually (eventually_ge_atTop (max L₀ 1)))).mono
          fun α ⟨⟨hα0, hα1⟩, hNα⟩ ↦ ?_) hexp
      have hM_pos : (0 : ℝ) < ((k + N α : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by have := (le_max_right L₀ 1).trans hNα; omega)
      have htail_ge : Real.exp (-(d + η) * ((k + N α : ℕ) : ℝ)) ≤ priorTail π (k + N α) :=
        (Real.exp_le_exp.mpr ((lt_div_iff₀ hM_pos).mp (hL₀ (k + N α)
          ((le_max_left L₀ 1).trans (hNα.trans (Nat.le_add_left _ _))))).le).trans_eq
          (Real.exp_log (hA1.2.1 _))
      have hdiv_le : α / priorTail π (k + N α) ≤
          Real.exp (-|Real.log α| + (d + η) * ((k + N α : ℕ) : ℝ)) :=
        (div_le_div_of_nonneg_left hα0.le (Real.exp_pos _) htail_ge).trans_eq (by
          rw [abs_of_neg (Real.log_neg hα0 hα1), neg_neg, Real.exp_add, Real.exp_log hα0,
            div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring)
      refine (mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmul : (I + d + 2 * η) * (N α : ℝ) ≤ (1 + δ) * (1 - 2 * δ) * |Real.log α| :=
        (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by linarith [hδ_def])
          (div_nonneg (abs_nonneg _) hId_pos.le))) (by linarith)).trans_eq (by
            rw [show I + d + 2 * η = (1 + δ) * (I + d) by rw [hη_def]; ring]
            field_simp [hId_pos.ne'])
      push_cast; nlinarith [sq_nonneg δ, abs_nonneg (Real.log α)]
    have ht2 : Tendsto (fun α : ℝ ↦ P_k k (E₃ k (N α))) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (tendsto_measure_max_llr_gt_zero hf hg hpos hfin (Nat.le_add_left 1 k) hη_pos).comp hN_atTop
    have h12 : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (Real.exp ((I + η) * (N α : ℝ)) *
        (α / priorTail π (k + N α))) + P_k k (E₃ k (N α))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [zero_add] using ht1.add ht2
    exact (h12.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).mono fun _ h ↦ h.le
  have hlarge_log : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      (1 - ε) * (|Real.log α| / (I + d)) ≤ (1 - δ) * (1 - δ) * (N α : ℝ) := by
    have hc_pos : 0 < (1 - δ) * (1 - δ) * (1 - 2 * δ) - (1 - ε) := by
      rw [hδ_def]; nlinarith [sq_nonneg ε]
    obtain ⟨B, hB⟩ := exists_nat_gt
      ((1 - δ) * (1 - δ) / (((1 - δ) * (1 - δ) * (1 - 2 * δ) - (1 - ε)) / (I + d)))
    refine (tendsto_abs_log_nhdsGT.eventually (eventually_ge_atTop (B : ℝ))).mono fun α hαB ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (show (1 - 2 * δ) * (|Real.log α| / (I + d)) - 1 ≤
      (N α : ℝ) by linarith [Nat.lt_floor_add_one ((1 - 2 * δ) * (|Real.log α| / (I + d)))])
      (show 0 ≤ (1 - δ) * (1 - δ) by nlinarith [hδ_def])
    have h2 := ((div_lt_iff₀ (div_pos hc_pos hId_pos)).mp (hB.trans_le hαB)).le
    linarith [show (1 - δ) * (1 - δ) * ((1 - 2 * δ) * (|Real.log α| / (I + d)) - 1) =
      ((1 - δ) * (1 - δ) * (1 - 2 * δ) / (I + d)) * |Real.log α| - (1 - δ) * (1 - δ) by ring,
      show |Real.log α| * (((1 - δ) * (1 - δ) * (1 - 2 * δ) - (1 - ε)) / (I + d)) =
      ((1 - δ) * (1 - δ) * (1 - 2 * δ) / (I + d)) * |Real.log α| -
        (1 - ε) * (|Real.log α| / (I + d)) by ring]
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr fun k _ ↦ hk_ev k,
    hα_Ioo, hlarge_log] with α hk_all hα hlog_le
  refine le_iInf₂ fun τ hτ_mem ↦ ?_; rw [avgDetectionDelay_eq_tsum]
  have hsum_ge : (1 - δ) * (1 - δ) * (N α : ℝ) ≤
      (∑ k ∈ Finset.range K, π (k + 1)) * ((1 - δ) * (N α : ℝ)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK_sum
      (mul_nonneg (by linarith [hδ_def]) (Nat.cast_nonneg (N α)))
  refine (ENNReal.ofReal_le_ofReal (hlog_le.trans hsum_ge)).trans ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (hπ.nonneg (by omega))
    (mul_nonneg (by linarith [hδ_def]) (Nat.cast_nonneg _))), Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.ofReal_mul (hπ.nonneg (by omega)), ENNReal.ofReal_mul (by linarith [hδ_def]),
        ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal (1 - δ)) (N α : ℝ≥0∞)]]
  refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ zero_le).trans
    (sum_le_tsum (Finset.range K))
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) (k + 1)
  let S_lt : Set (ℕ → 𝒳) := {ω | τ ω < ((k + 1 + N α : ℕ) : ℕ∞)}
  have hS_m : MeasurableSet S_lt := by
    rw [show S_lt = {ω | τ ω ≤ ((k + N α : ℕ) : ℕ∞)} by
      ext ω; simp only [S_lt, Set.mem_ofPred_eq]; cases τ ω <;> [simp; (norm_cast; omega)]]
    exact ((obsFiltration 𝒳).le (k + N α)) _ (hτ_mem.1.isStoppingTime _)
  have hP_ge : ENNReal.ofReal (1 - δ) ≤ (P_k k) S_ltᶜ := by
    rw [prob_compl_eq_one_sub hS_m, ENNReal.ofReal_sub 1 hδ_pos.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left ((hstep_bound k (N α) hα.1 hτ_mem).trans (hk_all k hk)) 1
  refine (mul_le_mul_of_nonneg_left hP_ge zero_le).trans
    ((lintegral_indicator_const hS_m.compl (N α : ℝ≥0∞)).symm.trans_le (lintegral_mono fun ω ↦ ?_))
  by_cases hω : ω ∈ S_ltᶜ
  · rw [Set.indicator_of_mem hω]; have hge : ((k + 1 + N α : ℕ) : ℕ∞) ≤ τ ω := not_lt.mp hω
    cases hτ_val : τ ω with
    | top => simp
    | coe j =>
      rw [hτ_val] at hge; have hj : k + 1 + N α ≤ j := Nat.cast_le.mp hge
      rw [show ((j : ℕ∞) - ((k + 1 : ℕ) : ℕ∞)).toENNReal = ((j - (k + 1) : ℕ) : ℝ≥0∞) by norm_cast]
      exact Nat.cast_le.mpr (by omega)
  · simp [hω]

private lemma avgDetectionDelay_le_condDetectionDelay {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) {π : ℕ → ℝ} (hπ : IsChangePrior π)
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) :
    avgDetectionDelay μ f g π τ ≤ condDetectionDelay μ f g π τ := by
  rw [condDetectionDelay_def]
  set D := jointChangePointLaw μ f g π {p | (p.1 : ℕ∞) ≤ τ p.2}
  have hD1 : D ≤ 1 := by
    dsimp only [D]; rw [jointChangePointLaw_ge_eq_one_sub_falseAlarmProb hπ hτ hf hg]
    exact tsub_le_self
  rcases eq_or_ne D 0 with hD0 | hD0
  · rw [hD0]; rcases eq_or_ne (avgDetectionDelay μ f g π τ) 0 with h0 | h0 <;>
      [simp [h0]; (rw [ENNReal.div_zero h0]; exact le_top)]
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hD0)
      (Or.inl (hD1.trans_lt ENNReal.one_lt_top).ne)).mpr
      ((mul_le_mul_of_nonneg_left hD1 zero_le).trans_eq (mul_one _))

/-- Universal first-order asymptotic lower bound on the multislot conditional detection delay
`condDetectionDelay` across `falseAlarmClass μ f π α` as `α → 0⁺`. -/
theorem multislot_condDetectionDelay_lower_bound {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hM1 : HasPosFiniteFirstMomentLLR μ f g) {S : Finset (Fin T)} (hS : S.Nonempty)
    {π : ℕ → ℝ} {d : ℝ} (hπ : IsChangePrior π) (hA1 : HasPriorTailRate π d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      ENNReal.ofReal ((1 - ε) * (|Real.log α| / ((multislotKLDiv μ f g S).toReal + d))) ≤
        ⨅ τ ∈ falseAlarmClass μ f π α, condDetectionDelay μ f (multislotDensity f g S) π τ := by
  filter_upwards [periodic_avgDetectionDelay_lower_bound hf
    (fun i ↦ IsPosDensity.multislotDensity hf hg S i)
    (multislotKLDiv_pos hf hg hM1 hS) (multislotKLDiv_ne_top hf hg hM1 S) hπ hA1 hε] with α hα
  exact hα.trans (iInf₂_mono fun _ hτ_mem ↦ avgDetectionDelay_le_condDetectionDelay
    (fun i ↦ (hf i).isDensity) (fun i ↦ IsDensity.multislotDensity (fun j ↦ (hf j).isDensity)
      (fun j ↦ (hg j).isDensity) S i) hπ hτ_mem.1)

end DetectionDelayLowerBound

section CompleteConvergence
variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma tsum_eq_sum_range_add_tsum_add (a : ℕ → ℝ≥0∞) (M : ℕ) :
    (∑' n : ℕ, a n) = (∑ n ∈ Finset.range M, a n) + ∑' n : ℕ, a (n + M) := by
  rw [← sum_add_tsum_compl (Finset.range M) a]; congr 1
  let e : ℕ ≃ ↑(Finset.range M : Set ℕ)ᶜ :=
    { toFun := fun n ↦ ⟨n + M, by simp⟩, invFun := fun x ↦ x.1 - M, left_inv := fun _ ↦ by simp,
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Nat.sub_add_cancel
        (by simpa only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] using hx)) }
  exact (tsum_comp_eq_tsum_of_equiv e fun x ↦ a x.1).symm

private lemma tsum_finset_sum_ennreal {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑' a : α, ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a : α, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; rw [tsum_add, ih]

private lemma sum_Ico_eq_sum_fin {M : Type*} [AddCommMonoid M] (h : ℕ → M) (k m : ℕ) :
    ∑ i ∈ Finset.Ico k (k + m), h i = ∑ j : Fin m, h (k + j.1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ h (k + j))]
  refine Finset.sum_nbij' (· - k) (k + ·)
    (fun i hi ↦ by obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_range.mpr (by omega))
    (fun j hj ↦ by have := Finset.mem_range.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun i hi ↦ by have := (Finset.mem_Ico.mp hi).1; omega) (fun _ _ ↦ by omega)
    (fun i hi ↦ by have := (Finset.mem_Ico.mp hi).1; exact congrArg h (by omega))

private lemma natDivModEquiv_tsum (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, a n) = ∑ r : Fin T, ∑' q : ℕ, a (q * T + r.1) := by
  have hT := NeZero.pos T
  let e : ℕ × Fin T ≃ ℕ :=
    { toFun := fun p ↦ p.1 * T + p.2.1, invFun := fun n ↦ (n / T, ⟨n % T, Nat.mod_lt _ hT⟩),
      left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ Prod.ext
        (by dsimp only; rw [Nat.add_comm (q * T), Nat.add_mul_div_right _ _ hT,
          Nat.div_eq_of_lt hr, zero_add])
        (Fin.ext (by dsimp only; rw [Nat.mul_comm q T, Nat.mul_add_mod, Nat.mod_eq_of_lt hr])),
      right_inv := fun n ↦ by simp only; rw [Nat.mul_comm]; exact Nat.div_add_mod n T }
  rw [← tsum_comp_eq_tsum_of_equiv e a, tsum_prod', tsum_comm, tsum_fintype]; rfl

private lemma changePointLaw_shiftBlock_eq {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (changePointLaw μ f g (k + T)).map (fun ω (j : Fin m) ↦ ω (k + T + j.1)) =
      (changePointLaw μ f g k).map (fun ω (j : Fin m) ↦ ω (k + j.1)) := by
  have hmap (k' : ℕ) (hk' : 1 ≤ k') :
      (changePointLaw μ f g k').map (fun ω (j : Fin m) ↦ ω (k' + j.1)) =
        Measure.pi (fun j : Fin m ↦ densityMeasure μ (g (slotIdx T (k' + j.1)))) := by
    let fac : ℕ → Measure 𝒳 := fun n ↦ if n = 0 then densityMeasure μ (f 0)
      else if n < k' then densityMeasure μ (f (slotIdx T n)) else densityMeasure μ (g (slotIdx T n))
    let _ : ∀ n, IsProbabilityMeasure (fac n) := fun n ↦ by
      dsimp only [fac]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hg _).isProbabilityMeasure_densityMeasure]
    let _ := isProbabilityMeasure_changePointLaw hf hg k'; rw [changePointLaw_def]
    have hind : iIndepFun (fun (j : Fin m) (ω : ℕ → 𝒳) ↦ ω (k' + j.1)) (Measure.infinitePi fac) :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi fac).precomp fun _ _ h ↦
        Fin.ext (Nat.add_left_cancel h)
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ (measurable_pi_apply _).aemeasurable)).mp hind]
    congr 1; funext j; rw [Measure.infinitePi_map_eval]
    dsimp only [fac]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hmap (k + T) (by omega), hmap k hk]; congr 1; funext j
  rw [show k + T + j.1 = (k + j.1) + T by omega, slotIdx_add_period T (by omega)]

/-- Complete-convergence series `γ_k(ε) = ∑_{n=1}^∞ P_k^S(|n⁻¹ ∑_{i=k}^{k+n-1} Z_i - I_S| > ε)`
indexed at `n + 1` in `ℝ≥0∞`. -/
noncomputable def multislotCompleteConvGamma (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (S : Finset (Fin T)) (k : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, changePointLaw μ f (multislotDensity f g S) k
    {ω | ε < |(1 / ((n + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico k (k + (n + 1)),
      Real.log (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) -
      (multislotKLDiv μ f g S).toReal|}
/-- Definitional unfolding of `multislotCompleteConvGamma`. -/
theorem multislotCompleteConvGamma_def (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (S : Finset (Fin T))
    (k : ℕ) (ε : ℝ) :
    multislotCompleteConvGamma μ f g S k ε = ∑' n : ℕ, changePointLaw μ f (multislotDensity f g S) k
      {ω | ε < |(1 / ((n + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico k (k + (n + 1)),
        Real.log (multislotDensity f g S (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) -
        (multislotKLDiv μ f g S).toReal|} := rfl

/-- Shifting the change point by period `T` preserves post-change sample-average tail series. -/
theorem periodic_tsum_event_add_period {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) {k : ℕ} (hk : 1 ≤ k)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∑' n : ℕ, changePointLaw μ f g (k + T) {ω | (1 / ((n + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico (k + T) (k + T + (n + 1)),
        Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) ∈ A}) =
    ∑' n : ℕ, changePointLaw μ f g k {ω | (1 / ((n + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico k (k + (n + 1)),
        Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) ∈ A} := by
  congr 1; funext n
  let φ (y : Fin (n + 1) → 𝒳) : ℝ := (1 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
    Real.log (g (slotIdx T (k + j.1)) (y j) / f (slotIdx T (k + j.1)) (y j))
  have hB : MeasurableSet (φ ⁻¹' A) := (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    (((hg _).measurable.comp (measurable_pi_apply j)).div
      ((hf _).measurable.comp (measurable_pi_apply j))).log)) hA
  have hpre (k' : ℕ) (hs : ∀ j : Fin (n + 1), slotIdx T (k' + j.1) = slotIdx T (k + j.1)) :
      {ω : ℕ → 𝒳 | (1 / ((n + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico k' (k' + (n + 1)),
        Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) ∈ A} =
        (fun ω (j : Fin (n + 1)) ↦ ω (k' + j.1)) ⁻¹' (φ ⁻¹' A) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, φ]; rw [sum_Ico_eq_sum_fin]
    exact iff_of_eq (congrArg (fun s ↦ (1 / ((n + 1 : ℕ) : ℝ)) * s ∈ A)
      (Finset.sum_congr rfl fun j _ ↦ by rw [hs j]))
  rw [hpre (k + T) (fun j ↦ by
      rw [show k + T + j.1 = (k + j.1) + T by omega, slotIdx_add_period T (by omega)]),
    hpre k (fun _ ↦ rfl),
    ← Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hB,
    ← Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hB,
    changePointLaw_shiftBlock_eq hf hg hk (n + 1)]

/-- Periodicity `γ_{k + T}(ε) = γ_k(ε)` of `multislotCompleteConvGamma` for all `k ≥ 1`. -/
theorem multislotCompleteConvGamma_add_period {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) (S : Finset (Fin T))
    {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    multislotCompleteConvGamma μ f g S (k + T) ε = multislotCompleteConvGamma μ f g S k ε :=
  periodic_tsum_event_add_period hf (fun i ↦ IsDensity.multislotDensity hf hg S i) hk
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_id.sub_const (multislotKLDiv μ f g S).toReal)))

/-- Summability of post-change i.p.i.d. LLR sample-average deviations from residue-class bounds. -/
theorem periodic_llr_deviation_tsum_lt_top {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hfin : periodicKLDiv μ g f ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (Φ : ℝ → ℝ)
    (hΦ_add : ∀ a b, Φ (a + b) ≤ Φ a + |b|) (hΦ_mul : ∀ c : ℝ, 0 ≤ c → ∀ a, Φ (c * a) = c * Φ a)
    (hΦ_sum : ∀ x : Fin T → ℝ, Φ (∑ r, x r) ≤ ∑ r, Φ (x r))
    (hF_lt : ∀ r : Fin T, (∑' q : ℕ, changePointLaw μ f g k {ω | ε / (2 * (T : ℝ)) <
      Φ ((∑ j ∈ Finset.range (q + 1), Real.log (g (slotIdx T (k + r.1)) (ω (k + r.1 + j * T)) /
        f (slotIdx T (k + r.1)) (ω (k + r.1 + j * T)))) / ((q + 1 : ℕ) : ℝ) -
        ∫ x, Real.log (g (slotIdx T (k + r.1)) x / f (slotIdx T (k + r.1)) x)
          ∂densityMeasure μ (g (slotIdx T (k + r.1))))}) < ⊤) :
    (∑' n : ℕ, changePointLaw μ f g k {ω | ε < Φ ((1 / ((n + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico k (k + (n + 1)),
        Real.log (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i))) -
      (periodicKLDiv μ g f).toReal)}) < ⊤ := by
  let P := changePointLaw μ f g k
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) k
  let llr (j : Fin T) (x : 𝒳) : ℝ := Real.log (g j x / f j x)
  let Y (r : Fin T) (q : ℕ) (ω : ℕ → 𝒳) : ℝ := llr (slotIdx T (k + r.1)) (ω (k + r.1 + q * T))
  let μr (r : Fin T) : ℝ :=
    ∫ x, llr (slotIdx T (k + r.1)) x ∂densityMeasure μ (g (slotIdx T (k + r.1)))
  let F (r : Fin T) (q : ℕ) : Set (ℕ → 𝒳) :=
    {ω | ε / (2 * (T : ℝ)) < Φ ((∑ j ∈ Finset.range (q + 1), Y r j ω) / ((q + 1 : ℕ) : ℝ) - μr r)}
  let B : ℝ := ∑ r : Fin T, |μr r|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / ε); let M := max N₀ T
  rw [tsum_eq_sum_range_add_tsum_add _ M]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _, ?_⟩
  have hT0 : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hle (m : ℕ) : P {ω | ε < Φ ((1 / (((m + M) + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico k (k + ((m + M) + 1)), llr (slotIdx T i) (ω i)) -
      (periodicKLDiv μ g f).toReal)} ≤ ∑ r : Fin T, P (F r (residueCount T (m + M + 1) r - 1)) := by
    set n := m + M
    have hn : T ≤ n := (le_max_right N₀ T).trans (Nat.le_add_left M m)
    have hBn : (1 / ((n + 1 : ℕ) : ℝ)) * B ≤ ε / 2 := by
      have hNle : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast ((le_max_left N₀ T).trans (Nat.le_add_left M m)).trans (Nat.le_succ _)
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hε).mp (hN₀.trans_le hNle)]
    refine (measure_mono fun ω hω ↦ ?_).trans
      (measure_iUnion_fintype_le P fun r ↦ F r (residueCount T (n + 1) r - 1))
    by_contra hnot; simp only [Set.mem_iUnion, F, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hdeq : (1 / ((n + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico k (k + (n + 1)),
        llr (slotIdx T i) (ω i)) - (periodicKLDiv μ g f).toReal =
        ∑ r : Fin T, (((residueCount T (n + 1) r : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((∑ j ∈ Finset.range (residueCount T (n + 1) r), Y r j ω) /
            (residueCount T (n + 1) r : ℝ) - μr r) +
          ((residueCount T (n + 1) r : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / (T : ℝ)) * μr r) := by
      rw [toReal_periodicKLDiv_eq_sum_shift hf hg hfin hk,
        sum_Ico_eq_sum_residueCount (T := T) (fun i ↦ llr (slotIdx T i) (ω i)) k (n + 1),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hc_ne : (residueCount T (n + 1) r : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (lt_residueCount_iff.mpr (by have := r.2; omega)))
      rw [Finset.sum_congr rfl fun j _ ↦ show llr (slotIdx T (k + r.1 + j * T))
          (ω (k + r.1 + j * T)) = Y r j ω by
        dsimp only [Y]; rw [slotIdx_add_mul_period (T := T) (by omega) j]]
      have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hc_ne, hT0.ne', hn_ne]; ring
    have htot : Φ ((1 / ((n + 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico k (k + (n + 1)),
        llr (slotIdx T i) (ω i)) - (periodicKLDiv μ g f).toReal) ≤ ε := by
      have hr (r : Fin T) : Φ (((residueCount T (n + 1) r : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((∑ j ∈ Finset.range (residueCount T (n + 1) r), Y r j ω) /
            (residueCount T (n + 1) r : ℝ) - μr r) +
          ((residueCount T (n + 1) r : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / (T : ℝ)) * μr r) ≤
          ε / (2 * (T : ℝ)) + (1 / ((n + 1 : ℕ) : ℝ)) * |μr r| := by
        refine (hΦ_add _ _).trans ?_; rw [hΦ_mul _ (by positivity), abs_mul]
        have hrc1 : 1 ≤ residueCount T (n + 1) r :=
          Nat.succ_le_of_lt (lt_residueCount_iff.mpr (by have := r.2; omega))
        have hv : Φ ((∑ j ∈ Finset.range (residueCount T (n + 1) r), Y r j ω) /
            (residueCount T (n + 1) r : ℝ) - μr r) ≤ ε / (2 * (T : ℝ)) := by
          simpa only [Nat.sub_add_cancel hrc1] using hnot r
        have hfr1 : (residueCount T (n + 1) r : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (residueCount_le_self (n + 1) r))
        exact add_le_add ((mul_le_mul_of_nonneg_left hv (by positivity)).trans
          ((mul_le_mul_of_nonneg_right hfr1 (by positivity)).trans_eq (one_mul _)))
          (mul_le_mul_of_nonneg_right (abs_residueCount_div_sub_inv_le (by omega) r) (abs_nonneg _))
      rw [hdeq]; refine (hΦ_sum _).trans ((Finset.sum_le_sum fun r _ ↦ hr r).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have : (T : ℝ) * (ε / (2 * (T : ℝ))) = ε / 2 := by field_simp [hT0.ne']
      linarith
    exact absurd (lt_of_lt_of_le (show ε < _ from hω) htot) (lt_irrefl _)
  refine lt_of_le_of_lt ((tsum_le_tsum hle).trans_eq (tsum_finset_sum_ennreal Finset.univ _))
    (ENNReal.sum_lt_top.mpr fun r _ ↦ ?_)
  rw [natDivModEquiv_tsum (T := T)]; refine ENNReal.sum_lt_top.mpr fun s _ ↦ ?_
  have hstep (q : ℕ) : residueCount T (q * T + s.1 + M + 1) r - 1 =
      q + (residueCount T (s.1 + M + 1) r - 1) := by
    have hrc0 : 1 ≤ residueCount T (s.1 + M + 1) r :=
      Nat.succ_le_of_lt (lt_residueCount_iff.mpr (by have := le_max_right N₀ T; have := r.2; omega))
    have heq : residueCount T (q * T + s.1 + M + 1) r = q + residueCount T (s.1 + M + 1) r := by
      simp only [residueCount]
      rw [show q * T + s.1 + M + 1 + (T - 1 - r.1) = (s.1 + M + 1 + (T - 1 - r.1)) + q * T by ring,
        Nat.add_mul_div_right _ _ (NeZero.pos T), Nat.add_comm]
    omega
  simp_rw [hstep]
  exact lt_of_le_of_lt (tsum_comp_le_tsum_of_injective (fun _ _ h ↦ Nat.add_right_cancel h)
    (fun q ↦ P (F r q))) (hF_lt r)

/-- Finite Hsu–Robbins complete-convergence series `multislotCompleteConvGamma μ f g S k ε < ⊤`
for every `k ≥ 1` and `ε > 0` under `HasPosFiniteSecondMomentLLR`. -/
theorem multislotCompleteConvGamma_lt_top {μ : Measure 𝒳} [SigmaFinite μ] {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hV1 : HasPosFiniteSecondMomentLLR μ f g) (S : Finset (Fin T)) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) : multislotCompleteConvGamma μ f g S k ε < ⊤ := by
  have hgS := fun i ↦ IsPosDensity.multislotDensity hf hg S i
  let P := changePointLaw μ f (multislotDensity f g S) k
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hgS i).isDensity) k
  rw [multislotCompleteConvGamma_def, multislotKLDiv_def]
  refine periodic_llr_deviation_tsum_lt_top hf hgS
    (multislotKLDiv_ne_top hf hg (hV1.hasPosFiniteFirstMomentLLR fun i ↦ (hg i).isDensity) S)
    hk hε abs abs_add_le (fun c hc a ↦ by rw [abs_mul, abs_of_nonneg hc])
    (fun x ↦ Finset.abs_sum_le_sum_abs _ _) fun r ↦ ?_
  let llrS (j : Fin T) (x : 𝒳) : ℝ := Real.log (multislotDensity f g S j x / f j x)
  have hllr_m (j : Fin T) : Measurable (llrS j) := ((hgS j).measurable.div (hf j).measurable).log
  let Y (q : ℕ) (ω : ℕ → 𝒳) : ℝ := llrS (slotIdx T (k + r.1)) (ω (k + r.1 + q * T))
  obtain ⟨hind, hlaw⟩ := iIndepFun_residue_eval (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hgS i).isDensity) hk r
  have hL2 : MemLp (llrS (slotIdx T (k + r.1))) 2
      (densityMeasure μ (multislotDensity f g S (slotIdx T (k + r.1)))) := by
    by_cases hi : slotIdx T (k + r.1) ∈ S
    · simpa only [llrS, multislotDensity_of_mem f g hi] using (hV1 _).1
    · simp only [llrS, multislotDensity_of_notMem f g hi]
      rw [show (fun x ↦ Real.log (f (slotIdx T (k + r.1)) x / f (slotIdx T (k + r.1)) x)) =
        fun _ ↦ (0 : ℝ) by ext x; rw [div_self ((hf _).pos x).ne', Real.log_one]]
      exact MemLp.zero
  have hmean : ∫ ω, Y 0 ω ∂P = ∫ x, llrS (slotIdx T (k + r.1)) x ∂
      densityMeasure μ (multislotDensity f g S (slotIdx T (k + r.1))) :=
    (hlaw 0).integral_comp (hllr_m (slotIdx T (k + r.1))).aestronglyMeasurable
  have hindY : iIndepFun Y P := Kernel.iIndepFun.comp hind (fun _ ↦ llrS _) (fun _ ↦ hllr_m _)
  have hidY (q : ℕ) : IdentDistrib (Y q) (Y 0) P P :=
    (IdentDistrib.mk (hlaw q).aemeasurable (hlaw 0).aemeasurable
      ((hlaw q).map_eq.trans (hlaw 0).map_eq.symm)).comp (hllr_m _)
  change ∑' q : ℕ, P {ω | ε / (2 * (T : ℝ)) <
    |(∑ j ∈ Finset.range (q + 1), Y j ω) / ((q + 1 : ℕ) : ℝ) -
      ∫ x, llrS (slotIdx T (k + r.1)) x ∂
        densityMeasure μ (multislotDensity f g S (slotIdx T (k + r.1)))|} < ⊤
  simp_rw [← hmean, Nat.cast_add, Nat.cast_one]
  exact ProbabilityTheory.tsum_measure_abs_avg_sub_gt_lt_top hindY hidY ((hlaw 0).memLp_comp hL2)
    (div_pos hε (mul_pos zero_lt_two (Nat.cast_pos.mpr (NeZero.pos T))))

/-- Any `T`-periodic sequence finite on `1..T` has finite `π`-weighted series. -/
theorem prior_mul_periodic_lt_top {π : ℕ → ℝ} (hπ : IsChangePrior π)
    (ψ : ℕ → ℝ≥0∞) (hadd : ∀ k ≥ 1, ψ (k + T) = ψ k) (hlt : ∀ r : Fin T, ψ (r.1 + 1) < ⊤) :
    (∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * ψ (k + 1)) < ⊤ := by
  have hper (q : ℕ) (r : Fin T) : ψ (q * T + r.1 + 1) = ψ (r.1 + 1) := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [show (q + 1) * T + r.1 + 1 = (q * T + r.1 + 1) + T by ring, hadd _ (by omega), ih]
  let M : ℝ≥0∞ := Finset.univ.sup (fun r : Fin T ↦ ψ (r.1 + 1))
  have hM : M < ⊤ := (Finset.sup_lt_iff (bot_lt_top (α := ℝ≥0∞))).mpr fun r _ ↦ hlt r
  have hle (k : ℕ) : ψ (k + 1) ≤ M := by
    let r : Fin T := ⟨k % T, Nat.mod_lt k (NeZero.pos T)⟩
    rw [show k + 1 = (k / T) * T + r.1 + 1 by
      have := Nat.div_add_mod k T; rw [Nat.mul_comm] at this; dsimp only [r]; omega, hper]
    exact Finset.le_sup (f := fun r : Fin T ↦ ψ (r.1 + 1)) (Finset.mem_univ r)
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hle k) zero_le) ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hπ.nonneg (by omega))
    hπ.hasSum.summable, hπ.hasSum.tsum_eq, ENNReal.ofReal_one, one_mul]; exact hM

/-- Weighted prior-averaged Hsu–Robbins complete convergence:
`∑' k, π (k + 1) * γ_{k + 1}(ε) < ⊤` (in `ℝ≥0∞`) and real `Summable` form. -/
theorem summable_prior_mul_multislotCompleteConvGamma {μ : Measure 𝒳} [SigmaFinite μ]
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    (hV1 : HasPosFiniteSecondMomentLLR μ f g) {π : ℕ → ℝ} (hπ : IsChangePrior π)
    (S : Finset (Fin T)) {ε : ℝ} (hε : 0 < ε) :
    (∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * multislotCompleteConvGamma μ f g S (k + 1) ε) < ⊤ ∧
      Summable (fun k : ℕ ↦ π (k + 1) * (multislotCompleteConvGamma μ f g S (k + 1) ε).toReal) := by
  have hlt := prior_mul_periodic_lt_top (T := T) hπ
    (fun k ↦ multislotCompleteConvGamma μ f g S k ε)
    (fun _ hk ↦ multislotCompleteConvGamma_add_period (fun i ↦ (hf i).isDensity)
      (fun i ↦ (hg i).isDensity) S hk ε)
    (fun r ↦ multislotCompleteConvGamma_lt_top hf hg hV1 S (by omega) hε)
  refine ⟨hlt, (ENNReal.summable_toReal hlt.ne).congr fun k ↦ ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ.nonneg (by omega))]

end CompleteConvergence

end Papers.arxiv_2303_02826
