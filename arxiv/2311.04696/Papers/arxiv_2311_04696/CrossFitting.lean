module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2311_04696.Asymmetry
public import Papers.arxiv_2311_04696.DensityConsistency

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Data-Splitting and Cross-Fitting Estimators and Rate Bounds (Section 5.2)

Formalization of Section 5.2 (definitions, strong consistency, and `o_P(n^{-1/2})` negligibility)
of Purkayastha & Song (`arXiv:2311.04696v7`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* Split-sample SCE density and entropy estimators (`splitDensityOne`, `splitDensityTwo`,
  `splitEntropyOne`, `splitEntropyTwo`, `crossFittedEntropy`, `crossFittedAsymmetryCoeff`) and
  oracle cross-fitted counterparts (`oracleCrossFittedEntropy`).
* Assumption 5 (`ass:th_1_4`: `IsBoundedAwayFromZeroAndTopOn`), strong consistency (`Theorem 3`,
  `thm:app_consistency`), and `o_P(n^{-1/2})` negligibility (`Theorem 4`, `them:op-1`,
  `eq:thm2_eq1A`) under uniform and cross-fitting `L²` `o_P(n^{-1/4})` rates.

## Source correspondence
`01_main_v2.tex`, Section 5.2 (lines 376–418).
-/

public section
namespace Papers.arxiv_2311_04696
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Data-splitting and cross-fitting definitions -/
section Definitions
/-- First-split SCE density estimator on sample prefix `x 0, ..., x (n - 1)`. -/
noncomputable def splitDensityOne (T x : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ := sceEstimator T x n z
theorem splitDensityOne_def (T x : ℕ → ℝ) (n : ℕ) :
    splitDensityOne T x n = sceEstimator T x n := by rfl
@[simp, grind =] theorem splitDensityOne_apply (T x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    splitDensityOne T x n z = sceEstimator T x n z := by rfl
/-- Second-split SCE density estimator on sample block `x n, ..., x (2 * n - 1)`. -/
noncomputable def splitDensityTwo (T x : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  sceEstimator T (fun k ↦ x (n + k)) n z
theorem splitDensityTwo_def (T x : ℕ → ℝ) (n : ℕ) :
    splitDensityTwo T x n = sceEstimator T (fun k ↦ x (n + k)) n := by rfl
@[simp, grind =] theorem splitDensityTwo_apply (T x : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    splitDensityTwo T x n z = sceEstimator T (fun k ↦ x (n + k)) n z := by rfl
/-- First-split entropy estimate `Ĥ₁(X) = -n⁻¹ ∑_{j < n} log(fHat₂(x_j))` (0 at `n = 0`). -/
noncomputable def splitEntropyOne (fHat₂ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₂ (x j)))
theorem splitEntropyOne_def (fHat₂ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : splitEntropyOne fHat₂ x n =
    -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₂ (x j))) := by rfl
@[simp, grind =] theorem splitEntropyOne_apply (fHat₂ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    splitEntropyOne fHat₂ x n =
      -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₂ (x j))) := by rfl
/-- Second-split entropy estimate `Ĥ₂(X) = -n⁻¹ ∑_{j < n} log(fHat₁(x_{n+j}))` (0 at `n = 0`). -/
noncomputable def splitEntropyTwo (fHat₁ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₁ (x (n + j))))
theorem splitEntropyTwo_def (fHat₁ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : splitEntropyTwo fHat₁ x n =
    -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₁ (x (n + j)))) := by rfl
@[simp, grind =] theorem splitEntropyTwo_apply (fHat₁ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    splitEntropyTwo fHat₁ x n =
      -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₁ (x (n + j)))) := by rfl
/-- Cross-fitted entropy estimator `Ĥ(X) = (Ĥ₁(X) + Ĥ₂(X)) / 2`. -/
noncomputable def crossFittedEntropy (fHat₁ fHat₂ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (splitEntropyOne fHat₂ x n + splitEntropyTwo fHat₁ x n) / 2
theorem crossFittedEntropy_def (fHat₁ fHat₂ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    crossFittedEntropy fHat₁ fHat₂ x n =
      (splitEntropyOne fHat₂ x n + splitEntropyTwo fHat₁ x n) / 2 := by rfl
@[simp, grind =] theorem crossFittedEntropy_apply (fHat₁ fHat₂ : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    crossFittedEntropy fHat₁ fHat₂ x n = (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log
      (fHat₂ (x j))) + -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat₁ (x (n + j))))) / 2 := by
  rfl
/-- Cross-fitted asymmetry coefficient estimator `Ĉ_{X → Y} = Ĥ(X) - Ĥ(Y)`. -/
noncomputable def crossFittedAsymmetryCoeff (fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℝ → ℝ) (x y : ℕ → ℝ)
    (n : ℕ) : ℝ := crossFittedEntropy fHatX₁ fHatX₂ x n - crossFittedEntropy fHatY₁ fHatY₂ y n
theorem crossFittedAsymmetryCoeff_def (fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℝ → ℝ) (x y : ℕ → ℝ)
    (n : ℕ) : crossFittedAsymmetryCoeff fHatX₁ fHatX₂ fHatY₁ fHatY₂ x y n =
      crossFittedEntropy fHatX₁ fHatX₂ x n - crossFittedEntropy fHatY₁ fHatY₂ y n := by rfl
@[simp, grind =] theorem crossFittedAsymmetryCoeff_apply (fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℝ → ℝ)
    (x y : ℕ → ℝ) (n : ℕ) : crossFittedAsymmetryCoeff fHatX₁ fHatX₂ fHatY₁ fHatY₂ x y n =
      (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHatX₂ (x j))) +
        -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHatX₁ (x (n + j))))) / 2 -
      (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHatY₂ (y j))) +
        -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHatY₁ (y (n + j))))) / 2 := by rfl
/-- Oracle first-split entropy `H_{0;1}(X)` using the true density `f`. -/
noncomputable def oracleSplitEntropyOne (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ := splitEntropyOne f x n
theorem oracleSplitEntropyOne_def (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleSplitEntropyOne f x n = splitEntropyOne f x n := by rfl
@[simp, grind =] theorem oracleSplitEntropyOne_apply (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleSplitEntropyOne f x n = -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (x j))) := by rfl
/-- Oracle second-split entropy `H_{0;2}(X)` using the true density `f`. -/
noncomputable def oracleSplitEntropyTwo (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ := splitEntropyTwo f x n
theorem oracleSplitEntropyTwo_def (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleSplitEntropyTwo f x n = splitEntropyTwo f x n := by rfl
@[simp, grind =] theorem oracleSplitEntropyTwo_apply (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleSplitEntropyTwo f x n =
      -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (x (n + j)))) := by rfl
/-- Oracle cross-fitted entropy `H₀(X) = (H_{0;1}(X) + H_{0;2}(X)) / 2`. -/
noncomputable def oracleCrossFittedEntropy (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  crossFittedEntropy f f x n
theorem oracleCrossFittedEntropy_def (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleCrossFittedEntropy f x n = crossFittedEntropy f f x n := by rfl
@[simp, grind =] theorem oracleCrossFittedEntropy_apply (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleCrossFittedEntropy f x n = (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (x j))) +
      -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (x (n + j))))) / 2 := by rfl
/-- Exact collapse of `oracleCrossFittedEntropy` to the `2 * n`-sample average of `-log(f(x_j))`. -/
theorem oracleCrossFittedEntropy_eq_neg_inv_two_mul_sum (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oracleCrossFittedEntropy f x n =
      -((2 * n : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 * n), Real.log (f (x j)) := by
  rw [oracleCrossFittedEntropy_apply, show 2 * n = n + n by omega, Finset.sum_range_add]
  push_cast; rcases eq_or_ne (n : ℝ) 0 with hn | hn; · simp [hn]
  · rw [show (n : ℝ) + n = 2 * n by ring]; field_simp [hn]; ring
/-- Positive lower and finite upper bounds `0 < c ≤ f x ≤ M` for all `x ∈ S`. -/
def IsBoundedAwayFromZeroAndTopOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ ∀ x ∈ S, c ≤ f x ∧ f x ≤ M
theorem isBoundedAwayFromZeroAndTopOn_def : IsBoundedAwayFromZeroAndTopOn = fun f S ↦
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ ∀ x ∈ S, c ≤ f x ∧ f x ≤ M := by rfl
@[simp, grind =] theorem isBoundedAwayFromZeroAndTopOn_iff (f : ℝ → ℝ) (S : Set ℝ) :
    IsBoundedAwayFromZeroAndTopOn f S ↔ ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ ∀ x ∈ S, c ≤ f x ∧ f x ≤ M :=
  Iff.rfl
end Definitions

/-! ### 2. Strong almost-sure consistency (`thm:app_consistency`) -/
section StrongConsistency

private lemma abs_log_sub_log_le {c u v : ℝ} (hc : 0 < c) (hu : c / 2 ≤ u) (hv : c / 2 ≤ v) :
    |Real.log u - Real.log v| ≤ (2 / c) * |u - v| := by
  have hc2 := half_pos hc
  have h a b (ha : c / 2 ≤ a) (hb : c / 2 ≤ b) : Real.log a - Real.log b ≤ (2 / c) * |a - b| := by
    have ha' := hc2.trans_le ha; have hb' := hc2.trans_le hb; rw [← Real.log_div ha'.ne' hb'.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans (by
      rw [div_sub_one hb'.ne']; exact ((div_le_div_of_nonneg_right (le_abs_self _) hb'.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hc2 hb)).trans_eq (by ring))
  exact abs_sub_le_iff.mpr ⟨h u v hu hv, (h v u hv hu).trans_eq (by rw [abs_sub_comm])⟩

private lemma ae_forall_mem_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    {S : Set ℝ} (hS : MeasurableSet S) (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω ∈ S := ae_all_iff.mpr fun k ↦ by
  rw [ae_iff] at hmem ⊢; change P (X k ⁻¹' Sᶜ) = 0
  rwa [← Measure.map_apply_of_aemeasurable (hX k) hS.compl, (hident k).map_eq,
    Measure.map_apply_of_aemeasurable (hX 0) hS.compl]

/-- Integrability of `f * log f` and `E[-log(f(X))] = (diffEntropy (P.map X)).toReal`. -/
theorem integrable_mul_log_and_integral_neg_log_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f) (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hLp : MemLp (fun ω ↦ -Real.log (f (X ω))) 2 P) : Integrable (fun x ↦ f x * Real.log (f x))
      volume ∧ ∫ ω, -Real.log (f (X ω)) ∂P = (diffEntropy (P.map X)).toReal := by
  have hf_am := hf.integrable.aestronglyMeasurable.aemeasurable
  have hμ_m := Real.measurable_log.neg.comp_aemeasurable
    (hf_am.mono_ac (hmap ▸ withDensity_absolutelyContinuous _ _))
  have hm := (integrable_map_measure hμ_m.aestronglyMeasurable hX).mpr (hLp.integrable one_le_two)
  rw [hmap, integrable_withDensity_iff_integrable_smul₀' hf_am.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hm
  have hflog : Integrable (fun x ↦ f x * Real.log (f x)) volume :=
    hm.neg.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hf.nonneg x)])
  have hwd : (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hf_am.mk f x)) :=
    withDensity_congr_ae (hf_am.ae_eq_mk.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  refine ⟨hflog, ?_⟩; change ∫ ω, ((-Real.log) ∘ f) (X ω) ∂P = _
  rw [← integral_map hX hμ_m.aestronglyMeasurable, hmap, hwd,
    integral_withDensity_eq_integral_toReal_smul hf_am.measurable_mk.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← hwd]
  rw [← shannonDiffEntropy_eq_toReal_diffEntropy_real hf hflog, shannonDiffEntropy_def,
    ← integral_neg]
  exact integral_congr_ae (hf_am.ae_eq_mk.mono fun x hx ↦ by
    dsimp only; rw [← hx, ENNReal.toReal_ofReal (hf.nonneg x)]; simp [mul_neg])

/-- Finite measure of `S`, a.e. vanishing off `S`, and `L²(P)` bound for `-log(f(X))`. -/
theorem bounded_support_facts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f) (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {S : Set ℝ} (hS : MeasurableSet S) (hbdd : IsBoundedAwayFromZeroAndTopOn f S)
    (hmem : ∀ᵐ ω ∂P, X ω ∈ S) : volume S < ⊤ ∧ (∀ᵐ x ∂volume.restrict Sᶜ, f x = 0) ∧
      MemLp (fun ω ↦ -Real.log (f (X ω))) 2 P := by
  rcases hbdd with ⟨c, M, hc, _, hfx⟩; have hf_am := hf.integrable.aestronglyMeasurable.aemeasurable
  have hμ_c : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) Sᶜ = 0 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hX hS.compl]; exact ae_iff.mp hmem
  rw [withDensity_apply _ hS.compl, lintegral_eq_zero_iff' hf_am.ennreal_ofReal.restrict] at hμ_c
  refine ⟨lt_of_not_ge fun htop ↦ not_top_lt (((((setLIntegral_const S _).symm ▸
    setLIntegral_mono_ae' hS (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hfx x hx).1)).trans
    ((setLIntegral_le_lintegral _ _).trans <| by rw [← setLIntegral_univ, ← withDensity_apply _
      MeasurableSet.univ, ← hmap, measure_univ])).trans_eq' (by rw [top_le_iff.mp htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'])).trans_lt ENNReal.one_lt_top),
    hμ_c.mono fun x hx ↦ (ENNReal.ofReal_eq_zero.mp hx).antisymm (hf.nonneg x),
    MemLp.of_bound ((Real.measurable_log.neg.comp_aemeasurable (hf_am.mono_ac
      (hmap ▸ withDensity_absolutelyContinuous _ _))).comp_aemeasurable hX).aestronglyMeasurable
      (max |Real.log c| |Real.log M|) (hmem.mono fun ω hω ↦ by
        simpa only [Function.comp_apply, Real.norm_eq_abs, abs_neg] using abs_le.mpr
          ⟨by linarith [Real.log_le_log hc (hfx (X ω) hω).1, neg_abs_le (Real.log c),
              le_max_left |Real.log c| |Real.log M|],
           by linarith [Real.log_le_log (hc.trans_le (hfx (X ω) hω).1) (hfx (X ω) hω).2,
              le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]⟩)⟩

private lemma avg_log_diff_tendsto_zero {fHat : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ} {S : Set ℝ}
    {c : ℝ} (hc : 0 < c) (hf_lo : ∀ z ∈ S, c ≤ f z) (idx : ℕ → ℕ → ℕ) (hxS : ∀ n j, x (idx n j) ∈ S)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ S, |fHat n z - f z| ≤ ε) :
    Tendsto (fun n : ℕ ↦ -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (fHat n (x (idx n j)))) -
      -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (f (x (idx n j))))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hunif (min (c / 2) ((c / 2) * (ε / 2))) (lt_min (half_pos hc)
    (mul_pos (half_pos hc) (half_pos hε))), eventually_ge_atTop (1 : ℕ)] with n hn_u hn1
  have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hterm j (_ : j ∈ Finset.range n) :
      |Real.log (fHat n (x (idx n j))) - Real.log (f (x (idx n j)))| ≤ ε / 2 := by
    have hd := hn_u _ (hxS n j); have hlo := hf_lo _ (hxS n j)
    have hmin := min_le_left (c / 2) ((c / 2) * (ε / 2))
    exact (abs_log_sub_log_le hc (by linarith [(abs_sub_le_iff.mp hd).2]) (by linarith)).trans
      ((mul_le_mul_of_nonneg_left (hd.trans (min_le_right _ _)) (by positivity)).trans_eq
        (by field_simp [hc.ne']))
  rw [Real.dist_eq, sub_zero, show -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (fHat n (x (idx n j)))) - -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (f (x (idx n j)))) = -(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      (Real.log (fHat n (x (idx n j))) - Real.log (f (x (idx n j)))) by
    rw [Finset.sum_sub_distrib]; ring, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hn_p.le)]
  exact ((mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hterm)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    (inv_nonneg.mpr hn_p.le)).trans_eq (by field_simp [hn_p.ne'])).trans_lt (half_lt_self hε)

/-- Strong almost-sure consistency of cross-fitted entropy `crossFittedEntropy`. -/
theorem crossFittedEntropy_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f_X : ℝ → ℝ}
    (hf_prob : IsProbabilityDensity f_X)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x)) {S_X : Set ℝ}
    (hS : MeasurableSet S_X) (hbdd : IsBoundedAwayFromZeroAndTopOn f_X S_X)
    (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S_X) {fHatX₁ fHatX₂ : ℕ → Ω → ℝ → ℝ}
    (hfHat₁ : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S_X, |fHatX₁ n ω x - f_X x| ≤ ε)
    (hfHat₂ : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S_X, |fHatX₂ n ω x - f_X x| ≤ ε) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω)
      (fun k ↦ X k ω) n) atTop (𝓝 (diffEntropy (P.map (X 0))).toReal) := by
  rcases hbdd with ⟨c, M, hc, hcM, hfx⟩
  obtain ⟨_, _, hLp⟩ := bounded_support_facts (hX 0) hf_prob hmap hS ⟨c, M, hc, hcM, hfx⟩ hmem
  obtain ⟨_, hint⟩ := integrable_mul_log_and_integral_neg_log_of_map (hX 0) hf_prob hmap hLp
  have hlog_m := Real.measurable_log.neg.comp_aemeasurable
    (hf_prob.integrable.aestronglyMeasurable.aemeasurable.mono_ac
      (hmap ▸ withDensity_absolutelyContinuous _ _))
  let W : ℕ → Ω → ℝ := fun k ↦ (fun x ↦ -Real.log (f_X x)) ∘ X k
  have hslln := ProbabilityTheory.strong_law_ae_real W (hLp.integrable one_le_two)
    (fun i j hij ↦ (hindep.indepFun hij).comp₀ (hX i) (hX j)
      ((hident i).map_eq.symm ▸ hlog_m) ((hident j).map_eq.symm ▸ hlog_m))
    (fun k ↦ (hident k).comp_of_aemeasurable ((hident k).map_eq.symm ▸ hlog_m))
  filter_upwards [hslln, ae_forall_mem_of_identDistrib hX hident hS hmem, hfHat₁, hfHat₂]
    with ω hω_slln hω_mem hω_1 hω_2
  have h_or : Tendsto (fun n ↦ oracleCrossFittedEntropy f_X (fun k ↦ X k ω) n)
      atTop (𝓝 (diffEntropy (P.map (X 0))).toReal) := by
    have hsub := (hω_slln.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ show b ≤ 2 * k by
      omega⟩)).congr (f₂ := fun n ↦ oracleCrossFittedEntropy f_X (fun k ↦ X k ω) n) fun n ↦ by
        simp only [Function.comp_apply, oracleCrossFittedEntropy_eq_neg_inv_two_mul_sum, W,
          Finset.sum_neg_distrib, div_eq_inv_mul, mul_neg, neg_mul]
    simp only [W, Function.comp_apply] at hsub; rwa [hint] at hsub
  have h_df : Tendsto (fun n ↦ crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ X k ω) n -
      oracleCrossFittedEntropy f_X (fun k ↦ X k ω) n) atTop (𝓝 0) := by
    simpa only [zero_add, zero_div] using ((avg_log_diff_tendsto_zero (x := fun k ↦ X k ω) hc
      (fun z hz ↦ (hfx z hz).1) (fun _ j ↦ j) (fun _ j ↦ hω_mem j) hω_2).add
      (avg_log_diff_tendsto_zero (x := fun k ↦ X k ω) hc (fun z hz ↦ (hfx z hz).1)
        (fun n j ↦ n + j) (fun n j ↦ hω_mem (n + j)) hω_1)).div_const 2 |>.congr fun n ↦ by
      simp only [crossFittedEntropy_apply, oracleCrossFittedEntropy_apply]; ring
  simpa using h_df.add h_or

/-- Strong almost-sure consistency `crossFittedAsymmetryCoeff → asymmetryCoeff` for uniformly
consistent split density estimators. -/
theorem crossFittedAsymmetryCoeff_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} (hZ : ∀ k, AEMeasurable (Z k) P)
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX : IsProbabilityDensity f_X) (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    {S_X S_Y : Set ℝ} (hSX : MeasurableSet S_X) (hSY : MeasurableSet S_Y)
    (hbddX : IsBoundedAwayFromZeroAndTopOn f_X S_X) (hbddY : IsBoundedAwayFromZeroAndTopOn f_Y S_Y)
    (hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ S_X) (hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ S_Y)
    {fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℕ → Ω → ℝ → ℝ}
    (hfHatX₁ : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S_X, |fHatX₁ n ω x - f_X x| ≤ ε)
    (hfHatX₂ : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S_X, |fHatX₂ n ω x - f_X x| ≤ ε)
    (hfHatY₁ : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ S_Y, |fHatY₁ n ω y - f_Y y| ≤ ε)
    (hfHatY₂ : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ S_Y, |fHatY₂ n ω y - f_Y y| ≤ ε) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ crossFittedAsymmetryCoeff (fHatX₁ n ω) (fHatX₂ n ω) (fHatY₁ n ω)
      (fHatY₂ n ω) (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n) atTop
      (𝓝 (asymmetryCoeff (P.map fun ω ↦ (Z 0 ω).1) (P.map fun ω ↦ (Z 0 ω).2))) := by
  filter_upwards [crossFittedEntropy_tendsto_ae (fun k ↦ measurable_fst.comp_aemeasurable (hZ k))
      (hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst))
      (fun k ↦ (hident k).comp measurable_fst) hfX hmapX hSX hbddX hmemX hfHatX₁ hfHatX₂,
    crossFittedEntropy_tendsto_ae (fun k ↦ measurable_snd.comp_aemeasurable (hZ k))
      (hindep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd))
      (fun k ↦ (hident k).comp measurable_snd) hfY hmapY hSY hbddY hmemY hfHatY₁ hfHatY₂]
    with ω hωX hωY; rw [asymmetryCoeff_apply]; exact hωX.sub hωY

end StrongConsistency

/-! ### 3. Cross-fitting negligibility in probability (`them:op-1`, `eq:thm2_eq1A`) -/
section OpOneRates

private lemma tendstoInMeasure_zero_of_split_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hbdd : IsBoundedAwayFromZeroAndTopOn f S) (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S)
    (fHat : ℕ → Ω → ℝ → ℝ) (idx : ℕ → ℕ → ℕ) (hrate : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S, ε ≤ √(n : ℝ) * |fHat n ω x - f x|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (fHat n ω (X (idx n j) ω))) - -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (f (X (idx n j) ω))))) atTop 0 := by
  obtain ⟨c, _, hc, _, hfx⟩ := hbdd
  have hnull : P {ω | ¬ ∀ k, X k ω ∈ S} = 0 :=
    ae_iff.mp (ae_forall_mem_of_identDistrib hX hident hS hmem)
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  let δ := (c / 2) * min (1 / 2) (ε / 2)
  filter_upwards [(Metric.tendsto_nhds.mp (hrate δ (mul_pos (half_pos hc)
    (lt_min (by norm_num) (half_pos hε))))) η hη, eventually_ge_atTop (1 : ℕ)] with n hn_r hn1
  have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsq1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn1)
  have hsub : {ω | ε ≤ ‖√(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (fHat n ω (X (idx n j) ω))) - -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (f (X (idx n j) ω)))) - 0‖} ⊆
      {ω | ¬ ∀ k, X k ω ∈ S} ∪ {ω | ∃ x ∈ S, δ ≤ √(n : ℝ) * |fHat n ω x - f x|} := by
    intro ω hω; by_cases h_all : ∀ k, X k ω ∈ S; swap; · exact Or.inl h_all
    right; by_contra h_lt; simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_lt
    let u j := fHat n ω (X (idx n j) ω); let v j := f (X (idx n j) ω)
    have hterm j (_ : j ∈ Finset.range n) :
        |√(n : ℝ) * (Real.log (u j) - Real.log (v j))| ≤ ε / 2 := by
      have hz := h_all (idx n j); have hlt := h_lt _ hz
      have hd : |u j - v j| ≤ c / 2 := (le_mul_of_one_le_left (abs_nonneg _) hsq1).trans
        (hlt.le.trans (mul_le_of_le_one_right (half_pos hc).le
          ((min_le_left _ _).trans (by norm_num))))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : √(n : ℝ) * |Real.log (u j) - Real.log (v j)| ≤
          (2 / c) * (√(n : ℝ) * |u j - v j|) :=
        (mul_le_mul_of_nonneg_left (abs_log_sub_log_le hc (by linarith [(abs_sub_le_iff.mp hd).2,
          (hfx _ hz).1]) (by linarith [(hfx _ hz).1])) (Real.sqrt_nonneg _)).trans_eq (by ring)
      exact h1.trans ((mul_le_mul_of_nonneg_left (hlt.le.trans (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (half_pos hc).le)) (by positivity)).trans_eq (by field_simp [hc.ne']))
    have hid : √(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (u j)) -
        -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (v j))) = -(n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (√(n : ℝ) * (Real.log (u j) - Real.log (v j))) := by
      simp_rw [mul_sub, mul_neg, sub_neg_eq_add, neg_add_eq_sub, Finset.mul_sum,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, hid, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr hn_p.le)] at hω
    have hsum : (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, √(n : ℝ) * (Real.log (u j) - Real.log (v j))| ≤
        ε / 2 := (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]))) (inv_nonneg.mpr hn_p.le)).trans_eq (by field_simp [hn_p.ne'])
    linarith
  have h1 := (measureReal_mono hsub).trans (measureReal_union_le (μ := P) _ _)
  simp only [measureReal_def, hnull, ENNReal.toReal_zero, zero_add] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_r ⊢; exact h1.trans_lt hn_r

private lemma tendstoInMeasure_of_union {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {A B : ℕ → Ω → ℝ} {C : ℕ → Ω → E} {κ : ℝ → ℝ}
    (hκ : ∀ ε > 0, 0 < κ ε) (hA : TendstoInMeasure P A atTop 0) (hB : TendstoInMeasure P B atTop 0)
    (hsub : ∀ ε > 0, ∀ n, {ω | ε ≤ ‖C n ω - 0‖} ⊆
      {ω | κ ε ≤ ‖A n ω - 0‖} ∪ {ω | κ ε ≤ ‖B n ω - 0‖}) : TendstoInMeasure P C atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hA hB ⊢
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [(Metric.tendsto_nhds.mp (hA (κ ε) (hκ ε hε))) (η / 2) (half_pos hη),
    (Metric.tendsto_nhds.mp (hB (κ ε) (hκ ε hε))) (η / 2) (half_pos hη)] with n hnA hnB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnA hnB ⊢
  simpa only [Pi.zero_apply, sub_zero, add_halves] using ((measureReal_mono (hsub ε hε n)).trans
    (measureReal_union_le _ _)).trans_lt (add_lt_add hnA hnB)

private lemma tendstoInMeasure_half_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : ℕ → Ω → ℝ} (hA : TendstoInMeasure P A atTop 0)
    (hB : TendstoInMeasure P B atTop 0) : TendstoInMeasure P (fun n ω ↦ (A n ω + B n ω) / 2)
      atTop 0 := tendstoInMeasure_of_union (fun _ h ↦ h) hA hB fun _ _ n ω hω ↦ by
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_union] at hω ⊢
  by_contra! hlt; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hω
  linarith [abs_add_le (A n ω) (B n ω)]

private lemma tendstoInMeasure_pair_of_components {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : ℕ → Ω → ℝ} (hA : TendstoInMeasure P A atTop 0)
    (hB : TendstoInMeasure P B atTop 0) : TendstoInMeasure P (fun n ω ↦ WithLp.toLp 2
      ![A n ω, B n ω]) atTop 0 := tendstoInMeasure_of_union (fun _ h ↦ half_pos h) hA hB
  fun ε hε n ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_union] at hω ⊢; by_contra! hlt
    have h3 : ε ^ 2 ≤ ‖WithLp.toLp 2 ![A n ω, B n ω]‖ ^ 2 := pow_le_pow_left₀ hε.le hω 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h3
    simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    linarith [pow_lt_pow_left₀ hlt.1 (abs_nonneg _) two_ne_zero,
      pow_lt_pow_left₀ hlt.2 (abs_nonneg _) two_ne_zero, sq_nonneg ε]

/-- Marginal `√n`-rate negligibility `√n * (Ĥ(X) - H₀(X)) →ᵖ 0` under uniform `o_P(n^{-1/2})`
rates on `S_X`. -/
theorem tendstoInMeasure_sqrt_mul_crossFittedEntropy_sub_oracle_of_rate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f_X : ℝ → ℝ}
    {S_X : Set ℝ} (hS : MeasurableSet S_X) (hbdd : IsBoundedAwayFromZeroAndTopOn f_X S_X)
    (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S_X) {fHatX₁ fHatX₂ : ℕ → Ω → ℝ → ℝ}
    (h1 : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ √(n : ℝ) * |fHatX₁ n ω x - f_X x|}) atTop (𝓝 0))
    (h2 : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ √(n : ℝ) * |fHatX₂ n ω x - f_X x|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω)
      (fHatX₂ n ω) (fun k ↦ X k ω) n - oracleCrossFittedEntropy f_X (fun k ↦ X k ω) n)) atTop 0 :=
  (tendstoInMeasure_half_add
    (tendstoInMeasure_zero_of_split_rate hX hident hS hbdd hmem fHatX₂ (fun _ j ↦ j) h2)
    (tendstoInMeasure_zero_of_split_rate hX hident hS hbdd hmem fHatX₁ (fun n j ↦ n + j) h1)).congr
    (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [crossFittedEntropy_apply]; ring) EventuallyEq.rfl

/-- Joint bivariate `√n`-rate negligibility `√n * (Ĥ(X) - H₀(X), Ĥ(Y) - H₀(Y)) →ᵖ 0` under
uniform `o_P(n^{-1/2})` rates on `S_X` and `S_Y`. -/
theorem tendstoInMeasure_sqrt_mul_crossFittedEntropy_pair_of_rate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {f_X f_Y : ℝ → ℝ} {S_X S_Y : Set ℝ} (hSX : MeasurableSet S_X) (hSY : MeasurableSet S_Y)
    (hbddX : IsBoundedAwayFromZeroAndTopOn f_X S_X) (hbddY : IsBoundedAwayFromZeroAndTopOn f_Y S_Y)
    (hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ S_X) (hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ S_Y)
    {fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℕ → Ω → ℝ → ℝ}
    (hX₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ √(n : ℝ) * |fHatX₁ n ω x - f_X x|}) atTop (𝓝 0))
    (hX₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ √(n : ℝ) * |fHatX₂ n ω x - f_X x|}) atTop (𝓝 0))
    (hY₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ y ∈ S_Y, ε ≤ √(n : ℝ) * |fHatY₁ n ω y - f_Y y|}) atTop (𝓝 0))
    (hY₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ y ∈ S_Y, ε ≤ √(n : ℝ) * |fHatY₂ n ω y - f_Y y|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) atTop 0 :=
  tendstoInMeasure_pair_of_components
    (tendstoInMeasure_sqrt_mul_crossFittedEntropy_sub_oracle_of_rate
      (fun k ↦ measurable_fst.comp_aemeasurable (hZ k)) (fun k ↦ (hident k).comp measurable_fst)
      hSX hbddX hmemX hX₁ hX₂)
    (tendstoInMeasure_sqrt_mul_crossFittedEntropy_sub_oracle_of_rate
      (fun k ↦ measurable_snd.comp_aemeasurable (hZ k)) (fun k ↦ (hident k).comp measurable_snd)
      hSY hbddY hmemY hY₁ hY₂)

private lemma abs_log_sub_log_sub_div_le {c u v : ℝ} (hc : 0 < c) (hv : c ≤ v)
    (huv : |u - v| ≤ c / 2) : |(Real.log u - Real.log v) - (u - v) / v| ≤
      (2 / c ^ 2) * (u - v) ^ 2 := by
  have hv_p := hc.trans_le hv
  have hu_p : 0 < u := (half_pos hv_p).trans_le (by linarith [(abs_sub_le_iff.mp huv).2])
  let t := u / v
  have ht_ge : 1 / 2 ≤ t := by rw [le_div_iff₀ hv_p]; linarith [(abs_sub_le_iff.mp huv).2]
  have ht_p : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht_ge
  have hbt : (t - 1) - Real.log t ≤ 2 * (t - 1) ^ 2 := by
    have hlog_lb := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_p); rw [Real.log_inv] at hlog_lb
    have h2 : (t - 1) + (t⁻¹ - 1) = (t - 1) ^ 2 / t := by field_simp [ht_p.ne']; ring
    linarith [div_le_div_of_nonneg_left (sq_nonneg (t - 1)) (by norm_num) ht_ge]
  rw [show (Real.log u - Real.log v) - (u - v) / v = -((t - 1) - Real.log t) by
      dsimp only [t]; rw [Real.log_div hu_p.ne' hv_p.ne']; field_simp [hv_p.ne']; ring,
    abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht_p))]
  exact hbt.trans ((mul_le_mul_of_nonneg_left ((show (t - 1) ^ 2 = (u - v) ^ 2 / v ^ 2 by
    dsimp only [t]; field_simp [hv_p.ne']) ▸ div_le_div_of_nonneg_left (sq_nonneg _)
    (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hv 2)) zero_le_two).trans_eq (by ring))

private lemma indepFun_splits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P) (n : ℕ) :
    IndepFun (fun ω (j : Fin n) ↦ X j.1 ω) (fun ω (j : Fin n) ↦ X (n + j.1) ω) P := by
  have hdisj : Disjoint (Finset.range n) ((Finset.range n).map (addLeftEmbedding n)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at h1 h2
      rcases h2 with ⟨_, _, rfl⟩; omega
  exact (hindep.indepFun_finset₀ _ _ hdisj hX).comp
    (Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply ⟨j.1, Finset.mem_range.mpr j.2⟩)
    (Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply
      ⟨n + j.1, Finset.mem_map.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩⟩)

private lemma map_split_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {n : ℕ} {ι_map : Fin n → ℕ}
    (hinj : Function.Injective ι_map) :
    P.map (fun ω (j : Fin n) ↦ X (ι_map j) ω) = Measure.pi (fun _ : Fin n ↦ P.map (X 0)) := by
  rw [(hindep.precomp hinj).map_fun_eq_pi_map (fun j ↦ hX (ι_map j))]
  congr 1; funext j; exact (hident _).map_eq

private lemma integrableOn_sq_diff_of_ae_le {fHat f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hfHat_m : Measurable fHat) (hf_m : Measurable f) (hvol_lt : volume S < ⊤)
    (h_ae : ∀ᵐ x ∂(volume.restrict S), |fHat x - f x| ≤ c / 2) :
    IntegrableOn (fun x ↦ (fHat x - f x) ^ 2) S volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hvol_lt]⟩
  exact (MemLp.of_bound (p := 1) ((hfHat_m.sub hf_m).pow_const 2).aestronglyMeasurable.restrict
    ((c / 2) ^ 2) (h_ae.mono fun x hx ↦ by
      dsimp only [Pi.sub_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (fHat x - f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)).integrable le_rfl

private lemma setIntegral_withDensity_ofReal {μ : Measure ℝ} {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hmap : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {S : Set ℝ} (hS : MeasurableSet S) (h : ℝ → ℝ) :
    ∫ y in S, h y ∂μ = ∫ y in S, f y * h y ∂volume := by
  rw [hmap, restrict_withDensity hS, integral_withDensity_eq_integral_toReal_smul
    hf_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hf_nn _)])

private lemma integral_pi_eval_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {φ : ℝ → ℝ} (hφ : Measurable φ) (j : Fin n) :
    ∫ v₂ : Fin n → ℝ, φ (v₂ j) ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ y, φ y ∂μ := by
  change ∫ v₂ : Fin n → ℝ, φ (Function.eval j v₂) ∂(Measure.pi fun _ : Fin n ↦ μ) = _
  rw [← integral_map (measurable_pi_apply j).aemeasurable hφ.aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq]

private lemma prob_split_log_diff_le_of_good {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f fHat : ℝ → ℝ} (hf_m : Measurable f) (hfHat_m : Measurable fHat)
    (hf_p : IsProbabilityDensity f) (hmap : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {S : Set ℝ} (hS : MeasurableSet S) (hvol : volume S < ⊤) (hμc : μ Sᶜ = 0) (hμ_ac : μ ≪ volume)
    {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) (hfx : ∀ x ∈ S, c ≤ f x ∧ f x ≤ M)
    (hf_mass : ∫ x in S, f x = 1) (hg_mass : ∫ x in S, fHat x = 1)
    (h_ae_S : ∀ᵐ x ∂(volume.restrict S), |fHat x - f x| ≤ c / 2) {n : ℕ} (hn1 : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hL2 : √(n : ℝ) * ∫ x in S, (fHat x - f x) ^ 2 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real {v₂ | ε ≤ ‖√(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.log (fHat (v₂ j))) - -((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (f (v₂ j)))) - 0‖} ≤
      (4 / (ε ^ 2 * c) + 4 * M / (ε * c ^ 2)) * δ := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hvol]⟩
  have hM_p := hc.trans_le hcM; have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let ν₂ := Measure.pi fun _ : Fin n ↦ μ; let S₁ := {x ∈ S | |fHat x - f x| ≤ c / 2}
  have hS₁_m : MeasurableSet S₁ :=
    hS.inter (measurableSet_le (continuous_abs.measurable.comp (hfHat_m.sub hf_m)) measurable_const)
  have hμ_S₁ : μ S₁ᶜ = 0 := measure_mono_null (t := Sᶜ ∪ (S \ S₁)) (fun x hx ↦ by
    by_cases hxS : x ∈ S; exacts [Or.inr ⟨hxS, hx⟩, Or.inl hxS]) (measure_union_null hμc (hμ_ac (by
      rw [show S \ S₁ = {x | c / 2 < |fHat x - f x|} ∩ S by ext; simp [S₁]; tauto,
        ← Measure.restrict_apply' hS]; simpa only [not_le] using ae_iff.mp h_ae_S)))
  have hsq_int := integrableOn_sq_diff_of_ae_le hfHat_m hf_m hvol h_ae_S
  let ξ := S₁.indicator fun y ↦ (fHat y - f y) / f y
  let R := S₁.indicator fun y ↦ (Real.log (fHat y) - Real.log (f y)) - (fHat y - f y) / f y
  let L₁ (v₂ : Fin n → ℝ) := √(n : ℝ) * (-(n : ℝ)⁻¹ * ∑ j : Fin n, ξ (v₂ j))
  let R_t (v₂ : Fin n → ℝ) := √(n : ℝ) * (-(n : ℝ)⁻¹ * ∑ j : Fin n, R (v₂ j))
  have hξ_eq : ξ =ᵐ[μ] S.indicator fun y ↦ (fHat y - f y) / f y :=
    (ae_iff.mpr hμ_S₁).mono fun y hy ↦ by simp [ξ, hy, hy.1]
  have hξ_m : Measurable ξ := ((hfHat_m.sub hf_m).div hf_m).indicator hS₁_m
  have hξ_Lp : MemLp ξ 2 μ := MemLp.of_bound hξ_m.aestronglyMeasurable (1 / 2)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; dsimp only [ξ]; by_cases hy : y ∈ S₁
      · rw [Set.indicator_of_mem hy, abs_div, abs_of_pos (hc.trans_le (hfx y hy.1).1)]
        exact (div_le_div₀ (by positivity) hy.2 hc (hfx y hy.1).1).trans_eq (by field_simp [hc.ne'])
      · simp [hy])
  have hξ_mean : ∫ y, ξ y ∂μ = 0 := by
    have hfHat_int : IntegrableOn fHat S volume := ((MemLp.of_bound (p := 1)
      (hfHat_m.sub hf_m).aestronglyMeasurable.restrict (c / 2) (h_ae_S.mono fun _ h ↦ by
        simpa [Real.norm_eq_abs] using h)).integrable le_rfl |>.add
      hf_p.integrable.integrableOn).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
    rw [integral_congr_ae hξ_eq, integral_indicator hS, setIntegral_withDensity_ofReal hf_m
      hf_p.nonneg hmap hS, integral_congr_ae ((ae_restrict_mem hS).mono fun y hy ↦ by
        dsimp only; field_simp [(hc.trans_le (hfx y hy).1).ne'] :
        (fun y ↦ f y * ((fHat y - f y) / f y)) =ᵐ[volume.restrict S] fun y ↦ fHat y - f y),
      integral_sub hfHat_int hf_p.integrable.integrableOn, hg_mass, hf_mass, sub_self]
  have hξ_var : Var[ξ; μ] ≤ c⁻¹ * ∫ x in S, (fHat x - f x) ^ 2 := by
    rw [variance_of_integral_eq_zero hξ_m.aemeasurable hξ_mean, integral_congr_ae (hξ_eq.mono
      fun y hy ↦ show ξ y ^ 2 = S.indicator (fun z ↦ ((fHat z - f z) / f z) ^ 2) y by
        rw [hy]; by_cases hyS : y ∈ S <;> simp [hyS]), integral_indicator hS,
      setIntegral_withDensity_ofReal hf_m hf_p.nonneg hmap hS, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (hf_p.nonneg y) (sq_nonneg _))
      (hsq_int.const_mul c⁻¹) ((ae_restrict_mem hS).mono fun y hy ↦ ?_)
    dsimp only; rw [show f y * ((fHat y - f y) / f y) ^ 2 = (f y)⁻¹ * (fHat y - f y) ^ 2 by
      field_simp [(hc.trans_le (hfx y hy).1).ne']]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hfx y hy).1) (sq_nonneg _)
  have hL1 : ν₂.real {v₂ | ε / 2 ≤ |L₁ v₂|} ≤ (4 / (ε ^ 2 * c)) * δ := by
    have hL1_mean : ν₂[L₁] = 0 := by
      dsimp only [L₁]; rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ
        (f := fun j (v : Fin n → ℝ) ↦ ξ (v j)) fun j _ ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ)
          j).integrable_comp_of_integrable (hξ_Lp.integrable one_le_two), Finset.sum_congr rfl fun
          j _ ↦ integral_pi_eval_eq hξ_m j, hξ_mean, Finset.sum_const_zero, mul_zero, mul_zero]
    have hL1_var : Var[L₁; ν₂] = Var[ξ; μ] := by
      have hpi := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ ↦ ξ)
        (fun _ ↦ hξ_Lp); rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hpi
      rw [show L₁ = fun v₂ ↦ √(n : ℝ) * (-(n : ℝ)⁻¹ * (∑ j : Fin n, fun v ↦ ξ (v j)) v₂) by
          ext; simp [L₁, Finset.sum_apply], variance_const_mul, variance_const_mul, hpi,
        Real.sq_sqrt (Nat.cast_nonneg n), neg_sq, inv_pow]; field_simp [hn_p.ne']
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (((memLp_finsetSum Finset.univ
      fun j _ ↦ hξ_Lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) j)
      ).const_mul (-(n : ℝ)⁻¹)).const_mul √(n : ℝ)) (half_pos hε)
    change ν₂ {v₂ | ε / 2 ≤ |L₁ v₂ - ν₂[L₁]|} ≤ ENNReal.ofReal (Var[L₁; ν₂] / (ε / 2) ^ 2) at hcheb
    rw [hL1_mean, hL1_var] at hcheb; simp_rw [sub_zero] at hcheb
    exact ((ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
      ).trans (div_le_div_of_nonneg_right (hξ_var.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) (Real.one_le_sqrt.mpr
      (Nat.one_le_cast.mpr hn1))).trans hL2) (inv_nonneg.mpr hc.le))) (sq_nonneg _))).trans_eq
      (by field_simp [hc.ne', hε.ne']; ring)
  have hR_m : Measurable R := (((Real.measurable_log.comp hfHat_m).sub
    (Real.measurable_log.comp hf_m)).sub ((hfHat_m.sub hf_m).div hf_m)).indicator hS₁_m
  have hR_le (y : ℝ) : |R y| ≤ S₁.indicator (fun z ↦ (2 / c ^ 2) * (fHat z - f z) ^ 2) y := by
    dsimp only [R]; by_cases hy : y ∈ S₁
    · simpa only [Set.indicator_of_mem hy] using abs_log_sub_log_sub_div_le hc (hfx y hy.1).1 hy.2
    · simp [hy]
  have hR_int : Integrable (fun y ↦ |R y|) μ := (MemLp.of_bound (p := 1)
    (continuous_abs.measurable.comp hR_m).aestronglyMeasurable (1 / 2) (ae_of_all _ fun y ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (abs_nonneg _)]; by_cases hy : y ∈ S₁
      · exact ((by simpa [hy] using hR_le y : |R y| ≤ 2 / c ^ 2 * (fHat y - f y) ^ 2).trans_eq
          (by rw [sq_abs])).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          hy.2 2) (by positivity)).trans_eq (by field_simp [hc.ne']))
      · simp [R, hy])).integrable le_rfl
  have hR_abs : ∫ y, |R y| ∂μ ≤ (2 * M / c ^ 2) * ∫ x in S, (fHat x - f x) ^ 2 := by
    rw [integral_congr_ae ((ae_iff.mpr hμc).mono fun y hy ↦ show |R y| =
        S.indicator (fun z ↦ |R z|) y by rw [Set.indicator_of_mem hy]), integral_indicator hS,
      setIntegral_withDensity_ofReal hf_m hf_p.nonneg hmap hS, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (hf_p.nonneg y) (abs_nonneg _))
      (hsq_int.const_mul _) ((ae_restrict_mem hS).mono fun y hy ↦ ?_)
    by_cases hy1 : y ∈ S₁
    · exact (mul_le_mul (hfx y hy).2 ((hR_le y).trans_eq (Set.indicator_of_mem hy1 _))
        (abs_nonneg _) hM_p.le).trans_eq (by ring)
    · simp only [R, Set.indicator_of_notMem hy1, abs_zero, mul_zero]; positivity
  have hR : ν₂.real {v₂ | ε / 2 ≤ |R_t v₂|} ≤ (4 * M / (ε * c ^ 2)) * δ := by
    let sumR (v₂ : Fin n → ℝ) := √(n : ℝ) * (n : ℝ)⁻¹ * ∑ j : Fin n, |R (v₂ j)|
    have hRj j :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ) j).integrable_comp_of_integrable hR_int
    have hsum_eq : ∫ v₂, sumR v₂ ∂ν₂ = √(n : ℝ) * ∫ y, |R y| ∂μ := by
      dsimp only [sumR]; rw [integral_const_mul, integral_finsetSum Finset.univ
        (f := fun j (v : Fin n → ℝ) ↦ |R (v j)|) fun j _ ↦ hRj j, Finset.sum_congr rfl fun j _ ↦
        integral_pi_eval_eq (φ := fun y ↦ |R y|) (continuous_abs.measurable.comp hR_m) j,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_p.ne']
    have hR1 : ν₂.real {v₂ | ε / 2 ≤ |R_t v₂|} ≤ (∫ v₂, sumR v₂ ∂ν₂) / (ε / 2) :=
      (measureReal_mono fun v₂ hv₂ ↦ le_trans hv₂ (by
        change |√(n : ℝ) * (-(n : ℝ)⁻¹ * ∑ j : Fin n, R (v₂ j))| ≤
          √(n : ℝ) * (n : ℝ)⁻¹ * ∑ j : Fin n, |R (v₂ j)|
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (inv_nonneg.mpr hn_p.le), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))).trans
        ((le_div_iff₀' (half_pos hε)).mpr (mul_meas_ge_le_integral_of_nonneg (ae_of_all ν₂ fun _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          ((integrable_finsetSum Finset.univ fun j _ ↦ hRj j).const_mul _) (ε / 2)))
    have hmul : √(n : ℝ) * ∫ y, |R y| ∂μ ≤ (2 * M / c ^ 2) * δ :=
      ((mul_le_mul_of_nonneg_left hR_abs (Real.sqrt_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hL2 (by positivity))
    exact ((hR1.trans_eq (by rw [hsum_eq])).trans
      (div_le_div_of_nonneg_right hmul (half_pos hε).le)).trans_eq
      (by field_simp [hc.ne', hε.ne']; ring)
  let G₂ : Set (Fin n → ℝ) := {v₂ | ∀ j : Fin n, v₂ j ∈ S₁}
  have hG₂_null : ν₂ G₂ᶜ = 0 := measure_mono_null (t := ⋃ j : Fin n, {v₂ : Fin n → ℝ | v₂ j ∈ S₁ᶜ})
    (fun _ hv₂ ↦ Set.mem_iUnion.mpr (not_forall.mp hv₂)) (measure_iUnion_null fun j ↦ by
      simpa [Set.preimage, hμ_S₁] using (measurePreserving_eval (fun _ : Fin n ↦ μ) j
        ).measure_preimage hS₁_m.compl.nullMeasurableSet)
  have hsubE : {v₂ : Fin n → ℝ | ε ≤ ‖√(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.log (fHat (v₂ j))) - -((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (f (v₂ j)))) - 0‖} ⊆
      G₂ᶜ ∪ ({v₂ | ε / 2 ≤ |L₁ v₂|} ∪ {v₂ | ε / 2 ≤ |R_t v₂|}) := fun v₂ hv₂ ↦ by
    by_cases hvG : v₂ ∈ G₂; swap; · exact Or.inl hvG
    right; simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hv₂
    have heq : √(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (fHat (v₂ j))) -
        -((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (f (v₂ j)))) = L₁ v₂ + R_t v₂ := by
      have hid : -((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (fHat (v₂ j))) - -((n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.log (f (v₂ j))) = -(n : ℝ)⁻¹ * ∑ j : Fin n, (ξ (v₂ j) + R (v₂ j)) := by
        rw [← neg_mul, ← neg_mul, ← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
          simp only [ξ, R, Set.indicator_of_mem (hvG j)]; ring)
      dsimp only [L₁, R_t]; rw [hid, Finset.sum_add_distrib]; ring
    rw [heq] at hv₂; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [abs_add_le (L₁ v₂) (R_t v₂)]
  exact ((measureReal_mono hsubE).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
    (measureReal_union_le _ _)))).trans (by
      rw [measureReal_def, hG₂_null, ENNReal.toReal_zero, zero_add]
      exact (add_le_add hL1 hR).trans_eq (by ring))

private lemma tendstoInMeasure_sqrt_mul_split_log_diff_of_L2_rate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    {f : ℝ → ℝ} (hf_m : Measurable f) (hf_p : IsProbabilityDensity f)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) {S : Set ℝ}
    (hS : MeasurableSet S) (hbdd : IsBoundedAwayFromZeroAndTopOn f S) (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S)
    (Va Vb : (n : ℕ) → Ω → Fin n → ℝ) (hVa : ∀ n, AEMeasurable (Va n) P)
    (hVb : ∀ n, AEMeasurable (Vb n) P)
    (hVb_law : ∀ n, P.map (Vb n) = Measure.pi fun _ : Fin n ↦ P.map (X 0))
    (hV_ind : ∀ n, IndepFun (Va n) (Vb n) P) (g : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hg_m : ∀ n, Measurable (Function.uncurry (g n)))
    (hg_mass : ∀ n ≥ 1, ∀ v, ∫ x in S, g n v x = 1) (hsup : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S, ε ≤ |g n (Va n ω) x - f x|}) atTop (𝓝 0)) (hL2 : ∀ ε > 0, Tendsto
      (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) * ∫ x in S, (g n (Va n ω) x - f x) ^ 2}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.log (g n (Va n ω) (Vb n ω j))) - -((n : ℝ)⁻¹ * ∑ j : Fin n,
      Real.log (f (Vb n ω j))))) atTop 0 := by
  rcases hbdd with ⟨c, M, hc, hcM, hfx⟩
  obtain ⟨hvol, hf_compl, _⟩ := bounded_support_facts (hX 0) hf_p hmap hS ⟨c, M, hc, hcM, hfx⟩ hmem
  let μ := P.map (X 0)
  have hμc : μ Sᶜ = 0 := (Measure.map_apply_of_aemeasurable (hX 0) hS.compl).trans (ae_iff.mp hmem)
  have hμ_ac : μ ≪ volume := (show μ = _ from hmap) ▸ withDensity_absolutelyContinuous _ _
  have hf_mass : ∫ x in S, f x = 1 := by
    have ha := integral_add_compl hS hf_p.integrable
    rwa [integral_eq_zero_of_ae hf_compl, add_zero, hf_p.integral_eq_one] at ha
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  let K := 4 / (ε ^ 2 * c) + 4 * M / (ε * c ^ 2)
  have hK_p : 0 < K := by have : 0 < M := hc.trans_le hcM; positivity
  let δ := η / (4 * K); have hδ_p : 0 < δ := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp (hsup (c / 2) (half_pos hc))) (η / 4) (by positivity),
    (Metric.tendsto_nhds.mp (hL2 δ hδ_p)) (η / 4) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with n hn_sup hn_L2 hn1
  let ν₁ := P.map (Va n); let ν₂ := Measure.pi fun _ : Fin n ↦ μ
  have hν₁_p : IsProbabilityMeasure ν₁ := ⟨by
    rw [Measure.map_apply_of_aemeasurable (hVa n) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let badAe : Set (Fin n → ℝ) := {v | (volume.restrict S) {x | c / 2 < |g n v x - f x|} ≠ 0}
  have hbadAe_m : MeasurableSet badAe := ((measurable_measure_prodMk_left (measurableSet_lt
    measurable_const (continuous_abs.measurable.comp ((hg_m n).sub (hf_m.comp measurable_snd)))))
    (measurableSet_singleton (0 : ℝ≥0∞))).compl
  have hbadAe_sub v (hv : v ∈ badAe) : ∃ x ∈ S, c / 2 ≤ |g n v x - f x| := by
    change (volume.restrict S) {x | c / 2 < |g n v x - f x|} ≠ 0 at hv
    rw [Measure.restrict_apply' hS] at hv; by_contra! hem
    rw [Set.eq_empty_of_forall_notMem (s := {x | c / 2 < |g n v x - f x|} ∩ S)
      fun x ⟨h1, h2⟩ ↦ lt_asymm h1 (hem x h2), measure_empty] at hv; exact hv rfl
  let badL2 : Set (Fin n → ℝ) := {v | ENNReal.ofReal δ <
    ENNReal.ofReal (√(n : ℝ)) * ∫⁻ x in S, ENNReal.ofReal ((g n v x - f x) ^ 2) ∂volume}
  have hbadL2_m : MeasurableSet badL2 := measurableSet_lt measurable_const
    (((((hg_m n).comp measurable_swap).sub (hf_m.comp measurable_fst)).pow_const 2
      |>.ennreal_ofReal).lintegral_prod_left'.const_mul _)
  let bad := badAe ∪ badL2
  have hlin_of {v} (h_ae : ∀ᵐ x ∂(volume.restrict S), |g n v x - f x| ≤ c / 2) :
      (∫⁻ x in S, ENNReal.ofReal ((g n v x - f x) ^ 2) ∂volume) =
        ENNReal.ofReal (∫ x in S, (g n v x - f x) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_diff_of_ae_le
      ((hg_m n).comp measurable_prodMk_left) hf_m hvol h_ae) (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hbad_b : ν₁.real bad ≤ P.real {ω | ∃ x ∈ S, c / 2 ≤ |g n (Va n ω) x - f x|} +
      P.real {ω | δ ≤ √(n : ℝ) * ∫ x in S, (g n (Va n ω) x - f x) ^ 2} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hVa n) (hbadAe_m.union hbadL2_m),
      ← measureReal_def]
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le (μ := P) _ _)
    rcases hω with h1 | h2; · exact Or.inl (hbadAe_sub _ h1)
    · by_cases h1 : Va n ω ∈ badAe; · exact Or.inl (hbadAe_sub _ h1)
      · right; have h_ae : ∀ᵐ x ∂(volume.restrict S), |g n (Va n ω) x - f x| ≤ c / 2 := by
          rw [ae_iff]; simpa only [badAe, Set.mem_ofPred_eq, ne_eq, not_not, not_le] using h1
        change ENNReal.ofReal δ < ENNReal.ofReal (√(n : ℝ)) * _ at h2
        rw [hlin_of h_ae, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h2
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ_p.le).mp h2).le
  let E : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {p | ε ≤ ‖√(n : ℝ) * (-((n : ℝ)⁻¹ * ∑ j : Fin n,
    Real.log (g n p.1 (p.2 j))) - -((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (f (p.2 j)))) - 0‖}
  have hE_m : MeasurableSet E := measurableSet_le measurable_const (((((Finset.measurable_sum
    Finset.univ fun j _ ↦ Real.measurable_log.comp ((hg_m n).comp (measurable_fst.prodMk
    ((measurable_pi_apply j).comp measurable_snd)))).const_mul _).neg.sub
    ((Finset.measurable_sum Finset.univ fun j _ ↦ Real.measurable_log.comp (hf_m.comp
    ((measurable_pi_apply j).comp measurable_snd))).const_mul _).neg).const_mul _).sub_const 0).norm
  have hgood v₁ (hv₁ : v₁ ∉ bad) : ν₂.real (Prod.mk v₁ ⁻¹' E) ≤ η / 4 := by
    have hv_ae : ∀ᵐ x ∂(volume.restrict S), |g n v₁ x - f x| ≤ c / 2 := by
      rw [ae_iff]; simp only [not_le]; exact not_ne_iff.mp fun h ↦ hv₁ (Or.inl h)
    have hv_L2 := mt Or.inr hv₁
    change ¬ ENNReal.ofReal δ < ENNReal.ofReal (√(n : ℝ)) * _ at hv_L2
    rw [not_lt, hlin_of hv_ae, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hv_L2
    exact (prob_split_log_diff_le_of_good hf_m ((hg_m n).comp measurable_prodMk_left) hf_p hmap
      hS hvol hμc hμ_ac hc hcM hfx hf_mass (hg_mass n hn1 v₁) hv_ae hn1 hε
      ((ENNReal.ofReal_le_ofReal_iff hδ_p.le).mp hv_L2)).trans_eq (by
        dsimp [K, δ]; have hM : 0 < M := hc.trans_le hcM; field_simp [hK_p.ne'])
  have hpt v₁ : ν₂ (Prod.mk v₁ ⁻¹' E) ≤
      bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) v₁ + ENNReal.ofReal (η / 4) := by
    by_cases hv₁ : v₁ ∈ bad
    · rw [Set.indicator_of_mem hv₁]; exact (prob_le_one (μ := ν₂)).trans le_self_add
    · rw [Set.indicator_of_notMem hv₁, zero_add, ← ENNReal.ofReal_toReal (measure_ne_top ν₂ _)]
      exact ENNReal.ofReal_le_ofReal (hgood v₁ hv₁)
  have hmain : P.real ((fun ω ↦ (Va n ω, Vb n ω)) ⁻¹' E) ≤ ν₁.real bad + η / 4 := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable ((hVa n).prodMk (hVb n)) hE_m,
      (indepFun_iff_map_prod_eq_prod_map_map (hVa n) (hVb n)).mp (hV_ind n), hVb_law n,
      Measure.prod_apply hE_m]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₁ bad,
      ENNReal.ofReal_ne_top⟩) ((lintegral_mono hpt).trans_eq (by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator (hbadAe_m.union hbadL2_m),
          setLIntegral_one, lintegral_const, measure_univ, mul_one]))).trans_eq (by
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity), measureReal_def])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_sup hn_L2 ⊢
  simp only [Pi.zero_apply]; exact (hmain.trans (add_le_add hbad_b le_rfl)).trans_lt (by linarith)

/-- Second-split negligibility `√n * (Ĥ₂(X) - H₀₂(X)) →ᵖ 0` under cross-fitting and `L²` rate. -/
theorem tendstoInMeasure_sqrt_mul_splitEntropyTwo_sub_oracle_of_L2_rate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f_X : ℝ → ℝ} (hf_meas : Measurable f_X)
    (hf_prob : IsProbabilityDensity f_X)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x)) {S_X : Set ℝ}
    (hS : MeasurableSet S_X) (hbdd : IsBoundedAwayFromZeroAndTopOn f_X S_X)
    (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S_X) (g₁ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hg₁_meas : ∀ n, Measurable (Function.uncurry (g₁ n)))
    (hg₁_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, g₁ n v x = 1) (hsup : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      P.real {ω | ∃ x ∈ S_X, ε ≤ |g₁ n (fun j : Fin n ↦ X j.1 ω) x - f_X x|}) atTop (𝓝 0))
    (hL2 : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (g₁ n (fun j : Fin n ↦ X j.1 ω) x - f_X x) ^ 2}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (splitEntropyTwo
      (g₁ n (fun j : Fin n ↦ X j.1 ω)) (fun k ↦ X k ω) n -
      oracleSplitEntropyTwo f_X (fun k ↦ X k ω) n)) atTop 0 :=
  (tendstoInMeasure_sqrt_mul_split_log_diff_of_L2_rate hX hf_meas hf_prob hmap hS hbdd hmem
    (fun n ω (j : Fin n) ↦ X j.1 ω) (fun n ω (j : Fin n) ↦ X (n + j.1) ω)
    (fun _ ↦ AEMeasurable.of_eval fun j ↦ hX j.1)
    (fun n ↦ AEMeasurable.of_eval fun j ↦ hX (n + j.1))
    (fun _ ↦ map_split_eq_pi hX hindep hident (fun _ _ h ↦ Fin.ext (by omega)))
    (indepFun_splits hX hindep) g₁ hg₁_meas hg₁_mass hsup hL2).congr (fun _ ↦ Eventually.of_forall
      fun _ ↦ by simp only [splitEntropyTwo_apply, oracleSplitEntropyTwo_apply,
        ← Fin.sum_univ_eq_sum_range]) EventuallyEq.rfl

/-- First-split negligibility `√n * (Ĥ₁(X) - H₀₁(X)) →ᵖ 0` under cross-fitting and `L²` rate. -/
theorem tendstoInMeasure_sqrt_mul_splitEntropyOne_sub_oracle_of_L2_rate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f_X : ℝ → ℝ} (hf_meas : Measurable f_X)
    (hf_prob : IsProbabilityDensity f_X)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x)) {S_X : Set ℝ}
    (hS : MeasurableSet S_X) (hbdd : IsBoundedAwayFromZeroAndTopOn f_X S_X)
    (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S_X) (g₂ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hg₂_meas : ∀ n, Measurable (Function.uncurry (g₂ n)))
    (hg₂_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, g₂ n v x = 1) (hsup : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      P.real {ω | ∃ x ∈ S_X, ε ≤ |g₂ n (fun j : Fin n ↦ X (n + j.1) ω) x - f_X x|}) atTop (𝓝 0))
    (hL2 : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (g₂ n (fun j : Fin n ↦ X (n + j.1) ω) x - f_X x) ^ 2}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (splitEntropyOne
      (g₂ n (fun j : Fin n ↦ X (n + j.1) ω)) (fun k ↦ X k ω) n -
      oracleSplitEntropyOne f_X (fun k ↦ X k ω) n)) atTop 0 :=
  (tendstoInMeasure_sqrt_mul_split_log_diff_of_L2_rate hX hf_meas hf_prob hmap hS hbdd hmem
    (fun n ω (j : Fin n) ↦ X (n + j.1) ω) (fun n ω (j : Fin n) ↦ X j.1 ω)
    (fun n ↦ AEMeasurable.of_eval fun j ↦ hX (n + j.1))
    (fun _ ↦ AEMeasurable.of_eval fun j ↦ hX j.1)
    (fun _ ↦ map_split_eq_pi hX hindep hident Fin.val_injective)
    (fun n ↦ (indepFun_splits hX hindep n).symm) g₂ hg₂_meas hg₂_mass hsup hL2).congr (fun _ ↦
      Eventually.of_forall fun _ ↦ by simp only [splitEntropyOne_apply, oracleSplitEntropyOne_apply,
        ← Fin.sum_univ_eq_sum_range]) EventuallyEq.rfl

/-- Marginal `√n`-rate negligibility `√n * (Ĥ(X) - H₀(X)) →ᵖ 0` under unit-mass, uniform
consistency, and cross-fitting `L²` `o_P(n^{-1/4})` rate hypotheses. -/
theorem tendstoInMeasure_sqrt_mul_crossFittedEntropy_sub_oracle_of_L2_rate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f_X : ℝ → ℝ} (hf_meas : Measurable f_X)
    (hf_prob : IsProbabilityDensity f_X)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x)) {S_X : Set ℝ}
    (hS : MeasurableSet S_X) (hbdd : IsBoundedAwayFromZeroAndTopOn f_X S_X)
    (hmem : ∀ᵐ ω ∂P, X 0 ω ∈ S_X) (g₁ g₂ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hg₁_meas : ∀ n, Measurable (Function.uncurry (g₁ n)))
    (hg₂_meas : ∀ n, Measurable (Function.uncurry (g₂ n)))
    (hg₁_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, g₁ n v x = 1)
    (hg₂_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, g₂ n v x = 1) (hsup₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      P.real {ω | ∃ x ∈ S_X, ε ≤ |g₁ n (fun j : Fin n ↦ X j.1 ω) x - f_X x|}) atTop (𝓝 0))
    (hsup₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ |g₂ n (fun j : Fin n ↦ X (n + j.1) ω) x - f_X x|}) atTop (𝓝 0))
    (hL2₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ √(n : ℝ) * ∫ x in S_X, (g₁ n (fun j : Fin n ↦ X j.1 ω) x - f_X x) ^ 2}) atTop (𝓝 0))
    (hL2₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (g₂ n (fun j : Fin n ↦ X (n + j.1) ω) x - f_X x) ^ 2}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ √(n : ℝ) * (crossFittedEntropy
      (g₁ n (fun j : Fin n ↦ X j.1 ω)) (g₂ n (fun j : Fin n ↦ X (n + j.1) ω))
      (fun k ↦ X k ω) n - oracleCrossFittedEntropy f_X (fun k ↦ X k ω) n)) atTop 0 :=
  (tendstoInMeasure_half_add
    (tendstoInMeasure_sqrt_mul_splitEntropyOne_sub_oracle_of_L2_rate hX hindep hident hf_meas
      hf_prob hmap hS hbdd hmem g₂ hg₂_meas hg₂_mass hsup₂ hL2₂)
    (tendstoInMeasure_sqrt_mul_splitEntropyTwo_sub_oracle_of_L2_rate hX hindep hident hf_meas
      hf_prob hmap hS hbdd hmem g₁ hg₁_meas hg₁_mass hsup₁ hL2₁)).congr
    (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [crossFittedEntropy_apply]; ring) EventuallyEq.rfl

/-- Joint bivariate `√n`-rate negligibility `√n * (Ĥ(X) - H₀(X), Ĥ(Y) - H₀(Y)) →ᵖ 0` under
cross-fitting `L²` rates `o_P(n^{-1/4})` on `S_X` and `S_Y`. -/
theorem tendstoInMeasure_sqrt_mul_crossFittedEntropy_pair_of_L2_rate {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX_meas : Measurable f_X) (hfY_meas : Measurable f_Y) (hfX : IsProbabilityDensity f_X)
    (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    {S_X S_Y : Set ℝ} (hSX : MeasurableSet S_X) (hSY : MeasurableSet S_Y)
    (hbddX : IsBoundedAwayFromZeroAndTopOn f_X S_X) (hbddY : IsBoundedAwayFromZeroAndTopOn f_Y S_Y)
    (hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ S_X) (hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ S_Y)
    (gX₁ gX₂ gY₁ gY₂ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hgX₁_meas : ∀ n, Measurable (Function.uncurry (gX₁ n)))
    (hgX₂_meas : ∀ n, Measurable (Function.uncurry (gX₂ n)))
    (hgY₁_meas : ∀ n, Measurable (Function.uncurry (gY₁ n)))
    (hgY₂_meas : ∀ n, Measurable (Function.uncurry (gY₂ n)))
    (hgX₁_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, gX₁ n v x = 1)
    (hgX₂_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, gX₂ n v x = 1)
    (hgY₁_mass : ∀ n ≥ 1, ∀ v, ∫ y in S_Y, gY₁ n v y = 1)
    (hgY₂_mass : ∀ n ≥ 1, ∀ v, ∫ y in S_Y, gY₂ n v y = 1) (hsupX₁ : ∀ ε > 0, Tendsto
      (fun n : ℕ ↦ P.real {ω | ∃ x ∈ S_X, ε ≤ |gX₁ n (fun j : Fin n ↦ (Z j.1 ω).1) x - f_X x|})
      atTop (𝓝 0)) (hsupX₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ |gX₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).1) x - f_X x|}) atTop (𝓝 0))
    (hsupY₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ y ∈ S_Y, ε ≤ |gY₁ n (fun j : Fin n ↦ (Z j.1 ω).2) y - f_Y y|}) atTop (𝓝 0))
    (hsupY₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ y ∈ S_Y, ε ≤ |gY₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).2) y - f_Y y|}) atTop (𝓝 0))
    (hL2X₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (gX₁ n (fun j : Fin n ↦ (Z j.1 ω).1) x - f_X x) ^ 2}) atTop (𝓝 0))
    (hL2X₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (gX₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).1) x - f_X x) ^ 2}) atTop (𝓝 0))
    (hL2Y₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ y in S_Y, (gY₁ n (fun j : Fin n ↦ (Z j.1 ω).2) y - f_Y y) ^ 2}) atTop (𝓝 0))
    (hL2Y₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ y in S_Y, (gY₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).2) y - f_Y y) ^ 2}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (gX₁ n (fun j : Fin n ↦ (Z j.1 ω).1))
          (gX₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).1)) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (gY₁ n (fun j : Fin n ↦ (Z j.1 ω).2))
          (gY₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).2)) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) atTop 0 :=
  tendstoInMeasure_pair_of_components
    (tendstoInMeasure_sqrt_mul_crossFittedEntropy_sub_oracle_of_L2_rate
      (fun k ↦ measurable_fst.comp_aemeasurable (hZ k))
      (hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst))
      (fun k ↦ (hident k).comp measurable_fst) hfX_meas hfX hmapX hSX hbddX hmemX gX₁ gX₂
      hgX₁_meas hgX₂_meas hgX₁_mass hgX₂_mass hsupX₁ hsupX₂ hL2X₁ hL2X₂)
    (tendstoInMeasure_sqrt_mul_crossFittedEntropy_sub_oracle_of_L2_rate
      (fun k ↦ measurable_snd.comp_aemeasurable (hZ k))
      (hindep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd))
      (fun k ↦ (hident k).comp measurable_snd) hfY_meas hfY hmapY hSY hbddY hmemY gY₁ gY₂
      hgY₁_meas hgY₂_meas hgY₁_mass hgY₂_mass hsupY₁ hsupY₂ hL2Y₁ hL2Y₂)

end OpOneRates

end Papers.arxiv_2311_04696
