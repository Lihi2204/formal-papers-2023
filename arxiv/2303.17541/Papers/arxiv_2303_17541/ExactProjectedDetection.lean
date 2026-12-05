module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Projected Fourier Detection Guarantees

Second-moment tail bounds (Lemma A.1), projected Fourier series/Parseval identities, cylinder
continuity and tail bounds, Fubini-Parseval slice-tail bounds, Theorem III.1, and the sharp
constant-1 Minkowski global-$L^2$ projected detection guarantee.

## Main declarations

- `Papers.arxiv_2303_17541.measureReal_norm_ge_of_bdd` and
  `Papers.arxiv_2303_17541.measureReal_norm_ge_supNorm`: Lemma A.1 and its torus specialization.
- `Papers.arxiv_2303_17541.hasSum_projFourierCoeff`,
  `Papers.arxiv_2303_17541.continuous_projFourierCoeff`, and
  `Papers.arxiv_2303_17541.l2NormSq_projFourierCoeff`: projected Fourier series, continuity, and
  Parseval identity.
- `Papers.arxiv_2303_17541.continuous_projCylinder`,
  `Papers.arxiv_2303_17541.supNorm_sub_projCylinder_le_tsum_tail`, and
  `Papers.arxiv_2303_17541.l2NormSq_slice_tail_le_global`: cylinder continuity, supremum tail
  bound, and Fubini–Parseval slice-tail energy bound.
- `Papers.arxiv_2303_17541.measureReal_projFourierCoeff_detected` and
  `Papers.arxiv_2303_17541.measureReal_projFourierCoeff_sub_slice_detected`: Theorem III.1 and
  the Minkowski slice-tail detection guarantee.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): Section 2.1
  (`eq:proj_fc`), Section 3 (`\label{eq:detectproject}`, Theorem III.1), and Appendix A
  (`\label{squared}`, Lemma A.1).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators ENNReal
open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2303_17541

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircleEPD : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleEPD :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureTorusVolumeEPD (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) :=
  Measure.pi.instIsProbabilityMeasure _

section SecondMomentAndProjectedFourier

/-- **Lemma A.1**: Second-moment lower tail bound for a bounded measurable
complex-valued function on a probability space. -/
theorem measureReal_norm_ge_of_bdd {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℂ} (hg : Measurable g)
    {δ' M_inf : ℝ} (hM : 0 < M_inf) (hbdd : ∀ x, ‖g x‖ ≤ M_inf) :
    ((∫ x, ‖g x‖ ^ 2 ∂ν) - δ' ^ 2) / M_inf ^ 2 ≤ ν.real {x | δ' ≤ ‖g x‖} := by
  let S : Set α := {x | δ' ≤ ‖g x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const hg.norm
  have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) ν := Integrable.of_bound
    (hg.norm.pow_const 2).aestronglyMeasurable (M_inf ^ 2) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbdd x) 2)
  have h1 : ∫ x in S, ‖g x‖ ^ 2 ∂ν ≤ ν.real S * M_inf ^ 2 :=
    (setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _)) hS
      fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbdd x) 2).trans_eq
      (by simp [Measure.real, smul_eq_mul])
  have h2 : ∫ x in Sᶜ, ‖g x‖ ^ 2 ∂ν ≤ δ' ^ 2 := by
    have hle : ∫ x in Sᶜ, ‖g x‖ ^ 2 ∂ν ≤ ν.real Sᶜ * δ' ^ 2 :=
      (setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hS.compl fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _)
        (le_of_lt (not_le.mp hx)) 2).trans_eq (by simp [Measure.real, smul_eq_mul])
    have hprob : ν.real Sᶜ ≤ 1 := by
      rw [probReal_compl_eq_one_sub hS]; linarith [measureReal_nonneg (μ := ν) (s := S)]
    exact hle.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hprob (sq_nonneg δ'))
  have := (integral_add_compl hS hint).symm; rw [div_le_iff₀ (sq_pos_of_pos hM)]; linarith

/-- Torus specialization of Lemma A.1 using `l2NormSq` and `supNorm`. -/
theorem measureReal_norm_ge_supNorm {d : ℕ} {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Measurable g) (hbdd : BddAbove (Set.range fun x ↦ ‖g x‖))
    (hpos : 0 < supNorm g) (δ' : ℝ) :
    (l2NormSq g - δ' ^ 2) / supNorm g ^ 2 ≤ (torusVolume d).real {x | δ' ≤ ‖g x‖} := by
  rw [l2NormSq_def]; exact measureReal_norm_ge_of_bdd hg hpos fun x ↦ norm_apply_le_supNorm hbdd x

private lemma splitFreq_left {d t : ℕ} (ht : t ≤ d) (k : Fin t → ℤ) (l : Fin (d - t) → ℤ)
    (j : Fin t) : splitFreq ht k l ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩ = k j := by
  rw [splitFreq_def]; exact dite_eq_left_of_eq_true (eq_true j.2)

private lemma splitFreq_right {d t : ℕ} (ht : t ≤ d) (k : Fin t → ℤ) (l : Fin (d - t) → ℤ)
    (j : Fin (d - t)) : splitFreq ht k l ⟨t + j.1, by omega⟩ = l j := by
  have hnot : ¬ (t + j.1 < t) := by omega
  rw [splitFreq_def]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnot)]; congr 1; ext; dsimp only; omega

private lemma splitFreq_injective {d t : ℕ} (ht : t ≤ d) (k : Fin t → ℤ) :
    Function.Injective (splitFreq ht k) := fun _ _ h ↦ by
  ext j; simpa only [splitFreq_right] using congr_fun h ⟨t + j.1, by omega⟩

private lemma splitFreq_decompose {d t : ℕ} (ht : t ≤ d) (m : Fin d → ℤ) :
    splitFreq ht (fun j : Fin t ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)
      (fun j : Fin (d - t) ↦ m ⟨t + j.1, by omega⟩) = m := by
  ext j; have := j.2; rw [splitFreq_def]; dsimp only
  split_ifs <;> [rfl; (congr 1; ext; dsimp only; omega)]

private lemma splitTorus_decompose {d t : ℕ} (ht : t ≤ d) (y : UnitAddTorus (Fin d)) :
    splitTorus ht (fun j : Fin t ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)
      (fun j : Fin (d - t) ↦ y ⟨t + j.1, by omega⟩) = y := by
  ext j; have := j.2; rw [splitTorus_def]; dsimp only
  split_ifs <;> [rfl; (congr 1; ext; dsimp only; omega)]

private lemma continuous_splitTorus_left {d t : ℕ} (ht : t ≤ d) (ξ : UnitAddTorus (Fin (d - t))) :
    Continuous (fun x : UnitAddTorus (Fin t) ↦ splitTorus ht x ξ) := by
  refine continuous_pi fun j ↦ ?_; simp_rw [splitTorus_def]
  split_ifs <;> [exact (continuous_apply _).comp continuous_id; exact continuous_const]

private lemma continuous_splitTorus_prod {d t : ℕ} (ht : t ≤ d) :
    Continuous (fun p : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)) ↦
      splitTorus ht p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_; simp_rw [splitTorus_def]
  split_ifs <;>
    [exact (continuous_apply _).comp continuous_fst; exact (continuous_apply _).comp continuous_snd]

private lemma norm_mFourier_apply_le_one {ι : Type*} [Fintype ι] (k : ι → ℤ)
    (x : UnitAddTorus ι) : ‖UnitAddTorus.mFourier k x‖ ≤ 1 :=
  ((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm

private lemma hasSum_mFourierCoeff_of_hasSum {m : ℕ} {ι : Type*} [Countable ι]
    {c : ι → ℂ} (hc : Summable (fun i ↦ ‖c i‖)) {φ : ι → Fin m → ℤ}
    {g : UnitAddTorus (Fin m) → ℂ}
    (hg : ∀ x, HasSum (fun i ↦ c i * UnitAddTorus.mFourier (φ i) x) (g x)) (k : Fin m → ℤ) :
    HasSum ({i | k = φ i}.indicator c) (UnitAddTorus.mFourierCoeff g k) := by
  let F : ι → UnitAddTorus (Fin m) → ℂ := fun i x ↦
    UnitAddTorus.mFourier (-k) x * (c i * UnitAddTorus.mFourier (φ i) x)
  have hF_meas : ∀ i, AEStronglyMeasurable (F i) (torusVolume m) := fun i ↦
    ((UnitAddTorus.mFourier (-k)).continuous.mul
      (continuous_const.mul (UnitAddTorus.mFourier (φ i)).continuous)).aestronglyMeasurable
  have h_bound : ∀ i, ∀ᵐ x ∂(torusVolume m), ‖F i x‖ ≤ ‖c i‖ := fun i ↦
    Filter.Eventually.of_forall fun x ↦ by
      simp only [F, norm_mul]
      calc ‖UnitAddTorus.mFourier (-k) x‖ * (‖c i‖ * ‖UnitAddTorus.mFourier (φ i) x‖)
          ≤ 1 * (‖c i‖ * 1) := by
            gcongr; exacts [norm_mFourier_apply_le_one (-k) x, norm_mFourier_apply_le_one (φ i) x]
        _ = ‖c i‖ := by ring
  have hdom := hasSum_integral_of_dominated_convergence (fun i _ ↦ ‖c i‖) hF_meas h_bound
    (Filter.Eventually.of_forall fun _ ↦ hc) (integrable_const _)
    (Filter.Eventually.of_forall fun x ↦ (hg x).mul_left (UnitAddTorus.mFourier (-k) x))
  have hdom' : HasSum (fun i ↦ ∫ x, F i x ∂(torusVolume m)) (UnitAddTorus.mFourierCoeff g k) := by
    simpa only [UnitAddTorus.mFourierCoeff, smul_eq_mul] using hdom
  refine hdom'.congr_fun fun i ↦ ?_
  rw [show F i = fun x ↦ c i * (conj (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier (φ i) x)
      from funext fun x ↦ by simp only [F, UnitAddTorus.mFourier_neg]; ring,
    integral_const_mul, integral_conj_mFourier_mul_mFourier k (φ i)]
  by_cases hki : k = φ i <;> simp [hki]

/-- **Equation (132)**: Series expansion of the projected Fourier coefficient
`\hat f_{\{1,\dots,t\}, \bm k}(\bm\xi)` in `\exp(2\pi i \langle \bm l, \bm\xi \rangle)`. -/
theorem hasSum_projFourierCoeff {d t : ℕ} (ht : t ≤ d) {f : UnitAddTorus (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    (k : Fin t → ℤ) (ξ : UnitAddTorus (Fin (d - t))) :
    HasSum (fun l : Fin (d - t) → ℤ ↦
      UnitAddTorus.mFourierCoeff f (splitFreq ht k l) * UnitAddTorus.mFourier l ξ)
      (projFourierCoeff ht f k ξ) := by
  let φ : (Fin d → ℤ) → Fin t → ℤ := fun m j ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
  let ψ : (Fin d → ℤ) → Fin (d - t) → ℤ := fun m j ↦ m ⟨t + j.1, by omega⟩
  let c : (Fin d → ℤ) → ℂ := fun m ↦ UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier (ψ m) ξ
  have hc : Summable (fun m ↦ ‖c m‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m : Fin d → ℤ ↦ by
      simpa only [c, norm_mul] using
        mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one _ _)) hf_sum.norm
  have hg : ∀ x : UnitAddTorus (Fin t),
      HasSum (fun m ↦ c m * UnitAddTorus.mFourier (φ m) x) (f (splitTorus ht x ξ)) := fun x ↦ by
    have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
      (f := ⟨f, hf_cont⟩) hf_sum (splitTorus ht x ξ)
    simp only [ContinuousMap.coe_mk, smul_eq_mul] at hs
    refine hs.congr_fun fun m ↦ Eq.symm (by
      calc UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier m (splitTorus ht x ξ)
          = UnitAddTorus.mFourierCoeff f m *
              UnitAddTorus.mFourier (splitFreq ht (φ m) (ψ m)) (splitTorus ht x ξ) := by
            rw [splitFreq_decompose ht m]
        _ = c m * UnitAddTorus.mFourier (φ m) x := by
            rw [mFourier_splitFreq_splitTorus]; dsimp only [c]; ring)
  have hset : ({m : Fin d → ℤ | k = φ m} : Set (Fin d → ℤ)) = Set.range (splitFreq ht k) := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun heq ↦ ⟨ψ m, by rw [heq]; exact splitFreq_decompose ht m⟩,
      by rintro ⟨l, rfl⟩; ext j; exact (splitFreq_left ht k l j).symm⟩
  have hinj := ((splitFreq_injective ht k).hasSum_iff
    (fun m hm ↦ Set.indicator_of_notMem hm c)).mpr (hset ▸ hasSum_mFourierCoeff_of_hasSum hc hg k)
  rw [projFourierCoeff_def]; refine hinj.congr_fun fun l ↦ ?_
  have hψ : ψ (splitFreq ht k l) = l := by ext j; exact splitFreq_right ht k l j
  simp only [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self l) c, c, hψ]

/-- Continuity of the projected Fourier coefficient `projFourierCoeff ht f k` on
`\mathbb{T}^{d-t}`. -/
theorem continuous_projFourierCoeff {d t : ℕ} (ht : t ≤ d) {f : UnitAddTorus (Fin d) → ℂ}
    (hf_cont : Continuous f) (k : Fin t → ℤ) : Continuous (projFourierCoeff ht f k) := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf_cont.continuousOn
  rw [show projFourierCoeff ht f k = fun ξ ↦
      ∫ x : UnitAddTorus (Fin t), UnitAddTorus.mFourier (-k) x • f (splitTorus ht x ξ)
        ∂(torusVolume t) from funext fun ξ ↦ projFourierCoeff_def ht f k ξ]
  refine continuous_of_dominated (μ := torusVolume t) (bound := fun _ ↦ max C 0)
    (fun ξ ↦ ((UnitAddTorus.mFourier (-k)).continuous.smul
      (hf_cont.comp (continuous_splitTorus_left ht ξ))).aestronglyMeasurable)
    (fun ξ ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [smul_eq_mul, norm_mul]
      exact (mul_le_mul (norm_mFourier_apply_le_one (-k) x) (hC _ (Set.mem_univ _))
        (norm_nonneg _) zero_le_one).trans (by simp))
    (integrable_const _)
    (Filter.Eventually.of_forall fun x ↦ (continuous_const (y := UnitAddTorus.mFourier (-k) x)).smul
      (hf_cont.comp ((continuous_splitTorus_prod ht).comp
        ((continuous_const (y := x)).prodMk continuous_id))))

/-- Parseval identity for projected Fourier coefficients:
`l2NormSq (projFourierCoeff ht f k) = ∑' l, ‖mFourierCoeff f (splitFreq ht k l)‖ ^ 2`. -/
theorem l2NormSq_projFourierCoeff {d t : ℕ} (ht : t ≤ d) {f : UnitAddTorus (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    (k : Fin t → ℤ) :
    l2NormSq (projFourierCoeff ht f k) =
      ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ ^ 2 := by
  let g : C(UnitAddTorus (Fin (d - t)), ℂ) :=
    ⟨projFourierCoeff ht f k, continuous_projFourierCoeff ht hf_cont k⟩
  have hcoeff : ∀ l : Fin (d - t) → ℤ,
      UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 (torusVolume (d - t)) ℂ g) l =
        UnitAddTorus.mFourierCoeff f (splitFreq ht k l) := fun l ↦ by
    rw [UnitAddTorus.mFourierCoeff_toLp]
    change UnitAddTorus.mFourierCoeff (projFourierCoeff ht f k) l = _
    exact ((hasSum_mFourierCoeff_of_hasSum (φ := id)
      (hf_sum.norm.comp_injective (splitFreq_injective ht k))
      (fun ξ ↦ hasSum_projFourierCoeff ht hf_cont hf_sum k ξ) l).congr_fun fun l' ↦ by
        by_cases hll : l' = l <;> simp [hll]).unique
      (hasSum_ite_eq l (UnitAddTorus.mFourierCoeff f (splitFreq ht k l)))
  have hparseval := (UnitAddTorus.hasSum_sq_mFourierCoeff
    (ContinuousMap.toLp 2 (torusVolume (d - t)) ℂ g)).congr_fun fun l ↦ by rw [hcoeff]
  have hL2 : (∫ ξ : UnitAddTorus (Fin (d - t)),
      ‖(ContinuousMap.toLp 2 (torusVolume (d - t)) ℂ g) ξ‖ ^ 2 ∂(torusVolume (d - t))) =
      l2NormSq (projFourierCoeff ht f k) := by
    rw [l2NormSq_def]; refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞))
      (torusVolume (d - t)) g] with ξ hξ; rw [hξ]; rfl
  exact (hparseval.tsum_eq.trans hL2).symm

/-- Continuity of the cylinder projection `projCylinder ht I_t f` on `\mathbb{T}^d`. -/
theorem continuous_projCylinder {d t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) :
    Continuous (projCylinder ht I_t f) := by
  rw [show projCylinder ht I_t f = fun y ↦
      ∑ k ∈ I_t, projFourierCoeff ht f k (fun j : Fin (d - t) ↦ y ⟨t + j.1, by omega⟩) *
        UnitAddTorus.mFourier k (fun j : Fin t ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)
    from funext fun y ↦ projCylinder_apply ht I_t f y]
  refine continuous_finsetSum I_t fun k _ ↦ Continuous.mul
    ((continuous_projFourierCoeff ht hf_cont k).comp
      (continuous_pi fun j ↦ continuous_apply (ι := Fin d) ⟨t + j.1, by omega⟩))
    ((UnitAddTorus.mFourier k).continuous.comp
      (continuous_pi fun j ↦ continuous_apply (ι := Fin d) ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩))

private lemma sum_indicator_range_splitFreq {d t : ℕ} (ht : t ≤ d) {α : Type*} [AddCommMonoid α]
    (J : Finset (Fin t → ℤ)) (a : (Fin d → ℤ) → α) (m : Fin d → ℤ) :
    (∑ k ∈ J, (Set.range (splitFreq ht k)).indicator a m) =
      ({m : Fin d → ℤ | (fun j : Fin t ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) ∈ J} :
        Set (Fin d → ℤ)).indicator a m := by
  classical
  let φ : (Fin d → ℤ) → Fin t → ℤ := fun m j ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
  have hmem : ∀ k : Fin t → ℤ,
      (Set.range (splitFreq ht k)).indicator a m = if k = φ m then a m else 0 := fun k ↦ by
    have hiff : m ∈ Set.range (splitFreq ht k) ↔ φ m = k :=
      ⟨by rintro ⟨l, rfl⟩; ext j; exact splitFreq_left ht k l j,
       fun h ↦ ⟨fun j ↦ m ⟨t + j.1, by omega⟩, by rw [← h]; exact splitFreq_decompose ht m⟩⟩
    by_cases hk : m ∈ Set.range (splitFreq ht k)
    · rw [Set.indicator_of_mem hk]
      exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mp hk).symm)).symm
    · rw [Set.indicator_of_notMem hk]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hk (hiff.mpr h.symm))).symm
  simp_rw [hmem, Finset.sum_ite_eq', Set.indicator_apply, Set.mem_ofPred_eq]; rfl

/-- Supremum-norm tail bound for the cylinder projection `projCylinder ht J f` when
`projFreqSet ht I_δ ⊆ J`. -/
theorem supNorm_sub_projCylinder_le_tsum_tail {d t : ℕ} (ht : t ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {I_δ : Finset (Fin d → ℤ)} {J : Finset (Fin t → ℤ)} (hsub : projFreqSet ht I_δ ⊆ J) :
    supNorm (fun y ↦ f y - projCylinder ht J f y) ≤
      ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖ := by
  classical
  refine supNorm_le fun y ↦ ?_
  let φ : (Fin d → ℤ) → Fin t → ℤ := fun m j ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
  let a : (Fin d → ℤ) → ℂ := fun m ↦ UnitAddTorus.mFourierCoeff f m * UnitAddTorus.mFourier m y
  have ha_sum : HasSum a (f y) := by
    simpa only [ContinuousMap.coe_mk, smul_eq_mul] using
      UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨f, hf_cont⟩) hf_sum y
  have hcyl_sum : HasSum (({m : Fin d → ℤ | φ m ∈ J} : Set (Fin d → ℤ)).indicator a)
      (projCylinder ht J f y) := by
    rw [projCylinder_apply]
    have hterm : ∀ k ∈ J, HasSum ((Set.range (splitFreq ht k)).indicator a)
        (projFourierCoeff ht f k (fun j ↦ y ⟨t + j.1, by omega⟩) *
          UnitAddTorus.mFourier k (fun j ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)) := fun k _ ↦ by
      have hk := (hasSum_projFourierCoeff ht hf_cont hf_sum k
        (fun j ↦ y ⟨t + j.1, by omega⟩)).mul_right
        (UnitAddTorus.mFourier k (fun j ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩))
      refine ((splitFreq_injective ht k).hasSum_iff
        (fun m hm ↦ Set.indicator_of_notMem hm a)).mp (hk.congr_fun fun l ↦ ?_)
      simp only [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self l) a, a]
      have hmF : UnitAddTorus.mFourier (splitFreq ht k l) y =
          UnitAddTorus.mFourier k (fun j ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) *
            UnitAddTorus.mFourier l (fun j ↦ y ⟨t + j.1, by omega⟩) := by
        conv_lhs => rw [← splitTorus_decompose ht y]
        exact mFourier_splitFreq_splitTorus ht k l _ _
      rw [hmF]; ring
    exact (hasSum_sum hterm).congr_fun fun m ↦ (sum_indicator_range_splitFreq ht J a m).symm
  let b : (Fin d → ℤ) → ℂ := fun m ↦ if φ m ∉ J then a m else 0
  have hb_sum : HasSum b (f y - projCylinder ht J f y) :=
    (ha_sum.sub hcyl_sum).congr_fun fun m ↦ by by_cases h : φ m ∈ J <;> simp [b, h]
  have hb_norm_le : ∀ m, ‖b m‖ ≤ ‖UnitAddTorus.mFourierCoeff f m‖ := fun m ↦ by
    by_cases h : φ m ∉ J
    · rw [show b m = a m from ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]
      dsimp only [a]; rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one m y)
    · rw [show b m = 0 from ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), norm_zero]
      exact norm_nonneg _
  have hb_norm_sum : Summable (fun m ↦ ‖b m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb_norm_le hf_sum.norm
  calc ‖f y - projCylinder ht J f y‖ = ‖∑' m, b m‖ := by rw [hb_sum.tsum_eq]
    _ ≤ ∑' m, ‖b m‖ := norm_tsum_le_tsum_norm hb_norm_sum
    _ ≤ ∑' m, ({m : Fin d → ℤ | m ∉ I_δ}.indicator
          fun m ↦ ‖UnitAddTorus.mFourierCoeff f m‖) m := by
        refine hb_norm_sum.tsum_le_tsum (fun m ↦ ?_)
          (summable_subtype_iff_indicator.mp (hf_sum.norm.subtype _))
        by_cases hm : m ∈ I_δ
        · have hmJ : φ m ∈ J := hsub ((mem_projFreqSet_iff ht (k := φ m)).mpr ⟨m, hm, rfl⟩)
          rw [show b m = 0 from ite_eq_right_iff.mpr fun h ↦ False.elim (h hmJ), norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) m
        · rw [Set.indicator_of_mem hm]; exact hb_norm_le m
    _ = ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖ :=
        (tsum_subtype {m : Fin d → ℤ | m ∉ I_δ} fun m ↦ ‖UnitAddTorus.mFourierCoeff f m‖).symm

private lemma integral_splitTorus {d t : ℕ} (ht : t ≤ d) (g : UnitAddTorus (Fin d) → ℝ) :
    ∫ p : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)),
      g (splitTorus ht p.1 p.2) ∂((torusVolume t).prod (torusVolume (d - t))) =
      ∫ y : UnitAddTorus (Fin d), g y ∂(torusVolume d) := by
  let s : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ j.1 < t)
  let t' : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ ¬ (j.1 < t))
  have hdisj : Disjoint s t' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hst : s ∪ t' = Finset.univ := by
    ext j; simp only [s, t', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact em _
  let e₁ : Fin t ≃ s :=
    ⟨fun i ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩,
      fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩, fun _ ↦ rfl, fun _ ↦ by ext; rfl⟩
  let e₂ : Fin (d - t) ≃ t' :=
    ⟨fun j ↦ ⟨⟨t + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Nat.le_add_right t j.1)⟩⟩,
      fun j ↦ ⟨j.1.1 - t, Nat.sub_lt_sub_right (not_lt.mp (Finset.mem_filter.mp j.2).2) j.1.2⟩,
      fun _ ↦ by ext; dsimp; omega,
      fun j ↦ by ext; dsimp; have h := not_lt.mp (Finset.mem_filter.mp j.2).2; omega⟩
  let e₃ : Fin d ≃ (s ∪ t' : Finset (Fin d)) :=
    ⟨fun j ↦ ⟨j, by rw [hst]; exact Finset.mem_univ j⟩, fun j ↦ j.1,
      fun _ ↦ rfl, fun _ ↦ by ext; rfl⟩
  let Φ₁ := MeasurableEquiv.piCongrLeft (fun _ : s ↦ UnitAddCircle) e₁
  let Φ₂ := MeasurableEquiv.piCongrLeft (fun _ : t' ↦ UnitAddCircle) e₂
  let ΦU := MeasurableEquiv.piFinsetUnion (fun _ : Fin d ↦ UnitAddCircle) hdisj
  let Φ₃ := MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ UnitAddCircle) e₃.symm
  let Φ := (Φ₁.prodCongr Φ₂).trans (ΦU.trans Φ₃)
  have hmp : MeasurePreserving Φ ((torusVolume t).prod (torusVolume (d - t))) (torusVolume d) :=
    (measurePreserving_piCongrLeft (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) e₃.symm).comp
      ((measurePreserving_piFinsetUnion hdisj
        (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))).comp
        ((measurePreserving_piCongrLeft (fun _ : s ↦ (volume : Measure UnitAddCircle)) e₁).prod
          (measurePreserving_piCongrLeft (fun _ : t' ↦ (volume : Measure UnitAddCircle)) e₂)))
  have hΦ : ∀ p, Φ p = splitTorus ht p.1 p.2 := fun p ↦ by
    ext j
    have h3 : Φ p j = (ΦU (Φ₁ p.1, Φ₂ p.2)) (e₃ j) := by
      simp [Φ, Φ₃, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; rfl
    rw [h3, splitTorus_def]; dsimp only
    split_ifs with hj
    · have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      change (Equiv.piFinsetUnion (fun _ : Fin d ↦ UnitAddCircle) hdisj
        (Φ₁ p.1, Φ₂ p.2)) ⟨j, _⟩ = p.1 ⟨j.1, hj⟩
      rw [Equiv.piFinsetUnion_left (fun _ : Fin d ↦ UnitAddCircle) hdisj hmem]
      simp [Φ₁, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; rfl
    · have hmem : j ∈ t' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      change (Equiv.piFinsetUnion (fun _ : Fin d ↦ UnitAddCircle) hdisj
        (Φ₁ p.1, Φ₂ p.2)) ⟨j, _⟩ = p.2 ⟨j.1 - t, Nat.sub_lt_sub_right (not_lt.mp hj) j.2⟩
      rw [Equiv.piFinsetUnion_right (fun _ : Fin d ↦ UnitAddCircle) hdisj hmem]
      simp [Φ₂, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; rfl
  simpa only [hΦ] using hmp.integral_comp' g

private lemma summable_norm_sq_mFourierCoeff {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) :
    Summable (fun m : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2) :=
  ((UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 (torusVolume d) ℂ f)).congr_fun
    fun m ↦ by rw [UnitAddTorus.mFourierCoeff_toLp]).summable

/-- Fubini-Parseval slice-tail energy bound: integrating the slice-$L^2$ tail error over
`\xi \in \mathbb{T}^{d-t}` is bounded by the global $L^2(\mathbb{T}^d)$ tail error when
`projFreqSet ht I_δ ⊆ I_t`. -/
theorem l2NormSq_slice_tail_le_global {d t : ℕ} (ht : t ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {I_δ : Finset (Fin d → ℤ)} {I_t : Finset (Fin t → ℤ)} (hsub : projFreqSet ht I_δ ⊆ I_t) :
    ∫ ξ : UnitAddTorus (Fin (d - t)),
      l2NormSq (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x) ∂(torusVolume (d - t)) ≤
      l2NormSq (fun x ↦ f x - fourierProj I_δ f x) := by
  classical
  have hslice_eq : ∀ ξ : UnitAddTorus (Fin (d - t)),
      l2NormSq (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x) =
      l2NormSq (fun x ↦ f (splitTorus ht x ξ)) -
        ∑ k ∈ I_t, ‖projFourierCoeff ht f k ξ‖ ^ 2 := fun ξ ↦ by
    have hmem : MemLp (fun x ↦ f (splitTorus ht x ξ)) 2 (torusVolume t) :=
      (hf_cont.comp (continuous_splitTorus_left ht ξ)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [l2NormSq_sub_fourierProj hmem I_t]; simp_rw [projFourierCoeff_def ht f _ ξ]
  simp_rw [hslice_eq]
  have hprod_int : Integrable (fun p : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)) ↦
      ‖f (splitTorus ht p.1 p.2)‖ ^ 2) ((torusVolume t).prod (torusVolume (d - t))) :=
    ((hf_cont.comp (continuous_splitTorus_prod ht)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_full : Integrable (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2NormSq (fun x ↦ f (splitTorus ht x ξ))) (torusVolume (d - t)) := by
    simp_rw [l2NormSq_def]; exact hprod_int.integral_prod_right
  have hint_k : ∀ k ∈ I_t, Integrable (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      ‖projFourierCoeff ht f k ξ‖ ^ 2) (torusVolume (d - t)) := fun k _ ↦
    ((continuous_projFourierCoeff ht hf_cont k).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint_full (integrable_finsetSum I_t hint_k)]
  have hfull_eq : (∫ ξ : UnitAddTorus (Fin (d - t)),
      l2NormSq (fun x ↦ f (splitTorus ht x ξ)) ∂(torusVolume (d - t))) = l2NormSq f := by
    simp_rw [l2NormSq_def]
    rw [← integral_prod_symm _ hprod_int, integral_splitTorus ht fun y ↦ ‖f y‖ ^ 2]
  have hproj_eq : (∫ ξ : UnitAddTorus (Fin (d - t)),
      ∑ k ∈ I_t, ‖projFourierCoeff ht f k ξ‖ ^ 2 ∂(torusVolume (d - t))) =
      ∑ k ∈ I_t, ∑' l : Fin (d - t) → ℤ,
        ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ ^ 2 := by
    rw [integral_finsetSum I_t (f := fun k ξ ↦ ‖projFourierCoeff ht f k ξ‖ ^ 2) hint_k]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← l2NormSq_def, l2NormSq_projFourierCoeff ht hf_cont hf_sum k]
  rw [hfull_eq, hproj_eq, l2NormSq_sub_fourierProj
    (hf_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) I_δ]
  let g : (Fin d → ℤ) → ℝ := fun m ↦ ‖UnitAddTorus.mFourierCoeff f m‖ ^ 2
  have hg_sum : Summable g := summable_norm_sq_mFourierCoeff ⟨f, hf_cont⟩
  let φ : (Fin d → ℤ) → Fin t → ℤ := fun m j ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩
  have hterm_eq : ∀ k : Fin t → ℤ, (∑' l : Fin (d - t) → ℤ, g (splitFreq ht k l)) =
      ∑' m : Fin d → ℤ, (Set.range (splitFreq ht k)).indicator g m := fun k ↦ by
    have h1 := ((splitFreq_injective ht k).hasSum_iff
      (fun m hm ↦ Set.indicator_of_notMem hm g)).mpr
      (hg_sum.indicator (Set.range (splitFreq ht k))).hasSum
    simpa only [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self _)] using h1.tsum_eq
  have hsum_It : (∑ k ∈ I_t, ∑' l : Fin (d - t) → ℤ, g (splitFreq ht k l)) =
      ∑' m : Fin d → ℤ, ({m : Fin d → ℤ | φ m ∈ I_t} : Set (Fin d → ℤ)).indicator g m := by
    simp_rw [hterm_eq]; rw [← (Summable.tsum_finsetSum fun k _ ↦ hg_sum.indicator _)]
    exact tsum_congr fun m ↦ sum_indicator_range_splitFreq ht I_t g m
  have hle_sum : ∑ m ∈ I_δ, g m ≤ ∑ k ∈ I_t, ∑' l : Fin (d - t) → ℤ, g (splitFreq ht k l) := by
    rw [hsum_It]
    have hsub_eq : ∑ m ∈ I_δ, g m = ∑ m ∈ I_δ,
        ({m : Fin d → ℤ | φ m ∈ I_t} : Set (Fin d → ℤ)).indicator g m :=
      Finset.sum_congr rfl fun m hm ↦
        (Set.indicator_of_mem (s := ({m : Fin d → ℤ | φ m ∈ I_t} : Set (Fin d → ℤ)))
          (show φ m ∈ I_t from hsub ((mem_projFreqSet_iff ht (k := φ m)).mpr ⟨m, hm, rfl⟩)) g).symm
    rw [hsub_eq]; exact (hg_sum.indicator _).sum_le_tsum I_δ
      fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  linarith

end SecondMomentAndProjectedFourier

section ExactProjectedDetection

private lemma norm_projFourierCoeff_le {d t : ℕ} (ht : t ≤ d) {f : UnitAddTorus (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    (k : Fin t → ℤ) (ξ₀ : UnitAddTorus (Fin (d - t))) :
    ‖projFourierCoeff ht f k ξ₀‖ ≤
      ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ := by
  have hsum_n := hf_sum.norm.comp_injective (splitFreq_injective ht k)
  rw [← (hasSum_projFourierCoeff ht hf_cont hf_sum k ξ₀).tsum_eq]
  have htl : ∀ l, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l) *
      UnitAddTorus.mFourier l ξ₀‖ ≤
      ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ := fun l ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_apply_le_one l ξ₀)
  have hsp := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htl hsum_n
  exact (norm_tsum_le_tsum_norm hsp).trans (hsp.tsum_le_tsum htl hsum_n)

private lemma inv_detectProb_le {d t : ℕ} (ht : t ≤ d) {f : UnitAddTorus (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {δ δ' : ℝ} (hδ0 : 0 < δ) (hδ'0 : 0 ≤ δ') (hδ' : δ' ≤ δ / Real.sqrt 2)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    {k : Fin t → ℤ} (hk : k ∈ projFreqSet ht I_δ) :
    let M_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖
    let L2_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ ^ 2
    0 < M_k ∧ δ ^ 2 ≤ L2_k ∧ 0 < L2_k - δ' ^ 2 ∧
      M_k ^ 2 / (L2_k - δ' ^ 2) ≤ 2 * M_k ^ 2 / L2_k ∧
      2 * M_k ^ 2 / L2_k ≤ 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) := by
  dsimp only
  have hsum_n := hf_sum.norm.comp_injective (splitFreq_injective ht k)
  have hsum_sq := (summable_norm_sq_mFourierCoeff ⟨f, hf_cont⟩).comp_injective
    (splitFreq_injective ht k)
  obtain ⟨m₀, hm₀_mem, hm₀_proj⟩ := (mem_projFreqSet_iff ht).mp hk
  let l₀ : Fin (d - t) → ℤ := fun j ↦ m₀ ⟨t + j.1, by omega⟩
  have hδ_le₀ : δ ≤ ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l₀)‖ := by
    rw [← hm₀_proj, splitFreq_decompose ht m₀]; exact (hI_δ m₀).mp hm₀_mem
  have hδ'_sq : δ' ^ 2 ≤ δ ^ 2 / 2 :=
    (pow_le_pow_left₀ hδ'0 hδ' 2).trans_eq (by rw [div_pow, Real.sq_sqrt zero_le_two])
  set M_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖
  set L2_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ ^ 2
  have hM_pos : 0 < M_k :=
    lt_of_lt_of_le hδ0 (hδ_le₀.trans (hsum_n.le_tsum l₀ fun _ _ ↦ norm_nonneg _))
  have hL2_ge : δ ^ 2 ≤ L2_k :=
    (pow_le_pow_left₀ (le_of_lt hδ0) hδ_le₀ 2).trans (hsum_sq.le_tsum l₀ fun _ _ ↦ sq_nonneg _)
  have hL2_pos : 0 < L2_k := lt_of_lt_of_le (sq_pos_of_pos hδ0) hL2_ge
  refine ⟨hM_pos, hL2_ge, by linarith, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (sq_nonneg _) (half_pos hL2_pos) (by linarith)).trans_eq
      (by ring)
  let S_in : Set (Fin (d - t) → ℤ) := {l | splitFreq ht k l ∈ I_δ}
  let F_k := I_δ.preimage (splitFreq ht k) (splitFreq_injective ht k).injOn
  have hFin_eq : (∑' l : S_in, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l.1)‖) =
      ∑ l ∈ F_k, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ := by
    rw [← show (F_k : Set (Fin (d - t) → ℤ)) = S_in by ext l; simp [F_k, S_in]]
    exact Finset.tsum_subtype' F_k fun l ↦ ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖
  have hFin_card : (F_k.card : ℝ) ≤ (I_δ.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (splitFreq ht k)
      (fun l hl ↦ Finset.mem_preimage.mp hl) (splitFreq_injective ht k).injOn
  have hMin_sq : (∑' l : S_in, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l.1)‖) ^ 2 ≤
      (I_δ.card : ℝ) * L2_k := by
    rw [hFin_eq]
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hFin_card
      (hsum_sq.sum_le_tsum F_k fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
  have hMout_le : (∑' l : (S_inᶜ : Set _), ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l.1)‖) ≤
      ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖ :=
    (hsum_n.subtype fun l ↦ l ∈ S_inᶜ).tsum_le_tsum_of_inj (fun l ↦ ⟨splitFreq ht k l.1, l.2⟩)
      (fun a b h ↦ Subtype.ext (splitFreq_injective ht k (congr_arg Subtype.val h)))
      (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hf_sum.norm.subtype fun m ↦ m ∉ I_δ)
  set M_in := ∑' l : S_in, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l.1)‖
  set M_out := ∑' l : (S_inᶜ : Set _), ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l.1)‖
  set T_tail := ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖
  have hM_sq : M_k ^ 2 ≤ 2 * (I_δ.card : ℝ) * L2_k + 2 * T_tail ^ 2 := by
    have hMout_sq : M_out ^ 2 ≤ T_tail ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hMout_le 2
    have hsplit : M_k = M_in + M_out := (hsum_n.tsum_subtype_add_tsum_subtype_compl S_in).symm
    rw [hsplit]; nlinarith [sq_nonneg (M_in - M_out)]
  calc 2 * M_k ^ 2 / L2_k
      ≤ (4 * (I_δ.card : ℝ) * L2_k + 4 * T_tail ^ 2) / L2_k :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hL2_pos)
    _ = 4 * (I_δ.card : ℝ) + 4 * T_tail ^ 2 / L2_k := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hL2_pos)]
    _ ≤ 4 * (I_δ.card : ℝ) + 4 * T_tail ^ 2 / δ ^ 2 := by gcongr
    _ = 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) * T_tail ^ 2) := by ring

private lemma detect_of_single_prob_bound {d t : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} {I_δ : Finset (Fin d → ℤ)} {ε δ τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {r : ℕ} (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ)
    {g : (Fin t → ℤ) → UnitAddTorus (Fin (d - t)) → ℝ}
    (hg_meas : ∀ k ∈ projFreqSet ht I_δ, Measurable (g k))
    (hp : ∀ k ∈ projFreqSet ht I_δ, ∃ p_k : ℝ, 0 < p_k ∧
      1 ≤ 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) * p_k ∧
      p_k ≤ (torusVolume (d - t)).real {ξ₀ | τ ≤ g k ξ₀}) :
    1 - ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r, τ ≤ g k (ξ i ω)} := by
  by_cases hproj_ne : (projFreqSet ht I_δ).Nonempty
  · obtain ⟨k₀, hk₀⟩ := hproj_ne; obtain ⟨m₀, hm₀, _⟩ := (mem_projFreqSet_iff ht).mp hk₀
    have hI_pos : 0 < I_δ.card := Finset.card_pos.mpr ⟨m₀, hm₀⟩
    have hI_real_pos : (0 : ℝ) < (I_δ.card : ℝ) := Nat.cast_pos.mpr hI_pos
    set C_r := 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
      (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2)
    have hCr_pos : 0 < C_r := by positivity
    have hlog_sum_pos : 0 < Real.log (I_δ.card : ℝ) + Real.log (1 / ε) :=
      add_pos_of_nonneg_of_pos (Real.log_nonneg (Nat.one_le_cast.mpr hI_pos))
        (Real.log_pos (one_lt_one_div hε0 hε1))
    have hr_pos : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hCr_pos hlog_sum_pos) hr_bound)
    have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    have hk_miss : ∀ k ∈ projFreqSet ht I_δ,
        μ.real (⋂ i : Fin r, {ω | g k (ξ i ω) < τ}) ≤ ε / (I_δ.card : ℝ) := by
      intro k hk; obtain ⟨p_k, hp_pos, h1_le, hhit_torus⟩ := hp k hk
      let A_k : Set (UnitAddTorus (Fin (d - t))) := {ξ₀ | g k ξ₀ < τ}
      have hA_meas : MeasurableSet A_k := measurableSet_lt (hg_meas k hk) measurable_const
      have hsingle : ∀ i : Fin r, μ.real (ξ i ⁻¹' A_k) ≤ 1 - p_k := fun i ↦ by
        have hmap : μ.real (ξ i ⁻¹' A_k) = (torusVolume (d - t)).real A_k := by
          rw [Measure.real, Measure.real, ← Measure.map_apply (hξ_meas i) hA_meas,
            (hξ_law i).map_eq]
        rw [hmap, show A_k = {ξ₀ | τ ≤ g k ξ₀}ᶜ by ext ξ₀; simp [A_k],
          probReal_compl_eq_one_sub (measurableSet_le measurable_const (hg_meas k hk))]
        linarith
      have hind_prod : μ.real (⋂ i : Fin r, ξ i ⁻¹' A_k) = ∏ i : Fin r, μ.real (ξ i ⁻¹' A_k) := by
        have hμ := (iIndepFun_iff (fun _ ↦ inferInstance) ξ μ).mp hξ_ind Finset.univ
          (f' := fun i ↦ ξ i ⁻¹' A_k) (fun i _ ↦ ⟨A_k, hA_meas, rfl⟩)
        simp only [Finset.mem_univ, Set.iInter_true] at hμ
        rw [Measure.real, hμ, ENNReal.toReal_prod]; rfl
      change μ.real (⋂ i : Fin r, ξ i ⁻¹' A_k) ≤ ε / (I_δ.card : ℝ); rw [hind_prod]
      by_cases hp1 : 1 ≤ p_k
      · have hzero : ∀ i : Fin r, μ.real (ξ i ⁻¹' A_k) = 0 := fun i ↦
          le_antisymm (by linarith [hsingle i]) measureReal_nonneg
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr_pos⟩) (hzero ⟨0, hr_pos⟩)]
        exact div_nonneg (le_of_lt hε0) (Nat.cast_nonneg _)
      · push Not at hp1; have h1p_pos : 0 < 1 - p_k := sub_pos.mpr hp1
        have hprod_le : ∏ i : Fin r, μ.real (ξ i ⁻¹' A_k) ≤ ∏ _i : Fin r, (1 - p_k) := by
          refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hsingle a) ih (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
            (le_of_lt h1p_pos)
        refine hprod_le.trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.log_le_log_iff (pow_pos h1p_pos r) (div_pos hε0 hI_real_pos), Real.log_pow,
          Real.log_div (ne_of_gt hε0) (ne_of_gt hI_real_pos)]
        have hlog1p : Real.log (1 - p_k) ≤ -p_k := by linarith [Real.log_le_sub_one_of_pos h1p_pos]
        have hrp : Real.log (I_δ.card : ℝ) + Real.log (1 / ε) ≤ (r : ℝ) * p_k := by
          calc Real.log (I_δ.card : ℝ) + Real.log (1 / ε)
              ≤ (C_r * p_k) * (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) :=
                le_mul_of_one_le_left (le_of_lt hlog_sum_pos) h1_le
            _ = (C_r * (Real.log (I_δ.card : ℝ) + Real.log (1 / ε))) * p_k := by ring
            _ ≤ (r : ℝ) * p_k := mul_le_mul_of_nonneg_right hr_bound (le_of_lt hp_pos)
        rw [one_div, Real.log_inv] at hrp; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    let G : Set Ω := {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r, τ ≤ g k (ξ i ω)}
    have hG_meas : MeasurableSet G := by
      rw [show G = ⋂ k ∈ projFreqSet ht I_δ, ⋃ i : Fin r, {ω | τ ≤ g k (ξ i ω)} by ext ω; simp [G]]
      exact Finset.measurableSet_biInter _ fun k hk ↦ MeasurableSet.iUnion fun i ↦
        measurableSet_le measurable_const ((hg_meas k hk).comp (hξ_meas i))
    have hcard_proj : ((projFreqSet ht I_δ).card : ℝ) ≤ (I_δ.card : ℝ) := by
      have hsub : projFreqSet ht I_δ ⊆
          I_δ.image fun m j ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩ := fun k hk ↦ by
        obtain ⟨m, hm, rfl⟩ := (mem_projFreqSet_iff ht).mp hk; exact Finset.mem_image_of_mem _ hm
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcompl_le : μ.real Gᶜ ≤ ε := by
      rw [show Gᶜ = ⋃ k ∈ projFreqSet ht I_δ, ⋂ i : Fin r, {ω | g k (ξ i ω) < τ} by
        ext ω; simp [G]]
      calc μ.real (⋃ k ∈ projFreqSet ht I_δ, ⋂ i : Fin r, {ω | g k (ξ i ω) < τ})
          ≤ ∑ k ∈ projFreqSet ht I_δ, μ.real (⋂ i : Fin r, {ω | g k (ξ i ω) < τ}) :=
            (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
              (measure_biUnion_finset_le _ _)).trans_eq
              (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _)
        _ ≤ ∑ _k ∈ projFreqSet ht I_δ, (ε / (I_δ.card : ℝ)) := Finset.sum_le_sum hk_miss
        _ = ((projFreqSet ht I_δ).card : ℝ) * (ε / (I_δ.card : ℝ)) := by simp
        _ ≤ (I_δ.card : ℝ) * (ε / (I_δ.card : ℝ)) := by gcongr
        _ = ε := mul_div_cancel₀ _ (ne_of_gt hI_real_pos)
    rw [probReal_compl_eq_one_sub hG_meas] at hcompl_le; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hproj_ne
    rw [show {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r, τ ≤ g k (ξ i ω)} = Set.univ by
      ext ω; simp [hproj_ne]]; simp [Measure.real]; linarith

/-- **Theorem III.1**: Frequency detection guarantee using exact
projected Fourier coefficients across `r` independent uniform anchors on `\mathbb{T}^{d-t}`. -/
theorem measureReal_projFourierCoeff_detected {d t : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ' : δ' ≤ δ / Real.sqrt 2)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    {r : ℕ} (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ) :
    1 - ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ,
      ∃ i : Fin r, δ' ≤ ‖projFourierCoeff ht f k (ξ i ω)‖} := by
  by_cases hε1 : ε < 1
  · by_cases hδ'0 : 0 ≤ δ'
    · refine detect_of_single_prob_bound ht hε0 hε1 hδ0 hr_bound hξ_meas hξ_ind hξ_law
        (fun k _ ↦ (continuous_projFourierCoeff ht hf_cont k).norm.measurable) fun k hk ↦ ?_
      let M_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖
      let L2_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ ^ 2
      obtain ⟨hM_pos, _, hden_pos, hle1, hle2⟩ :=
        inv_detectProb_le ht hf_cont hf_sum hδ0 hδ'0 hδ' hI_δ hk
      refine ⟨(L2_k - δ' ^ 2) / M_k ^ 2, div_pos hden_pos (sq_pos_of_pos hM_pos), ?_, ?_⟩
      · rw [mul_comm, ← inv_le_iff_one_le_mul₀' (div_pos hden_pos (sq_pos_of_pos hM_pos)), inv_div]
        exact hle1.trans hle2
      · have h := measureReal_norm_ge_of_bdd (ν := torusVolume (d - t))
          (continuous_projFourierCoeff ht hf_cont k).measurable hM_pos
          (norm_projFourierCoeff_le ht hf_cont hf_sum k) (δ' := δ')
        rw [← l2NormSq_def, l2NormSq_projFourierCoeff ht hf_cont hf_sum k] at h; exact h
    · push Not at hδ'0
      have hG : {ω | ∀ k ∈ projFreqSet ht I_δ,
          ∃ i : Fin r, δ' ≤ ‖projFourierCoeff ht f k (ξ i ω)‖} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro k hk
        obtain ⟨m₀, hm₀, _⟩ := (mem_projFreqSet_iff ht).mp hk
        have hI_pos : 0 < I_δ.card := Finset.card_pos.mpr ⟨m₀, hm₀⟩
        have hr_pos : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos (by positivity)
          (add_pos_of_nonneg_of_pos (Real.log_nonneg (Nat.one_le_cast.mpr hI_pos))
            (Real.log_pos (one_lt_one_div hε0 hε1)))) hr_bound)
        exact ⟨⟨0, hr_pos⟩, (le_of_lt hδ'0).trans (norm_nonneg _)⟩
      rw [hG]; simp [Measure.real]; linarith
  · push Not at hε1; exact le_trans (by linarith) measureReal_nonneg

private lemma continuous_sliceTailNorm {d t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) :
    Continuous (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2Norm (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x)) := by
  let H : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)) → ℂ :=
    fun p ↦ f (splitTorus ht p.1 p.2) - projCylinder ht I_t f (splitTorus ht p.1 p.2)
  have hH_cont : Continuous H :=
    (hf_cont.comp (continuous_splitTorus_prod ht)).sub
      ((continuous_projCylinder ht I_t hf_cont).comp (continuous_splitTorus_prod ht))
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hH_cont.continuousOn
  have hrew : (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2NormSq (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x)) =
      fun ξ ↦ ∫ x : UnitAddTorus (Fin t), ‖H (x, ξ)‖ ^ 2 ∂(torusVolume t) := by
    ext ξ; rw [l2NormSq_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [H, projCylinder_splitTorus])
  have hsq_cont : Continuous (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2NormSq (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x)) := by
    rw [hrew]
    refine continuous_of_dominated (μ := torusVolume t) (bound := fun _ ↦ (max C 0) ^ 2)
      (fun ξ ↦ ((hH_cont.comp (continuous_id.prodMk continuous_const)).norm.pow
        2).aestronglyMeasurable)
      (fun ξ ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hC (x, ξ) (Set.mem_univ _)).trans (le_max_left C 0)) 2)
      (integrable_const _)
      (Filter.Eventually.of_forall fun x ↦
        (hH_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).norm.pow 2)
  simpa only [l2Norm_def] using hsq_cont.sqrt

private lemma cauchy_schwarz_continuous_nonneg {m : ℕ}
    {w v : UnitAddTorus (Fin m) → ℝ} (hw : Continuous w) (hv : Continuous v) :
    ∫ ξ, w ξ * v ξ ∂(torusVolume m) ≤
      Real.sqrt (∫ ξ, w ξ ^ 2 ∂(torusVolume m)) * Real.sqrt (∫ ξ, v ξ ^ 2 ∂(torusVolume m)) := by
  let ν := torusVolume m
  set A := ∫ ξ, w ξ ^ 2 ∂ν; set B := ∫ ξ, v ξ ^ 2 ∂ν; set C := ∫ ξ, w ξ * v ξ ∂ν
  have hA0 : 0 ≤ A := integral_nonneg fun ξ ↦ sq_nonneg (w ξ)
  have hB0 : 0 ≤ B := integral_nonneg fun ξ ↦ sq_nonneg (v ξ)
  have hintA : Integrable (fun ξ ↦ w ξ ^ 2) ν :=
    (hw.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintB : Integrable (fun ξ ↦ v ξ ^ 2) ν :=
    (hv.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintC : Integrable (fun ξ ↦ w ξ * v ξ) ν :=
    (hw.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have h0 : 0 ≤ ∫ ξ, (t * w ξ - v ξ) ^ 2 ∂ν := integral_nonneg fun ξ ↦ sq_nonneg _
    rw [show (fun ξ ↦ (t * w ξ - v ξ) ^ 2) = fun ξ ↦
        (t ^ 2 * w ξ ^ 2 - 2 * t * (w ξ * v ξ)) + v ξ ^ 2 by ext ξ; ring,
      integral_add (f := fun ξ ↦ t ^ 2 * w ξ ^ 2 - 2 * t * (w ξ * v ξ))
        (hintA.const_mul (t ^ 2) |>.sub (hintC.const_mul (2 * t))) hintB,
      integral_sub (f := fun ξ ↦ t ^ 2 * w ξ ^ 2) (g := fun ξ ↦ 2 * t * (w ξ * v ξ))
        (hintA.const_mul (t ^ 2)) (hintC.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hCsq : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · by_cases hC : C = 0
      · rw [hC, hA]; norm_num
      · have hq := hquad ((B + 1) / C); rw [hA, mul_zero, zero_sub] at hq
        rw [show 2 * ((B + 1) / C) * C = 2 * (B + 1) by rw [mul_assoc, div_mul_cancel₀ _ hC]] at hq
        linarith
    · have hq := hquad (C / A)
      rw [show (C / A) ^ 2 * A = C ^ 2 / A by field_simp,
        show 2 * (C / A) * C = 2 * (C ^ 2 / A) by ring] at hq
      exact (div_mul_cancel₀ (C ^ 2) hA).symm.trans_le
        ((mul_le_mul_of_nonneg_right (show C ^ 2 / A ≤ B by linarith) hA0).trans_eq (mul_comm B A))
  exact (Real.le_sqrt_of_sq_le hCsq).trans_eq (Real.sqrt_mul hA0 B)

/-- **Minkowski + Lemma A.1 projected detection guarantee**: detects every projected frequency
`k ∈ projFreqSet ht I_δ` under slice-tail subtraction with threshold
`τ ≤ δ / √2 - c * ‖f - P_{I_δ} f‖_{L^2(𝕋^d)}`. -/
theorem measureReal_projFourierCoeff_sub_slice_detected {d t : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ c τ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hc : 0 ≤ c) (hτ0 : 0 ≤ τ)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    (hτ : τ ≤ δ / Real.sqrt 2 - c * l2Norm (fun x ↦ f x - fourierProj I_δ f x))
    {I_t : Finset (Fin t → ℤ)} (hsub_proj : projFreqSet ht I_δ ⊆ I_t)
    {r : ℕ} (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ) :
    1 - ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r,
      τ ≤ ‖projFourierCoeff ht f k (ξ i ω)‖ -
        c * l2Norm (fun x ↦ f (splitTorus ht x (ξ i ω)) -
          fourierProj I_t (fun x' ↦ f (splitTorus ht x' (ξ i ω))) x)} := by
  by_cases hε1 : ε < 1
  · have hv_cont_base := continuous_sliceTailNorm ht I_t hf_cont
    refine detect_of_single_prob_bound ht hε0 hε1 hδ0 hr_bound hξ_meas hξ_ind hξ_law
      (fun k _ ↦ ((continuous_projFourierCoeff ht hf_cont k).norm.sub
        (continuous_const.mul hv_cont_base)).measurable) fun k hk ↦ ?_
    let M_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖
    let L2_k := ∑' l : Fin (d - t) → ℤ, ‖UnitAddTorus.mFourierCoeff f (splitFreq ht k l)‖ ^ 2
    obtain ⟨hM_pos, hδ_L2, _, _, hle2⟩ := inv_detectProb_le ht hf_cont hf_sum hδ0 le_rfl
      (div_nonneg (le_of_lt hδ0) (Real.sqrt_nonneg _)) hI_δ hk
    have hL2_pos : 0 < L2_k := lt_of_lt_of_le (sq_pos_of_pos hδ0) hδ_L2
    let p_k := L2_k / (2 * M_k ^ 2)
    have hp_pos : 0 < p_k := div_pos hL2_pos (mul_pos zero_lt_two (sq_pos_of_pos hM_pos))
    refine ⟨p_k, hp_pos, ?_, ?_⟩
    · rw [mul_comm, ← inv_le_iff_one_le_mul₀' hp_pos, inv_div]; exact hle2
    let u : UnitAddTorus (Fin (d - t)) → ℝ := fun ξ₀ ↦ ‖projFourierCoeff ht f k ξ₀‖
    let v : UnitAddTorus (Fin (d - t)) → ℝ := fun ξ₀ ↦
      c * l2Norm (fun x ↦ f (splitTorus ht x ξ₀) -
        fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ₀)) x)
    have hu_cont : Continuous u := (continuous_projFourierCoeff ht hf_cont k).norm
    have hv_cont : Continuous v := continuous_const.mul hv_cont_base
    have hv0 : ∀ ξ₀, 0 ≤ v ξ₀ := fun ξ₀ ↦ mul_nonneg hc (l2Norm_nonneg _)
    let ν := torusVolume (d - t)
    set A : Set (UnitAddTorus (Fin (d - t))) := {ξ₀ | τ ≤ u ξ₀ - v ξ₀}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const (hu_cont.sub hv_cont).measurable
    have hint_u2 : Integrable (fun ξ₀ ↦ u ξ₀ ^ 2) ν :=
      (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_v : Integrable v ν :=
      hv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_v2 : Integrable (fun ξ₀ ↦ v ξ₀ ^ 2) ν :=
      (hv_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_c : Integrable (fun _ : UnitAddTorus (Fin (d - t)) ↦ τ ^ 2) ν :=
      integrable_const _
    set B := ∫ ξ₀, v ξ₀ ^ 2 ∂ν
    have hB0 : 0 ≤ B := integral_nonneg fun ξ₀ ↦ sq_nonneg _
    have hcompl_le : ∫ ξ₀ in Aᶜ, u ξ₀ ^ 2 ∂ν ≤ (τ + Real.sqrt B) ^ 2 := by
      have hpt : ∀ ξ₀ ∈ Aᶜ, u ξ₀ ^ 2 ≤ (τ ^ 2 + 2 * τ * v ξ₀) + v ξ₀ ^ 2 := fun ξ₀ hξ₀ ↦ by
        have hlt : u ξ₀ < τ + v ξ₀ := by
          have hnot : ¬ (τ ≤ u ξ₀ - v ξ₀) := hξ₀
          linarith
        have hu0 : 0 ≤ u ξ₀ := norm_nonneg _
        have hv_nonneg : 0 ≤ v ξ₀ := hv0 ξ₀
        nlinarith
      have hint_rhs : Integrable (fun ξ₀ ↦ (τ ^ 2 + 2 * τ * v ξ₀) + v ξ₀ ^ 2) ν :=
        (hint_c.add (hint_v.const_mul (2 * τ))).add hint_v2
      have hmono := setIntegral_mono_on hint_u2.integrableOn hint_rhs.integrableOn hA_meas.compl hpt
      have hsplit : ∫ ξ₀ in Aᶜ, (τ ^ 2 + 2 * τ * v ξ₀) + v ξ₀ ^ 2 ∂ν =
          (∫ _ in Aᶜ, τ ^ 2 ∂ν) + 2 * τ * (∫ ξ₀ in Aᶜ, v ξ₀ ∂ν) +
            ∫ ξ₀ in Aᶜ, v ξ₀ ^ 2 ∂ν := by
        have hint_12 : IntegrableOn (fun ξ₀ ↦ τ ^ 2 + 2 * τ * v ξ₀) Aᶜ ν :=
          hint_c.integrableOn.add (hint_v.const_mul (2 * τ)).integrableOn
        rw [integral_add (f := fun ξ₀ ↦ τ ^ 2 + 2 * τ * v ξ₀) (g := fun ξ₀ ↦ v ξ₀ ^ 2)
            hint_12 hint_v2.integrableOn,
          integral_add (f := fun _ ↦ τ ^ 2) (g := fun ξ₀ ↦ 2 * τ * v ξ₀)
            hint_c.integrableOn (hint_v.const_mul (2 * τ)).integrableOn,
          integral_const_mul]
      have hc_le : ∫ _ in Aᶜ, τ ^ 2 ∂ν ≤ τ ^ 2 := by
        have hprob : ν.real Aᶜ ≤ 1 := by
          rw [probReal_compl_eq_one_sub hA_meas]; linarith [measureReal_nonneg (μ := ν) (s := A)]
        simpa [Measure.real, smul_eq_mul] using mul_le_mul_of_nonneg_right hprob (sq_nonneg τ)
      have hv_le : ∫ ξ₀ in Aᶜ, v ξ₀ ∂ν ≤ Real.sqrt B := by
        have h1 : ∫ ξ₀ in Aᶜ, v ξ₀ ∂ν ≤ ∫ ξ₀, v ξ₀ ∂ν :=
          setIntegral_le_integral hint_v (Filter.Eventually.of_forall hv0)
        have hcs := cauchy_schwarz_continuous_nonneg (m := d - t)
          (w := fun _ ↦ (1 : ℝ)) continuous_const hv_cont
        have hone : ∫ _ : UnitAddTorus (Fin (d - t)), (1 : ℝ) ^ 2 ∂(torusVolume (d - t)) = 1 := by
          simp
        simp only [one_mul, hone, Real.sqrt_one] at hcs
        exact h1.trans hcs
      have hv2_le : ∫ ξ₀ in Aᶜ, v ξ₀ ^ 2 ∂ν ≤ B :=
        setIntegral_le_integral hint_v2 (Filter.Eventually.of_forall fun ξ₀ ↦ sq_nonneg (v ξ₀))
      have h2τ_le : 2 * τ * (∫ ξ₀ in Aᶜ, v ξ₀ ∂ν) ≤ 2 * τ * Real.sqrt B :=
        mul_le_mul_of_nonneg_left hv_le (by linarith)
      rw [add_sq, Real.sq_sqrt hB0]
      linarith
    set x := c * l2Norm (fun x ↦ f x - fourierProj I_δ f x)
    have hx0 : 0 ≤ x := mul_nonneg hc (l2Norm_nonneg _)
    have hB_le : B ≤ x ^ 2 := by
      have hrew : (fun ξ₀ ↦ v ξ₀ ^ 2) = fun ξ₀ ↦ c ^ 2 *
          l2NormSq (fun x ↦ f (splitTorus ht x ξ₀) -
            fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ₀)) x) := by
        ext ξ₀; dsimp only [v]; rw [mul_pow, l2Norm_sq]
      calc B = c ^ 2 * ∫ ξ₀, l2NormSq (fun x ↦ f (splitTorus ht x ξ₀) -
            fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ₀)) x) ∂ν := by
            rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall
              fun ξ₀ ↦ congr_fun hrew ξ₀)
        _ ≤ c ^ 2 * l2NormSq (fun x ↦ f x - fourierProj I_δ f x) := mul_le_mul_of_nonneg_left
            (l2NormSq_slice_tail_le_global ht hf_cont hf_sum hsub_proj) (sq_nonneg c)
        _ = x ^ 2 := by dsimp only [x]; rw [mul_pow, l2Norm_sq]
    have hsqrtB : Real.sqrt B ≤ x := Real.sqrt_le_iff.mpr ⟨hx0, hB_le⟩
    have hcompl_half : ∫ ξ₀ in Aᶜ, u ξ₀ ^ 2 ∂ν ≤ L2_k / 2 := by
      have hsum_le : τ + Real.sqrt B ≤ δ / Real.sqrt 2 := by dsimp only [x] at hτ; linarith
      have hsq_le : (τ + Real.sqrt B) ^ 2 ≤ (δ / Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hτ0 (Real.sqrt_nonneg _)) hsum_le 2
      have hhalf : (δ / Real.sqrt 2) ^ 2 ≤ L2_k / 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
      exact hcompl_le.trans (hsq_le.trans hhalf)
    have hu_sq_eq : ∫ ξ₀, u ξ₀ ^ 2 ∂ν = L2_k :=
      (l2NormSq_def (projFourierCoeff ht f k)).symm.trans
        (l2NormSq_projFourierCoeff ht hf_cont hf_sum k)
    have hA_ge : L2_k / 2 ≤ ∫ ξ₀ in A, u ξ₀ ^ 2 ∂ν := by
      have hadd := integral_add_compl hA_meas hint_u2
      linarith
    have hA_le : ∫ ξ₀ in A, u ξ₀ ^ 2 ∂ν ≤ ν.real A * M_k ^ 2 := by
      have h1 : ∫ ξ₀ in A, u ξ₀ ^ 2 ∂ν ≤ ∫ _ in A, M_k ^ 2 ∂ν :=
        setIntegral_mono_on hint_u2.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
          hA_meas fun ξ₀ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (norm_projFourierCoeff_le ht hf_cont hf_sum k ξ₀) 2
      exact h1.trans_eq (by simp [Measure.real, smul_eq_mul])
    calc p_k = (L2_k / 2) / M_k ^ 2 := by dsimp only [p_k]; ring
      _ ≤ (ν.real A * M_k ^ 2) / M_k ^ 2 :=
          div_le_div_of_nonneg_right (hA_ge.trans hA_le) (sq_nonneg M_k)
      _ = ν.real A := mul_div_cancel_right₀ _ (pow_ne_zero 2 (ne_of_gt hM_pos))
  · push Not at hε1; exact le_trans (by linarith) measureReal_nonneg

end ExactProjectedDetection

end Papers.arxiv_2303_17541
