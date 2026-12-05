module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.SpecialCaseCONSBounds
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical CONS Process and Minimax Lower Bound (Theorem 3)

This module constructs canonical probability measures and the infinite-product sampling model for
Section 4.4 of `arXiv:2309.07779v5`, and proves the matching lower bound
Theorem 3 (`\label{theo3}`, lines 1140–1145):

1. **Canonical CONS measures and i.i.d. sampling process**: `geomProbMeasure`,
   `rademacherMeasure`, `consProductMeasure`, and `(consCanonicalMeasure ρ σ, consIdx, consNoise)`.
2. **Theorem 3 (`\label{theo3}`, lines 1140–1145)**: both the general `ρ`-indexed CONS
   process family forms (`lower_bound_theorem3_cons_process`,
   `lower_bound_theorem3_cons_sSup_process`) and the arbitrary zero-mean variance-`σ ^ 2` noise-law
   forms (`lower_bound_theorem3_cons`, `lower_bound_theorem3_cons_sSup`) over all strictly positive
   decreasing probability measures `ρ` on `ℕ` and unit vectors `u ∈ V_{P_ρ}^s`, valid for all
   `0 < t < 1`, `0 < A ≤ 1 / 2`, `-1 ≤ sBar ≤ 0 ≤ s` (`sBar < s`), `σ > 0`, and `m ≥ 1`.

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 1084–1185 (`\label{sec43}`,
display at line 1142).

## Formalization notes

None in this module (Theorem 3 holds as stated for all `0 < t < 1` and `0 < A ≤ 1 / 2`).
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

section CanonicalMeasuresAndProcess

private noncomputable def weightedNatMeasure (w : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun i : ℕ ↦ ENNReal.ofReal (w i) • Measure.dirac i

private lemma weightedNatMeasure_isProb {w : ℕ → ℝ} (hsum : Summable w)
    (hw0 : ∀ i : ℕ, 0 ≤ w i) (hw1 : ∑' i : ℕ, w i = 1) :
    IsProbabilityMeasure (weightedNatMeasure w) :=
  HasSum.isProbabilityMeasure_sum_dirac hw0 (hw1 ▸ hsum.hasSum)

private lemma weightedNatMeasure_real_singleton {w : ℕ → ℝ} (hw0 : ∀ i : ℕ, 0 ≤ w i) (i : ℕ) :
    (weightedNatMeasure w).real {i} = w i := by
  rw [measureReal_def, weightedNatMeasure, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (hw0 i)]

/-- Summability and unit sum of singleton masses `(ρ.real {i})` for a probability measure on `ℕ`. -/
theorem summable_measureReal_singleton (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    Summable (fun i : ℕ ↦ ρ.real {i}) ∧ ∑' i : ℕ, ρ.real {i} = 1 := by
  have h1 : ∑' i : ℕ, ρ {i} = 1 := by
    calc ∑' i : ℕ, ρ {i}
        = ∑' i : ℕ, (ρ {i} • Measure.dirac i) Set.univ := tsum_congr fun i ↦ by simp
      _ = Measure.sum (fun i : ℕ ↦ ρ {i} • Measure.dirac i) Set.univ := by
          rw [Measure.sum_apply _ MeasurableSet.univ]
      _ = ρ Set.univ := by rw [Measure.sum_smul_dirac]
      _ = 1 := measure_univ
  refine ⟨(ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)).congr fun i ↦ ?_, ?_⟩
  · simp [measureReal_def]
  · simp_rw [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top ρ {i}), h1, ENNReal.toReal_one]

/-- Strictly positive decreasing geometric probability measure on `ℕ` with `ρ({i}) = 2^(-(i+1))`. -/
noncomputable def geomProbMeasure : Measure ℕ :=
  weightedNatMeasure fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)

private lemma geomWeight_props :
    Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) ∧
      (∀ i : ℕ, 0 < (1 / 2 : ℝ) ^ (i + 1)) ∧
      Antitone (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) ∧
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
  have hgeom : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) 2 := by
    simpa only [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hshift : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 := by
    simpa only [pow_succ', mul_comm ((1 / 2 : ℝ) ^ _), show (1 / 2 : ℝ) * 2 = 1 by norm_num] using
      hgeom.mul_left (1 / 2 : ℝ)
  refine ⟨hshift.summable, fun i ↦ by positivity, ?_, hshift.tsum_eq⟩
  exact antitone_nat_of_succ_le fun i ↦ by
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (i + 1)]

/-- Probability measure instance for the geometric weight distribution `geomProbMeasure`. -/
instance isProbabilityMeasure_geomProbMeasure : IsProbabilityMeasure geomProbMeasure :=
  weightedNatMeasure_isProb geomWeight_props.1 (fun i ↦ (geomWeight_props.2.1 i).le)
    geomWeight_props.2.2.2

/-- Measure of `{i}` under `geomProbMeasure` equals `(1 / 2) ^ (i + 1)`. -/
@[simp]
theorem geomProbMeasure_real_singleton (i : ℕ) :
    geomProbMeasure.real {i} = (1 / 2 : ℝ) ^ (i + 1) :=
  weightedNatMeasure_real_singleton (fun j ↦ (geomWeight_props.2.1 j).le) i

/-- Every singleton `{i}` has strictly positive measure under `geomProbMeasure`. -/
theorem geomProbMeasure_pos (i : ℕ) : 0 < geomProbMeasure.real {i} := by
  rw [geomProbMeasure_real_singleton]; exact geomWeight_props.2.1 i

/-- Singleton masses `i ↦ geomProbMeasure.real {i}` are antitone in `i`. -/
theorem antitone_geomProbMeasure : Antitone (fun i : ℕ ↦ geomProbMeasure.real {i}) := by
  simpa only [geomProbMeasure_real_singleton] using geomWeight_props.2.2.1

private noncomputable def headTailWeight (p : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then p else (1 - p) * (p / 2) * (1 - p / 2) ^ (i - 1)

private lemma headTailWeight_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (headTailWeight p) ∧ (∀ i : ℕ, 0 < headTailWeight p i) ∧
      Antitone (headTailWeight p) ∧ ∑' i : ℕ, headTailWeight p i = 1 := by
  have hr0 : 0 ≤ 1 - p / 2 := by linarith
  have hr1 : 1 - p / 2 < 1 := by linarith
  have hshift : HasSum (fun k : ℕ ↦ headTailWeight p (k + 1)) (1 - p) := by
    have heq : (fun k : ℕ ↦ headTailWeight p (k + 1)) =
        fun k : ℕ ↦ (1 - p) * (p / 2) * (1 - p / 2) ^ k := funext fun k ↦ by simp [headTailWeight]
    rw [heq]
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 - p) * (p / 2))
    have hid : 1 - (1 - p / 2) = p / 2 := by ring
    rwa [hid, show (1 - p) * (p / 2) * (p / 2)⁻¹ = 1 - p by field_simp [hp0.ne']] at hg
  have hsum : HasSum (headTailWeight p) 1 := by
    simpa only [headTailWeight, ↓reduceIte, add_sub_cancel] using hshift.zero_add
  refine ⟨hsum.summable, fun i ↦ ?_, antitone_nat_of_succ_le fun i ↦ ?_, hsum.tsum_eq⟩
  · cases i with
    | zero => simp [headTailWeight, hp0]
    | succ k =>
      have hrp : 0 < 1 - p / 2 := by linarith
      simp only [headTailWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      positivity
  · cases i with
    | zero =>
      simp only [headTailWeight, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.sub_self, pow_zero, mul_one]
      nlinarith
    | succ k =>
      simp only [headTailWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, pow_succ]
      have hnn : 0 ≤ (1 - p) * (p / 2) * (1 - p / 2) ^ k := by positivity
      nlinarith

private noncomputable def headTailProbMeasure (p : ℝ) : Measure ℕ :=
  weightedNatMeasure (headTailWeight p)

private lemma headTailProbMeasure_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (headTailProbMeasure p) ∧
      (∀ i : ℕ, 0 < (headTailProbMeasure p).real {i}) ∧
      Antitone (fun i : ℕ ↦ (headTailProbMeasure p).real {i}) ∧
      (headTailProbMeasure p).real {0} = p := by
  obtain ⟨hs, hpos, hant, h1⟩ := headTailWeight_props hp0 hp1
  refine ⟨weightedNatMeasure_isProb hs (fun i ↦ (hpos i).le) h1, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [headTailProbMeasure, weightedNatMeasure_real_singleton (fun j ↦ (hpos j).le)]; exact hpos i
  · dsimp only
    rw [headTailProbMeasure, weightedNatMeasure_real_singleton (fun k ↦ (hpos k).le),
      weightedNatMeasure_real_singleton (fun k ↦ (hpos k).le)]
    exact hant hij
  · rw [headTailProbMeasure, weightedNatMeasure_real_singleton (fun j ↦ (hpos j).le)]
    simp [headTailWeight]

private noncomputable def blockTailWeight (K i : ℕ) : ℝ :=
  if i < K then 1 / (2 * (K : ℝ))
  else (1 / 2) * (1 / (2 * (K : ℝ))) * (1 - 1 / (2 * (K : ℝ))) ^ (i - K)

private lemma blockTailWeight_props {K : ℕ} (hK : 1 ≤ K) :
    Summable (blockTailWeight K) ∧ (∀ i : ℕ, 0 < blockTailWeight K i) ∧
      Antitone (blockTailWeight K) ∧ ∑' i : ℕ, blockTailWeight K i = 1 := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have hp0 : 0 < 1 / (2 * (K : ℝ)) := by positivity
  have hp1 : 1 / (2 * (K : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have hr0 : 0 < 1 - 1 / (2 * (K : ℝ)) := by linarith
  have hr1 : 1 - 1 / (2 * (K : ℝ)) < 1 := by linarith
  have hshift : HasSum (fun j : ℕ ↦ blockTailWeight K (j + K)) (1 / 2) := by
    have heq : (fun j : ℕ ↦ blockTailWeight K (j + K)) =
        fun j : ℕ ↦ (1 / 2) * (1 / (2 * (K : ℝ))) * (1 - 1 / (2 * (K : ℝ))) ^ j :=
      funext fun j ↦ by
        dsimp only [blockTailWeight]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel]
    rw [heq]
    have hg := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left ((1 / 2) * (1 / (2 * (K : ℝ))))
    have hid : 1 - (1 - 1 / (2 * (K : ℝ))) = 1 / (2 * (K : ℝ)) := by ring
    rwa [hid, show (1 / 2 : ℝ) * (1 / (2 * (K : ℝ))) * (1 / (2 * (K : ℝ)))⁻¹ = 1 / 2 by
      field_simp [hKpos.ne']] at hg
  have hhead : ∑ i ∈ Finset.range K, blockTailWeight K i = 1 / 2 := by
    have heq : ∑ i ∈ Finset.range K, blockTailWeight K i =
        ∑ _i ∈ Finset.range K, (1 / (2 * (K : ℝ))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [blockTailWeight]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]
    rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [show (K : ℝ) ≠ 0 by positivity]
  have hsum : HasSum (blockTailWeight K) 1 :=
    (hasSum_nat_add_iff' K).mp (by rwa [hhead, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num])
  refine ⟨hsum.summable, fun i ↦ ?_, antitone_nat_of_succ_le fun i ↦ ?_, hsum.tsum_eq⟩
  · dsimp only [blockTailWeight]; split_ifs <;> positivity
  · dsimp only [blockTailWeight]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · rw [show i + 1 = K by omega, Nat.sub_self, pow_zero, mul_one]; nlinarith [hp0]
    · rw [show i + 1 - K = (i - K) + 1 by omega, pow_succ]
      have hnn : 0 ≤ (1 / 2 : ℝ) * (1 / (2 * (K : ℝ))) *
          (1 - 1 / (2 * (K : ℝ))) ^ (i - K) := by positivity
      nlinarith [hr1]

private noncomputable def blockTailProbMeasure (K : ℕ) : Measure ℕ :=
  weightedNatMeasure (blockTailWeight K)

private lemma blockTailProbMeasure_props {K : ℕ} (hK : 1 ≤ K) :
    IsProbabilityMeasure (blockTailProbMeasure K) ∧
      (∀ i : ℕ, 0 < (blockTailProbMeasure K).real {i}) ∧
      Antitone (fun i : ℕ ↦ (blockTailProbMeasure K).real {i}) ∧
      (∀ i ∈ Finset.range K, (blockTailProbMeasure K).real {i} = 1 / (2 * (K : ℝ))) := by
  obtain ⟨hs, hpos, hant, h1⟩ := blockTailWeight_props hK
  refine ⟨weightedNatMeasure_isProb hs (fun i ↦ (hpos i).le) h1, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun i hi ↦ ?_⟩
  · rw [blockTailProbMeasure, weightedNatMeasure_real_singleton (fun j ↦ (hpos j).le)]
    exact hpos i
  · dsimp only
    rw [blockTailProbMeasure, weightedNatMeasure_real_singleton (fun k ↦ (hpos k).le),
      weightedNatMeasure_real_singleton (fun k ↦ (hpos k).le)]
    exact hant hij
  · rw [blockTailProbMeasure, weightedNatMeasure_real_singleton (fun j ↦ (hpos j).le),
      blockTailWeight, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]

/-- Symmetric Rademacher distribution `(1 / 2) δ_σ + (1 / 2) δ_{-σ}` with mean `0` and
second moment `σ ^ 2`. -/
noncomputable def rademacherMeasure (σ : ℝ) : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.dirac σ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-σ)

/-- Definitional unfolding of `rademacherMeasure σ`. -/
theorem rademacherMeasure_def (σ : ℝ) :
    rademacherMeasure σ =
      ((2 : ℝ≥0∞)⁻¹) • Measure.dirac σ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-σ) := by
  rw [rademacherMeasure]

/-- Probability measure instance for the symmetric Rademacher law `rademacherMeasure σ`. -/
instance isProbabilityMeasure_rademacherMeasure (σ : ℝ) :
    IsProbabilityMeasure (rademacherMeasure σ) := by
  refine ⟨?_⟩
  rw [rademacherMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]

private lemma integral_rademacherMeasure {f : ℝ → ℝ} (hf : Measurable f) (σ : ℝ) :
    ∫ x, f x ∂(rademacherMeasure σ) = (1 / 2) * f σ + (1 / 2) * f (-σ) := by
  have h1 : Integrable f (((2 : ℝ≥0∞)⁻¹) • Measure.dirac σ) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have h2 : Integrable f (((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-σ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [rademacherMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac' f σ hf.stronglyMeasurable,
    integral_dirac' f (-σ) hf.stronglyMeasurable]
  simp [smul_eq_mul, one_div]

private lemma memLp_id_rademacherMeasure (σ : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (rademacherMeasure σ) := by
  have hae : ∀ᵐ x ∂(rademacherMeasure σ), ‖(id : ℝ → ℝ) x‖ ≤ |σ| := by
    rw [rademacherMeasure_def, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.ae_ennreal_smul_measure_iff (by norm_num), ae_dirac_eq, eventually_pure]; simp
    · rw [Measure.ae_ennreal_smul_measure_iff (by norm_num), ae_dirac_eq, eventually_pure]; simp
  exact (memLp_const |σ|).mono' measurable_id.aestronglyMeasurable hae

/-- Infinite product probability space `Ω₀ = ℕ → ℕ × ℝ` for the CONS sampling model with index
law `ρ : Measure ℕ` and arbitrary noise law `ν : Measure ℝ`. -/
noncomputable def consProductMeasure (ρ : Measure ℕ) (ν : Measure ℝ) : Measure (ℕ → ℕ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ ρ.prod ν

/-- Definitional unfolding of `consProductMeasure`. -/
theorem consProductMeasure_def (ρ : Measure ℕ) (ν : Measure ℝ) :
    consProductMeasure ρ ν = Measure.infinitePi fun _ : ℕ ↦ ρ.prod ν := by
  rw [consProductMeasure]

/-- Canonical infinite product probability space `Ω₀ = ℕ → ℕ × ℝ` for the CONS sampling model
with index law `ρ` and symmetric Rademacher noise of variance `σ ^ 2`. -/
noncomputable def consCanonicalMeasure (ρ : Measure ℕ) (σ : ℝ) : Measure (ℕ → ℕ × ℝ) :=
  consProductMeasure ρ (rademacherMeasure σ)

/-- Definitional unfolding of `consCanonicalMeasure`. -/
theorem consCanonicalMeasure_def (ρ : Measure ℕ) (σ : ℝ) :
    consCanonicalMeasure ρ σ = Measure.infinitePi fun _ : ℕ ↦ ρ.prod (rademacherMeasure σ) := by
  rw [consCanonicalMeasure, consProductMeasure_def]

/-- Coordinate `k` of the sampled CONS index `i_k` on `ℕ → ℕ × ℝ`. -/
def consIdx (k : ℕ) (ω₀ : ℕ → ℕ × ℝ) : ℕ :=
  (ω₀ k).1

/-- Coordinate `k` of the sampled additive noise `ε_k` on `ℕ → ℕ × ℝ`. -/
def consNoise (k : ℕ) (ω₀ : ℕ → ℕ × ℝ) : ℝ :=
  (ω₀ k).2

/-- Evaluation of `consIdx k` at `ω₀`. -/
@[simp]
theorem consIdx_apply (k : ℕ) (ω₀ : ℕ → ℕ × ℝ) : consIdx k ω₀ = (ω₀ k).1 := by
  rw [consIdx]

/-- Evaluation of `consNoise k` at `ω₀`. -/
@[simp]
theorem consNoise_apply (k : ℕ) (ω₀ : ℕ → ℕ × ℝ) : consNoise k ω₀ = (ω₀ k).2 := by
  rw [consNoise]

/-- Product probability measure instance for `consProductMeasure ρ ν`. -/
instance isProbabilityMeasure_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (consProductMeasure ρ ν) := by
  rw [consProductMeasure_def]; infer_instance

/-- Canonical product probability measure instance for `consCanonicalMeasure ρ σ`. -/
instance isProbabilityMeasure_consCanonicalMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (σ : ℝ) : IsProbabilityMeasure (consCanonicalMeasure ρ σ) := by
  rw [consCanonicalMeasure_def]; infer_instance

/-- Measurability of the `k`-th CONS index coordinate `consIdx k`. -/
theorem measurable_consIdx (k : ℕ) : Measurable (consIdx k) :=
  measurable_fst.comp (measurable_pi_apply k)

/-- Measurability of the `k`-th additive noise coordinate `consNoise k`. -/
theorem measurable_consNoise (k : ℕ) : Measurable (consNoise k) :=
  measurable_snd.comp (measurable_pi_apply k)

/-- The `k`-th index coordinate `consIdx k` has distribution `ρ` under `consProductMeasure ρ ν`. -/
theorem hasLaw_consIdx_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    HasLaw (consIdx k) ρ (consProductMeasure ρ ν) := by
  refine ⟨(measurable_consIdx k).aemeasurable, ?_⟩
  change (consProductMeasure ρ ν).map (Prod.fst ∘ Function.eval k) = ρ
  rw [← Measure.map_map measurable_fst (measurable_pi_apply k), consProductMeasure_def,
    (measurePreserving_eval_infinitePi _ k).map_eq]
  exact Measure.fst_prod

/-- The `k`-th noise coordinate `consNoise k` has distribution `ν` under
`consProductMeasure ρ ν`. -/
theorem hasLaw_consNoise_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    HasLaw (consNoise k) ν (consProductMeasure ρ ν) := by
  refine ⟨(measurable_consNoise k).aemeasurable, ?_⟩
  change (consProductMeasure ρ ν).map (Prod.snd ∘ Function.eval k) = ν
  rw [← Measure.map_map measurable_snd (measurable_pi_apply k), consProductMeasure_def,
    (measurePreserving_eval_infinitePi _ k).map_eq]
  exact Measure.snd_prod

/-- Square integrability of `consNoise k` under `consProductMeasure ρ ν`. -/
theorem memLp_consNoise_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp (id : ℝ → ℝ) 2 ν) (k : ℕ) :
    MemLp (consNoise k) 2 (consProductMeasure ρ ν) :=
  (hasLaw_consNoise_consProductMeasure ρ ν k).memLp hν

/-- Zero mean of `consNoise k` under `consProductMeasure ρ ν` when `ν` has mean `0`. -/
theorem integral_consNoise_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν_mean : ∫ x : ℝ, x ∂ν = 0) (k : ℕ) :
    ∫ ω₀, consNoise k ω₀ ∂(consProductMeasure ρ ν) = 0 := by
  change ∫ ω₀, (id ∘ consNoise k) ω₀ ∂(consProductMeasure ρ ν) = 0
  rw [(hasLaw_consNoise_consProductMeasure ρ ν k).integral_comp
    measurable_id.aestronglyMeasurable]
  exact hν_mean

/-- Second moment `σ ^ 2` of `consNoise k` under `consProductMeasure ρ ν`. -/
theorem integral_consNoise_sq_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {σ : ℝ} (hν_var : ∫ x : ℝ, x ^ 2 ∂ν = σ ^ 2)
    (k : ℕ) :
    ∫ ω₀, (consNoise k ω₀) ^ 2 ∂(consProductMeasure ρ ν) = σ ^ 2 := by
  change ∫ ω₀, ((fun x : ℝ ↦ x ^ 2) ∘ consNoise k) ω₀ ∂(consProductMeasure ρ ν) = σ ^ 2
  rw [(hasLaw_consNoise_consProductMeasure ρ ν k).integral_comp
    (continuous_pow 2).measurable.aestronglyMeasurable]
  exact hν_var

/-- Mutual independence across time `k` of pairs `(consIdx k, consNoise k)`. -/
theorem iIndepFun_consPair_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun k ω₀ ↦ (consIdx k ω₀, consNoise k ω₀)) (consProductMeasure ρ ν) := by
  rw [consProductMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ.prod ν) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)

/-- Independence between `consIdx k` and `consNoise k` under `consProductMeasure ρ ν`. -/
theorem indepFun_consIdx_consNoise_consProductMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    IndepFun (consIdx k) (consNoise k) (consProductMeasure ρ ν) := by
  refine (indepFun_iff_hasLaw_prodMk_prod (hasLaw_consIdx_consProductMeasure ρ ν k)
    (hasLaw_consNoise_consProductMeasure ρ ν k)).mpr ?_
  exact ⟨((measurable_consIdx k).prodMk (measurable_consNoise k)).aemeasurable, by
    rw [consProductMeasure_def]
    exact (measurePreserving_eval_infinitePi _ k).map_eq⟩

/-- Distribution `ρ` of `consIdx k` under `consCanonicalMeasure ρ σ`. -/
theorem hasLaw_consIdx (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) (k : ℕ) :
    HasLaw (consIdx k) ρ (consCanonicalMeasure ρ σ) :=
  hasLaw_consIdx_consProductMeasure ρ (rademacherMeasure σ) k

/-- Rademacher distribution of `consNoise k` under `consCanonicalMeasure ρ σ`. -/
theorem hasLaw_consNoise (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) (k : ℕ) :
    HasLaw (consNoise k) (rademacherMeasure σ) (consCanonicalMeasure ρ σ) :=
  hasLaw_consNoise_consProductMeasure ρ (rademacherMeasure σ) k

/-- Square integrability of `consNoise k` under `consCanonicalMeasure ρ σ`. -/
theorem memLp_consNoise (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) (k : ℕ) :
    MemLp (consNoise k) 2 (consCanonicalMeasure ρ σ) :=
  memLp_consNoise_consProductMeasure ρ (rademacherMeasure σ) (memLp_id_rademacherMeasure σ) k

/-- Zero mean of `consNoise k` under `consCanonicalMeasure ρ σ`. -/
theorem integral_consNoise (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) (k : ℕ) :
    ∫ ω₀, consNoise k ω₀ ∂(consCanonicalMeasure ρ σ) = 0 :=
  integral_consNoise_consProductMeasure ρ (rademacherMeasure σ)
    ((integral_rademacherMeasure measurable_id σ).trans (by dsimp only [id_eq]; ring)) k

/-- Second moment `σ ^ 2` of `consNoise k` under `consCanonicalMeasure ρ σ`. -/
theorem integral_consNoise_sq (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) (k : ℕ) :
    ∫ ω₀, (consNoise k ω₀) ^ 2 ∂(consCanonicalMeasure ρ σ) = σ ^ 2 :=
  integral_consNoise_sq_consProductMeasure ρ (rademacherMeasure σ)
    ((integral_rademacherMeasure (measurable_id.pow_const 2) σ).trans
      (by dsimp only [id_eq]; ring)) k

/-- Mutual independence across time `k` of `(consIdx k, consNoise k)` under
`consCanonicalMeasure ρ σ`. -/
theorem iIndepFun_consPair (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) :
    iIndepFun (fun k ω₀ ↦ (consIdx k ω₀, consNoise k ω₀)) (consCanonicalMeasure ρ σ) :=
  iIndepFun_consPair_consProductMeasure ρ (rademacherMeasure σ)

/-- Independence of `consIdx k` and `consNoise k` under `consCanonicalMeasure ρ σ`. -/
theorem indepFun_consIdx_consNoise (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (σ : ℝ) (k : ℕ) :
    IndepFun (consIdx k) (consNoise k) (consCanonicalMeasure ρ σ) :=
  indepFun_consIdx_consNoise_consProductMeasure ρ (rademacherMeasure σ) k

end CanonicalMeasuresAndProcess

section Theorem3LowerBound

private lemma unit_scale_basis_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (hρ : ∀ i : ℕ, 0 < ρ.real {i}) (s : ℝ) :
    let u : V := (ρ.real {0}) ^ (s / 2) • b 0
    (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
      (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 := by
  intro u
  have hmem : (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u := by
    rw [memSpectralScale_consFeatureMap_iff b ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b) hρ s u]
    exact b.memHilbertScale_smul _ (s / 2) _ (b.memHilbertScale_basis _ (s / 2) 0)
  have hnorm : (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 := by
    rw [spectralScaleNorm_consFeatureMap_eq b ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b) hρ s u,
      b.hilbertScaleNorm_smul, b.hilbertScaleNorm_basis (inv_nonneg.mpr (hρ 0).le) (s / 2),
      Real.inv_rpow (hρ 0).le, abs_of_nonneg (Real.rpow_nonneg (hρ 0).le _),
      ← Real.rpow_neg (hρ 0).le, ← Real.rpow_add (hρ 0), add_neg_cancel, Real.rpow_zero]
  exact ⟨hmem, hnorm⟩

private lemma cons_bias_single_mode_ge {V Ω₀ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀]
    (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ} {σ : ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P)
    {sBar s A t : ℝ} (hsBar : sBar ≤ 0) (m : ℕ) :
    let u : V := (ρ.real {0}) ^ (s / 2) • b 0
    (ρ.real {0}) ^ (s - sBar) * (sumProdPi A t (ρ.real {0}) m / ((m : ℝ) + 1)) ^ 2 ≤
      ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
          (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂P := by
  intro u
  have htsum := integral_spectralScaleNorm_sq_eq_tsum b A t u
    (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ hsBar
    hidx_meas hnoise_meas hnoise_mem m
  have hsum := summable_integral_coord_onlineErr_sq b A t u (ρ := ρ) hsBar hidx_meas
    hnoise_meas hnoise_mem m
  have h0_le : (ρ.real {0}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
        (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) 0) ^ 2 ∂P ≤
      ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
        (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂P := by
    rw [htsum]
    exact hsum.le_tsum 0 fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (hρ j).le _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hE1 := integral_coord_onlineErr_eq b A t u hidx_meas hidx_law hnoise_meas hnoise_mem
    hnoise_mean hpair_indep hidx_noise_indep 0 m
  have hE2 := integral_coord_onlineErr_sq_ge b A t σ u hidx_meas hidx_law hnoise_meas hnoise_mem
    hnoise_mean hnoise_var hpair_indep hidx_noise_indep 0 m
  have hvar_nn : 0 ≤ ((m : ℝ) + 1) ^ (-2 : ℤ) * (ρ.real {0} * σ ^ 2 *
      ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
        (prodPi A t (ρ.real {0}) (k + 1) m) ^ 2) :=
    mul_nonneg (zpow_nonneg (by positivity) _)
      (mul_nonneg (mul_nonneg (hρ 0).le (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hrep : b.repr u 0 = (ρ.real {0}) ^ (s / 2) := by
    simp [u, b.repr_self, lp.single_apply]
  have hp : (ρ.real {0}) ^ (-sBar) * (ρ.real {0}) ^ s = (ρ.real {0}) ^ (s - sBar) := by
    rw [← Real.rpow_add (hρ 0)]; congr 1; ring
  have hsq_eq : (ρ.real {0}) ^ (-sBar) *
      ((b.repr u 0 / ((m : ℝ) + 1)) * sumProdPi A t (ρ.real {0}) m) ^ 2 =
      (ρ.real {0}) ^ (s - sBar) * (sumProdPi A t (ρ.real {0}) m / ((m : ℝ) + 1)) ^ 2 := by
    rw [hrep, mul_pow, div_pow, div_pow, ← Real.rpow_natCast ((ρ.real {0}) ^ (s / 2)) 2,
      ← Real.rpow_mul (hρ 0).le, show (s / 2) * ((2 : ℕ) : ℝ) = s by push_cast; ring, ← hp]
    ring
  calc (ρ.real {0}) ^ (s - sBar) * (sumProdPi A t (ρ.real {0}) m / ((m : ℝ) + 1)) ^ 2
      = (ρ.real {0}) ^ (-sBar) * (∫ ω₀, b.repr (onlineErr (consFeatureMap b) regParam
          (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) 0 ∂P) ^ 2 := by
        rw [hE1, hsq_eq]
    _ ≤ (ρ.real {0}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
          (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) 0) ^ 2 ∂P := by
        gcongr; linarith [hE2, hvar_nn]
    _ ≤ _ := h0_le

private lemma cons_var_block_ge {V Ω₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀] (b : HilbertBasis ℕ ℝ V)
    (P : (ρ : Measure ℕ) → Measure Ω₀)
    (hprobP : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], IsProbabilityMeasure (P ρ))
    (samplesIdx : (ρ : Measure ℕ) → ℕ → Ω₀ → ℕ)
    (samplesNoise : (ρ : Measure ℕ) → ℕ → Ω₀ → ℝ) {σ : ℝ}
    (hidx_meas : ∀ (ρ : Measure ℕ), ∀ k, Measurable (samplesIdx ρ k))
    (hidx_law : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
      ∀ k, HasLaw (samplesIdx ρ k) ρ (P ρ))
    (hnoise_meas : ∀ (ρ : Measure ℕ), ∀ k, Measurable (samplesNoise ρ k))
    (hnoise_mem : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
      ∀ k, MemLp (samplesNoise ρ k) 2 (P ρ))
    (hnoise_mean : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
      ∀ k, ∫ ω₀, samplesNoise ρ k ω₀ ∂(P ρ) = 0)
    (hnoise_var : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
      ∀ k, ∫ ω₀, (samplesNoise ρ k ω₀) ^ 2 ∂(P ρ) = σ ^ 2)
    (hpair_indep : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
      iIndepFun (fun k ω₀ ↦ (samplesIdx ρ k ω₀, samplesNoise ρ k ω₀)) (P ρ))
    (hidx_noise_indep : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
      ∀ k, IndepFun (samplesIdx ρ k) (samplesNoise ρ k) (P ρ))
    {sBar s A t : ℝ} (hsBar : sBar ≤ 0) (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1) {m : ℕ} (hm : 1 ≤ m) :
    let M : ℝ := (m : ℝ) + 1
    ∃ (ρ : Measure ℕ) (_ : IsProbabilityMeasure ρ),
      (∀ i : ℕ, 0 < ρ.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
      ∃ u : V, (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
        (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
          (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 ∧
        (1 / 2 : ℝ) ^ (1 - sBar) * σ ^ 2 *
            (A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) * Real.exp (-(2 * Real.log 2) / (1 - t))) *
            M ^ ((1 - t) * (sBar + 2) - 1) ≤
          ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
              (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
                (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m)) ^ 2
            ∂(P ρ) := by
  intro M
  set K : ℕ := Nat.floor (M ^ (1 - t))
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hM_pos : 0 < M := by positivity
  have hK1_r : (1 : ℝ) ≤ M ^ (1 - t) := Real.one_le_rpow hM1 (by linarith)
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using hK1_r)
  have hK_le : (K : ℝ) ≤ M ^ (1 - t) := Nat.floor_le (by positivity)
  have hM_lt_2K : M ^ (1 - t) ≤ 2 * (K : ℝ) := by
    have hlt : M ^ (1 - t) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  obtain ⟨hprob, hρ_pos, hρ_anti, hρ_block⟩ := blockTailProbMeasure_props hK1
  set ρ := blockTailProbMeasure K
  let := hprob
  let := hprobP ρ
  set u : V := (ρ.real {0}) ^ (s / 2) • b 0
  obtain ⟨hu_mem, hu_norm⟩ := unit_scale_basis_zero b ρ hρ_pos s
  refine ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, ?_⟩
  set p : ℝ := 1 / (2 * (K : ℝ))
  have hp_pos : 0 < p := by positivity
  have hp_ge : (1 / 2 : ℝ) * M ^ (t - 1) ≤ p := by
    have hinv := inv_anti₀ (by positivity : 0 < 2 * (K : ℝ))
      (by linarith : 2 * (K : ℝ) ≤ 2 * M ^ (1 - t))
    rwa [← one_div, ← one_div, show 1 / (2 * M ^ (1 - t)) = (1 / 2) * M ^ (t - 1) by
      rw [show 1 / (2 * M ^ (1 - t)) = (1 / 2) * (M ^ (1 - t))⁻¹ by ring,
        ← Real.rpow_neg hM_pos.le, neg_sub]] at hinv
  have hp_le : p ≤ M ^ (t - 1) := by
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hM_pos (1 - t)) hM_lt_2K
    rwa [← one_div, ← Real.rpow_neg hM_pos.le, neg_sub] at hinv
  have hAp_le1 : A * p ≤ 1 / 2 := by
    have hp12 : p ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      dsimp only [p]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hAp_leM : A * p ≤ (1 / 2 : ℝ) * M ^ (t - 1) := by
    calc A * p ≤ (1 / 2) * p := mul_le_mul_of_nonneg_right hA1 hp_pos.le
      _ ≤ (1 / 2) * M ^ (t - 1) := mul_le_mul_of_nonneg_left hp_le (by norm_num)
  have hvar_each := sum_stepParam_sq_prodPi_sq_ge_of_mul_le hA0.le ht0.le ht1 hp_pos.le hAp_le1
    hm hAp_leM
  rw [show -(4 * Real.log 2) * (1 / 2 : ℝ) / (1 - t) = -(2 * Real.log 2) / (1 - t) by ring]
    at hvar_each
  set Vlow : ℝ := A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) * Real.exp (-(2 * Real.log 2) / (1 - t)) *
    M ^ (3 - 2 * t)
  have htsum := integral_spectralScaleNorm_sq_eq_tsum b A t u
    (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ_pos hsBar
    (hidx_meas ρ) (hnoise_meas ρ) (hnoise_mem ρ) m
  have hsum := summable_integral_coord_onlineErr_sq b A t u (ρ := ρ) hsBar (hidx_meas ρ)
    (hnoise_meas ρ) (hnoise_mem ρ) m
  have hblock_le : ∑ i ∈ Finset.range K, (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr
        (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m) i) ^ 2 ∂(P ρ) ≤
      ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
        (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m)) ^ 2 ∂(P ρ) := by
    rw [htsum]
    exact hsum.sum_le_tsum (Finset.range K) fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (hρ_pos j).le _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hterm_ge : ∀ i ∈ Finset.range K, p ^ (-sBar) * p * σ ^ 2 * M ^ (-2 : ℤ) * Vlow ≤
      (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
        (stepParam A t) 0 u (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m) i) ^
          2 ∂(P ρ) := by
    intro i hi
    have hρi : ρ.real {i} = p := hρ_block i hi
    have hE2 := integral_coord_onlineErr_sq_ge b A t σ u (hidx_meas ρ) (hidx_law ρ)
      (hnoise_meas ρ) (hnoise_mem ρ) (hnoise_mean ρ) (hnoise_var ρ) (hpair_indep ρ)
      (hidx_noise_indep ρ) i m
    have hE2_var : M ^ (-2 : ℤ) * (p * σ ^ 2 * Vlow) ≤
        ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m) i) ^ 2 ∂(P ρ) := by
      have h1 : M ^ (-2 : ℤ) * (p * σ ^ 2 * Vlow) ≤ M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 *
          ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
            (prodPi A t (ρ.real {i}) (k + 1) m) ^ 2) := by
        rw [hρi]; gcongr
      linarith [sq_nonneg (∫ ω₀, b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m) i ∂(P ρ)), hE2]
    have hmul := mul_le_mul_of_nonneg_left hE2_var (Real.rpow_nonneg hp_pos.le (-sBar))
    rw [hρi]
    calc p ^ (-sBar) * p * σ ^ 2 * M ^ (-2 : ℤ) * Vlow
        = p ^ (-sBar) * (M ^ (-2 : ℤ) * (p * σ ^ 2 * Vlow)) := by ring
      _ ≤ _ := hmul
  have hp_pow : (1 / 2 : ℝ) ^ (-sBar) * M ^ ((1 - t) * sBar) ≤ p ^ (-sBar) := by
    have h1 := Real.rpow_le_rpow (by positivity) hp_ge (neg_nonneg.mpr hsBar)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le,
      show (t - 1) * (-sBar) = (1 - t) * sBar by ring] at h1
    exact h1
  have hKp : (K : ℝ) * p = 1 / 2 := by dsimp only [p]; field_simp [show (K : ℝ) ≠ 0 by positivity]
  have hM_comb : M ^ ((1 - t) * sBar) * (M ^ (-2 : ℤ) * M ^ (3 - 2 * t)) =
      M ^ ((1 - t) * (sBar + 2) - 1) := by
    rw [show M ^ (-2 : ℤ) = M ^ (-2 : ℝ) by norm_num, ← Real.rpow_add hM_pos,
      ← Real.rpow_add hM_pos]; congr 1; ring
  have hhalf_comb : (1 / 2 : ℝ) ^ (-sBar) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 - sBar) := by
    conv_lhs => rhs; rw [← Real.rpow_one (1 / 2 : ℝ)]
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  calc (1 / 2 : ℝ) ^ (1 - sBar) * σ ^ 2 * (A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) *
          Real.exp (-(2 * Real.log 2) / (1 - t))) * M ^ ((1 - t) * (sBar + 2) - 1)
      = ((1 / 2 : ℝ) ^ (-sBar) * (1 / 2)) * σ ^ 2 *
          (A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) * Real.exp (-(2 * Real.log 2) / (1 - t))) *
          (M ^ ((1 - t) * sBar) * (M ^ (-2 : ℤ) * M ^ (3 - 2 * t))) := by
        rw [hhalf_comb, hM_comb]
    _ = ((1 / 2 : ℝ) ^ (-sBar) * M ^ ((1 - t) * sBar)) * (1 / 2) * σ ^ 2 *
          (M ^ (-2 : ℤ) * Vlow) := by dsimp only [Vlow]; ring
    _ ≤ p ^ (-sBar) * ((K : ℝ) * p) * σ ^ 2 * (M ^ (-2 : ℤ) * Vlow) := by
        rw [hKp]; gcongr
    _ = ∑ _i ∈ Finset.range K, p ^ (-sBar) * p * σ ^ 2 * M ^ (-2 : ℤ) * Vlow := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ Finset.range K, (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr
          (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m) i) ^ 2 ∂(P ρ) :=
        Finset.sum_le_sum hterm_ge
    _ ≤ _ := hblock_le

/-- **Theorem 3** (`\label{theo3}`, lines 1140–1145), general CONS process family form: for
any `-1 ≤ sBar ≤ 0 ≤ s` (`sBar < s`), `σ > 0`, `0 < A ≤ 1 / 2`, and `0 < t < 1`, there exists
`c > 0` depending only on `(sBar, s, σ, A, t)` (independent of `m` and of any `ρ`-indexed i.i.d.
zero-mean variance-`σ ^ 2` noise process family `(P, samplesIdx, samplesNoise)`) such that for every
`m ≥ 1`, some strictly positive decreasing probability measure `ρ` on `ℕ` and unit `u ∈ V_{P_ρ}^s`
satisfy `c ≤ (m + 1)^min((s - sBar)/(2 + s), 2/(sBar + 4)) * E[‖e^{(m)}‖_{V_{P_ρ}^{sBar}}^2]`. -/
theorem lower_bound_theorem3_cons_process {V Ω₀ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀]
    (b : HilbertBasis ℕ ℝ V) {sBar s σ A t : ℝ} (hsBar_lo : -1 ≤ sBar) (hsBar_hi : sBar ≤ 0)
    (_hs0 : 0 ≤ s) (hs_lt : sBar < s) (hσ : 0 < σ) (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ c > 0, ∀ (P : (ρ : Measure ℕ) → Measure Ω₀),
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], IsProbabilityMeasure (P ρ)) →
      ∀ (samplesIdx : (ρ : Measure ℕ) → ℕ → Ω₀ → ℕ)
      (samplesNoise : (ρ : Measure ℕ) → ℕ → Ω₀ → ℝ),
      (∀ (ρ : Measure ℕ), ∀ k, Measurable (samplesIdx ρ k)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], ∀ k, HasLaw (samplesIdx ρ k) ρ (P ρ)) →
      (∀ (ρ : Measure ℕ), ∀ k, Measurable (samplesNoise ρ k)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], ∀ k, MemLp (samplesNoise ρ k) 2 (P ρ)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], ∀ k, ∫ ω₀, samplesNoise ρ k ω₀ ∂(P ρ) = 0) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
        ∀ k, ∫ ω₀, (samplesNoise ρ k ω₀) ^ 2 ∂(P ρ) = σ ^ 2) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
        iIndepFun (fun k ω₀ ↦ (samplesIdx ρ k ω₀, samplesNoise ρ k ω₀)) (P ρ)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
        ∀ k, IndepFun (samplesIdx ρ k) (samplesNoise ρ k) (P ρ)) →
      ∀ m : ℕ, 1 ≤ m →
        ∃ (ρ : Measure ℕ) (_ : IsProbabilityMeasure ρ),
          (∀ i : ℕ, 0 < ρ.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
          ∃ u : V,
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 ∧
            c ≤ ((m : ℝ) + 1) ^ min ((s - sBar) / (2 + s)) (2 / (sBar + 4)) *
              ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
                  (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
                  (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
                    (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m)) ^ 2
                ∂(P ρ) := by
  let cA : ℝ := (1 / 2 : ℝ) ^ (s - sBar) * (Real.exp (-(Real.log 2) / (1 - t))) ^ 2
  let cV : ℝ := (1 / 2 : ℝ) ^ (1 - sBar) * σ ^ 2 *
    (A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) * Real.exp (-(2 * Real.log 2) / (1 - t)))
  let cB : ℝ := (1 / 2 : ℝ) ^ (s - sBar) * (1 / 16 : ℝ)
  refine ⟨min cA (min cV cB), lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun P hprobP samplesIdx samplesNoise hidx_m hidx_l hnoise_m hnoise_lp hnoise_0 hnoise_sq hpair
      hidx_n m hm ↦ ?_⟩
  set M : ℝ := (m : ℝ) + 1
  set γ : ℝ := min ((s - sBar) / (2 + s)) (2 / (sBar + 4))
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hM_pos : 0 < M := by positivity
  have hs2 : 0 < 2 + s := by linarith
  have hsb2 : 0 < sBar + 2 := by linarith
  have hsb4 : 0 < sBar + 4 := by linarith
  have hdiff_γ : 2 / (sBar + 4) - (s - sBar) / (2 + s) =
      (sBar + 2) * (sBar + 2 - s) / ((sBar + 4) * (2 + s)) := by
    field_simp [hsb4.ne', hs2.ne']; ring
  by_cases hs_reg : s ≤ sBar + 2
  · have hγ_eq : γ = (s - sBar) / (2 + s) := min_eq_left (by
      rw [← sub_nonneg, hdiff_γ]
      exact div_nonneg (mul_nonneg hsb2.le (by linarith)) (mul_pos hsb4 hs2).le)
    by_cases ht_reg : (s + 1) / (s + 2) ≤ t
    · have hp0 : 0 < (1 / 2 : ℝ) * M ^ (t - 1) := by positivity
      have hp1 : (1 / 2 : ℝ) * M ^ (t - 1) < 1 := by
        have hM_le1 : M ^ (t - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
        linarith
      obtain ⟨hprob, hρ_pos, hρ_anti, hρ0⟩ := headTailProbMeasure_props hp0 hp1
      set ρ := headTailProbMeasure ((1 / 2 : ℝ) * M ^ (t - 1))
      let := hprob
      let := hprobP ρ
      set u : V := (ρ.real {0}) ^ (s / 2) • b 0
      obtain ⟨hu_mem, hu_norm⟩ := unit_scale_basis_zero b ρ hρ_pos s
      refine ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, ?_⟩
      have hbias := cons_bias_single_mode_ge b ρ hρ_pos (hidx_m ρ) (hidx_l ρ) (hnoise_m ρ)
        (hnoise_lp ρ) (hnoise_0 ρ) (hnoise_sq ρ) (hpair ρ) (hidx_n ρ)
        (s := s) (A := A) (t := t) hsBar_hi m
      have hA_le : A * ρ.real {0} ≤ (1 / 2 : ℝ) * M ^ (t - 1) := by
        rw [hρ0]; exact mul_le_of_le_one_left (by positivity) (by linarith)
      have hA_12 : A * ρ.real {0} ≤ 1 / 2 := by rw [hρ0]; nlinarith [hp1]
      have hS := sumProdPi_ge_of_mul_le ht0.le ht1 (mul_nonneg hA0.le (hρ_pos 0).le) hA_12 hA_le
      have hS_div : Real.exp (-(Real.log 2) / (1 - t)) ≤ sumProdPi A t (ρ.real {0}) m / M := by
        rw [le_div_iff₀ hM_pos, mul_comm]
        simpa only [show -(2 * Real.log 2) * (1 / 2 : ℝ) / (1 - t) = -(Real.log 2) / (1 - t) by
          ring] using hS
      have hpow_ge : 1 ≤ M ^ (γ + (t - 1) * (s - sBar)) := by
        refine Real.one_le_rpow hM1 ?_
        have h1t : 1 - t ≤ 1 / (s + 2) := by
          have : (s + 1) / (s + 2) = 1 - 1 / (s + 2) := by field_simp [hs2.ne']; ring
          linarith
        rw [hγ_eq]
        have : (1 - t) * (s - sBar) ≤ (s - sBar) / (2 + s) := by
          calc (1 - t) * (s - sBar) ≤ (1 / (s + 2)) * (s - sBar) :=
                mul_le_mul_of_nonneg_right h1t (sub_pos.mpr hs_lt).le
            _ = (s - sBar) / (2 + s) := by ring
        linarith
      have hlow : cA ≤ M ^ γ * ((ρ.real {0}) ^ (s - sBar) *
          (sumProdPi A t (ρ.real {0}) m / M) ^ 2) := by
        have hS2 := pow_le_pow_left₀ (Real.exp_pos _).le hS_div 2
        rw [hρ0] at hS2
        rw [hρ0, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_pos.le _),
          ← Real.rpow_mul hM_pos.le]
        calc cA = cA * 1 := (mul_one _).symm
          _ ≤ cA * M ^ (γ + (t - 1) * (s - sBar)) :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          _ = M ^ γ * (((1 / 2 : ℝ) ^ (s - sBar) * M ^ ((t - 1) * (s - sBar))) *
                (Real.exp (-(Real.log 2) / (1 - t))) ^ 2) := by
              rw [Real.rpow_add hM_pos]; dsimp only [cA]; ring
          _ ≤ M ^ γ * (((1 / 2 : ℝ) ^ (s - sBar) * M ^ ((t - 1) * (s - sBar))) *
                (sumProdPi A t ((1 / 2 : ℝ) * M ^ (t - 1)) m / M) ^ 2) := by gcongr
      have hmul := mul_le_mul_of_nonneg_left hbias (Real.rpow_nonneg hM_pos.le γ)
      exact (min_le_left _ _).trans (hlow.trans hmul)
    · push Not at ht_reg
      obtain ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, hvar⟩ :=
        cons_var_block_ge b P hprobP samplesIdx samplesNoise hidx_m hidx_l hnoise_m hnoise_lp
          hnoise_0 hnoise_sq hpair hidx_n (s := s) hsBar_hi hA0 hA1 ht0 ht1 hm
      refine ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, ?_⟩
      have hpow_ge : 1 ≤ M ^ (γ + ((1 - t) * (sBar + 2) - 1)) := by
        refine Real.one_le_rpow hM1 ?_
        have h1t : 1 / (s + 2) ≤ 1 - t := by
          have : (s + 1) / (s + 2) = 1 - 1 / (s + 2) := by field_simp [hs2.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1t hsb2.le
        have hid : (1 / (s + 2)) * (sBar + 2) - 1 = -((s - sBar) / (2 + s)) := by
          field_simp [hs2.ne']; ring
        rw [hγ_eq]; linarith
      have hlow : cV ≤ M ^ γ * (cV * M ^ ((1 - t) * (sBar + 2) - 1)) := by
        calc cV = cV * 1 := (mul_one _).symm
          _ ≤ cV * M ^ (γ + ((1 - t) * (sBar + 2) - 1)) :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          _ = M ^ γ * (cV * M ^ ((1 - t) * (sBar + 2) - 1)) := by
              rw [Real.rpow_add hM_pos]; ring
      have hmul := mul_le_mul_of_nonneg_left hvar (Real.rpow_nonneg hM_pos.le γ)
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hlow.trans hmul)
  · push Not at hs_reg
    have hγ_eq : γ = 2 / (sBar + 4) := min_eq_right (by
      rw [← sub_nonpos, hdiff_γ]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hsb2.le (by linarith))
        (mul_pos hsb4 hs2).le)
    by_cases ht_reg : (sBar + 3) / (sBar + 4) ≤ t
    · obtain ⟨hprob, hρ_pos, hρ_anti, hρ0⟩ :=
        headTailProbMeasure_props (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      set ρ := headTailProbMeasure (1 / 2 : ℝ)
      let := hprob
      let := hprobP ρ
      set u : V := (ρ.real {0}) ^ (s / 2) • b 0
      obtain ⟨hu_mem, hu_norm⟩ := unit_scale_basis_zero b ρ hρ_pos s
      refine ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, ?_⟩
      have hbias := cons_bias_single_mode_ge b ρ hρ_pos (hidx_m ρ) (hidx_l ρ) (hnoise_m ρ)
        (hnoise_lp ρ) (hnoise_0 ρ) (hnoise_sq ρ) (hpair ρ) (hidx_n ρ)
        (s := s) (A := A) (t := t) hsBar_hi m
      have hA_12 : A * ρ.real {0} ≤ 1 / 2 := by rw [hρ0]; linarith
      have hS := sumProdPi_ge_of_fixed ht0.le ht1.le (mul_nonneg hA0.le (hρ_pos 0).le) hA_12 hm
      have hS_div : (1 / 4 : ℝ) * M ^ (t - 1) ≤ sumProdPi A t (ρ.real {0}) m / M := by
        rw [le_div_iff₀ hM_pos]
        calc (1 / 4 : ℝ) * M ^ (t - 1) * M = (1 / 4 : ℝ) * (M ^ (t - 1) * M ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (1 / 4 : ℝ) * M ^ t := by rw [← Real.rpow_add hM_pos]; ring_nf
          _ ≤ sumProdPi A t (ρ.real {0}) m := hS
      have hS2 : (1 / 16 : ℝ) * M ^ (2 * (t - 1)) ≤ (sumProdPi A t (ρ.real {0}) m / M) ^ 2 := by
        have hsq := pow_le_pow_left₀
          (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * M ^ (t - 1)) hS_div 2
        refine hsq.trans_eq' ?_
        rw [mul_pow, ← Real.rpow_natCast (M ^ (t - 1)) 2, ← Real.rpow_mul hM_pos.le,
          show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num,
          show (t - 1) * ((2 : ℕ) : ℝ) = 2 * (t - 1) by push_cast; ring]
      have hpow_ge : 1 ≤ M ^ (γ + 2 * (t - 1)) := by
        refine Real.one_le_rpow hM1 ?_
        have h1t : 1 - t ≤ 1 / (sBar + 4) := by
          have : (sBar + 3) / (sBar + 4) = 1 - 1 / (sBar + 4) := by field_simp [hsb4.ne']; ring
          linarith
        rw [hγ_eq, show 2 / (sBar + 4) = 2 * (1 / (sBar + 4)) by ring]; linarith
      have hlow : cB ≤ M ^ γ * ((ρ.real {0}) ^ (s - sBar) *
          (sumProdPi A t (ρ.real {0}) m / M) ^ 2) := by
        rw [hρ0] at hS2
        rw [hρ0]
        calc cB = cB * 1 := (mul_one _).symm
          _ ≤ cB * M ^ (γ + 2 * (t - 1)) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          _ = M ^ γ * ((1 / 2 : ℝ) ^ (s - sBar) * ((1 / 16 : ℝ) * M ^ (2 * (t - 1)))) := by
              rw [Real.rpow_add hM_pos]; dsimp only [cB]; ring
          _ ≤ M ^ γ * ((1 / 2 : ℝ) ^ (s - sBar) * (sumProdPi A t (1 / 2) m / M) ^ 2) := by gcongr
      have hmul := mul_le_mul_of_nonneg_left hbias (Real.rpow_nonneg hM_pos.le γ)
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hlow.trans hmul)
    · push Not at ht_reg
      obtain ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, hvar⟩ :=
        cons_var_block_ge b P hprobP samplesIdx samplesNoise hidx_m hidx_l hnoise_m hnoise_lp
          hnoise_0 hnoise_sq hpair hidx_n (s := s) hsBar_hi hA0 hA1 ht0 ht1 hm
      refine ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, ?_⟩
      have hpow_ge : 1 ≤ M ^ (γ + ((1 - t) * (sBar + 2) - 1)) := by
        refine Real.one_le_rpow hM1 ?_
        have h1t : 1 / (sBar + 4) ≤ 1 - t := by
          have : (sBar + 3) / (sBar + 4) = 1 - 1 / (sBar + 4) := by field_simp [hsb4.ne']; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_right h1t hsb2.le
        have hid : (1 / (sBar + 4)) * (sBar + 2) - 1 = -(2 / (sBar + 4)) := by
          field_simp [hsb4.ne']; ring
        rw [hγ_eq]; linarith
      have hlow : cV ≤ M ^ γ * (cV * M ^ ((1 - t) * (sBar + 2) - 1)) := by
        calc cV = cV * 1 := (mul_one _).symm
          _ ≤ cV * M ^ (γ + ((1 - t) * (sBar + 2) - 1)) :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          _ = M ^ γ * (cV * M ^ ((1 - t) * (sBar + 2) - 1)) := by
              rw [Real.rpow_add hM_pos]; ring
      have hmul := mul_le_mul_of_nonneg_left hvar (Real.rpow_nonneg hM_pos.le γ)
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hlow.trans hmul)

/-- **Theorem 3** (`\label{theo3}`, lines 1140–1145), arbitrary zero-mean variance-`σ ^ 2`
noise-law witness form: for any `-1 ≤ sBar ≤ 0 ≤ s` (`sBar < s`), `σ > 0`, `0 < A ≤ 1 / 2`, and
`0 < t < 1`, there exists `c > 0` independent of `m` and of every noise distribution `ν : Measure ℝ`
with `E[ν] = 0` and `E[x^2] = σ^2` such that for every `m ≥ 1` and every such `ν`, some strictly
positive decreasing `ρ` on `ℕ` and unit `u ∈ V_{P_ρ}^s` satisfy the lower bound under
`consProductMeasure ρ ν`. -/
theorem lower_bound_theorem3_cons {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] (b : HilbertBasis ℕ ℝ V)
    {sBar s σ A t : ℝ} (hsBar_lo : -1 ≤ sBar) (hsBar_hi : sBar ≤ 0) (hs0 : 0 ≤ s)
    (hs_lt : sBar < s) (hσ : 0 < σ) (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ c > 0, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      MemLp (id : ℝ → ℝ) 2 ν → (∫ x : ℝ, x ∂ν = 0) → (∫ x : ℝ, x ^ 2 ∂ν = σ ^ 2) →
      ∀ m : ℕ, 1 ≤ m →
        ∃ (ρ : Measure ℕ) (_ : IsProbabilityMeasure ρ),
          (∀ i : ℕ, 0 < ρ.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
          ∃ u : V,
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 ∧
            c ≤ ((m : ℝ) + 1) ^ min ((s - sBar) / (2 + s)) (2 / (sBar + 4)) *
              ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
                  (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
                  (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
                    (fun k ↦ consSamples b u consIdx consNoise k ω₀) m)) ^ 2
                ∂(consProductMeasure ρ ν) := by
  obtain ⟨c, hc, hproc⟩ :=
    lower_bound_theorem3_cons_process (Ω₀ := ℕ → ℕ × ℝ) b hsBar_lo hsBar_hi hs0 hs_lt hσ
      hA0 hA1 ht0 ht1
  refine ⟨c, hc, fun ν _ hν_lp hν_mean hν_var m hm ↦ ?_⟩
  exact hproc (fun ρ ↦ consProductMeasure ρ ν)
    (fun ρ _ ↦ isProbabilityMeasure_consProductMeasure ρ ν) (fun _ ↦ consIdx) (fun _ ↦ consNoise)
    (fun _ ↦ measurable_consIdx) (fun ρ _ ↦ hasLaw_consIdx_consProductMeasure ρ ν)
    (fun _ ↦ measurable_consNoise) (fun ρ _ ↦ memLp_consNoise_consProductMeasure ρ ν hν_lp)
    (fun ρ _ ↦ integral_consNoise_consProductMeasure ρ ν hν_mean)
    (fun ρ _ ↦ integral_consNoise_sq_consProductMeasure ρ ν hν_var)
    (fun ρ _ ↦ iIndepFun_consPair_consProductMeasure ρ ν)
    (fun ρ _ ↦ indepFun_consIdx_consNoise_consProductMeasure ρ ν) m hm

private lemma cons_expectation_sq_uniform_le {V Ω₀ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀]
    (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    {sBar s A t σ : ℝ}
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P)
    (hsBar_hi : sBar ≤ 0) (hs_lt : sBar < s)
    (hA0 : 0 < A) (hA1 : A ≤ 1 / 2) (ht0 : 0 < t) (ht1 : t < 1) {u : V}
    (hu_mem : (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u)
    (hu_norm : (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1) (m : ℕ) :
    ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
        (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
        (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂P ≤
      2 + σ ^ 2 * A ^ 2 * ((m : ℝ) + 1) ^ (1 - 2 * t) := by
  set M : ℝ := (m : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have htsum := integral_spectralScaleNorm_sq_eq_tsum b A t u
    (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ hsBar_hi
    hidx_meas hnoise_meas hnoise_mem m
  have hsum := summable_integral_coord_onlineErr_sq b A t u (ρ := ρ) hsBar_hi hidx_meas
    hnoise_meas hnoise_mem m
  have hbias_sum : Summable fun i : ℕ ↦ (ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2 := by
    have hm := (memSpectralScale_consFeatureMap_iff b ρ
      (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ s u).mp
      hu_mem
    rw [b.memHilbertScale_def] at hm
    refine hm.congr fun i ↦ ?_
    rw [Real.inv_rpow (hρ i).le, ← Real.rpow_neg (hρ i).le, show -(2 * (s / 2)) = -s by ring]
  have hbias_tsum : ∑' i : ℕ, (ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2 = 1 := by
    rw [← spectralScaleNorm_consFeatureMap_sq_eq_tsum b ρ
      (isWeaklyMeasurableFeature_consFeatureMap b) (isBoundedFeature_consFeatureMap b) hρ s u,
      hu_norm, one_pow]
  obtain ⟨hρ_sum, hρ_tsum⟩ := summable_measureReal_singleton ρ
  let g1 : ℕ → ℝ := fun i ↦ 2 * ((ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2)
  let g2 : ℕ → ℝ := fun i ↦ σ ^ 2 * A ^ 2 * M ^ (1 - 2 * t) * ρ.real {i}
  have hmode : ∀ i : ℕ, (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b)
      regParam (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2
      ∂P ≤ g1 i + g2 i := by
    intro i
    have hρi_pos : 0 < ρ.real {i} := hρ i
    have hρi_le : ρ.real {i} ≤ 1 := by
      calc ρ.real {i} ≤ ρ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    have hsq_le := integral_coord_onlineErr_sq_le b hA0.le (by linarith : A ≤ 1) ht0.le σ u
      hidx_meas hidx_law hnoise_meas hnoise_mem hnoise_mean hnoise_var hpair_indep
      hidx_noise_indep i m
    have hAa : A * ρ.real {i} ≤ 1 := by nlinarith
    have hsum_b : ∑ k ∈ Finset.range (m + 1),
        prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k ≤ M ^ 2 := by
      calc ∑ k ∈ Finset.range (m + 1),
            prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k
          ≤ ∑ k ∈ Finset.range (m + 1), prodPi A t (ρ.real {i}) k m * M :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              ((sumProdPi_le_add_one hA0.le (by linarith) ht0.le hρi_pos.le hρi_le k).trans
                (by
                  have hk_le : (k : ℝ) ≤ m := by
                    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                  dsimp [M]; linarith))
              (prodPi_nonneg hA0.le ht0.le hρi_pos.le hAa k m)
        _ = sumProdPi A t (ρ.real {i}) m * M := by rw [← Finset.sum_mul, sumProdPi_def]
        _ ≤ M * M := mul_le_mul_of_nonneg_right
            (sumProdPi_le_add_one hA0.le (by linarith) ht0.le hρi_pos.le hρi_le m) hM_pos.le
        _ = M ^ 2 := (sq M).symm
    have hsum_v := sum_stepParam_sq_prodPi_le_small hA0.le (by linarith) ht0.le ht1.le
      hρi_pos.le hρi_le m
    have hρ_sb : (ρ.real {i}) ^ (-sBar) ≤ 1 :=
      Real.rpow_le_one hρi_pos.le hρi_le (neg_nonneg.mpr hsBar_hi)
    have hρ_ssb : (ρ.real {i}) ^ (s - sBar) ≤ 1 :=
      Real.rpow_le_one hρi_pos.le hρi_le (sub_pos.mpr hs_lt).le
    have h1 := mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hρi_pos.le (-sBar))
    have hM_inv2 : M ^ (-2 : ℤ) * M ^ 2 = 1 := by
      rw [show M ^ (-2 : ℤ) = (M ^ 2)⁻¹ by norm_num [zpow_neg],
        inv_mul_cancel₀ (pow_ne_zero 2 hM_pos.ne')]
    have hM_12t : M ^ (-2 : ℤ) * M ^ (3 - 2 * t) = M ^ (1 - 2 * t) := by
      rw [show M ^ (-2 : ℤ) = M ^ (-2 : ℝ) by norm_num, ← Real.rpow_add hM_pos]; congr 1; ring
    have hρ_split : (ρ.real {i}) ^ (-sBar) = (ρ.real {i}) ^ (s - sBar) * (ρ.real {i}) ^ (-s) := by
      rw [← Real.rpow_add hρi_pos]; congr 1; ring
    have hb_le : (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (2 * (b.repr u i) ^ 2 *
        ∑ k ∈ Finset.range (m + 1), prodPi A t (ρ.real {i}) k m *
          sumProdPi A t (ρ.real {i}) k)) ≤ g1 i := by
      calc (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (2 * (b.repr u i) ^ 2 *
              ∑ k ∈ Finset.range (m + 1), prodPi A t (ρ.real {i}) k m *
                sumProdPi A t (ρ.real {i}) k))
          ≤ (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (2 * (b.repr u i) ^ 2 * M ^ 2)) := by gcongr
        _ = 2 * ((ρ.real {i}) ^ (s - sBar) * ((ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2)) *
              (M ^ (-2 : ℤ) * M ^ 2) := by rw [hρ_split]; ring
        _ = 2 * ((ρ.real {i}) ^ (s - sBar) * ((ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2)) := by
            rw [hM_inv2, mul_one]
        _ ≤ 2 * (1 * ((ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2)) := by gcongr
        _ = g1 i := by dsimp only [g1]; ring
    have hv_le : (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 *
        ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
          prodPi A t (ρ.real {i}) (k + 1) m)) ≤ g2 i := by
      calc (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 *
              ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                prodPi A t (ρ.real {i}) (k + 1) m))
          ≤ (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 *
              (A ^ 2 * M ^ (3 - 2 * t)))) := by gcongr
        _ = (ρ.real {i}) ^ (-sBar) * (σ ^ 2 * A ^ 2 * (M ^ (-2 : ℤ) * M ^ (3 - 2 * t)) *
              ρ.real {i}) := by ring
        _ = (ρ.real {i}) ^ (-sBar) * g2 i := by rw [hM_12t]
        _ ≤ 1 * g2 i := mul_le_mul_of_nonneg_right hρ_sb (by dsimp only [g2]; positivity)
        _ = g2 i := one_mul _
    calc (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
            (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2
            ∂P
        ≤ (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (2 * (b.repr u i) ^ 2 *
              ∑ k ∈ Finset.range (m + 1), prodPi A t (ρ.real {i}) k m *
                sumProdPi A t (ρ.real {i}) k) +
            M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m)) := by
          linarith [h1]
      _ = (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (2 * (b.repr u i) ^ 2 *
              ∑ k ∈ Finset.range (m + 1), prodPi A t (ρ.real {i}) k m *
                sumProdPi A t (ρ.real {i}) k)) +
            (ρ.real {i}) ^ (-sBar) * (M ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m)) := by
          ring
      _ ≤ g1 i + g2 i := add_le_add hb_le hv_le
  have hle_sum := hsum.tsum_le_tsum hmode ((hbias_sum.mul_left 2).add (hρ_sum.mul_left _))
  rw [(hbias_sum.mul_left 2).tsum_add (hρ_sum.mul_left _)] at hle_sum
  rw [htsum]
  calc ∑' i : ℕ, (ρ.real {i}) ^ (-sBar) * ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
          (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P
      ≤ ∑' i : ℕ, g1 i + ∑' i : ℕ, g2 i := hle_sum
    _ = 2 + σ ^ 2 * A ^ 2 * M ^ (1 - 2 * t) := by
        dsimp only [g1, g2]
        rw [tsum_mul_left, tsum_mul_left, hbias_tsum, hρ_tsum, mul_one, mul_one]

/-- **Theorem 3** (`\label{theo3}`, lines 1140–1145), literal double-supremum form over
arbitrary `ρ`-indexed i.i.d. zero-mean variance-`σ ^ 2` noise process families. -/
theorem lower_bound_theorem3_cons_sSup_process {V Ω₀ : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V] [MeasurableSpace Ω₀]
    (b : HilbertBasis ℕ ℝ V) {sBar s σ A t : ℝ} (hsBar_lo : -1 ≤ sBar) (hsBar_hi : sBar ≤ 0)
    (hs0 : 0 ≤ s) (hs_lt : sBar < s) (hσ : 0 < σ) (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ c > 0, ∀ (P : (ρ : Measure ℕ) → Measure Ω₀),
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], IsProbabilityMeasure (P ρ)) →
      ∀ (samplesIdx : (ρ : Measure ℕ) → ℕ → Ω₀ → ℕ)
      (samplesNoise : (ρ : Measure ℕ) → ℕ → Ω₀ → ℝ),
      (∀ (ρ : Measure ℕ), ∀ k, Measurable (samplesIdx ρ k)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], ∀ k, HasLaw (samplesIdx ρ k) ρ (P ρ)) →
      (∀ (ρ : Measure ℕ), ∀ k, Measurable (samplesNoise ρ k)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], ∀ k, MemLp (samplesNoise ρ k) 2 (P ρ)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], ∀ k, ∫ ω₀, samplesNoise ρ k ω₀ ∂(P ρ) = 0) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
        ∀ k, ∫ ω₀, (samplesNoise ρ k ω₀) ^ 2 ∂(P ρ) = σ ^ 2) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
        iIndepFun (fun k ω₀ ↦ (samplesIdx ρ k ω₀, samplesNoise ρ k ω₀)) (P ρ)) →
      (∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ],
        ∀ k, IndepFun (samplesIdx ρ k) (samplesNoise ρ k) (P ρ)) →
      ∀ m : ℕ, 1 ≤ m →
        c ≤ sSup { val : ℝ | ∃ (ρ : Measure ℕ) (_ : IsProbabilityMeasure ρ),
          (∀ i : ℕ, 0 < ρ.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
          val = sSup { x : ℝ | ∃ u : V,
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 ∧
            x = ((m : ℝ) + 1) ^ min ((s - sBar) / (2 + s)) (2 / (sBar + 4)) *
              ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
                  (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
                  (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
                    (fun k ↦ consSamples b u (samplesIdx ρ) (samplesNoise ρ) k ω₀) m)) ^ 2
                ∂(P ρ) } } := by
  obtain ⟨c, hc, hwit⟩ :=
    lower_bound_theorem3_cons_process (Ω₀ := Ω₀) b hsBar_lo hsBar_hi hs0 hs_lt hσ hA0 hA1 ht0 ht1
  refine ⟨c, hc, fun P hprobP samplesIdx samplesNoise hidx_m hidx_l hnoise_m hnoise_lp hnoise_0
    hnoise_sq hpair hidx_n m hm ↦ ?_⟩
  obtain ⟨ρ, hprob, hρ_pos, hρ_anti, u, hu_mem, hu_norm, hc_le⟩ :=
    hwit P hprobP samplesIdx samplesNoise hidx_m hidx_l hnoise_m hnoise_lp hnoise_0 hnoise_sq hpair
      hidx_n m hm
  let := hprob
  let := hprobP ρ
  set M : ℝ := (m : ℝ) + 1
  set γ : ℝ := min ((s - sBar) / (2 + s)) (2 / (sBar + 4))
  set B : ℝ := M ^ γ * (2 + σ ^ 2 * A ^ 2 * M ^ (1 - 2 * t))
  let valFn (ρ' : Measure ℕ) [IsProbabilityMeasure ρ'] (u' : V) : ℝ := M ^ γ * ∫ ω₀,
    ((covOp (consFeatureMap b) ρ' (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
      (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u'
        (fun k ↦ consSamples b u' (samplesIdx ρ') (samplesNoise ρ') k ω₀) m)) ^ 2 ∂(P ρ')
  let innerSet (ρ' : Measure ℕ) [IsProbabilityMeasure ρ'] : Set ℝ := { x : ℝ | ∃ u' : V,
    (covOp (consFeatureMap b) ρ' (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u' ∧
    (covOp (consFeatureMap b) ρ' (isWeaklyMeasurableFeature_consFeatureMap b)
      (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u' = 1 ∧ x = valFn ρ' u' }
  have hub : ∀ (ρ' : Measure ℕ) [IsProbabilityMeasure ρ'], (∀ i : ℕ, 0 < ρ'.real {i}) →
      ∀ x ∈ innerSet ρ', x ≤ B := fun ρ' hprob' hρ' x hx ↦ by
    let := hprob'
    let := hprobP ρ'
    rcases hx with ⟨u', hu'_mem, hu'_norm, rfl⟩
    exact mul_le_mul_of_nonneg_left (cons_expectation_sq_uniform_le b ρ' hρ' (hidx_m ρ')
      (hidx_l ρ') (hnoise_m ρ') (hnoise_lp ρ') (hnoise_0 ρ') (hnoise_sq ρ') (hpair ρ')
      (hidx_n ρ') hsBar_hi hs_lt hA0 hA1 ht0 ht1 hu'_mem hu'_norm m)
      (Real.rpow_nonneg (by positivity) γ)
  have hinner_bdd : ∀ (ρ' : Measure ℕ) [IsProbabilityMeasure ρ'], (∀ i : ℕ, 0 < ρ'.real {i}) →
      BddAbove (innerSet ρ') := fun ρ' _ hρ' ↦ ⟨B, fun x hx ↦ hub ρ' hρ' x hx⟩
  have houter_bdd : BddAbove { val : ℝ | ∃ (ρ' : Measure ℕ) (_ : IsProbabilityMeasure ρ'),
      (∀ i : ℕ, 0 < ρ'.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ'.real {i}) ∧
      val = sSup (innerSet ρ') } := ⟨B, by
    rintro val ⟨ρ', hprob', hρ', _, rfl⟩
    let u0 : V := (ρ'.real {0}) ^ (s / 2) • b 0
    obtain ⟨hu0_mem, hu0_norm⟩ := unit_scale_basis_zero b ρ' hρ' s
    exact csSup_le ⟨_, ⟨u0, hu0_mem, hu0_norm, rfl⟩⟩ fun x hx ↦ hub ρ' hρ' x hx⟩
  have h1 : valFn ρ u ≤ sSup (innerSet ρ) :=
    le_csSup (hinner_bdd ρ hρ_pos) ⟨u, hu_mem, hu_norm, rfl⟩
  have h2 : sSup (innerSet ρ) ≤ sSup { val : ℝ | ∃ (ρ' : Measure ℕ) (_ : IsProbabilityMeasure ρ'),
      (∀ i : ℕ, 0 < ρ'.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ'.real {i}) ∧
      val = sSup (innerSet ρ') } := le_csSup houter_bdd ⟨ρ, hprob, hρ_pos, hρ_anti, rfl⟩
  dsimp only [valFn, innerSet, M, γ] at h1 h2
  exact hc_le.trans (h1.trans h2)

/-- **Theorem 3** (`\label{theo3}`, lines 1140–1145), literal double-supremum form over every
zero-mean variance-`σ ^ 2` noise distribution `ν : Measure ℝ` with `consProductMeasure ρ ν`. -/
theorem lower_bound_theorem3_cons_sSup {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] (b : HilbertBasis ℕ ℝ V)
    {sBar s σ A t : ℝ} (hsBar_lo : -1 ≤ sBar) (hsBar_hi : sBar ≤ 0) (hs0 : 0 ≤ s)
    (hs_lt : sBar < s) (hσ : 0 < σ) (hA0 : 0 < A) (hA1 : A ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ c > 0, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      MemLp (id : ℝ → ℝ) 2 ν → (∫ x : ℝ, x ∂ν = 0) → (∫ x : ℝ, x ^ 2 ∂ν = σ ^ 2) →
      ∀ m : ℕ, 1 ≤ m →
        c ≤ sSup { val : ℝ | ∃ (ρ : Measure ℕ) (_ : IsProbabilityMeasure ρ),
          (∀ i : ℕ, 0 < ρ.real {i}) ∧ Antitone (fun i : ℕ ↦ ρ.real {i}) ∧
          val = sSup { x : ℝ | ∃ u : V,
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).MemSpectralScale s u ∧
            (covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
              (isBoundedFeature_consFeatureMap b)).spectralScaleNorm s u = 1 ∧
            x = ((m : ℝ) + 1) ^ min ((s - sBar) / (2 + s)) (2 / (sBar + 4)) *
              ∫ ω₀, ((covOp (consFeatureMap b) ρ (isWeaklyMeasurableFeature_consFeatureMap b)
                  (isBoundedFeature_consFeatureMap b)).spectralScaleNorm sBar
                  (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
                    (fun k ↦ consSamples b u consIdx consNoise k ω₀) m)) ^ 2
                ∂(consProductMeasure ρ ν) } } := by
  obtain ⟨c, hc, hproc⟩ :=
    lower_bound_theorem3_cons_sSup_process (Ω₀ := ℕ → ℕ × ℝ) b hsBar_lo hsBar_hi hs0 hs_lt hσ
      hA0 hA1 ht0 ht1
  refine ⟨c, hc, fun ν _ hν_lp hν_mean hν_var m hm ↦ ?_⟩
  exact hproc (fun ρ ↦ consProductMeasure ρ ν)
    (fun ρ _ ↦ isProbabilityMeasure_consProductMeasure ρ ν) (fun _ ↦ consIdx) (fun _ ↦ consNoise)
    (fun _ ↦ measurable_consIdx) (fun ρ _ ↦ hasLaw_consIdx_consProductMeasure ρ ν)
    (fun _ ↦ measurable_consNoise) (fun ρ _ ↦ memLp_consNoise_consProductMeasure ρ ν hν_lp)
    (fun ρ _ ↦ integral_consNoise_consProductMeasure ρ ν hν_mean)
    (fun ρ _ ↦ integral_consNoise_sq_consProductMeasure ρ ν hν_var)
    (fun ρ _ ↦ iIndepFun_consPair_consProductMeasure ρ ν)
    (fun ρ _ ↦ indepFun_consIdx_consNoise_consProductMeasure ρ ν) m hm

end Theorem3LowerBound

end Papers.arxiv_2309_07779
