/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Daras, Kulin Shah, Yuval Dagan,
   Aravind Gollakota, Alexandros G. Dimakis, Adam Klivans, "Ambient Diffusion: Learning Clean
   Distributions from Corrupted Data", arXiv:2305.19256 (v1), https://arxiv.org/abs/2305.19256.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19256.MinimizerTheorem
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Concrete Noise Models: Random Inpainting and Gaussian Measurements (Corollaries 1 & 2)

This module formalizes Corollaries 1 and 2 (`\label{cor:inpainting}` and `\label{cor:gaussian}`)
from Appendix A.1 of Daras, Shah, Dagan, Gollakota, Dimakis, and Klivans,
*Ambient Diffusion: Learning Clean Distributions from Corrupted Data* (`arXiv:2305.19256v1`).

## Main declarations

- `Papers.arxiv_2305_19256.inpaintingJointMeasure`, `inpaintingCondGram_eq`,
  `inpaintingCondGram_posDef`, and `ambientCorruptedObjective_unique_minimizer_inpainting`:
  **Corollary 1**. For diagonal Bernoulli inpainting
  `A_{ii} ~ Ber(1 - p)` (`0 < p < 1`) and further Bernoulli erasure `Ã_{ii} = A_{ii} · Ber(1 - δ)`
  (`0 < δ ≤ 1`), `𝔼_{A | Ã}[Aᵀ A]` is diagonal with entries `1` where `Ã_{ii} = 1` and
  `q = (1 - p) δ / ((1 - p) δ + p) > 0` where `Ã_{ii} = 0`, hence positive definite on the
  support of `Ã`, making `optimalRestorer` the unique minimizer.
- `Papers.arxiv_2305_19256.gaussianZeroLastRowJointMeasure`,
  `gaussianZeroLastRowCondGram_ae_eq`, `gaussianZeroLastRowCondGram_posDef`, and
  `ambientCorruptedObjective_unique_minimizer_gaussian`: **Corollary 2**.
  For `m ≥ 1` i.i.d. standard Gaussian measurement rows `A ∈ ℝ^{m × n}` and `Ã` obtained by
  zeroing out the last row of `A`, `𝔼_{A | Ã}[Aᵀ A] = Ãᵀ Ã + I_n` almost surely, which is
  symmetric positive definite, making `optimalRestorer` the unique minimizer.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace

@[expose] public section

namespace Papers.arxiv_2305_19256

section InpaintingModel

/-- Diagonal `{0, 1}` mask matrix associated to a Boolean indicator vector `v : Fin n → Bool`. -/
def diagBoolMatrix {n : ℕ} (v : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if v i then (1 : ℝ) else 0

@[simp]
theorem diagBoolMatrix_apply {n : ℕ} (v : Fin n → Bool) (i j : Fin n) :
    diagBoolMatrix v i j = if i = j then (if v i then (1 : ℝ) else 0) else 0 := by
  simp [diagBoolMatrix, Matrix.diagonal_apply]

@[simp]
theorem diagBoolMatrix_transpose {n : ℕ} (v : Fin n → Bool) :
    (diagBoolMatrix v)ᵀ = diagBoolMatrix v := by
  ext i j
  simp only [diagBoolMatrix, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

theorem diagBoolMatrix_transpose_mul_self {n : ℕ} (v : Fin n → Bool) :
    (diagBoolMatrix v)ᵀ * diagBoolMatrix v = diagBoolMatrix v := by
  rw [diagBoolMatrix_transpose]
  ext i j
  simp only [diagBoolMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem diagBoolMatrix_injective {n : ℕ} :
    Function.Injective (diagBoolMatrix (n := n)) := by
  intro u v h
  ext i
  have hi : diagBoolMatrix u i i = diagBoolMatrix v i i := congrFun (congrFun h i) i
  simp only [diagBoolMatrix_apply, ↓reduceIte] at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- Single-coordinate joint probability mass for the Bernoulli cascade
`A_{ii} ~ Ber(1 - p)`, `Ã_{ii} = A_{ii} · Ber(1 - δ)`. -/
def inpaintingCoordWeight (p δ : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => p
  | false, true => 0
  | true, false => (1 - p) * δ
  | true, true => (1 - p) * (1 - δ)

theorem inpaintingCoordWeight_nonneg {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a b : Bool) :
    0 ≤ inpaintingCoordWeight p δ a b := by
  cases a <;> cases b <;> simp only [inpaintingCoordWeight]
  · exact hp0
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr hp1) hδ0
  · exact mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hδ1)

theorem inpaintingCoordWeight_sum_one (p δ : ℝ) :
    ∑ ab : Bool × Bool, inpaintingCoordWeight p δ ab.1 ab.2 = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, inpaintingCoordWeight]
  ring

/-- Product joint probability mass over all `n` coordinates for `(A, Ã)`. -/
def inpaintingJointWeight (n : ℕ) (p δ : ℝ) (ab : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  ∏ i : Fin n, inpaintingCoordWeight p δ (ab.1 i) (ab.2 i)

theorem inpaintingJointWeight_nonneg {n : ℕ} {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ab : (Fin n → Bool) × (Fin n → Bool)) :
    0 ≤ inpaintingJointWeight n p δ ab :=
  Finset.prod_nonneg fun i _ ↦ inpaintingCoordWeight_nonneg hp0 hp1 hδ0 hδ1 (ab.1 i) (ab.2 i)

theorem inpaintingJointWeight_sum_one (n : ℕ) (p δ : ℝ) :
    ∑ ab : (Fin n → Bool) × (Fin n → Bool), inpaintingJointWeight n p δ ab = 1 := by
  have hprod :
      (∏ _i : Fin n, ∑ x : Bool × Bool, inpaintingCoordWeight p δ x.1 x.2) =
        ∑ ab : (Fin n → Bool) × (Fin n → Bool), inpaintingJointWeight n p δ ab := by
    rw [Fintype.prod_sum]
    refine Finset.sum_bij (fun f _ ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ _ f₂ _ h ↦ ?_)
      (fun ab _ ↦ ⟨fun i ↦ (ab.1 i, ab.2 i), Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
    ext i
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i
  rw [← hprod]
  simp [inpaintingCoordWeight_sum_one]

/-- Finite atomic joint measure on `(Fin n → Bool) × (Fin n → Bool)` for the Bernoulli
inpainting model. -/
noncomputable def inpaintingBoolMeasure (n : ℕ) (p δ : ℝ) :
    Measure ((Fin n → Bool) × (Fin n → Bool)) :=
  Measure.sum fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
    ENNReal.ofReal (inpaintingJointWeight n p δ ab) • Measure.dirac ab

theorem isProbabilityMeasure_inpaintingBoolMeasure (n : ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (inpaintingBoolMeasure n p δ) where
  measure_univ := by
    simp only [inpaintingBoolMeasure, Measure.sum_apply _ MeasurableSet.univ,
      smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ab _ ↦ inpaintingJointWeight_nonneg hp0 hp1 hδ0 hδ1 ab),
      inpaintingJointWeight_sum_one, ENNReal.ofReal_one]

theorem measurable_diagBoolMatrix {n : ℕ} :
    Measurable (diagBoolMatrix (n := n)) :=
  Measurable.of_discrete

/-- Joint matrix distribution `P_{A, Ã}` for the diagonal Bernoulli inpainting model
(`cor:inpainting`). -/
noncomputable def inpaintingJointMeasure (n : ℕ) (p δ : ℝ) :
    Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  (inpaintingBoolMeasure n p δ).map fun ab ↦ (diagBoolMatrix ab.1, diagBoolMatrix ab.2)

theorem isProbabilityMeasure_inpaintingJointMeasure (n : ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (inpaintingJointMeasure n p δ) where
  measure_univ := by
    have : IsProbabilityMeasure (inpaintingBoolMeasure n p δ) :=
      isProbabilityMeasure_inpaintingBoolMeasure n hp0 hp1 hδ0 hδ1
    have hφ : Measurable (fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
        (diagBoolMatrix ab.1, diagBoolMatrix ab.2)) := Measurable.of_discrete
    rw [inpaintingJointMeasure, Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]

/-- Posterior probability `q = Pr(A_{ii} = 1 | Ã_{ii} = 0) = (1 - p) δ / ((1 - p) δ + p)`
appearing in the proof of Corollary 1 (`cor:inpainting`). -/
noncomputable def inpaintingPosteriorProb (p δ : ℝ) : ℝ :=
  ((1 - p) * δ) / ((1 - p) * δ + p)

theorem inpaintingPosteriorProb_pos {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) :
    0 < inpaintingPosteriorProb p δ := by
  unfold inpaintingPosteriorProb
  have hnum : 0 < (1 - p) * δ := mul_pos (sub_pos.mpr hp1) hδ0
  exact div_pos hnum (by linarith)

private lemma dirac_restrict_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (U : Set α) [Decidable (a ∈ U)] :
    (Measure.dirac a).restrict U = if a ∈ U then Measure.dirac a else 0 := by
  ext T hT
  by_cases ha : a ∈ U
  · simp only [ha, ↓reduceIte, Measure.restrict_apply hT, Measure.dirac_apply' _ hT]
    by_cases haT : a ∈ T
    · simp [ha, haT]
    · simp [haT]
  · simp only [ha, ↓reduceIte, Measure.restrict_apply hT, FunLike.coe_zero, Pi.zero_apply]
    have haTU : a ∉ T ∩ U := fun h ↦ ha h.2
    rw [Measure.dirac_apply]
    simp [haTU]

private lemma isFiniteMeasure_finset_sum {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_fin : IsFiniteMeasure (μ a) := hμ a (Finset.mem_insert_self a s)
    have hs_fin : IsFiniteMeasure (∑ i ∈ s, μ i) :=
      ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
    infer_instance

private lemma setIntegral_inpaintingJointMeasure {n : ℕ} {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)}
    (hS : MeasurableSet S)
    (f : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hf : AEStronglyMeasurable f (inpaintingJointMeasure n p δ)) :
    ∫ q in S, f q ∂(inpaintingJointMeasure n p δ) =
      ∑ ab : (Fin n → Bool) × (Fin n → Bool),
        let := Classical.propDecidable ((diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∈ S)
        if (diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∈ S then
          inpaintingJointWeight n p δ ab * f (diagBoolMatrix ab.1, diagBoolMatrix ab.2)
        else 0 := by
  classical
  let φ : (Fin n → Bool) × (Fin n → Bool) →
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
    fun ab ↦ (diagBoolMatrix ab.1, diagBoolMatrix ab.2)
  have hφ : Measurable φ := Measurable.of_discrete
  rw [inpaintingJointMeasure, setIntegral_map hS hf hφ.aemeasurable]
  have hsum_eq : inpaintingBoolMeasure n p δ =
      ∑ ab : (Fin n → Bool) × (Fin n → Bool),
        ENNReal.ofReal (inpaintingJointWeight n p δ ab) • Measure.dirac ab :=
    Measure.sum_fintype _
  have hfin : ∀ (s : Finset ((Fin n → Bool) × (Fin n → Bool)))
      (μ : (Fin n → Bool) × (Fin n → Bool) → Measure ((Fin n → Bool) × (Fin n → Bool))),
      (∀ ab ∈ s, IsFiniteMeasure (μ ab)) →
      ∫ ab, f (φ ab) ∂((∑ ab ∈ s, μ ab).restrict (φ ⁻¹' S)) =
        ∑ ab ∈ s, ∫ ab', f (φ ab') ∂((μ ab).restrict (φ ⁻¹' S)) := by
    intro s μ hμ
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_fin : IsFiniteMeasure (μ a) := hμ a (Finset.mem_insert_self a s)
      have hs_fin : IsFiniteMeasure (∑ b ∈ s, μ b) :=
        isFiniteMeasure_finset_sum s μ fun b hb ↦ hμ b (Finset.mem_insert_of_mem hb)
      rw [Finset.sum_insert ha, Measure.restrict_add,
        integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        Finset.sum_insert ha, ih (fun b hb ↦ hμ b (Finset.mem_insert_of_mem hb))]
  rw [hsum_eq, hfin Finset.univ _ (fun ab _ ↦ ⟨by simp⟩)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Measure.restrict_smul, dirac_restrict_eq]
  by_cases hab : ab ∈ φ ⁻¹' S
  · have hab' : (diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∈ S := hab
    simp only [hab, hab', ↓reduceIte, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inpaintingJointWeight_nonneg hp0 hp1 hδ0 hδ1 ab), smul_eq_mul, φ]
  · have hab' : (diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∉ S := hab
    simp only [hab, hab', ↓reduceIte, smul_zero, integral_zero_measure]

private lemma measureReal_inpaintingJointMeasure {n : ℕ} {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ)}
    (hS : MeasurableSet S) :
    (inpaintingJointMeasure n p δ).real S =
      ∑ ab : (Fin n → Bool) × (Fin n → Bool),
        let := Classical.propDecidable ((diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∈ S)
        if (diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∈ S then
          inpaintingJointWeight n p δ ab
        else 0 := by
  classical
  have : IsProbabilityMeasure (inpaintingJointMeasure n p δ) :=
    isProbabilityMeasure_inpaintingJointMeasure n hp0 hp1 hδ0 hδ1
  have h1 := setIntegral_inpaintingJointMeasure hp0 hp1 hδ0 hδ1 hS (fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const
  simpa [measureReal_def] using h1

private lemma integrable_inpaintingJointMeasure {n : ℕ} {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hf : AEStronglyMeasurable f (inpaintingJointMeasure n p δ)) :
    Integrable f (inpaintingJointMeasure n p δ) := by
  let φ : (Fin n → Bool) × (Fin n → Bool) →
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
    fun ab ↦ (diagBoolMatrix ab.1, diagBoolMatrix ab.2)
  have hφ : Measurable φ := Measurable.of_discrete
  have : IsProbabilityMeasure (inpaintingBoolMeasure n p δ) :=
    isProbabilityMeasure_inpaintingBoolMeasure n hp0 hp1 hδ0 hδ1
  rw [inpaintingJointMeasure, integrable_map_measure hf hφ.aemeasurable]
  exact Integrable.of_finite

/-- **Corollary 1 (`\label{cor:inpainting}` — Conditional Gram Matrix)**:
For any mask realization `Ã = diagBoolMatrix b` in the support of `Ã`, the conditional
second-moment matrix `𝔼_{A | Ã}[Aᵀ A]` equals the diagonal matrix with entry `1` where
`Ã_{ii} = 1` and `q = (1 - p) δ / ((1 - p) δ + p)` where `Ã_{ii} = 0`. -/
theorem inpaintingCondGram_eq {n : ℕ} {p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (b : Fin n → Bool)
    (hsupp : (inpaintingJointMeasure n p δ).snd {diagBoolMatrix b} ≠ 0) :
    condGram (inpaintingJointMeasure n p δ) (diagBoolMatrix b) =
      Matrix.diagonal fun i ↦
        if diagBoolMatrix b i i = 1 then (1 : ℝ) else inpaintingPosteriorProb p δ := by
  have : IsProbabilityMeasure (inpaintingJointMeasure n p δ) :=
    isProbabilityMeasure_inpaintingJointMeasure n hp0.le hp1.le hδ0.le hδ1
  let P := inpaintingJointMeasure n p δ
  let Ã := diagBoolMatrix b
  let S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) := {q | q.2 = Ã}
  have hmÃ_le :
      MeasurableSpace.comap
        (Prod.snd : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
        Matrix.instMeasurableSpace ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have hS_mÃ :
      MeasurableSet[MeasurableSpace.comap
        (Prod.snd : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
        Matrix.instMeasurableSpace] S := ⟨{Ã}, measurableSet_singleton Ã, rfl⟩
  have hS_meas : MeasurableSet S := hmÃ_le S hS_mÃ
  have hS_pos : 0 < P.real S := by
    have hsnd : P.snd {Ã} = P S := Measure.snd_apply (measurableSet_singleton Ã)
    have hne : P S ≠ 0 := hsnd ▸ hsupp
    exact ENNReal.toReal_pos hne (measure_ne_top P S)
  ext i j
  have hmeas_entry : Measurable (fun r : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (r.1ᵀ * r.1) i j) := by
    change Measurable (fun r : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      ∑ k : Fin n, r.1 k i * r.1 k j)
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact Measurable.mul
      (by fun_prop :
        Measurable fun r : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ r.1 k i)
      (by fun_prop :
        Measurable fun r : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ r.1 k j)
  have hint_ij : Integrable (fun r : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (r.1ᵀ * r.1) i j) P :=
    integrable_inpaintingJointMeasure hp0.le hp1.le hδ0.le hδ1 _ hmeas_entry.aestronglyMeasurable
  have hset_ce :
      ∫ q in S, (P[(fun r ↦ (r.1ᵀ * r.1) i j) |
        MeasurableSpace.comap
          (Prod.snd :
            Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
          Matrix.instMeasurableSpace] q : ℝ) ∂P =
      ∫ q in S, (q.1ᵀ * q.1) i j ∂P :=
    setIntegral_condExp hmÃ_le hint_ij hS_mÃ
  have hce_const : ∀ q ∈ S,
      (P[(fun r ↦ (r.1ᵀ * r.1) i j) |
        MeasurableSpace.comap
          (Prod.snd :
            Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
          Matrix.instMeasurableSpace] q : ℝ) = condGram P Ã i j := by
    intro q hq
    have hq2 : q.2 = Ã := hq
    rw [← hq2, ← condGram_apply_eq_condExp P q i j]
  have hlhs :
      ∫ q in S, (P[(fun r ↦ (r.1ᵀ * r.1) i j) |
        MeasurableSpace.comap
          (Prod.snd :
            Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
          Matrix.instMeasurableSpace] q : ℝ) ∂P =
      P.real S * condGram P Ã i j := by
    rw [setIntegral_congr_fun hS_meas hce_const, setIntegral_const, smul_eq_mul]
  have hS_mem_iff : ∀ ab : (Fin n → Bool) × (Fin n → Bool),
      ((diagBoolMatrix ab.1, diagBoolMatrix ab.2) ∈ S) ↔ ab.2 = b := by
    intro ab
    exact diagBoolMatrix_injective.eq_iff
  have hdenom : P.real S =
      ∏ k : Fin n,
        (inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k)) := by
    rw [measureReal_inpaintingJointMeasure hp0.le hp1.le hδ0.le hδ1 hS_meas]
    simp only [hS_mem_iff, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin n → Bool,
        (∑ c : Fin n → Bool, if c = b then inpaintingJointWeight n p δ (a, c) else 0) =
          inpaintingJointWeight n p δ (a, b) := fun a ↦ by simp
    simp_rw [hinner, inpaintingJointWeight]
    rw [← Fintype.prod_sum (f := fun k a ↦ inpaintingCoordWeight p δ a (b k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [add_comm]
  have hfac_ne_zero : ∀ k : Fin n,
      inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k) ≠ 0 := by
    intro k hk
    have h0 : P.real S = 0 := by
      rw [hdenom]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk
    linarith
  by_cases hij : i = j
  · subst hij
    have hnum : ∫ q in S, (q.1ᵀ * q.1) i i ∂P =
        ∏ k : Fin n, (if k = i then inpaintingCoordWeight p δ true (b i)
          else inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k)) := by
      rw [setIntegral_inpaintingJointMeasure hp0.le hp1.le hδ0.le hδ1 hS_meas _
        hmeas_entry.aestronglyMeasurable]
      simp only [hS_mem_iff, Fintype.sum_prod_type, diagBoolMatrix_transpose_mul_self,
        diagBoolMatrix_apply, ↓reduceIte]
      have hinner : ∀ a : Fin n → Bool,
          (∑ c : Fin n → Bool, if c = b then
            inpaintingJointWeight n p δ (a, c) * (if a i then (1 : ℝ) else 0) else 0) =
            (if a i then (1 : ℝ) else 0) * inpaintingJointWeight n p δ (a, b) := fun a ↦ by
        simp [mul_comm]
      simp_rw [hinner, inpaintingJointWeight]
      have hprod_factor : ∀ a : Fin n → Bool,
          (if a i then (1 : ℝ) else 0) * (∏ k : Fin n, inpaintingCoordWeight p δ (a k) (b k)) =
            ∏ k : Fin n, ((if k = i then (if a k then (1 : ℝ) else 0) else 1) *
              inpaintingCoordWeight p δ (a k) (b k)) := by
        intro a
        rw [Finset.prod_mul_distrib,
          Finset.prod_ite_eq' Finset.univ i (fun k ↦ if a k then (1 : ℝ) else 0)]
        simp
      simp_rw [hprod_factor]
      rw [← Fintype.prod_sum
        (f := fun k a ↦ (if k = i then if a = true then (1 : ℝ) else 0 else 1) *
          inpaintingCoordWeight p δ a (b k))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        simp
      · simp [hki, add_comm]
    have hratio : condGram P Ã i i =
        inpaintingCoordWeight p δ true (b i) /
          (inpaintingCoordWeight p δ false (b i) + inpaintingCoordWeight p δ true (b i)) := by
      have heq : P.real S * condGram P Ã i i = ∫ q in S, (q.1ᵀ * q.1) i i ∂P := by
        rw [← hlhs, hset_ce]
      rw [hdenom, hnum] at heq
      have hsplit_num :
          (∏ k : Fin n, (if k = i then inpaintingCoordWeight p δ true (b i)
            else inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k))) =
            inpaintingCoordWeight p δ true (b i) *
              ∏ k ∈ Finset.univ.erase i,
                (inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        refine congrArg _ (Finset.prod_congr rfl fun k hk ↦ ?_)
        simp [Finset.ne_of_mem_erase hk]
      have hsplit_den :
          (∏ k : Fin n,
              (inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k))) =
            (inpaintingCoordWeight p δ false (b i) + inpaintingCoordWeight p δ true (b i)) *
              ∏ k ∈ Finset.univ.erase i,
                (inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hsplit_num, hsplit_den] at heq
      have herase_ne :
          (∏ k ∈ Finset.univ.erase i,
            (inpaintingCoordWeight p δ false (b k) + inpaintingCoordWeight p δ true (b k))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hfac_ne_zero k
      have hcancel :
          (inpaintingCoordWeight p δ false (b i) + inpaintingCoordWeight p δ true (b i)) *
            condGram P Ã i i = inpaintingCoordWeight p δ true (b i) :=
        mul_right_cancel₀ herase_ne (by linarith)
      exact eq_div_of_mul_eq (hfac_ne_zero i) (by linarith)
    rw [hratio]
    simp only [diagBoolMatrix_apply, ↓reduceIte, Matrix.diagonal_apply]
    cases hbi : b i
    · simp [inpaintingCoordWeight, inpaintingPosteriorProb]
      ring
    · simp only [↓reduceIte, inpaintingCoordWeight, zero_add]
      have hne : (1 - p) * (1 - δ) ≠ 0 := by
        simpa [hbi, inpaintingCoordWeight] using hfac_ne_zero i
      exact div_self hne
  · have hnum_zero : ∫ q in S, (q.1ᵀ * q.1) i j ∂P = 0 := by
      rw [setIntegral_inpaintingJointMeasure hp0.le hp1.le hδ0.le hδ1 hS_meas _
        hmeas_entry.aestronglyMeasurable]
      refine Finset.sum_eq_zero fun ab _ ↦ ?_
      split_ifs
      · simp [Matrix.mul_apply, diagBoolMatrix_apply, hij]
      · rfl
    have heq : P.real S * condGram P Ã i j = 0 := by
      rw [← hlhs, hset_ce, hnum_zero]
    have hzero : condGram P Ã i j = 0 := (mul_eq_zero.mp heq).resolve_left (ne_of_gt hS_pos)
    rw [hzero]
    simp [hij]

/-- **Corollary 1 (`\label{cor:inpainting}` — Positive Definiteness)**:
For `0 < p < 1` and `0 < δ ≤ 1`, `condGram (inpaintingJointMeasure n p δ) Ã` is symmetric
positive definite for every `Ã` in the support of `Ã`. -/
theorem inpaintingCondGram_posDef {n : ℕ} {p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (b : Fin n → Bool)
    (hsupp : (inpaintingJointMeasure n p δ).snd {diagBoolMatrix b} ≠ 0) :
    (condGram (inpaintingJointMeasure n p δ) (diagBoolMatrix b)).PosDef := by
  rw [inpaintingCondGram_eq hp0 hp1 hδ0 hδ1 b hsupp]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  split_ifs
  · exact zero_lt_one
  · exact inpaintingPosteriorProb_pos hp0 hp1 hδ0

/-- **Corollary 1 (`\label{cor:inpainting}` — Unique Minimizer for Inpainting)**:
Under the diagonal Bernoulli inpainting noise model `inpaintingJointMeasure n p δ` with
`0 < p < 1` and `0 < δ ≤ 1`, an admissible predictor `h` minimizes `ambientCorruptedObjective`
if and only if `h(Ã, Ã xₜ) = 𝔼[x₀ | Ã xₜ, Ã]` almost surely. -/
theorem ambientCorruptedObjective_unique_minimizer_inpainting {n : ℕ} {p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀ₜ]
    (h : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissiblePredictor P₀ₜ (inpaintingJointMeasure n p δ) h)
    (hdiff_meas : Measurable (Function.uncurry
      (fun Ã y ↦ h Ã y - optimalRestorer P₀ₜ Ã y)))
    (hint_rhs : Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) ↦
      ⟪h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
        mulVecEuclid (condGram (inpaintingJointMeasure n p δ) ω.2.2)
          (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
            optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫)
      (P₀ₜ.prod (inpaintingJointMeasure n p δ))) :
    ambientCorruptedObjective (P₀ₜ.prod (inpaintingJointMeasure n p δ)) h ≤
        ambientCorruptedObjective (P₀ₜ.prod (inpaintingJointMeasure n p δ))
          (optimalRestorer P₀ₜ) ↔
      ∀ᵐ ω ∂(P₀ₜ.prod (inpaintingJointMeasure n p δ)),
        h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) =
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) := by
  let P := inpaintingJointMeasure n p δ
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_inpaintingJointMeasure n hp0.le hp1.le hδ0.le hδ1
  have hgram_posDef : ∀ᵐ q ∂P, (condGram P q.2).PosDef := by
    have hsupp_ae : ∀ᵐ q ∂P,
        q.2 ∈ {Ã | P.snd {Ã} ≠ 0} ∧ ∃ b : Fin n → Bool, q.2 = diagBoolMatrix b := by
      rw [ae_iff]
      have hsub : {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ |
          ¬ (q.2 ∈ {Ã | P.snd {Ã} ≠ 0} ∧ ∃ b, q.2 = diagBoolMatrix b)} ⊆
          (⋃ b ∈ {b : Fin n → Bool | P.snd {diagBoolMatrix b} = 0},
            Prod.snd ⁻¹' {diagBoolMatrix b}) ∪
          (Set.range (fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
            (diagBoolMatrix ab.1, diagBoolMatrix ab.2)))ᶜ := by
        intro q hq
        simp only [Set.mem_ofPred_eq, not_and, not_exists] at hq
        by_cases hmem : ∃ ab : (Fin n → Bool) × (Fin n → Bool),
            (diagBoolMatrix ab.1, diagBoolMatrix ab.2) = q
        · rcases hmem with ⟨ab, rfl⟩
          left
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨ab.2, ?_, rfl⟩
          by_contra hne
          exact hq hne ab.2 rfl
        · right
          exact hmem
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [measure_biUnion_null_iff (Set.toFinite _).countable]
        intro b hb
        simp only [Set.mem_ofPred_eq] at hb
        rw [← Measure.snd_apply (measurableSet_singleton _)]
        exact hb
      · change (inpaintingJointMeasure n p δ) _ = 0
        rw [inpaintingJointMeasure, Measure.map_apply Measurable.of_discrete
          (Set.toFinite _).measurableSet.compl]
        have hempty : (fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
            (diagBoolMatrix ab.1, diagBoolMatrix ab.2)) ⁻¹'
              (Set.range (fun ab : (Fin n → Bool) × (Fin n → Bool) ↦
                (diagBoolMatrix ab.1, diagBoolMatrix ab.2)))ᶜ = ∅ := by
          ext ab; simp
        simp [hempty]
    filter_upwards [hsupp_ae] with q ⟨hsupp, b, hqb⟩
    rw [hqb] at hsupp ⊢
    exact inpaintingCondGram_posDef hp0 hp1 hδ0 hδ1 b hsupp
  have hmeas_entry : ∀ i j : Fin n,
      Measurable (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        (q.1ᵀ * q.1) i j) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hint_gram : ∀ i j : Fin n, Integrable (fun q : Matrix (Fin n) (Fin n) ℝ ×
      Matrix (Fin n) (Fin n) ℝ ↦ (q.1ᵀ * q.1) i j) P := fun i j ↦
    integrable_inpaintingJointMeasure hp0.le hp1.le hδ0.le hδ1 _
      (hmeas_entry i j).aestronglyMeasurable
  have hint_f_gram : ∀ p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∀ i j : Fin n, Integrable (fun q : Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ ↦
        ((h q.2 (mulVecEuclid q.2 p₀.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p₀.2)) i *
          (h q.2 (mulVecEuclid q.2 p₀.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p₀.2)) j) *
          (q.1ᵀ * q.1) i j) P := by
    intro p₀ i j
    have hmeas_f : Measurable (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        h q.2 (mulVecEuclid q.2 p₀.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p₀.2)) :=
      hdiff_meas.comp (measurable_snd.prodMk
        (measurable_mulVecEuclid_uncurry.comp (measurable_snd.prodMk measurable_const)))
    refine integrable_inpaintingJointMeasure hp0.le hp1.le hδ0.le hδ1 _ ?_
    exact ((((EuclideanSpace.proj i).measurable.comp hmeas_f).mul
      ((EuclideanSpace.proj j).measurable.comp hmeas_f)).mul
      (hmeas_entry i j)).aestronglyMeasurable
  exact ambientCorruptedObjective_unique_minimizer P₀ₜ P h hadm hdiff_meas hgram_posDef
    hint_rhs hint_gram hint_f_gram

end InpaintingModel

section GaussianMeasurementModel

/-- Index of the last row in `Fin m` when `m ≥ 1` (`[NeZero m]`). -/
def lastRowIdx (m : ℕ) [NeZero m] : Fin m :=
  ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

/-- Zero out the last row of an `m × n` measurement matrix (`cor:gaussian`). -/
def zeroLastRow {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if r = lastRowIdx m then 0 else A r j

/-- Assemble an `m × n` matrix from its top `m - 1` rows (each in `EuclideanSpace ℝ (Fin n)`)
and its last row `v_last : EuclideanSpace ℝ (Fin n)`. -/
def assembleRows {m n : ℕ}
    (rows_top : Fin (m - 1) → EuclideanSpace ℝ (Fin n)) (v_last : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    if hr : r.1 < m - 1 then rows_top ⟨r.1, hr⟩ j else v_last j

theorem zeroLastRow_assembleRows {m n : ℕ} [NeZero m]
    (rows_top : Fin (m - 1) → EuclideanSpace ℝ (Fin n)) (v_last : EuclideanSpace ℝ (Fin n)) :
    zeroLastRow (assembleRows rows_top v_last) = assembleRows rows_top 0 := by
  ext r j
  simp only [zeroLastRow, assembleRows, Matrix.of_apply, lastRowIdx]
  split_ifs with h1 h2 h3
  · exfalso
    have hval : r.1 = m - 1 := congrArg Fin.val h1
    omega
  · rfl
  · rfl
  · exfalso
    have hlt : r.1 < m := r.2
    have hne : r.1 ≠ m - 1 := fun h ↦ h1 (Fin.ext h)
    omega

theorem assembleRows_transpose_mul_self {m n : ℕ} [NeZero m]
    (rows_top : Fin (m - 1) → EuclideanSpace ℝ (Fin n)) (v_last : EuclideanSpace ℝ (Fin n)) :
    (assembleRows rows_top v_last)ᵀ * assembleRows rows_top v_last =
      (assembleRows rows_top 0)ᵀ * assembleRows rows_top 0 +
        Matrix.of fun i j ↦ v_last i * v_last j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastRowIdx m)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastRowIdx m))]
  have hlast : ¬ (lastRowIdx m).1 < m - 1 := by simp [lastRowIdx]
  simp only [assembleRows, Matrix.of_apply]
  split_ifs
  simp only [PiLp.zero_apply, mul_zero, zero_add]
  rw [add_comm]
  refine congrArg (· + v_last i * v_last j) (Finset.sum_congr rfl fun r hr ↦ ?_)
  have hr_ne : r ≠ lastRowIdx m := Finset.ne_of_mem_erase hr
  have hr_lt : r.1 < m - 1 := by
    have hlt : r.1 < m := r.2
    have hne : r.1 ≠ m - 1 := fun h ↦ hr_ne (Fin.ext h)
    omega
  split_ifs
  rfl

theorem continuous_assembleRows {m n : ℕ} :
    Continuous (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      assembleRows p.1 p.2) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  simp only [assembleRows, Matrix.of_apply]
  split_ifs
  · exact (EuclideanSpace.proj j).continuous.comp ((continuous_apply _).comp continuous_fst)
  · exact (EuclideanSpace.proj j).continuous.comp continuous_snd

theorem measurable_assembleRows {m n : ℕ} :
    Measurable (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      assembleRows p.1 p.2) :=
  continuous_assembleRows.measurable

/-- Joint distribution `P_{A, Ã}` for the Gaussian measurement noise model (`cor:gaussian`),
where `A` has `m ≥ 1` i.i.d. standard Gaussian rows and `Ã` zeroes out the last row of `A`. -/
noncomputable def gaussianZeroLastRowJointMeasure (m n : ℕ) :
    Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :=
  ((Measure.pi fun _ : Fin (m - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
    fun p ↦ (assembleRows p.1 p.2, assembleRows p.1 0)

theorem isProbabilityMeasure_gaussianZeroLastRowJointMeasure (m n : ℕ) :
    IsProbabilityMeasure (gaussianZeroLastRowJointMeasure m n) where
  measure_univ := by
    have hφ : Measurable (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ (assembleRows p.1 p.2, assembleRows p.1 0)) :=
      measurable_assembleRows.prodMk
        (measurable_assembleRows.comp (measurable_fst.prodMk measurable_const))
    rw [gaussianZeroLastRowJointMeasure, Measure.map_apply hφ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

private lemma memLp_coord_stdGaussian (n : ℕ) (k : Fin n) :
    MemLp (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  change MemLp (EuclideanSpace.proj k) 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))
  rw [← map_pi_eq_stdGaussian]
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  rw [memLp_map_measure_iff ((EuclideanSpace.proj k).continuous.aestronglyMeasurable)
    htoLp.aemeasurable]
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x k)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) k
  exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp

/-- Second moments of `stdGaussian (EuclideanSpace ℝ (Fin n))` equal the identity matrix `I_n`. -/
theorem integral_stdGaussian_mul_eq_one (n : ℕ) (i j : Fin n) :
    ∫ v : EuclideanSpace ℝ (Fin n), v i * v j ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
    (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)) i j
  rw [multivariateGaussian_zero_one] at hcov
  rw [covariance_eq_sub (memLp_coord_stdGaussian n i) (memLp_coord_stdGaussian n j)] at hcov
  have hmean : ∀ k : Fin n,
      ∫ v : EuclideanSpace ℝ (Fin n), v k ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0 := by
    intro k
    change ∫ v : EuclideanSpace ℝ (Fin n), EuclideanSpace.proj k v
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0
    rw [← map_pi_eq_stdGaussian]
    have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
    rw [integral_map htoLp.aemeasurable
      ((EuclideanSpace.proj k).continuous.aestronglyMeasurable)]
    have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x k)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) k
    have hpi : ∫ x : Fin n → ℝ, x k ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
        ∫ t : ℝ, t ∂(gaussianReal 0 1) := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) k).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    simp [hpi]
  rw [hmean i, hmean j, mul_zero, sub_zero] at hcov
  exact hcov

/-- **Corollary 2 (`\label{cor:gaussian}` — Conditional Gram Matrix)**:
Under `gaussianZeroLastRowJointMeasure m n`, for almost every `(A, Ã)`,
`𝔼_{A | Ã}[Aᵀ A] = Ãᵀ Ã + I_n`. -/
theorem gaussianZeroLastRowCondGram_ae_eq (m n : ℕ) [NeZero m] :
    ∀ᵐ q ∂(gaussianZeroLastRowJointMeasure m n),
      condGram (gaussianZeroLastRowJointMeasure m n) q.2 = q.2ᵀ * q.2 + 1 := by
  have : IsProbabilityMeasure (gaussianZeroLastRowJointMeasure m n) :=
    isProbabilityMeasure_gaussianZeroLastRowJointMeasure m n
  let P_top := Measure.pi fun _ : Fin (m - 1) ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  let P_last := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hmÃ_le :
      MeasurableSpace.comap
        (Prod.snd : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
        Matrix.instMeasurableSpace ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  let φ : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ :=
    fun p ↦ (assembleRows p.1 p.2, assembleRows p.1 0)
  have hφ_meas : Measurable φ :=
    measurable_assembleRows.prodMk
      (measurable_assembleRows.comp (measurable_fst.prodMk measurable_const))
  have hint_last_sq : ∀ k : Fin n,
      Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ v k ^ 2) P_last := fun k ↦
    (memLp_coord_stdGaussian n k).integrable_sq
  have hint_last_prod : ∀ i j : Fin n,
      Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ v i * v j) P_last := by
    intro i j
    refine Integrable.mono' ((hint_last_sq i).add (hint_last_sq j))
      (((EuclideanSpace.proj i).continuous.mul
        (EuclideanSpace.proj j).continuous)).aestronglyMeasurable ?_
    filter_upwards with v
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [← sq_abs (v.ofLp i), ← sq_abs (v.ofLp j)]
    nlinarith [sq_nonneg (|v.ofLp i| - |v.ofLp j|), abs_mul (v.ofLp i) (v.ofLp j)]
  have hint_top_row_prod : ∀ (r : Fin (m - 1)) (i j : Fin n),
      Integrable (fun rows : Fin (m - 1) → EuclideanSpace ℝ (Fin n) ↦
        rows r i * rows r j) P_top := by
    intro r i j
    have hmp : MeasurePreserving (fun rows : Fin (m - 1) → EuclideanSpace ℝ (Fin n) ↦ rows r)
        P_top P_last :=
      measurePreserving_eval (fun _ : Fin (m - 1) ↦ P_last) r
    exact hmp.integrable_comp_of_integrable (hint_last_prod i j)
  have hint_top_prod : ∀ i j : Fin n,
      Integrable (fun rows : Fin (m - 1) → EuclideanSpace ℝ (Fin n) ↦
        ((assembleRows rows 0)ᵀ * assembleRows rows 0) i j) P_top := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, assembleRows, Matrix.of_apply]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert r s hr ih =>
      simp only [Finset.sum_insert hr]
      refine Integrable.add ?_ ih
      split_ifs with hlt
      · exact hint_top_row_prod ⟨r.1, hlt⟩ i j
      · simp
  have hcoord : ∀ i j : Fin n, ∀ᵐ q ∂(gaussianZeroLastRowJointMeasure m n),
      condGram (gaussianZeroLastRowJointMeasure m n) q.2 i j =
        (q.2ᵀ * q.2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
    intro i j
    have hmeas_lhs : Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
        (q.1ᵀ * q.1) i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact Measurable.mul (by fun_prop) (by fun_prop)
    have hmeas_rhs : Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
        (q.2ᵀ * q.2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact (Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.mul (by fun_prop) (by fun_prop)).add measurable_const
    have hint_lhs : Integrable (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
        (q.1ᵀ * q.1) i j) (gaussianZeroLastRowJointMeasure m n) := by
      rw [gaussianZeroLastRowJointMeasure,
        integrable_map_measure hmeas_lhs.aestronglyMeasurable hφ_meas.aemeasurable]
      change Integrable
          (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).1ᵀ * (φ p).1) i j) _
      have heq : (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          ((φ p).1ᵀ * (φ p).1) i j) =
          fun p ↦ ((assembleRows p.1 0)ᵀ * assembleRows p.1 0) i j + p.2 i * p.2 j := by
        ext p
        dsimp only [φ]
        rw [assembleRows_transpose_mul_self]
        simp only [Matrix.add_apply, Matrix.of_apply]
      rw [heq]
      exact ((hint_top_prod i j).comp_fst (ν := P_last)).add
        ((hint_last_prod i j).comp_snd (μ := P_top))
    have hint_rhs :
        Integrable
          (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
            (q.2ᵀ * q.2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
          (gaussianZeroLastRowJointMeasure m n) := by
      rw [gaussianZeroLastRowJointMeasure,
        integrable_map_measure hmeas_rhs.aestronglyMeasurable hφ_meas.aemeasurable]
      change Integrable
          (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).2ᵀ * (φ p).2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) _
      have heq :
          (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).2ᵀ * (φ p).2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) =
          fun p ↦ ((assembleRows p.1 0)ᵀ * assembleRows p.1 0) i j +
            (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        ext p; rfl
      rw [heq]
      exact ((hint_top_prod i j).comp_fst (ν := P_last)).add (integrable_const _)
    have hmeas_rhs_comap :
        Measurable[MeasurableSpace.comap
          (Prod.snd :
            Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
          Matrix.instMeasurableSpace]
          (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
            (q.2ᵀ * q.2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) := by
      have hA : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦
          (Aᵀ * A + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact (Finset.measurable_sum Finset.univ fun k _ ↦
          Measurable.mul (by fun_prop) (by fun_prop)).add measurable_const
      exact hA.comp (comap_measurable Prod.snd)
    have hce_eq : (gaussianZeroLastRowJointMeasure m n)[(fun q ↦ (q.1ᵀ * q.1) i j) |
        MeasurableSpace.comap
          (Prod.snd :
            Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
          Matrix.instMeasurableSpace] =ᵐ[
        gaussianZeroLastRowJointMeasure m n]
        fun q ↦ (q.2ᵀ * q.2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hmÃ_le hint_lhs
        (fun s _ _ ↦ hint_rhs.integrableOn) ?_
        hmeas_rhs_comap.stronglyMeasurable.aestronglyMeasurable).symm
      intro s hs _
      rcases hs with ⟨B, hB, rfl⟩
      let B' : Set (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) :=
        (fun rows ↦ assembleRows rows 0) ⁻¹' B
      have hB'_meas : MeasurableSet B' :=
        (measurable_assembleRows.comp (measurable_id.prodMk measurable_const)) hB
      have hpre : φ ⁻¹' (Prod.snd ⁻¹' B) = B' ×ˢ Set.univ := by
        ext p; simp [φ, B']
      rw [gaussianZeroLastRowJointMeasure,
        setIntegral_map (measurable_snd hB) hmeas_rhs.aestronglyMeasurable hφ_meas.aemeasurable,
        setIntegral_map (measurable_snd hB) hmeas_lhs.aestronglyMeasurable hφ_meas.aemeasurable,
        hpre, ← Measure.restrict_prod_eq_prod_univ]
      change ∫ p, ((φ p).2ᵀ * (φ p).2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j
          ∂((P_top.restrict B').prod P_last) =
        ∫ p, ((φ p).1ᵀ * (φ p).1) i j ∂((P_top.restrict B').prod P_last)
      have hint_rhs_restrict : Integrable
          (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).2ᵀ * (φ p).2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
          ((P_top.restrict B').prod P_last) := by
        have heq : (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).2ᵀ * (φ p).2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) =
            fun p ↦ ((assembleRows p.1 0)ᵀ * assembleRows p.1 0) i j +
              (1 : Matrix (Fin n) (Fin n) ℝ) i j := by ext p; rfl
        rw [heq]
        exact ((hint_top_prod i j).restrict.comp_fst (ν := P_last)).add (integrable_const _)
      have hint_lhs_restrict : Integrable
          (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).1ᵀ * (φ p).1) i j) ((P_top.restrict B').prod P_last) := by
        have heq : (fun p : (Fin (m - 1) → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            ((φ p).1ᵀ * (φ p).1) i j) =
            fun p ↦ ((assembleRows p.1 0)ᵀ * assembleRows p.1 0) i j + p.2 i * p.2 j := by
          ext p
          dsimp only [φ]
          rw [assembleRows_transpose_mul_self]
          simp only [Matrix.add_apply, Matrix.of_apply]
        rw [heq]
        exact ((hint_top_prod i j).restrict.comp_fst (ν := P_last)).add
          ((hint_last_prod i j).comp_snd (μ := P_top.restrict B'))
      rw [integral_prod _ hint_rhs_restrict, integral_prod _ hint_lhs_restrict]
      refine integral_congr_ae (ae_of_all _ fun rows ↦ ?_)
      dsimp only
      have h1 : ∀ c : ℝ, ∫ _v : EuclideanSpace ℝ (Fin n), c ∂P_last = c := fun c ↦ by
        simp [P_last]
      have h2 : (fun v : EuclideanSpace ℝ (Fin n) ↦ ((φ (rows, v)).1ᵀ * (φ (rows, v)).1) i j) =
          fun v ↦ ((assembleRows rows 0)ᵀ * assembleRows rows 0) i j + v i * v j := by
        ext v
        dsimp only [φ]
        rw [assembleRows_transpose_mul_self]
        simp only [Matrix.add_apply, Matrix.of_apply]
      have h3 : (fun v : EuclideanSpace ℝ (Fin n) ↦
          ((φ (rows, v)).2ᵀ * (φ (rows, v)).2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j) =
          fun _ ↦ ((assembleRows rows 0)ᵀ * assembleRows rows 0) i j +
            (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        ext v; rfl
      rw [h2, h3, integral_add (integrable_const _) (hint_last_prod i j), h1, h1,
        integral_stdGaussian_mul_eq_one]
    filter_upwards [hce_eq] with q hq
    rw [condGram_apply_eq_condExp (gaussianZeroLastRowJointMeasure m n) q i j, hq]
  have hall : ∀ᵐ q ∂(gaussianZeroLastRowJointMeasure m n),
      ∀ i j : Fin n, condGram (gaussianZeroLastRowJointMeasure m n) q.2 i j =
        (q.2ᵀ * q.2 + (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hcoord i
  filter_upwards [hall] with q hq
  ext i j
  exact hq i j

/-- **Corollary 2 (`\label{cor:gaussian}` — Positive Definiteness)**:
For any matrix `Ã : Matrix (Fin m) (Fin n) ℝ`, `Ãᵀ Ã + I_n` is symmetric positive definite. -/
theorem transpose_mul_self_add_one_posDef {m n : ℕ} (Ã : Matrix (Fin m) (Fin n) ℝ) :
    (Ãᵀ * Ã + 1).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
  · have hquad : star x ⬝ᵥ ((Ãᵀ * Ã + 1) *ᵥ x) =
        (∑ r : Fin m, (Ã *ᵥ x) r ^ 2) + ∑ j : Fin n, x j ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_mul, sq]
      have h1 : (∑ x_1 : Fin n, ∑ x_2 : Fin n, ∑ i : Fin m, x x_1 * (Ã i x_1 * Ã i x_2 * x x_2)) =
          ∑ x_1 : Fin m, ∑ x_2 : Fin n, ∑ i : Fin n, Ã x_1 i * x i * (Ã x_1 x_2 * x x_2) := by
        calc (∑ x_1 : Fin n, ∑ x_2 : Fin n, ∑ i : Fin m, x x_1 * (Ã i x_1 * Ã i x_2 * x x_2))
            = ∑ x_1 : Fin n, ∑ i : Fin m, ∑ x_2 : Fin n, x x_1 * (Ã i x_1 * Ã i x_2 * x x_2) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin m, ∑ x_1 : Fin n, ∑ x_2 : Fin n, x x_1 * (Ã i x_1 * Ã i x_2 * x x_2) :=
              Finset.sum_comm
          _ = ∑ x_1 : Fin m, ∑ x_2 : Fin n, ∑ i : Fin n, Ã x_1 i * x i * (Ã x_1 x_2 * x x_2) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      have h2 : (∑ x_1 : Fin n, ∑ i : Fin n, x x_1 * ((if x_1 = i then (1 : ℝ) else 0) * x i)) =
          ∑ j : Fin n, x j * x j := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, one_mul]
      exact congrArg₂ (· + ·) h1 h2
    rw [hquad]
    have hgram : 0 ≤ ∑ r : Fin m, (Ã *ᵥ x) r ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ sq_nonneg _
    rcases Function.ne_iff.mp hx with ⟨i, hi⟩
    have hnorm : 0 < ∑ j : Fin n, x j ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    linarith

/-- **Corollary 2 (`\label{cor:gaussian}` — Unique Minimizer for Gaussian Measurements)**:
Under the Gaussian measurement noise model `gaussianZeroLastRowJointMeasure m n` (`m ≥ 1`),
an admissible predictor `h` minimizes `ambientCorruptedObjective` if and only if
`h(Ã, Ã xₜ) = 𝔼[x₀ | Ã xₜ, Ã]` almost surely. -/
theorem ambientCorruptedObjective_unique_minimizer_gaussian {m n : ℕ} [NeZero m]
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀ₜ]
    (h : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissiblePredictor P₀ₜ (gaussianZeroLastRowJointMeasure m n) h)
    (hdiff_meas : Measurable (Function.uncurry
      (fun Ã y ↦ h Ã y - optimalRestorer P₀ₜ Ã y)))
    (hint_rhs : Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ↦
      ⟪h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
        mulVecEuclid (condGram (gaussianZeroLastRowJointMeasure m n) ω.2.2)
          (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
            optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫)
      (P₀ₜ.prod (gaussianZeroLastRowJointMeasure m n)))
    (hint_gram : ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ ↦ (q.1ᵀ * q.1) i j) (gaussianZeroLastRowJointMeasure m n))
    (hint_f_gram : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
        Matrix (Fin m) (Fin n) ℝ ↦
        ((h q.2 (mulVecEuclid q.2 p.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p.2)) i *
          (h q.2 (mulVecEuclid q.2 p.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p.2)) j) *
          (q.1ᵀ * q.1) i j) (gaussianZeroLastRowJointMeasure m n)) :
    ambientCorruptedObjective (P₀ₜ.prod (gaussianZeroLastRowJointMeasure m n)) h ≤
        ambientCorruptedObjective (P₀ₜ.prod (gaussianZeroLastRowJointMeasure m n))
          (optimalRestorer P₀ₜ) ↔
      ∀ᵐ ω ∂(P₀ₜ.prod (gaussianZeroLastRowJointMeasure m n)),
        h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) =
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) := by
  let P := gaussianZeroLastRowJointMeasure m n
  have : IsProbabilityMeasure P := isProbabilityMeasure_gaussianZeroLastRowJointMeasure m n
  have hgram_posDef : ∀ᵐ q ∂P, (condGram P q.2).PosDef := by
    filter_upwards [gaussianZeroLastRowCondGram_ae_eq m n] with q hq
    rw [hq]
    exact transpose_mul_self_add_one_posDef q.2
  exact ambientCorruptedObjective_unique_minimizer P₀ₜ P h hadm hdiff_meas hgram_posDef
    hint_rhs hint_gram hint_f_gram

end GaussianMeasurementModel

end Papers.arxiv_2305_19256
