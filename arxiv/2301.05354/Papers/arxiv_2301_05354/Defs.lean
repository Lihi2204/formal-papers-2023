module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Yue Liu, Jiaquan Lu, "Maximum
   Likelihood Estimation for Maximal Distribution under Sublinear Expectation",
   arXiv:2301.05354, https://arxiv.org/abs/2301.05354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Basic
public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Probability.SublinearExpectation.Duality
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions for Maximum Likelihood Estimation under Sublinear Expectation

This module defines the core mathematical objects of Xinpeng Li, Yue Liu, and Jiaquan Lu,
*Maximum Likelihood Estimation for Maximal Distribution under Sublinear Expectation*
(`arXiv:2301.05354`, Section 2 and Section 3), built directly on the canonical carriers
`ProbabilityTheory.IsSublinearExpectation`, `ProbabilityTheory.lowerExpectation`,
`ProbabilityTheory.dominatingExpectations`, `ProbabilityTheory.upperExpectation`,
`ProbabilityTheory.upperProb`, and Mathlib's `MeasureTheory.ProbabilityMeasure`.

## Main declarations

* `Papers.arxiv_2301_05354.IsLipFun`, `Papers.arxiv_2301_05354.IsBoundedLipFun`,
  `Papers.arxiv_2301_05354.lipSubmodule`: globally Lipschitz and bounded Lipschitz test
  functions $C_{\mathrm{Lip}}(E)$ and their real vector space structure.
* `Papers.arxiv_2301_05354.IsLipClosed`, `Papers.arxiv_2301_05354.SublinearExpSpace`:
  Lipschitz-closed observable spaces $\mathcal{H} \subseteq (\Omega \to \mathbb{R})$ and
  sublinear expectation spaces $(\Omega, \mathcal{H}, \hat{\mathbb{E}})$ (Definition 2.1).
* `Papers.arxiv_2301_05354.sublinearDist`, `Papers.arxiv_2301_05354.sublinearDist1D`,
  `Papers.arxiv_2301_05354.IdenticallyDistributedVec`,
  `Papers.arxiv_2301_05354.IdenticallyDistributed`: sublinear distributions and identical
  distribution (Definitions 2.2 and 2.4).
* `Papers.arxiv_2301_05354.IsIndependentVec`, `Papers.arxiv_2301_05354.IsIndependent1D`,
  `Papers.arxiv_2301_05354.isLipFun_inner_slice`,
  `Papers.arxiv_2301_05354.IsIndependentFinSeq`, `Papers.arxiv_2301_05354.IsIndependentSeq`,
  `Papers.arxiv_2301_05354.IsIIDSeq`, `Papers.arxiv_2301_05354.IsIIDFinSeq`: Peng's
  asymmetric independence, Lipschitz slice stability, and i.i.d. sequences (Definition 2.5 and
  Remark 2.7).
* `Papers.arxiv_2301_05354.IsMaximalVec`, `Papers.arxiv_2301_05354.IsMaximal1D`,
  `Papers.arxiv_2301_05354.IsUniformlyIntegrable`: maximal distributions on convex compact sets
  and intervals $[\underline{\mu}, \overline{\mu}]$ (Definition 2.9) and uniform integrability.
* `Papers.arxiv_2301_05354.CredalRepresented`, `Papers.arxiv_2301_05354.sampleCapacity`,
  `Papers.arxiv_2301_05354.singleCapacity`, `Papers.arxiv_2301_05354.maximalLikelihood`,
  `Papers.arxiv_2301_05354.IsMinimaxMLE`: weakly compact credal representations, sample
  capacities, maximal likelihood function, and the minimax MLE optimality criterion.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2301_05354

/-! ### 1. Globally Lipschitz and bounded Lipschitz test functions -/

section LipFun

/-- A real-valued function `φ : E → ℝ` on a pseudometric space is globally Lipschitz
(`φ ∈ C_Lip(E)`). -/
def IsLipFun {E : Type*} [PseudoMetricSpace E] (φ : E → ℝ) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K φ

/-- Definitional unfolding of `IsLipFun`. -/
theorem isLipFun_def {E : Type*} [PseudoMetricSpace E] (φ : E → ℝ) :
    IsLipFun φ = (∃ K : ℝ≥0, LipschitzWith K φ) := by rfl

/-- Characterization of `IsLipFun`. -/
@[simp] theorem isLipFun_iff {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ} :
    IsLipFun φ ↔ ∃ K : ℝ≥0, LipschitzWith K φ := by rfl

/-- A bounded globally Lipschitz function `φ : E → ℝ`. -/
def IsBoundedLipFun {E : Type*} [PseudoMetricSpace E] (φ : E → ℝ) : Prop :=
  IsLipFun φ ∧ ∃ M : ℝ, ∀ x : E, |φ x| ≤ M

/-- Definitional unfolding of `IsBoundedLipFun`. -/
theorem isBoundedLipFun_def {E : Type*} [PseudoMetricSpace E] (φ : E → ℝ) :
    IsBoundedLipFun φ = (IsLipFun φ ∧ ∃ M : ℝ, ∀ x : E, |φ x| ≤ M) := by rfl

/-- Characterization of `IsBoundedLipFun`. -/
@[simp] theorem isBoundedLipFun_iff {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ} :
    IsBoundedLipFun φ ↔ IsLipFun φ ∧ ∃ M : ℝ, ∀ x : E, |φ x| ≤ M := by rfl

/-- Every bounded Lipschitz function is globally Lipschitz. -/
theorem IsBoundedLipFun.isLipFun {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsBoundedLipFun φ) : IsLipFun φ := hφ.1

/-- Every globally Lipschitz function is continuous. -/
theorem IsLipFun.continuous {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsLipFun φ) : Continuous φ := by
  obtain ⟨_, hK⟩ := hφ; exact hK.continuous

/-- Every globally Lipschitz function is Borel measurable. -/
theorem IsLipFun.measurable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : E → ℝ} (hφ : IsLipFun φ) : Measurable φ :=
  hφ.continuous.measurable

/-- Constant functions are globally Lipschitz. -/
theorem isLipFun_const {E : Type*} [PseudoMetricSpace E] (c : ℝ) :
    IsLipFun (fun _ : E ↦ c) := ⟨0, LipschitzWith.const c⟩

/-- The identity on `ℝ` is globally Lipschitz. -/
theorem isLipFun_id : IsLipFun (id : ℝ → ℝ) := ⟨1, LipschitzWith.id⟩

/-- Coordinate projections `Fin n → ℝ → ℝ` are globally Lipschitz. -/
theorem isLipFun_coord {n : ℕ} (i : Fin n) : IsLipFun (fun x : Fin n → ℝ ↦ x i) :=
  ⟨1, LipschitzWith.eval i⟩

/-- Negation preserves `IsLipFun`. -/
theorem IsLipFun.neg {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsLipFun φ) : IsLipFun (fun x ↦ -φ x) := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hK.dist_le_mul x y

/-- Addition preserves `IsLipFun`. -/
theorem IsLipFun.add {E : Type*} [PseudoMetricSpace E] {φ ψ : E → ℝ}
    (hφ : IsLipFun φ) (hψ : IsLipFun ψ) : IsLipFun (fun x ↦ φ x + ψ x) := by
  obtain ⟨K₁, hK₁⟩ := hφ; obtain ⟨K₂, hK₂⟩ := hψ
  exact ⟨K₁ + K₂, hK₁.add hK₂⟩

/-- Subtraction preserves `IsLipFun`. -/
theorem IsLipFun.sub {E : Type*} [PseudoMetricSpace E] {φ ψ : E → ℝ}
    (hφ : IsLipFun φ) (hψ : IsLipFun ψ) : IsLipFun (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Scalar multiplication preserves `IsLipFun`. -/
theorem IsLipFun.smul {E : Type*} [PseudoMetricSpace E] (c : ℝ) {φ : E → ℝ}
    (hφ : IsLipFun φ) : IsLipFun (fun x ↦ c * φ x) := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  calc |c| * |φ x - φ y| ≤ |c| * ((K : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hK.dist_le_mul x y) (abs_nonneg c)
    _ = ↑(‖c‖₊ * K) * dist x y := by simp [Real.norm_eq_abs, mul_assoc]

/-- Pointwise absolute value preserves `IsLipFun`. -/
theorem IsLipFun.abs {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsLipFun φ) : IsLipFun (fun x ↦ |φ x|) := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub (φ x) (φ y)).trans
    (by simpa [Real.dist_eq] using hK.dist_le_mul x y)

/-- Pointwise maximum preserves `IsLipFun`. -/
theorem IsLipFun.max {E : Type*} [PseudoMetricSpace E] {φ ψ : E → ℝ}
    (hφ : IsLipFun φ) (hψ : IsLipFun ψ) : IsLipFun (fun x ↦ Max.max (φ x) (ψ x)) := by
  obtain ⟨K₁, hK₁⟩ := hφ; obtain ⟨K₂, hK₂⟩ := hψ
  exact ⟨K₁ ⊔ K₂, hK₁.max hK₂⟩

/-- Pointwise minimum preserves `IsLipFun`. -/
theorem IsLipFun.min {E : Type*} [PseudoMetricSpace E] {φ ψ : E → ℝ}
    (hφ : IsLipFun φ) (hψ : IsLipFun ψ) : IsLipFun (fun x ↦ Min.min (φ x) (ψ x)) := by
  obtain ⟨K₁, hK₁⟩ := hφ; obtain ⟨K₂, hK₂⟩ := hψ
  exact ⟨K₁ ⊔ K₂, hK₁.min hK₂⟩

/-- Positive part `max (φ x) 0` preserves `IsLipFun`. -/
theorem IsLipFun.posPart {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsLipFun φ) : IsLipFun (fun x ↦ Max.max (φ x) 0) :=
  hφ.max (isLipFun_const 0)

/-- Clamping `max a (min b x)` is `1`-Lipschitz. -/
theorem lipschitzWith_clamp (a b : ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ Max.max a (Min.min b x)) := by
  simpa only [sup_idem, zero_sup, id_eq] using
    (LipschitzWith.const a).max ((LipschitzWith.const b).min LipschitzWith.id)

/-- Composition of globally Lipschitz functions is globally Lipschitz. -/
theorem IsLipFun.comp {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {φ : F → ℝ} (hφ : IsLipFun φ) {g : E → F} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsLipFun (fun x ↦ φ (g x)) := by
  obtain ⟨Kφ, hKφ⟩ := hφ
  exact ⟨Kφ * K, hKφ.comp hg⟩

/-- Composition of an `n`-ary Lipschitz function with Lipschitz coordinates is Lipschitz. -/
theorem IsLipFun.comp_pi {E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipFun φ) {g : Fin n → E → ℝ}
    (hg : ∀ i, IsLipFun (g i)) : IsLipFun (fun x ↦ φ (fun i ↦ g i x)) := by
  choose K hK using hg
  let Kmax : ℝ≥0 := Finset.univ.sup K
  have hpi : LipschitzWith Kmax (fun x i ↦ g i x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_pi_le_iff (mul_nonneg Kmax.coe_nonneg dist_nonneg)]
    intro i
    calc dist (g i x) (g i y) ≤ (K i : ℝ) * dist x y := (hK i).dist_le_mul x y
      _ ≤ (Kmax : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (Finset.le_sup (f := K) (Finset.mem_univ i))) dist_nonneg
  exact hφ.comp hpi

/-- Finite sums preserve `IsLipFun`. -/
theorem isLipFun_sum {E ι : Type*} [PseudoMetricSpace E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsLipFun (f i)) :
    IsLipFun (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLipFun_const (E := E) 0
  | insert i t hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite nonempty suprema preserve `IsLipFun`. -/
theorem isLipFun_sup' {E ι : Type*} [PseudoMetricSpace E] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsLipFun (f i)) :
    IsLipFun (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have hsup : (fun x ↦ (t.cons i hi).sup' ⟨i, Finset.mem_cons_self i t⟩ (fun j ↦ f j x)) =
        fun x ↦ Max.max (f i x) (t.sup' ht (fun j ↦ f j x)) := by
      ext x; exact Finset.sup'_cons ht (fun j ↦ f j x)
    rw [hsup]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Finite nonempty infima preserve `IsLipFun`. -/
theorem isLipFun_inf' {E ι : Type*} [PseudoMetricSpace E] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsLipFun (f i)) :
    IsLipFun (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have hinf : (fun x ↦ (t.cons i hi).inf' ⟨i, Finset.mem_cons_self i t⟩ (fun j ↦ f j x)) =
        fun x ↦ Min.min (f i x) (t.inf' ht (fun j ↦ f j x)) := by
      ext x; exact Finset.inf'_cons ht (fun j ↦ f j x)
    rw [hinf]
    exact (hf i (Finset.mem_cons_self i t)).min
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Constant functions are bounded Lipschitz. -/
theorem isBoundedLipFun_const {E : Type*} [PseudoMetricSpace E] (c : ℝ) :
    IsBoundedLipFun (fun _ : E ↦ c) :=
  ⟨isLipFun_const c, |c|, fun _ ↦ le_rfl⟩

/-- Product of two bounded Lipschitz functions is bounded Lipschitz. -/
theorem IsBoundedLipFun.mul {E : Type*} [PseudoMetricSpace E] {φ ψ : E → ℝ}
    (hφ : IsBoundedLipFun φ) (hψ : IsBoundedLipFun ψ) :
    IsBoundedLipFun (fun x ↦ φ x * ψ x) := by
  obtain ⟨⟨K₁, hK₁⟩, M₁, hM₁⟩ := hφ
  obtain ⟨⟨K₂, hK₂⟩, M₂, hM₂⟩ := hψ
  let B₁ : ℝ≥0 := ⟨Max.max M₁ 0, le_max_right _ _⟩
  let B₂ : ℝ≥0 := ⟨Max.max M₂ 0, le_max_right _ _⟩
  have hB₁ : ∀ x, |φ x| ≤ B₁ := fun x ↦ (hM₁ x).trans (le_max_left _ _)
  have hB₂ : ∀ x, |ψ x| ≤ B₂ := fun x ↦ (hM₂ x).trans (le_max_left _ _)
  refine ⟨⟨K₁ * B₂ + B₁ * K₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    (B₁ : ℝ) * B₂, fun x ↦ ?_⟩
  · rw [Real.dist_eq]
    have hsplit : φ x * ψ x - φ y * ψ y = (φ x - φ y) * ψ x + φ y * (ψ x - ψ y) := by ring
    rw [hsplit]
    calc |(φ x - φ y) * ψ x + φ y * (ψ x - ψ y)|
        ≤ |(φ x - φ y) * ψ x| + |φ y * (ψ x - ψ y)| := abs_add_le _ _
      _ = |φ x - φ y| * |ψ x| + |φ y| * |ψ x - ψ y| := by rw [abs_mul, abs_mul]
      _ ≤ ((K₁ : ℝ) * dist x y) * (B₂ : ℝ) + (B₁ : ℝ) * ((K₂ : ℝ) * dist x y) := by
          gcongr
          · simpa [Real.dist_eq] using hK₁.dist_le_mul x y
          · exact hB₂ x
          · exact hB₁ y
          · simpa [Real.dist_eq] using hK₂.dist_le_mul x y
      _ = ↑(K₁ * B₂ + B₁ * K₂) * dist x y := by push_cast; ring
  · rw [abs_mul]
    exact mul_le_mul (hB₁ x) (hB₂ x) (abs_nonneg _) B₁.coe_nonneg

/-- Finite products of bounded Lipschitz functions are bounded Lipschitz. -/
theorem isBoundedLipFun_prod {E ι : Type*} [PseudoMetricSpace E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsBoundedLipFun (f i)) :
    IsBoundedLipFun (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedLipFun_const (E := E) 1
  | insert i t hi ih =>
    have hprod : (fun x ↦ ∏ j ∈ insert i t, f j x) = fun x ↦ f i x * ∏ j ∈ t, f j x := by
      ext x; exact Finset.prod_insert hi
    rw [hprod]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every bounded Lipschitz function induces a `BoundedContinuousFunction`. -/
noncomputable def IsBoundedLipFun.toBCF {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsBoundedLipFun φ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.1.continuous
    (Max.max hφ.2.choose 0) fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (hφ.2.choose_spec x).trans (le_max_left _ _)

/-- Evaluation of `IsBoundedLipFun.toBCF`. -/
@[simp] theorem IsBoundedLipFun.toBCF_apply {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsBoundedLipFun φ) (x : E) : hφ.toBCF x = φ x := by rfl

/-- The real vector space `C_Lip(E)` of globally Lipschitz functions on `E`. -/
def lipSubmodule (E : Type*) [PseudoMetricSpace E] : Submodule ℝ (E → ℝ) where
  carrier := {φ : E → ℝ | IsLipFun φ}
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := isLipFun_const 0
  smul_mem' c _ hφ := hφ.smul c

/-- Membership in `lipSubmodule E` is `IsLipFun`. -/
@[simp] theorem mem_lipSubmodule_iff {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ} :
    φ ∈ lipSubmodule E ↔ IsLipFun φ := by rfl

end LipFun

/-! ### 2. Lipschitz-closed spaces and sublinear expectation spaces (Definition 2.1) -/

section SublinearSpace

/-- Closure of a linear space `𝓗 ⊆ Ω → ℝ` under compositions with `n`-ary globally Lipschitz
functions `φ ∈ C_Lip(ℝ^n)`. -/
def IsLipClosed {Ω : Type*} (𝓗 : Submodule ℝ (Ω → ℝ)) : Prop :=
  ∀ (n : ℕ) (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ),
    (∀ i, X i ∈ 𝓗) → IsLipFun φ → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗

/-- Definitional unfolding of `IsLipClosed`. -/
theorem isLipClosed_def {Ω : Type*} (𝓗 : Submodule ℝ (Ω → ℝ)) :
    IsLipClosed 𝓗 =
      (∀ (n : ℕ) (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ),
        (∀ i, X i ∈ 𝓗) → IsLipFun φ → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗) := by rfl

/-- Characterization of `IsLipClosed`. -/
@[simp] theorem isLipClosed_iff {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} :
    IsLipClosed 𝓗 ↔
      ∀ (n : ℕ) (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ),
        (∀ i, X i ∈ 𝓗) → IsLipFun φ → (fun ω ↦ φ (fun i ↦ X i ω)) ∈ 𝓗 := by rfl

/-- `lipSubmodule E` is Lipschitz-closed. -/
theorem isLipClosed_lipSubmodule (E : Type*) [PseudoMetricSpace E] :
    IsLipClosed (lipSubmodule E) :=
  fun _ _ _ hX hφ ↦ hφ.comp_pi hX

/-- Closure of `𝓗` under unary globally Lipschitz postcomposition. -/
theorem IsLipClosed.comp_one {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) {φ : ℝ → ℝ} (hφ : IsLipFun φ) :
    (fun ω ↦ φ (X ω)) ∈ 𝓗 :=
  h𝓗 1 (fun _ ↦ X) (fun v ↦ φ (v 0)) (fun _ ↦ hX) (hφ.comp (LipschitzWith.eval 0))

/-- Closure of `𝓗` under binary globally Lipschitz composition. -/
theorem IsLipClosed.comp_two {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) {φ : ℝ × ℝ → ℝ} (hφ : IsLipFun φ) :
    (fun ω ↦ φ (X ω, Y ω)) ∈ 𝓗 := by
  have hpair : LipschitzWith 1 (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) := by
    simpa using (LipschitzWith.eval (0 : Fin 2)).prodMk (LipschitzWith.eval (1 : Fin 2))
  exact h𝓗 2 ![X, Y] (fun v ↦ φ (v 0, v 1))
    (fun i ↦ by fin_cases i <;> assumption) (hφ.comp hpair)

/-- Constant functions belong to every Lipschitz-closed space. -/
theorem IsLipClosed.const_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    (c : ℝ) : (fun _ : Ω ↦ c) ∈ 𝓗 :=
  h𝓗 0 Fin.elim0 (fun _ ↦ c) (fun i ↦ Fin.elim0 i) (isLipFun_const c)

/-- The unit constant `1` belongs to every Lipschitz-closed space. -/
theorem IsLipClosed.one_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗) :
    (1 : Ω → ℝ) ∈ 𝓗 := h𝓗.const_mem 1

/-- Closure of `𝓗` under pointwise absolute value. -/
theorem IsLipClosed.abs_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) : (fun ω ↦ |X ω|) ∈ 𝓗 :=
  h𝓗.comp_one hX isLipFun_id.abs

/-- Closure of `𝓗` under pointwise positive part. -/
theorem IsLipClosed.posPart_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) : (fun ω ↦ Max.max (X ω) 0) ∈ 𝓗 :=
  h𝓗.comp_one hX isLipFun_id.posPart

/-- Closure of `𝓗` under clamping to `[a, b]`. -/
theorem IsLipClosed.clamp_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    (a b : ℝ) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    (fun ω ↦ Max.max a (Min.min b (X ω))) ∈ 𝓗 :=
  h𝓗.comp_one hX ⟨1, lipschitzWith_clamp a b⟩

/-- Closure of `𝓗` under finite sums. -/
theorem IsLipClosed.sum_mem {Ω ι : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    (s : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, X i ∈ 𝓗) :
    (fun ω ↦ ∑ i ∈ s, X i ω) ∈ 𝓗 := by
  have hEq : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by ext ω; simp
  rw [hEq]; exact Submodule.sum_mem 𝓗 hX

/-- Closure of `𝓗` under finite products of bounded Lipschitz postcompositions. -/
theorem IsLipClosed.prod_comp_mem_of_bdd {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    (h𝓗 : IsLipClosed 𝓗) {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsBoundedLipFun (φ i)) :
    (fun ω ↦ ∏ i : Fin n, φ i (X i ω)) ∈ 𝓗 := by
  have hprod : IsBoundedLipFun (fun v : Fin n → ℝ ↦ ∏ i : Fin n, φ i (v i)) :=
    isBoundedLipFun_prod Finset.univ fun i _ ↦
      ⟨(hφ i).1.comp (LipschitzWith.eval i), (hφ i).2.choose, fun v ↦ (hφ i).2.choose_spec (v i)⟩
  exact h𝓗 n X (fun v ↦ ∏ i : Fin n, φ i (v i)) hX hprod.1

/-- Closure of `𝓗` under finite nonempty pointwise maxima. -/
theorem IsLipClosed.sup'_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗) :
    (fun ω ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω)) ∈ 𝓗 :=
  h𝓗 n X (fun v ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ v i)) hX
    (isLipFun_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ isLipFun_coord i)

/-- Closure of `𝓗` under finite nonempty pointwise minima. -/
theorem IsLipClosed.inf'_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} (h𝓗 : IsLipClosed 𝓗)
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗) :
    (fun ω ↦ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω)) ∈ 𝓗 :=
  h𝓗 n X (fun v ↦ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ v i)) hX
    (isLipFun_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ isLipFun_coord i)

/-- **Sublinear expectation space** `(Ω, 𝓗, E)`: `𝓗` is Lipschitz-closed and `E` restricted to
`𝓗` satisfies `IsSublinearExpectation` relative to the constant unit `1 ∈ 𝓗`. -/
def SublinearExpSpace {Ω : Type*} (𝓗 : Submodule ℝ (Ω → ℝ)) (E : (Ω → ℝ) → ℝ) : Prop :=
  ∃ h𝓗 : IsLipClosed 𝓗,
    IsSublinearExpectation (⟨(1 : Ω → ℝ), h𝓗.one_mem⟩ : 𝓗) (fun X : 𝓗 ↦ E X.1)

/-- Definitional unfolding of `SublinearExpSpace`. -/
theorem sublinearExpSpace_def {Ω : Type*} (𝓗 : Submodule ℝ (Ω → ℝ)) (E : (Ω → ℝ) → ℝ) :
    SublinearExpSpace 𝓗 E =
      (∃ h𝓗 : IsLipClosed 𝓗,
        IsSublinearExpectation (⟨(1 : Ω → ℝ), h𝓗.one_mem⟩ : 𝓗) (fun X : 𝓗 ↦ E X.1)) := by rfl

/-- Underlying `IsLipClosed 𝓗` of a sublinear expectation space. -/
theorem SublinearExpSpace.isLipClosed {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) : IsLipClosed 𝓗 := hE.1

/-- Underlying `IsSublinearExpectation` on the submodule `𝓗`. -/
theorem SublinearExpSpace.isSublinearExpectation {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) :
    IsSublinearExpectation (⟨(1 : Ω → ℝ), hE.isLipClosed.one_mem⟩ : 𝓗) (fun X : 𝓗 ↦ E X.1) :=
  hE.2

/-- Construct a `SublinearExpSpace` from monotonicity, constant preservation, sub-additivity, and
positive homogeneity on a Lipschitz-closed space. -/
theorem SublinearExpSpace.mk {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    (h𝓗 : IsLipClosed 𝓗)
    (hmono : ∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 → X ≤ Y → E X ≤ E Y)
    (hconst : ∀ c : ℝ, E (fun _ : Ω ↦ c) = c)
    (hadd : ∀ ⦃X Y : Ω → ℝ⦄, X ∈ 𝓗 → Y ∈ 𝓗 → E (X + Y) ≤ E X + E Y)
    (hsmul : ∀ ⦃c : ℝ⦄ ⦃X : Ω → ℝ⦄, 0 ≤ c → X ∈ 𝓗 → E (c • X) = c * E X) :
    SublinearExpSpace 𝓗 E := by
  refine ⟨h𝓗, isSublinearExpectation_iff.mpr
    ⟨isNonlinearExpectation_iff.mpr ⟨fun X Y hXY ↦ hmono X.2 Y.2 hXY, fun c ↦ ?_⟩,
      ⟨fun X Y ↦ hadd X.2 Y.2, fun c X hc ↦ hsmul hc X.2⟩⟩⟩
  have hc : (c • (⟨(1 : Ω → ℝ), h𝓗.one_mem⟩ : 𝓗)).1 = fun _ : Ω ↦ c := by
    ext ω; simp
  rw [hc, hconst c]

/-- Monotonicity of a sublinear expectation on `𝓗`. -/
theorem SublinearExpSpace.mono {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    (hE : SublinearExpSpace 𝓗 E) {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗)
    (hXY : ∀ ω, X ω ≤ Y ω) : E X ≤ E Y :=
  hE.isSublinearExpectation.monotone (show (⟨X, hX⟩ : 𝓗) ≤ ⟨Y, hY⟩ from hXY)

/-- Constant preservation `E (fun _ ↦ c) = c`. -/
theorem SublinearExpSpace.map_const {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    (hE : SublinearExpSpace 𝓗 E) (c : ℝ) : E (fun _ : Ω ↦ c) = c := by
  have hc : (c • (⟨(1 : Ω → ℝ), hE.isLipClosed.one_mem⟩ : 𝓗)).1 = fun _ : Ω ↦ c := by
    ext ω; simp
  rw [← hc]
  exact hE.isSublinearExpectation.map_smul_unit c

/-- Zero preservation `E 0 = 0`. -/
theorem SublinearExpSpace.map_zero {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    (hE : SublinearExpSpace 𝓗 E) : E 0 = 0 := hE.map_const 0

/-- Unit preservation `E 1 = 1`. -/
theorem SublinearExpSpace.map_one {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    (hE : SublinearExpSpace 𝓗 E) : E 1 = 1 := hE.map_const 1

/-- Sub-additivity `E (fun ω ↦ X ω + Y ω) ≤ E X + E Y`. -/
theorem SublinearExpSpace.map_add_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    (hE : SublinearExpSpace 𝓗 E) {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) :
    E (fun ω ↦ X ω + Y ω) ≤ E X + E Y :=
  hE.isSublinearExpectation.map_add_le ⟨X, hX⟩ ⟨Y, hY⟩

/-- Positive homogeneity `E (fun ω ↦ c * X ω) = c * E X` for `0 ≤ c`. -/
theorem SublinearExpSpace.map_smul_of_nonneg {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {c : ℝ} (hc : 0 ≤ c)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) : E (fun ω ↦ c * X ω) = c * E X :=
  hE.isSublinearExpectation.map_smul_of_nonneg hc ⟨X, hX⟩

/-- Cash-additivity `E (fun ω ↦ X ω + c) = E X + c`. -/
theorem SublinearExpSpace.map_add_const {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) (c : ℝ) :
    E (fun ω ↦ X ω + c) = E X + c := by
  have h := hE.isSublinearExpectation.map_add_smul ⟨X, hX⟩ c
  have hEq : (⟨X, hX⟩ + c • (⟨(1 : Ω → ℝ), hE.isLipClosed.one_mem⟩ : 𝓗)).1 =
      fun ω ↦ X ω + c := by ext ω; simp
  simpa only [hEq] using h

/-- Cash-subtraction `E (fun ω ↦ X ω - c) = E X - c`. -/
theorem SublinearExpSpace.map_sub_const {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) (c : ℝ) :
    E (fun ω ↦ X ω - c) = E X - c := by
  simpa only [sub_eq_add_neg] using hE.map_add_const hX (-c)

/-- Nonnegativity preservation `0 ≤ E X` for `0 ≤ X`. -/
theorem SublinearExpSpace.nonneg_of_nonneg {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    (hX0 : ∀ ω, 0 ≤ X ω) : 0 ≤ E X := by
  simpa only [hE.map_zero] using hE.mono (𝓗.zero_mem) hX hX0

/-- Upper bound by a constant: if `∀ ω, X ω ≤ c`, then `E X ≤ c`. -/
theorem SublinearExpSpace.le_const {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    {c : ℝ} (hc : ∀ ω, X ω ≤ c) : E X ≤ c := by
  simpa only [hE.map_const c] using hE.mono hX (hE.isLipClosed.const_mem c) hc

/-- Sublinear Lipschitz bound `|E X - E Y| ≤ E |X - Y|`. -/
theorem SublinearExpSpace.abs_sub_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X Y : Ω → ℝ} (hX : X ∈ 𝓗) (hY : Y ∈ 𝓗) :
    |E X - E Y| ≤ E (fun ω ↦ |X ω - Y ω|) := by
  have habs : (fun ω ↦ |X ω - Y ω|) ∈ 𝓗 := hE.isLipClosed.abs_mem (𝓗.sub_mem hX hY)
  rw [abs_le]
  constructor
  · have h1 : E Y ≤ E X + E (fun ω ↦ |X ω - Y ω|) := by
      have hle : ∀ ω, Y ω ≤ X ω + |X ω - Y ω| := fun ω ↦ by
        have := neg_abs_le (X ω - Y ω); linarith
      exact (hE.mono hY (𝓗.add_mem hX habs) hle).trans (hE.map_add_le hX habs)
    linarith
  · have h2 : E X ≤ E Y + E (fun ω ↦ |X ω - Y ω|) := by
      have hle : ∀ ω, X ω ≤ Y ω + |X ω - Y ω| := fun ω ↦ by
        have := le_abs_self (X ω - Y ω); linarith
      exact (hE.mono hX (𝓗.add_mem hY habs) hle).trans (hE.map_add_le hY habs)
    linarith

/-- Lower expectation is bounded above by upper expectation: `lowerExpectation E X ≤ E X`. -/
theorem SublinearExpSpace.lowerExpectation_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    lowerExpectation E X ≤ E X := by
  have h := hE.isSublinearExpectation.lowerExpectation_le ⟨X, hX⟩
  simpa only [lowerExpectation_apply, Submodule.coe_neg] using h

/-- Finite-sum subadditivity on `𝓗`. -/
theorem SublinearExpSpace.map_sum_le {Ω ι : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) (s : Finset ι) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, X i ∈ 𝓗) :
    E (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, E (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (hE.map_const 0).le
  | insert i t hi ih =>
    have hsum : (fun ω ↦ ∑ j ∈ insert i t, X j ω) = fun ω ↦ X i ω + ∑ j ∈ t, X j ω := by
      ext ω; exact Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi]
    have ht : (fun ω ↦ ∑ j ∈ t, X j ω) ∈ 𝓗 :=
      IsLipClosed.sum_mem t fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)
    exact (hE.map_add_le (hX i (Finset.mem_insert_self i t)) ht).trans
      (add_le_add_right (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)) _)

/-- **Hahn–Banach intermediate-mean attainment** via
`PaperLib.Probability.SublinearExpectation.Duality`: for every `X ∈ 𝓗` and every
`μ ∈ [lowerExpectation E X, E X]`, there exists a dominating positive linear expectation
`L ∈ dominatingExpectations ⟨1, _⟩ (fun Y : 𝓗 ↦ E Y.1)` with `L ⟨X, hX⟩ = μ`. -/
theorem SublinearExpSpace.exists_dominating_linear_eq {Ω : Type*}
    {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) {μ : ℝ} (hμ : μ ∈ Set.Icc (lowerExpectation E X) (E X)) :
    ∃ L ∈ dominatingExpectations (⟨(1 : Ω → ℝ), hE.isLipClosed.one_mem⟩ : 𝓗)
      (fun Y : 𝓗 ↦ E Y.1), L ⟨X, hX⟩ = μ := by
  obtain ⟨L_hi, hL_hi_mem, hL_hi_eq⟩ :=
    hE.isSublinearExpectation.exists_mem_dominatingExpectations_apply_eq ⟨X, hX⟩
  obtain ⟨L_lo, hL_lo_mem, hL_lo_eq⟩ :=
    hE.isSublinearExpectation.exists_mem_dominatingExpectations_apply_eq_lowerExpectation ⟨X, hX⟩
  have hL_lo_eq' : L_lo ⟨X, hX⟩ = lowerExpectation E X := by
    simpa only [lowerExpectation_apply, Submodule.coe_neg] using hL_lo_eq
  by_cases hgap : E X = lowerExpectation E X
  · refine ⟨L_hi, hL_hi_mem, ?_⟩
    have hμ_eq : μ = E X := le_antisymm hμ.2 (hgap ▸ hμ.1)
    rw [hL_hi_eq, hμ_eq]
  · have hlt : lowerExpectation E X < E X :=
      lt_of_le_of_ne (hE.lowerExpectation_le hX) (Ne.symm hgap)
    let t : ℝ := (μ - lowerExpectation E X) / (E X - lowerExpectation E X)
    have hdenom : 0 < E X - lowerExpectation E X := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hμ.1) hdenom.le,
        (div_le_one hdenom).mpr (sub_le_sub_right hμ.2 _)⟩
    refine ⟨convexCombPositiveLinearMap L_lo L_hi t ht,
      convexCombPositiveLinearMap_mem_dominatingExpectations hL_lo_mem hL_hi_mem ht, ?_⟩
    rw [convexCombPositiveLinearMap_apply, hL_lo_eq', hL_hi_eq]
    have hne : E X - lowerExpectation E X ≠ 0 := hdenom.ne'
    dsimp only [t]
    field_simp [hne]
    ring

end SublinearSpace

/-! ### 3. Sublinear distributions, identical distribution, and independence
  (Definitions 2.2, 2.4, 2.5; Remark 2.7) -/

section DistAndIndep

/-- **Sublinear distribution** `F_X[φ] := E[φ(X₁, ..., Xₙ)]` of an `n`-dimensional random vector. -/
def sublinearDist {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (X : Fin n → Ω → ℝ)
    (φ : (Fin n → ℝ) → ℝ) : ℝ :=
  E (fun ω ↦ φ (fun i ↦ X i ω))

/-- Definitional unfolding of `sublinearDist`. -/
theorem sublinearDist_def {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (X : Fin n → Ω → ℝ) :
    sublinearDist E X = fun φ ↦ E (fun ω ↦ φ (fun i ↦ X i ω)) := by rfl

/-- Evaluation of `sublinearDist`. -/
@[simp] theorem sublinearDist_apply {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ)
    (X : Fin n → Ω → ℝ) (φ : (Fin n → ℝ) → ℝ) :
    sublinearDist E X φ = E (fun ω ↦ φ (fun i ↦ X i ω)) := by rfl

/-- One-dimensional sublinear distribution `F_X[φ] := E[φ(X)]`. -/
def sublinearDist1D {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) (φ : ℝ → ℝ) : ℝ :=
  E (fun ω ↦ φ (X ω))

/-- Definitional unfolding of `sublinearDist1D`. -/
theorem sublinearDist1D_def {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    sublinearDist1D E X = fun φ ↦ E (fun ω ↦ φ (X ω)) := by rfl

/-- Evaluation of `sublinearDist1D`. -/
@[simp] theorem sublinearDist1D_apply {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) (φ : ℝ → ℝ) :
    sublinearDist1D E X φ = E (fun ω ↦ φ (X ω)) := by rfl

/-- `(ℝ^n, C_Lip(ℝ^n), F_X)` forms a sublinear expectation space. -/
theorem sublinearExpSpace_sublinearDist {Ω : Type*} {n : ℕ} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) :
    SublinearExpSpace (lipSubmodule (Fin n → ℝ)) (sublinearDist E X) := by
  refine SublinearExpSpace.mk (isLipClosed_lipSubmodule (Fin n → ℝ)) ?_ ?_ ?_ ?_
  · intro φ ψ hφ hψ hle
    exact hE.mono (hE.isLipClosed n X φ hX hφ) (hE.isLipClosed n X ψ hX hψ) fun ω ↦ hle _
  · intro c; exact hE.map_const c
  · intro φ ψ hφ hψ
    exact hE.map_add_le (hE.isLipClosed n X φ hX hφ) (hE.isLipClosed n X ψ hX hψ)
  · intro c φ hc hφ
    exact hE.map_smul_of_nonneg hc (hE.isLipClosed n X φ hX hφ)

/-- `(ℝ, C_Lip(ℝ), F_X)` forms a sublinear expectation space for 1D `X ∈ 𝓗`. -/
theorem sublinearExpSpace_sublinearDist1D {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗) :
    SublinearExpSpace (lipSubmodule ℝ) (sublinearDist1D E X) := by
  refine SublinearExpSpace.mk (isLipClosed_lipSubmodule ℝ) ?_ ?_ ?_ ?_
  · intro φ ψ hφ hψ hle
    exact hE.mono (hE.isLipClosed.comp_one hX hφ) (hE.isLipClosed.comp_one hX hψ) fun ω ↦ hle _
  · intro c; exact hE.map_const c
  · intro φ ψ hφ hψ
    exact hE.map_add_le (hE.isLipClosed.comp_one hX hφ) (hE.isLipClosed.comp_one hX hψ)
  · intro c φ hc hφ
    exact hE.map_smul_of_nonneg hc (hE.isLipClosed.comp_one hX hφ)

/-- **Identical distribution** of `n`-dimensional random vectors under sublinear expectations. -/
def IdenticallyDistributedVec {Ω₁ Ω₂ : Type*} {n : ℕ}
    (E₁ : (Ω₁ → ℝ) → ℝ) (X : Fin n → Ω₁ → ℝ)
    (E₂ : (Ω₂ → ℝ) → ℝ) (Y : Fin n → Ω₂ → ℝ) : Prop :=
  ∀ φ : (Fin n → ℝ) → ℝ, IsLipFun φ → sublinearDist E₁ X φ = sublinearDist E₂ Y φ

/-- Definitional unfolding of `IdenticallyDistributedVec`. -/
theorem identicallyDistributedVec_def {Ω₁ Ω₂ : Type*} {n : ℕ}
    (E₁ : (Ω₁ → ℝ) → ℝ) (X : Fin n → Ω₁ → ℝ)
    (E₂ : (Ω₂ → ℝ) → ℝ) (Y : Fin n → Ω₂ → ℝ) :
    IdenticallyDistributedVec E₁ X E₂ Y =
      (∀ φ : (Fin n → ℝ) → ℝ, IsLipFun φ → sublinearDist E₁ X φ = sublinearDist E₂ Y φ) := by rfl

/-- Characterization of `IdenticallyDistributedVec`. -/
@[simp] theorem identicallyDistributedVec_iff {Ω₁ Ω₂ : Type*} {n : ℕ}
    {E₁ : (Ω₁ → ℝ) → ℝ} {X : Fin n → Ω₁ → ℝ}
    {E₂ : (Ω₂ → ℝ) → ℝ} {Y : Fin n → Ω₂ → ℝ} :
    IdenticallyDistributedVec E₁ X E₂ Y ↔
      ∀ φ : (Fin n → ℝ) → ℝ, IsLipFun φ → sublinearDist E₁ X φ = sublinearDist E₂ Y φ := by rfl

/-- **One-dimensional identical distribution** `X ≍_d Y` under sublinear expectations. -/
def IdenticallyDistributed {Ω₁ Ω₂ : Type*} (E₁ : (Ω₁ → ℝ) → ℝ) (X : Ω₁ → ℝ)
    (E₂ : (Ω₂ → ℝ) → ℝ) (Y : Ω₂ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, IsLipFun φ → E₁ (fun ω ↦ φ (X ω)) = E₂ (fun ω ↦ φ (Y ω))

/-- Definitional unfolding of `IdenticallyDistributed`. -/
theorem identicallyDistributed_def {Ω₁ Ω₂ : Type*} (E₁ : (Ω₁ → ℝ) → ℝ) (X : Ω₁ → ℝ)
    (E₂ : (Ω₂ → ℝ) → ℝ) (Y : Ω₂ → ℝ) :
    IdenticallyDistributed E₁ X E₂ Y =
      (∀ φ : ℝ → ℝ, IsLipFun φ → E₁ (fun ω ↦ φ (X ω)) = E₂ (fun ω ↦ φ (Y ω))) := by rfl

/-- Characterization of `IdenticallyDistributed`. -/
@[simp] theorem identicallyDistributed_iff {Ω₁ Ω₂ : Type*} {E₁ : (Ω₁ → ℝ) → ℝ} {X : Ω₁ → ℝ}
    {E₂ : (Ω₂ → ℝ) → ℝ} {Y : Ω₂ → ℝ} :
    IdenticallyDistributed E₁ X E₂ Y ↔
      ∀ φ : ℝ → ℝ, IsLipFun φ → E₁ (fun ω ↦ φ (X ω)) = E₂ (fun ω ↦ φ (Y ω)) := by rfl

/-- Reflexivity of `IdenticallyDistributed`. -/
theorem IdenticallyDistributed.refl {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    IdenticallyDistributed E X E X := fun _ _ ↦ rfl

/-- Symmetry of `IdenticallyDistributed`. -/
theorem IdenticallyDistributed.symm {Ω₁ Ω₂ : Type*} {E₁ : (Ω₁ → ℝ) → ℝ} {X : Ω₁ → ℝ}
    {E₂ : (Ω₂ → ℝ) → ℝ} {Y : Ω₂ → ℝ} (h : IdenticallyDistributed E₁ X E₂ Y) :
    IdenticallyDistributed E₂ Y E₁ X := fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of `IdenticallyDistributed`. -/
theorem IdenticallyDistributed.trans {Ω₁ Ω₂ Ω₃ : Type*} {E₁ : (Ω₁ → ℝ) → ℝ} {X : Ω₁ → ℝ}
    {E₂ : (Ω₂ → ℝ) → ℝ} {Y : Ω₂ → ℝ} {E₃ : (Ω₃ → ℝ) → ℝ} {Z : Ω₃ → ℝ}
    (h₁ : IdenticallyDistributed E₁ X E₂ Y) (h₂ : IdenticallyDistributed E₂ Y E₃ Z) :
    IdenticallyDistributed E₁ X E₃ Z := fun φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)

/-- Identically distributed random variables have equal upper expectation. -/
theorem IdenticallyDistributed.apply_eq {Ω₁ Ω₂ : Type*} {E₁ : (Ω₁ → ℝ) → ℝ} {X : Ω₁ → ℝ}
    {E₂ : (Ω₂ → ℝ) → ℝ} {Y : Ω₂ → ℝ} (h : IdenticallyDistributed E₁ X E₂ Y) :
    E₁ X = E₂ Y := h id isLipFun_id

/-- Identically distributed random variables have equal lower expectation. -/
theorem IdenticallyDistributed.lowerExpectation_eq {Ω₁ Ω₂ : Type*} {E₁ : (Ω₁ → ℝ) → ℝ}
    {X : Ω₁ → ℝ} {E₂ : (Ω₂ → ℝ) → ℝ} {Y : Ω₂ → ℝ} (h : IdenticallyDistributed E₁ X E₂ Y) :
    lowerExpectation E₁ X = lowerExpectation E₂ Y := by
  simp only [lowerExpectation_apply]
  exact congrArg Neg.neg (h (fun t ↦ -t) isLipFun_id.neg)

/-- **Peng's independence** of an `n`-vector `Y` from an `m`-vector `X` under `E`. -/
def IsIndependentVec {Ω : Type*} {m n : ℕ} (E : (Ω → ℝ) → ℝ)
    (X : Fin m → Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  ∀ φ : (Fin m → ℝ) × (Fin n → ℝ) → ℝ, IsLipFun φ →
    E (fun ω ↦ φ (fun i ↦ X i ω, fun j ↦ Y j ω)) =
      E (fun ω ↦ E (fun ω' ↦ φ (fun i ↦ X i ω, fun j ↦ Y j ω')))

/-- Definitional unfolding of `IsIndependentVec`. -/
theorem isIndependentVec_def {Ω : Type*} {m n : ℕ} (E : (Ω → ℝ) → ℝ)
    (X : Fin m → Ω → ℝ) (Y : Fin n → Ω → ℝ) :
    IsIndependentVec E X Y =
      (∀ φ : (Fin m → ℝ) × (Fin n → ℝ) → ℝ, IsLipFun φ →
        E (fun ω ↦ φ (fun i ↦ X i ω, fun j ↦ Y j ω)) =
          E (fun ω ↦ E (fun ω' ↦ φ (fun i ↦ X i ω, fun j ↦ Y j ω')))) := by rfl

/-- Characterization of `IsIndependentVec`. -/
@[simp] theorem isIndependentVec_iff {Ω : Type*} {m n : ℕ} {E : (Ω → ℝ) → ℝ}
    {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ} :
    IsIndependentVec E X Y ↔
      ∀ φ : (Fin m → ℝ) × (Fin n → ℝ) → ℝ, IsLipFun φ →
        E (fun ω ↦ φ (fun i ↦ X i ω, fun j ↦ Y j ω)) =
          E (fun ω ↦ E (fun ω' ↦ φ (fun i ↦ X i ω, fun j ↦ Y j ω'))) := by rfl

/-- **One-dimensional independence**: `Y` is independent of `X` under `E`. -/
def IsIndependent1D {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X Y : Ω → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, IsLipFun φ →
    E (fun ω ↦ φ (X ω, Y ω)) = E (fun ω ↦ E (fun ω' ↦ φ (X ω, Y ω')))

/-- Definitional unfolding of `IsIndependent1D`. -/
theorem isIndependent1D_def {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X Y : Ω → ℝ) :
    IsIndependent1D E X Y =
      (∀ φ : ℝ × ℝ → ℝ, IsLipFun φ →
        E (fun ω ↦ φ (X ω, Y ω)) = E (fun ω ↦ E (fun ω' ↦ φ (X ω, Y ω')))) := by rfl

/-- Characterization of `IsIndependent1D`. -/
@[simp] theorem isIndependent1D_iff {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X Y : Ω → ℝ} :
    IsIndependent1D E X Y ↔
      ∀ φ : ℝ × ℝ → ℝ, IsLipFun φ →
        E (fun ω ↦ φ (X ω, Y ω)) = E (fun ω ↦ E (fun ω' ↦ φ (X ω, Y ω'))) := by rfl

/-- The inner expectation slice `x ↦ E (fun ω' ↦ φ (x, Y ω'))` is globally Lipschitz with the
same Lipschitz constant as `φ`. -/
theorem isLipFun_inner_slice {Ω : Type*} {m n : ℕ} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E)
    {Y : Fin n → Ω → ℝ} (hY : ∀ j, Y j ∈ 𝓗)
    {φ : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} (hφ : IsLipFun φ) :
    IsLipFun (fun x : Fin m → ℝ ↦ E (fun ω' ↦ φ (x, fun j ↦ Y j ω'))) := by
  obtain ⟨K, hK⟩ := hφ
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  have hmem : ∀ x : Fin m → ℝ, (fun ω' ↦ φ (x, fun j ↦ Y j ω')) ∈ 𝓗 := fun x ↦ by
    have hslice : LipschitzWith K (fun y : Fin n → ℝ ↦ φ (x, y)) := by
      simpa [Function.comp_def] using
        hK.comp (LipschitzWith.prodMk (LipschitzWith.const x) LipschitzWith.id)
    exact hE.isLipClosed n Y (fun y ↦ φ (x, y)) hY ⟨K, hslice⟩
  rw [Real.dist_eq]
  have habs := hE.abs_sub_le (hmem x₁) (hmem x₂)
  have hle : ∀ ω', |φ (x₁, fun j ↦ Y j ω') - φ (x₂, fun j ↦ Y j ω')| ≤
      (K : ℝ) * dist x₁ x₂ := fun ω' ↦ by
    have h := hK.dist_le_mul (x₁, fun j ↦ Y j ω') (x₂, fun j ↦ Y j ω')
    simpa [Real.dist_eq, Prod.dist_eq] using h
  exact habs.trans (hE.le_const (hE.isLipClosed.abs_mem (𝓗.sub_mem (hmem x₁) (hmem x₂))) hle)

/-- **Finite independent sequence**: `X_k` is independent of `(X_0, ..., X_{k-1})` for all
`1 ≤ k < n`. -/
def IsIndependentFinSeq {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (X : Fin n → Ω → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
    IsIndependentVec E (fun i : Fin k ↦ X ⟨i.1, i.2.trans hk⟩) (fun _ : Fin 1 ↦ X ⟨k, hk⟩)

/-- Definitional unfolding of `IsIndependentFinSeq`. -/
theorem isIndependentFinSeq_def {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (X : Fin n → Ω → ℝ) :
    IsIndependentFinSeq E X =
      (∀ (k : ℕ) (hk : k < n), 1 ≤ k →
        IsIndependentVec E (fun i : Fin k ↦ X ⟨i.1, i.2.trans hk⟩)
          (fun _ : Fin 1 ↦ X ⟨k, hk⟩)) := by rfl

/-- Characterization of `IsIndependentFinSeq`. -/
@[simp] theorem isIndependentFinSeq_iff {Ω : Type*} {n : ℕ} {E : (Ω → ℝ) → ℝ}
    {X : Fin n → Ω → ℝ} :
    IsIndependentFinSeq E X ↔
      ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
        IsIndependentVec E (fun i : Fin k ↦ X ⟨i.1, i.2.trans hk⟩)
          (fun _ : Fin 1 ↦ X ⟨k, hk⟩) := by rfl

/-- **Countable independent sequence**: `X_k` is independent of `(X_0, ..., X_{k-1})` for all
`k ≥ 1`. -/
def IsIndependentSeq {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsIndependentVec E (fun i : Fin k ↦ X i.1) (fun _ : Fin 1 ↦ X k)

/-- Definitional unfolding of `IsIndependentSeq`. -/
theorem isIndependentSeq_def {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : ℕ → Ω → ℝ) :
    IsIndependentSeq E X =
      (∀ k : ℕ, 1 ≤ k →
        IsIndependentVec E (fun i : Fin k ↦ X i.1) (fun _ : Fin 1 ↦ X k)) := by rfl

/-- Characterization of `IsIndependentSeq`. -/
@[simp] theorem isIndependentSeq_iff {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X : ℕ → Ω → ℝ} :
    IsIndependentSeq E X ↔
      ∀ k : ℕ, 1 ≤ k →
        IsIndependentVec E (fun i : Fin k ↦ X i.1) (fun _ : Fin 1 ↦ X k) := by rfl

/-- Every countable independent sequence restricts to a finite independent sequence. -/
theorem IsIndependentSeq.take {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsIndependentSeq E X) (n : ℕ) : IsIndependentFinSeq E (fun i : Fin n ↦ X i.1) :=
  fun k _ hk ↦ hX k hk

/-- **Independent and identically distributed (i.i.d.) sequence** under `E`. -/
def IsIIDSeq {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  IsIndependentSeq E X ∧ ∀ i : ℕ, IdenticallyDistributed E (X i) E (X 0)

/-- Definitional unfolding of `IsIIDSeq`. -/
theorem isIIDSeq_def {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : ℕ → Ω → ℝ) :
    IsIIDSeq E X =
      (IsIndependentSeq E X ∧ ∀ i : ℕ, IdenticallyDistributed E (X i) E (X 0)) := by rfl

/-- Characterization of `IsIIDSeq`. -/
@[simp] theorem isIIDSeq_iff {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X : ℕ → Ω → ℝ} :
    IsIIDSeq E X ↔
      IsIndependentSeq E X ∧ ∀ i : ℕ, IdenticallyDistributed E (X i) E (X 0) := by rfl

/-- **Finite i.i.d. sequence** under `E`. -/
def IsIIDFinSeq {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (X : Fin n → Ω → ℝ) : Prop :=
  IsIndependentFinSeq E X ∧ ∀ i j : Fin n, IdenticallyDistributed E (X i) E (X j)

/-- Definitional unfolding of `IsIIDFinSeq`. -/
theorem isIIDFinSeq_def {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (X : Fin n → Ω → ℝ) :
    IsIIDFinSeq E X =
      (IsIndependentFinSeq E X ∧ ∀ i j : Fin n, IdenticallyDistributed E (X i) E (X j)) := by rfl

/-- Characterization of `IsIIDFinSeq`. -/
@[simp] theorem isIIDFinSeq_iff {Ω : Type*} {n : ℕ} {E : (Ω → ℝ) → ℝ} {X : Fin n → Ω → ℝ} :
    IsIIDFinSeq E X ↔
      IsIndependentFinSeq E X ∧ ∀ i j : Fin n, IdenticallyDistributed E (X i) E (X j) := by rfl

/-- Composing a 1D independent pair with Lipschitz functions preserves independence. -/
theorem IsIndependent1D.comp_lip {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X Y : Ω → ℝ}
    (hind : IsIndependent1D E X Y) {f g : ℝ → ℝ} (hf : IsLipFun f) (hg : IsLipFun g) :
    IsIndependent1D E (fun ω ↦ f (X ω)) (fun ω ↦ g (Y ω)) := by
  intro φ hφ
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kg, hKg⟩ := hg
  have hmap : LipschitzWith (Kf ⊔ Kg) (fun p : ℝ × ℝ ↦ (f p.1, g p.2)) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · exact (hKf.dist_le_mul p.1 q.1).trans
        (mul_le_mul (NNReal.coe_le_coe.mpr le_sup_left) (le_max_left _ _) dist_nonneg
          (Kf ⊔ Kg).coe_nonneg)
    · exact (hKg.dist_le_mul p.2 q.2).trans
        (mul_le_mul (NNReal.coe_le_coe.mpr le_sup_right) (le_max_right _ _) dist_nonneg
          (Kf ⊔ Kg).coe_nonneg)
  exact hind (fun p ↦ φ (f p.1, g p.2)) (hφ.comp hmap)

/-- Composing an independent sequence with a Lipschitz function preserves independence. -/
theorem IsIndependentSeq.comp_lip {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X : ℕ → Ω → ℝ}
    (hind : IsIndependentSeq E X) {f : ℝ → ℝ} (hf : IsLipFun f) :
    IsIndependentSeq E (fun i ω ↦ f (X i ω)) := by
  intro k hk φ hφ
  obtain ⟨Kf, hKf⟩ := hf
  have hmap : LipschitzWith Kf
      (fun p : (Fin k → ℝ) × (Fin 1 → ℝ) ↦ (fun i ↦ f (p.1 i), fun j ↦ f (p.2 j))) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · rw [dist_pi_le_iff (mul_nonneg Kf.coe_nonneg dist_nonneg)]
      intro i
      exact (hKf.dist_le_mul (p.1 i) (q.1 i)).trans
        (mul_le_mul_of_nonneg_left
          ((dist_le_pi_dist p.1 q.1 i).trans (le_max_left _ _)) Kf.coe_nonneg)
    · rw [dist_pi_le_iff (mul_nonneg Kf.coe_nonneg dist_nonneg)]
      intro j
      exact (hKf.dist_le_mul (p.2 j) (q.2 j)).trans
        (mul_le_mul_of_nonneg_left
          ((dist_le_pi_dist p.2 q.2 j).trans (le_max_right _ _)) Kf.coe_nonneg)
  exact hind k hk (fun p ↦ φ (fun i ↦ f (p.1 i), fun j ↦ f (p.2 j))) (hφ.comp hmap)

/-- Composing an i.i.d. sequence with a Lipschitz function preserves i.i.d. -/
theorem IsIIDSeq.comp_lip {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X : ℕ → Ω → ℝ}
    (hiid : IsIIDSeq E X) {f : ℝ → ℝ} (hf : IsLipFun f) :
    IsIIDSeq E (fun i ω ↦ f (X i ω)) := by
  refine ⟨hiid.1.comp_lip hf, fun i φ hφ ↦ ?_⟩
  obtain ⟨Kf, hKf⟩ := hf
  exact hiid.2 i (fun t ↦ φ (f t)) (hφ.comp hKf)

end DistAndIndep

/-! ### 4. Maximal distributions and uniform integrability (Definition 2.9, eq. `eqeq3`) -/

section MaximalAndUI

/-- **Multidimensional maximal distribution** on a nonempty bounded closed convex set
`Λ ⊆ ℝ^n`. -/
def IsMaximalVec {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (Λ : Set (Fin n → ℝ))
    (X : Fin n → Ω → ℝ) : Prop :=
  Λ.Nonempty ∧ Bornology.IsBounded Λ ∧ IsClosed Λ ∧ Convex ℝ Λ ∧
    ∀ φ : (Fin n → ℝ) → ℝ, IsLipFun φ →
      E (fun ω ↦ φ (fun i ↦ X i ω)) = sSup (φ '' Λ)

/-- Definitional unfolding of `IsMaximalVec`. -/
theorem isMaximalVec_def {Ω : Type*} {n : ℕ} (E : (Ω → ℝ) → ℝ) (Λ : Set (Fin n → ℝ))
    (X : Fin n → Ω → ℝ) :
    IsMaximalVec E Λ X =
      (Λ.Nonempty ∧ Bornology.IsBounded Λ ∧ IsClosed Λ ∧ Convex ℝ Λ ∧
        ∀ φ : (Fin n → ℝ) → ℝ, IsLipFun φ →
          E (fun ω ↦ φ (fun i ↦ X i ω)) = sSup (φ '' Λ)) := by rfl

/-- **One-dimensional maximal distribution** `X ≍_d M_{[μ_lo, μ_hi]}`. -/
def IsMaximal1D {Ω : Type*} (E : (Ω → ℝ) → ℝ) (μ_lo μ_hi : ℝ) (X : Ω → ℝ) : Prop :=
  μ_lo ≤ μ_hi ∧ ∀ φ : ℝ → ℝ, IsLipFun φ →
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi)

/-- Definitional unfolding of `IsMaximal1D`. -/
theorem isMaximal1D_def {Ω : Type*} (E : (Ω → ℝ) → ℝ) (μ_lo μ_hi : ℝ) (X : Ω → ℝ) :
    IsMaximal1D E μ_lo μ_hi X =
      (μ_lo ≤ μ_hi ∧ ∀ φ : ℝ → ℝ, IsLipFun φ →
        E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi)) := by rfl

/-- Characterization of `IsMaximal1D`. -/
@[simp] theorem isMaximal1D_iff {Ω : Type*} {E : (Ω → ℝ) → ℝ} {μ_lo μ_hi : ℝ} {X : Ω → ℝ} :
    IsMaximal1D E μ_lo μ_hi X ↔
      μ_lo ≤ μ_hi ∧ ∀ φ : ℝ → ℝ, IsLipFun φ →
        E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) := by rfl

/-- Every continuous function on `[μ_lo, μ_hi]` (`μ_lo ≤ μ_hi`) attains its supremum on
`Set.Icc μ_lo μ_hi`. -/
theorem exists_mem_Icc_eq_sSup {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) {φ : ℝ → ℝ}
    (hφ : Continuous φ) :
    ∃ x ∈ Set.Icc μ_lo μ_hi, φ x = sSup (φ '' Set.Icc μ_lo μ_hi) := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hμ) hφ.continuousOn
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (isCompact_Icc.image hφ).bddAbove ⟨x, hx, rfl⟩
  · exact csSup_le ((Set.nonempty_Icc.mpr hμ).image φ) fun y ⟨z, hz, hy⟩ ↦ hy ▸ hmax hz

/-- Upper mean of a 1D maximal random variable: `E X = μ_hi`. -/
theorem IsMaximal1D.apply_eq {Ω : Type*} {E : (Ω → ℝ) → ℝ} {μ_lo μ_hi : ℝ} {X : Ω → ℝ}
    (hX : IsMaximal1D E μ_lo μ_hi X) : E X = μ_hi := by
  have h := hX.2 id isLipFun_id
  simpa [Set.image_id, csSup_Icc hX.1] using h

/-- Lower mean of a 1D maximal random variable: `lowerExpectation E X = μ_lo`. -/
theorem IsMaximal1D.lowerExpectation_eq {Ω : Type*} {E : (Ω → ℝ) → ℝ} {μ_lo μ_hi : ℝ}
    {X : Ω → ℝ} (hX : IsMaximal1D E μ_lo μ_hi X) : lowerExpectation E X = μ_lo := by
  rw [lowerExpectation_apply]
  have h := hX.2 (fun t ↦ -t) isLipFun_id.neg
  change -E (fun ω ↦ -X ω) = μ_lo
  rw [h]
  have himg : (fun t : ℝ ↦ -t) '' Set.Icc μ_lo μ_hi = Set.Icc (-μ_hi) (-μ_lo) := by
    ext y; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
  rw [himg, csSup_Icc (neg_le_neg hX.1), neg_neg]

/-- **Uniform integrability** under `E`: `lim_{λ → ∞} E[(|X| - λ)^+] = 0`. -/
def IsUniformlyIntegrable {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : Prop :=
  Tendsto (fun lam : ℝ ↦ E (fun ω ↦ Max.max (|X ω| - lam) 0)) atTop (𝓝 0)

/-- Definitional unfolding of `IsUniformlyIntegrable`. -/
theorem isUniformlyIntegrable_def {Ω : Type*} (E : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    IsUniformlyIntegrable E X =
      Tendsto (fun lam : ℝ ↦ E (fun ω ↦ Max.max (|X ω| - lam) 0)) atTop (𝓝 0) := by rfl

/-- Characterization of `IsUniformlyIntegrable`. -/
@[simp] theorem isUniformlyIntegrable_iff {Ω : Type*} {E : (Ω → ℝ) → ℝ} {X : Ω → ℝ} :
    IsUniformlyIntegrable E X ↔
      Tendsto (fun lam : ℝ ↦ E (fun ω ↦ Max.max (|X ω| - lam) 0)) atTop (𝓝 0) := by rfl

/-- Every 1D maximally distributed random variable is uniformly integrable. -/
theorem IsMaximal1D.isUniformlyIntegrable {Ω : Type*} {E : (Ω → ℝ) → ℝ}
    {μ_lo μ_hi : ℝ} {X : Ω → ℝ} (hX : IsMaximal1D E μ_lo μ_hi X) :
    IsUniformlyIntegrable E X := by
  rw [isUniformlyIntegrable_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Max.max |μ_lo| |μ_hi|)] with lam hlam
  have hlip : IsLipFun (fun x : ℝ ↦ Max.max (|x| - lam) 0) :=
    (isLipFun_id.abs.sub (isLipFun_const lam)).posPart
  rw [hX.2 _ hlip]
  symm
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Set.nonempty_Icc.mpr hX.1).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxabs : |x| ≤ Max.max |μ_lo| |μ_hi| := abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le μ_lo).trans hx.1),
        hx.2.trans ((le_abs_self μ_hi).trans (le_max_right _ _))⟩
    exact max_le (by linarith) le_rfl
  · exact le_csSup (isCompact_Icc.image hlip.continuous).bddAbove
      ⟨μ_lo, ⟨le_rfl, hX.1⟩, by
        have : |μ_lo| - lam ≤ 0 := by linarith [le_max_left |μ_lo| |μ_hi|]
        exact max_eq_right this⟩

end MaximalAndUI

/-! ### 5. Weakly compact credal representation, capacities, and minimax MLE (Section 3) -/

section CredalAndMLE

/-- **Weakly compact credal representation** of `(Ω, 𝓗, E)` by a weakly compact nonempty set
`ℳ ⊆ ProbabilityMeasure Ω`. -/
def CredalRepresented {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    (𝓗 : Submodule ℝ (Ω → ℝ)) (E : (Ω → ℝ) → ℝ) (ℳ : Set (ProbabilityMeasure Ω)) : Prop :=
  ℳ.Nonempty ∧ IsCompact ℳ ∧
    ∀ X ∈ 𝓗,
      (∀ P ∈ ℳ, Integrable X (P : Measure Ω)) ∧
      (∃ P ∈ ℳ, E X = ∫ ω, X ω ∂(P : Measure Ω)) ∧
      E X = upperExpectation (ProbabilityMeasure.toMeasure '' ℳ) X

/-- Definitional unfolding of `CredalRepresented`. -/
theorem credalRepresented_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω]
    (𝓗 : Submodule ℝ (Ω → ℝ)) (E : (Ω → ℝ) → ℝ) (ℳ : Set (ProbabilityMeasure Ω)) :
    CredalRepresented 𝓗 E ℳ =
      (ℳ.Nonempty ∧ IsCompact ℳ ∧
        ∀ X ∈ 𝓗,
          (∀ P ∈ ℳ, Integrable X (P : Measure Ω)) ∧
          (∃ P ∈ ℳ, E X = ∫ ω, X ω ∂(P : Measure Ω)) ∧
          E X = upperExpectation (ProbabilityMeasure.toMeasure '' ℳ) X) := by rfl

/-- Joint point-sample capacity `V(x₁, ..., xₙ) := sup_{P ∈ ℳ} P(X₁ = x₁, ..., Xₙ = xₙ)`. -/
noncomputable def sampleCapacity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ℳ : Set (ProbabilityMeasure Ω)) (X : Fin n → Ω → ℝ) (x : Fin n → ℝ) : ℝ :=
  upperProb (ProbabilityMeasure.toMeasure '' ℳ) {ω | ∀ i, X i ω = x i}

/-- Definitional unfolding of `sampleCapacity`. -/
theorem sampleCapacity_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ℳ : Set (ProbabilityMeasure Ω)) (X : Fin n → Ω → ℝ) :
    sampleCapacity ℳ X =
      fun x ↦ upperProb (ProbabilityMeasure.toMeasure '' ℳ) {ω | ∀ i, X i ω = x i} := by rfl

/-- Evaluation of `sampleCapacity`. -/
@[simp] theorem sampleCapacity_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ℳ : Set (ProbabilityMeasure Ω)) (X : Fin n → Ω → ℝ) (x : Fin n → ℝ) :
    sampleCapacity ℳ X x =
      upperProb (ProbabilityMeasure.toMeasure '' ℳ) {ω | ∀ i, X i ω = x i} := by rfl

/-- Marginal point-sample capacity `V(X = x*) := sup_{P ∈ ℳ} P(X = x*)`. -/
noncomputable def singleCapacity {Ω : Type*} [MeasurableSpace Ω]
    (ℳ : Set (ProbabilityMeasure Ω)) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  upperProb (ProbabilityMeasure.toMeasure '' ℳ) {ω | X ω = x}

/-- Definitional unfolding of `singleCapacity`. -/
theorem singleCapacity_def {Ω : Type*} [MeasurableSpace Ω]
    (ℳ : Set (ProbabilityMeasure Ω)) (X : Ω → ℝ) :
    singleCapacity ℳ X =
      fun x ↦ upperProb (ProbabilityMeasure.toMeasure '' ℳ) {ω | X ω = x} := by rfl

/-- Evaluation of `singleCapacity`. -/
@[simp] theorem singleCapacity_apply {Ω : Type*} [MeasurableSpace Ω]
    (ℳ : Set (ProbabilityMeasure Ω)) (X : Ω → ℝ) (x : ℝ) :
    singleCapacity ℳ X x =
      upperProb (ProbabilityMeasure.toMeasure '' ℳ) {ω | X ω = x} := by rfl

/-- Explicit maximal likelihood function `V(x₁, ..., xₙ; μ_lo, μ_hi)`: `1` if
`μ_lo ≤ x_i ≤ μ_hi` for all `i` (with `μ_lo ≤ μ_hi`), else `0`. -/
noncomputable def maximalLikelihood {n : ℕ} (x : Fin n → ℝ) (μ_lo μ_hi : ℝ) : ℝ :=
  if μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi then 1 else 0

/-- Definitional unfolding of `maximalLikelihood`. -/
theorem maximalLikelihood_def {n : ℕ} (x : Fin n → ℝ) :
    maximalLikelihood x =
      fun μ_lo μ_hi ↦ if μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi then 1 else 0 := by rfl

/-- Evaluation of `maximalLikelihood`. -/
@[simp] theorem maximalLikelihood_apply {n : ℕ} (x : Fin n → ℝ) (μ_lo μ_hi : ℝ) :
    maximalLikelihood x μ_lo μ_hi =
      if μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi then 1 else 0 := by rfl

/-- **Minimax MLE optimality criterion**: `(μ_lo_hat, μ_hi_hat)` maximizes the likelihood `V`
over `{μ_lo ≤ μ_hi}` and minimizes the uncertainty `Δ = μ_hi - μ_lo` among all maximizers. -/
def IsMinimaxMLE (V : ℝ → ℝ → ℝ) (μ_lo_hat μ_hi_hat : ℝ) : Prop :=
  μ_lo_hat ≤ μ_hi_hat ∧
    (∀ μ_lo μ_hi, μ_lo ≤ μ_hi → V μ_lo μ_hi ≤ V μ_lo_hat μ_hi_hat) ∧
    (∀ μ_lo μ_hi, μ_lo ≤ μ_hi → V μ_lo μ_hi = V μ_lo_hat μ_hi_hat →
      μ_hi_hat - μ_lo_hat ≤ μ_hi - μ_lo)

/-- Definitional unfolding of `IsMinimaxMLE`. -/
theorem isMinimaxMLE_def (V : ℝ → ℝ → ℝ) (μ_lo_hat μ_hi_hat : ℝ) :
    IsMinimaxMLE V μ_lo_hat μ_hi_hat =
      (μ_lo_hat ≤ μ_hi_hat ∧
        (∀ μ_lo μ_hi, μ_lo ≤ μ_hi → V μ_lo μ_hi ≤ V μ_lo_hat μ_hi_hat) ∧
        (∀ μ_lo μ_hi, μ_lo ≤ μ_hi → V μ_lo μ_hi = V μ_lo_hat μ_hi_hat →
          μ_hi_hat - μ_lo_hat ≤ μ_hi - μ_lo)) := by rfl

/-- Characterization of `IsMinimaxMLE`. -/
@[simp] theorem isMinimaxMLE_iff {V : ℝ → ℝ → ℝ} {μ_lo_hat μ_hi_hat : ℝ} :
    IsMinimaxMLE V μ_lo_hat μ_hi_hat ↔
      μ_lo_hat ≤ μ_hi_hat ∧
        (∀ μ_lo μ_hi, μ_lo ≤ μ_hi → V μ_lo μ_hi ≤ V μ_lo_hat μ_hi_hat) ∧
        (∀ μ_lo μ_hi, μ_lo ≤ μ_hi → V μ_lo μ_hi = V μ_lo_hat μ_hi_hat →
          μ_hi_hat - μ_lo_hat ≤ μ_hi - μ_lo) := by rfl

end CredalAndMLE

end Papers.arxiv_2301_05354
