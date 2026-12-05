module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria del Pilar Romero de la Rosa, "On
   set-convergence statistically modulated", arXiv:2307.02221, https://arxiv.org/abs/2307.02221.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02221.ModulusCompatibility
public import Papers.arxiv_2307_02221.WijsmanDistance

/-!
# Wijsman Modulated Statistical and Strong Cesàro Set-Convergence

This module formalizes Wijsman statistical convergence (`IsWijsmanStatConv`, `wijsmanStatClass`),
Wijsman $f$-statistical convergence (`IsWijsmanModulusStatConv`, `wijsmanModulusStatClass`),
and Wijsman strong Cesàro and $f$-strong Cesàro convergence (`IsWijsmanCesaroConv`,
`wijsmanCesaroClass`, `IsWijsmanModulusCesaroConv`, `wijsmanModulusCesaroClass`) on the hyperspace
`TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) of nonempty closed subsets of a metric or
pseudometric space $X$, together with the Section 2 equivalence and converse theorems for
$WS = WS^f$ and $WN = WN^f$ of Romero de la Rosa (`arXiv:2307.02221`) in Lean with standard
axioms.

## Main declarations

* **Wijsman statistical and $f$-statistical convergence (`WS`, `WS^f`)**:
  `IsWijsmanStatConv`, `wijsmanStatClass`, `IsWijsmanModulusStatConv`, `wijsmanModulusStatClass`,
  `isWijsmanModulusStatConv_iff_tendsto`, `isWijsmanModulusStatConv_id_iff`,
  `wijsmanModulusStatClass_id`, `IsWijsmanConv.isWijsmanStatConv`,
  `IsWijsmanConv.isWijsmanModulusStatConv`, `IsWijsmanStatConv.unique`,
  `IsWijsmanModulusStatConv.unique`.
* **Compatibility vs. $f$-statistical Wijsman convergence**:
  `IsWijsmanModulusStatConv.isWijsmanStatConv`, `wijsmanModulusStatClass_subset_wijsmanStatClass`,
  `IsCompatibleModulus.isWijsmanModulusStatConv_iff_isWijsmanStatConv`,
  `IsCompatibleModulus.wijsmanModulusStatClass_eq`,
  `isCompatibleModulus_of_wijsmanStatClass_eq`, `wijsmanStatClass_eq_iff_isCompatibleModulus`,
  `wijsmanStatClass_real_eq_iff_isCompatibleModulus`,
  `wijsmanStatClass_complex_eq_iff_isCompatibleModulus`.
* **Wijsman strong Cesàro and $f$-strong Cesàro convergence (`WN`, `WN^f`)**:
  `IsWijsmanCesaroConv`, `wijsmanCesaroClass`, `IsWijsmanModulusCesaroConv`,
  `wijsmanModulusCesaroClass`, `isWijsmanModulusCesaroConv_id_iff`, `wijsmanModulusCesaroClass_id`,
  `IsWijsmanCesaroConv.unique`, `IsWijsmanModulusCesaroConv.unique`,
  `IsWijsmanModulusCesaroConv.isWijsmanCesaroConv`,
  `wijsmanModulusCesaroClass_subset_wijsmanCesaroClass`,
  `IsCompatibleModulus.isWijsmanModulusCesaroConv_iff_isWijsmanCesaroConv`,
  `IsCompatibleModulus.wijsmanModulusCesaroClass_eq`,
  `isCompatibleModulus_of_wijsmanCesaroClass_eq`,
  `wijsmanCesaroClass_eq_iff_isCompatibleModulus`,
  `wijsmanCesaroClass_real_eq_iff_isCompatibleModulus`,
  `wijsmanCesaroClass_complex_eq_iff_isCompatibleModulus`.

## Source correspondence

Corresponds to Section 1 and Section 2 of Romero de la Rosa (`arXiv:2307.02221`) up through
the equivalence and converse theorems for `WS = WS^f` and `WN = WN^f` (uniform integrability and
`WN^f = WS^f ∩ WI` are in `WijsmanUniformIntegrability.lean`):
* Statistical Wijsman definitions (`main.tex` lines 123–146, 192–195):
  `IsWijsmanStatConv`, `wijsmanStatClass`, `IsWijsmanModulusStatConv`, `wijsmanModulusStatClass`,
  `isWijsmanModulusStatConv_iff_tendsto`.
* Statistical equivalence and converse (`\label{th1compatible}` and `\label{converse1}`,
  `main.tex` lines 198–256):
  `IsCompatibleModulus.isWijsmanModulusStatConv_iff_isWijsmanStatConv`,
  `IsCompatibleModulus.wijsmanModulusStatClass_eq`,
  `isCompatibleModulus_of_wijsmanStatClass_eq`, `wijsmanStatClass_eq_iff_isCompatibleModulus`.
* Strong Cesàro definitions, equivalence, and converse (`\label{th2compatible}` and
  `\label{converse2}`, `main.tex` lines 258–312):
  `IsWijsmanCesaroConv`, `IsWijsmanModulusCesaroConv`,
  `IsCompatibleModulus.isWijsmanModulusCesaroConv_iff_isWijsmanCesaroConv`,
  `isCompatibleModulus_of_wijsmanCesaroClass_eq`, `wijsmanCesaroClass_eq_iff_isCompatibleModulus`.
-/

@[expose] public section

open PaperLib
open scoped NNReal Topology ENNReal

namespace Papers.arxiv_2307_02221

/-! ### 1. Wijsman statistical and $f$-statistical convergence (`WS`, `WS^f`) -/

section WijsmanStatConv

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman statistical convergence (`A_n →^{WS} L`, Nuray–Rhoades 1995): for every `x : X`, the
point-to-set distance sequence `n ↦ d(x, A_n)` converges statistically to `d(x, L)`. -/
def IsWijsmanStatConv (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, Filter.IsStatisticallyConvergentTo
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanStatConv`. -/
theorem isWijsmanStatConv_def (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanStatConv A L =
      ∀ x : X, Filter.IsStatisticallyConvergentTo
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanStatConv`. -/
@[simp, grind =]
theorem isWijsmanStatConv_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanStatConv A L ↔
      ∀ x : X, Filter.IsStatisticallyConvergentTo
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WS` of Wijsman statistically convergent sequences in $\mathrm{CL}(X)$. -/
def wijsmanStatClass (X : Type*) [PseudoMetricSpace X] :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanStatConv A L}

/-- Definitional unfolding of `wijsmanStatClass`. -/
theorem wijsmanStatClass_def (X : Type*) [PseudoMetricSpace X] :
    wijsmanStatClass X =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanStatConv A L} := rfl

/-- Membership characterization for `wijsmanStatClass`. -/
@[simp, grind =]
theorem mem_wijsmanStatClass_iff {X : Type*} [PseudoMetricSpace X]
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanStatClass X ↔ ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanStatConv A L :=
  Iff.rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman $f$-statistical convergence (`A_n →^{WS^f} L`, Bhardwaj–Dhawan 2016): for every
`x : X`, the point-to-set distance sequence `n ↦ d(x, A_n)` converges $f$-statistically to
`d(x, L)`. -/
def IsWijsmanModulusStatConv (f : ℝ≥0 → ℝ≥0) (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsModulusStatConv f
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanModulusStatConv`. -/
theorem isWijsmanModulusStatConv_def (f : ℝ≥0 → ℝ≥0)
    (A : ℕ → TopologicalSpace.NonemptyCloseds X) (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanModulusStatConv f A L =
      ∀ x : X, IsModulusStatConv f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanModulusStatConv`. -/
@[simp, grind =]
theorem isWijsmanModulusStatConv_iff {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusStatConv f A L ↔
      ∀ x : X, IsModulusStatConv f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WS^f` of Wijsman $f$-statistically convergent sequences in $\mathrm{CL}(X)$. -/
def wijsmanModulusStatClass (X : Type*) [PseudoMetricSpace X] (f : ℝ≥0 → ℝ≥0) :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanModulusStatConv f A L}

/-- Definitional unfolding of `wijsmanModulusStatClass`. -/
theorem wijsmanModulusStatClass_def (X : Type*) [PseudoMetricSpace X] (f : ℝ≥0 → ℝ≥0) :
    wijsmanModulusStatClass X f =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanModulusStatConv f A L} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanModulusStatClass`. -/
@[simp, grind =]
theorem mem_wijsmanModulusStatClass_iff {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanModulusStatClass X f ↔
      ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanModulusStatConv f A L := Iff.rfl

/-- Explicit modulus-ratio limit characterization of `IsWijsmanModulusStatConv`: for every `x : X`
and `ε > 0`, `f (#{1 ≤ k ≤ n | ε < |d(x, A_k) - d(x, L)|}) / f n → 0` as `n → ∞`. -/
theorem isWijsmanModulusStatConv_iff_tendsto {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusStatConv f A L ↔
      ∀ (x : X), ∀ ε > 0, Filter.Tendsto
        (fun n : ℕ ↦
          (f (Dynamics.prefixCardIcc
            {k : ℕ | ε < |Metric.infDist x (A k : Set X) - Metric.infDist x (L : Set X)|}
            n) : ℝ) / (f n : ℝ))
        Filter.atTop (𝓝 0) := by
  simp only [isWijsmanModulusStatConv_iff, isModulusStatConv_iff, Filter.hasModulusDensity_iff,
    Real.dist_eq]

/-- At the identity modulus `id`, Wijsman $f$-statistical convergence coincides with classical
Wijsman statistical convergence. -/
theorem isWijsmanModulusStatConv_id_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusStatConv id A L ↔ IsWijsmanStatConv A L := by
  simp only [isWijsmanModulusStatConv_iff, isWijsmanStatConv_iff, isModulusStatConv_id_iff]

/-- At the identity modulus `id`, `wijsmanModulusStatClass X id = wijsmanStatClass X`. -/
@[simp]
theorem wijsmanModulusStatClass_id : wijsmanModulusStatClass X id = wijsmanStatClass X := by
  ext A
  simp only [mem_wijsmanModulusStatClass_iff, mem_wijsmanStatClass_iff,
    isWijsmanModulusStatConv_id_iff]

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman statistically convergent to its value. -/
theorem isWijsmanStatConv_const (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanStatConv (fun _ ↦ L) L :=
  fun x ↦ Filter.isStatisticallyConvergentTo_const (Metric.infDist x (L : Set X))

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman $f$-statistically convergent to its
value for any modulus function `f`. -/
theorem isWijsmanModulusStatConv_const {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanModulusStatConv f (fun _ ↦ L) L :=
  fun x ↦ isModulusStatConv_const hf (Metric.infDist x (L : Set X))

/-- Classical Wijsman convergence implies Wijsman statistical convergence. -/
theorem IsWijsmanConv.isWijsmanStatConv {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanConv A L) : IsWijsmanStatConv A L :=
  fun x ↦ (isWijsmanConv_iff.mp h x).isStatisticallyConvergentTo

/-- For any unbounded modulus function `f`, classical Wijsman convergence implies Wijsman
$f$-statistical convergence. -/
theorem IsWijsmanConv.isWijsmanModulusStatConv {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanConv A L) : IsWijsmanModulusStatConv f A L :=
  fun x ↦ Tendsto.isModulusStatConv hf (isWijsmanConv_iff.mp h x)

/-- **Bhardwaj–Dhawan Inclusion** (2016): for every modulus function `f`, Wijsman $f$-statistical
convergence implies Wijsman statistical convergence. -/
theorem IsWijsmanModulusStatConv.isWijsmanStatConv {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanModulusStatConv f A L) :
    IsWijsmanStatConv A L :=
  fun x ↦ (isWijsmanModulusStatConv_iff.mp h x).isStatisticallyConvergentTo hf

/-- For every modulus function `f`, `wijsmanModulusStatClass X f ⊆ wijsmanStatClass X`. -/
theorem wijsmanModulusStatClass_subset_wijsmanStatClass {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanModulusStatClass X f ⊆ wijsmanStatClass X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.isWijsmanStatConv hf⟩

/-- Equivalence of Wijsman $f$-statistical and Wijsman statistical convergence for any compatible
modulus function `f`. -/
theorem IsCompatibleModulus.isWijsmanModulusStatConv_iff_isWijsmanStatConv {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusStatConv f A L ↔ IsWijsmanStatConv A L :=
  forall_congr' fun _ ↦ hf.isModulusStatConv_iff_isStatisticallyConvergentTo

/-- For any compatible modulus function `f`, `wijsmanStatClass X = wijsmanModulusStatClass X f`. -/
theorem IsCompatibleModulus.wijsmanModulusStatClass_eq {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) :
    wijsmanStatClass X = wijsmanModulusStatClass X f := by
  ext A
  simp only [mem_wijsmanStatClass_iff, mem_wijsmanModulusStatClass_iff,
    hf.isWijsmanModulusStatConv_iff_isWijsmanStatConv]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of Wijsman statistical limits in $\mathrm{CL}(X)$ over any metric space $X$. -/
theorem IsWijsmanStatConv.unique {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanStatConv A L₁) (h₂ : IsWijsmanStatConv A L₂) : L₁ = L₂ :=
  nonemptyCloseds_eq_of_forall_infDist_eq fun x ↦
    (isWijsmanStatConv_iff.mp h₁ x).unique (isWijsmanStatConv_iff.mp h₂ x)

/-- Uniqueness of Wijsman $f$-statistical limits in $\mathrm{CL}(X)$ for any modulus function `f`
over a metric space $X$. -/
theorem IsWijsmanModulusStatConv.unique {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanModulusStatConv f A L₁) (h₂ : IsWijsmanModulusStatConv f A L₂) : L₁ = L₂ :=
  (h₁.isWijsmanStatConv hf).unique (h₂.isWijsmanStatConv hf)

end Metric

end WijsmanStatConv

/-! ### 2. Wijsman strong Cesàro and $f$-strong Cesàro convergence (`WN`, `WN^f`) -/

section WijsmanCesaroConv

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman strong Cesàro convergence (`A_n →^{WN} L`, Nuray–Rhoades 1995): for every `x : X`,
the point-to-set distance sequence `n ↦ d(x, A_n)` is strong Cesàro convergent to `d(x, L)`. -/
def IsWijsmanCesaroConv (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsStrongCesaroConv
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanCesaroConv`. -/
theorem isWijsmanCesaroConv_def (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanCesaroConv A L =
      ∀ x : X, IsStrongCesaroConv
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanCesaroConv`. -/
@[simp, grind =]
theorem isWijsmanCesaroConv_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanCesaroConv A L ↔
      ∀ x : X, IsStrongCesaroConv
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WN` of Wijsman strong Cesàro convergent sequences in $\mathrm{CL}(X)$. -/
def wijsmanCesaroClass (X : Type*) [PseudoMetricSpace X] :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanCesaroConv A L}

/-- Definitional unfolding of `wijsmanCesaroClass`. -/
theorem wijsmanCesaroClass_def (X : Type*) [PseudoMetricSpace X] :
    wijsmanCesaroClass X =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanCesaroConv A L} := rfl

/-- Membership characterization for `wijsmanCesaroClass`. -/
@[simp, grind =]
theorem mem_wijsmanCesaroClass_iff {X : Type*} [PseudoMetricSpace X]
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanCesaroClass X ↔ ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanCesaroConv A L :=
  Iff.rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman $f$-strong Cesàro convergence (`A_n →^{WN^f} L`): for every `x : X`, the point-to-set
distance sequence `n ↦ d(x, A_n)` is $f$-strong Cesàro convergent to `d(x, L)`. -/
def IsWijsmanModulusCesaroConv (f : ℝ≥0 → ℝ≥0) (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsModulusCesaroConv f
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanModulusCesaroConv`. -/
theorem isWijsmanModulusCesaroConv_def (f : ℝ≥0 → ℝ≥0)
    (A : ℕ → TopologicalSpace.NonemptyCloseds X) (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanModulusCesaroConv f A L =
      ∀ x : X, IsModulusCesaroConv f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanModulusCesaroConv`. -/
@[simp, grind =]
theorem isWijsmanModulusCesaroConv_iff {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusCesaroConv f A L ↔
      ∀ x : X, IsModulusCesaroConv f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WN^f` of Wijsman $f$-strong Cesàro convergent sequences in $\mathrm{CL}(X)$. -/
def wijsmanModulusCesaroClass (X : Type*) [PseudoMetricSpace X] (f : ℝ≥0 → ℝ≥0) :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanModulusCesaroConv f A L}

/-- Definitional unfolding of `wijsmanModulusCesaroClass`. -/
theorem wijsmanModulusCesaroClass_def (X : Type*) [PseudoMetricSpace X] (f : ℝ≥0 → ℝ≥0) :
    wijsmanModulusCesaroClass X f =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanModulusCesaroConv f A L} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanModulusCesaroClass`. -/
@[simp, grind =]
theorem mem_wijsmanModulusCesaroClass_iff {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanModulusCesaroClass X f ↔
      ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanModulusCesaroConv f A L := Iff.rfl

/-- At the identity modulus `id`, Wijsman $f$-strong Cesàro convergence coincides with Wijsman
strong Cesàro convergence. -/
theorem isWijsmanModulusCesaroConv_id_iff {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusCesaroConv id A L ↔ IsWijsmanCesaroConv A L := by
  simp only [isWijsmanModulusCesaroConv_iff, isWijsmanCesaroConv_iff, isModulusCesaroConv_id_iff]

/-- At the identity modulus `id`, `wijsmanModulusCesaroClass X id = wijsmanCesaroClass X`. -/
@[simp]
theorem wijsmanModulusCesaroClass_id : wijsmanModulusCesaroClass X id = wijsmanCesaroClass X := by
  ext A
  simp only [mem_wijsmanModulusCesaroClass_iff, mem_wijsmanCesaroClass_iff,
    isWijsmanModulusCesaroConv_id_iff]

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman strong Cesàro convergent to its value. -/
theorem isWijsmanCesaroConv_const (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanCesaroConv (fun _ ↦ L) L :=
  fun x ↦ isStrongCesaroConv_const (Metric.infDist x (L : Set X))

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman $f$-strong Cesàro convergent to its
value for any modulus function `f`. -/
theorem isWijsmanModulusCesaroConv_const {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanModulusCesaroConv f (fun _ ↦ L) L :=
  fun x ↦ isModulusCesaroConv_const hf (Metric.infDist x (L : Set X))

/-- Wijsman strong Cesàro convergence implies Wijsman statistical convergence. -/
theorem IsWijsmanCesaroConv.isWijsmanStatConv {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanCesaroConv A L) :
    IsWijsmanStatConv A L :=
  fun x ↦ (isWijsmanCesaroConv_iff.mp h x).isStatisticallyConvergentTo

/-- For every modulus function `f`, Wijsman $f$-strong Cesàro convergence implies Wijsman strong
Cesàro convergence. -/
theorem IsWijsmanModulusCesaroConv.isWijsmanCesaroConv {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanModulusCesaroConv f A L) :
    IsWijsmanCesaroConv A L :=
  fun x ↦ (isWijsmanModulusCesaroConv_iff.mp h x).isStrongCesaroConv hf

/-- For every modulus function `f`, `wijsmanModulusCesaroClass X f ⊆ wijsmanCesaroClass X`. -/
theorem wijsmanModulusCesaroClass_subset_wijsmanCesaroClass {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanModulusCesaroClass X f ⊆ wijsmanCesaroClass X :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.isWijsmanCesaroConv hf⟩

/-- Equivalence of Wijsman $f$-strong Cesàro and Wijsman strong Cesàro convergence for any
compatible modulus function `f`. -/
theorem IsCompatibleModulus.isWijsmanModulusCesaroConv_iff_isWijsmanCesaroConv {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanModulusCesaroConv f A L ↔ IsWijsmanCesaroConv A L :=
  forall_congr' fun _ ↦ hf.isModulusCesaroConv_iff_isStrongCesaroConv

/-- For any compatible modulus function `f`,
`wijsmanCesaroClass X = wijsmanModulusCesaroClass X f`. -/
theorem IsCompatibleModulus.wijsmanModulusCesaroClass_eq {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) :
    wijsmanCesaroClass X = wijsmanModulusCesaroClass X f := by
  ext A
  simp only [mem_wijsmanCesaroClass_iff, mem_wijsmanModulusCesaroClass_iff,
    hf.isWijsmanModulusCesaroConv_iff_isWijsmanCesaroConv]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of Wijsman strong Cesàro limits in $\mathrm{CL}(X)$ over any metric space $X$. -/
theorem IsWijsmanCesaroConv.unique {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanCesaroConv A L₁) (h₂ : IsWijsmanCesaroConv A L₂) : L₁ = L₂ :=
  h₁.isWijsmanStatConv.unique h₂.isWijsmanStatConv

/-- Uniqueness of Wijsman $f$-strong Cesàro limits in $\mathrm{CL}(X)$ for any modulus function `f`
over a metric space $X$. -/
theorem IsWijsmanModulusCesaroConv.unique {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanModulusCesaroConv f A L₁) (h₂ : IsWijsmanModulusCesaroConv f A L₂) :
    L₁ = L₂ :=
  (h₁.isWijsmanCesaroConv hf).unique (h₂.isWijsmanCesaroConv hf)

end Metric

end WijsmanCesaroConv

/-! ### 3. Converse theorems for `WS = WS^f` and `WN = WN^f` -/

section ConverseStatAndCesaro

private lemma isWijsmanCesaroConv_twoPointSetSeq_of_density_zero {X : Type*} [MetricSpace X]
    (p q : X) {S : Set ℕ} (hS : ProbabilityTheory.HasAsymptoticDensity S 0) :
    IsWijsmanCesaroConv (twoPointSetSeq p q S)
      (TopologicalSpace.NonemptyCloseds.singleton p) := by
  classical
  intro x; rw [isStrongCesaroConv_iff]
  have hd : Filter.Tendsto (fun n : ℕ ↦ (Dynamics.prefixCardIcc S n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) :=
    Order.Ideal.mem_statisticalIdeal_iff_tendsto_prefixCardIcc.mp
      (Order.Ideal.mem_statisticalIdeal_iff.mpr hS)
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ |dist x q - dist x p| * ((Dynamics.prefixCardIcc S n : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul |dist x q - dist x p|
  refine hmul.congr fun n ↦ ?_
  rw [← mul_div_assoc]; congr 1
  have hsum : ∑ k ∈ Finset.Icc 1 n,
      dist (Metric.infDist x (twoPointSetSeq p q S k : Set X))
        (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton p : Set X)) =
      ∑ k ∈ Finset.Icc 1 n, if k ∈ S then |dist x q - dist x p| else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Real.dist_eq, abs_infDist_twoPointSetSeq_sub]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Dynamics.prefixCardIcc_eq_card_filter]

private lemma isWijsmanStatConv_twoPointSetSeq_of_density_zero {X : Type*} [MetricSpace X]
    (p q : X) {S : Set ℕ} (hS : ProbabilityTheory.HasAsymptoticDensity S 0) :
    IsWijsmanStatConv (twoPointSetSeq p q S)
      (TopologicalSpace.NonemptyCloseds.singleton p) :=
  (isWijsmanCesaroConv_twoPointSetSeq_of_density_zero p q hS).isWijsmanStatConv

private lemma exists_density_zero_set_of_not_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (hnc : ¬ IsCompatibleModulus f) :
    ∃ (S : Set ℕ) (c : ℝ) (m : ℕ → ℕ),
      0 < c ∧ StrictMono m ∧ (∀ k : ℕ, 1 ≤ m k) ∧
      ProbabilityTheory.HasAsymptoticDensity S 0 ∧
      ∀ k : ℕ, c * (f (m k) : ℝ) ≤ (f (Dynamics.prefixCardIcc S (m k)) : ℝ) := by
  classical
  obtain ⟨c, hc_pos, hge⟩ := exists_ge_mul_le_of_not_isCompatibleModulus hf hnc
  let ε : ℕ → ℝ≥0 := fun k ↦ (1 / 2 : ℝ≥0) ^ (k + 2)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  have hε_quarter : ∀ k : ℕ, (ε k : ℝ) ≤ 1 / 4 := fun k ↦ by
    have h1 : (ε k : ℝ) = (1 / 2 : ℝ) ^ (k + 2) := by simp [ε]
    rw [h1]
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ k + 2)).trans_eq
      (by norm_num)
  have hε_lim : Filter.Tendsto (fun k : ℕ ↦ (ε k : ℝ)) Filter.atTop (𝓝 0) := by
    have hfun : (fun k : ℕ ↦ (ε k : ℝ)) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) := by
      ext k; simp [ε, pow_add]; ring
    rw [hfun]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const (1 / 4 : ℝ)
  have hex_m : ∃ m : ℕ → ℕ, 4 ≤ m 0 ∧ (∀ k : ℕ, 2 * m k + 4 ≤ m (k + 1)) ∧
      (∀ k : ℕ, c * (f (m k) : ℝ) ≤ (f ((m k : ℝ≥0) * ε k) : ℝ)) := by
    have hex0 : ∃ m0 : ℕ, 4 ≤ m0 ∧ c * (f m0 : ℝ) ≤ (f ((m0 : ℝ≥0) * ε 0) : ℝ) :=
      hge (ε 0) (hε_pos 0) 4
    let step : ∀ (k : ℕ) (prev : ℕ),
        {mk1 : ℕ // 2 * prev + 4 ≤ mk1 ∧
          c * (f mk1 : ℝ) ≤ (f ((mk1 : ℝ≥0) * ε (k + 1)) : ℝ)} := fun k prev ↦
      Classical.indefiniteDescription _ (hge (ε (k + 1)) (hε_pos (k + 1)) (2 * prev + 4))
    let m0_sub := Classical.indefiniteDescription _ hex0
    let m : ℕ → ℕ := fun k ↦
      Nat.rec (motive := fun _ ↦ ℕ) m0_sub.1 (fun j prev ↦ (step j prev).1) k
    refine ⟨m, m0_sub.2.1, fun k ↦ (step k (m k)).2.1, fun k ↦ ?_⟩
    cases k with
    | zero => exact m0_sub.2.2
    | succ k => exact (step k (m k)).2.2
  obtain ⟨m, hm0, hm_step, hm_f⟩ := hex_m
  have hm_ge4 : ∀ k : ℕ, 4 ≤ m k := fun k ↦ by
    induction k with
    | zero => exact hm0
    | succ k ih => have := hm_step k; omega
  have hm_pos : ∀ k : ℕ, 1 ≤ m k := fun k ↦ by have := hm_ge4 k; omega
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    have := hm_step k; omega
  let nseq : ℕ → ℕ := fun k ↦ ⌊(m k : ℝ) * (ε k : ℝ)⌋₊ + 1
  have hn_gt : ∀ k : ℕ, (m k : ℝ) * (ε k : ℝ) < (nseq k : ℝ) := fun k ↦ by
    exact_mod_cast Nat.lt_floor_add_one ((m k : ℝ) * (ε k : ℝ))
  have hn_le : ∀ k : ℕ, (nseq k : ℝ) ≤ (m k : ℝ) * (ε k : ℝ) + 1 := fun k ↦ by
    dsimp [nseq]; push_cast
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg (m k)) (ε k).coe_nonneg)]
  have hn_quarter : ∀ k : ℕ, 2 * nseq k ≤ m k := fun k ↦ by
    have h1 : (nseq k : ℝ) ≤ (m k : ℝ) * (1 / 4) + 1 :=
      (hn_le k).trans (by nlinarith [hε_quarter k, Nat.cast_nonneg (α := ℝ) (m k)])
    have hm4 : (4 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm_ge4 k
    exact_mod_cast (show 2 * (nseq k : ℝ) ≤ (m k : ℝ) by linarith)
  have hn_mono : ∀ k : ℕ, nseq k ≤ nseq (k + 1) := fun k ↦ by
    have h2m : 2 * m k ≤ m (k + 1) := by have := hm_step k; omega
    have hmul_eq : (2 : ℝ) * (ε (k + 1) : ℝ) = (ε k : ℝ) := by simp [ε, pow_succ]; ring
    have hle_prod : (m k : ℝ) * (ε k : ℝ) ≤ (m (k + 1) : ℝ) * (ε (k + 1) : ℝ) := by
      have hcast : (2 : ℝ) * (m k : ℝ) ≤ (m (k + 1) : ℝ) := by exact_mod_cast h2m
      calc (m k : ℝ) * (ε k : ℝ)
          = (2 * (m k : ℝ)) * (ε (k + 1) : ℝ) := by rw [← hmul_eq]; ring
        _ ≤ (m (k + 1) : ℝ) * (ε (k + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hcast (ε (k + 1)).coe_nonneg
    exact Nat.add_le_add_right (Nat.floor_mono hle_prod) 1
  have hgap : ∀ k : ℕ, m k + (nseq (k + 1) - nseq k) ≤ m (k + 1) := fun k ↦ by
    have := hm_step k; have := hn_quarter (k + 1); omega
  let A : ℕ → Set ℕ := fun k ↦ match k with
    | 0 => Set.Ioc (m 0 - nseq 0) (m 0)
    | k + 1 => Set.Ioc (m (k + 1) - (nseq (k + 1) - nseq k)) (m (k + 1))
  have hA_max : ∀ j x : ℕ, x ∈ A j → x ≤ m j := fun j x hx ↦ by
    cases j with
    | zero => change x ∈ Set.Ioc (m 0 - nseq 0) (m 0) at hx; exact hx.2
    | succ j =>
      change x ∈ Set.Ioc (m (j + 1) - (nseq (j + 1) - nseq j)) (m (j + 1)) at hx; exact hx.2
  have hA_min : ∀ j x : ℕ, x ∈ A (j + 1) → m j < x := fun j x hx ↦ by
    change x ∈ Set.Ioc (m (j + 1) - (nseq (j + 1) - nseq j)) (m (j + 1)) at hx
    rw [Set.mem_Ioc] at hx; have := hgap j; omega
  have hA_pos : ∀ j x : ℕ, x ∈ A j → 1 ≤ x := fun j x hx ↦ by
    cases j with
    | zero =>
      change x ∈ Set.Ioc (m 0 - nseq 0) (m 0) at hx
      rw [Set.mem_Ioc] at hx; have := hn_quarter 0; have := hm_pos 0; omega
    | succ j => have := hm_pos j; have := hA_min j x hx; omega
  have hA_fin : ∀ j : ℕ, (A j).Finite := fun j ↦ by cases j <;> exact Set.finite_Ioc _ _
  have hA_disj_lt : ∀ {i j : ℕ}, i < j → Disjoint (A i) (A j) := fun {i j} hlt ↦ by
    rw [Set.disjoint_left]; intro x hxi hxj
    cases j with
    | zero => omega
    | succ j' =>
      have := hA_max i x hxi; have := hm_strict.monotone (Nat.lt_succ_iff.mp hlt)
      have := hA_min j' x hxj; omega
  have hA_ncard : ∀ j : ℕ, (A j).ncard = match j with
      | 0 => nseq 0
      | k + 1 => nseq (k + 1) - nseq k := fun j ↦ by
    cases j with
    | zero =>
      change (Set.Ioc (m 0 - nseq 0) (m 0)).ncard = nseq 0
      rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
      have := hn_quarter 0; omega
    | succ k =>
      change (Set.Ioc (m (k + 1) - (nseq (k + 1) - nseq k)) (m (k + 1))).ncard =
        nseq (k + 1) - nseq k
      rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
      have := hgap k; omega
  let S : Set ℕ := ⋃ j : ℕ, A j
  have hS_inter_mk : ∀ k : ℕ, S ∩ Set.Icc 1 (m k) = ⋃ j ∈ Finset.range (k + 1), A j := by
    intro k; ext x
    simp only [S, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, hxj⟩, _, hx_le⟩
      refine ⟨j, ?_, hxj⟩; by_contra! hkj
      cases j with
      | zero => omega
      | succ j' =>
        have := hm_strict.monotone (by omega : k ≤ j'); have := hA_min j' x hxj; omega
    · rintro ⟨j, hjk, hxj⟩
      exact ⟨⟨j, hxj⟩, hA_pos j x hxj,
        (hA_max j x hxj).trans (hm_strict.monotone (Nat.lt_succ_iff.mp hjk))⟩
  have hcard_mk : ∀ k : ℕ, Dynamics.prefixCardIcc S (m k) = nseq k := by
    intro k; rw [Dynamics.prefixCardIcc_def, hS_inter_mk k]
    induction k with
    | zero => simp [hA_ncard 0]
    | succ k ih =>
      have hsplit : (⋃ j ∈ Finset.range (k + 2), A j) =
          (⋃ j ∈ Finset.range (k + 1), A j) ∪ A (k + 1) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, hxj⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
          · exact Or.inr hxj
          · exact Or.inl ⟨j, hlt, hxj⟩
        · rintro (⟨j, hj, hxj⟩ | hxk1)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
          · exact ⟨k + 1, Nat.lt_succ_self (k + 1), hxk1⟩
      have hdisj_u : Disjoint (⋃ j ∈ Finset.range (k + 1), A j) (A (k + 1)) := by
        rw [Set.disjoint_left]; rintro x hx1 hx2
        obtain ⟨j, hj, hxj⟩ := by simpa only [Set.mem_iUnion, Finset.mem_range] using hx1
        exact Set.disjoint_left.mp (hA_disj_lt hj) hxj hx2
      rw [hsplit, Set.ncard_union_eq hdisj_u
        ((Finset.finite_toSet _).biUnion fun j _ ↦ hA_fin j) (hA_fin (k + 1)), ih,
        hA_ncard (k + 1)]
      exact Nat.add_sub_of_le (hn_mono k)
  have hf_bound_mk : ∀ k : ℕ,
      c * (f (m k) : ℝ) ≤ (f (Dynamics.prefixCardIcc S (m k)) : ℝ) := fun k ↦ by
    rw [hcard_mk k]
    refine (hm_f k).trans (NNReal.coe_le_coe.mpr (hf.mono ?_))
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast]
    exact (hn_gt k).le
  have hratio_mk : Filter.Tendsto (fun k : ℕ ↦ (nseq k : ℝ) / (m k : ℝ))
      Filter.atTop (𝓝 0) := by
    have hm_top : Filter.Tendsto (fun k : ℕ ↦ (m k : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hm_strict.tendsto_atTop
    have hupper : Filter.Tendsto
        (fun k : ℕ ↦ (ε k : ℝ) + 1 / (m k : ℝ)) Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using hε_lim.add (tendsto_const_nhds.div_atTop hm_top)
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hupper
    have hm_pos_r : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
    calc (nseq k : ℝ) / (m k : ℝ)
        ≤ ((m k : ℝ) * (ε k : ℝ) + 1) / (m k : ℝ) :=
          div_le_div_of_nonneg_right (hn_le k) hm_pos_r.le
      _ = (ε k : ℝ) + 1 / (m k : ℝ) := by field_simp [hm_pos_r.ne']
  have htail_ratio : Filter.Tendsto
      (fun k : ℕ ↦ ((nseq (k + 1) - nseq k : ℕ) : ℝ) /
        ((m (k + 1) - (nseq (k + 1) - nseq k) : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr hratio_mk).const_mul 2)
    set d : ℕ := nseq (k + 1) - nseq k
    have hden_ge : m (k + 1) ≤ 2 * (m (k + 1) - d) := by have := hn_quarter (k + 1); omega
    have hden_pos : 0 < m (k + 1) - d := by
      have := hm_ge4 (k + 1); have := hn_quarter (k + 1); omega
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr hden_pos)
      (Nat.cast_pos.mpr (hm_pos (k + 1)))]
    have hd_r : (d : ℝ) ≤ (nseq (k + 1) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hden_r : (m (k + 1) : ℝ) ≤ 2 * ((m (k + 1) - d : ℕ) : ℝ) := by exact_mod_cast hden_ge
    nlinarith
  have hS_dens : ProbabilityTheory.HasAsymptoticDensity S 0 := by
    rw [← Order.Ideal.mem_statisticalIdeal_iff,
      Order.Ideal.mem_statisticalIdeal_iff_tendsto_prefixCardIcc, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hratio_mk (η / 2) (half_pos hη))
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp htail_ratio (η / 2) (half_pos hη))
    let K : ℕ := max K₁ K₂
    refine Filter.eventually_atTop.mpr ⟨m K + 1, fun N hN ↦ ?_⟩
    have hex_k : ∃ k : ℕ, m k < N ∧ N ≤ m (k + 1) := by
      have hexP : ∃ j : ℕ, N ≤ m j := ⟨N, hm_strict.id_le N⟩
      let j := Nat.find hexP
      have hj_le : N ≤ m j := Nat.find_spec hexP
      have hj_pos : 0 < j := by
        by_contra hj0; have hjz : j = 0 := by omega
        have := hm_strict.monotone (Nat.zero_le K)
        have : N ≤ m K := (hjz ▸ hj_le).trans this; omega
      refine ⟨j - 1, ?_, by simpa [Nat.sub_add_cancel hj_pos] using hj_le⟩
      by_contra hle; exact Nat.find_min hexP (Nat.sub_lt hj_pos zero_lt_one) (not_lt.mp hle)
    obtain ⟨k, hmk_lt, hN_le⟩ := hex_k
    have hKk : K ≤ k := by
      by_contra hltK
      have := hm_strict.monotone (by omega : k + 1 ≤ K); omega
    have hr1 : (nseq k : ℝ) / (m k : ℝ) < η / 2 := by
      have h := hK₁ k ((le_max_left K₁ K₂).trans hKk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hr2 : ((nseq (k + 1) - nseq k : ℕ) : ℝ) /
        ((m (k + 1) - (nseq (k + 1) - nseq k) : ℕ) : ℝ) < η / 2 := by
      have h := hK₂ k ((le_max_right K₁ K₂).trans hKk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Dynamics.prefixCardIcc_div_nonneg S N)]
    have hsplit_S : S ∩ Set.Icc 1 N ⊆
        (S ∩ Set.Icc 1 (m k)) ∪ (A (k + 1) ∩ Set.Icc 1 N) := by
      rintro x ⟨hxS, hx1, hxN⟩
      rcases le_or_gt x (m k) with hle | hgt
      · exact Or.inl ⟨hxS, hx1, hle⟩
      · right; refine ⟨?_, hx1, hxN⟩
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxS
        have hjk1 : j = k + 1 := by
          by_contra hjne
          rcases lt_trichotomy j (k + 1) with hlt | heq | hgt_j
          · have := (hA_max j x hxj).trans (hm_strict.monotone (Nat.lt_succ_iff.mp hlt)); omega
          · exact hjne heq
          · cases j with
            | zero => omega
            | succ j' =>
              have := hm_strict.monotone (by omega : k + 1 ≤ j'); have := hA_min j' x hxj; omega
        exact hjk1 ▸ hxj
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk_pos_r : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
    set d : ℕ := nseq (k + 1) - nseq k
    by_cases hN_tail : N ≤ m (k + 1) - d
    · have hempty : A (k + 1) ∩ Set.Icc 1 N = ∅ := by
        ext x; simp only [A, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false]; omega
      have hcard_le : Dynamics.prefixCardIcc S N ≤ nseq k := by
        rw [Dynamics.prefixCardIcc_def, ← hcard_mk k, Dynamics.prefixCardIcc_def]
        refine Set.ncard_le_ncard (hsplit_S.trans ?_)
          ((Set.finite_Icc 1 (m k)).subset Set.inter_subset_right)
        rw [hempty, Set.union_empty]
      have hratio_le : (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) ≤ (nseq k : ℝ) / (m k : ℝ) :=
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hN_pos_r.le).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmk_pos_r (Nat.cast_le.mpr hmk_lt.le))
      linarith
    · have hN_gt : m (k + 1) - d < N := not_le.mp hN_tail
      have hcard_le : Dynamics.prefixCardIcc S N ≤ nseq k + d := by
        rw [Dynamics.prefixCardIcc_def]
        calc (S ∩ Set.Icc 1 N).ncard
            ≤ ((S ∩ Set.Icc 1 (m k)) ∪ (A (k + 1) ∩ Set.Icc 1 N)).ncard :=
              Set.ncard_le_ncard hsplit_S
                (((Set.finite_Icc 1 (m k)).subset Set.inter_subset_right).union
                  ((Set.finite_Icc 1 N).subset Set.inter_subset_right))
          _ ≤ (S ∩ Set.Icc 1 (m k)).ncard + (A (k + 1) ∩ Set.Icc 1 N).ncard :=
              Set.ncard_union_le _ _
          _ ≤ nseq k + (A (k + 1)).ncard := by
              rw [← Dynamics.prefixCardIcc_def, hcard_mk k]
              exact Nat.add_le_add_left
                (Set.ncard_le_ncard Set.inter_subset_left (hA_fin (k + 1))) _
          _ = nseq k + d := by rw [hA_ncard (k + 1)]
      have hden_pos : 0 < m (k + 1) - d := by have := hgap k; have := hm_pos k; omega
      have hdiv_le : (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) ≤
          (nseq k : ℝ) / (m k : ℝ) + (d : ℝ) / ((m (k + 1) - d : ℕ) : ℝ) := by
        calc (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)
            ≤ ((nseq k : ℝ) + (d : ℝ)) / (N : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hN_pos_r.le
          _ = (nseq k : ℝ) / (N : ℝ) + (d : ℝ) / (N : ℝ) := add_div _ _ _
          _ ≤ (nseq k : ℝ) / (m k : ℝ) + (d : ℝ) / ((m (k + 1) - d : ℕ) : ℝ) :=
              add_le_add
                (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmk_pos_r
                  (Nat.cast_le.mpr hmk_lt.le))
                (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                  (Nat.cast_pos.mpr hden_pos) (Nat.cast_le.mpr hN_gt.le))
      linarith
  exact ⟨S, c, m, hc_pos, hm_strict, hm_pos, hS_dens, hf_bound_mk⟩

/-- **Converse Compatibility Theorem for Wijsman Statistical Convergence**: over any nontrivial
metric space `X`, if `wijsmanStatClass X = wijsmanModulusStatClass X f` for a modulus function
`f`, then `f` is compatible. -/
theorem isCompatibleModulus_of_wijsmanStatClass_eq {X : Type*} [MetricSpace X] [Nontrivial X]
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (heq : wijsmanStatClass X = wijsmanModulusStatClass X f) :
    IsCompatibleModulus f := by
  by_contra hnc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hr_pos : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨S, c, m, hc_pos, hm_strict, hm_pos, hS_dens, hf_bound⟩ :=
    exists_density_zero_set_of_not_isCompatibleModulus hf hnc
  let B : ℕ → TopologicalSpace.NonemptyCloseds X := twoPointSetSeq p q S
  let P : TopologicalSpace.NonemptyCloseds X := TopologicalSpace.NonemptyCloseds.singleton p
  have hB_stat : IsWijsmanStatConv B P :=
    isWijsmanStatConv_twoPointSetSeq_of_density_zero p q hS_dens
  obtain ⟨L, hBL_f⟩ := (heq ▸ ⟨P, hB_stat⟩ : B ∈ wijsmanModulusStatClass X f)
  have hBP_f : IsWijsmanModulusStatConv f B P :=
    ((hBL_f.isWijsmanStatConv hf).unique hB_stat) ▸ hBL_f
  have htend := (isWijsmanModulusStatConv_iff_tendsto.mp hBP_f) p (dist p q / 2) (half_pos hr_pos)
  have hset_eq :
      {k : ℕ | dist p q / 2 <
        |Metric.infDist p (B k : Set X) - Metric.infDist p (P : Set X)|} = S := by
    ext k; rw [Set.mem_ofPred_eq, abs_infDist_twoPointSetSeq_sub_self]
    split_ifs with hk
    · simp [hk, half_lt_self hr_pos]
    · simp [hk, (half_pos hr_pos).le]
  rw [hset_eq] at htend
  obtain ⟨k, hk_all⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (htend.comp hm_strict.tendsto_atTop) c hc_pos)
  have hk := hk_all k le_rfl
  change dist ((f (Dynamics.prefixCardIcc S (m k)) : ℝ) / (f (m k) : ℝ)) 0 < c at hk
  have hge_c : c ≤ (f (Dynamics.prefixCardIcc S (m k)) : ℝ) / (f (m k) : ℝ) :=
    (le_div_iff₀ (hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hm_pos k)))).mpr (hf_bound k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  linarith

/-- Full compatibility characterization for `WS = WS^f` over any nontrivial metric space `X`. -/
theorem wijsmanStatClass_eq_iff_isCompatibleModulus {X : Type*} [MetricSpace X] [Nontrivial X]
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanStatClass X = wijsmanModulusStatClass X f ↔ IsCompatibleModulus f :=
  ⟨isCompatibleModulus_of_wijsmanStatClass_eq hf, IsCompatibleModulus.wijsmanModulusStatClass_eq⟩

/-- Specialization of `wijsmanStatClass_eq_iff_isCompatibleModulus` to $\mathbb{R}$. -/
theorem wijsmanStatClass_real_eq_iff_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanStatClass ℝ = wijsmanModulusStatClass ℝ f ↔ IsCompatibleModulus f :=
  wijsmanStatClass_eq_iff_isCompatibleModulus hf

/-- Specialization of `wijsmanStatClass_eq_iff_isCompatibleModulus` to $\mathbb{C}$. -/
theorem wijsmanStatClass_complex_eq_iff_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanStatClass ℂ = wijsmanModulusStatClass ℂ f ↔ IsCompatibleModulus f :=
  wijsmanStatClass_eq_iff_isCompatibleModulus hf

/-- **Converse Compatibility Theorem for Wijsman Strong Cesàro Convergence**: over any nontrivial
metric space `X`, if `wijsmanCesaroClass X = wijsmanModulusCesaroClass X f` for a modulus function
`f`, then `f` is compatible. -/
theorem isCompatibleModulus_of_wijsmanCesaroClass_eq {X : Type*} [MetricSpace X] [Nontrivial X]
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (heq : wijsmanCesaroClass X = wijsmanModulusCesaroClass X f) :
    IsCompatibleModulus f := by
  classical
  by_contra hnc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hr_pos : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨S, c, m, hc_pos, hm_strict, hm_pos, hS_dens, hf_bound⟩ :=
    exists_density_zero_set_of_not_isCompatibleModulus hf hnc
  let B : ℕ → TopologicalSpace.NonemptyCloseds X := twoPointSetSeq p q S
  let P : TopologicalSpace.NonemptyCloseds X := TopologicalSpace.NonemptyCloseds.singleton p
  have hB_ces : IsWijsmanCesaroConv B P :=
    isWijsmanCesaroConv_twoPointSetSeq_of_density_zero p q hS_dens
  obtain ⟨L, hBL_f⟩ := (heq ▸ ⟨P, hB_ces⟩ : B ∈ wijsmanModulusCesaroClass X f)
  have hBP_f : IsWijsmanModulusCesaroConv f B P :=
    ((hBL_f.isWijsmanCesaroConv hf).unique hB_ces) ▸ hBL_f
  have htend := isModulusCesaroConv_iff.mp (isWijsmanModulusCesaroConv_iff.mp hBP_f p)
  let M : ℕ := ⌈1 / dist p q⌉₊ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1_le_Mr : (1 : ℝ≥0) ≤ (M : ℝ≥0) * Real.toNNReal (dist p q) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ hr_pos.le]
    have hM_coe : (M : ℝ) = (⌈1 / dist p q⌉₊ : ℝ) + 1 := by dsimp [M]; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / dist p q)) hr_pos.le
    rw [div_mul_cancel₀ 1 hr_pos.ne'] at hmul
    nlinarith
  obtain ⟨k, hk_all⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (htend.comp hm_strict.tendsto_atTop)
      (c / (M : ℝ)) (div_pos hc_pos hM_pos))
  have hk := hk_all k le_rfl
  have hfm_pos : 0 < (f (m k) : ℝ) := hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hm_pos k))
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (m k),
      Real.toNNReal (dist (Metric.infDist p (B j : Set X)) (Metric.infDist p (P : Set X))) =
      (Dynamics.prefixCardIcc S (m k) : ℝ≥0) * Real.toNNReal (dist p q) := by
    have hcongr : ∑ j ∈ Finset.Icc 1 (m k),
        Real.toNNReal (dist (Metric.infDist p (B j : Set X)) (Metric.infDist p (P : Set X))) =
        ∑ j ∈ Finset.Icc 1 (m k), if j ∈ S then Real.toNNReal (dist p q) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.dist_eq, abs_infDist_twoPointSetSeq_sub_self]
      split_ifs <;> simp
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Dynamics.prefixCardIcc_eq_card_filter]
  have hf_sum_ge : c * (f (m k) : ℝ) ≤
      (M : ℝ) * (f (∑ j ∈ Finset.Icc 1 (m k),
        Real.toNNReal (dist (Metric.infDist p (B j : Set X))
          (Metric.infDist p (P : Set X)))) : ℝ) := by
    rw [hsum_eq]
    set nk : ℝ≥0 := (Dynamics.prefixCardIcc S (m k) : ℝ≥0)
    have hnk_le : nk ≤ (M : ℝ≥0) * (nk * Real.toNNReal (dist p q)) := by
      calc nk = 1 * nk := (one_mul nk).symm
        _ ≤ ((M : ℝ≥0) * Real.toNNReal (dist p q)) * nk :=
            mul_le_mul_of_nonneg_right h1_le_Mr zero_le
        _ = (M : ℝ≥0) * (nk * Real.toNNReal (dist p q)) := by ring
    exact (hf_bound k).trans
      (by exact_mod_cast (hf.mono hnk_le).trans (hf.natCast_mul_le M _))
  have hge_div : c / (M : ℝ) ≤
      (f (∑ j ∈ Finset.Icc 1 (m k),
        Real.toNNReal (dist (Metric.infDist p (B j : Set X))
          (Metric.infDist p (P : Set X)))) : ℝ) / (f (m k) : ℝ) := by
    rw [div_le_div_iff₀ hM_pos hfm_pos]; linarith
  change dist ((f (∑ j ∈ Finset.Icc 1 (m k),
    Real.toNNReal (dist (Metric.infDist p (B j : Set X)) (Metric.infDist p (P : Set X)))) : ℝ) /
    (f (m k) : ℝ)) 0 < c / (M : ℝ) at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  linarith

/-- Full compatibility characterization for `WN = WN^f` over any nontrivial metric space `X`. -/
theorem wijsmanCesaroClass_eq_iff_isCompatibleModulus {X : Type*} [MetricSpace X] [Nontrivial X]
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanCesaroClass X = wijsmanModulusCesaroClass X f ↔ IsCompatibleModulus f :=
  ⟨isCompatibleModulus_of_wijsmanCesaroClass_eq hf,
    IsCompatibleModulus.wijsmanModulusCesaroClass_eq⟩

/-- Specialization of `wijsmanCesaroClass_eq_iff_isCompatibleModulus` to $\mathbb{R}$. -/
theorem wijsmanCesaroClass_real_eq_iff_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanCesaroClass ℝ = wijsmanModulusCesaroClass ℝ f ↔ IsCompatibleModulus f :=
  wijsmanCesaroClass_eq_iff_isCompatibleModulus hf

/-- Specialization of `wijsmanCesaroClass_eq_iff_isCompatibleModulus` to $\mathbb{C}$. -/
theorem wijsmanCesaroClass_complex_eq_iff_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanCesaroClass ℂ = wijsmanModulusCesaroClass ℂ f ↔ IsCompatibleModulus f :=
  wijsmanCesaroClass_eq_iff_isCompatibleModulus hf

end ConverseStatAndCesaro

end Papers.arxiv_2307_02221
