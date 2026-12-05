module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2312_01110.CanonicalRiskMeasures

import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Conditional Risk Mappings, Function Spaces, and Concrete Examples

This module formalizes feature-conditioned $L^p$ spaces, conditional risk mappings, the
substitution rule, and four concrete examples from Section III (plus the Section IV tower identity)
of Dionysis Kalogerias and Spyridon Pougkakiotis, *"Strong Duality Relations in Nonconvex
Risk-Constrained Learning"* (`arXiv:2312.01110v1`, `article.tex:267–334, 385–390`):

1. **Function spaces $\mathcal{Z}_1^i, \mathcal{Z}_2^i, \mathcal{Z}_3^i$ and Doob–Dynkin
   (`article.tex:267–269`)**: `Z1Space`, `Z2Space`, `Z3Space`, `doobDynkin_mem_Z1Space_iff` (via
   `MeasurableSpace.comap_le_comap_iff_exists_measurable_comp`), and `integrable_of_mem_Z1Space`.
2. **Conditional risk mappings (`article.tex:267–271, 301–307`)**: `ConditionalRiskMapping d`,
   `eval`, `paramLoss`, `evalLoss`, `evalLoss_eq_paramLoss`, `MapsZ2ToZ1On`, `MapsZ2ToZ1`, and
   `integrable_eval_of_mapsZ2ToZ1On`.
3. **Examples 1–4 (`article.tex:308–334, 385–390`)**:
   - `condExpectationMapping`, `integral_condExpectationMapping_eq_integral_compProd`, and
     `mapsZ2ToZ1_condExpectationMapping`.
   - `condCVaRMapping`, `condCVaRMapping_le_of_mem_Z1Space`, and `mapsZ2ToZ1_condCVaRMapping`.
   - `condMeanUpperSemideviationMapping` and `mapsZ2ToZ1_condMeanUpperSemideviationMapping`.
   - `condGenMeanSemideviationMapping`, `mapsZ2ToZ1On_condGenMeanSemideviationMapping`, and
     `condGenMeanSemideviationMapping_not_posHom`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_01110

section FeatureConditionedSpaces

/-- Feature-conditioned $L^p$ space
$\mathcal{Z}_1^i \triangleq \mathcal{L}_p(\Omega, \sigma(\boldsymbol{X}), \mu; \mathbb{R})$
(`article.tex:267`). -/
def Z1Space {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Ω → Fin d → ℝ) (p : ℝ≥0∞) : Set (Ω → ℝ) :=
  { W | Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] W ∧ MemLp W p μ }

theorem Z1Space_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Ω → Fin d → ℝ) (p : ℝ≥0∞) :
    Z1Space μ X p =
      { W | Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] W ∧ MemLp W p μ } :=
  by rfl

@[simp]
theorem mem_Z1Space_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {X : Ω → Fin d → ℝ} {p : ℝ≥0∞} {W : Ω → ℝ} :
    W ∈ Z1Space μ X p ↔
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] W ∧ MemLp W p μ := by
  rfl

/-- Joint data-space $L^{p'}$ space
$\mathcal{Z}_2^i \triangleq \mathcal{L}_{p'}(\mathbb{R}^d \times \mathbb{R},
\mathscr{B}(\mathbb{R}^d \times \mathbb{R}), \mathcal{D}; \mathbb{R})$
(`article.tex:267`). -/
def Z2Space {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) (p' : ℝ≥0∞) :
    Set ((Fin d → ℝ) × ℝ → ℝ) :=
  { Z | Measurable Z ∧ MemLp Z p' D }

theorem Z2Space_def {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) (p' : ℝ≥0∞) :
    Z2Space D p' = { Z | Measurable Z ∧ MemLp Z p' D } := by rfl

@[simp]
theorem mem_Z2Space_iff {d : ℕ} {D : Measure ((Fin d → ℝ) × ℝ)} {p' : ℝ≥0∞}
    {Z : (Fin d → ℝ) × ℝ → ℝ} :
    Z ∈ Z2Space D p' ↔ Measurable Z ∧ MemLp Z p' D := by rfl

/-- Conditional-response $L^{p'}$ space
$\mathcal{Z}_3^i \triangleq \mathcal{L}_{p'}(\mathbb{R}, \mathscr{B}(\mathbb{R}),
\mathcal{D}_{Y \mid \boldsymbol{X}}(\boldsymbol{x}); \mathbb{R})$
(`article.tex:269`). -/
def Z3Space {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (x : Fin d → ℝ) (p' : ℝ≥0∞) : Set (ℝ → ℝ) :=
  { g | Measurable g ∧ MemLp g p' (DY x) }

theorem Z3Space_def {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (x : Fin d → ℝ) (p' : ℝ≥0∞) :
    Z3Space DY x p' = { g | Measurable g ∧ MemLp g p' (DY x) } := by rfl

@[simp]
theorem mem_Z3Space_iff {d : ℕ} {DY : Kernel (Fin d → ℝ) ℝ} {x : Fin d → ℝ} {p' : ℝ≥0∞}
    {g : ℝ → ℝ} :
    g ∈ Z3Space DY x p' ↔ Measurable g ∧ MemLp g p' (DY x) := by rfl

/-- Composition of a Borel function $h \in \mathcal{L}_p(\mu.\mathrm{map}\,\boldsymbol{X})$ with a
measurable feature map $\boldsymbol{X}$ belongs to `Z1Space μ X p`. -/
theorem mem_Z1Space_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X) {p : ℝ≥0∞}
    {h : (Fin d → ℝ) → ℝ} (hhm : Measurable h) (hhp : MemLp h p (μ.map X)) :
    (h ∘ X) ∈ Z1Space μ X p :=
  mem_Z1Space_iff.mpr
    ⟨measurable_iff_comap_le.mpr
        (MeasurableSpace.comap_le_comap_iff_exists_measurable_comp.mpr ⟨h, hhm, rfl⟩),
      (memLp_map_measure_iff hhm.aestronglyMeasurable hX.aemeasurable).mp hhp⟩

/-- **Doob–Dynkin characterization of `Z1Space`**: for measurable
$\boldsymbol{X} : \Omega \to \mathbb{R}^d$, $W \in \mathcal{L}_p(\Omega, \sigma(\boldsymbol{X}),
\mu; \mathbb{R})$ if and only if $W = h \circ \boldsymbol{X}$ for some Borel measurable
$h \in \mathcal{L}_p(\mu.\mathrm{map}\,\boldsymbol{X}, \mathbb{R})$. -/
theorem doobDynkin_mem_Z1Space_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X) {p : ℝ≥0∞} {W : Ω → ℝ} :
    W ∈ Z1Space μ X p ↔
      ∃ h : (Fin d → ℝ) → ℝ, Measurable h ∧ MemLp h p (μ.map X) ∧ W = h ∘ X := by
  constructor
  · intro hW
    obtain ⟨hWm, hWp⟩ := mem_Z1Space_iff.mp hW
    obtain ⟨h, hhm, rfl⟩ :=
      MeasurableSpace.comap_le_comap_iff_exists_measurable_comp.mp
        (measurable_iff_comap_le.mp hWm)
    exact ⟨h, hhm, (memLp_map_measure_iff hhm.aestronglyMeasurable hX.aemeasurable).mpr hWp, rfl⟩
  · rintro ⟨h, hhm, hhp, rfl⟩
    exact mem_Z1Space_comp hX hhm hhp

/-- On a finite measure space with $1 \le p$, every $W \in \mathcal{Z}_1^i$ factors as
$W = h \circ \boldsymbol{X}$ with $h \in \mathcal{L}_1(\mu.\mathrm{map}\,\boldsymbol{X})$. -/
theorem integrable_of_mem_Z1Space {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {W : Ω → ℝ} (hW : W ∈ Z1Space μ X p) :
    ∃ h : (Fin d → ℝ) → ℝ, Measurable h ∧ Integrable h (μ.map X) ∧ W = h ∘ X := by
  obtain ⟨h, hhm, hhp, hcomp⟩ := (doobDynkin_mem_Z1Space_iff hX).mp hW
  exact ⟨h, hhm, memLp_one_iff_integrable.mp (hhp.mono_exponent hp), hcomp⟩

/-- On a finite measure space with $1 \le p$, every $W \in \mathcal{Z}_1^i$ is $\mu$-integrable. -/
theorem integrable_mem_Z1Space {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {W : Ω → ℝ} (hW : W ∈ Z1Space μ X p) :
    Integrable W μ :=
  memLp_one_iff_integrable.mp ((mem_Z1Space_iff.mp hW).2.mono_exponent hp)

/-- If $h \circ \boldsymbol{X} \in \mathcal{Z}_1^i$ and $h$ is a.e. strongly measurable for
$\mu.\mathrm{map}\,\boldsymbol{X}$, then $h \in \mathcal{L}_1(\mu.\mathrm{map}\,\boldsymbol{X})$
whenever $1 \le p$ and $\mu$ is finite. -/
theorem integrable_of_comp_mem_Z1Space {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {h : (Fin d → ℝ) → ℝ}
    (hh : AEStronglyMeasurable h (μ.map X)) (hcomp : (h ∘ X) ∈ Z1Space μ X p) :
    Integrable h (μ.map X) :=
  memLp_one_iff_integrable.mp
    (((memLp_map_measure_iff hh hX.aemeasurable).mpr (mem_Z1Space_iff.mp hcomp).2).mono_exponent hp)

end FeatureConditionedSpaces

section ConditionalRiskMappingDefs

/-- **Conditional risk mapping (`article.tex:267–271, 301–307`)**:
A functional $\widehat{\rho}(\cdot \mid \boldsymbol{X}_i)$ determined by a feature-indexed family
`inst x : (ℝ → ℝ) → ℝ` on label functions $y \mapsto Z(\boldsymbol{x}, y)$, obeying the
substitution rule by construction. -/
structure ConditionalRiskMapping (d : ℕ) where
  /-- Feature-conditioned risk functional
  $[\widehat{\rho}(Z(\boldsymbol{x}, \cdot) \mid \boldsymbol{X}_i)] :
  (\mathbb{R} \to \mathbb{R}) \to \mathbb{R}$ (`article.tex:268–269`). -/
  inst : (Fin d → ℝ) → (ℝ → ℝ) → ℝ

namespace ConditionalRiskMapping

variable {d k : ℕ} (ρHat : ConditionalRiskMapping d)

/-- Evaluation of $\widehat{\rho}(Z(\boldsymbol{X}_i, Y_i) \mid \boldsymbol{X}_i)$ at feature
realization $\boldsymbol{x} \in \mathbb{R}^d$ (`article.tex:268`). -/
def eval (Z : (Fin d → ℝ) × ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ρHat.inst x (fun y ↦ Z (x, y))

theorem eval_def (Z : (Fin d → ℝ) × ℝ → ℝ) :
    ρHat.eval Z = fun x ↦ ρHat.inst x (fun y ↦ Z (x, y)) := by rfl

@[simp]
theorem eval_apply (Z : (Fin d → ℝ) × ℝ → ℝ) (x : Fin d → ℝ) :
    ρHat.eval Z x = ρHat.inst x (fun y ↦ Z (x, y)) := by rfl

/-- Parameterized posterior risk function
$F_i(\boldsymbol{z}, \boldsymbol{x}) \triangleq
\widehat{\rho}_i(\ell_i(\boldsymbol{z}, Y_i) \mid \boldsymbol{X}_i = \boldsymbol{x})$
(`article.tex:304`). -/
def paramLoss (ℓ : (Fin k → ℝ) × ℝ → ℝ) (z : Fin k → ℝ) (x : Fin d → ℝ) : ℝ :=
  ρHat.inst x (fun y ↦ ℓ (z, y))

theorem paramLoss_def (ℓ : (Fin k → ℝ) × ℝ → ℝ) :
    ρHat.paramLoss ℓ = fun z x ↦ ρHat.inst x (fun y ↦ ℓ (z, y)) := by rfl

@[simp]
theorem paramLoss_apply (ℓ : (Fin k → ℝ) × ℝ → ℝ) (z : Fin k → ℝ) (x : Fin d → ℝ) :
    ρHat.paramLoss ℓ z x = ρHat.inst x (fun y ↦ ℓ (z, y)) := by rfl

/-- Composite posterior risk
$\widehat{\rho}_i(\ell_i(\boldsymbol{f}(\boldsymbol{X}_i), Y_i) \mid \boldsymbol{X}_i)$
evaluated at feature realization $\boldsymbol{x} \in \mathbb{R}^d$ (`article.tex:275–276, 304`). -/
def evalLoss (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ρHat.eval (fun xy ↦ ℓ (f xy.1, xy.2)) x

theorem evalLoss_def (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    ρHat.evalLoss ℓ f = fun x ↦ ρHat.eval (fun xy ↦ ℓ (f xy.1, xy.2)) x := by rfl

/-- **Substitution rule (`article.tex:268, 303–306`)**:
$\widehat{\rho}_i(\ell_i(\boldsymbol{f}(\boldsymbol{X}_i), Y_i) \mid
\boldsymbol{X}_i)(\boldsymbol{x}) = F_i(\boldsymbol{f}(\boldsymbol{x}), \boldsymbol{x})$. -/
@[simp]
theorem evalLoss_eq_paramLoss (ℓ : (Fin k → ℝ) × ℝ → ℝ)
    (f : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) :
    ρHat.evalLoss ℓ f x = ρHat.paramLoss ℓ (f x) x := by rfl

end ConditionalRiskMapping

/-- Typing condition $\widehat{\rho}(\cdot \mid \boldsymbol{X}) : \mathcal{Z}_2 \cap S \to
\mathcal{Z}_1$ (`article.tex:267, 334`). -/
def MapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ρHat : ConditionalRiskMapping d) (μ : Measure Ω) (X : Ω → Fin d → ℝ)
    (Y : Ω → ℝ) (p p' : ℝ≥0∞) (S : Set ((Fin d → ℝ) × ℝ → ℝ)) : Prop :=
  ∀ Z ∈ S, Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p' →
    (fun ω ↦ ρHat.eval Z (X ω)) ∈ Z1Space μ X p

theorem mapsZ2ToZ1On_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ρHat : ConditionalRiskMapping d) (μ : Measure Ω) (X : Ω → Fin d → ℝ)
    (Y : Ω → ℝ) (p p' : ℝ≥0∞) (S : Set ((Fin d → ℝ) × ℝ → ℝ)) :
    MapsZ2ToZ1On ρHat μ X Y p p' S =
      (∀ Z ∈ S, Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p' →
        (fun ω ↦ ρHat.eval Z (X ω)) ∈ Z1Space μ X p) := by rfl

@[simp]
theorem mapsZ2ToZ1On_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} {X : Ω → Fin d → ℝ}
    {Y : Ω → ℝ} {p p' : ℝ≥0∞} {S : Set ((Fin d → ℝ) × ℝ → ℝ)} :
    MapsZ2ToZ1On ρHat μ X Y p p' S ↔
      ∀ Z ∈ S, Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p' →
        (fun ω ↦ ρHat.eval Z (X ω)) ∈ Z1Space μ X p := by rfl

/-- Global typing condition $\widehat{\rho}(\cdot \mid \boldsymbol{X}) : \mathcal{Z}_2 \to
\mathcal{Z}_1$ (`article.tex:267`). -/
def MapsZ2ToZ1 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ρHat : ConditionalRiskMapping d) (μ : Measure Ω) (X : Ω → Fin d → ℝ)
    (Y : Ω → ℝ) (p p' : ℝ≥0∞) : Prop :=
  MapsZ2ToZ1On ρHat μ X Y p p' Set.univ

theorem mapsZ2ToZ1_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ρHat : ConditionalRiskMapping d) (μ : Measure Ω) (X : Ω → Fin d → ℝ)
    (Y : Ω → ℝ) (p p' : ℝ≥0∞) :
    MapsZ2ToZ1 ρHat μ X Y p p' = MapsZ2ToZ1On ρHat μ X Y p p' Set.univ := by rfl

@[simp]
theorem mapsZ2ToZ1_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} {X : Ω → Fin d → ℝ}
    {Y : Ω → ℝ} {p p' : ℝ≥0∞} :
    MapsZ2ToZ1 ρHat μ X Y p p' ↔
      ∀ Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p',
        (fun ω ↦ ρHat.eval Z (X ω)) ∈ Z1Space μ X p := by
  simp [MapsZ2ToZ1]

theorem MapsZ2ToZ1.mapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} {X : Ω → Fin d → ℝ}
    {Y : Ω → ℝ} {p p' : ℝ≥0∞} (h : MapsZ2ToZ1 ρHat μ X Y p p')
    (S : Set ((Fin d → ℝ) × ℝ → ℝ)) :
    MapsZ2ToZ1On ρHat μ X Y p p' S :=
  fun Z _ hZ ↦ (mapsZ2ToZ1_iff.mp h) Z hZ

/-- From `MapsZ2ToZ1On`, `ω ↦ ρHat.eval Z (X ω)` is $\mu$-integrable for $1 \le p$ on a finite
measure space. -/
theorem integrable_eval_comp_of_mapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Fin d → ℝ} {Y : Ω → ℝ} {p p' : ℝ≥0∞} {S : Set ((Fin d → ℝ) × ℝ → ℝ)}
    (hmap : MapsZ2ToZ1On ρHat μ X Y p p' S) (hp : 1 ≤ p)
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZS : Z ∈ S)
    (hZ : Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p') :
    Integrable (fun ω ↦ ρHat.eval Z (X ω)) μ :=
  integrable_mem_Z1Space hp ((mapsZ2ToZ1On_iff.mp hmap) Z hZS hZ)

/-- By Doob–Dynkin (`doobDynkin_mem_Z1Space_iff`), `MapsZ2ToZ1On` produces a measurable,
$(\mu.\mathrm{map}\,\boldsymbol{X})$-integrable factor $h$ such that
$\omega \mapsto \widehat{\rho}(Z \mid \boldsymbol{X})(\boldsymbol{X}(\omega)) = h(\boldsymbol{X}
(\omega))$. -/
theorem exists_integrable_factor_of_mapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Fin d → ℝ} {Y : Ω → ℝ} {p p' : ℝ≥0∞} {S : Set ((Fin d → ℝ) × ℝ → ℝ)}
    (hmap : MapsZ2ToZ1On ρHat μ X Y p p' S) (hX : Measurable X) (hp : 1 ≤ p)
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZS : Z ∈ S)
    (hZ : Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p') :
    ∃ h : (Fin d → ℝ) → ℝ,
      Measurable h ∧ Integrable h (μ.map X) ∧ (fun ω ↦ ρHat.eval Z (X ω)) = h ∘ X :=
  integrable_of_mem_Z1Space hX hp ((mapsZ2ToZ1On_iff.mp hmap) Z hZS hZ)

/-- Under `MapsZ2ToZ1On`, if `x ↦ ρHat.eval Z x` is a.e. strongly measurable with respect to
$\mu.\mathrm{map}\,\boldsymbol{X}$, then it belongs to
$\mathcal{L}_p(\mu.\mathrm{map}\,\boldsymbol{X}, \mathbb{R})$. -/
theorem memLp_eval_of_mapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} {X : Ω → Fin d → ℝ}
    {Y : Ω → ℝ} {p p' : ℝ≥0∞} {S : Set ((Fin d → ℝ) × ℝ → ℝ)}
    (hmap : MapsZ2ToZ1On ρHat μ X Y p p' S) (hX : Measurable X)
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZS : Z ∈ S)
    (hZ : Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p')
    (hm : AEStronglyMeasurable (fun x ↦ ρHat.eval Z x) (μ.map X)) :
    MemLp (fun x ↦ ρHat.eval Z x) p (μ.map X) :=
  (memLp_map_measure_iff hm hX.aemeasurable).mpr
    (mem_Z1Space_iff.mp ((mapsZ2ToZ1On_iff.mp hmap) Z hZS hZ)).2

/-- Under `MapsZ2ToZ1On` on a finite measure space with $1 \le p$, if `x ↦ ρHat.eval Z x` is
a.e. strongly measurable for $\mu.\mathrm{map}\,\boldsymbol{X}$, then it belongs to
$\mathcal{L}_1(\mu.\mathrm{map}\,\boldsymbol{X}, \mathbb{R})$ (`article.tex:307, 361`). -/
theorem integrable_eval_of_mapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Fin d → ℝ} {Y : Ω → ℝ} {p p' : ℝ≥0∞} {S : Set ((Fin d → ℝ) × ℝ → ℝ)}
    (hmap : MapsZ2ToZ1On ρHat μ X Y p p' S) (hX : Measurable X) (hp : 1 ≤ p)
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZS : Z ∈ S)
    (hZ : Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p')
    (hm : AEStronglyMeasurable (fun x ↦ ρHat.eval Z x) (μ.map X)) :
    Integrable (fun x ↦ ρHat.eval Z x) (μ.map X) :=
  memLp_one_iff_integrable.mp ((memLp_eval_of_mapsZ2ToZ1On hmap hX hZS hZ hm).mono_exponent hp)

/-- Policy-loss specialization of `integrable_eval_of_mapsZ2ToZ1On` showing
$F_i(\boldsymbol{f}(\cdot), \cdot) \in \mathcal{L}_1(\mu.\mathrm{map}\,\boldsymbol{X})$
(`article.tex:304–307, 361`). -/
theorem integrable_evalLoss_of_mapsZ2ToZ1On {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {ρHat : ConditionalRiskMapping d} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Fin d → ℝ} {Y : Ω → ℝ} {p p' : ℝ≥0∞} {S : Set ((Fin d → ℝ) × ℝ → ℝ)}
    (hmap : MapsZ2ToZ1On ρHat μ X Y p p' S) (hX : Measurable X) (hp : 1 ≤ p)
    {ℓ : (Fin k → ℝ) × ℝ → ℝ} {f : (Fin d → ℝ) → (Fin k → ℝ)}
    (hZS : (fun xy : (Fin d → ℝ) × ℝ ↦ ℓ (f xy.1, xy.2)) ∈ S)
    (hZ : (fun xy : (Fin d → ℝ) × ℝ ↦ ℓ (f xy.1, xy.2)) ∈
      Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p')
    (hm : AEStronglyMeasurable (fun x ↦ ρHat.evalLoss ℓ f x) (μ.map X)) :
    Integrable (fun x ↦ ρHat.evalLoss ℓ f x) (μ.map X) :=
  integrable_eval_of_mapsZ2ToZ1On hmap hX hp hZS hZ hm

end ConditionalRiskMappingDefs

section Examples

/-! ### Example 1: Conditional expectation (`article.tex:309–311, 385–390`) -/

/-- **Example 1: Conditional expectation mapping (`article.tex:309–311`)**:
$\widehat{\rho}(Z \mid \boldsymbol{X}_i = \boldsymbol{x}) =
\mathbb{E}\{Z(\boldsymbol{x}, Y_i) \mid \boldsymbol{X}_i = \boldsymbol{x}\} =
\int y, Z(\boldsymbol{x}, y)\,d\mathcal{D}_{Y_i \mid \boldsymbol{X}_i}(\boldsymbol{x})(y)$. -/
noncomputable def condExpectationMapping {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) :
    ConditionalRiskMapping d where
  inst x g := ∫ y, g y ∂(DY x)

@[simp]
theorem condExpectationMapping_inst {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ)
    (x : Fin d → ℝ) (g : ℝ → ℝ) :
    (condExpectationMapping DY).inst x g = ∫ y, g y ∂(DY x) := by rfl

/-- Substitution rule for conditional expectation (`article.tex:310`). -/
theorem condExpectationMapping_evalLoss {d k : ℕ} (DY : Kernel (Fin d → ℝ) ℝ)
    (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) :
    (condExpectationMapping DY).evalLoss ℓ f x = ∫ y, ℓ (f x, y) ∂(DY x) := by rfl

/-- Borel measurability of `x ↦ (condExpectationMapping DY).eval Z x` for Borel measurable `Z`. -/
theorem measurable_condExpectationMapping_eval {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ)
    [IsSFiniteKernel DY] {Z : (Fin d → ℝ) × ℝ → ℝ} (hZ : Measurable Z) :
    Measurable (fun x ↦ (condExpectationMapping DY).eval Z x) := by
  simpa only [ConditionalRiskMapping.eval_apply, condExpectationMapping_inst] using
    hZ.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- **Tower property for conditional expectation (`article.tex:385–390`)**:
$\mathbb{E}_{\mathcal{D}_{\boldsymbol{X}_i}}\{\mathbb{E}\{\ell_i(\boldsymbol{f}(\boldsymbol{X}_i),
Y_i) \mid \boldsymbol{X}_i\}\} =
\mathbb{E}_{\mathcal{D}_i}\{\ell_i(\boldsymbol{f}(\boldsymbol{X}_i), Y_i)\}$ for
$\mathcal{D}_i = \mathcal{D}_{\boldsymbol{X}_i} \otimes \mathcal{D}_{Y_i \mid \boldsymbol{X}_i}$. -/
theorem integral_condExpectationMapping_eq_integral_compProd {d k : ℕ}
    (DX : Measure (Fin d → ℝ)) [SFinite DX]
    (DY : Kernel (Fin d → ℝ) ℝ) [IsSFiniteKernel DY]
    (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ))
    (hint : Integrable (fun xy : (Fin d → ℝ) × ℝ ↦ ℓ (f xy.1, xy.2)) (DX ⊗ₘ DY)) :
    ∫ x, (condExpectationMapping DY).evalLoss ℓ f x ∂DX =
      ∫ xy, ℓ (f xy.1, xy.2) ∂(DX ⊗ₘ DY) := by
  simp_rw [condExpectationMapping_evalLoss]
  exact (Measure.integral_compProd hint).symm

/-- Conditional expectation maps $\mathcal{Z}_2^i$ into $\mathcal{Z}_1^i$ whenever
$1 \le p \le p'$ (`article.tex:267, 309–311`). -/
theorem mapsZ2ToZ1_condExpectationMapping {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Measurable Y) {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hpp' : p ≤ p') :
    MapsZ2ToZ1 (condExpectationMapping (condDistrib Y X μ)) μ X Y p p' := by
  rw [mapsZ2ToZ1_iff]
  intro Z hZ
  rcases mem_Z2Space_iff.mp hZ with ⟨hZm, hZp'⟩
  refine mem_Z1Space_iff.mpr ⟨(measurable_condExpectationMapping_eval _ hZm).comp
    (Measurable.of_comap_le le_rfl), ?_⟩
  have hZ_int : Integrable Z (μ.map fun ω ↦ (X ω, Y ω)) :=
    memLp_one_iff_integrable.mp (hZp'.mono_exponent (hp.trans hpp'))
  have hZ_p : MemLp (fun ω ↦ Z (X ω, Y ω)) p μ :=
    (memLp_map_measure_iff hZm.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mp
      (hZp'.mono_exponent hpp')
  have hce := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hZ_int
  simpa only [ConditionalRiskMapping.eval_apply, condExpectationMapping_inst] using
    (hZ_p.condExp hp).ae_eq hce

/-! ### Example 2: Conditional Value-at-Risk (`article.tex:312–320`) -/

/-- **Example 2: Conditional Value-at-Risk mapping (`article.tex:312–320`)**:
$\mathrm{CVaR}_\alpha^i(Z \mid \boldsymbol{X}_i = \boldsymbol{x}) =
\inf_{w \in \mathbb{R}} \{w + \alpha^{-1} \mathbb{E}\{(Z(\boldsymbol{x}, Y_i) - w)_+
\mid \boldsymbol{X}_i = \boldsymbol{x}\}\}$. -/
noncomputable def condCVaRMapping {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (α : ℝ) :
    ConditionalRiskMapping d where
  inst x g := sInf ((fun w : ℝ ↦ w + α⁻¹ * ∫ y, max (g y - w) 0 ∂(DY x)) '' univ)

@[simp]
theorem condCVaRMapping_inst {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (α : ℝ)
    (x : Fin d → ℝ) (g : ℝ → ℝ) :
    (condCVaRMapping DY α).inst x g =
      sInf ((fun w : ℝ ↦ w + α⁻¹ * ∫ y, max (g y - w) 0 ∂(DY x)) '' univ) := by rfl

theorem condCVaRMapping_inst_eq_cvarVariational {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (α : ℝ)
    (x : Fin d → ℝ) (g : ℝ → ℝ) :
    (condCVaRMapping DY α).inst x g = cvarVariational (DY x) α g := by
  simp [condCVaRMapping_inst, cvarVariational_def, image_univ]

/-- Substitution rule for conditional CVaR (`article.tex:315–320`). -/
theorem condCVaRMapping_evalLoss {d k : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (α : ℝ)
    (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) :
    (condCVaRMapping DY α).evalLoss ℓ f x =
      (condCVaRMapping DY α).paramLoss ℓ (f x) x := by rfl

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [max_def, max_def, abs_le]
  have h1 : a - b ≤ |a - b| := le_abs_self _
  have h2 : -(a - b) ≤ |a - b| := neg_le_abs _
  split_ifs <;> constructor <;> linarith

private lemma continuous_cvarObj_of_finite {P : Measure ℝ} [IsFiniteMeasure P]
    {α : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Continuous (fun w : ℝ ↦ w + α⁻¹ * ∫ y, max (g y - w) 0 ∂P) := by
  by_cases hpos : Integrable (fun y ↦ max (g y) 0) P
  · have hint : ∀ w : ℝ, Integrable (fun y ↦ max (g y - w) 0) P := fun w ↦
      Integrable.mono' (hpos.add (integrable_const (max (-w) 0)))
        ((hg.sub measurable_const).max measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
            (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    have hcont : Continuous (fun w : ℝ ↦ ∫ y, max (g y - w) 0 ∂P) := by
      rw [Metric.continuous_iff]
      intro w₀ ε hε
      let M : ℝ := (P univ).toReal + 1
      have hM : 0 < M := by positivity
      refine ⟨ε / M, div_pos hε hM, fun w hw ↦ ?_⟩
      rw [Real.dist_eq] at hw ⊢
      have hle : |∫ y, max (g y - w) 0 ∂P - ∫ y, max (g y - w₀) 0 ∂P| ≤
          (P univ).toReal * |w - w₀| := by
        rw [← integral_sub (hint w) (hint w₀)]
        calc |∫ y, (max (g y - w) 0 - max (g y - w₀) 0) ∂P|
            ≤ ∫ y, |max (g y - w) 0 - max (g y - w₀) 0| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _, |w - w₀| ∂P := integral_mono ((hint w).sub (hint w₀)).abs
              (integrable_const _) fun y ↦ (abs_max_zero_sub_le _ _).trans_eq
                (by rw [show g y - w - (g y - w₀) = -(w - w₀) by ring, abs_neg])
          _ = (P univ).toReal * |w - w₀| := by simp [Measure.real, smul_eq_mul]
      refine hle.trans_lt ?_
      by_cases hw0 : |w - w₀| = 0
      · rw [hw0, mul_zero]; exact hε
      · calc (P univ).toReal * |w - w₀| < M * (ε / M) :=
            mul_lt_mul' (lt_add_one _).le hw (abs_nonneg _) hM
          _ = ε := mul_div_cancel₀ _ hM.ne'
    exact continuous_id.add (continuous_const.mul hcont)
  · have hzero : ∀ w : ℝ, ∫ y, max (g y - w) 0 ∂P = 0 := fun w ↦ integral_undef fun hw ↦ hpos <|
      Integrable.mono' (hw.add (integrable_const (max w 0)))
        (hg.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          have hle : g y ≤ max (g y - w) 0 + max w 0 := by
            linarith [le_max_left (g y - w) 0, le_max_left w 0]
          exact max_le hle (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    simp_rw [hzero, mul_zero, add_zero]
    exact continuous_id

private lemma sInf_image_univ_eq_sInf_range_rat {φ : ℝ → ℝ} (hφ : Continuous φ) :
    sInf (φ '' univ) = sInf (range fun q : ℚ ↦ φ (q : ℝ)) := by
  have hrat : ∀ (w : ℝ) {ε : ℝ}, 0 < ε → ∃ q : ℚ, φ (q : ℝ) < φ w + ε := fun w ε hε ↦ by
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hφ.continuousAt ε hε
    obtain ⟨q, _, _⟩ := exists_rat_btwn (sub_lt_self w hδ)
    have hqd : dist (q : ℝ) w < δ := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hφq := hdist hqd
    rw [Real.dist_eq, abs_lt] at hφq
    exact ⟨q, by linarith⟩
  by_cases hb : BddBelow (φ '' univ)
  · have hbQ : BddBelow (range fun q : ℚ ↦ φ (q : ℝ)) :=
      hb.mono (by rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), mem_univ _, rfl⟩)
    apply le_antisymm
    · exact csInf_le_csInf hb ⟨φ ((0 : ℚ) : ℝ), 0, rfl⟩
        (by rintro _ ⟨q, rfl⟩; exact ⟨(q : ℝ), mem_univ _, rfl⟩)
    · refine le_csInf ⟨φ 0, 0, mem_univ _, rfl⟩ ?_
      rintro _ ⟨w, _, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q, hq⟩ := hrat w hε
      exact (csInf_le hbQ ⟨q, rfl⟩).trans hq.le
  · have hnbQ : ¬ BddBelow (range fun q : ℚ ↦ φ (q : ℝ)) := by
      rintro ⟨M, hM⟩
      have hnot : ¬ ∀ w : ℝ, M - 1 ≤ φ w :=
        fun hall ↦ hb ⟨M - 1, by rintro _ ⟨w, _, rfl⟩; exact hall w⟩
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      obtain ⟨q, hq⟩ := hrat w zero_lt_one
      exact absurd (hM ⟨q, rfl⟩) (by linarith)
    rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow hnbQ]

private lemma measurable_sInf_nat {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x ↦ sInf (range fun k ↦ f k x)) := by
  classical
  let m : ℕ → α → ℝ := Nat.rec (f 0) (fun n acc x ↦ min (acc x) (f (n + 1) x))
  have hm_meas : ∀ n, Measurable (m n) := fun n ↦ by
    induction n with
    | zero => exact hf 0
    | succ n ih => exact ih.min (hf (n + 1))
  have hm_le : ∀ n x k, k ≤ n → m n x ≤ f k x := fun n x ↦ by
    induction n with
    | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
    | succ n ih =>
      intro k hk
      rcases Nat.le_succ_iff.mp hk with hk | rfl
      · exact (min_le_left _ _).trans (ih k hk)
      · exact min_le_right _ _
  have hm_ex : ∀ n x, ∃ k ≤ n, m n x = f k x := fun n x ↦ by
    induction n with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ n ih =>
      rcases min_cases (m n x) (f (n + 1) x) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · obtain ⟨k, hk, hmk⟩ := ih; exact ⟨k, Nat.le_succ_of_le hk, hmin.trans hmk⟩
      · exact ⟨n + 1, le_rfl, hmin⟩
  let B : Set α := { x | BddBelow (range fun k ↦ f k x) }
  have hB_meas : MeasurableSet B := by
    have hB_eq : B = ⋃ N : ℕ, ⋂ k : ℕ, { x | -(N : ℝ) ≤ f k x } := by
      ext x; simp only [B, mem_ofPred, mem_iUnion, mem_iInter]
      refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨-(N : ℝ), by rintro _ ⟨k, rfl⟩; exact hN k⟩⟩
      obtain ⟨N, _⟩ := exists_nat_ge (-M)
      exact ⟨N, fun k ↦ (by linarith : -(N : ℝ) ≤ M).trans (hM ⟨k, rfl⟩)⟩
    rw [hB_eq]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦
      measurableSet_le measurable_const (hf k)
  let g : ℕ → α → ℝ := fun n x ↦ if x ∈ B then m n x else 0
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    Measurable.ite hB_meas (hm_meas n) measurable_const
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ B
  · have hgx : ∀ n, g n x = m n x := fun n ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
    simp_rw [hgx]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_csInf_lt ⟨f 0 x, mem_range_self 0⟩
      (lt_add_of_pos_right (sInf (range fun k ↦ f k x)) hε)
    refine ⟨k, fun n hn ↦ ?_⟩
    obtain ⟨j, _, hmj⟩ := hm_ex n x
    have hlow : sInf (range fun k ↦ f k x) ≤ m n x := hmj ▸ csInf_le hx ⟨j, rfl⟩
    have hupp : m n x ≤ f k x := hm_le n x k hn
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · have hgx : ∀ n, g n x = 0 := fun n ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
    simp_rw [hgx, Real.sInf_of_not_bddBelow hx]
    exact tendsto_const_nhds

/-- Borel measurability of `x ↦ (condCVaRMapping DY α).eval Z x` for any finite kernel `DY` and
Borel measurable `Z`. -/
theorem measurable_condCVaRMapping_eval {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) [IsFiniteKernel DY]
    (α : ℝ) {Z : (Fin d → ℝ) × ℝ → ℝ} (hZ : Measurable Z) :
    Measurable (fun x ↦ (condCVaRMapping DY α).eval Z x) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have heq : (fun x ↦ (condCVaRMapping DY α).eval Z x) =
      fun x ↦ sInf (range fun k : ℕ ↦
        (e k : ℝ) + α⁻¹ * ∫ y, max (Z (x, y) - (e k : ℝ)) 0 ∂(DY x)) := by
    ext x
    have hcont : Continuous (fun w : ℝ ↦ w + α⁻¹ * ∫ y, max (Z (x, y) - w) 0 ∂(DY x)) := by
      simpa only [Function.comp_apply] using continuous_cvarObj_of_finite (P := DY x) (α := α)
        (hZ.comp (measurable_prodMk_left (x := x)))
    rw [ConditionalRiskMapping.eval_apply, condCVaRMapping_inst,
      sInf_image_univ_eq_sInf_range_rat hcont]
    congr 1; ext y; simp only [mem_range]
    exact ⟨fun ⟨q, hq⟩ ↦ let ⟨k, hk⟩ := he q; ⟨k, hk.symm ▸ hq⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
  rw [heq]
  refine measurable_sInf_nat fun k ↦ measurable_const.add (measurable_const.mul ?_)
  exact ((hZ.sub measurable_const).max measurable_const).stronglyMeasurable
    |>.integral_kernel_prod_right'.measurable

/-- Quantitative $L^1$-bound for conditional CVaR: when `DY x` is a probability measure,
$\alpha \in (0, 1]$, and `Integrable g (DY x)`,
$|\mathrm{CVaR}_\alpha(g \mid \boldsymbol{X} = \boldsymbol{x})| \le
\alpha^{-1} \int |g|\,d(DY\,\boldsymbol{x})$. -/
theorem abs_condCVaRMapping_inst_le {d : ℕ} (DY : Kernel (Fin d → ℝ) ℝ) (x : Fin d → ℝ)
    [IsProbabilityMeasure (DY x)] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {g : ℝ → ℝ} (hg : Integrable g (DY x)) :
    |(condCVaRMapping DY α).inst x g| ≤ α⁻¹ * ∫ y, |g y| ∂(DY x) := by
  rw [condCVaRMapping_inst_eq_cvarVariational,
    ← cvarEnvelope_risk_eq_cvarVariational (DY x) hα0 hα1 hg]
  have hbound := (cvarEnvelope (DY x) hα0 hα1).abs_risk_sub_risk_le hg (integrable_const (0 : ℝ))
  have h0 : (fun y ↦ |g y - 0|) = fun y ↦ |g y| := by ext y; simp
  rwa [RiskEnvelopeMeasure.risk_zero, sub_zero, cvarEnvelope_bound, h0] at hbound

/-- **Variational upper bound for conditional CVaR over $\mathcal{Z}_1^i$ (`article.tex:313`)**:
for every $W \in \mathcal{Z}_1(\mu, \boldsymbol{X}, p)$ (factoring via Doob–Dynkin as
$W = w \circ \boldsymbol{X}$), $\mu$-almost everywhere
$\mathrm{CVaR}_\alpha(Z \mid \boldsymbol{X}) \le W + \alpha^{-1} \mathbb{E}[(Z - W)_+ \mid
\boldsymbol{X}]$. -/
theorem condCVaRMapping_le_of_mem_Z1Space {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Measurable Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hp' : 1 ≤ p')
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZ : Z ∈ Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p')
    {W : Ω → ℝ} (hW : W ∈ Z1Space μ X p) :
    (fun ω ↦ (condCVaRMapping (condDistrib Y X μ) α).eval Z (X ω)) ≤ᵐ[μ]
      fun ω ↦ W ω + α⁻¹ * (μ[fun ω' ↦ max (Z (X ω', Y ω') - W ω') 0 |
        (inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]) ω := by
  rcases mem_Z2Space_iff.mp hZ with ⟨hZm, hZp'⟩
  have hZ_int : Integrable Z (μ.map fun ω ↦ (X ω, Y ω)) :=
    memLp_one_iff_integrable.mp (hZp'.mono_exponent hp')
  obtain ⟨w, hwm, _, hW_eq⟩ := integrable_of_mem_Z1Space hX hp hW
  have hW_int : Integrable W μ := integrable_mem_Z1Space hp hW
  have hZ_comp_int : Integrable (fun ω ↦ Z (X ω, Y ω)) μ :=
    (integrable_map_measure hZm.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mp hZ_int
  let Z' : (Fin d → ℝ) × ℝ → ℝ := fun xy ↦ max (Z xy - w xy.1) 0
  have hZ'm : Measurable Z' := (hZm.sub (hwm.comp measurable_fst)).max measurable_const
  have hZ'_comp_int : Integrable (fun ω ↦ Z' (X ω, Y ω)) μ := by
    refine Integrable.mono' (hZ_comp_int.abs.add hW_int.abs)
      (hZ'm.comp (hX.prodMk hY)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hWω : W ω = w (X ω) := congrFun hW_eq ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hsub : Z (X ω, Y ω) - w (X ω) ≤ |Z (X ω, Y ω)| + |W ω| := by
      rw [hWω]
      linarith [le_abs_self (Z (X ω, Y ω)), neg_le_abs (w (X ω))]
    exact max_le hsub (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hZ'_int : Integrable Z' (μ.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure hZ'm.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mpr hZ'_comp_int
  have hcond_ae := condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hZ'_int
  have hslice_ae := hZ_int.condDistrib_ae hX.aemeasurable hY.aemeasurable
  rw [show (fun ω' ↦ max (Z (X ω', Y ω') - W ω') 0) = fun ω' ↦ Z' (X ω', Y ω') by
    ext ω'; simp [Z', hW_eq]]
  filter_upwards [hcond_ae, hslice_ae] with ω hce hslice
  have hce' : (μ[fun ω' ↦ Z' (X ω', Y ω') |
      (inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]) ω =
      ∫ y, max (Z (X ω, y) - W ω) 0 ∂(condDistrib Y X μ (X ω)) := by
    simpa [Z', congrFun hW_eq ω] using hce
  rw [hce', ConditionalRiskMapping.eval_apply, condCVaRMapping_inst_eq_cvarVariational,
    cvarVariational_def]
  refine csInf_le ⟨∫ y, Z (X ω, y) ∂(condDistrib Y X μ (X ω)), ?_⟩ ⟨W ω, rfl⟩
  rintro _ ⟨t, rfl⟩
  have hpt : ∀ y, Z (X ω, y) ≤ t + α⁻¹ * max (Z (X ω, y) - t) 0 := fun y ↦ by
    rcases le_total (Z (X ω, y)) t with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, add_zero]; exact hle
    · rw [max_eq_left (sub_nonneg.mpr hge)]
      have h1α : 1 ≤ α⁻¹ := by simpa using inv_anti₀ hα0 hα1
      nlinarith [sub_nonneg.mpr hge]
  have hpos_int : Integrable (fun y ↦ max (Z (X ω, y) - t) 0) (condDistrib Y X μ (X ω)) :=
    (hslice.sub (integrable_const t)).pos_part
  have hint : ∫ y, Z (X ω, y) ∂(condDistrib Y X μ (X ω)) ≤
      ∫ y, ((fun _ ↦ t) y + (fun y ↦ α⁻¹ * max (Z (X ω, y) - t) 0) y)
        ∂(condDistrib Y X μ (X ω)) :=
    integral_mono hslice ((integrable_const t).add (hpos_int.const_mul α⁻¹)) hpt
  rwa [integral_add (integrable_const t) (hpos_int.const_mul α⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint

/-- Conditional CVaR at level $\alpha \in (0, 1]$ maps $\mathcal{Z}_2^i$ into $\mathcal{Z}_1^i$
whenever $1 \le p \le p'$ (`article.tex:267, 312–320`). -/
theorem mapsZ2ToZ1_condCVaRMapping {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Measurable Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hpp' : p ≤ p') :
    MapsZ2ToZ1 (condCVaRMapping (condDistrib Y X μ) α) μ X Y p p' := by
  rw [mapsZ2ToZ1_iff]
  intro Z hZ
  rcases mem_Z2Space_iff.mp hZ with ⟨hZm, hZp'⟩
  have hmeas_comap :
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        (fun ω ↦ (condCVaRMapping (condDistrib Y X μ) α).eval Z (X ω)) :=
    (measurable_condCVaRMapping_eval (condDistrib Y X μ) α hZm).comp
      (Measurable.of_comap_le le_rfl)
  refine mem_Z1Space_iff.mpr ⟨hmeas_comap, ?_⟩
  have hZ_int : Integrable Z (μ.map fun ω ↦ (X ω, Y ω)) :=
    memLp_one_iff_integrable.mp (hZp'.mono_exponent (hp.trans hpp'))
  have hZabs_p : MemLp (fun ω ↦ |Z (X ω, Y ω)|) p μ := by
    have hZp : MemLp (fun ω ↦ Z (X ω, Y ω)) p μ :=
      (memLp_map_measure_iff hZm.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mp
        (hZp'.mono_exponent hpp')
    exact hZp.congr_norm
      ((continuous_abs.measurable.comp hZm).comp (hX.prodMk hY)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  have hcond_abs_p :
      MemLp (fun ω ↦ α⁻¹ * ∫ y, |Z (X ω, y)| ∂(condDistrib Y X μ (X ω))) p μ :=
    ((hZabs_p.condExp hp).ae_eq
      (condExp_prod_ae_eq_integral_condDistrib' hX hY.aemeasurable hZ_int.abs)).const_mul α⁻¹
  refine hcond_abs_p.mono' (hmeas_comap.mono hX.comap_le le_rfl).aestronglyMeasurable ?_
  filter_upwards [hZ_int.condDistrib_ae hX.aemeasurable hY.aemeasurable] with ω hslice
  rw [Real.norm_eq_abs, ConditionalRiskMapping.eval_apply]
  exact abs_condCVaRMapping_inst_le (condDistrib Y X μ) (X ω) hα0 hα1 hslice

/-! ### Example 3: Conditional mean-upper-semideviation (`article.tex:321–327`) -/

private lemma memLp_cond_rpow_norm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Measurable Y) {p' : ℝ≥0∞} (hp1' : 1 ≤ p') (hp'_top : p' ≠ ⊤)
    {G : (Fin d → ℝ) × ℝ → ℝ} (hGm : Measurable G) (hG_nonneg : ∀ xy, 0 ≤ G xy)
    (hGp' : MemLp G p' (μ.map fun ω ↦ (X ω, Y ω))) :
    MemLp (fun ω ↦ (∫ y, (G (X ω, y)) ^ p'.toReal
      ∂(condDistrib Y X μ (X ω))) ^ (1 / p'.toReal)) p' μ := by
  have hp'_ne_zero : p' ≠ 0 := (zero_lt_one.trans_le hp1').ne'
  have hq_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'_ne_zero hp'_top
  have hG_rpow_int : Integrable (fun xy ↦ (G xy) ^ p'.toReal) (μ.map fun ω ↦ (X ω, Y ω)) := by
    have h := (integrable_norm_rpow_iff hGm.aestronglyMeasurable hp'_ne_zero hp'_top).mpr hGp'
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg _)] using h
  have hcond_rpow_int := hG_rpow_int.integral_condDistrib hX.aemeasurable hY.aemeasurable
  let H : Ω → ℝ :=
    fun ω ↦ (∫ y, (G (X ω, y)) ^ p'.toReal ∂(condDistrib Y X μ (X ω))) ^ (1 / p'.toReal)
  have hH_meas : Measurable H :=
    ((hGm.pow measurable_const).stronglyMeasurable.integral_kernel_prod_right'.measurable.pow
      measurable_const).comp hX
  have hH_rpow_int : Integrable (fun ω ↦ ‖H ω‖ ^ p'.toReal) μ := by
    have heq : (fun ω ↦ ‖H ω‖ ^ p'.toReal) =
        fun ω ↦ ∫ y, (G (X ω, y)) ^ p'.toReal ∂(condDistrib Y X μ (X ω)) := by
      ext ω
      have hint_nn : 0 ≤ ∫ y, (G (X ω, y)) ^ p'.toReal ∂(condDistrib Y X μ (X ω)) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (hG_nonneg _) _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hint_nn _),
        one_div, Real.rpow_inv_rpow hint_nn hq_pos.ne']
    exact heq ▸ hcond_rpow_int
  exact (integrable_norm_rpow_iff hH_meas.aestronglyMeasurable hp'_ne_zero hp'_top).mp hH_rpow_int

/-- **Example 3: Conditional mean-upper-semideviation mapping (`article.tex:321–327`)**:
$\widehat{\rho}(Z \mid \boldsymbol{X}_i) = \mathbb{E}\{Z \mid \boldsymbol{X}_i\}
+ c (\mathbb{E}\{(Z - \mathbb{E}\{Z \mid \boldsymbol{X}_i\})_+^{p'}
\mid \boldsymbol{X}_i\})^{1/p'}$. -/
noncomputable def condMeanUpperSemideviationMapping {d : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) (c p' : ℝ) :
    ConditionalRiskMapping d where
  inst x g :=
    let μx := ∫ y, g y ∂(DY x)
    μx + c * (∫ y, (max (g y - μx) 0) ^ p' ∂(DY x)) ^ (1 / p')

@[simp]
theorem condMeanUpperSemideviationMapping_inst {d : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) (c p' : ℝ) (x : Fin d → ℝ) (g : ℝ → ℝ) :
    (condMeanUpperSemideviationMapping DY c p').inst x g =
      (∫ y, g y ∂(DY x)) +
        c * (∫ y, (max (g y - ∫ y', g y' ∂(DY x)) 0) ^ p' ∂(DY x)) ^ (1 / p') := by rfl

/-- Substitution rule for conditional mean-upper-semideviation (`article.tex:327`). -/
theorem condMeanUpperSemideviationMapping_evalLoss {d k : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) (c p' : ℝ)
    (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) :
    (condMeanUpperSemideviationMapping DY c p').evalLoss ℓ f x =
      (condMeanUpperSemideviationMapping DY c p').paramLoss ℓ (f x) x := by rfl

/-- Borel measurability of `x ↦ (condMeanUpperSemideviationMapping DY c q).eval Z x` for
Borel measurable `Z`. -/
theorem measurable_condMeanUpperSemideviationMapping_eval {d : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) [IsSFiniteKernel DY] (c q : ℝ)
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZ : Measurable Z) :
    Measurable (fun x ↦ (condMeanUpperSemideviationMapping DY c q).eval Z x) := by
  have hμ : Measurable (fun x ↦ ∫ y, Z (x, y) ∂(DY x)) :=
    hZ.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hdev : Measurable (fun xy : (Fin d → ℝ) × ℝ ↦
      (max (Z xy - ∫ y', Z (xy.1, y') ∂(DY xy.1)) 0) ^ q) :=
    ((hZ.sub (hμ.comp measurable_fst)).max measurable_const).pow measurable_const
  have hint : Measurable (fun x ↦
      ∫ y, (max (Z (x, y) - ∫ y', Z (x, y') ∂(DY x)) 0) ^ q ∂(DY x)) :=
    hdev.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have heq : (fun x ↦ (condMeanUpperSemideviationMapping DY c q).eval Z x) =
      (fun x ↦ ∫ y, Z (x, y) ∂(DY x)) +
        (fun x ↦ c * (∫ y, (max (Z (x, y) - ∫ y', Z (x, y') ∂(DY x)) 0) ^ q ∂(DY x)) ^ (1 / q)) :=
    rfl
  rw [heq]
  exact hμ.add (measurable_const.mul (hint.pow measurable_const))

/-- Conditional mean-upper-semideviation with exponent `p'.toReal` maps $\mathcal{Z}_2^i$ into
$\mathcal{Z}_1^i$ whenever $c \ge 0$, $1 \le p \le p'$, and $p' \ne \infty$
(`article.tex:267, 321–327`). -/
theorem mapsZ2ToZ1_condMeanUpperSemideviationMapping {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Measurable Y) {c : ℝ} (_hc : 0 ≤ c) {p p' : ℝ≥0∞}
    (hp : 1 ≤ p) (hpp' : p ≤ p') (hp'_top : p' ≠ ⊤) :
    MapsZ2ToZ1
      (condMeanUpperSemideviationMapping (condDistrib Y X μ) c p'.toReal) μ X Y p p' := by
  rw [mapsZ2ToZ1_iff]
  intro Z hZ
  rcases mem_Z2Space_iff.mp hZ with ⟨hZm, hZp'⟩
  let DY := condDistrib Y X μ
  let μfn : (Fin d → ℝ) → ℝ := fun x ↦ ∫ y, Z (x, y) ∂(DY x)
  have hμ_meas : Measurable μfn := hZm.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hp1' : 1 ≤ p' := hp.trans hpp'
  have hμ_memLp : MemLp (fun ω ↦ μfn (X ω)) p' μ := by
    have h0 := (mapsZ2ToZ1_iff.mp (mapsZ2ToZ1_condExpectationMapping hX hY hp1' le_rfl)) Z hZ
    simpa only [mem_Z1Space_iff, ConditionalRiskMapping.eval_apply,
      condExpectationMapping_inst] using h0.2
  have hμ_map : MemLp (fun xy : (Fin d → ℝ) × ℝ ↦ μfn xy.1) p' (μ.map fun ω ↦ (X ω, Y ω)) :=
    (memLp_map_measure_iff (hμ_meas.comp measurable_fst).aestronglyMeasurable
      (hX.prodMk hY).aemeasurable).mpr hμ_memLp
  let G : (Fin d → ℝ) × ℝ → ℝ := fun xy ↦ max (Z xy - μfn xy.1) 0
  have hGm : Measurable G := (hZm.sub (hμ_meas.comp measurable_fst)).max measurable_const
  have hGp' : MemLp G p' (μ.map fun ω ↦ (X ω, Y ω)) :=
    (hZp'.sub hμ_map).mono hGm.aestronglyMeasurable (Eventually.of_forall fun xy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs, Pi.sub_apply]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hH := memLp_cond_rpow_norm hX hY hp1' hp'_top hGm (fun _ ↦ le_max_right _ _) hGp'
  refine mem_Z1Space_iff.mpr
    ⟨(measurable_condMeanUpperSemideviationMapping_eval DY c p'.toReal hZm).comp
        (Measurable.of_comap_le le_rfl), ?_⟩
  have hcomb : MemLp (fun ω ↦ μfn (X ω) +
      c * (∫ y, (G (X ω, y)) ^ p'.toReal ∂(DY (X ω))) ^ (1 / p'.toReal)) p' μ :=
    hμ_memLp.add (hH.const_mul c)
  have heq : (fun ω ↦ (condMeanUpperSemideviationMapping DY c p'.toReal).eval Z (X ω)) =
      fun ω ↦ μfn (X ω) + c * (∫ y, (G (X ω, y)) ^ p'.toReal ∂(DY (X ω))) ^ (1 / p'.toReal) := by
    ext ω; simp [ConditionalRiskMapping.eval_apply, condMeanUpperSemideviationMapping_inst, μfn, G]
  exact heq ▸ hcomb.mono_exponent hpp'

/-! ### Example 4: Conditional generalized mean semideviation (`article.tex:328–334`) -/

/-- **Example 4: Conditional generalized mean semideviation mapping (`article.tex:328–334`)**:
$\widehat{\rho}(Z \mid \boldsymbol{X}_i) = \mathbb{E}\{Z \mid \boldsymbol{X}_i\}
+ c (\mathbb{E}\{(R(Z - \mathbb{E}\{Z \mid \boldsymbol{X}_i\}))^{p'}
\mid \boldsymbol{X}_i\})^{1/p'}$
for any nonnegative (possibly nonconvex) $R : \mathbb{R} \to \mathbb{R}$ and $c \ge 0$. -/
noncomputable def condGenMeanSemideviationMapping {d : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) (R : ℝ → ℝ) (c p' : ℝ) :
    ConditionalRiskMapping d where
  inst x g :=
    let μx := ∫ y, g y ∂(DY x)
    μx + c * (∫ y, (R (g y - μx)) ^ p' ∂(DY x)) ^ (1 / p')

@[simp]
theorem condGenMeanSemideviationMapping_inst {d : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) (R : ℝ → ℝ) (c p' : ℝ) (x : Fin d → ℝ) (g : ℝ → ℝ) :
    (condGenMeanSemideviationMapping DY R c p').inst x g =
      (∫ y, g y ∂(DY x)) +
        c * (∫ y, (R (g y - ∫ y', g y' ∂(DY x))) ^ p' ∂(DY x)) ^ (1 / p') := by rfl

/-- Substitution rule for conditional generalized mean semideviation (`article.tex:333`). -/
theorem condGenMeanSemideviationMapping_evalLoss {d k : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) (R : ℝ → ℝ) (c p' : ℝ)
    (ℓ : (Fin k → ℝ) × ℝ → ℝ) (f : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) :
    (condGenMeanSemideviationMapping DY R c p').evalLoss ℓ f x =
      (condGenMeanSemideviationMapping DY R c p').paramLoss ℓ (f x) x := by rfl

/-- Borel measurability of `x ↦ (condGenMeanSemideviationMapping DY R c q).eval Z x` when both
$Z$ and $(x, y) \mapsto R(Z(x, y) - \mathbb{E}[Z \mid \boldsymbol{X} = \boldsymbol{x}])$ are Borel
measurable. -/
theorem measurable_condGenMeanSemideviationMapping_eval {d : ℕ}
    (DY : Kernel (Fin d → ℝ) ℝ) [IsSFiniteKernel DY] (R : ℝ → ℝ) (c q : ℝ)
    {Z : (Fin d → ℝ) × ℝ → ℝ} (hZ : Measurable Z)
    (hG : Measurable (fun xy : (Fin d → ℝ) × ℝ ↦
      R (Z xy - ∫ y', Z (xy.1, y') ∂(DY xy.1)))) :
    Measurable (fun x ↦ (condGenMeanSemideviationMapping DY R c q).eval Z x) := by
  have hμ : Measurable (fun x ↦ ∫ y, Z (x, y) ∂(DY x)) :=
    hZ.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hint : Measurable (fun x ↦
      ∫ y, (R (Z (x, y) - ∫ y', Z (x, y') ∂(DY x))) ^ q ∂(DY x)) :=
    (hG.pow measurable_const).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have heq : (fun x ↦ (condGenMeanSemideviationMapping DY R c q).eval Z x) =
      (fun x ↦ ∫ y, Z (x, y) ∂(DY x)) +
        (fun x ↦ c * (∫ y, (R (Z (x, y) - ∫ y', Z (x, y') ∂(DY x))) ^ q ∂(DY x)) ^ (1 / q)) :=
    rfl
  rw [heq]
  exact hμ.add (measurable_const.mul (hint.pow measurable_const))

/-- Conditional generalized mean semideviation maps qualifying $Z \in \mathcal{Z}_2^i$ satisfying
$R(Z - \mathbb{E}[Z \mid \boldsymbol{X}]) \in \mathcal{Z}_2^i$ into $\mathcal{Z}_1^i$ whenever
$R \ge 0$, $1 \le p \le p'$, and $p' \ne \infty$ (`article.tex:328–334`). -/
theorem mapsZ2ToZ1On_condGenMeanSemideviationMapping {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {Y : Ω → ℝ} (hY : Measurable Y) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (c : ℝ) {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hpp' : p ≤ p') (hp'_top : p' ≠ ⊤) :
    MapsZ2ToZ1On (condGenMeanSemideviationMapping (condDistrib Y X μ) R c p'.toReal)
      μ X Y p p'
      { Z | (fun xy : (Fin d → ℝ) × ℝ ↦
          R (Z xy - ∫ y', Z (xy.1, y') ∂(condDistrib Y X μ xy.1))) ∈
        Z2Space (μ.map fun ω ↦ (X ω, Y ω)) p' } := by
  rw [mapsZ2ToZ1On_iff]
  intro Z hZS hZ
  rcases mem_Z2Space_iff.mp hZ with ⟨hZm, _⟩
  rcases mem_Z2Space_iff.mp hZS with ⟨hGm, hGp'⟩
  let DY := condDistrib Y X μ
  let μfn : (Fin d → ℝ) → ℝ := fun x ↦ ∫ y, Z (x, y) ∂(DY x)
  have hp1' : 1 ≤ p' := hp.trans hpp'
  have hμ_memLp : MemLp (fun ω ↦ μfn (X ω)) p' μ := by
    have h0 := (mapsZ2ToZ1_iff.mp (mapsZ2ToZ1_condExpectationMapping hX hY hp1' le_rfl)) Z hZ
    simpa only [mem_Z1Space_iff, ConditionalRiskMapping.eval_apply,
      condExpectationMapping_inst] using h0.2
  let G : (Fin d → ℝ) × ℝ → ℝ := fun xy ↦ R (Z xy - μfn xy.1)
  have hH := memLp_cond_rpow_norm hX hY hp1' hp'_top hGm (fun _ ↦ hR _) hGp'
  refine mem_Z1Space_iff.mpr
    ⟨(measurable_condGenMeanSemideviationMapping_eval DY R c p'.toReal hZm hGm).comp
        (Measurable.of_comap_le le_rfl), ?_⟩
  have hcomb : MemLp (fun ω ↦ μfn (X ω) +
      c * (∫ y, (G (X ω, y)) ^ p'.toReal ∂(DY (X ω))) ^ (1 / p'.toReal)) p' μ :=
    hμ_memLp.add (hH.const_mul c)
  have heq :
      (fun ω ↦ (condGenMeanSemideviationMapping DY R c p'.toReal).eval Z (X ω)) =
      fun ω ↦ μfn (X ω) + c * (∫ y, (G (X ω, y)) ^ p'.toReal ∂(DY (X ω))) ^ (1 / p'.toReal) := by
    ext ω; simp [ConditionalRiskMapping.eval_apply, condGenMeanSemideviationMapping_inst, μfn, G]
  exact heq ▸ hcomb.mono_exponent hpp'

/-- **Formalization of the generality observation in `article.tex:333–334`**:
For $R \equiv 1 \ge 0$, $c = 1$, $p' = 1$, and $\mathcal{D}_{Y \mid \boldsymbol{X}}(\boldsymbol{x})
= \delta_0$, `condGenMeanSemideviationMapping` satisfies the substitution rule while failing
positive homogeneity: $\widehat{\rho}(2 \cdot 0) = 1 \neq 2 = 2\widehat{\rho}(0)$. -/
theorem condGenMeanSemideviationMapping_not_posHom :
    ∃ (DY : Kernel (Fin 1 → ℝ) ℝ) (_ : IsMarkovKernel DY) (R : ℝ → ℝ),
      (∀ t, 0 ≤ R t) ∧
      (condGenMeanSemideviationMapping DY R 1 1).inst 0 (fun _ ↦ (2 : ℝ) * 0) ≠
        2 * (condGenMeanSemideviationMapping DY R 1 1).inst 0 (fun _ ↦ 0) := by
  refine ⟨Kernel.const (Fin 1 → ℝ) (Measure.dirac 0), inferInstance, fun _ ↦ 1,
    fun _ ↦ zero_le_one, ?_⟩
  simp [condGenMeanSemideviationMapping_inst]

end Examples

end Papers.arxiv_2312_01110
