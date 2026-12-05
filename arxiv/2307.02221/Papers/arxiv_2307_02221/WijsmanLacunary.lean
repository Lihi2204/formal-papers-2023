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

public import Papers.arxiv_2307_02221.LacunarySummability
public import Papers.arxiv_2307_02221.WijsmanUniformIntegrability

/-!
# Wijsman Lacunary Modulated Statistical Convergence, Cesàro Convergence, and UI

This module formalizes Section 3 of Maria del Pilar Romero de la Rosa, *On
set-convergence statistically modulated* (`arXiv:2307.02221`), lifting the scalar lacunary
summability theory of `LacunarySummability` to sequences in the hyperspace
`TopologicalSpace.NonemptyCloseds X` ($\mathrm{CL}(X)$) of nonempty closed subsets of a metric or
pseudometric space $X$, under standard Lean axioms.

## Main declarations

* **Bridge from global to $\theta$-compatibility**:
  `IsCompatibleModulus.isLacunaryCompatibleModulus`, confirming that every compatible modulus
  function is $\theta$-compatible for any lacunary sequence `θ`.
* **Wijsman $\theta$-lacunary $f$-statistical and statistical convergence (`WS_θ^f`, `WS_θ`)**:
  `IsWijsmanLacunaryModulusStatConv`, `wijsmanLacunaryModulusStatClass`,
  `IsWijsmanLacunaryStatConv`, `wijsmanLacunaryStatClass`,
  `isWijsmanLacunaryModulusStatConv_iff_tendsto`,
  `IsWijsmanLacunaryModulusStatConv.isWijsmanLacunaryStatConv`,
  `IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusStatConv_iff_isWijsmanLacunaryStatConv`,
  `IsLacunaryCompatibleModulus.wijsmanLacunaryModulusStatClass_eq`,
  `IsWijsmanLacunaryStatConv.unique`, `IsWijsmanLacunaryModulusStatConv.unique`.
* **Wijsman $\theta$-lacunary $f$-strong Cesàro and strong Cesàro convergence (`WN_θ^f`,
  `WN_θ`)**: `IsWijsmanLacunaryModulusCesaroConv`, `wijsmanLacunaryModulusCesaroClass`,
  `IsWijsmanLacunaryCesaroConv`, `wijsmanLacunaryCesaroClass`,
  `IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryCesaroConv`,
  `IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryStatConv`,
  `IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_iff`,
  `IsLacunaryCompatibleModulus.wijsmanLacunaryModulusCesaroClass_eq`.
* **Converses for $WS_\theta^f = WS_\theta$ and $WN_\theta^f = WN_\theta$**:
  `isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusStatClass_eq`,
  `wijsmanLacunaryModulusStatClass_eq_iff_isLacunaryCompatibleModulus`,
  `isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusCesaroClass_eq`,
  `wijsmanLacunaryModulusCesaroClass_eq_iff_isLacunaryCompatibleModulus`, with unconditional
  specializations to $\mathbb{R}$ and $\mathbb{C}$.
* **Wijsman $\theta$-lacunary uniform integrability (`WI_θ`, `WI_θ^norm`) and Cesàro–statistical
  characterizations**: `IsWijsmanLacunaryUI`, `wijsmanLacunaryUIClass`,
  `IsWijsmanNormLacunaryUI`, `wijsmanNormLacunaryUIClass`,
  `IsWijsmanBounded.isWijsmanLacunaryUI`,
  `IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryModulusStatConv`,
  `wijsmanLacunaryModulusCesaroClass_subset_stat`,
  `IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_normUI`,
  `IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_ui`,
  `wijsmanLacunaryModulusStatClass_inter_ui_subset_cesaro`,
  `isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro`,
  `isLacunaryCompatibleModulus_of_stat_inter_normUI_subset_cesaro`, and
  `not_wijsmanUI_subset_wijsmanLacunaryUI_powTwoLacunary`.

## Source correspondence

Corresponds to Section 3 (`\label{tres}`, `main.tex` lines 374–553) of Romero de la Rosa
(`arXiv:2307.02221`):
* Compatibility remark (`main.tex` line 402): `IsCompatibleModulus.isLacunaryCompatibleModulus`.
* Lacunary $f$-statistical Wijsman equivalence (`main.tex` lines 404–415):
  `IsWijsmanLacunaryModulusStatConv.isWijsmanLacunaryStatConv`,
  `IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusStatConv_iff_isWijsmanLacunaryStatConv`.
* Lacunary $f$-strong Cesàro Wijsman equivalence (`main.tex` lines 418–431):
  `IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryCesaroConv`,
  `IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_iff`.
* Converses (`\label{reciprocolacunary}`, `main.tex` lines 433–491):
  `isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusStatClass_eq`,
  `isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusCesaroClass_eq`.
* Lacunary uniform integrability and `WS_θ^f ∩ WI_θ ⊆ WN_θ^f` (`main.tex` lines 493–553):
  `IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryModulusStatConv`,
  `wijsmanLacunaryModulusStatClass_inter_ui_subset_cesaro`,
  `isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro`.

## Formalization Notes

* On `main.tex` line 506 (following the definition of $WI_\theta$), the paper states that every
  Wijsman uniformly integrable sequence is Wijsman $\theta$-lacunary uniformly integrable
  ($WI \subseteq WI_\theta$), and on `main.tex` line 522 proves $WS_\theta^f \cap WI_\theta
  \subseteq WN_\theta^f$ by saying that $(d(x, A_n))_n$ is uniformly integrable. For the literal
  unnormalized block-sum definition of $\theta$-lacunary uniform integrability
  (`IsWijsmanLacunaryUI`, $\lim_{M \to \infty} \sup_t \sum_{k \in I_t,\, d(x, A_k) \ge M}
  d(x, A_k) = 0$), the inclusion $WI \subseteq WI_\theta$ does not hold in general: on $\mathbb{R}$
  with the dyadic lacunary sequence $\theta_0 = 0$, $\theta_{t} = 2^{t}$ for $t \ge 1$
  (`powTwoLacunary`), the singleton sequence placing $\{2^{m}\}$ at $k = \theta_{2m+1}$
  ($m \ge 1$) and $\{0\}$ elsewhere is Wijsman uniformly integrable ($WI$), yet the tail sum on
  block $I_{2m}$ is $2^{m} \to \infty$ (`not_wijsmanUI_subset_wijsmanLacunaryUI_powTwoLacunary`).
  By contrast, under the block-length-normalized notion `IsWijsmanNormLacunaryUI`
  ($WI_\theta^{\mathrm{norm}}$), both $WI_\theta \subseteq WI_\theta^{\mathrm{norm}}$ and
  $WS_\theta^f \cap WI_\theta^{\mathrm{norm}} \subseteq WN_\theta^f$ (hence
  $WS_\theta^f \cap WI_\theta \subseteq WN_\theta^f$ as stated in Section 3) hold whenever $f$ is
  $\theta$-compatible, and the converse $WS_\theta^f \cap WI_\theta \subseteq WN_\theta^f \implies
  f$ $\theta$-compatible holds unconditionally for both $WI_\theta$ and $WI_\theta^{\mathrm{norm}}$.
-/

@[expose] public section

open PaperLib
open scoped NNReal Topology ENNReal

namespace Papers.arxiv_2307_02221

/-! ### 1. Global compatibility implies $\theta$-compatibility -/

section CompatibilityBridge

/-- Every compatible modulus function `f` is $\theta$-compatible for any lacunary sequence `θ`. -/
theorem IsCompatibleModulus.isLacunaryCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) :
    IsLacunaryCompatibleModulus θ f := by
  refine ⟨hf.isModulusFunction, ?_⟩
  have hle : ∀ ε : ℝ≥0, lacunaryModulusPhi θ f ε ≤ modulusPhi f ε := fun ε ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ) < b :=
      Filter.eventually_lt_of_limsup_lt hb (isBoundedUnder_modulusRatio hf.isModulusFunction ε)
    exact Filter.limsup_le_of_le (isCoboundedUnder_lacunaryModulusRatio θ f ε)
      ((hθ.tendsto_step.eventually hev).mono fun _ h ↦ h.le)
  exact squeeze_zero (fun ε ↦ lacunaryModulusPhi_nonneg θ hf.isModulusFunction ε) hle hf.2

end CompatibilityBridge

/-! ### 2. Wijsman $\theta$-lacunary $f$-statistical convergence (`WS_θ^f`, `WS_θ`) -/

section WijsmanLacunaryStat

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman $\theta$-lacunary $f$-statistical convergence (`A_n →^{WS_θ^f} L`, Bhardwaj–Dhawan
2017): for every `x : X`, the point-to-set distance sequence `n ↦ d(x, A_n)` is lacunary
$f$-statistically convergent to `d(x, L)` along `θ`. -/
def IsWijsmanLacunaryModulusStatConv (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0)
    (A : ℕ → TopologicalSpace.NonemptyCloseds X) (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsLacunaryModulusStatConv θ f
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanLacunaryModulusStatConv`. -/
theorem isWijsmanLacunaryModulusStatConv_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0)
    (A : ℕ → TopologicalSpace.NonemptyCloseds X) (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryModulusStatConv θ f A L =
      ∀ x : X, IsLacunaryModulusStatConv θ f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanLacunaryModulusStatConv`. -/
@[simp, grind =]
theorem isWijsmanLacunaryModulusStatConv_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryModulusStatConv θ f A L ↔
      ∀ x : X, IsLacunaryModulusStatConv θ f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WS_θ^f` of Wijsman $\theta$-lacunary $f$-statistically convergent sequences in
$\mathrm{CL}(X)$. -/
def wijsmanLacunaryModulusStatClass (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ)
    (f : ℝ≥0 → ℝ≥0) : Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryModulusStatConv θ f A L}

/-- Definitional unfolding of `wijsmanLacunaryModulusStatClass`. -/
theorem wijsmanLacunaryModulusStatClass_def (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ)
    (f : ℝ≥0 → ℝ≥0) :
    wijsmanLacunaryModulusStatClass X θ f =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryModulusStatConv θ f A L} :=
  rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanLacunaryModulusStatClass`. -/
@[simp, grind =]
theorem mem_wijsmanLacunaryModulusStatClass_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanLacunaryModulusStatClass X θ f ↔
      ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryModulusStatConv θ f A L := Iff.rfl

/-- Wijsman $\theta$-lacunary statistical convergence (`A_n →^{WS_θ} L`):
`IsWijsmanLacunaryModulusStatConv θ id A L`. -/
def IsWijsmanLacunaryStatConv (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  IsWijsmanLacunaryModulusStatConv θ id A L

/-- Definitional unfolding of `IsWijsmanLacunaryStatConv`. -/
theorem isWijsmanLacunaryStatConv_def (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryStatConv θ A L = IsWijsmanLacunaryModulusStatConv θ id A L := rfl

/-- Pointwise characterization of `IsWijsmanLacunaryStatConv`. -/
@[simp, grind =]
theorem isWijsmanLacunaryStatConv_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryStatConv θ A L ↔
      ∀ x : X, IsLacunaryStatConv θ
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WS_θ` of Wijsman $\theta$-lacunary statistically convergent sequences in
$\mathrm{CL}(X)$. -/
def wijsmanLacunaryStatClass (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryStatConv θ A L}

/-- Definitional unfolding of `wijsmanLacunaryStatClass`. -/
theorem wijsmanLacunaryStatClass_def (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    wijsmanLacunaryStatClass X θ =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryStatConv θ A L} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanLacunaryStatClass`. -/
@[simp, grind =]
theorem mem_wijsmanLacunaryStatClass_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanLacunaryStatClass X θ ↔
      ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryStatConv θ A L := Iff.rfl

/-- At the identity modulus `id`,
`wijsmanLacunaryModulusStatClass X θ id = wijsmanLacunaryStatClass X θ`. -/
@[simp]
theorem wijsmanLacunaryModulusStatClass_id (θ : ℕ → ℕ) :
    wijsmanLacunaryModulusStatClass X θ id = wijsmanLacunaryStatClass X θ := rfl

/-- Explicit block-ratio limit characterization of `IsWijsmanLacunaryModulusStatConv`. -/
theorem isWijsmanLacunaryModulusStatConv_iff_tendsto {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryModulusStatConv θ f A L ↔
      ∀ x : X, ∀ ε > 0, Filter.Tendsto
        (fun t : ℕ ↦
          (f (((lacunaryBlock θ t).filter
            (fun k ↦ ε < |Metric.infDist x (A k : Set X) -
              Metric.infDist x (L : Set X)|)).card) : ℝ) / (f (lacunaryStep θ t) : ℝ))
        Filter.atTop (𝓝 0) := by
  simp only [isWijsmanLacunaryModulusStatConv_iff, isLacunaryModulusStatConv_iff_tendsto,
    Real.dist_eq]

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman $\theta$-lacunary $f$-statistically
convergent to itself for any modulus function `f` and lacunary sequence `θ`. -/
theorem isWijsmanLacunaryModulusStatConv_const {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryModulusStatConv θ f (fun _ ↦ L) L :=
  fun _ ↦ Tendsto.isLacunaryModulusStatConv hθ hf tendsto_const_nhds

/-- Classical Wijsman convergence implies Wijsman $\theta$-lacunary $f$-statistical convergence for
any modulus function `f` and lacunary sequence `θ`. -/
theorem IsWijsmanConv.isWijsmanLacunaryModulusStatConv {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanConv A L) : IsWijsmanLacunaryModulusStatConv θ f A L :=
  fun x ↦ Tendsto.isLacunaryModulusStatConv hθ hf (isWijsmanConv_iff.mp h x)

/-- Classical Wijsman convergence implies Wijsman $\theta$-lacunary statistical convergence along
any lacunary sequence `θ`. -/
theorem IsWijsmanConv.isWijsmanLacunaryStatConv {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanConv A L) : IsWijsmanLacunaryStatConv θ A L :=
  h.isWijsmanLacunaryModulusStatConv hθ Filter.isModulusFunction_id

/-- **Lacunary $f$-Statistical Inclusion**: for any modulus function `f`, Wijsman $\theta$-lacunary
$f$-statistical convergence implies Wijsman $\theta$-lacunary statistical convergence. -/
theorem IsWijsmanLacunaryModulusStatConv.isWijsmanLacunaryStatConv {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanLacunaryModulusStatConv θ f A L) :
    IsWijsmanLacunaryStatConv θ A L :=
  fun x ↦ (isWijsmanLacunaryModulusStatConv_iff.mp h x).isLacunaryStatConv hf

/-- `wijsmanLacunaryModulusStatClass X θ f ⊆ wijsmanLacunaryStatClass X θ` for any modulus `f`. -/
theorem wijsmanLacunaryModulusStatClass_subset {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryModulusStatClass X θ f ⊆ wijsmanLacunaryStatClass X θ :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.isWijsmanLacunaryStatConv hf⟩

/-- **Lacunary $f$-Statistical Equivalence**: when `f` is $\theta$-compatible along a lacunary
sequence `θ`, Wijsman $\theta$-lacunary $f$-statistical convergence coincides with Wijsman
$\theta$-lacunary statistical convergence. -/
theorem IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusStatConv_iff_isWijsmanLacunaryStatConv
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryModulusStatConv θ f A L ↔ IsWijsmanLacunaryStatConv θ A L :=
  forall_congr' fun _ ↦ hf.isLacunaryModulusStatConv_iff_isLacunaryStatConv hθ

/-- For any $\theta$-compatible modulus `f` along a lacunary sequence `θ`, `WS_θ = WS_θ^f`. -/
theorem IsLacunaryCompatibleModulus.wijsmanLacunaryModulusStatClass_eq {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) :
    wijsmanLacunaryStatClass X θ = wijsmanLacunaryModulusStatClass X θ f := by
  ext A
  simp only [mem_wijsmanLacunaryStatClass_iff, mem_wijsmanLacunaryModulusStatClass_iff,
    hf.isWijsmanLacunaryModulusStatConv_iff_isWijsmanLacunaryStatConv hθ]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of Wijsman $\theta$-lacunary statistical limits in $\mathrm{CL}(X)$ over any metric
space `X`. -/
theorem IsWijsmanLacunaryStatConv.unique {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanLacunaryStatConv θ A L₁) (h₂ : IsWijsmanLacunaryStatConv θ A L₂) :
    L₁ = L₂ :=
  nonemptyCloseds_eq_of_forall_infDist_eq fun x ↦
    dist_eq_zero.mp ((isWijsmanLacunaryStatConv_iff.mp h₁ x).dist_eq_zero hθ
      (isWijsmanLacunaryStatConv_iff.mp h₂ x))

/-- Uniqueness of Wijsman $\theta$-lacunary $f$-statistical limits in $\mathrm{CL}(X)$ for any
modulus function `f` over a metric space `X`. -/
theorem IsWijsmanLacunaryModulusStatConv.unique {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanLacunaryModulusStatConv θ f A L₁)
    (h₂ : IsWijsmanLacunaryModulusStatConv θ f A L₂) : L₁ = L₂ :=
  (h₁.isWijsmanLacunaryStatConv hf).unique hθ (h₂.isWijsmanLacunaryStatConv hf)

end Metric

end WijsmanLacunaryStat

/-! ### 3. Wijsman $\theta$-lacunary $f$-strong Cesàro convergence (`WN_θ^f`, `WN_θ`) -/

section WijsmanLacunaryCesaro

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Wijsman $\theta$-lacunary $f$-strong Cesàro convergence (`A_n →^{WN_θ^f} L`): for every
`x : X`, `n ↦ d(x, A_n)` is lacunary $f$-strong Cesàro convergent to `d(x, L)` along `θ`. -/
def IsWijsmanLacunaryModulusCesaroConv (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0)
    (A : ℕ → TopologicalSpace.NonemptyCloseds X) (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsLacunaryModulusCesaroConv θ f
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanLacunaryModulusCesaroConv`. -/
theorem isWijsmanLacunaryModulusCesaroConv_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0)
    (A : ℕ → TopologicalSpace.NonemptyCloseds X) (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryModulusCesaroConv θ f A L =
      ∀ x : X, IsLacunaryModulusCesaroConv θ f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanLacunaryModulusCesaroConv`. -/
@[simp, grind =]
theorem isWijsmanLacunaryModulusCesaroConv_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryModulusCesaroConv θ f A L ↔
      ∀ x : X, IsLacunaryModulusCesaroConv θ f
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WN_θ^f` of Wijsman $\theta$-lacunary $f$-strong Cesàro convergent sequences in
$\mathrm{CL}(X)$. -/
def wijsmanLacunaryModulusCesaroClass (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ)
    (f : ℝ≥0 → ℝ≥0) : Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryModulusCesaroConv θ f A L}

/-- Definitional unfolding of `wijsmanLacunaryModulusCesaroClass`. -/
theorem wijsmanLacunaryModulusCesaroClass_def (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ)
    (f : ℝ≥0 → ℝ≥0) :
    wijsmanLacunaryModulusCesaroClass X θ f =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryModulusCesaroConv θ f A L} :=
  rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanLacunaryModulusCesaroClass`. -/
@[simp, grind =]
theorem mem_wijsmanLacunaryModulusCesaroClass_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanLacunaryModulusCesaroClass X θ f ↔
      ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryModulusCesaroConv θ f A L :=
  Iff.rfl

/-- Wijsman $\theta$-lacunary strong Cesàro convergence (`A_n →^{WN_θ} L`):
`IsWijsmanLacunaryModulusCesaroConv θ id A L`. -/
def IsWijsmanLacunaryCesaroConv (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsLacunaryCesaroConv θ
    (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X))

/-- Definitional unfolding of `IsWijsmanLacunaryCesaroConv`. -/
theorem isWijsmanLacunaryCesaroConv_def (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X)
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryCesaroConv θ A L =
      ∀ x : X, IsLacunaryCesaroConv θ
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := rfl

/-- Pointwise characterization of `IsWijsmanLacunaryCesaroConv`. -/
@[simp, grind =]
theorem isWijsmanLacunaryCesaroConv_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryCesaroConv θ A L ↔
      ∀ x : X, IsLacunaryCesaroConv θ
        (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) (Metric.infDist x (L : Set X)) := Iff.rfl

end PseudoMetric

/-- The class `WN_θ` of Wijsman $\theta$-lacunary strong Cesàro convergent sequences in
$\mathrm{CL}(X)$. -/
def wijsmanLacunaryCesaroClass (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryCesaroConv θ A L}

/-- Definitional unfolding of `wijsmanLacunaryCesaroClass`. -/
theorem wijsmanLacunaryCesaroClass_def (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    wijsmanLacunaryCesaroClass X θ =
      {A | ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryCesaroConv θ A L} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanLacunaryCesaroClass`. -/
@[simp, grind =]
theorem mem_wijsmanLacunaryCesaroClass_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanLacunaryCesaroClass X θ ↔
      ∃ L : TopologicalSpace.NonemptyCloseds X, IsWijsmanLacunaryCesaroConv θ A L := Iff.rfl

/-- At `id`, Wijsman $\theta$-lacunary `id`-strong Cesàro convergence agrees with classical Wijsman
$\theta$-lacunary strong Cesàro convergence. -/
theorem isWijsmanLacunaryModulusCesaroConv_id_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryModulusCesaroConv θ id A L ↔ IsWijsmanLacunaryCesaroConv θ A L :=
  forall_congr' fun _ ↦ isLacunaryModulusCesaroConv_id_iff

/-- At `id`, `wijsmanLacunaryModulusCesaroClass X θ id = wijsmanLacunaryCesaroClass X θ`. -/
@[simp]
theorem wijsmanLacunaryModulusCesaroClass_id (θ : ℕ → ℕ) :
    wijsmanLacunaryModulusCesaroClass X θ id = wijsmanLacunaryCesaroClass X θ := by
  ext A
  simp only [mem_wijsmanLacunaryModulusCesaroClass_iff, mem_wijsmanLacunaryCesaroClass_iff,
    isWijsmanLacunaryModulusCesaroConv_id_iff]

/-- Every constant sequence in $\mathrm{CL}(X)$ is Wijsman $\theta$-lacunary strong Cesàro
convergent to itself. -/
theorem isWijsmanLacunaryCesaroConv_const {θ : ℕ → ℕ}
    (L : TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryCesaroConv θ (fun _ ↦ L) L := fun _ ↦ by
  rw [isLacunaryCesaroConv_iff]
  simp only [dist_self, Finset.sum_const_zero, zero_div]
  exact tendsto_const_nhds

/-- For any modulus function `f`, Wijsman $\theta$-lacunary $f$-strong Cesàro convergence implies
classical Wijsman $\theta$-lacunary strong Cesàro convergence. -/
theorem IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryCesaroConv {θ : ℕ → ℕ}
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanLacunaryModulusCesaroConv θ f A L) : IsWijsmanLacunaryCesaroConv θ A L :=
  fun x ↦ (isWijsmanLacunaryModulusCesaroConv_iff.mp h x).isLacunaryCesaroConv hf

/-- For any modulus function `f`, Wijsman $\theta$-lacunary $f$-strong Cesàro convergence implies
Wijsman $\theta$-lacunary $f$-statistical convergence. -/
theorem IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryModulusStatConv {θ : ℕ → ℕ}
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanLacunaryModulusCesaroConv θ f A L) : IsWijsmanLacunaryModulusStatConv θ f A L :=
  fun x ↦ (isWijsmanLacunaryModulusCesaroConv_iff.mp h x).isLacunaryModulusStatConv hf

/-- **Lacunary $f$-Cesàro $\implies$ Statistical Inclusion**: for every modulus function `f`,
Wijsman $\theta$-lacunary $f$-strong Cesàro convergence implies Wijsman $\theta$-lacunary
statistical convergence. -/
theorem IsWijsmanLacunaryModulusCesaroConv.isWijsmanLacunaryStatConv {θ : ℕ → ℕ}
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanLacunaryModulusCesaroConv θ f A L) : IsWijsmanLacunaryStatConv θ A L :=
  (h.isWijsmanLacunaryModulusStatConv hf).isWijsmanLacunaryStatConv hf

/-- Classical Wijsman $\theta$-lacunary strong Cesàro convergence implies classical Wijsman
$\theta$-lacunary statistical convergence. -/
theorem IsWijsmanLacunaryCesaroConv.isWijsmanLacunaryStatConv {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanLacunaryCesaroConv θ A L) : IsWijsmanLacunaryStatConv θ A L :=
  fun x ↦ (isWijsmanLacunaryCesaroConv_iff.mp h x).isLacunaryStatConv

/-- `wijsmanLacunaryModulusCesaroClass X θ f ⊆ wijsmanLacunaryCesaroClass X θ`. -/
theorem wijsmanLacunaryModulusCesaroClass_subset_cesaro {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryModulusCesaroClass X θ f ⊆ wijsmanLacunaryCesaroClass X θ :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.isWijsmanLacunaryCesaroConv hf⟩

/-- `wijsmanLacunaryModulusCesaroClass X θ f ⊆ wijsmanLacunaryModulusStatClass X θ f`. -/
theorem wijsmanLacunaryModulusCesaroClass_subset_stat {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryModulusCesaroClass X θ f ⊆ wijsmanLacunaryModulusStatClass X θ f :=
  fun _ ⟨L, hL⟩ ↦ ⟨L, hL.isWijsmanLacunaryModulusStatConv hf⟩

/-- **Lacunary $f$-Cesàro Equivalence**: when `f` is $\theta$-compatible along a lacunary sequence
`θ`, Wijsman $\theta$-lacunary $f$-strong Cesàro convergence coincides with Wijsman
$\theta$-lacunary strong Cesàro convergence. -/
theorem IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_iff
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryModulusCesaroConv θ f A L ↔ IsWijsmanLacunaryCesaroConv θ A L :=
  forall_congr' fun _ ↦ hf.isLacunaryModulusCesaroConv_iff_isLacunaryCesaroConv hθ

/-- For any $\theta$-compatible modulus `f` along a lacunary sequence `θ`, `WN_θ = WN_θ^f`. -/
theorem IsLacunaryCompatibleModulus.wijsmanLacunaryModulusCesaroClass_eq {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) :
    wijsmanLacunaryCesaroClass X θ = wijsmanLacunaryModulusCesaroClass X θ f := by
  ext A
  simp only [mem_wijsmanLacunaryCesaroClass_iff, mem_wijsmanLacunaryModulusCesaroClass_iff,
    hf.isWijsmanLacunaryModulusCesaroConv_iff hθ]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Uniqueness of Wijsman $\theta$-lacunary strong Cesàro limits in $\mathrm{CL}(X)$. -/
theorem IsWijsmanLacunaryCesaroConv.unique {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanLacunaryCesaroConv θ A L₁) (h₂ : IsWijsmanLacunaryCesaroConv θ A L₂) :
    L₁ = L₂ :=
  h₁.isWijsmanLacunaryStatConv.unique hθ h₂.isWijsmanLacunaryStatConv

/-- Uniqueness of Wijsman $\theta$-lacunary $f$-strong Cesàro limits in $\mathrm{CL}(X)$. -/
theorem IsWijsmanLacunaryModulusCesaroConv.unique {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L₁ L₂ : TopologicalSpace.NonemptyCloseds X}
    (h₁ : IsWijsmanLacunaryModulusCesaroConv θ f A L₁)
    (h₂ : IsWijsmanLacunaryModulusCesaroConv θ f A L₂) : L₁ = L₂ :=
  (h₁.isWijsmanLacunaryStatConv hf).unique hθ (h₂.isWijsmanLacunaryStatConv hf)

end Metric

end WijsmanLacunaryCesaro

/-! ### 4. Lacunary converse compatibility theorems -/

section ConverseLacunary

private lemma exists_lacunary_subset_witness {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) (hnot : ¬ IsLacunaryCompatibleModulus θ f) :
    ∃ (S : Set ℕ) (c : ℝ) (r : ℕ → ℕ),
      0 < c ∧ StrictMono r ∧
      HasLacunaryModulusDensity θ id S 0 ∧
      ∀ k : ℕ, c * (f (lacunaryStep θ (r k)) : ℝ) ≤
        (f ((S ∩ ↑(lacunaryBlock θ (r k))).ncard) : ℝ) := by
  classical
  obtain ⟨T₄, hT₄⟩ := Filter.eventually_atTop.mp (hθ.tendsto_step (Filter.eventually_ge_atTop 4))
  let ε₀ : ℕ → ℝ≥0 := fun k ↦ 1 / ((k + 2 : ℕ) : ℝ≥0)
  obtain ⟨c, hc_pos, r₀, hr₀_strict, hr₀_bound⟩ :=
    exists_strictMono_mul_le_of_not_isLacunaryCompatibleModulus hf hnot
      (ε := ε₀) fun k ↦ by dsimp only [ε₀]; positivity
  let r : ℕ → ℕ := fun k ↦ r₀ (k + T₄)
  let ε : ℕ → ℝ≥0 := fun k ↦ ε₀ (k + T₄)
  have hr_strict : StrictMono r := fun _ _ hab ↦ hr₀_strict (Nat.add_lt_add_right hab T₄)
  have hr_ge_T₄ : ∀ k : ℕ, T₄ ≤ r k := fun k ↦
    (Nat.le_add_left T₄ k).trans (hr₀_strict.id_le (k + T₄))
  have hr_bound : ∀ k : ℕ, c * (f (lacunaryStep θ (r k)) : ℝ) ≤
      (f ((lacunaryStep θ (r k) : ℝ≥0) * ε k) : ℝ) := fun k ↦ hr₀_bound (k + T₄)
  let nk : ℕ → ℕ := fun k ↦ ⌊(lacunaryStep θ (r k) : ℝ) * (ε k : ℝ)⌋₊ + 1
  have hnk_le_step : ∀ k : ℕ, nk k ≤ lacunaryStep θ (r k) := fun k ↦ by
    have hstep4 : (4 : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) := by
      exact_mod_cast hT₄ (r k) (hr_ge_T₄ k)
    have hε_half : (ε k : ℝ) ≤ 1 / 2 := by
      dsimp only [ε, ε₀]; rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
      exact one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.le_add_left 2 (k + T₄))
    have hfl_le : (⌊(lacunaryStep θ (r k) : ℝ) * (ε k : ℝ)⌋₊ : ℝ) ≤
        (lacunaryStep θ (r k) : ℝ) / 2 :=
      (Nat.floor_le (by positivity)).trans
        (by linarith [mul_le_mul_of_nonneg_left hε_half (Nat.cast_nonneg (lacunaryStep θ (r k)))])
    exact_mod_cast (show (⌊(lacunaryStep θ (r k) : ℝ) * (ε k : ℝ)⌋₊ : ℝ) + 1 ≤
      (lacunaryStep θ (r k) : ℝ) by linarith)
  let Ak : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (θ (r k + 1) - nk k) (θ (r k + 1))
  have hAk_sub : ∀ k : ℕ, Ak k ⊆ lacunaryBlock θ (r k) := fun k m hm ↦ by
    rw [Finset.mem_Ioc] at hm; rw [mem_lacunaryBlock]
    have hle := hnk_le_step k; have hmono := hθ.mono (Nat.le_succ (r k))
    simp only [lacunaryStep_apply] at hle; omega
  have hAk_card : ∀ k : ℕ, (Ak k).card = nk k := fun k ↦ by
    have hle := hnk_le_step k; have hmono := hθ.mono (Nat.le_succ (r k))
    simp only [lacunaryStep_apply] at hle; dsimp only [Ak]; rw [Nat.card_Ioc]; omega
  let S : Set ℕ := ⋃ k : ℕ, (Ak k : Set ℕ)
  have hinter_out : ∀ t : ℕ, (∀ k : ℕ, r k ≠ t) → S ∩ ↑(lacunaryBlock θ t) = ∅ := fun t hne ↦ by
    ext m
    simp only [S, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_and, forall_exists_index]
    exact fun k hmk hmt ↦
      Finset.disjoint_left.mp (disjoint_lacunaryBlock hθ.mono (hne k)) (hAk_sub k hmk) hmt
  have hinter_in : ∀ k : ℕ, S ∩ ↑(lacunaryBlock θ (r k)) = (Ak k : Set ℕ) := fun k ↦ by
    ext m; simp only [S, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨?_, fun hm ↦ ⟨⟨k, hm⟩, hAk_sub k hm⟩⟩
    rintro ⟨⟨j, hmj⟩, hmk⟩
    rcases eq_or_ne j k with rfl | hne
    · exact hmj
    · exact (Finset.disjoint_left.mp
        (disjoint_lacunaryBlock hθ.mono (hr_strict.injective.ne hne)) (hAk_sub j hmj) hmk).elim
  have hS_dens : HasLacunaryModulusDensity θ id S 0 := by
    rw [hasLacunaryModulusDensity_iff, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hη)
    obtain ⟨T_big, hT_big⟩ := Filter.eventually_atTop.mp
      (hθ.tendsto_step_coe (Filter.eventually_ge_atTop (2 / η + 1)))
    refine Filter.eventually_atTop.mpr ⟨max T_big (r (K₁ + 1)), fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hmem : ∃ k : ℕ, r k = t
    · obtain ⟨k, rfl⟩ := hmem
      have hk_gt : K₁ < k := by
        by_contra! hle
        have hr_le : r k ≤ r K₁ := hr_strict.monotone hle
        have hr_lt : r K₁ < r (K₁ + 1) := hr_strict (Nat.lt_succ_self K₁)
        have hmax : r (K₁ + 1) ≤ r k := (le_max_right _ _).trans ht
        omega
      rw [hinter_in k, Set.ncard_coe_finset, hAk_card k]
      simp only [id_eq, NNReal.coe_natCast]
      have hstep_pos : (0 : ℝ) < (lacunaryStep θ (r k) : ℝ) :=
        Nat.cast_pos.mpr (hθ.step_pos (r k))
      have hstep_big : 2 / η + 1 ≤ (lacunaryStep θ (r k) : ℝ) :=
        hT_big (r k) ((le_max_left _ _).trans ht)
      have hnk_upper : (nk k : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) * (ε k : ℝ) + 1 := by
        dsimp only [nk]; push_cast
        linarith [Nat.floor_le (show 0 ≤ (lacunaryStep θ (r k) : ℝ) * (ε k : ℝ) by positivity)]
      have hdiv_le : (nk k : ℝ) / (lacunaryStep θ (r k) : ℝ) ≤
          (ε k : ℝ) + 1 / (lacunaryStep θ (r k) : ℝ) := by
        calc (nk k : ℝ) / (lacunaryStep θ (r k) : ℝ)
            ≤ ((lacunaryStep θ (r k) : ℝ) * (ε k : ℝ) + 1) / (lacunaryStep θ (r k) : ℝ) :=
              div_le_div_of_nonneg_right hnk_upper hstep_pos.le
          _ = (ε k : ℝ) + 1 / (lacunaryStep θ (r k) : ℝ) := by
              rw [add_div, mul_div_cancel_left₀ _ hstep_pos.ne']
      have hε_lt : (ε k : ℝ) < η / 2 := by
        dsimp only [ε, ε₀]; rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        have hk_le : ((K₁ : ℝ) + 1) ≤ ((k + T₄ + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : K₁ + 1 ≤ k + T₄ + 2)
        exact (one_div_le_one_div_of_le (by positivity) hk_le).trans_lt hK₁
      have hinv_lt : 1 / (lacunaryStep θ (r k) : ℝ) < η / 2 := by
        rw [div_lt_div_iff₀ hstep_pos two_pos]
        linarith [(div_lt_iff₀ hη).mp (show 2 / η < (lacunaryStep θ (r k) : ℝ) by linarith)]
      linarith
    · push Not at hmem; rw [hinter_out t hmem]; simp [hη]
  refine ⟨S, c, r, hc_pos, hr_strict, hS_dens, fun k ↦ ?_⟩
  rw [hinter_in k, Set.ncard_coe_finset, hAk_card k]
  have hnk_ge : (lacunaryStep θ (r k) : ℝ≥0) * ε k ≤ (nk k : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast]
    dsimp only [nk]; push_cast; exact (Nat.lt_floor_add_one _).le
  exact (hr_bound k).trans (NNReal.coe_le_coe.mpr (hf.mono hnk_ge))

private lemma isWijsmanLacunaryCesaroConv_twoPointSetSeq_of_lacunary_density_zero
    {X : Type*} [MetricSpace X] (θ : ℕ → ℕ) (p q : X) {S : Set ℕ}
    (hS : HasLacunaryModulusDensity θ id S 0) :
    IsWijsmanLacunaryCesaroConv θ (twoPointSetSeq p q S)
      (TopologicalSpace.NonemptyCloseds.singleton p) := by
  classical
  intro x
  rw [isLacunaryCesaroConv_iff]
  have hd := hasLacunaryModulusDensity_iff.mp hS
  simp only [id_eq, NNReal.coe_natCast] at hd
  have hmul : Filter.Tendsto (fun t : ℕ ↦
      |dist x q - dist x p| * ((S ∩ ↑(lacunaryBlock θ t)).ncard : ℝ) / (lacunaryStep θ t : ℝ))
      Filter.atTop (𝓝 0) := by
    have h0 := hd.const_mul |dist x q - dist x p|
    simpa only [mul_zero, mul_div_assoc] using h0
  refine hmul.congr fun t ↦ ?_
  congr 1
  have hsum : ∑ k ∈ lacunaryBlock θ t,
      dist (Metric.infDist x (twoPointSetSeq p q S k : Set X))
        (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton p : Set X)) =
      ∑ k ∈ lacunaryBlock θ t, if k ∈ S then |dist x q - dist x p| else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.dist_eq, abs_infDist_twoPointSetSeq_sub]
  have hinter_eq : (S ∩ ↑(lacunaryBlock θ t)).ncard =
      ((lacunaryBlock θ t).filter (fun k ↦ k ∈ S)).card := by
    have hset : S ∩ ↑(lacunaryBlock θ t) =
        (((lacunaryBlock θ t).filter (fun k ↦ k ∈ S)) : Set ℕ) := by
      ext k; simp only [Set.mem_inter_iff, Finset.coe_filter, Finset.mem_coe,
        Set.mem_ofPred_eq]; tauto
    rw [hset, Set.ncard_coe_finset]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hinter_eq, mul_comm]

private lemma isWijsmanLacunaryStatConv_twoPointSetSeq_of_lacunary_density_zero
    {X : Type*} [MetricSpace X] (θ : ℕ → ℕ) (p q : X) {S : Set ℕ}
    (hS : HasLacunaryModulusDensity θ id S 0) :
    IsWijsmanLacunaryStatConv θ (twoPointSetSeq p q S)
      (TopologicalSpace.NonemptyCloseds.singleton p) :=
  (isWijsmanLacunaryCesaroConv_twoPointSetSeq_of_lacunary_density_zero
    θ p q hS).isWijsmanLacunaryStatConv

/-- **Converse Compatibility Theorem for `WS_θ = WS_θ^f`**: over any nontrivial metric space `X`
and lacunary sequence `θ`, if
`wijsmanLacunaryStatClass X θ = wijsmanLacunaryModulusStatClass X θ f` for a modulus function `f`,
then `f` is $\theta$-compatible. -/
theorem isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusStatClass_eq
    {X : Type*} [MetricSpace X] [Nontrivial X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (heq : wijsmanLacunaryStatClass X θ = wijsmanLacunaryModulusStatClass X θ f) :
    IsLacunaryCompatibleModulus θ f := by
  by_contra hnc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hr_pos : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨S, c, r, hc_pos, hr_strict, hS_dens, hf_bound⟩ :=
    exists_lacunary_subset_witness hθ hf hnc
  let B : ℕ → TopologicalSpace.NonemptyCloseds X := twoPointSetSeq p q S
  let P : TopologicalSpace.NonemptyCloseds X := TopologicalSpace.NonemptyCloseds.singleton p
  have hB_stat : IsWijsmanLacunaryStatConv θ B P :=
    isWijsmanLacunaryStatConv_twoPointSetSeq_of_lacunary_density_zero θ p q hS_dens
  obtain ⟨L, hBL_f⟩ := (heq ▸ ⟨P, hB_stat⟩ : B ∈ wijsmanLacunaryModulusStatClass X θ f)
  have hBP_f : IsWijsmanLacunaryModulusStatConv θ f B P :=
    ((hBL_f.isWijsmanLacunaryStatConv hf).unique hθ hB_stat) ▸ hBL_f
  have htend := (isWijsmanLacunaryModulusStatConv_iff_tendsto.mp hBP_f) p
    (dist p q / 2) (half_pos hr_pos)
  have hfilter_eq : ∀ t : ℕ,
      ((lacunaryBlock θ t).filter
        (fun k ↦ dist p q / 2 < |Metric.infDist p (B k : Set X) -
          Metric.infDist p (P : Set X)|)).card =
      (S ∩ ↑(lacunaryBlock θ t)).ncard := fun t ↦ by
    have hset : S ∩ ↑(lacunaryBlock θ t) =
        (((lacunaryBlock θ t).filter (fun k ↦ dist p q / 2 <
          |Metric.infDist p (B k : Set X) - Metric.infDist p (P : Set X)|)) : Set ℕ) := by
      ext k
      simp only [Set.mem_inter_iff, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
      rw [abs_infDist_twoPointSetSeq_sub_self]
      constructor
      · rintro ⟨hkS, hkB⟩
        exact ⟨hkB, by simp [hkS, half_lt_self hr_pos]⟩
      · rintro ⟨hkB, hlt⟩
        by_cases hkS : k ∈ S
        · exact ⟨hkS, hkB⟩
        · simp [hkS] at hlt; linarith
    rw [hset, Set.ncard_coe_finset]
  simp_rw [hfilter_eq] at htend
  obtain ⟨k, hk_all⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (htend.comp hr_strict.tendsto_atTop) c hc_pos)
  have hk := hk_all k le_rfl
  change dist ((f ((S ∩ ↑(lacunaryBlock θ (r k))).ncard) : ℝ) /
    (f (lacunaryStep θ (r k)) : ℝ)) 0 < c at hk
  have hft_pos : 0 < (f (lacunaryStep θ (r k)) : ℝ) :=
    hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hθ.step_pos (r k)))
  have hge_c : c ≤ (f ((S ∩ ↑(lacunaryBlock θ (r k))).ncard) : ℝ) /
      (f (lacunaryStep θ (r k)) : ℝ) := (le_div_iff₀ hft_pos).mpr (hf_bound k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  linarith

/-- Full $\theta$-compatibility characterization for `WS_θ = WS_θ^f` over any nontrivial metric
space `X`. -/
theorem wijsmanLacunaryModulusStatClass_eq_iff_isLacunaryCompatibleModulus
    {X : Type*} [MetricSpace X] [Nontrivial X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryStatClass X θ = wijsmanLacunaryModulusStatClass X θ f ↔
      IsLacunaryCompatibleModulus θ f :=
  ⟨isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusStatClass_eq hθ hf,
    fun hcomp ↦ hcomp.wijsmanLacunaryModulusStatClass_eq hθ⟩

/-- Specialization of `wijsmanLacunaryModulusStatClass_eq_iff_isLacunaryCompatibleModulus` to
$\mathbb{R}$. -/
theorem wijsmanLacunaryModulusStatClass_real_eq_iff {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryStatClass ℝ θ = wijsmanLacunaryModulusStatClass ℝ θ f ↔
      IsLacunaryCompatibleModulus θ f :=
  wijsmanLacunaryModulusStatClass_eq_iff_isLacunaryCompatibleModulus hθ hf

/-- Specialization of `wijsmanLacunaryModulusStatClass_eq_iff_isLacunaryCompatibleModulus` to
$\mathbb{C}$. -/
theorem wijsmanLacunaryModulusStatClass_complex_eq_iff {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryStatClass ℂ θ = wijsmanLacunaryModulusStatClass ℂ θ f ↔
      IsLacunaryCompatibleModulus θ f :=
  wijsmanLacunaryModulusStatClass_eq_iff_isLacunaryCompatibleModulus hθ hf

/-- **Converse Compatibility Theorem for `WN_θ = WN_θ^f`**: over any nontrivial metric space `X`
and lacunary sequence `θ`, if
`wijsmanLacunaryCesaroClass X θ = wijsmanLacunaryModulusCesaroClass X θ f` for a modulus function
`f`, then `f` is $\theta$-compatible. -/
theorem isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusCesaroClass_eq
    {X : Type*} [MetricSpace X] [Nontrivial X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (heq : wijsmanLacunaryCesaroClass X θ = wijsmanLacunaryModulusCesaroClass X θ f) :
    IsLacunaryCompatibleModulus θ f := by
  classical
  by_contra hnc
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hr_pos : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨S, c, r, hc_pos, hr_strict, hS_dens, hf_bound⟩ :=
    exists_lacunary_subset_witness hθ hf hnc
  let B : ℕ → TopologicalSpace.NonemptyCloseds X := twoPointSetSeq p q S
  let P : TopologicalSpace.NonemptyCloseds X := TopologicalSpace.NonemptyCloseds.singleton p
  have hB_ces : IsWijsmanLacunaryCesaroConv θ B P :=
    isWijsmanLacunaryCesaroConv_twoPointSetSeq_of_lacunary_density_zero θ p q hS_dens
  obtain ⟨L, hBL_f⟩ := (heq ▸ ⟨P, hB_ces⟩ : B ∈ wijsmanLacunaryModulusCesaroClass X θ f)
  have hBP_f : IsWijsmanLacunaryModulusCesaroConv θ f B P :=
    ((hBL_f.isWijsmanLacunaryCesaroConv hf).unique hθ hB_ces) ▸ hBL_f
  have htend := isLacunaryModulusCesaroConv_iff.mp
    (isWijsmanLacunaryModulusCesaroConv_iff.mp hBP_f p)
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
    (Metric.tendsto_nhds.mp (htend.comp hr_strict.tendsto_atTop)
      (c / (M : ℝ)) (div_pos hc_pos hM_pos))
  have hk := hk_all k le_rfl
  have hft_pos : 0 < (f (lacunaryStep θ (r k)) : ℝ) :=
    hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hθ.step_pos (r k)))
  have hsum_eq : ∑ j ∈ lacunaryBlock θ (r k),
      Real.toNNReal (dist (Metric.infDist p (B j : Set X)) (Metric.infDist p (P : Set X))) =
      ((S ∩ ↑(lacunaryBlock θ (r k))).ncard : ℝ≥0) * Real.toNNReal (dist p q) := by
    have hcongr : ∑ j ∈ lacunaryBlock θ (r k),
        Real.toNNReal (dist (Metric.infDist p (B j : Set X)) (Metric.infDist p (P : Set X))) =
        ∑ j ∈ lacunaryBlock θ (r k), if j ∈ S then Real.toNNReal (dist p q) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.dist_eq, abs_infDist_twoPointSetSeq_sub_self]
      split_ifs <;> simp
    have hinter_eq : (S ∩ ↑(lacunaryBlock θ (r k))).ncard =
        ((lacunaryBlock θ (r k)).filter (fun j ↦ j ∈ S)).card := by
      have hset : S ∩ ↑(lacunaryBlock θ (r k)) =
          (((lacunaryBlock θ (r k)).filter (fun j ↦ j ∈ S)) : Set ℕ) := by
        ext j; simp only [Set.mem_inter_iff, Finset.coe_filter, Finset.mem_coe,
          Set.mem_ofPred_eq]; tauto
      rw [hset, Set.ncard_coe_finset]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hinter_eq]
  have hf_sum_ge : c * (f (lacunaryStep θ (r k)) : ℝ) ≤
      (M : ℝ) * (f (∑ j ∈ lacunaryBlock θ (r k),
        Real.toNNReal (dist (Metric.infDist p (B j : Set X))
          (Metric.infDist p (P : Set X)))) : ℝ) := by
    rw [hsum_eq]
    set nk : ℝ≥0 := ((S ∩ ↑(lacunaryBlock θ (r k))).ncard : ℝ≥0)
    have hnk_le : nk ≤ (M : ℝ≥0) * (nk * Real.toNNReal (dist p q)) := by
      calc nk = 1 * nk := (one_mul nk).symm
        _ ≤ ((M : ℝ≥0) * Real.toNNReal (dist p q)) * nk :=
            mul_le_mul_of_nonneg_right h1_le_Mr zero_le
        _ = (M : ℝ≥0) * (nk * Real.toNNReal (dist p q)) := by ring
    exact (hf_bound k).trans
      (by exact_mod_cast (hf.mono hnk_le).trans (hf.natCast_mul_le M _))
  have hge_div : c / (M : ℝ) ≤
      (f (∑ j ∈ lacunaryBlock θ (r k),
        Real.toNNReal (dist (Metric.infDist p (B j : Set X))
          (Metric.infDist p (P : Set X)))) : ℝ) / (f (lacunaryStep θ (r k)) : ℝ) := by
    rw [div_le_div_iff₀ hM_pos hft_pos]; linarith
  change dist ((f (∑ j ∈ lacunaryBlock θ (r k),
    Real.toNNReal (dist (Metric.infDist p (B j : Set X)) (Metric.infDist p (P : Set X)))) : ℝ) /
    (f (lacunaryStep θ (r k)) : ℝ)) 0 < c / (M : ℝ) at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  linarith

/-- Full $\theta$-compatibility characterization for `WN_θ = WN_θ^f` over any nontrivial metric
space `X`. -/
theorem wijsmanLacunaryModulusCesaroClass_eq_iff_isLacunaryCompatibleModulus
    {X : Type*} [MetricSpace X] [Nontrivial X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryCesaroClass X θ = wijsmanLacunaryModulusCesaroClass X θ f ↔
      IsLacunaryCompatibleModulus θ f :=
  ⟨isLacunaryCompatibleModulus_of_wijsmanLacunaryModulusCesaroClass_eq hθ hf,
    fun hcomp ↦ hcomp.wijsmanLacunaryModulusCesaroClass_eq hθ⟩

/-- Specialization of `wijsmanLacunaryModulusCesaroClass_eq_iff_isLacunaryCompatibleModulus` to
$\mathbb{R}$. -/
theorem wijsmanLacunaryModulusCesaroClass_real_eq_iff {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryCesaroClass ℝ θ = wijsmanLacunaryModulusCesaroClass ℝ θ f ↔
      IsLacunaryCompatibleModulus θ f :=
  wijsmanLacunaryModulusCesaroClass_eq_iff_isLacunaryCompatibleModulus hθ hf

/-- Specialization of `wijsmanLacunaryModulusCesaroClass_eq_iff_isLacunaryCompatibleModulus` to
$\mathbb{C}$. -/
theorem wijsmanLacunaryModulusCesaroClass_complex_eq_iff {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryCesaroClass ℂ θ = wijsmanLacunaryModulusCesaroClass ℂ θ f ↔
      IsLacunaryCompatibleModulus θ f :=
  wijsmanLacunaryModulusCesaroClass_eq_iff_isLacunaryCompatibleModulus hθ hf

end ConverseLacunary

/-! ### 5. Wijsman $\theta$-lacunary uniform integrability (`WI_θ`, `WI_θ^norm`) -/

section WijsmanLacunaryUI

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Unnormalized Wijsman $\theta$-lacunary uniform integrability (`WI_θ`): for every `x : X`,
`n ↦ d(x, A_n)` is unnormalized $\theta$-lacunary uniformly integrable. -/
def IsWijsmanLacunaryUI (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ Metric.infDist x (A n : Set X))

/-- Definitional unfolding of `IsWijsmanLacunaryUI`. -/
theorem isWijsmanLacunaryUI_def (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanLacunaryUI θ A =
      ∀ x : X, IsLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) :=
  rfl

/-- Pointwise characterization of `IsWijsmanLacunaryUI`. -/
@[simp, grind =]
theorem isWijsmanLacunaryUI_iff {θ : ℕ → ℕ} {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanLacunaryUI θ A ↔
      ∀ x : X, IsLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) :=
  Iff.rfl

end PseudoMetric

/-- The class `WI_θ` of unnormalized Wijsman $\theta$-lacunary uniformly integrable sequences in
$\mathrm{CL}(X)$. -/
def wijsmanLacunaryUIClass (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | IsWijsmanLacunaryUI θ A}

/-- Definitional unfolding of `wijsmanLacunaryUIClass`. -/
theorem wijsmanLacunaryUIClass_def (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    wijsmanLacunaryUIClass X θ = {A | IsWijsmanLacunaryUI θ A} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanLacunaryUIClass`. -/
@[simp, grind =]
theorem mem_wijsmanLacunaryUIClass_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanLacunaryUIClass X θ ↔ IsWijsmanLacunaryUI θ A := Iff.rfl

/-- Block-length-normalized ($1 / h_t$) Wijsman $\theta$-lacunary uniform integrability
(`WI_θ^norm`): for every `x : X`, `n ↦ d(x, A_n)` is block-length-normalized $\theta$-lacunary
uniformly integrable. -/
def IsWijsmanNormLacunaryUI (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X) : Prop :=
  ∀ x : X, IsNormLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ Metric.infDist x (A n : Set X))

/-- Definitional unfolding of `IsWijsmanNormLacunaryUI`. -/
theorem isWijsmanNormLacunaryUI_def (θ : ℕ → ℕ) (A : ℕ → TopologicalSpace.NonemptyCloseds X) :
    IsWijsmanNormLacunaryUI θ A =
      ∀ x : X,
        IsNormLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) :=
  rfl

/-- Pointwise characterization of `IsWijsmanNormLacunaryUI`. -/
@[simp, grind =]
theorem isWijsmanNormLacunaryUI_iff {θ : ℕ → ℕ} {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    IsWijsmanNormLacunaryUI θ A ↔
      ∀ x : X,
        IsNormLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ Metric.infDist x (A n : Set X)) :=
  Iff.rfl

end PseudoMetric

/-- The class `WI_θ^norm` of block-length-normalized Wijsman $\theta$-lacunary uniformly
integrable sequences in $\mathrm{CL}(X)$. -/
def wijsmanNormLacunaryUIClass (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    Set (ℕ → TopologicalSpace.NonemptyCloseds X) :=
  {A | IsWijsmanNormLacunaryUI θ A}

/-- Definitional unfolding of `wijsmanNormLacunaryUIClass`. -/
theorem wijsmanNormLacunaryUIClass_def (X : Type*) [PseudoMetricSpace X] (θ : ℕ → ℕ) :
    wijsmanNormLacunaryUIClass X θ = {A | IsWijsmanNormLacunaryUI θ A} := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Membership characterization for `wijsmanNormLacunaryUIClass`. -/
@[simp, grind =]
theorem mem_wijsmanNormLacunaryUIClass_iff {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} :
    A ∈ wijsmanNormLacunaryUIClass X θ ↔ IsWijsmanNormLacunaryUI θ A := Iff.rfl

/-- For every lacunary sequence `θ`, `IsWijsmanLacunaryUI θ A` implies
`IsWijsmanNormLacunaryUI θ A`. -/
theorem IsWijsmanLacunaryUI.isWijsmanNormLacunaryUI {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanLacunaryUI θ A) :
    IsWijsmanNormLacunaryUI θ A :=
  fun x ↦ (h x).isNormLacunaryUniformlyIntegrable hθ

/-- Every Wijsman bounded sequence is unnormalized Wijsman $\theta$-lacunary uniformly integrable
(`IsWijsmanLacunaryUI`). -/
theorem IsWijsmanBounded.isWijsmanLacunaryUI {θ : ℕ → ℕ}
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanBounded A) :
    IsWijsmanLacunaryUI θ A := by
  intro x
  rw [isLacunaryUniformlyIntegrable_iff_forall_pos]
  obtain ⟨M₀, hM₀⟩ := isWijsmanBounded_iff_forall_nat.mp h x
  intro ε hε
  refine ⟨M₀ + 1, fun M hM t ↦ ?_⟩
  have hempty : (lacunaryBlock θ t).filter
      (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
      rw [Real.norm_of_nonneg Metric.infDist_nonneg]
      linarith [hM₀ k]
  rw [hempty, Finset.sum_empty]; exact hε.le

/-- Every constant sequence is in `WI_θ`. -/
theorem isWijsmanLacunaryUI_const (θ : ℕ → ℕ)
    (L : TopologicalSpace.NonemptyCloseds X) : IsWijsmanLacunaryUI θ (fun _ ↦ L) :=
  (isWijsmanBounded_const L).isWijsmanLacunaryUI

/-- Every Wijsman $\theta$-lacunary $f$-strong Cesàro convergent sequence along a lacunary sequence
`θ` is block-length-normalized Wijsman $\theta$-lacunary uniformly integrable (`WI_θ^norm`). -/
theorem IsWijsmanLacunaryModulusCesaroConv.isWijsmanNormLacunaryUI {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (h : IsWijsmanLacunaryModulusCesaroConv θ f A L) : IsWijsmanNormLacunaryUI θ A :=
  fun x ↦ ((h.isWijsmanLacunaryCesaroConv hf) x).isNormLacunaryUniformlyIntegrable hθ

/-- `WN_θ^f ⊆ WS_θ^f ∩ WI_θ^norm` for any modulus function `f` and lacunary sequence `θ`. -/
theorem wijsmanLacunaryModulusCesaroClass_subset_inter_normUI {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    wijsmanLacunaryModulusCesaroClass X θ f ⊆
      wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanNormLacunaryUIClass X θ :=
  fun _ ⟨L, hL⟩ ↦ ⟨⟨L, hL.isWijsmanLacunaryModulusStatConv hf⟩, hL.isWijsmanNormLacunaryUI hθ hf⟩

/-- When `f` is $\theta$-compatible along a lacunary sequence `θ`, Wijsman $\theta$-lacunary
$f$-statistical convergence together with `IsWijsmanNormLacunaryUI` implies Wijsman
$\theta$-lacunary $f$-strong Cesàro convergence. -/
theorem IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_normUI
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (hstat : IsWijsmanLacunaryModulusStatConv θ f A L) (hui : IsWijsmanNormLacunaryUI θ A) :
    IsWijsmanLacunaryModulusCesaroConv θ f A L :=
  fun x ↦ IsLacunaryCompatibleModulus.isLacunaryModulusCesaroConv_of_statConv_of_normUI
    hθ hf (hstat x) (hui x)

/-- **Lacunary Tauberian Theorem (`WS_θ^f ∩ WI_θ ⊆ WN_θ^f`)**: when `f` is $\theta$-compatible
along a lacunary sequence `θ`, Wijsman $\theta$-lacunary $f$-statistical convergence together with
`IsWijsmanLacunaryUI` implies Wijsman $\theta$-lacunary $f$-strong Cesàro convergence. -/
theorem IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_ui
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} {L : TopologicalSpace.NonemptyCloseds X}
    (hstat : IsWijsmanLacunaryModulusStatConv θ f A L) (hui : IsWijsmanLacunaryUI θ A) :
    IsWijsmanLacunaryModulusCesaroConv θ f A L :=
  IsLacunaryCompatibleModulus.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_normUI
    hθ hf hstat (hui.isWijsmanNormLacunaryUI hθ)

/-- Set-class inclusion `WS_θ^f ∩ WI_θ^norm ⊆ WN_θ^f` for $\theta$-compatible `f`. -/
theorem wijsmanLacunaryModulusStatClass_inter_normUI_subset_cesaro {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) :
    wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanNormLacunaryUIClass X θ ⊆
      wijsmanLacunaryModulusCesaroClass X θ f :=
  fun _ ⟨⟨L, hstat⟩, hui⟩ ↦
    ⟨L, hf.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_normUI hθ hstat hui⟩

/-- Set-class identity `WN_θ^f = WS_θ^f ∩ WI_θ^norm` for $\theta$-compatible `f`. -/
theorem IsLacunaryCompatibleModulus.wijsmanLacunaryModulusCesaroClass_eq_inter_normUI
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) :
    wijsmanLacunaryModulusCesaroClass X θ f =
      wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanNormLacunaryUIClass X θ :=
  Set.Subset.antisymm
    (wijsmanLacunaryModulusCesaroClass_subset_inter_normUI hθ hf.isModulusFunction)
    (wijsmanLacunaryModulusStatClass_inter_normUI_subset_cesaro hθ hf)

/-- Set-class inclusion `WS_θ^f ∩ WI_θ ⊆ WN_θ^f` for $\theta$-compatible `f`. -/
theorem wijsmanLacunaryModulusStatClass_inter_ui_subset_cesaro {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) :
    wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanLacunaryUIClass X θ ⊆
      wijsmanLacunaryModulusCesaroClass X θ f :=
  fun _ ⟨⟨L, hstat⟩, hui⟩ ↦
    ⟨L, hf.isWijsmanLacunaryModulusCesaroConv_of_statConv_of_ui hθ hstat hui⟩

end PseudoMetric

section ConverseLacunaryUI

/-- **Lacunary Converse Tauberian Theorem for `WS_θ^f ∩ WI_θ ⊆ WN_θ^f`**: over any metric space
`X` admitting an accumulation point `x₀` (`AccPt x₀ (Filter.principal Set.univ)`), if `θ` is a
lacunary sequence and `f` is a modulus function satisfying
`wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanLacunaryUIClass X θ ⊆
wijsmanLacunaryModulusCesaroClass X θ f`, then `f` is $\theta$-compatible. -/
theorem isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro
    {X : Type*} [MetricSpace X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    (hacc : ∃ x₀ : X, AccPt x₀ (Filter.principal Set.univ))
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hsub : wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanLacunaryUIClass X θ ⊆
      wijsmanLacunaryModulusCesaroClass X θ f) :
    IsLacunaryCompatibleModulus θ f := by
  classical
  by_contra hnc
  obtain ⟨x₀, hx₀⟩ := hacc
  obtain ⟨y, hy_pos, hy_anti, hy_lim⟩ := exists_seq_dist_pos_strictAnti_tendsto_zero hx₀
  have hy_tend : Filter.Tendsto y Filter.atTop (𝓝 x₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hy_lim)
  obtain ⟨c, hc_pos, r, hr_strict, hr_bound⟩ :=
    exists_strictMono_mul_le_of_not_isLacunaryCompatibleModulus hf hnc
      (ε := fun k ↦ Real.toNNReal (dist x₀ (y k)))
      fun k ↦ Real.toNNReal_pos.mpr (hy_pos k)
  let B : ℕ → Set ℕ := fun k ↦ (lacunaryBlock θ (r k) : Set ℕ)
  have hB_fin : ∀ k : ℕ, (B k).Finite := fun k ↦ (lacunaryBlock θ (r k)).finite_toSet
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    change Disjoint (lacunaryBlock θ (r i) : Set ℕ) (lacunaryBlock θ (r j) : Set ℕ)
    exact Finset.disjoint_coe.mpr (disjoint_lacunaryBlock hθ.mono (hr_strict.injective.ne hij))
  let A : ℕ → TopologicalSpace.NonemptyCloseds X := blockSingletonSeq x₀ y B
  let P : TopologicalSpace.NonemptyCloseds X := TopologicalSpace.NonemptyCloseds.singleton x₀
  have hA_conv : IsWijsmanConv A P := isWijsmanConv_blockSingletonSeq_of_tendsto hB_fin hy_tend
  have hA_stat_f : IsWijsmanLacunaryModulusStatConv θ f A P :=
    hA_conv.isWijsmanLacunaryModulusStatConv hθ hf
  have hA_ui : IsWijsmanLacunaryUI θ A := hA_conv.isWijsmanBounded.isWijsmanLacunaryUI
  have hA_ces : A ∈ wijsmanLacunaryModulusCesaroClass X θ f :=
    hsub ⟨⟨P, hA_stat_f⟩, hA_ui⟩
  obtain ⟨L, hAL_f⟩ := hA_ces
  have hLP : L = P := (hAL_f.isWijsmanLacunaryStatConv hf).unique hθ
    (hA_stat_f.isWijsmanLacunaryStatConv hf)
  have hAP_f : IsWijsmanLacunaryModulusCesaroConv θ f A P := hLP ▸ hAL_f
  have htend := isLacunaryModulusCesaroConv_iff.mp
    (isWijsmanLacunaryModulusCesaroConv_iff.mp hAP_f x₀)
  obtain ⟨k, hk_all⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (htend.comp hr_strict.tendsto_atTop) c hc_pos)
  have hk := hk_all k le_rfl
  change dist ((f (∑ n ∈ lacunaryBlock θ (r k),
    Real.toNNReal (dist (Metric.infDist x₀ (A n : Set X)) (Metric.infDist x₀ (P : Set X)))) : ℝ) /
    (f (lacunaryStep θ (r k)) : ℝ)) 0 < c at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have hsum_eq : ∑ n ∈ lacunaryBlock θ (r k),
      Real.toNNReal (dist (Metric.infDist x₀ (A n : Set X)) (Metric.infDist x₀ (P : Set X))) =
      (lacunaryStep θ (r k) : ℝ≥0) * Real.toNNReal (dist x₀ (y k)) := by
    have hcongr : ∀ n ∈ lacunaryBlock θ (r k),
        Real.toNNReal (dist (Metric.infDist x₀ (A n : Set X)) (Metric.infDist x₀ (P : Set X))) =
        Real.toNNReal (dist x₀ (y k)) := fun n hn ↦ by
      rw [Real.dist_eq,
        abs_infDist_blockSingletonSeq_sub_self_of_mem hB_disj (by simpa [B] using hn)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_lacunaryBlock θ, nsmul_eq_mul]
  rw [hsum_eq] at hk
  have hft_pos : 0 < (f (lacunaryStep θ (r k)) : ℝ) :=
    hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hθ.step_pos (r k)))
  linarith [(le_div_iff₀ hft_pos).mpr (hr_bound k)]

/-- Corollary for `WI_θ^norm`: if `WS_θ^f ∩ WI_θ^norm ⊆ WN_θ^f` on a metric space admitting an
accumulation point, then `f` is $\theta$-compatible. -/
theorem isLacunaryCompatibleModulus_of_stat_inter_normUI_subset_cesaro
    {X : Type*} [MetricSpace X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    (hacc : ∃ x₀ : X, AccPt x₀ (Filter.principal Set.univ))
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hsub : wijsmanLacunaryModulusStatClass X θ f ∩ wijsmanNormLacunaryUIClass X θ ⊆
      wijsmanLacunaryModulusCesaroClass X θ f) :
    IsLacunaryCompatibleModulus θ f :=
  isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro hθ hacc hf fun _ ⟨h1, h2⟩ ↦
    hsub ⟨h1, h2.isWijsmanNormLacunaryUI hθ⟩

/-- Unconditional specialization of `isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro` to
$\mathbb{R}$. -/
theorem isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro_real
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hsub : wijsmanLacunaryModulusStatClass ℝ θ f ∩ wijsmanLacunaryUIClass ℝ θ ⊆
      wijsmanLacunaryModulusCesaroClass ℝ θ f) :
    IsLacunaryCompatibleModulus θ f :=
  isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro hθ ⟨0, accPt_zero_real⟩ hf hsub

/-- Unconditional specialization of `isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro` to
$\mathbb{C}$. -/
theorem isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro_complex
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hsub : wijsmanLacunaryModulusStatClass ℂ θ f ∩ wijsmanLacunaryUIClass ℂ θ ⊆
      wijsmanLacunaryModulusCesaroClass ℂ θ f) :
    IsLacunaryCompatibleModulus θ f :=
  isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro hθ ⟨0, accPt_zero_complex⟩ hf hsub

end ConverseLacunaryUI

end WijsmanLacunaryUI

/-! ### 6. Errata witness: `WI` does not imply literal unnormalized `WI_θ` -/

section LacunaryUIErrataWitness

/-- Concrete witness sequence in $\mathrm{CL}(\mathbb{R})$ for `powTwoLacunary`
($\theta_0 = 0$, $\theta_t = 2^t$ for $t \ge 1$): places $\{2^m\}$ at $k = \theta_{2m + 1} =
2^{2m+1} = 2 \cdot 4^m$ ($m \ge 1$) and $\{0\}$ elsewhere. This sequence belongs to `WI`
(`IsWijsmanUniformlyIntegrable`) since its prefix Cesàro mean tends to $0$, yet fails literal
unnormalized `WI_θ` (`IsWijsmanLacunaryUI powTwoLacunary`), since the single spike on block
$I_{2m}$ contributes $2^m \to \infty$ to the unnormalized block sum. -/
noncomputable def lacunarySpikeSetSeq (n : ℕ) : TopologicalSpace.NonemptyCloseds ℝ := by
  classical
  exact if ∃ m : ℕ, 1 ≤ m ∧ n = powTwoLacunary (2 * m + 1) then
    TopologicalSpace.NonemptyCloseds.singleton (Real.sqrt ((n / 2 : ℕ) : ℝ))
  else
    TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)

/-- Definitional unfolding of `lacunarySpikeSetSeq`. -/
theorem lacunarySpikeSetSeq_def (n : ℕ) :
    lacunarySpikeSetSeq n =
      @ite _ (∃ m : ℕ, 1 ≤ m ∧ n = powTwoLacunary (2 * m + 1)) (Classical.propDecidable _)
        (TopologicalSpace.NonemptyCloseds.singleton (Real.sqrt ((n / 2 : ℕ) : ℝ)))
        (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) := by
  classical rfl

/-- Value of `lacunarySpikeSetSeq` at `powTwoLacunary (2 * m + 1)` for `1 ≤ m`. -/
theorem lacunarySpikeSetSeq_powTwo {m : ℕ} (hm : 1 ≤ m) :
    lacunarySpikeSetSeq (powTwoLacunary (2 * m + 1)) =
      TopologicalSpace.NonemptyCloseds.singleton ((2 : ℝ) ^ m) := by
  classical
  rw [lacunarySpikeSetSeq_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, hm, rfl⟩ h]
  congr 1
  have hval : powTwoLacunary (2 * m + 1) / 2 = 4 ^ m := by
    rw [powTwoLacunary_succ]
    have hpow_eq : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ', show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    omega
  have h4 : ((powTwoLacunary (2 * m + 1) / 2 : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    rw [hval]
    push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [h4, Real.sqrt_sq (by positivity)]

/-- Value of `lacunarySpikeSetSeq` away from `powTwoLacunary (2 * m + 1)` (`1 ≤ m`). -/
theorem lacunarySpikeSetSeq_of_not_mem {n : ℕ}
    (hn : ¬ ∃ m : ℕ, 1 ≤ m ∧ n = powTwoLacunary (2 * m + 1)) :
    lacunarySpikeSetSeq n = TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) := by
  classical
  rw [lacunarySpikeSetSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

private lemma dist_lacunarySpikeSetSeq_le_zero (x : ℝ) (k : ℕ) :
    dist (Metric.infDist x (lacunarySpikeSetSeq k : Set ℝ))
      (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) ≤
    dist (Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ))
      (Metric.infDist (0 : ℝ) (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) := by
  classical
  by_cases hk : ∃ m : ℕ, 1 ≤ m ∧ k = powTwoLacunary (2 * m + 1)
  · obtain ⟨m, hm1, rfl⟩ := hk
    rw [lacunarySpikeSetSeq_powTwo hm1]
    simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton,
      dist_self, Real.dist_eq, sub_zero]
    have htri : |dist x ((2 : ℝ) ^ m) - dist x 0| ≤ dist 0 ((2 : ℝ) ^ m) := by
      rw [dist_comm x ((2 : ℝ) ^ m), dist_comm x 0, dist_comm 0 ((2 : ℝ) ^ m)]
      exact abs_dist_sub_le ((2 : ℝ) ^ m) 0 x
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)] using htri
  · rw [lacunarySpikeSetSeq_of_not_mem hk, dist_self]
    exact dist_nonneg

private lemma isStrongCesaroConv_lacunarySpikeSetSeq_zero :
    IsStrongCesaroConv
      (fun n : ℕ ↦ Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq n : Set ℝ))
      (Metric.infDist (0 : ℝ) (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) := by
  classical
  rw [isStrongCesaroConv_iff, Metric.tendsto_nhds]
  intro ε hε
  let N : ℕ := ⌈(2 / ε) ^ 2⌉₊ + 1
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hN_gt : (2 / ε) ^ 2 < (n : ℝ) := by
    have hN_coe : (N : ℝ) = (⌈(2 / ε) ^ 2⌉₊ : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    linarith [Nat.le_ceil ((2 / ε) ^ 2), show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  have hn_pos : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
  have hsqrt_gt : 2 / ε < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) hN_gt
  have hex_K : ∃ K : ℕ, n < 4 ^ (K + 1) := by
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
    have h3 : 4 ^ n ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega
  let K : ℕ := Nat.find hex_K
  have hK_lt : n < 4 ^ (K + 1) := Nat.find_spec hex_K
  have hK_le : 4 ^ K ≤ n := by
    by_cases hK0 : K = 0
    · simpa [hK0] using hn_pos
    · have hmin : ¬ n < 4 ^ ((K - 1) + 1) :=
        Nat.find_min hex_K (Nat.sub_lt (Nat.pos_of_ne_zero hK0) zero_lt_one)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hK0)] at hmin
      exact not_lt.mp hmin
  let S : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun k ↦ ∃ m : ℕ, 1 ≤ m ∧ k = powTwoLacunary (2 * m + 1))
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
      dist (Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ))
        (Metric.infDist (0 : ℝ)
          (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) =
      ∑ k ∈ S, Real.sqrt ((k / 2 : ℕ) : ℝ) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 n,
        dist (Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ))
          (Metric.infDist (0 : ℝ)
            (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) =
        ∑ k ∈ Finset.Icc 1 n,
          if ∃ m : ℕ, 1 ≤ m ∧ k = powTwoLacunary (2 * m + 1) then
            Real.sqrt ((k / 2 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [lacunarySpikeSetSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        simp [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [lacunarySpikeSetSeq_of_not_mem hk]; simp
    rw [hcongr, ← Finset.sum_filter]
  have hS_sub : S ⊆ (Finset.Icc 1 K).image (fun m : ℕ ↦ powTwoLacunary (2 * m + 1)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨_, hkn⟩, m, hm1, rfl⟩ := hk
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, ?_⟩, rfl⟩
    by_contra! hKm
    have h4_le : 4 ^ (K + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hKm
    have hpow_val : powTwoLacunary (2 * m + 1) = 2 * 4 ^ m := by
      rw [powTwoLacunary_succ, pow_succ', show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    omega
  have hsum_le_geom : ∑ k ∈ S, Real.sqrt ((k / 2 : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 K, (2 : ℝ) ^ m :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ Real.sqrt_nonneg _).trans_eq <| by
      rw [Finset.sum_image fun a _ b _ hab ↦ by
        have hinj := (isLacunarySeq_powTwoLacunary).strictMono.injective hab
        omega]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hval : powTwoLacunary (2 * m + 1) / 2 = 4 ^ m := by
        rw [powTwoLacunary_succ]
        have hpow_eq : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
          rw [pow_succ', show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
        omega
      rw [hval]
      have h4 : ((4 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
        push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4, Real.sqrt_sq (by positivity)]
  have hgeom : ∑ m ∈ Finset.Icc 1 K, (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ K := by
    have hsub_range : Finset.Icc 1 K ⊆ Finset.range (K + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    have hsum_range : ∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (K + 1) - 1 := by
      have h := geom_sum_mul (2 : ℝ) (K + 1); norm_num at h; linarith
    calc ∑ m ∈ Finset.Icc 1 K, (2 : ℝ) ^ m
        ≤ ∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
      _ = (2 : ℝ) ^ (K + 1) - 1 := hsum_range
      _ ≤ 2 * (2 : ℝ) ^ K := by rw [pow_succ']; linarith
  have h2K_le : (2 : ℝ) ^ K ≤ Real.sqrt (n : ℝ) := by
    have h4K : ((4 ^ K : ℕ) : ℝ) = ((2 : ℝ) ^ K) ^ 2 := by
      push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ K), ← h4K]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK_le)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hdiv_le :
      (∑ k ∈ Finset.Icc 1 n,
        dist (Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ))
          (Metric.infDist (0 : ℝ)
            (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ))) / (n : ℝ) ≤
        2 / Real.sqrt (n : ℝ) := by
    rw [hsum_eq]
    have hnum_le : ∑ k ∈ S, Real.sqrt ((k / 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
      hsum_le_geom.trans (hgeom.trans (by linarith))
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    calc (∑ k ∈ S, Real.sqrt ((k / 2 : ℕ) : ℝ)) / (n : ℝ)
        ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hnum_le hn_pos_r.le
      _ = 2 / Real.sqrt (n : ℝ) := by
          rw [div_eq_div_iff hn_pos_r.ne' hsqrt_pos.ne']
          linarith [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have h2_div_lt : 2 / Real.sqrt (n : ℝ) < ε := (div_lt_iff₀ hsqrt_pos).mpr <| by
    have h := (div_lt_iff₀ hε).mp hsqrt_gt; linarith [mul_comm (Real.sqrt (n : ℝ)) ε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (Nat.cast_nonneg n))]
  exact hdiv_le.trans_lt h2_div_lt

/-- `lacunarySpikeSetSeq` is Wijsman uniformly integrable (`WI`) in $\mathrm{CL}(\mathbb{R})$. -/
theorem isWijsmanUniformlyIntegrable_lacunarySpikeSetSeq :
    IsWijsmanUniformlyIntegrable lacunarySpikeSetSeq :=
  isWijsmanUniformlyIntegrable_of_exists
    isStrongCesaroConv_lacunarySpikeSetSeq_zero.isUniformlyIntegrable

/-- `lacunarySpikeSetSeq` fails literal unnormalized `IsWijsmanLacunaryUI powTwoLacunary` (`WI_θ`)
because block $I_{2m}$ contains $k = \theta_{2m + 1}$ with distance $2^m \to \infty$ from $0$. -/
theorem not_isWijsmanLacunaryUI_lacunarySpikeSetSeq :
    ¬ IsWijsmanLacunaryUI powTwoLacunary lacunarySpikeSetSeq := by
  intro hui
  have hui0 := isLacunaryUniformlyIntegrable_iff_forall_pos.mp (hui 0) 1 one_pos
  obtain ⟨M₀, hM₀⟩ := hui0
  let M : ℝ := max M₀ 1
  let m : ℕ := ⌈M⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt_M : M < (2 : ℝ) ^ m := by
    have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have hm_coe : (m : ℝ) = (⌈M⌉₊ : ℝ) + 1 := by dsimp [m]; push_cast; rfl
    have hnat : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hmem : powTwoLacunary (2 * m + 1) ∈ lacunaryBlock powTwoLacunary (2 * m) := by
    rw [mem_lacunaryBlock]
    have hlt := isLacunarySeq_powTwoLacunary.strictMono (Nat.lt_succ_self (2 * m))
    exact ⟨hlt, le_rfl⟩
  have hnorm_ge : M ≤ ‖Metric.infDist (0 : ℝ)
      (lacunarySpikeSetSeq (powTwoLacunary (2 * m + 1)) : Set ℝ)‖ := by
    rw [lacunarySpikeSetSeq_powTwo hm1, TopologicalSpace.NonemptyCloseds.coe_singleton,
      Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg,
      Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity)]
    exact hm_gt_M.le
  have hle1 := hM₀ M (le_max_left M₀ 1) (2 * m)
  have hsingle : ‖Metric.infDist (0 : ℝ)
      (lacunarySpikeSetSeq (powTwoLacunary (2 * m + 1)) : Set ℝ)‖ ≤
      ∑ k ∈ (lacunaryBlock powTwoLacunary (2 * m)).filter
        (fun k ↦ M ≤ ‖Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ)‖),
        ‖Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ)‖ :=
    Finset.single_le_sum (f := fun k : ℕ ↦
        ‖Metric.infDist (0 : ℝ) (lacunarySpikeSetSeq k : Set ℝ)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_filter.mpr ⟨hmem, hnorm_ge⟩)
  have hnorm_gt_1 : 1 < ‖Metric.infDist (0 : ℝ)
      (lacunarySpikeSetSeq (powTwoLacunary (2 * m + 1)) : Set ℝ)‖ := by
    have hM1 : (1 : ℝ) ≤ M := le_max_right M₀ 1
    rw [lacunarySpikeSetSeq_powTwo hm1, TopologicalSpace.NonemptyCloseds.coe_singleton,
      Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg,
      Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity)]
    linarith
  linarith

/-- **Errata Counterexample (`WI ⊈ WI_θ`)**: `lacunarySpikeSetSeq` lies in `wijsmanUIClass ℝ`
(`WI`) while lying outside `wijsmanLacunaryUIClass ℝ powTwoLacunary` (`WI_θ`). -/
theorem not_wijsmanUI_subset_wijsmanLacunaryUI_powTwoLacunary :
    ¬ (wijsmanUIClass ℝ ⊆ wijsmanLacunaryUIClass ℝ powTwoLacunary) := fun hsub ↦
  not_isWijsmanLacunaryUI_lacunarySpikeSetSeq
    (hsub isWijsmanUniformlyIntegrable_lacunarySpikeSetSeq)

end LacunaryUIErrataWitness

end Papers.arxiv_2307_02221
