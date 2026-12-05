module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunglip Bae, Jang Ho Kim, Woo Chang Kim,
   "Universal Approximation of Parametric Optimization via Neural Networks with Piecewise Linear
   Policy Approximation", arXiv:2308.10534v1, https://arxiv.org/abs/2308.10534v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Preliminaries: Parametric Optimization, Hemicontinuity, UAT, and the Maximum Theorem

This module formalizes Section 2 of `arXiv:2308.10534v1`, including:
- The parametric optimization problem `\min_{x \in C(\theta)} f(x, \theta)`, its optimal value
  function `f^\ast(\theta)`, and its optimal policy correspondence `C^\ast(\theta)`.
- Hausdorff upper hemicontinuity, lower hemicontinuity, and continuity of correspondences.
- The single-hidden-layer Universal Approximation Theorem on compact subsets of Euclidean space.
- Berge's Maximum Theorem establishing nonemptiness and compactness of
  `C^\ast(\theta)`, continuity of `f^\ast`, and upper hemicontinuity of `C^\ast`.
- Standing problem assumptions and training sample predicates.

## Main declarations

- `Papers.arxiv_2308_10534.optimalValue`: the optimal value function
  `f^\ast(\theta) = \inf_{x \in C(\theta)} f(x, \theta)`.
- `Papers.arxiv_2308_10534.optimalPolicy`: the optimal policy correspondence
  `C^\ast(\theta) = \{x \in C(\theta) \mid f(x, \theta) = f^\ast(\theta)\}`.
- `Papers.arxiv_2308_10534.IsUpperHemicontinuousAt`,
  `Papers.arxiv_2308_10534.IsLowerHemicontinuousAt`,
  `Papers.arxiv_2308_10534.IsContinuousCorrespondenceAt`: Hausdorff hemicontinuity and continuity
  of a correspondence at a parameter point.
- `Papers.arxiv_2308_10534.thm_uni`: Universal Approximation Theorem for continuous vector-valued
  functions on compact sets via single-hidden-layer ReLU neural networks.
- `Papers.arxiv_2308_10534.thm_max_at`, `Papers.arxiv_2308_10534.thm_max`: Berge's Maximum
  Theorem.
- `Papers.arxiv_2308_10534.IsSelectionOn`, `Papers.arxiv_2308_10534.IsSelection`:
  correspondence selections.
- `Papers.arxiv_2308_10534.IsEpsInfeasible`, `Papers.arxiv_2308_10534.IsEpsSuboptimal`:
  `\varepsilon`-infeasibility and `\varepsilon`-suboptimality.
- `Papers.arxiv_2308_10534.IsSamplingFun`, `Papers.arxiv_2308_10534.IsStableSamplingFun`:
  sampling functions and stability with respect to `C^\ast`.
- `Papers.arxiv_2308_10534.suboptimalPolicy`: `\gamma`-suboptimal policy correspondence
  `C^\gamma(\theta)`.

## Source correspondence

- `\label{eq:1}` (`UAPO.tex`, lines 176–183):
  `optimalValue`, `optimalPolicy`.
- `\label{def_cor}` (`UAPO.tex`, lines 190–198):
  `IsUpperHemicontinuousAt`, `IsLowerHemicontinuousAt`, `IsContinuousCorrespondenceAt`,
  `IsUpperHemicontinuousOn`, `IsLowerHemicontinuousOn`, `IsContinuousCorrespondenceOn`.
- `\label{thm_uni}` (`UAPO.tex`, lines 205–208):
  `thm_uni`, `thm_uni_scalar`.
- `\label{thm_max}` (`UAPO.tex`, lines 214–217):
  `thm_max_at`, `thm_max`.
- `\label{assum}` (`UAPO.tex`, lines 234–245):
  `SatisfiesStandingAssumptions`, `IsOptimalTrainingData`.
- `\label{def_sel}` (`UAPO.tex`, lines 262–265):
  `IsSelectionOn`, `IsSelection`.
- `\label{def_eps}` (`UAPO.tex`, lines 395–402):
  `IsEpsInfeasible`, `IsEpsSuboptimal`.
- `\label{def_sta}` (`UAPO.tex`, lines 525–529):
  `IsSamplingFun`, `IsStableSamplingFun`.
- `\label{pro_sub}` (`UAPO.tex`, lines 675–679):
  `suboptimalPolicy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10534

open Set Metric Filter Topology NeuralNetwork

/-! ## Section 2.1: Parametric Optimization Problem and Neighborhoods -/

/-- The optimal value function `f^\ast(\theta) = \inf_{x \in C(\theta)} f(x, \theta)` of a
parametric optimization problem `\min_{x \in C(\theta)} f(x, \theta)`. -/
noncomputable def optimalValue {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sInf ((fun x ↦ f x θ) '' C θ)

theorem optimalValue_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k)) :
    optimalValue f C θ = sInf ((fun x ↦ f x θ) '' C θ) := by
  rfl

/-- The optimal policy correspondence
`C^\ast(\theta) = \{x \in C(\theta) \mid f(x, \theta) = f^\ast(\theta)\}` of a parametric
optimization problem `\min_{x \in C(\theta)} f(x, \theta)`. -/
def optimalPolicy {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C θ | f x θ = optimalValue f C θ}

theorem optimalPolicy_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k)) :
    optimalPolicy f C θ = {x ∈ C θ | f x θ = optimalValue f C θ} := by
  rfl

@[simp]
theorem mem_optimalPolicy_iff {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ optimalPolicy f C θ ↔ x ∈ C θ ∧ f x θ = optimalValue f C θ :=
  Iff.rfl

theorem optimalPolicy_subset {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin k)) :
    optimalPolicy f C θ ⊆ C θ :=
  fun _ hx ↦ hx.1

/-- Characterization of the `\varepsilon`-neighborhood `\mathcal{B}_\varepsilon(S)`
(`Metric.thickening ε S`) in terms of the Euclidean norm `‖x - y‖ < ε`. -/
theorem mem_thickening_iff_exists_norm_sub_lt {n : ℕ} {ε : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ Metric.thickening ε S ↔ ∃ x ∈ S, ‖x - y‖ < ε := by
  rw [Metric.mem_thickening_iff]
  simp only [dist_comm y, dist_eq_norm]

/-! ## Basic Attainment and Compactness Properties of `f^\ast` and `C^\ast` -/

theorem optimalValue_le_of_mem {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hf : ContinuousOn (fun x ↦ f x θ) (C θ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C θ) :
    optimalValue f C θ ≤ f x θ := by
  rw [optimalValue_def]
  exact csInf_le (hC_comp.image_of_continuousOn hf).bddBelow (mem_image_of_mem _ hx)

theorem le_optimalValue_of_forall_le {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)} {c : ℝ}
    (hC_ne : (C θ).Nonempty) (hc : ∀ x ∈ C θ, c ≤ f x θ) :
    c ≤ optimalValue f C θ := by
  rw [optimalValue_def]
  apply le_csInf (hC_ne.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

theorem optimalPolicy_nonempty {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hC_ne : (C θ).Nonempty)
    (hf : ContinuousOn (fun x ↦ f x θ) (C θ)) :
    (optimalPolicy f C θ).Nonempty := by
  have himg_comp : IsCompact ((fun x ↦ f x θ) '' C θ) := hC_comp.image_of_continuousOn hf
  have himg_ne : ((fun x ↦ f x θ) '' C θ).Nonempty := hC_ne.image _
  rcases himg_comp.sInf_mem himg_ne with ⟨x, hx, hfx⟩
  exact ⟨x, hx, hfx⟩

theorem isCompact_optimalPolicy {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hC_comp : IsCompact (C θ)) (hf : ContinuousOn (fun x ↦ f x θ) (C θ)) :
    IsCompact (optimalPolicy f C θ) := by
  have h_eq : optimalPolicy f C θ =
      (Subtype.val : C θ → EuclideanSpace ℝ (Fin n)) ''
        ((fun x : C θ ↦ f x.1 θ) ⁻¹' {optimalValue f C θ}) := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
      exact ⟨hy, hfy⟩
  rw [h_eq]
  have : CompactSpace (C θ) := isCompact_iff_compactSpace.mp hC_comp
  have hclosed : IsClosed ((fun x : C θ ↦ f x.1 θ) ⁻¹' {optimalValue f C θ}) :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  exact hclosed.isCompact.image continuous_subtype_val

theorem mem_optimalPolicy_iff_forall_le {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)}
    (hC_comp : IsCompact (C θ)) (hf : ContinuousOn (fun y ↦ f y θ) (C θ)) :
    x ∈ optimalPolicy f C θ ↔ x ∈ C θ ∧ ∀ y ∈ C θ, f x θ ≤ f y θ := by
  rw [mem_optimalPolicy_iff]
  constructor
  · rintro ⟨hx, hfx⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [hfx]
    exact optimalValue_le_of_mem hC_comp hf hy
  · rintro ⟨hx, hle⟩
    refine ⟨hx, le_antisymm ?_ (optimalValue_le_of_mem hC_comp hf hx)⟩
    exact le_optimalValue_of_forall_le ⟨x, hx⟩ hle

/-! ## Section 2.1: Hemicontinuity and Continuity of Correspondences -/

/-- A correspondence `C : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` is upper hemicontinuous at
`\theta_0` within parameter space `\Theta` if for every `\varepsilon > 0` there exists `\delta > 0`
such that `C(\theta) \subseteq \mathcal{B}_\varepsilon(C(\theta_0))` for all
`\theta \in \Theta` with `\|\theta - \theta_0\| < \delta` (`\label{def_cor}`(a)). -/
def IsUpperHemicontinuousAt {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₀‖ < δ → C θ ⊆ Metric.thickening ε (C θ₀)

theorem isUpperHemicontinuousAt_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) :
    IsUpperHemicontinuousAt C Θ θ₀ =
      (∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₀‖ < δ → C θ ⊆ Metric.thickening ε (C θ₀)) := by
  rfl

@[simp]
theorem isUpperHemicontinuousAt_iff {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) :
    IsUpperHemicontinuousAt C Θ θ₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₀‖ < δ → C θ ⊆ Metric.thickening ε (C θ₀) :=
  Iff.rfl

/-- A correspondence `C : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` is lower hemicontinuous at
`\theta_0` within parameter space `\Theta` if for every `\varepsilon > 0` there exists `\delta > 0`
such that `C(\theta_0) \subseteq \mathcal{B}_\varepsilon(C(\theta))` for all
`\theta \in \Theta` with `\|\theta - \theta_0\| < \delta` (`\label{def_cor}`(b)). -/
def IsLowerHemicontinuousAt {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₀‖ < δ → C θ₀ ⊆ Metric.thickening ε (C θ)

theorem isLowerHemicontinuousAt_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) :
    IsLowerHemicontinuousAt C Θ θ₀ =
      (∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₀‖ < δ → C θ₀ ⊆ Metric.thickening ε (C θ)) := by
  rfl

@[simp]
theorem isLowerHemicontinuousAt_iff {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) :
    IsLowerHemicontinuousAt C Θ θ₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ Θ, ‖θ - θ₀‖ < δ → C θ₀ ⊆ Metric.thickening ε (C θ) :=
  Iff.rfl

/-- A correspondence `C : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` is continuous at `\theta_0`
within parameter space `\Theta` if it is both upper and lower hemicontinuous at `\theta_0`
(`\label{def_cor}`(c)). -/
def IsContinuousCorrespondenceAt {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) : Prop :=
  IsUpperHemicontinuousAt C Θ θ₀ ∧ IsLowerHemicontinuousAt C Θ θ₀

theorem isContinuousCorrespondenceAt_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) :
    IsContinuousCorrespondenceAt C Θ θ₀ =
      (IsUpperHemicontinuousAt C Θ θ₀ ∧ IsLowerHemicontinuousAt C Θ θ₀) := by
  rfl

@[simp]
theorem isContinuousCorrespondenceAt_iff {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θ₀ : EuclideanSpace ℝ (Fin k)) :
    IsContinuousCorrespondenceAt C Θ θ₀ ↔
      IsUpperHemicontinuousAt C Θ θ₀ ∧ IsLowerHemicontinuousAt C Θ θ₀ :=
  Iff.rfl

/-- Upper hemicontinuity of a correspondence `C` at every point of `\Theta`. -/
def IsUpperHemicontinuousOn {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ θ₀ ∈ Θ, IsUpperHemicontinuousAt C Θ θ₀

theorem isUpperHemicontinuousOn_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsUpperHemicontinuousOn C Θ = ∀ θ₀ ∈ Θ, IsUpperHemicontinuousAt C Θ θ₀ := by
  rfl

/-- Lower hemicontinuity of a correspondence `C` at every point of `\Theta`. -/
def IsLowerHemicontinuousOn {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ θ₀ ∈ Θ, IsLowerHemicontinuousAt C Θ θ₀

theorem isLowerHemicontinuousOn_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsLowerHemicontinuousOn C Θ = ∀ θ₀ ∈ Θ, IsLowerHemicontinuousAt C Θ θ₀ := by
  rfl

/-- Continuity (simultaneous upper and lower hemicontinuity) of a correspondence `C` across
`\Theta`. -/
def IsContinuousCorrespondenceOn {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∀ θ₀ ∈ Θ, IsContinuousCorrespondenceAt C Θ θ₀

theorem isContinuousCorrespondenceOn_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsContinuousCorrespondenceOn C Θ = ∀ θ₀ ∈ Θ, IsContinuousCorrespondenceAt C Θ θ₀ := by
  rfl

theorem isContinuousCorrespondenceOn_iff {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    IsContinuousCorrespondenceOn C Θ ↔
      IsUpperHemicontinuousOn C Θ ∧ IsLowerHemicontinuousOn C Θ := by
  simp only [IsContinuousCorrespondenceOn, IsContinuousCorrespondenceAt,
    IsUpperHemicontinuousOn, IsLowerHemicontinuousOn, forall_and]

/-! ## Section 2.1: Universal Approximation Theorem -/

/-- The ReLU activation function `\mathrm{ReLU}(t) = \max(t, 0)` is not a polynomial function. -/
theorem not_isPolynomialFun_relu : ¬ NeuralNetwork.IsPolynomialFun NeuralNetwork.relu := by
  rw [NeuralNetwork.isPolynomialFun_iff]
  rintro ⟨p, hp⟩
  have h_neg : ∀ m : ℕ, p.eval (-(m : ℝ) - 1) = 0 := by
    intro m
    rw [hp]
    have hlt : -(m : ℝ) - 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact NeuralNetwork.relu_eq_zero_of_nonpos hlt
  have h_inj : Function.Injective (fun m : Fin (p.natDegree + 1) ↦ (-(m.1 : ℝ) - 1)) := by
    intro a b hab
    ext
    have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact Nat.cast_injective h1
  have hp_zero : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p
      (Finset.image (fun m : Fin (p.natDegree + 1) ↦ (-(m.1 : ℝ) - 1)) Finset.univ)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact h_neg m.1
    · rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin]
      exact Nat.lt_succ_self _
  have h1 : p.eval 1 = 0 := by simp [hp_zero]
  have h2 : p.eval 1 = 1 := by
    rw [hp, NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
  linarith

/-- **Universal Approximation Theorem** (scalar-valued version):
for any compact set `K \subseteq \mathbb{R}^k`, any continuous function
`f : \mathbb{R}^k \to \mathbb{R}` on `K`, and any `\varepsilon > 0`, there exists a
single-hidden-layer feedforward ReLU neural network uniformly approximating `f` within
`\varepsilon` on `K`. -/
theorem thm_uni_scalar {k : ℕ} {K : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin k) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ θ ∈ K,
        |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realize NeuralNetwork.relu θ.ofLp 0 - f θ| < ε :=
  NeuralNetwork.exists_singleHiddenLayer_approx_compact_of_not_polynomial
    NeuralNetwork.continuous_relu not_isPolynomialFun_relu hK hf hε

/-- **Universal Approximation Theorem** (vector-valued version):
for any compact set `K \subseteq \mathbb{R}^k`, any continuous single-valued function
`f : \mathbb{R}^k \to \mathbb{R}^n` on `K`, and any `\varepsilon > 0`, there exists a
single-hidden-layer feedforward ReLU neural network uniformly approximating `f` within
`\varepsilon` on `K` in the Euclidean norm. -/
theorem thm_uni {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin k) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin n) (Fin N) ℝ),
      ∀ θ ∈ K,
        ‖(WithLp.toLp 2 fun j : Fin n ↦
            (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize NeuralNetwork.relu θ.ofLp j) -
          f θ‖ < ε := by
  have hf_coord : ∀ j : Fin n, ContinuousOn (fun θ ↦ (f θ).ofLp j) K := by
    intro j
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn hf
  rcases NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      NeuralNetwork.continuous_relu not_isPolynomialFun_relu hK hf_coord hε with
    ⟨N, W₁, b₁, W₂, h_approx⟩
  refine ⟨N, W₁, b₁, W₂, fun θ hθ ↦ (h_approx θ hθ).1⟩

/-! ## Section 2.2: Berge's Maximum Theorem -/

/-- Uniform continuity tube lemma around a compact slice `K \times \{\theta_0\}`: if `f` is
continuous on `X \times \Theta`, `K \subseteq X` is compact, and `\theta_0 \in \Theta`, then for
every `\eta > 0` there exists `\delta > 0` such that whenever `x_0 \in K`, `x \in X`,
`\theta \in \Theta`, `\|x - x_0\| < \delta`, and `\|\theta - \theta_0\| < \delta`, we have
`|f(x, \theta) - f(x_0, \theta_0)| < \eta`. -/
private lemma exists_delta_uniform_on_compact_slice {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {θ₀ : EuclideanSpace ℝ (Fin k)}
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ f p.1 p.2)
      (X ×ˢ Θ))
    (hK : IsCompact K) (hKX : K ⊆ X) (hθ₀ : θ₀ ∈ Θ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀ ∈ K, ∀ x ∈ X, ∀ θ ∈ Θ,
      ‖x - x₀‖ < δ → ‖θ - θ₀‖ < δ → |f x θ - f x₀ θ₀| < η := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x₀ hx₀
    exact False.elim (notMem_empty x₀ hx₀)
  have h_pt : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, x₀ ∈ K → ∀ x ∈ X, ∀ θ ∈ Θ,
      ‖x - x₀‖ < 2 * r → ‖θ - θ₀‖ < 2 * r → |f x θ - f x₀ θ₀| < η / 2 := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · have h_cont :=
        Metric.continuousWithinAt_iff.mp (hf (x₀, θ₀) ⟨hKX hx₀, hθ₀⟩) (η / 2) (half_pos hη)
      rcases h_cont with ⟨d, hd, h_ball⟩
      refine ⟨d / 2, half_pos hd, fun _ x hx θ hθ hxx₀ hθθ₀ ↦ ?_⟩
      have hdist : dist (x, θ) (x₀, θ₀) < d := by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [dist_eq_norm]
        exact ⟨by linarith, by linarith⟩
      simpa [Real.dist_eq] using h_ball ⟨hx, hθ⟩ hdist
    · exact ⟨1, zero_lt_one, fun h_in ↦ False.elim (hx₀ h_in)⟩
  choose r hr_pos hr_spec using h_pt
  have h_cover : K ⊆ ⋃ x₀ ∈ K, Metric.ball x₀ (r x₀) := by
    intro x₀ hx₀
    exact mem_iUnion₂.mpr ⟨x₀, hx₀, Metric.mem_ball_self (hr_pos x₀)⟩
  rcases hK.elim_finite_subcover_image (fun x₀ _ ↦ Metric.isOpen_ball) h_cover with
    ⟨F, hFK, hF_fin, hF_cov⟩
  lift F to Finset (EuclideanSpace ℝ (Fin n)) using hF_fin
  have hF_ne : F.Nonempty := by
    rcases hK_ne with ⟨x₀, hx₀⟩
    rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, _⟩
    exact ⟨y, hyF⟩
  let δ : ℝ := F.inf' hF_ne r
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro y _
    exact hr_pos y
  refine ⟨δ, hδ_pos, fun x₀ hx₀ x hx θ hθ hxx₀ hθθ₀ ↦ ?_⟩
  rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, hx₀_ball⟩
  have hyK : y ∈ K := hFK hyF
  have hδ_le : δ ≤ r y := Finset.inf'_le r hyF
  have hx₀y : ‖x₀ - y‖ < r y := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_ball
  have hxy : ‖x - y‖ < 2 * r y := by
    calc
      ‖x - y‖ = ‖(x - x₀) + (x₀ - y)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
      _ < δ + r y := add_lt_add hxx₀ hx₀y
      _ ≤ 2 * r y := by linarith
  have hθ_lt : ‖θ - θ₀‖ < 2 * r y := by linarith [hr_pos y]
  have h1 := hr_spec y hyK x hx θ hθ hxy hθ_lt
  have h2 := hr_spec y hyK x₀ (hKX hx₀) θ₀ hθ₀ (by linarith [hr_pos y])
    (by simp [hr_pos y])
  calc
    |f x θ - f x₀ θ₀| = |(f x θ - f y θ₀) - (f x₀ θ₀ - f y θ₀)| := by ring_nf
    _ ≤ |f x θ - f y θ₀| + |f x₀ θ₀ - f y θ₀| := abs_sub _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

/-- **Berge's Maximum Theorem at a point**:
Let `f : X \times \Theta \to \mathbb{R}` be continuous on `X \times \Theta` and
`C : \Theta \rightrightarrows X` be a correspondence with nonempty compact values
`C(\theta) \subseteq X` for all `\theta \in \Theta`. If `C` is continuous (both upper and lower
hemicontinuous) at `\theta_0 \in \Theta`, then `f^\ast` is continuous at `\theta_0` within
`\Theta`, `C^\ast` is upper hemicontinuous at `\theta_0` within `\Theta`, and `C^\ast(\theta_0)` is
nonempty and compact. -/
theorem thm_max_at {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ₀ : EuclideanSpace ℝ (Fin k)}
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ f p.1 p.2)
      (X ×ˢ Θ))
    (hCX : ∀ θ ∈ Θ, C θ ⊆ X)
    (hC_comp : ∀ θ ∈ Θ, IsCompact (C θ))
    (hC_ne : ∀ θ ∈ Θ, (C θ).Nonempty)
    (hθ₀ : θ₀ ∈ Θ)
    (hC_cont : IsContinuousCorrespondenceAt C Θ θ₀) :
    ContinuousWithinAt (optimalValue f C) Θ θ₀ ∧
      IsUpperHemicontinuousAt (optimalPolicy f C) Θ θ₀ ∧
      (optimalPolicy f C θ₀).Nonempty ∧
      IsCompact (optimalPolicy f C θ₀) := by
  have hf_slice : ∀ θ ∈ Θ, ContinuousOn (fun x ↦ f x θ) (C θ) := by
    intro θ hθ
    have h_emb : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, θ)) (C θ) :=
      Continuous.continuousOn (continuous_id.prodMk continuous_const)
    exact hf.comp h_emb (fun x hx ↦ ⟨hCX θ hθ hx, hθ⟩)
  have hCstar_ne : (optimalPolicy f C θ₀).Nonempty :=
    optimalPolicy_nonempty (hC_comp θ₀ hθ₀) (hC_ne θ₀ hθ₀) (hf_slice θ₀ hθ₀)
  have hCstar_comp : IsCompact (optimalPolicy f C θ₀) :=
    isCompact_optimalPolicy (hC_comp θ₀ hθ₀) (hf_slice θ₀ hθ₀)
  have hfstar_cont : ContinuousWithinAt (optimalValue f C) Θ θ₀ := by
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    rcases exists_delta_uniform_on_compact_slice hf (hC_comp θ₀ hθ₀) (hCX θ₀ hθ₀) hθ₀ hη with
      ⟨δ₁, hδ₁, h_tube⟩
    rcases hC_cont.1 δ₁ hδ₁ with ⟨δu, hδu, h_uhc⟩
    rcases hC_cont.2 δ₁ hδ₁ with ⟨δl, hδl, h_lhc⟩
    refine ⟨min δ₁ (min δu δl), lt_min hδ₁ (lt_min hδu hδl), fun θ hθ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist
    have hθ_δ₁ : ‖θ - θ₀‖ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hθ_δu : ‖θ - θ₀‖ < δu :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hθ_δl : ‖θ - θ₀‖ < δl :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [Real.dist_eq, abs_lt]
    constructor
    · rcases optimalPolicy_nonempty (hC_comp θ hθ) (hC_ne θ hθ) (hf_slice θ hθ) with
        ⟨x, hx_mem, hfx⟩
      have hx_th : x ∈ Metric.thickening δ₁ (C θ₀) := h_uhc θ hθ hθ_δu hx_mem
      rcases mem_thickening_iff_exists_norm_sub_lt.mp hx_th with ⟨x₀, hx₀, hxx₀⟩
      have h_diff := h_tube x₀ hx₀ x (hCX θ hθ hx_mem) θ hθ (by rwa [norm_sub_rev]) hθ_δ₁
      have hx₀_le : optimalValue f C θ₀ ≤ f x₀ θ₀ :=
        optimalValue_le_of_mem (hC_comp θ₀ hθ₀) (hf_slice θ₀ hθ₀) hx₀
      linarith [(abs_lt.mp h_diff).1]
    · rcases hCstar_ne with ⟨x₀, hx₀_mem, hfx₀⟩
      have hx₀_th : x₀ ∈ Metric.thickening δ₁ (C θ) := h_lhc θ hθ hθ_δl hx₀_mem
      rcases mem_thickening_iff_exists_norm_sub_lt.mp hx₀_th with ⟨x, hx, hxx₀⟩
      have h_diff := h_tube x₀ hx₀_mem x (hCX θ hθ hx) θ hθ hxx₀ hθ_δ₁
      have hx_le : optimalValue f C θ ≤ f x θ :=
        optimalValue_le_of_mem (hC_comp θ hθ) (hf_slice θ hθ) hx
      linarith [(abs_lt.mp h_diff).2]
  have hCstar_uhc : IsUpperHemicontinuousAt (optimalPolicy f C) Θ θ₀ := by
    intro ε hε
    let K₁ : Set (EuclideanSpace ℝ (Fin n)) :=
      C θ₀ \ Metric.thickening (ε / 2) (optimalPolicy f C θ₀)
    have hK₁_comp : IsCompact K₁ :=
      (hC_comp θ₀ hθ₀).diff Metric.isOpen_thickening
    have h_gap : ∃ η > 0, ∀ x₀ ∈ K₁, optimalValue f C θ₀ + 2 * η ≤ f x₀ θ₀ := by
      rcases K₁.eq_empty_or_nonempty with h_emp | hK₁_ne
      · refine ⟨1, zero_lt_one, fun x₀ hx₀ ↦ ?_⟩
        rw [h_emp] at hx₀
        exact False.elim (notMem_empty x₀ hx₀)
      · have hf_K₁ : ContinuousOn (fun x ↦ f x θ₀) K₁ :=
          (hf_slice θ₀ hθ₀).mono sdiff_subset
        rcases hK₁_comp.exists_isMinOn hK₁_ne hf_K₁ with ⟨x_min, hx_min, h_min⟩
        have h_strict : optimalValue f C θ₀ < f x_min θ₀ := by
          have h_le : optimalValue f C θ₀ ≤ f x_min θ₀ :=
            optimalValue_le_of_mem (hC_comp θ₀ hθ₀) (hf_slice θ₀ hθ₀) hx_min.1
          apply lt_of_le_of_ne h_le
          intro h_eq
          have h_in_opt : x_min ∈ optimalPolicy f C θ₀ := ⟨hx_min.1, h_eq.symm⟩
          have h_in_th : x_min ∈ Metric.thickening (ε / 2) (optimalPolicy f C θ₀) :=
            Metric.self_subset_thickening (half_pos hε) _ h_in_opt
          exact hx_min.2 h_in_th
        refine ⟨(f x_min θ₀ - optimalValue f C θ₀) / 4, by linarith, fun x₀ hx₀ ↦ ?_⟩
        have h_min_le : f x_min θ₀ ≤ f x₀ θ₀ := isMinOn_iff.mp h_min x₀ hx₀
        linarith
    rcases h_gap with ⟨η, hη, h_gap_spec⟩
    rcases exists_delta_uniform_on_compact_slice hf (hC_comp θ₀ hθ₀) (hCX θ₀ hθ₀) hθ₀ hη with
      ⟨δ₁, hδ₁, h_tube⟩
    let r : ℝ := min δ₁ (ε / 2)
    have hr : 0 < r := lt_min hδ₁ (half_pos hε)
    rcases hC_cont.1 r hr with ⟨δu, hδu, h_uhc⟩
    rcases Metric.continuousWithinAt_iff.mp hfstar_cont η hη with ⟨δf, hδf, h_fstar⟩
    refine ⟨min r (min δu δf), lt_min hr (lt_min hδu hδf), fun θ hθ hθ_dist x hx_opt ↦ ?_⟩
    have hθ_r : ‖θ - θ₀‖ < r := lt_of_lt_of_le hθ_dist (min_le_left _ _)
    have hθ_δ₁ : ‖θ - θ₀‖ < δ₁ := lt_of_lt_of_le hθ_r (min_le_left _ _)
    have hθ_δu : ‖θ - θ₀‖ < δu :=
      lt_of_lt_of_le hθ_dist (le_trans (min_le_right _ _) (min_le_left _ _))
    have hθ_δf : dist θ θ₀ < δf := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hθ_dist (le_trans (min_le_right _ _) (min_le_right _ _))
    have hx_th : x ∈ Metric.thickening r (C θ₀) := h_uhc θ hθ hθ_δu hx_opt.1
    rcases mem_thickening_iff_exists_norm_sub_lt.mp hx_th with ⟨x₀, hx₀, hxx₀⟩
    have hxx₀_δ₁ : ‖x - x₀‖ < δ₁ := by
      rw [norm_sub_rev]
      exact lt_of_lt_of_le hxx₀ (min_le_left _ _)
    have hxx₀_ε2 : ‖x₀ - x‖ < ε / 2 := lt_of_lt_of_le hxx₀ (min_le_right _ _)
    have h_diff := h_tube x₀ hx₀ x (hCX θ hθ hx_opt.1) θ hθ hxx₀_δ₁ hθ_δ₁
    have h_fdiff := h_fstar hθ hθ_δf
    rw [Real.dist_eq] at h_fdiff
    have hx₀_not_K₁ : x₀ ∉ K₁ := by
      intro hx₀_K₁
      have h_low := h_gap_spec x₀ hx₀_K₁
      have h_eq : f x θ = optimalValue f C θ := hx_opt.2
      linarith [(abs_lt.mp h_diff).1, (abs_lt.mp h_fdiff).2]
    have hx₀_in_th : x₀ ∈ Metric.thickening (ε / 2) (optimalPolicy f C θ₀) := by
      by_contra h_not
      exact hx₀_not_K₁ ⟨hx₀, h_not⟩
    rcases mem_thickening_iff_exists_norm_sub_lt.mp hx₀_in_th with ⟨x_star, hx_star, hxstar_x₀⟩
    rw [mem_thickening_iff_exists_norm_sub_lt]
    refine ⟨x_star, hx_star, ?_⟩
    calc
      ‖x_star - x‖ = ‖(x_star - x₀) + (x₀ - x)‖ := by congr 1; abel
      _ ≤ ‖x_star - x₀‖ + ‖x₀ - x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxstar_x₀ hxx₀_ε2
      _ = ε := add_halves ε
  exact ⟨hfstar_cont, hCstar_uhc, hCstar_ne, hCstar_comp⟩

/-- **Berge's Maximum Theorem on `\Theta`**:
If `f : X \times \Theta \to \mathbb{R}` is continuous on `X \times \Theta` and
`C : \Theta \rightrightarrows X` is a continuous correspondence on `\Theta` with nonempty compact
values `C(\theta) \subseteq X` for all `\theta \in \Theta`, then `f^\ast` is continuous on `\Theta`,
`C^\ast` is upper hemicontinuous on `\Theta`, and `C^\ast(\theta)` is nonempty and compact for every
`\theta \in \Theta`. -/
theorem thm_max {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (hf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ f p.1 p.2)
      (X ×ˢ Θ))
    (hCX : ∀ θ ∈ Θ, C θ ⊆ X)
    (hC_comp : ∀ θ ∈ Θ, IsCompact (C θ))
    (hC_ne : ∀ θ ∈ Θ, (C θ).Nonempty)
    (hC_cont : IsContinuousCorrespondenceOn C Θ) :
    ContinuousOn (optimalValue f C) Θ ∧
      IsUpperHemicontinuousOn (optimalPolicy f C) Θ ∧
      ∀ θ ∈ Θ, (optimalPolicy f C θ).Nonempty ∧ IsCompact (optimalPolicy f C θ) := by
  refine ⟨fun θ₀ hθ₀ ↦ ?_, fun θ₀ hθ₀ ↦ ?_, fun θ₀ hθ₀ ↦ ?_⟩
  · exact (thm_max_at hf hCX hC_comp hC_ne hθ₀ (hC_cont θ₀ hθ₀)).1
  · exact (thm_max_at hf hCX hC_comp hC_ne hθ₀ (hC_cont θ₀ hθ₀)).2.1
  · exact (thm_max_at hf hCX hC_comp hC_ne hθ₀ (hC_cont θ₀ hθ₀)).2.2

/-! ## Section 2.4: Standing Problem Assumptions and Training Data -/

/-- Standing assumptions of Section 2.4 for problem (1):
the objective function `f` is continuous on `X \times \Theta`, and for every `\theta \in \Theta`,
the feasible correspondence `C(\theta) \subseteq X` is nonempty, compact, and continuous on
`\Theta`. -/
def SatisfiesStandingAssumptions {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ f p.1 p.2) (X ×ˢ Θ) ∧
    (∀ θ ∈ Θ, C θ ⊆ X) ∧
    (∀ θ ∈ Θ, IsCompact (C θ)) ∧
    (∀ θ ∈ Θ, (C θ).Nonempty) ∧
    IsContinuousCorrespondenceOn C Θ

theorem satisfiesStandingAssumptions_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesStandingAssumptions f X Θ C =
      (ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ f p.1 p.2)
        (X ×ˢ Θ) ∧
      (∀ θ ∈ Θ, C θ ⊆ X) ∧
      (∀ θ ∈ Θ, IsCompact (C θ)) ∧
      (∀ θ ∈ Θ, (C θ).Nonempty) ∧
      IsContinuousCorrespondenceOn C Θ) := by
  rfl

@[simp]
theorem satisfiesStandingAssumptions_iff {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesStandingAssumptions f X Θ C ↔
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦ f p.1 p.2)
        (X ×ˢ Θ) ∧
      (∀ θ ∈ Θ, C θ ⊆ X) ∧
      (∀ θ ∈ Θ, IsCompact (C θ)) ∧
      (∀ θ ∈ Θ, (C θ).Nonempty) ∧
      IsContinuousCorrespondenceOn C Θ :=
  Iff.rfl

theorem SatisfiesStandingAssumptions.continuousOn_optimalValue {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C) :
    ContinuousOn (optimalValue f C) Θ :=
  (thm_max h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1

theorem SatisfiesStandingAssumptions.isUpperHemicontinuousOn_optimalPolicy {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C) :
    IsUpperHemicontinuousOn (optimalPolicy f C) Θ :=
  (thm_max h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.1

theorem SatisfiesStandingAssumptions.optimalPolicy_nonempty {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C) {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ) :
    (optimalPolicy f C θ).Nonempty :=
  ((thm_max h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.2 θ hθ).1

theorem SatisfiesStandingAssumptions.isCompact_optimalPolicy {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C) {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ) :
    IsCompact (optimalPolicy f C θ) :=
  ((thm_max h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.2 θ hθ).2

theorem SatisfiesStandingAssumptions.continuousOn_slice {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C) {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ) :
    ContinuousOn (fun x ↦ f x θ) (C θ) := by
  have h_emb : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, θ)) (C θ) :=
    Continuous.continuousOn (continuous_id.prodMk continuous_const)
  exact h.1.comp h_emb (fun x hx ↦ ⟨h.2.1 θ hθ hx, hθ⟩)

/-- A training dataset `T = \{(\theta_i, x^\ast(\theta_i))\}_{i=1}^m` for optimal policy learning
consists of parameter samples `\theta_i \in \Theta` and chosen optimal solutions
`x^\ast(\theta_i) \in C^\ast(\theta_i)` (`\label{assum}`, lines 237–245). -/
def IsOptimalTrainingData {n k m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, θ_sample i ∈ Θ ∧ x_star (θ_sample i) ∈ optimalPolicy f C (θ_sample i)

theorem isOptimalTrainingData_def {n k m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    IsOptimalTrainingData f C Θ θ_sample x_star =
      (∀ i : Fin m, θ_sample i ∈ Θ ∧ x_star (θ_sample i) ∈ optimalPolicy f C (θ_sample i)) := by
  rfl

@[simp]
theorem isOptimalTrainingData_iff {n k m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    IsOptimalTrainingData f C Θ θ_sample x_star ↔
      ∀ i : Fin m, θ_sample i ∈ Θ ∧ x_star (θ_sample i) ∈ optimalPolicy f C (θ_sample i) :=
  Iff.rfl

/-! ## Section 3–5 Shared Definitions: Selections, Triangulations, Metrics, and Suboptimality -/

/-- A function `s : X \to Y` is a selection of a correspondence `F : X \rightrightarrows Y` on a
domain `\Theta \subseteq X` if `s(\theta) \in F(\theta)` for all `\theta \in \Theta`. -/
def IsSelectionOn {α β : Type*} (F : α → Set β) (Θ : Set α) (s : α → β) : Prop :=
  ∀ θ ∈ Θ, s θ ∈ F θ

theorem isSelectionOn_def {α β : Type*} (F : α → Set β) (Θ : Set α) (s : α → β) :
    IsSelectionOn F Θ s = (∀ θ ∈ Θ, s θ ∈ F θ) := by
  rfl

@[simp]
theorem isSelectionOn_iff {α β : Type*} (F : α → Set β) (Θ : Set α) (s : α → β) :
    IsSelectionOn F Θ s ↔ ∀ θ ∈ Θ, s θ ∈ F θ :=
  Iff.rfl

/-- A function `s : X \to Y` is a global selection of a correspondence `F : X \rightrightarrows Y`
if `s(x) \in F(x)` for all `x \in X`. -/
def IsSelection {α β : Type*} (F : α → Set β) (s : α → β) : Prop :=
  ∀ x, s x ∈ F x

theorem isSelection_def {α β : Type*} (F : α → Set β) (s : α → β) :
    IsSelection F s = (∀ x, s x ∈ F x) := by
  rfl

@[simp]
theorem isSelection_iff {α β : Type*} (F : α → Set β) (s : α → β) :
    IsSelection F s ↔ ∀ x, s x ∈ F x :=
  Iff.rfl

/-- A finite collection `\mathcal{S} = \{S_1, \dots, S_d\}` of `(k + 1)`-element vertex tuples from
`\{\theta_1, \dots, \theta_m\} \subset \mathbb{R}^k` forms a simplicial triangulation
(`\label{thm_con}`, lines 306–324) if:
- (a) each `S_j` is a subset of `\{\theta_1, \dots, \theta_m\}` whose `k + 1` vertices are affinely
  independent (so `\mathrm{Conv}(S_j)` is a `k`-dimensional simplex),
- (b) `\mathrm{Conv}(\{\theta_1, \dots, \theta_m\}) = \bigcup_{j=1}^d \mathrm{Conv}(S_j)`, and
- (c) for every nonempty `J \subseteq \{1, \dots, d\}`,
  `\bigcap_{j \in J} \mathrm{Conv}(S_j) = \mathrm{Conv}(\bigcap_{j \in J} S_j)`. -/
def IsSimplicialTriangulation {k m d : ℕ}
    (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
    (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)) : Prop :=
  (∀ j : Fin d, Set.range (S j) ⊆ Set.range θ_sample ∧ AffineIndependent ℝ (S j)) ∧
    convexHull ℝ (Set.range θ_sample) = ⋃ j : Fin d, convexHull ℝ (Set.range (S j)) ∧
    ∀ J : Finset (Fin d), J.Nonempty →
      (⋂ j ∈ J, convexHull ℝ (Set.range (S j))) =
        convexHull ℝ (⋂ j ∈ J, Set.range (S j))

theorem isSimplicialTriangulation_def {k m d : ℕ}
    (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
    (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)) :
    IsSimplicialTriangulation θ_sample S =
      ((∀ j : Fin d, Set.range (S j) ⊆ Set.range θ_sample ∧ AffineIndependent ℝ (S j)) ∧
        convexHull ℝ (Set.range θ_sample) = ⋃ j : Fin d, convexHull ℝ (Set.range (S j)) ∧
        ∀ J : Finset (Fin d), J.Nonempty →
          (⋂ j ∈ J, convexHull ℝ (Set.range (S j))) =
            convexHull ℝ (⋂ j ∈ J, Set.range (S j))) := by
  rfl

@[simp]
theorem isSimplicialTriangulation_iff {k m d : ℕ}
    (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
    (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)) :
    IsSimplicialTriangulation θ_sample S ↔
      (∀ j : Fin d, Set.range (S j) ⊆ Set.range θ_sample ∧ AffineIndependent ℝ (S j)) ∧
        convexHull ℝ (Set.range θ_sample) = ⋃ j : Fin d, convexHull ℝ (Set.range (S j)) ∧
        ∀ J : Finset (Fin d), J.Nonempty →
          (⋂ j ∈ J, convexHull ℝ (Set.range (S j))) =
            convexHull ℝ (⋂ j ∈ J, Set.range (S j)) :=
  Iff.rfl

/-- Barycentric convex-combination weights `\lambda = (\lambda_1, \dots, \lambda_{k+1})` for a
parameter `\theta` with respect to simplex vertices `v = (\theta_1, \dots, \theta_{k+1})`:
`\lambda_l \ge 0`, `\sum_{l=1}^{k+1} \lambda_l = 1`, and
`\sum_{l=1}^{k+1} \lambda_l \theta_l = \theta` (`\label{thm_con}`, lines 314–329). -/
def IsBarycentricWeights {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k)) (w : Fin (k + 1) → ℝ) : Prop :=
  (∀ l : Fin (k + 1), 0 ≤ w l) ∧
    (∑ l : Fin (k + 1), w l = 1) ∧
    ∑ l : Fin (k + 1), w l • v l = θ

theorem isBarycentricWeights_def {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k)) (w : Fin (k + 1) → ℝ) :
    IsBarycentricWeights v θ w =
      ((∀ l : Fin (k + 1), 0 ≤ w l) ∧
        (∑ l : Fin (k + 1), w l = 1) ∧
        ∑ l : Fin (k + 1), w l • v l = θ) := by
  rfl

@[simp]
theorem isBarycentricWeights_iff {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k)) (w : Fin (k + 1) → ℝ) :
    IsBarycentricWeights v θ w ↔
      (∀ l : Fin (k + 1), 0 ≤ w l) ∧
        (∑ l : Fin (k + 1), w l = 1) ∧
        ∑ l : Fin (k + 1), w l • v l = θ :=
  Iff.rfl

/-- A point `\theta` lies in the convex hull `\mathrm{Conv}(\{\theta_1, \dots, \theta_{k+1}\})` if
and only if it admits barycentric convex-combination weights `w`. -/
theorem mem_convexHull_range_iff_exists_barycentricWeights {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k)) :
    θ ∈ convexHull ℝ (Set.range v) ↔ ∃ w : Fin (k + 1) → ℝ, IsBarycentricWeights v θ w := by
  constructor
  · intro hθ
    have h_sub : Set.range v ⊆ {p | ∃ w : Fin (k + 1) → ℝ, IsBarycentricWeights v p w} := by
      rintro _ ⟨l₀, rfl⟩
      classical
      refine ⟨Pi.single l₀ 1, fun l ↦ ?_, ?_, ?_⟩
      · by_cases h : l = l₀ <;> simp [h]
      · simp
      · simp [Pi.single_apply]
    have h_conv : Convex ℝ {p | ∃ w : Fin (k + 1) → ℝ, IsBarycentricWeights v p w} := by
      rintro p₁ ⟨w₁, hw₁_nn, hw₁_sum, rfl⟩ p₂ ⟨w₂, hw₂_nn, hw₂_sum, rfl⟩ a b ha hb hab
      refine ⟨fun l ↦ a * w₁ l + b * w₂ l,
        fun l ↦ add_nonneg (mul_nonneg ha (hw₁_nn l)) (mul_nonneg hb (hw₂_nn l)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min h_sub h_conv hθ
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun l _ ↦ hw_nn l) hw_sum
      (fun l _ ↦ subset_convexHull ℝ (Set.range v) ⟨l, rfl⟩)

/-- If the simplex vertices `v` are affinely independent, barycentric convex-combination weights for
`\theta` are unique. -/
theorem barycentricWeights_unique {k : ℕ}
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)} (hv : AffineIndependent ℝ v)
    {θ : EuclideanSpace ℝ (Fin k)} {w₁ w₂ : Fin (k + 1) → ℝ}
    (hw₁ : IsBarycentricWeights v θ w₁) (hw₂ : IsBarycentricWeights v θ w₂) :
    w₁ = w₂ := by
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))), (w₁ - w₂) i = 0 := by
    simp [Finset.sum_sub_distrib, hw₁.2.1, hw₂.2.1]
  have hvsub : (Finset.univ : Finset (Fin (k + 1))).weightedVSub v (w₁ - w₂) = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) (p := v) hsum]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hw₁.2.2, hw₂.2.2, sub_self]
  ext l
  have hl := hv Finset.univ (w₁ - w₂) hsum hvsub l (Finset.mem_univ l)
  exact sub_eq_zero.mp hl

/-- Canonical barycentric coordinate weights `\lambda(\theta)` of `\theta` with respect to simplex
vertices `v` (returning `0` when `\theta \notin \mathrm{Conv}(\mathrm{range}(v))`). -/
noncomputable def barycentricWeights {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k)) : Fin (k + 1) → ℝ := by
  classical
  exact if h : ∃ w : Fin (k + 1) → ℝ, IsBarycentricWeights v θ w then Classical.choose h else 0

theorem barycentricWeights_def {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (θ : EuclideanSpace ℝ (Fin k)) :
    barycentricWeights v θ =
      by
        classical
        exact
          if h : ∃ w : Fin (k + 1) → ℝ, IsBarycentricWeights v θ w then
            Classical.choose h
          else 0 := by
  rfl

theorem barycentricWeights_spec {k : ℕ}
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)} {θ : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ convexHull ℝ (Set.range v)) :
    IsBarycentricWeights v θ (barycentricWeights v θ) := by
  classical
  have hex : ∃ w : Fin (k + 1) → ℝ, IsBarycentricWeights v θ w :=
    (mem_convexHull_range_iff_exists_barycentricWeights v θ).mp hθ
  rw [barycentricWeights_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem barycentricWeights_eq_of_isBarycentricWeights {k : ℕ}
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)} (hv : AffineIndependent ℝ v)
    {θ : EuclideanSpace ℝ (Fin k)} {w : Fin (k + 1) → ℝ}
    (hw : IsBarycentricWeights v θ w) :
    barycentricWeights v θ = w := by
  have hθ : θ ∈ convexHull ℝ (Set.range v) :=
    (mem_convexHull_range_iff_exists_barycentricWeights v θ).mpr ⟨w, hw⟩
  exact barycentricWeights_unique hv (barycentricWeights_spec hθ) hw

/-- The local linear policy approximation
`\hat{x}_j(\theta) = \sum_{l=1}^{k+1} \lambda^j_l x^\ast(\theta^j_l)` on a single simplex `v = S_j`
(`\label{thm_con}`, line 359). -/
noncomputable def simplexPolicyApprox {n k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (x_val : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  ∑ l : Fin (k + 1), barycentricWeights v θ l • x_val (v l)

theorem simplexPolicyApprox_def {n k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (x_val : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin k)) :
    simplexPolicyApprox v x_val θ =
      ∑ l : Fin (k + 1), barycentricWeights v θ l • x_val (v l) := by
  rfl

theorem simplexPolicyApprox_eq_of_isBarycentricWeights {n k : ℕ}
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)} (hv : AffineIndependent ℝ v)
    (x_val : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin k)} {w : Fin (k + 1) → ℝ}
    (hw : IsBarycentricWeights v θ w) :
    simplexPolicyApprox v x_val θ = ∑ l : Fin (k + 1), w l • x_val (v l) := by
  rw [simplexPolicyApprox_def, barycentricWeights_eq_of_isBarycentricWeights hv hw]

/-- The piecewise linear policy approximation
`\hat{x}(\theta) = \sum_{l=1}^{k+1} \lambda^{j_\theta}_l x^\ast(\theta^{j_\theta}_l)` across a
collection of simplices `S = (S_1, \dots, S_d)` (`\label{thm_con}`, lines 325–329). -/
noncomputable def piecewiseLinearPolicyApprox {n k d : ℕ}
    (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (x_val : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact
    if h : ∃ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) then
      simplexPolicyApprox (S (Classical.choose h)) x_val θ
    else
      0

theorem piecewiseLinearPolicyApprox_def {n k d : ℕ}
    (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    (x_val : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin k)) :
    piecewiseLinearPolicyApprox S x_val θ =
      by
        classical
        exact
          if h : ∃ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) then
            simplexPolicyApprox (S (Classical.choose h)) x_val θ
          else
            0 := by
  rfl

/-- The diameter `d(S_j) = \sup\{\|p - q\| : p, q \in \mathrm{Conv}(S_j)\}` of a simplex
`\mathrm{Conv}(S_j)` (`\label{thm_main}`, line 407). -/
noncomputable def simplexDiam {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)) : ℝ :=
  Metric.diam (convexHull ℝ (Set.range v))

theorem simplexDiam_def {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)) :
    simplexDiam v = Metric.diam (convexHull ℝ (Set.range v)) := by
  rfl

theorem norm_sub_le_simplexDiam {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
    {p q : EuclideanSpace ℝ (Fin k)}
    (hp : p ∈ convexHull ℝ (Set.range v)) (hq : q ∈ convexHull ℝ (Set.range v)) :
    ‖p - q‖ ≤ simplexDiam v := by
  rw [simplexDiam_def, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr (Set.finite_range v).isBounded) hp hq

theorem vertex_mem_convexHull_range {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)) (l : Fin (k + 1)) :
    v l ∈ convexHull ℝ (Set.range v) :=
  subset_convexHull ℝ (Set.range v) ⟨l, rfl⟩

/-- A candidate vector `x` is an `\varepsilon`-infeasible solution at parameter `\theta` if
`x \in \mathcal{B}_\varepsilon(C(\theta))` (`\label{def_eps}`(a)). -/
def IsEpsInfeasible {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Metric.thickening ε (C θ)

theorem isEpsInfeasible_def {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsInfeasible C ε θ x = (x ∈ Metric.thickening ε (C θ)) := by
  rfl

@[simp]
theorem isEpsInfeasible_iff {n k : ℕ}
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsInfeasible C ε θ x ↔ x ∈ Metric.thickening ε (C θ) :=
  Iff.rfl

/-- A candidate vector `x` is an `\varepsilon`-suboptimal solution at parameter `\theta` if
`|f(x, \theta) - f^\ast(\theta)| < \varepsilon` (`\label{def_eps}`(b)). -/
def IsEpsSuboptimal {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  |f x θ - optimalValue f C θ| < ε

theorem isEpsSuboptimal_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsSuboptimal f C ε θ x = (|f x θ - optimalValue f C θ| < ε) := by
  rfl

@[simp]
theorem isEpsSuboptimal_iff {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsSuboptimal f C ε θ x ↔ |f x θ - optimalValue f C θ| < ε :=
  Iff.rfl

/-- For any optimal solution `x^\ast \in C^\ast(\theta)`, `\varepsilon`-suboptimality is
equivalent to `|f(x, \theta) - f(x^\ast, \theta)| < \varepsilon` (`\label{def_eps}`(b)). -/
theorem isEpsSuboptimal_iff_of_mem_optimalPolicy {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {θ : EuclideanSpace ℝ (Fin k)} {x x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ optimalPolicy f C θ) :
    IsEpsSuboptimal f C ε θ x ↔ |f x θ - f x_star θ| < ε := by
  rw [isEpsSuboptimal_iff, hx_star.2]

/-- A sampling function `s : \Theta \to \bigcup_{\theta \in \Theta} C^\ast(\theta)` assigns an
optimal solution `s(\theta) \in C^\ast(\theta)` to each parameter `\theta \in \Theta`. -/
def IsSamplingFun {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ θ ∈ Θ, s θ ∈ optimalPolicy f C θ

theorem isSamplingFun_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    IsSamplingFun f C Θ s = (∀ θ ∈ Θ, s θ ∈ optimalPolicy f C θ) := by
  rfl

@[simp]
theorem isSamplingFun_iff {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    IsSamplingFun f C Θ s ↔ ∀ θ ∈ Θ, s θ ∈ optimalPolicy f C θ :=
  Iff.rfl

/-- A sampling function `s` is stable with respect to `C^\ast` on `\Theta` if there exists a
nonempty, compact, and convex-valued upper hemicontinuous sub-correspondence
`\overline{C^\ast}` on `\Theta` such that `s(\theta) \in \overline{C^\ast}(\theta) \subseteq
C^\ast(\theta)` for all `\theta \in \Theta`. -/
def IsStableSamplingFun {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ C_bar : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)),
    (∀ θ ∈ Θ, (C_bar θ).Nonempty) ∧
    (∀ θ ∈ Θ, IsCompact (C_bar θ)) ∧
    (∀ θ ∈ Θ, Convex ℝ (C_bar θ)) ∧
    IsUpperHemicontinuousOn C_bar Θ ∧
    ∀ θ ∈ Θ, s θ ∈ C_bar θ ∧ C_bar θ ⊆ optimalPolicy f C θ

theorem isStableSamplingFun_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (Θ : Set (EuclideanSpace ℝ (Fin k)))
    (s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    IsStableSamplingFun f C Θ s =
      (∃ C_bar : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ θ ∈ Θ, (C_bar θ).Nonempty) ∧
        (∀ θ ∈ Θ, IsCompact (C_bar θ)) ∧
        (∀ θ ∈ Θ, Convex ℝ (C_bar θ)) ∧
        IsUpperHemicontinuousOn C_bar Θ ∧
        ∀ θ ∈ Θ, s θ ∈ C_bar θ ∧ C_bar θ ⊆ optimalPolicy f C θ) := by
  rfl

/-- The `\gamma`-suboptimal policy correspondence
`C^\gamma(\theta) = \{x \in C(\theta) \mid |f(x, \theta) - f^\ast(\theta)| \le \gamma\}`. -/
def suboptimalPolicy {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ) (θ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C θ | |f x θ - optimalValue f C θ| ≤ γ}

theorem suboptimalPolicy_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ) (θ : EuclideanSpace ℝ (Fin k)) :
    suboptimalPolicy f C γ θ = {x ∈ C θ | |f x θ - optimalValue f C θ| ≤ γ} := by
  rfl

@[simp]
theorem mem_suboptimalPolicy_iff {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} {θ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ suboptimalPolicy f C γ θ ↔ x ∈ C θ ∧ |f x θ - optimalValue f C θ| ≤ γ :=
  Iff.rfl

theorem optimalPolicy_subset_suboptimalPolicy {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n)))
    {γ : ℝ} (hγ : 0 ≤ γ) (θ : EuclideanSpace ℝ (Fin k)) :
    optimalPolicy f C θ ⊆ suboptimalPolicy f C γ θ := by
  rintro x ⟨hxC, hfx⟩
  refine ⟨hxC, ?_⟩
  rw [hfx, sub_self, abs_zero]
  exact hγ

end Papers.arxiv_2308_10534
