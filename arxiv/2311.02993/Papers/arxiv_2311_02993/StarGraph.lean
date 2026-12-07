module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Sabirov, "The nonlinear stationary
   differential equations with fractional order $1<\alpha<2$ on metric star graphs",
   arXiv:2311.02993, https://arxiv.org/abs/2311.02993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.ComplexRLDifferintegral
public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric Star Graphs, Vertex Boundary Conditions, and Fractional Calculus

Constructs the finite metric star graph on `MetricGraph (Option ι) ι Empty` with central branched
vertex `none`, outer leaf vertices `some j`, and bounded edges `j : ι` of positive lengths `L j`,
together with:
- Section 2 left- and right-sided Riemann–Liouville fractional integrals and derivatives for
  complex orders $\alpha \in \mathbb{C}$ (`MeasureTheory.complexRLIntegral`,
  `MeasureTheory.complexRLDifferintegral`, `complexRLIntegralRight`, `complexRLDerivRight`),
  reflection symmetries, $0 < \alpha < 1$ reductions, complex power rules, non-real complex-order
  witnesses, and exact bridges to the real-order operators used in Sections 3–6;
- combinatorial connectedness, compactness, finiteness, and tree structure;
- glued weighted fields on the metric-graph point carrier via `MetricGraph.mkFun`;
- weighted continuity, generalized Kirchhoff, and end-of-bond boundary conditions;
- real-order power-law fractional calculus lemmas and weighted-space membership.

## Main declarations

- `Papers.arxiv_2311_02993.starMetricGraph`: finite metric star graph on `MetricGraph`.
- `Papers.arxiv_2311_02993.isConnected_starMetricGraph`,
  `Papers.arxiv_2311_02993.isCompactGraph_starMetricGraph`,
  `Papers.arxiv_2311_02993.isFiniteGraph_starMetricGraph`,
  `Papers.arxiv_2311_02993.isMetricTree_starMetricGraph`: topological/tree properties.
- `Papers.arxiv_2311_02993.gluedWeightedField`: weighted field glued at the branched vertex.
- `Papers.arxiv_2311_02993.HasWeightContinuity`,
  `Papers.arxiv_2311_02993.HasGeneralizedKirchhoffFlux`,
  `Papers.arxiv_2311_02993.HasGeneralizedKirchhoffFluxThree`,
  `Papers.arxiv_2311_02993.HasEndOfBondZero`,
  `Papers.arxiv_2311_02993.HasEndOfBondDerivZero`: boundary-condition predicates.
- `Papers.arxiv_2311_02993.riemannLiouvilleDerivOrder_two_rpow`,
  `Papers.arxiv_2311_02993.riemannLiouvilleDeriv_sub_one_rpow`,
  `Papers.arxiv_2311_02993.tendsto_riemannLiouvilleDeriv_sub_one_rpow`,
  `Papers.arxiv_2311_02993.tendsto_riemannLiouvilleIntegral_two_sub_rpow_zero`,
  `Papers.arxiv_2311_02993.memWeightedContinuousOn_rpow_of_gammaStar`,
  `Papers.arxiv_2311_02993.riemannLiouvilleIntegrable_two_sub_rpow`,
  `Papers.arxiv_2311_02993.contDiffAt_riemannLiouvilleIntegral_two_sub_rpow`: real power-law
  fractional calculus lemmas.
- `Papers.arxiv_2311_02993.complexRLIntegral_neg_eq_div`,
  `Papers.arxiv_2311_02993.complexRLIntegral_neg_ofReal_eq`,
  `Papers.arxiv_2311_02993.complexRLIntegralRight`,
  `Papers.arxiv_2311_02993.complexRLIntegralRight_eq_div`,
  `Papers.arxiv_2311_02993.complexRLIntegralRight_ofReal_eq`,
  `Papers.arxiv_2311_02993.complexRLDifferintegral_eq_div_iteratedDeriv`,
  `Papers.arxiv_2311_02993.complexRLDifferintegral_of_lt_one`,
  `Papers.arxiv_2311_02993.complexRLDifferintegral_ofReal_eq_riemannLiouvilleDerivOrder`,
  `Papers.arxiv_2311_02993.complexRLDerivRight`,
  `Papers.arxiv_2311_02993.complexRLDerivRight_eq_div_iteratedDeriv`,
  `Papers.arxiv_2311_02993.complexRLDerivRight_of_lt_one`,
  `Papers.arxiv_2311_02993.complexRLDerivRight_ofReal_eq_riemannLiouvilleDerivRightOrder`,
  `Papers.arxiv_2311_02993.complexRLIntegralRight_sub_cpow`,
  `Papers.arxiv_2311_02993.complexRLDerivRight_sub_cpow`,
  `Papers.arxiv_2311_02993.witness_complexRL_nonreal`: Section 2 complex-order left- and
  right-sided Riemann–Liouville operators, bridges, power rules, and witnesses.

## Source correspondence

- `main.tex` (arXiv:2311.02993):
  - Section 2 (Definitions 1–2, Eqs. (1)–(6)): `MeasureTheory.complexRLIntegral`,
    `MeasureTheory.complexRLDifferintegral`, `complexRLIntegralRight`, `complexRLDerivRight`,
    and their real-order counterparts `MeasureTheory.riemannLiouvilleIntegral`,
    `MeasureTheory.riemannLiouvilleDeriv`, `MeasureTheory.riemannLiouvilleDerivOrder`,
    `MeasureTheory.riemannLiouvilleIntegralRight`, and
    `MeasureTheory.riemannLiouvilleDerivRightOrder`.
  - Section 3:
    `starMetricGraph`, `HasWeightContinuity`, `HasGeneralizedKirchhoffFlux`,
    `HasGeneralizedKirchhoffFluxThree`, `HasEndOfBondZero`.
  - Section 4: `HasEndOfBondDerivZero`.
  - Section 6: arbitrary index type `ι` for `N`-bond star graphs.

## Formalization Notes

See `README.md#formalization-notes` for Definition 2's $\Gamma(1-\alpha)$ prefactor
discrepancy in Eqs. (3)–(4) and Section 3's $\lambda \neq 0$ vs $\lambda_j > 0$ requirement.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_02993

section MetricStarGraph

variable {ι : Type*}

/-- Finite-bond metric star graph on `MetricGraph (Option ι) ι Empty`: each bond `j : ι` has
positive length `L j`, starts at the outer end `some j` (`x = 0`), and terminates at the central
branched vertex `none` (`x = L j`). -/
@[expose] def starMetricGraph (L : ι → ℝ) (hL : ∀ j, 0 < L j) : MetricGraph (Option ι) ι Empty :=
  MetricGraph.ofEdgeLen (fun j ↦ some j) (fun _ ↦ none) L hL Empty.elim

lemma starMetricGraph_def (L : ι → ℝ) (hL : ∀ j, 0 < L j) :
    starMetricGraph L hL =
      MetricGraph.ofEdgeLen (fun j ↦ some j) (fun _ ↦ none) L hL Empty.elim := rfl

@[simp, grind =] lemma starMetricGraph_src (L : ι → ℝ) (hL : ∀ j, 0 < L j) (j : ι) :
    (starMetricGraph L hL).src j = some j := rfl

@[simp, grind =] lemma starMetricGraph_tgt (L : ι → ℝ) (hL : ∀ j, 0 < L j) (j : ι) :
    (starMetricGraph L hL).tgt j = none := rfl

@[simp, grind =] lemma starMetricGraph_edgeLen (L : ι → ℝ) (hL : ∀ j, 0 < L j) (j : ι) :
    (starMetricGraph L hL).edgeLen j = L j := rfl

/-- `starMetricGraph L hL` is walk-preconnected. -/
theorem isPreconnected_starMetricGraph (L : ι → ℝ) (hL : ∀ j, 0 < L j) :
    (starMetricGraph L hL).IsPreconnected := by
  have toCenter : ∀ v : Option ι, Nonempty ((starMetricGraph L hL).Walk v none) := by
    intro v
    cases v with
    | none => exact ⟨.nil none⟩
    | some j => exact ⟨.consFwd j rfl rfl (.nil none)⟩
  have fromCenter : ∀ w : Option ι, Nonempty ((starMetricGraph L hL).Walk none w) := by
    intro w
    cases w with
    | none => exact ⟨.nil none⟩
    | some j => exact ⟨.consBwd j rfl rfl (.nil (some j))⟩
  intro u v
  obtain ⟨p₁⟩ := toCenter u
  obtain ⟨p₂⟩ := fromCenter v
  exact ⟨p₁.append p₂⟩

/-- `starMetricGraph L hL` is connected (with central vertex `none`). -/
theorem isConnected_starMetricGraph (L : ι → ℝ) (hL : ∀ j, 0 < L j) :
    (starMetricGraph L hL).IsConnected :=
  ⟨⟨none⟩, isPreconnected_starMetricGraph L hL⟩

/-- `starMetricGraph L hL` is combinatorially compact whenever `ι` is finite. -/
theorem isCompactGraph_starMetricGraph [Finite ι] (L : ι → ℝ) (hL : ∀ j, 0 < L j) :
    (starMetricGraph L hL).IsCompactGraph := by
  rw [MetricGraph.isCompactGraph_iff]
  exact ⟨‹Finite ι›, inferInstance⟩

/-- `starMetricGraph L hL` belongs to `IsFiniteGraph` whenever `ι` is finite and nonempty. -/
theorem isFiniteGraph_starMetricGraph [Finite ι] [Nonempty ι] (L : ι → ℝ) (hL : ∀ j, 0 < L j) :
    (starMetricGraph L hL).IsFiniteGraph := by
  rw [MetricGraph.isFiniteGraph_iff_connected_and_finite_edges]
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ⟨isConnected_starMetricGraph L hL, ⟨.inl j₀⟩, ‹Finite ι›, inferInstance⟩

/-- `starMetricGraph L hL` is a finite metric tree whenever `ι` is finite. -/
theorem isMetricTree_starMetricGraph [Finite ι] (L : ι → ℝ) (hL : ∀ j, 0 < L j) :
    (starMetricGraph L hL).IsMetricTree := by
  rw [MetricGraph.isMetricTree_iff]
  refine ⟨isConnected_starMetricGraph L hL, inferInstance, ‹Finite ι›, inferInstance, ?_⟩
  simp

/-- Weight continuity condition at the central branched vertex of the star graph:
$\lambda_j^{\frac{1}{m_j - 1}} y_j(L_j) = \lambda_k^{\frac{1}{m_k - 1}} y_k(L_k)$ for all
bonds $j, k$. -/
@[expose] def HasWeightContinuity (m L lam : ι → ℝ) (y : ι → ℝ → ℝ) : Prop :=
  ∀ j k : ι, (lam j) ^ (1 / (m j - 1)) * y j (L j) = (lam k) ^ (1 / (m k - 1)) * y k (L k)

@[simp, grind =] theorem hasWeightContinuity_iff (m L lam : ι → ℝ) (y : ι → ℝ → ℝ) :
    HasWeightContinuity m L lam y ↔
      ∀ j k : ι, (lam j) ^ (1 / (m j - 1)) * y j (L j) =
        (lam k) ^ (1 / (m k - 1)) * y k (L k) := Iff.rfl

/-- Given bond profiles `y : ι → ℝ → ℝ` and a central vertex value `v₀`, glues the weighted
profiles $x \mapsto \lambda_j^{1/(m_j-1)} y_j(x)$ onto `(starMetricGraph L hL).Point` via
`MetricGraph.mkFun`. -/
@[expose] noncomputable def gluedWeightedField (L : ι → ℝ) (hL : ∀ j, 0 < L j) (m lam : ι → ℝ)
    (y : ι → ℝ → ℝ) (v₀ : ℝ) : (starMetricGraph L hL).Point → ℝ :=
  (starMetricGraph L hL).mkFun
    (fun v ↦ match v with
      | none => v₀
      | some j => (lam j) ^ (1 / (m j - 1)) * y j 0)
    (fun j x ↦ (lam j) ^ (1 / (m j - 1)) * y j x)
    Empty.elim

lemma gluedWeightedField_def (L : ι → ℝ) (hL : ∀ j, 0 < L j) (m lam : ι → ℝ)
    (y : ι → ℝ → ℝ) (v₀ : ℝ) :
    gluedWeightedField L hL m lam y v₀ =
      (starMetricGraph L hL).mkFun
        (fun v ↦ match v with
          | none => v₀
          | some j => (lam j) ^ (1 / (m j - 1)) * y j 0)
        (fun j x ↦ (lam j) ^ (1 / (m j - 1)) * y j x)
        Empty.elim := rfl

/-- Along each closed bond $x \in [0, L_j]$, `gluedWeightedField` agrees with the weighted bond
profile when `y` satisfies `HasWeightContinuity` and `v₀` is the common vertex value. -/
theorem gluedWeightedField_edgeMap {L : ι → ℝ} (hL : ∀ j, 0 < L j) {m lam : ι → ℝ}
    {y : ι → ℝ → ℝ} {v₀ : ℝ}
    (hv₀ : ∀ j, (lam j) ^ (1 / (m j - 1)) * y j (L j) = v₀)
    (j : ι) {x : ℝ} (hx : x ∈ Icc 0 (L j)) :
    gluedWeightedField L hL m lam y v₀ ((starMetricGraph L hL).edgeMap j x) =
      (lam j) ^ (1 / (m j - 1)) * y j x := by
  rw [gluedWeightedField_def]
  exact (starMetricGraph L hL).mkFun_edgeMap _ _ _ j rfl (by simpa using hv₀ j) hx

/-- Generalized Kirchhoff flux rule at the central branched vertex with incoming bond `j₀`:
on every bond `j`, $I_{0,x}^{2 - \alpha} y_j$ is integrable and differentiable in a left
neighborhood of $L_j$, the left-hand limits $\lim_{x \to L_j^-} (D_{0,x}^{\alpha - 1} y_j)(x)$
exist, and
$\lambda_{j_0}^{\frac{m_{j_0}}{m_{j_0} - 1}} (D_{0,x}^{\alpha - 1} y_{j_0})(L_{j_0}^-) =
\sum_{j \neq j_0} \lambda_j^{\frac{m_j}{m_j - 1}} (D_{0,x}^{\alpha - 1} y_j)(L_j^-)$. -/
@[expose] def HasGeneralizedKirchhoffFlux [Fintype ι] [DecidableEq ι] (j₀ : ι) (α : ℝ)
    (m L lam : ι → ℝ) (y : ι → ℝ → ℝ) : Prop :=
  (∀ j : ι, ∀ᶠ x in 𝓝[<] (L j),
    RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (y j) x ∧
    DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (α - 1)) 0 (y j)) x) ∧
  ∃ flux : ι → ℝ,
    (∀ j : ι, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (y j)) (𝓝[<] (L j)) (𝓝 (flux j))) ∧
    (lam j₀) ^ (m j₀ / (m j₀ - 1)) * flux j₀ =
      ∑ j ∈ Finset.univ.erase j₀, (lam j) ^ (m j / (m j - 1)) * flux j

@[simp, grind =] theorem hasGeneralizedKirchhoffFlux_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (m L lam : ι → ℝ) (y : ι → ℝ → ℝ) :
    HasGeneralizedKirchhoffFlux j₀ α m L lam y ↔
      (∀ j : ι, ∀ᶠ x in 𝓝[<] (L j),
        RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (y j) x ∧
        DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (α - 1)) 0 (y j)) x) ∧
      ∃ flux : ι → ℝ,
        (∀ j : ι, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (y j)) (𝓝[<] (L j)) (𝓝 (flux j))) ∧
        (lam j₀) ^ (m j₀ / (m j₀ - 1)) * flux j₀ =
          ∑ j ∈ Finset.univ.erase j₀, (lam j) ^ (m j / (m j - 1)) * flux j := Iff.rfl

/-- Three-bond specialization (`Fin 3`, incoming bond `0`) of the generalized Kirchhoff rule:
$\lambda_0^{\frac{m_0}{m_0-1}} (D_{0,x}^{\alpha-1} y_0)(L_0^-) =
\lambda_1^{\frac{m_1}{m_1-1}} (D_{0,x}^{\alpha-1} y_1)(L_1^-) +
\lambda_2^{\frac{m_2}{m_2-1}} (D_{0,x}^{\alpha-1} y_2)(L_2^-)$. -/
@[expose] def HasGeneralizedKirchhoffFluxThree (α : ℝ) (m L lam : Fin 3 → ℝ)
    (y : Fin 3 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 3, ∀ᶠ x in 𝓝[<] (L j),
    RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (y j) x ∧
    DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (α - 1)) 0 (y j)) x) ∧
  ∃ flux : Fin 3 → ℝ,
    (∀ j : Fin 3, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (y j)) (𝓝[<] (L j)) (𝓝 (flux j))) ∧
    (lam 0) ^ (m 0 / (m 0 - 1)) * flux 0 =
      (lam 1) ^ (m 1 / (m 1 - 1)) * flux 1 + (lam 2) ^ (m 2 / (m 2 - 1)) * flux 2

@[simp, grind =] theorem hasGeneralizedKirchhoffFluxThree_iff
    (α : ℝ) (m L lam : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) :
    HasGeneralizedKirchhoffFluxThree α m L lam y ↔
      (∀ j : Fin 3, ∀ᶠ x in 𝓝[<] (L j),
        RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (y j) x ∧
        DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (α - 1)) 0 (y j)) x) ∧
      ∃ flux : Fin 3 → ℝ,
        (∀ j : Fin 3, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (y j)) (𝓝[<] (L j)) (𝓝 (flux j))) ∧
        (lam 0) ^ (m 0 / (m 0 - 1)) * flux 0 =
          (lam 1) ^ (m 1 / (m 1 - 1)) * flux 1 + (lam 2) ^ (m 2 / (m 2 - 1)) * flux 2 :=
  Iff.rfl

/-- Equivalence between `HasGeneralizedKirchhoffFlux 0` on `Fin 3` and
`HasGeneralizedKirchhoffFluxThree`. -/
theorem hasGeneralizedKirchhoffFlux_fin3_iff (α : ℝ) (m L lam : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) :
    HasGeneralizedKirchhoffFlux (0 : Fin 3) α m L lam y ↔
      HasGeneralizedKirchhoffFluxThree α m L lam y := by
  simp only [hasGeneralizedKirchhoffFlux_iff, hasGeneralizedKirchhoffFluxThree_iff,
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)), Fin.sum_univ_three]
  constructor
  · rintro ⟨hreg, flux, hlim, hsum⟩
    exact ⟨hreg, flux, hlim, by linarith⟩
  · rintro ⟨hreg, flux, hlim, hsum⟩
    exact ⟨hreg, flux, hlim, by linarith⟩

/-- End-of-bond integral condition: on every bond `j`, $y_j$ is Riemann–Liouville integrable of
order $2 - \alpha$ near $+0$ and $(I_{0,x}^{2 - \alpha} y_j)(+0) = 0$. -/
@[expose] def HasEndOfBondZero (α : ℝ) (y : ι → ℝ → ℝ) : Prop :=
  (∀ j : ι, ∀ᶠ x in 𝓝[>] 0, RiemannLiouvilleIntegrable (2 - α) 0 (y j) x) ∧
  (∀ j : ι, Tendsto (riemannLiouvilleIntegral (2 - α) 0 (y j)) (𝓝[>] 0) (𝓝 0))

@[simp, grind =] theorem hasEndOfBondZero_iff (α : ℝ) (y : ι → ℝ → ℝ) :
    HasEndOfBondZero α y ↔
      (∀ j : ι, ∀ᶠ x in 𝓝[>] 0, RiemannLiouvilleIntegrable (2 - α) 0 (y j) x) ∧
      (∀ j : ι, Tendsto (riemannLiouvilleIntegral (2 - α) 0 (y j)) (𝓝[>] 0) (𝓝 0)) := Iff.rfl

/-- End-of-bond derivative limit condition: on every bond `j`, $I_{0,x}^{2 - \alpha} y_j$ is
integrable and differentiable near $+0$ and $(D_{0,x}^{\alpha - 1} y_j)(+0) = 0$. -/
@[expose] def HasEndOfBondDerivZero (α : ℝ) (y : ι → ℝ → ℝ) : Prop :=
  (∀ j : ι, ∀ᶠ x in 𝓝[>] 0,
    RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (y j) x ∧
    DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (α - 1)) 0 (y j)) x) ∧
  (∀ j : ι, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (y j)) (𝓝[>] 0) (𝓝 0))

@[simp, grind =] theorem hasEndOfBondDerivZero_iff (α : ℝ) (y : ι → ℝ → ℝ) :
    HasEndOfBondDerivZero α y ↔
      (∀ j : ι, ∀ᶠ x in 𝓝[>] 0,
        RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (y j) x ∧
        DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - (α - 1)) 0 (y j)) x) ∧
      (∀ j : ι, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (y j)) (𝓝[>] 0) (𝓝 0)) := Iff.rfl

end MetricStarGraph

section PowerLawFractionalCalculus

/-- Order-$\alpha$ Riemann–Liouville fractional derivative ($1 < \alpha < 2$) of $t \mapsto A
t^{\gamma - 1}$ at $x > 0$, for $\gamma > \alpha$:
$(D_{0,x}^\alpha (t \mapsto A t^{\gamma - 1}))(x) =
A \frac{\Gamma(\gamma)}{\Gamma(\gamma - \alpha)} x^{\gamma - 1 - \alpha}$. -/
theorem riemannLiouvilleDerivOrder_two_rpow {α γ A x : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) (hx : 0 < x) :
    riemannLiouvilleDerivOrder 2 α 0 (fun t : ℝ ↦ A * t ^ (γ - 1)) x =
      A * (Real.Gamma γ / Real.Gamma (γ - α)) * x ^ (γ - 1 - α) := by
  have hfun : (fun t : ℝ ↦ A * t ^ (γ - 1)) = A • fun t : ℝ ↦ (t - 0) ^ (γ - 1) := by
    ext t; simp [smul_eq_mul]
  have hγ1 : -1 < γ - 1 := by linarith
  have hpos : 0 < (γ - 1) + 1 - α := by linarith
  rw [hfun, riemannLiouvilleDerivOrder_smul, smul_eq_mul,
    riemannLiouvilleDerivOrder_sub_rpow_of_pos hx hγ1 (by exact_mod_cast hα₂) hpos]
  simp only [sub_zero, sub_add_cancel, mul_assoc]

/-- Order-$(\alpha - 1)$ Riemann–Liouville fractional derivative ($1 < \alpha < 2$) of
$t \mapsto A t^{\gamma - 1}$ at $x > 0$, for $\gamma > \alpha$:
$(D_{0,x}^{\alpha - 1} (t \mapsto A t^{\gamma - 1}))(x) =
A \frac{\Gamma(\gamma)}{\Gamma(\gamma - \alpha + 1)} x^{\gamma - \alpha}$. -/
theorem riemannLiouvilleDeriv_sub_one_rpow {α γ A x : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) (hx : 0 < x) :
    riemannLiouvilleDeriv (α - 1) 0 (fun t : ℝ ↦ A * t ^ (γ - 1)) x =
      A * (Real.Gamma γ / Real.Gamma (γ - α + 1)) * x ^ (γ - α) := by
  have hfun : (fun t : ℝ ↦ A * t ^ (γ - 1)) = A • fun t : ℝ ↦ (t - 0) ^ (γ - 1) := by
    ext t; simp [smul_eq_mul]
  have hγ1 : -1 < γ - 1 := by linarith
  have hν : α - 1 < (1 : ℕ) := by norm_num; linarith
  have hpos : 0 < (γ - 1) + 1 - (α - 1) := by linarith
  rw [← riemannLiouvilleDerivOrder_one, hfun, riemannLiouvilleDerivOrder_smul, smul_eq_mul,
    riemannLiouvilleDerivOrder_sub_rpow_of_pos hx hγ1 hν hpos]
  simp only [sub_zero, sub_add_cancel]
  rw [show γ - (α - 1) = γ - α + 1 by ring, show γ - 1 - (α - 1) = γ - α by ring, mul_assoc]

/-- Left-hand limit of $D_{0,x}^{\alpha - 1} (t \mapsto A t^{\gamma - 1})$ at $L^- > 0$:
$\lim_{x \to L^-} (D_{0,x}^{\alpha - 1} (t \mapsto A t^{\gamma - 1}))(x) =
A \frac{\Gamma(\gamma)}{\Gamma(\gamma - \alpha + 1)} L^{\gamma - \alpha}$. -/
theorem tendsto_riemannLiouvilleDeriv_sub_one_rpow {α γ A L : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) (hL : 0 < L) :
    Tendsto (riemannLiouvilleDeriv (α - 1) 0 (fun t : ℝ ↦ A * t ^ (γ - 1))) (𝓝[<] L)
      (𝓝 (A * (Real.Gamma γ / Real.Gamma (γ - α + 1)) * L ^ (γ - α))) := by
  have hcont : ContinuousAt
      (fun x : ℝ ↦ A * (Real.Gamma γ / Real.Gamma (γ - α + 1)) * x ^ (γ - α)) L :=
    continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hL.ne'))
  refine hcont.continuousWithinAt.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hL)] with x hx
  exact (riemannLiouvilleDeriv_sub_one_rpow hα₁ hα₂ hγα hx).symm

/-- Right-hand limit of $D_{0,x}^{\alpha - 1} (t \mapsto A t^{\gamma - 1})$ at $+0$ equals $0$
when $\gamma > \alpha$ and $1 < \alpha < 2$. -/
theorem tendsto_riemannLiouvilleDeriv_sub_one_rpow_zero {α γ A : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) :
    Tendsto (riemannLiouvilleDeriv (α - 1) 0 (fun t : ℝ ↦ A * t ^ (γ - 1))) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto
      (fun x : ℝ ↦ A * (Real.Gamma γ / Real.Gamma (γ - α + 1)) * x ^ (γ - α)) (𝓝[>] 0)
      (𝓝 (A * (Real.Gamma γ / Real.Gamma (γ - α + 1)) * (0 : ℝ) ^ (γ - α))) := by
    refine Tendsto.const_mul _ ?_
    exact ((continuous_id.rpow_const fun _ ↦ Or.inr hγα.le).continuousWithinAt).mono_left
      (le_refl _)
  rw [Real.zero_rpow hγα.ne', mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (riemannLiouvilleDeriv_sub_one_rpow hα₁ hα₂ hγα hx).symm

/-- Right-hand limit of $I_{0,x}^{2 - \alpha} (t \mapsto A t^{\gamma - 1})$ at $+0$ equals $0$
when $1 < \alpha < 2$ and $\gamma > \alpha$. -/
theorem tendsto_riemannLiouvilleIntegral_two_sub_rpow_zero {α γ A : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) :
    Tendsto (riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ A * t ^ (γ - 1))) (𝓝[>] 0)
      (𝓝 0) := by
  have hexp : 0 < γ + 1 - α := by linarith
  have hlim : Tendsto
      (fun x : ℝ ↦ A * (Real.Gamma γ / Real.Gamma (γ + 2 - α)) * x ^ (γ + 1 - α)) (𝓝[>] 0)
      (𝓝 (A * (Real.Gamma γ / Real.Gamma (γ + 2 - α)) * (0 : ℝ) ^ (γ + 1 - α))) := by
    refine Tendsto.const_mul _ ?_
    exact ((continuous_id.rpow_const fun _ ↦ Or.inr hexp.le).continuousWithinAt).mono_left
      (le_refl _)
  rw [Real.zero_rpow hexp.ne', mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hfun : (fun t : ℝ ↦ A * t ^ (γ - 1)) = A • fun t : ℝ ↦ (t - 0) ^ (γ - 1) := by
    ext t; simp [smul_eq_mul]
  rw [hfun, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα₂) (by linarith) hx]
  simp only [sub_zero, sub_add_cancel]
  rw [show (2 - α) + (γ - 1) + 1 = γ + 2 - α by ring,
    show (2 - α) + (γ - 1) = γ + 1 - α by ring, mul_assoc]

/-- Membership of $t \mapsto A t^{\gamma - 1}$ in the weighted space $C_{\gamma^* - \alpha}[0, L]$
when $0 < \gamma^* - \alpha < 1$, $\gamma = \gamma^* + \alpha + 1$, and $1 < \alpha < 2$. -/
theorem memWeightedContinuousOn_rpow_of_gammaStar {α γ γStar L A : ℝ}
    (hα₁ : 1 < α) (hμ₀ : 0 < γStar - α) (hγ_eq : γ = γStar + α + 1) :
    MemWeightedContinuousOn (γStar - α) 0 L (fun t : ℝ ↦ A * t ^ (γ - 1)) := by
  have hnonneg : 0 ≤ (γStar - α) + γ - 1 := by linarith
  simpa [sub_zero, smul_eq_mul, mul_comm A _] using
    memWeightedContinuousOn_sub_rpow_smul (E := ℝ) (μ := γStar - α) (δ := γ) (a := 0) (b := L)
      hnonneg A

/-- For $1 < \alpha < 2$ and $\gamma > \alpha$, $t \mapsto A t^{\gamma - 1}$ is
Riemann–Liouville integrable of order $2 - \alpha$ at every $x \in \mathbb{R}$. -/
theorem riemannLiouvilleIntegrable_two_sub_rpow {α γ A x : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) :
    RiemannLiouvilleIntegrable (2 - α) 0 (fun t : ℝ ↦ A * t ^ (γ - 1)) x := by
  have hfun : (fun t : ℝ ↦ A * t ^ (γ - 1)) = A • fun t : ℝ ↦ (t - 0) ^ (γ - 1) := by
    ext t; simp [smul_eq_mul]
  rw [hfun]
  exact (riemannLiouvilleIntegrable_sub_rpow (sub_pos.mpr hα₂) (by linarith) 0 x).smul A

/-- For $1 < \alpha < 2$, $\gamma > \alpha$, and $x > 0$,
$I_{0,x}^{2 - \alpha}(t \mapsto A t^{\gamma - 1})$ is $C^2$ (hence differentiable) at $x$. -/
theorem contDiffAt_riemannLiouvilleIntegral_two_sub_rpow {α γ A x : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hγα : 0 < γ - α) (hx : 0 < x) :
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ A * t ^ (γ - 1))) x := by
  have hfun : riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ A * t ^ (γ - 1)) =
      fun u : ℝ ↦ A • riemannLiouvilleIntegral (2 - α) 0 (fun t : ℝ ↦ (t - 0) ^ (γ - 1)) u := by
    ext u
    rw [← riemannLiouvilleIntegral_const_smul]
    congr 1; ext t; simp [smul_eq_mul]
  rw [hfun]
  exact (contDiffAt_riemannLiouvilleIntegral_sub_rpow (m := 2) (sub_pos.mpr hα₂)
    (by linarith) hx).const_smul A

end PowerLawFractionalCalculus

section ComplexRiemannLiouville

/-! ### Section 2: Complex-Order Left- and Right-Sided Riemann–Liouville Operators

Covers Definitions 1–2 (Eqs. (1)–(6)) of `main.tex` (`arXiv:2311.02993`) for general complex
fractional orders $\alpha \in \mathbb{C}$:
- left-sided integral `MeasureTheory.complexRLIntegral (-α) a x f` ($\mathrm{Re}(\alpha) > 0$) and
  derivative `MeasureTheory.complexRLDifferintegral α a x y` ($\mathrm{Re}(\alpha) \ge 0$, with the
  repaired prefactor $1/\Gamma(n - \alpha)$ for $n = \lfloor \mathrm{Re}(\alpha) \rfloor_+ + 1$);
- right-sided integral `complexRLIntegralRight α b x f` and derivative
  `complexRLDerivRight α b x y`, together with reflection symmetries, $0 < \alpha < 1$
  specializations, complex-order power rules, and bridges to the real-order operators used in
  Sections 3–6.
-/

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ (g u : ℂ)) x = ((iteratedDeriv n g x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ (f := g)]
    have hfun : iteratedDeriv n (fun u : ℝ ↦ (g u : ℂ)) =
        fun u : ℝ ↦ ((iteratedDeriv n g u : ℝ) : ℂ) := funext ih
    rw [hfun]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv n g) x
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
    · have hdC : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ ((iteratedDeriv n g u : ℝ) : ℂ)) x := by
        intro h
        exact hd (Complex.reCLM.differentiableAt.comp x h)
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hdC,
        Complex.ofReal_zero]

/-- Quotient-kernel form of the left-sided complex-order Riemann–Liouville fractional integral
(Definition 1, Eq. (1)) for $a \le x$:
$(I_{a,x}^\alpha f)(x) = \frac{1}{\Gamma(\alpha)} \int_a^x \frac{f(t)}{(x - t)^{1 - \alpha}}\,dt$.
-/
theorem complexRLIntegral_neg_eq_div (α : ℂ) {a x : ℝ} (hax : a ≤ x) (f : ℝ → ℂ) :
    complexRLIntegral (-α) a x f =
      (Complex.Gamma α)⁻¹ * ∫ t : ℝ in a..x, f t / ((x - t : ℝ) : ℂ) ^ (1 - α) := by
  rw [complexRLIntegral_def, neg_neg]
  congr 1
  rw [intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hax,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [show α - 1 = -(1 - α) by ring, Complex.cpow_neg, inv_mul_eq_div]

/-- Compatibility of `MeasureTheory.complexRLIntegral` with the real-order
`MeasureTheory.riemannLiouvilleIntegral` for $a \le x$ and real-valued functions. -/
theorem complexRLIntegral_neg_ofReal_eq {α a x : ℝ} (hax : a ≤ x) (f : ℝ → ℝ) :
    complexRLIntegral (-(α : ℂ)) a x (fun t ↦ (f t : ℂ)) =
      ((riemannLiouvilleIntegral α a f x : ℝ) : ℂ) := by
  rw [complexRLIntegral_neg_ofReal_eq_riemannLiouvilleIntegral hax, riemannLiouvilleIntegral_def,
    riemannLiouvilleIntegral_def]
  simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul]
  exact _root_.integral_ofReal

/-- Complex-order power rule for the left-sided Riemann–Liouville fractional integral:
for $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\gamma) > -1$, and $a < x$,
$(I_{a,x}^\alpha (t \mapsto (t - a)^\gamma))(x) =
\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + \alpha + 1)} (x - a)^{\gamma + \alpha}$. -/
theorem complexRLIntegral_neg_sub_cpow {α γ : ℂ} {a x : ℝ}
    (hα : 0 < α.re) (hγ : -1 < γ.re) (hax : a < x) :
    complexRLIntegral (-α) a x (fun t : ℝ ↦ ((t - a : ℝ) : ℂ) ^ γ) =
      (Complex.Gamma (γ + 1) / Complex.Gamma (γ + α + 1)) * ((x - a : ℝ) : ℂ) ^ (γ + α) := by
  have hre : (-α).re < 0 := by simpa using hα
  simpa [sub_neg_eq_add] using complexRLIntegral_sub_cpow hre hγ hax

/-- Right-sided complex-order Riemann–Liouville fractional integral (Definition 1, Eq. (2)):
$(I_{x,b}^\alpha f)(x) = \frac{1}{\Gamma(\alpha)} \int_x^b (t - x)^{\alpha - 1} f(t)\,dt$. -/
@[expose] noncomputable def complexRLIntegralRight (α : ℂ) (b x : ℝ) (f : ℝ → ℂ) : ℂ :=
  (Complex.Gamma α)⁻¹ * ∫ t : ℝ in x..b, ((t - x : ℝ) : ℂ) ^ (α - 1) * f t

lemma complexRLIntegralRight_def (α : ℂ) (b x : ℝ) (f : ℝ → ℂ) :
    complexRLIntegralRight α b x f =
      (Complex.Gamma α)⁻¹ * ∫ t : ℝ in x..b, ((t - x : ℝ) : ℂ) ^ (α - 1) * f t := rfl

/-- Quotient-kernel form of the right-sided complex-order Riemann–Liouville fractional integral
(Definition 1, Eq. (2)) for $x \le b$:
$(I_{x,b}^\alpha f)(x) = \frac{1}{\Gamma(\alpha)} \int_x^b \frac{f(t)}{(t - x)^{1 - \alpha}}\,dt$.
-/
theorem complexRLIntegralRight_eq_div (α : ℂ) {x b : ℝ} (hxb : x ≤ b) (f : ℝ → ℂ) :
    complexRLIntegralRight α b x f =
      (Complex.Gamma α)⁻¹ * ∫ t : ℝ in x..b, f t / ((t - x : ℝ) : ℂ) ^ (1 - α) := by
  rw [complexRLIntegralRight_def]
  congr 1
  rw [intervalIntegral.integral_of_le hxb, intervalIntegral.integral_of_le hxb,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [show α - 1 = -(1 - α) by ring, Complex.cpow_neg, inv_mul_eq_div]

/-- Reflection symmetry relating `complexRLIntegralRight` to `MeasureTheory.complexRLIntegral`. -/
theorem complexRLIntegralRight_eq_left_neg (α : ℂ) (b x : ℝ) (f : ℝ → ℂ) :
    complexRLIntegralRight α b x f = complexRLIntegral (-α) (-b) (-x) (fun s ↦ f (-s)) := by
  rw [complexRLIntegralRight_def, complexRLIntegral_def, neg_neg]
  congr 1
  rw [← intervalIntegral.integral_comp_neg
    (f := fun s ↦ ((-x - s : ℝ) : ℂ) ^ (α - 1) * f (-s))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [sub_neg_eq_add, neg_neg]
  rw [add_comm, ← sub_eq_add_neg]

/-- Compatibility of `complexRLIntegralRight` with the real-order
`MeasureTheory.riemannLiouvilleIntegralRight` for $x \le b$ and real-valued functions. -/
theorem complexRLIntegralRight_ofReal_eq {α x b : ℝ} (hxb : x ≤ b) (f : ℝ → ℝ) :
    complexRLIntegralRight (α : ℂ) b x (fun t ↦ (f t : ℂ)) =
      ((riemannLiouvilleIntegralRight α b f x : ℝ) : ℂ) := by
  rw [complexRLIntegralRight_eq_left_neg, complexRLIntegral_neg_ofReal_eq (neg_le_neg hxb),
    riemannLiouvilleIntegralRight_eq_left_comp_sub α (-b) b f x]
  simp only [neg_add_cancel, zero_sub]

/-- Complex-order power rule for the right-sided Riemann–Liouville fractional integral:
for $\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(\gamma) > -1$, and $x < b$,
$(I_{x,b}^\alpha (t \mapsto (b - t)^\gamma))(x) =
\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + \alpha + 1)} (b - x)^{\gamma + \alpha}$. -/
theorem complexRLIntegralRight_sub_cpow {α γ : ℂ} {x b : ℝ}
    (hα : 0 < α.re) (hγ : -1 < γ.re) (hxb : x < b) :
    complexRLIntegralRight α b x (fun t : ℝ ↦ ((b - t : ℝ) : ℂ) ^ γ) =
      (Complex.Gamma (γ + 1) / Complex.Gamma (γ + α + 1)) * ((b - x : ℝ) : ℂ) ^ (γ + α) := by
  rw [complexRLIntegralRight_eq_left_neg]
  have hfun : (fun s : ℝ ↦ ((b - (-s) : ℝ) : ℂ) ^ γ) =
      fun s : ℝ ↦ ((s - (-b) : ℝ) : ℂ) ^ γ := by
    ext s
    rw [sub_neg_eq_add, sub_neg_eq_add, add_comm]
  rw [hfun, complexRLIntegral_neg_sub_cpow hα hγ (neg_lt_neg hxb)]
  rw [sub_neg_eq_add, neg_add_eq_sub]

/-- Quotient-kernel iterated-derivative form of the left-sided complex-order Riemann–Liouville
fractional derivative (Definition 2, repaired Eq. (3) with prefactor $1/\Gamma(n - \alpha)$)
for $\mathrm{Re}(\alpha) \ge 0$ and $a < x$. -/
theorem complexRLDifferintegral_eq_div_iteratedDeriv {α : ℂ} (hα : 0 ≤ α.re)
    {a x : ℝ} (hax : a < x) (y : ℝ → ℂ) :
    let n : ℕ := ⌊α.re⌋₊ + 1
    complexRLDifferintegral α a x y =
      (Complex.Gamma ((n : ℂ) - α))⁻¹ *
        iteratedDeriv n
          (fun u : ℝ ↦ ∫ t : ℝ in a..u, y t / ((u - t : ℝ) : ℂ) ^ (α - (n : ℂ) + 1)) x := by
  intro n
  have hev : (fun u : ℝ ↦ complexRLIntegral (α - (n : ℂ)) a u y) =ᶠ[𝓝 x]
      fun u : ℝ ↦ (Complex.Gamma ((n : ℂ) - α))⁻¹ *
        ∫ t : ℝ in a..u, y t / ((u - t : ℝ) : ℂ) ^ (α - (n : ℂ) + 1) := by
    filter_upwards [Ioi_mem_nhds hax] with u hu
    have hdiv := complexRLIntegral_neg_eq_div ((n : ℂ) - α) hu.le y
    rw [neg_sub] at hdiv
    rw [hdiv]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 - ((n : ℂ) - α) = α - (n : ℂ) + 1 by ring]
  rw [complexRLDifferintegral_of_re_nonneg hα, hev.iteratedDeriv_eq,
    iteratedDeriv_const_mul_field (𝕜 := ℝ) (𝕜' := ℂ)]

/-- Order $0 < \alpha < 1$ specialization of the left-sided Riemann–Liouville derivative
(Definition 2, Eq. (5)) for $a < x$. -/
theorem complexRLDifferintegral_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {a x : ℝ} (hax : a < x) (y : ℝ → ℂ) :
    complexRLDifferintegral (α : ℂ) a x y =
      (Complex.Gamma (1 - (α : ℂ)))⁻¹ *
        deriv (fun u : ℝ ↦ ∫ t : ℝ in a..u, y t / ((u - t : ℝ) : ℂ) ^ (α : ℂ)) x := by
  have h0 : (0 : ℝ) ≤ (α : ℂ).re := by simpa using hα₀.le
  have hfloor : ⌊(α : ℂ).re⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa using hα₁)
  have h := complexRLDifferintegral_eq_div_iteratedDeriv h0 hax y
  dsimp only at h
  rw [hfloor, zero_add, iteratedDeriv_one] at h
  simpa using h

/-- Compatibility of `MeasureTheory.complexRLDifferintegral` with the real-order
`MeasureTheory.riemannLiouvilleDerivOrder` for $\alpha \ge 0$, $a < x$, and real-valued $f$. -/
theorem complexRLDifferintegral_ofReal_eq_riemannLiouvilleDerivOrder {α a x : ℝ}
    (hα : 0 ≤ α) (hax : a < x) (f : ℝ → ℝ) :
    complexRLDifferintegral (α : ℂ) a x (fun t ↦ (f t : ℂ)) =
      ((riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α a f x : ℝ) : ℂ) := by
  have hre : 0 ≤ (α : ℂ).re := by simpa using hα
  have hfloor : ⌊(α : ℂ).re⌋₊ = ⌊α⌋₊ := rfl
  rw [complexRLDifferintegral_of_re_nonneg hre, hfloor, riemannLiouvilleDerivOrder_def]
  set n : ℕ := ⌊α⌋₊ + 1
  have hev : (fun u : ℝ ↦ complexRLIntegral ((α : ℂ) - (n : ℂ)) a u (fun t ↦ (f t : ℂ))) =ᶠ[𝓝 x]
      fun u : ℝ ↦ ((riemannLiouvilleIntegral ((n : ℝ) - α) a f u : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hax] with u hu
    have hsub : (α : ℂ) - (n : ℂ) = -(((n : ℝ) - α : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, complexRLIntegral_neg_ofReal_eq hu.le f]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_ofReal_comp]

/-- Order $1 < \alpha < 2$ bridge between `MeasureTheory.complexRLDifferintegral` and
`MeasureTheory.riemannLiouvilleDerivOrder 2`. -/
theorem complexRLDifferintegral_ofReal_eq_riemannLiouvilleDerivOrder_two {α a x : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hax : a < x) (f : ℝ → ℝ) :
    complexRLDifferintegral (α : ℂ) a x (fun t ↦ (f t : ℂ)) =
      ((riemannLiouvilleDerivOrder 2 α a f x : ℝ) : ℂ) := by
  have h0 : 0 ≤ α := by linarith
  have hfloor : ⌊α⌋₊ = 1 :=
    (Nat.floor_eq_iff h0).mpr ⟨by norm_num; exact hα₁.le, by norm_num; exact hα₂⟩
  have h := complexRLDifferintegral_ofReal_eq_riemannLiouvilleDerivOrder h0 hax f
  simpa [hfloor] using h

/-- Order $0 < \alpha < 1$ bridge between `MeasureTheory.complexRLDifferintegral` and
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem complexRLDifferintegral_ofReal_eq_riemannLiouvilleDeriv {α a x : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hax : a < x) (f : ℝ → ℝ) :
    complexRLDifferintegral (α : ℂ) a x (fun t ↦ (f t : ℂ)) =
      ((riemannLiouvilleDeriv α a f x : ℝ) : ℂ) := by
  have hfloor : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα₁
  have h := complexRLDifferintegral_ofReal_eq_riemannLiouvilleDerivOrder hα₀.le hax f
  simpa [hfloor] using h

/-- Right-sided complex-order Riemann–Liouville fractional derivative (Definition 2, repaired
Eq. (4) with prefactor $1/\Gamma(n - \alpha)$ for $\mathrm{Re}(\alpha) \ge 0$,
$n = \lfloor \mathrm{Re}(\alpha) \rfloor_+ + 1$):
$(D_{x,b}^\alpha f)(x) = (-1)^n \frac{d^n}{dx^n} (I_{x,b}^{n - \alpha} f)(x)$. -/
@[expose] noncomputable def complexRLDerivRight (α : ℂ) (b x : ℝ) (f : ℝ → ℂ) : ℂ :=
  (-1 : ℂ) ^ (⌊α.re⌋₊ + 1) *
    iteratedDeriv (⌊α.re⌋₊ + 1)
      (fun u : ℝ ↦ complexRLIntegralRight (((⌊α.re⌋₊ + 1 : ℕ) : ℂ) - α) b u f) x

lemma complexRLDerivRight_def (α : ℂ) (b x : ℝ) (f : ℝ → ℂ) :
    complexRLDerivRight α b x f =
      (-1 : ℂ) ^ (⌊α.re⌋₊ + 1) *
        iteratedDeriv (⌊α.re⌋₊ + 1)
          (fun u : ℝ ↦ complexRLIntegralRight (((⌊α.re⌋₊ + 1 : ℕ) : ℂ) - α) b u f) x := rfl

/-- Reflection symmetry relating `complexRLDerivRight` to
`MeasureTheory.complexRLDifferintegral` for $\mathrm{Re}(\alpha) \ge 0$. -/
theorem complexRLDerivRight_eq_left_neg {α : ℂ} (hα : 0 ≤ α.re) (b x : ℝ) (f : ℝ → ℂ) :
    complexRLDerivRight α b x f = complexRLDifferintegral α (-b) (-x) (fun s ↦ f (-s)) := by
  rw [complexRLDerivRight_def, complexRLDifferintegral_of_re_nonneg hα]
  have hfun : (fun u : ℝ ↦ complexRLIntegralRight (((⌊α.re⌋₊ + 1 : ℕ) : ℂ) - α) b u f) =
      fun u : ℝ ↦ complexRLIntegral (α - ((⌊α.re⌋₊ + 1 : ℕ) : ℂ)) (-b) (-u)
        (fun s ↦ f (-s)) := by
    ext u
    rw [complexRLIntegralRight_eq_left_neg, neg_sub]
  rw [hfun, iteratedDeriv_comp_neg (⌊α.re⌋₊ + 1)
    (fun y ↦ complexRLIntegral (α - ((⌊α.re⌋₊ + 1 : ℕ) : ℂ)) (-b) y (fun s ↦ f (-s))) x]
  change (-1 : ℂ) ^ (⌊α.re⌋₊ + 1) * (((-1 : ℝ) ^ (⌊α.re⌋₊ + 1) : ℝ) •
      iteratedDeriv (⌊α.re⌋₊ + 1)
        (fun y ↦ complexRLIntegral (α - ((⌊α.re⌋₊ + 1 : ℕ) : ℂ)) (-b) y (fun s ↦ f (-s))) (-x)) =
    _
  rw [Complex.real_smul]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- Quotient-kernel iterated-derivative form of the right-sided complex-order Riemann–Liouville
fractional derivative (Definition 2, repaired Eq. (4) with prefactor $1/\Gamma(n - \alpha)$)
for $x < b$. -/
theorem complexRLDerivRight_eq_div_iteratedDeriv (α : ℂ)
    {x b : ℝ} (hxb : x < b) (y : ℝ → ℂ) :
    let n : ℕ := ⌊α.re⌋₊ + 1
    complexRLDerivRight α b x y =
      (Complex.Gamma ((n : ℂ) - α))⁻¹ * (-1 : ℂ) ^ n *
        iteratedDeriv n
          (fun u : ℝ ↦ ∫ t : ℝ in u..b, y t / ((t - u : ℝ) : ℂ) ^ (α - (n : ℂ) + 1)) x := by
  intro n
  have hev : (fun u : ℝ ↦ complexRLIntegralRight ((n : ℂ) - α) b u y) =ᶠ[𝓝 x]
      fun u : ℝ ↦ (Complex.Gamma ((n : ℂ) - α))⁻¹ *
        ∫ t : ℝ in u..b, y t / ((t - u : ℝ) : ℂ) ^ (α - (n : ℂ) + 1) := by
    filter_upwards [Iio_mem_nhds hxb] with u hu
    rw [complexRLIntegralRight_eq_div _ hu.le y]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 - ((n : ℂ) - α) = α - (n : ℂ) + 1 by ring]
  rw [complexRLDerivRight_def, hev.iteratedDeriv_eq,
    iteratedDeriv_const_mul_field (𝕜 := ℝ) (𝕜' := ℂ)]
  ring

/-- Order $0 < \alpha < 1$ specialization of the right-sided Riemann–Liouville derivative
(Definition 2, Eq. (6)) for $x < b$. -/
theorem complexRLDerivRight_of_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {x b : ℝ} (hxb : x < b) (y : ℝ → ℂ) :
    complexRLDerivRight (α : ℂ) b x y =
      -(Complex.Gamma (1 - (α : ℂ)))⁻¹ *
        deriv (fun u : ℝ ↦ ∫ t : ℝ in u..b, y t / ((t - u : ℝ) : ℂ) ^ (α : ℂ)) x := by
  have _ : (0 : ℝ) ≤ (α : ℂ).re := by simpa using hα₀.le
  have hfloor : ⌊(α : ℂ).re⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa using hα₁)
  have h := complexRLDerivRight_eq_div_iteratedDeriv (α : ℂ) hxb y
  dsimp only at h
  rw [hfloor, zero_add, iteratedDeriv_one] at h
  simpa [pow_one, mul_neg, neg_mul] using h

/-- Compatibility of `complexRLDerivRight` with the real-order
`MeasureTheory.riemannLiouvilleDerivRightOrder` for $\alpha \ge 0$, $x < b$, and real-valued $f$.
-/
theorem complexRLDerivRight_ofReal_eq_riemannLiouvilleDerivRightOrder {α x b : ℝ}
    (hα : 0 ≤ α) (hxb : x < b) (f : ℝ → ℝ) :
    complexRLDerivRight (α : ℂ) b x (fun t ↦ (f t : ℂ)) =
      ((riemannLiouvilleDerivRightOrder (⌊α⌋₊ + 1) α b f x : ℝ) : ℂ) := by
  have hre : 0 ≤ (α : ℂ).re := by simpa using hα
  rw [complexRLDerivRight_eq_left_neg hre,
    complexRLDifferintegral_ofReal_eq_riemannLiouvilleDerivOrder hα (neg_lt_neg hxb),
    riemannLiouvilleDerivRightOrder_eq_left_comp_sub (⌊α⌋₊ + 1) α (-b) b f x]
  simp only [neg_add_cancel, zero_sub]

/-- Complex-order power rule for the right-sided Riemann–Liouville fractional derivative:
for $\mathrm{Re}(\alpha) \ge 0$, $\mathrm{Re}(\gamma) > -1$, and $x < b$,
$(D_{x,b}^\alpha (t \mapsto (b - t)^\gamma))(x) =
\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma - \alpha + 1)} (b - x)^{\gamma - \alpha}$. -/
theorem complexRLDerivRight_sub_cpow {α γ : ℂ} (hα : 0 ≤ α.re)
    {x b : ℝ} (hγ : -1 < γ.re) (hxb : x < b) :
    complexRLDerivRight α b x (fun t : ℝ ↦ ((b - t : ℝ) : ℂ) ^ γ) =
      (Complex.Gamma (γ + 1) / Complex.Gamma (γ - α + 1)) * ((b - x : ℝ) : ℂ) ^ (γ - α) := by
  rw [complexRLDerivRight_eq_left_neg hα]
  have hfun : (fun s : ℝ ↦ ((b - (-s) : ℝ) : ℂ) ^ γ) =
      fun s : ℝ ↦ ((s - (-b) : ℝ) : ℂ) ^ γ := by
    ext s
    rw [sub_neg_eq_add, sub_neg_eq_add, add_comm]
  rw [hfun, complexRLDifferintegral_sub_cpow α hγ (neg_lt_neg hxb)]
  rw [sub_neg_eq_add, neg_add_eq_sub]

/-- Non-vacuity witness for complex-order left- and right-sided Riemann–Liouville integrals and
derivatives at a genuinely non-real order $\alpha = \frac{3}{2} + i \in \mathbb{C}$. -/
theorem witness_complexRL_nonreal :
    let α : ℂ := 3 / 2 + Complex.I
    let γ : ℂ := 2
    α.im ≠ 0 ∧ 0 < α.re ∧
      complexRLIntegral (-α) 0 1 (fun t : ℝ ↦ ((t - 0 : ℝ) : ℂ) ^ γ) =
        Complex.Gamma 3 / Complex.Gamma (3 + α) ∧
      complexRLIntegral (-α) 0 1 (fun t : ℝ ↦ ((t - 0 : ℝ) : ℂ) ^ γ) ≠ 0 ∧
      complexRLIntegralRight α 2 1 (fun t : ℝ ↦ ((2 - t : ℝ) : ℂ) ^ γ) =
        Complex.Gamma 3 / Complex.Gamma (3 + α) ∧
      complexRLIntegralRight α 2 1 (fun t : ℝ ↦ ((2 - t : ℝ) : ℂ) ^ γ) ≠ 0 ∧
      complexRLDifferintegral α 0 1 (fun t : ℝ ↦ ((t - 0 : ℝ) : ℂ) ^ γ) =
        Complex.Gamma 3 / Complex.Gamma (3 - α) ∧
      complexRLDifferintegral α 0 1 (fun t : ℝ ↦ ((t - 0 : ℝ) : ℂ) ^ γ) ≠ 0 ∧
      complexRLDerivRight α 2 1 (fun t : ℝ ↦ ((2 - t : ℝ) : ℂ) ^ γ) =
        Complex.Gamma 3 / Complex.Gamma (3 - α) ∧
      complexRLDerivRight α 2 1 (fun t : ℝ ↦ ((2 - t : ℝ) : ℂ) ^ γ) ≠ 0 := by
  intro α γ
  have him : α.im ≠ 0 := by simp [α]
  have hre : 0 < α.re := by norm_num [α]
  have hγ : -1 < γ.re := by norm_num [γ]
  have hG3 : Complex.Gamma (3 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ by
      have hre3 := congrArg Complex.re h
      norm_num at hre3
      linarith
  have hGadd : Complex.Gamma (3 + α) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ by
      have him3 := congrArg Complex.im h
      simp [α] at him3
  have hGsub : Complex.Gamma (3 - α) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ by
      have him3 := congrArg Complex.im h
      simp [α] at him3
  have hI_l : complexRLIntegral (-α) 0 1 (fun t : ℝ ↦ ((t - 0 : ℝ) : ℂ) ^ γ) =
      Complex.Gamma 3 / Complex.Gamma (3 + α) := by
    rw [complexRLIntegral_neg_sub_cpow hre hγ (by norm_num)]
    simp only [γ, sub_zero, Complex.ofReal_one, Complex.one_cpow, mul_one]
    rw [show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) + α + 1 = 3 + α by ring]
  have hI_r : complexRLIntegralRight α 2 1 (fun t : ℝ ↦ ((2 - t : ℝ) : ℂ) ^ γ) =
      Complex.Gamma 3 / Complex.Gamma (3 + α) := by
    rw [complexRLIntegralRight_sub_cpow hre hγ (by norm_num)]
    simp only [γ]
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Complex.ofReal_one, Complex.one_cpow, mul_one,
      show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) + α + 1 = 3 + α by ring]
  have hD_l : complexRLDifferintegral α 0 1 (fun t : ℝ ↦ ((t - 0 : ℝ) : ℂ) ^ γ) =
      Complex.Gamma 3 / Complex.Gamma (3 - α) := by
    rw [complexRLDifferintegral_sub_cpow α hγ (by norm_num)]
    simp only [γ, sub_zero, Complex.ofReal_one, Complex.one_cpow, mul_one]
    rw [show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) - α + 1 = 3 - α by ring]
  have hD_r : complexRLDerivRight α 2 1 (fun t : ℝ ↦ ((2 - t : ℝ) : ℂ) ^ γ) =
      Complex.Gamma 3 / Complex.Gamma (3 - α) := by
    rw [complexRLDerivRight_sub_cpow hre.le hγ (by norm_num)]
    simp only [γ]
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Complex.ofReal_one, Complex.one_cpow, mul_one,
      show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) - α + 1 = 3 - α by ring]
  exact ⟨him, hre, hI_l, hI_l ▸ div_ne_zero hG3 hGadd, hI_r, hI_r ▸ div_ne_zero hG3 hGadd,
    hD_l, hD_l ▸ div_ne_zero hG3 hGsub, hD_r, hD_r ▸ div_ne_zero hG3 hGsub⟩

end ComplexRiemannLiouville

end Papers.arxiv_2311_02993
