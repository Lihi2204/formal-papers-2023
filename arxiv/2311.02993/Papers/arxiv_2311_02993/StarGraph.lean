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

public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith

/-!
# Metric Star Graphs, Vertex Boundary Conditions, and Power-Law Fractional Calculus

Constructs the finite metric star graph on `MetricGraph (Option ι) ι Empty` with central branched
vertex `none`, outer leaf vertices `some j`, and bounded edges `j : ι` of positive lengths `L j`,
together with:
- combinatorial connectedness, compactness, finiteness, and tree structure;
- glued weighted fields on the metric-graph point carrier via `MetricGraph.mkFun`;
- weighted continuity, generalized Kirchhoff, and end-of-bond boundary conditions;
- left-sided Riemann–Liouville fractional integral/derivative identities and weighted-space
  membership for power-law bond profiles $x \mapsto A x^{\gamma - 1}$.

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
  `Papers.arxiv_2311_02993.contDiffAt_riemannLiouvilleIntegral_two_sub_rpow`: power-law
  fractional calculus lemmas.

## Source correspondence

- `main.tex` (arXiv:2311.02993):
  - Section 2 (`\label{rli1}`–`\label{rlfdf2}`): uses `MeasureTheory.riemannLiouvilleIntegral`,
    `MeasureTheory.riemannLiouvilleDeriv`, and `MeasureTheory.riemannLiouvilleDerivOrder`.
  - Section 3:
    `starMetricGraph`, `HasWeightContinuity`, `HasGeneralizedKirchhoffFlux`,
    `HasGeneralizedKirchhoffFluxThree`, `HasEndOfBondZero`.
  - Section 4: `HasEndOfBondDerivZero`.
  - Section 6: arbitrary index type `ι` for `N`-bond star graphs.

## Formalization Notes

See `README.md#formalization-notes` for Definition 2's $\Gamma(1-\alpha)$ prefactor
discrepancy and Section 3's $\lambda \neq 0$ vs
$\lambda_j > 0$ requirement.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_02993

section MetricStarGraph

variable {ι : Type*}

/-- Finite-bond metric star graph on `MetricGraph (Option ι) ι Empty`: each bond `j : ι` has
positive length `L j`, starts at the outer end `some j` (`x = 0`), and terminates at the central
branched vertex `none` (`x = L j`). -/
def starMetricGraph (L : ι → ℝ) (hL : ∀ j, 0 < L j) : MetricGraph (Option ι) ι Empty :=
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
def HasWeightContinuity (m L lam : ι → ℝ) (y : ι → ℝ → ℝ) : Prop :=
  ∀ j k : ι, (lam j) ^ (1 / (m j - 1)) * y j (L j) = (lam k) ^ (1 / (m k - 1)) * y k (L k)

@[simp, grind =] theorem hasWeightContinuity_iff (m L lam : ι → ℝ) (y : ι → ℝ → ℝ) :
    HasWeightContinuity m L lam y ↔
      ∀ j k : ι, (lam j) ^ (1 / (m j - 1)) * y j (L j) =
        (lam k) ^ (1 / (m k - 1)) * y k (L k) := Iff.rfl

/-- Given bond profiles `y : ι → ℝ → ℝ` and a central vertex value `v₀`, glues the weighted
profiles $x \mapsto \lambda_j^{1/(m_j-1)} y_j(x)$ onto `(starMetricGraph L hL).Point` via
`MetricGraph.mkFun`. -/
noncomputable def gluedWeightedField (L : ι → ℝ) (hL : ∀ j, 0 < L j) (m lam : ι → ℝ)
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
def HasGeneralizedKirchhoffFlux [Fintype ι] [DecidableEq ι] (j₀ : ι) (α : ℝ)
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
def HasGeneralizedKirchhoffFluxThree (α : ℝ) (m L lam : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) : Prop :=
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
def HasEndOfBondZero (α : ℝ) (y : ι → ℝ → ℝ) : Prop :=
  (∀ j : ι, ∀ᶠ x in 𝓝[>] 0, RiemannLiouvilleIntegrable (2 - α) 0 (y j) x) ∧
  (∀ j : ι, Tendsto (riemannLiouvilleIntegral (2 - α) 0 (y j)) (𝓝[>] 0) (𝓝 0))

@[simp, grind =] theorem hasEndOfBondZero_iff (α : ℝ) (y : ι → ℝ → ℝ) :
    HasEndOfBondZero α y ↔
      (∀ j : ι, ∀ᶠ x in 𝓝[>] 0, RiemannLiouvilleIntegrable (2 - α) 0 (y j) x) ∧
      (∀ j : ι, Tendsto (riemannLiouvilleIntegral (2 - α) 0 (y j)) (𝓝[>] 0) (𝓝 0)) := Iff.rfl

/-- End-of-bond derivative limit condition: on every bond `j`, $I_{0,x}^{2 - \alpha} y_j$ is
integrable and differentiable near $+0$ and $(D_{0,x}^{\alpha - 1} y_j)(+0) = 0$. -/
def HasEndOfBondDerivZero (α : ℝ) (y : ι → ℝ → ℝ) : Prop :=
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

end Papers.arxiv_2311_02993
