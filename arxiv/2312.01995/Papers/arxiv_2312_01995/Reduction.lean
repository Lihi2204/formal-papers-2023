module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Yolanda Hinojosa, Victor
   Zavala, "The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach",
   arXiv:2312.01995, https://arxiv.org/abs/2312.01995. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2312_01995.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable-Reduction Dominance (Lemma 3.1) and Reduced MILP Model $(W2BLP)$

This module formalizes the variable-reduction result (Lemma 3.1) and the resulting one-index
gas-injection MILP formulation $(W2BLP)$ from Section 3 of Víctor Blanco, Yolanda Hinojosa, and
Victor Zavala, *The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach*,
`arXiv:2312.01995`.

Because biomethane flows from anaerobic digesters (`P₂`) to gas pipeline network injection points
(`I`) incur zero unit transportation cost and enter the model only through pipeline installation
costs `g_{jℓ}` in the budget constraint, each active digester `j ∈ P₂` can route all of its
injected biomethane exclusively through a minimum-cost injection point
$\ell(j) \in \arg\min_{\ell \in I} g_{j\ell}$ without increasing set-up cost or altering
transportation cost.

## Main declarations

- `LogisticsNetwork.cheapestInjection`, `LogisticsNetwork.minInjectionCost`: selection of a
  minimum-cost injection point $\ell(j) \in \arg\min_{\ell \in I} g_{j\ell}$ and minimal pipeline
  set-up cost $g_j = g_{j,\ell(j)}$ for each $j \in P_2$.
- `FullPlan.redirectInjection`: single-digester redirection map concentrating pipeline selection
  and gas injection at $\ell(j_0)$.
- `LogisticsNetwork.IsFeasible.setupCost_redirectInjection_le`,
  `LogisticsNetwork.IsFeasible.redirectInjection`,
  `LogisticsNetwork.IsOptimal.exists_single_injection`: formalization of Lemma 3.1.
- `ReducedPlan`, `LogisticsNetwork.reducedSetupCost`, `LogisticsNetwork.reducedTransportCost`,
  `LogisticsNetwork.IsReducedFeasible`, `LogisticsNetwork.IsReducedOptimal`: one-index reduced
  MILP formulation $(W2BLP)$ with constraints \eqref{con:setupB}–\eqref{con:x5-z2B}.
- `LogisticsNetwork.IsReducedFeasible.gpn_injection_lower_bound`: implied minimum gas injection
  bound \eqref{flow:qB} in the reduced formulation.
- `ReducedPlan.embed`, `FullPlan.project`, `LogisticsNetwork.feasible_iff_reducedFeasible`,
  `LogisticsNetwork.isReducedOptimal_iff_isOptimal_embed`,
  `LogisticsNetwork.IsOptimal.exists_isReducedOptimal`: exact feasibility and optimality
  equivalence between $(W2BLP)_0$ and the reduced model $(W2BLP)$.

## Source correspondence

Compiled source `W2BLP_Arxiv.tex` (`arXiv:2312.01995`):

- Lemma 3.1 (lines 433–444): `LogisticsNetwork.IsOptimal.exists_single_injection` (together with
  `LogisticsNetwork.IsFeasible.redirectInjection` and
  `LogisticsNetwork.IsFeasible.setupCost_redirectInjection_le`).
- Equations \eqref{con:setupB}, \eqref{flow:3B}, \eqref{flow:qB}, \eqref{con:x5-z2B}
  (lines 463–469): `LogisticsNetwork.reducedSetupCost`, `LogisticsNetwork.IsReducedFeasible`,
  and `LogisticsNetwork.IsReducedFeasible.gpn_injection_lower_bound`.
- Model reduction equivalence (lines 446–470): `LogisticsNetwork.feasible_iff_reducedFeasible`,
  `LogisticsNetwork.isReducedOptimal_iff_isOptimal_embed`, and
  `LogisticsNetwork.IsOptimal.exists_isReducedOptimal`.

## Formalization Notes

In Lemma 3.1 (`W2BLP_Arxiv.tex`, line 434), the index set for `j` is written `j \in P` rather
than `j \in P_2`; we use `j : P₂`. In line 462, the reduced model listing omits explicit mention
of the one-index form of \eqref{flow:q}, which is retained in `IsReducedFeasible` and implies
\eqref{flow:qB} (`IsReducedFeasible.gpn_injection_lower_bound`).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01995

open Optimization

section CheapestInjection

variable {N P₁ P₂ P₃ I C : Type*}
variable [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C]

/-- Choice of a minimum-cost GPN injection point `ℓ(j) ∈ argmin_{ℓ ∈ I} g_{jℓ}` for anaerobic
digester `j ∈ P₂`. -/
noncomputable def LogisticsNetwork.cheapestInjection [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j : P₂) : I :=
  (Finset.exists_min_image Finset.univ (net.g j) Finset.univ_nonempty).choose

/-- Minimality property of `LogisticsNetwork.cheapestInjection`. -/
theorem LogisticsNetwork.cheapestInjection_le [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j : P₂) (ℓ : I) :
    net.g j (net.cheapestInjection j) ≤ net.g j ℓ :=
  (Finset.exists_min_image Finset.univ (net.g j) Finset.univ_nonempty).choose_spec.2
    ℓ (Finset.mem_univ ℓ)

/-- Minimal pipeline installation cost `g_j = g_{j, ℓ(j)}` from AD plant `j ∈ P₂` to the GPN. -/
noncomputable def LogisticsNetwork.minInjectionCost [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j : P₂) : ℝ :=
  net.g j (net.cheapestInjection j)

lemma LogisticsNetwork.minInjectionCost_def [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j : P₂) :
    net.minInjectionCost j = net.g j (net.cheapestInjection j) :=
  rfl

theorem LogisticsNetwork.minInjectionCost_le [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j : P₂) (ℓ : I) :
    net.minInjectionCost j ≤ net.g j ℓ :=
  net.cheapestInjection_le j ℓ

theorem LogisticsNetwork.minInjectionCost_nonneg [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j : P₂) :
    0 ≤ net.minInjectionCost j :=
  net.g_nonneg j (net.cheapestInjection j)

end CheapestInjection

section LemmaThreeOne

variable {N P₁ P₂ P₃ I C : Type*}
variable [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C]

/-- Redirect all GPN pipeline connections and biomethane flows at anaerobic digester `j₀ ∈ P₂` to
its cheapest injection point `ℓ(j₀) = net.cheapestInjection j₀`, leaving all other variables
unchanged. -/
noncomputable def FullPlan.redirectInjection [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) :
    FullPlan N P₁ P₂ P₃ I C where
  y₁ := sol.y₁
  y₂ := sol.y₂
  y₃ := sol.y₃
  z := sol.z
  t := fun j ℓ ↦ if j = j₀ then (if ℓ = net.cheapestInjection j₀ then 1 else 0) else sol.t j ℓ
  x₁ := sol.x₁
  x₂ := sol.x₂
  x₃ := sol.x₃
  xI := fun j ℓ ↦
    if j = j₀ then (if ℓ = net.cheapestInjection j₀ then ∑ ℓ', sol.xI j₀ ℓ' else 0) else sol.xI j ℓ
  xN := sol.xN
  xC := sol.xC

@[simp]
lemma FullPlan.redirectInjection_y₂ [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) :
    (sol.redirectInjection net j₀).y₂ = sol.y₂ :=
  rfl

@[simp]
lemma FullPlan.redirectInjection_t_self_cheapest [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) :
    (sol.redirectInjection net j₀).t j₀ (net.cheapestInjection j₀) = 1 := by
  simp [redirectInjection]

@[simp]
lemma FullPlan.redirectInjection_t_self_of_ne [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) {ℓ : I}
    (hℓ : ℓ ≠ net.cheapestInjection j₀) :
    (sol.redirectInjection net j₀).t j₀ ℓ = 0 := by
  simp [redirectInjection, hℓ]

@[simp]
lemma FullPlan.redirectInjection_t_of_ne [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) {j j₀ : P₂}
    (hj : j ≠ j₀) (ℓ : I) :
    (sol.redirectInjection net j₀).t j ℓ = sol.t j ℓ := by
  simp [redirectInjection, hj]

@[simp]
lemma FullPlan.redirectInjection_xI_self_cheapest [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) :
    (sol.redirectInjection net j₀).xI j₀ (net.cheapestInjection j₀) = ∑ ℓ', sol.xI j₀ ℓ' := by
  simp [redirectInjection]

@[simp]
lemma FullPlan.redirectInjection_xI_self_of_ne [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) {ℓ : I}
    (hℓ : ℓ ≠ net.cheapestInjection j₀) :
    (sol.redirectInjection net j₀).xI j₀ ℓ = 0 := by
  simp [redirectInjection, hℓ]

@[simp]
lemma FullPlan.redirectInjection_xI_of_ne [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) {j j₀ : P₂}
    (hj : j ≠ j₀) (ℓ : I) :
    (sol.redirectInjection net j₀).xI j ℓ = sol.xI j ℓ := by
  simp [redirectInjection, hj]

@[simp]
lemma LogisticsNetwork.transportCost_redirectInjection [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (sol : FullPlan N P₁ P₂ P₃ I C) (j₀ : P₂) :
    net.transportCost (sol.redirectInjection net j₀) = net.transportCost sol :=
  rfl

lemma FullPlan.sum_redirectInjection_xI_self [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) :
    ∑ ℓ, (sol.redirectInjection net j₀).xI j₀ ℓ = ∑ ℓ, sol.xI j₀ ℓ := by
  simp [redirectInjection]

lemma FullPlan.sum_g_mul_redirectInjection_t_self [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    (sol : FullPlan N P₁ P₂ P₃ I C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) (j₀ : P₂) :
    ∑ ℓ, net.g j₀ ℓ * (sol.redirectInjection net j₀).t j₀ ℓ = net.minInjectionCost j₀ := by
  simp [redirectInjection, LogisticsNetwork.minInjectionCost]

/-- Redirecting an active AD-to-GPN link at `j₀` to `net.cheapestInjection j₀` does not increase
total installation set-up cost. -/
theorem LogisticsNetwork.IsFeasible.setupCost_redirectInjection_le
    [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}
    (h : net.IsFeasible sol) {j₀ : P₂} (ht : ∃ ℓ₀, sol.t j₀ ℓ₀ = 1) :
    net.setupCost (sol.redirectInjection net j₀) ≤ net.setupCost sol := by
  rcases ht with ⟨ℓ₀, hℓ₀⟩
  have hrow : net.minInjectionCost j₀ ≤ ∑ ℓ, net.g j₀ ℓ * sol.t j₀ ℓ := by
    have hsingle : net.g j₀ ℓ₀ * sol.t j₀ ℓ₀ ≤ ∑ ℓ, net.g j₀ ℓ * sol.t j₀ ℓ :=
      Finset.single_le_sum (fun ℓ _ ↦ mul_nonneg (net.g_nonneg j₀ ℓ) (h.t_binary j₀ ℓ).nonneg)
        (Finset.mem_univ ℓ₀)
    rw [hℓ₀, mul_one] at hsingle
    exact le_trans (net.minInjectionCost_le j₀ ℓ₀) hsingle
  have hsum_t :
      ∑ j, ∑ ℓ, net.g j ℓ * (sol.redirectInjection net j₀).t j ℓ ≤
        ∑ j, ∑ ℓ, net.g j ℓ * sol.t j ℓ := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      rw [sol.sum_g_mul_redirectInjection_t_self net j]
      exact hrow
    · simp [hj]
  rw [LogisticsNetwork.setupCost_def, LogisticsNetwork.setupCost_def]
  dsimp only [FullPlan.redirectInjection_y₂]
  have hy1 : (sol.redirectInjection net j₀).y₁ = sol.y₁ := rfl
  have hy3 : (sol.redirectInjection net j₀).y₃ = sol.y₃ := rfl
  have hz : (sol.redirectInjection net j₀).z = sol.z := rfl
  rw [hy1, hy3, hz]
  linarith

/-- Redirecting an active AD-to-GPN link at `j₀` preserves feasibility in $(W2BLP)_0$. -/
theorem LogisticsNetwork.IsFeasible.redirectInjection
    [DecidableEq P₂] [DecidableEq I] [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}
    (h : net.IsFeasible sol) {j₀ : P₂} (ht : ∃ ℓ₀, sol.t j₀ ℓ₀ = 1) :
    net.IsFeasible (sol.redirectInjection net j₀) := by
  rcases ht with ⟨ℓ₀, hℓ₀⟩
  have hy2_one : (1 : ℝ) ≤ sol.y₂ j₀ := by
    simpa [hℓ₀] using h.gpn_link_open_ad j₀ ℓ₀
  have hsum_xI : ∀ j, ∑ ℓ, (sol.redirectInjection net j₀).xI j ℓ = ∑ ℓ, sol.xI j ℓ := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      exact sol.sum_redirectInjection_xI_self net j
    · simp [hj]
  have hsum_all_xI :
      ∑ j, ∑ ℓ, (sol.redirectInjection net j₀).xI j ℓ = ∑ j, ∑ ℓ, sol.xI j ℓ :=
    Finset.sum_congr rfl fun j _ ↦ hsum_xI j
  refine ⟨le_trans (h.setupCost_redirectInjection_le ⟨ℓ₀, hℓ₀⟩) h.setupCost_le,
    h.flow_pt, ?_, h.flow_ad_fertilizer, h.flow_bl, h.ws_supply_le, h.ws_total_collected_ge, ?_,
    h.ec_demand_le, h.ec_share_eq, h.ws_fertilizer_share_eq, h.pt_capacity_le, h.ad_capacity_le,
    h.bl_link_capacity_le, ?_, h.bl_link_open_bl, h.bl_link_open_ad, ?_, h.y₁_binary,
    h.y₂_binary, h.y₃_binary, h.z_binary, ?_, h.x₁_nonneg, h.x₂_nonneg, h.x₃_nonneg, ?_,
    h.xN_nonneg, h.xC_nonneg⟩
  · intro j
    rw [hsum_xI]
    exact h.flow_ad_biomethane j
  · rw [hsum_all_xI]
    exact h.gpn_injection_share_ge
  · intro j ℓ
    by_cases hj : j = j₀
    · subst hj
      by_cases hℓ : ℓ = net.cheapestInjection j
      · subst hℓ
        simp only [FullPlan.redirectInjection_xI_self_cheapest,
          FullPlan.redirectInjection_t_self_cheapest, mul_one]
        exact h.sum_xI_row_le j
      · simp [hℓ]
    · simp [hj, h.gpn_link_capacity_le j ℓ]
  · intro j ℓ
    rw [FullPlan.redirectInjection_y₂]
    by_cases hj : j = j₀
    · subst hj
      by_cases hℓ : ℓ = net.cheapestInjection j
      · subst hℓ
        simpa using hy2_one
      · simp [hℓ, (h.y₂_binary j).nonneg]
    · simp [hj, h.gpn_link_open_ad j ℓ]
  · intro j ℓ
    by_cases hj : j = j₀
    · subst hj
      by_cases hℓ : ℓ = net.cheapestInjection j
      · subst hℓ
        simp
      · simp [hℓ]
    · simpa [hj] using h.t_binary j ℓ
  · intro j ℓ
    by_cases hj : j = j₀
    · subst hj
      by_cases hℓ : ℓ = net.cheapestInjection j
      · subst hℓ
        simp only [FullPlan.redirectInjection_xI_self_cheapest]
        exact Finset.sum_nonneg fun ℓ' _ ↦ h.xI_nonneg j ℓ'
      · simp [hℓ]
    · simp [hj, h.xI_nonneg j ℓ]

/-- **Lemma 3.1**: Let `sol` be an optimal solution of $(W2BLP)_0$. If `sol.t j₀ ℓ₀ = 1` for some
`j₀ ∈ P₂` and `ℓ₀ ∈ I`, then there exists an optimal solution `sol'` of $(W2BLP)_0$ matching
`sol` outside `(t, xI)` such that `sol'.t j₀ (ℓ(j₀)) = 1`,
`sol'.xI j₀ (ℓ(j₀)) = ∑_{ℓ ∈ I} sol.xI j₀ ℓ`, `sol'.t j₀ ℓ = 0` and `sol'.xI j₀ ℓ = 0` for all
`ℓ ≠ ℓ(j₀)`, and `net.setupCost sol' ≤ net.setupCost sol`. -/
theorem LogisticsNetwork.IsOptimal.exists_single_injection
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}
    (hopt : net.IsOptimal sol) {j₀ : P₂} {ℓ₀ : I} (ht : sol.t j₀ ℓ₀ = 1) :
    have : Nonempty I := ⟨ℓ₀⟩
    ∃ sol' : FullPlan N P₁ P₂ P₃ I C,
      sol'.y₁ = sol.y₁ ∧
      sol'.y₂ = sol.y₂ ∧
      sol'.y₃ = sol.y₃ ∧
      sol'.z = sol.z ∧
      sol'.x₁ = sol.x₁ ∧
      sol'.x₂ = sol.x₂ ∧
      sol'.x₃ = sol.x₃ ∧
      sol'.xN = sol.xN ∧
      sol'.xC = sol.xC ∧
      sol'.t j₀ (net.cheapestInjection j₀) = 1 ∧
      sol'.xI j₀ (net.cheapestInjection j₀) = ∑ ℓ, sol.xI j₀ ℓ ∧
      (∀ ℓ ≠ net.cheapestInjection j₀, sol'.t j₀ ℓ = 0 ∧ sol'.xI j₀ ℓ = 0) ∧
      net.setupCost sol' ≤ net.setupCost sol ∧
      net.IsOptimal sol' := by
  classical
  have : Nonempty I := ⟨ℓ₀⟩
  let sol' := sol.redirectInjection net j₀
  have hfeas' : net.IsFeasible sol' := hopt.isFeasible.redirectInjection ⟨ℓ₀, ht⟩
  have hopt' : net.IsOptimal sol' := by
    refine ⟨hfeas', fun s hs ↦ ?_⟩
    rw [net.transportCost_redirectInjection]
    exact hopt.le_transportCost hs
  refine ⟨sol', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    sol.redirectInjection_t_self_cheapest net j₀,
    sol.redirectInjection_xI_self_cheapest net j₀,
    fun ℓ hℓ ↦ ⟨sol.redirectInjection_t_self_of_ne net j₀ hℓ,
      sol.redirectInjection_xI_self_of_ne net j₀ hℓ⟩,
    hopt.isFeasible.setupCost_redirectInjection_le ⟨ℓ₀, ht⟩, hopt'⟩

end LemmaThreeOne

section ReducedModel

variable {N P₁ P₂ P₃ I C : Type*}
variable [Fintype N] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype I] [Fintype C]

/-- Decision variables for the reduced MILP formulation $(W2BLP)$, replacing the two-index
variables `(t_{jℓ}, x^I_{jℓ})` with one-index variables `(t_j, x^I_j)` indexed by `j ∈ P₂`. -/
@[ext]
structure ReducedPlan (N P₁ P₂ P₃ C : Type*) where
  /-- Binary indicator for opening PT plant `j ∈ P₁`. -/
  y₁ : P₁ → ℝ
  /-- Binary indicator for opening AD plant `j ∈ P₂`. -/
  y₂ : P₂ → ℝ
  /-- Binary indicator for opening BL plant `j ∈ P₃`. -/
  y₃ : P₃ → ℝ
  /-- Binary indicator for building a pipeline between AD plant `j ∈ P₂` and BL plant `k ∈ P₃`. -/
  z : P₂ → P₃ → ℝ
  /-- Binary indicator for building a pipeline from AD plant `j ∈ P₂` to its cheapest GPN
  injection point `ℓ(j)`. -/
  t : P₂ → ℝ
  /-- Amount of waste delivered from WS `i ∈ N` to PT plant `j ∈ P₁`. -/
  x₁ : N → P₁ → ℝ
  /-- Amount of DOW delivered from PT plant `j ∈ P₁` to AD plant `k ∈ P₂`. -/
  x₂ : P₁ → P₂ → ℝ
  /-- Amount of biomethane delivered from AD plant `j ∈ P₂` to BL plant `k ∈ P₃`. -/
  x₃ : P₂ → P₃ → ℝ
  /-- Amount of biomethane delivered from AD plant `j ∈ P₂` to its cheapest GPN injection point. -/
  xI : P₂ → ℝ
  /-- Amount of digester solid delivered from AD plant `j ∈ P₂` to WS `i ∈ N`. -/
  xN : P₂ → N → ℝ
  /-- Amount of LNG delivered from BL plant `j ∈ P₃` to EC `ℓ ∈ C`. -/
  xC : P₃ → C → ℝ

/-- Installation set-up cost in the reduced MILP model $(W2BLP)$ (LHS of \eqref{con:setupB}). -/
noncomputable def LogisticsNetwork.reducedSetupCost [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (sol : ReducedPlan N P₁ P₂ P₃ C) : ℝ :=
  ∑ j, net.f₁ j * sol.y₁ j + ∑ j, net.f₂ j * sol.y₂ j + ∑ j, net.f₃ j * sol.y₃ j +
    ∑ j, ∑ k, net.h j k * sol.z j k + ∑ j, net.minInjectionCost j * sol.t j

/-- Transportation cost objective in the reduced MILP model $(W2BLP)$. -/
def LogisticsNetwork.reducedTransportCost (net : LogisticsNetwork N P₁ P₂ P₃ I C)
    (sol : ReducedPlan N P₁ P₂ P₃ C) : ℝ :=
  ∑ i, ∑ j, net.c₁ i j * sol.x₁ i j + ∑ j, ∑ k, net.c₂ j k * sol.x₂ j k +
    ∑ j, ∑ i, net.cN j i * sol.xN j i + ∑ j, ∑ ℓ, net.cC j ℓ * sol.xC j ℓ

/-- Feasibility of a one-index plan `sol` in the reduced MILP formulation $(W2BLP)$. -/
def LogisticsNetwork.IsReducedFeasible [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (sol : ReducedPlan N P₁ P₂ P₃ C) : Prop :=
  net.reducedSetupCost sol ≤ net.B ∧
  (∀ j, ∑ k, sol.x₂ j k = net.δ * ∑ i, sol.x₁ i j) ∧
  (∀ j, ∑ k, sol.x₃ j k + sol.xI j = net.γ₁ * ∑ k, sol.x₂ k j) ∧
  (∀ j, ∑ i, sol.xN j i = net.γ₂ * ∑ k, sol.x₂ k j) ∧
  (∀ j, ∑ ℓ, sol.xC j ℓ = net.β * ∑ k, sol.x₃ k j) ∧
  (∀ i, ∑ j, sol.x₁ i j ≤ net.w i) ∧
  (net.p * net.totalWaste ≤ ∑ i, ∑ j, sol.x₁ i j) ∧
  (net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j ≤ ∑ j, sol.xI j) ∧
  (∀ ℓ, ∑ j, sol.xC j ℓ ≤ net.D ℓ) ∧
  (∀ ℓ, ∑ k, sol.xC k ℓ = net.α ℓ * net.β * ∑ j, ∑ k, sol.x₃ j k) ∧
  (∀ i, ∑ j, sol.xN j i = net.R i * net.γ₂ * ∑ j, ∑ k, sol.x₂ j k) ∧
  (∀ j, ∑ i, sol.x₁ i j ≤ net.p * net.totalWaste * sol.y₁ j) ∧
  (∀ j, ∑ k, sol.x₂ k j ≤ net.p * net.δ * net.totalWaste * sol.y₂ j) ∧
  (∀ j k, sol.x₃ j k ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.z j k) ∧
  (∀ j, sol.xI j ≤ net.p * net.δ * net.γ₁ * net.totalWaste * sol.t j) ∧
  (∀ j k, sol.z j k ≤ sol.y₃ k) ∧
  (∀ j k, sol.z j k ≤ sol.y₂ j) ∧
  (∀ j, sol.t j ≤ sol.y₂ j) ∧
  (∀ j, IsBinary (sol.y₁ j)) ∧
  (∀ j, IsBinary (sol.y₂ j)) ∧
  (∀ j, IsBinary (sol.y₃ j)) ∧
  (∀ j k, IsBinary (sol.z j k)) ∧
  (∀ j, IsBinary (sol.t j)) ∧
  (∀ i j, 0 ≤ sol.x₁ i j) ∧
  (∀ j k, 0 ≤ sol.x₂ j k) ∧
  (∀ j k, 0 ≤ sol.x₃ j k) ∧
  (∀ j, 0 ≤ sol.xI j) ∧
  (∀ j i, 0 ≤ sol.xN j i) ∧
  (∀ j ℓ, 0 ≤ sol.xC j ℓ)

/-- Global optimality of a one-index plan `sol` in the reduced MILP formulation $(W2BLP)$. -/
def LogisticsNetwork.IsReducedOptimal [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (sol : ReducedPlan N P₁ P₂ P₃ C) : Prop :=
  net.IsReducedFeasible sol ∧
    ∀ sol', net.IsReducedFeasible sol' →
      net.reducedTransportCost sol ≤ net.reducedTransportCost sol'

/-- Implied lower bound \eqref{flow:qB} on total gas network injection in the reduced model. -/
theorem LogisticsNetwork.IsReducedFeasible.gpn_injection_lower_bound [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : ReducedPlan N P₁ P₂ P₃ C}
    (h : net.IsReducedFeasible sol) :
    net.p * net.q * net.δ * net.γ₁ * net.totalWaste ≤ ∑ j, sol.xI j := by
  have hdow : ∑ j, ∑ k, sol.x₂ j k = net.δ * ∑ i, ∑ j, sol.x₁ i j := by
    calc
      ∑ j, ∑ k, sol.x₂ j k = ∑ j, net.δ * ∑ i, sol.x₁ i j :=
        Finset.sum_congr rfl fun j _ ↦ h.2.1 j
      _ = net.δ * ∑ j, ∑ i, sol.x₁ i j := by rw [← Finset.mul_sum]
      _ = net.δ * ∑ i, ∑ j, sol.x₁ i j := by rw [Finset.sum_comm]
  have hq : 0 ≤ net.q * net.γ₁ * net.δ := by
    have hq0 := le_of_lt net.q_pos
    have hγ0 := le_of_lt net.γ₁_pos
    have hδ0 := le_of_lt net.δ_pos
    positivity
  have h1 : net.p * net.q * net.δ * net.γ₁ * net.totalWaste =
      (net.q * net.γ₁ * net.δ) * (net.p * net.totalWaste) := by ring
  have h2 : net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j =
      (net.q * net.γ₁ * net.δ) * ∑ i, ∑ j, sol.x₁ i j := by
    rw [hdow]
    ring
  calc
    net.p * net.q * net.δ * net.γ₁ * net.totalWaste
        = (net.q * net.γ₁ * net.δ) * (net.p * net.totalWaste) := h1
    _ ≤ (net.q * net.γ₁ * net.δ) * ∑ i, ∑ j, sol.x₁ i j :=
      mul_le_mul_of_nonneg_left h.2.2.2.2.2.2.1 hq
    _ = net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j := h2.symm
    _ ≤ ∑ j, sol.xI j := h.2.2.2.2.2.2.2.1

/-- Lift a one-index plan of $(W2BLP)$ to a two-index plan of $(W2BLP)_0$ by routing each AD
plant `j` to `net.cheapestInjection j`. -/
noncomputable def ReducedPlan.embed [DecidableEq I] [Nonempty I]
    (rsol : ReducedPlan N P₁ P₂ P₃ C) (net : LogisticsNetwork N P₁ P₂ P₃ I C) :
    FullPlan N P₁ P₂ P₃ I C where
  y₁ := rsol.y₁
  y₂ := rsol.y₂
  y₃ := rsol.y₃
  z := rsol.z
  t := fun j ℓ ↦ if ℓ = net.cheapestInjection j then rsol.t j else 0
  x₁ := rsol.x₁
  x₂ := rsol.x₂
  x₃ := rsol.x₃
  xI := fun j ℓ ↦ if ℓ = net.cheapestInjection j then rsol.xI j else 0
  xN := rsol.xN
  xC := rsol.xC

@[simp]
lemma LogisticsNetwork.setupCost_embed [DecidableEq I] [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (rsol : ReducedPlan N P₁ P₂ P₃ C) :
    net.setupCost (rsol.embed net) = net.reducedSetupCost rsol := by
  simp [LogisticsNetwork.setupCost_def, LogisticsNetwork.reducedSetupCost,
    LogisticsNetwork.minInjectionCost, ReducedPlan.embed]

@[simp]
lemma LogisticsNetwork.transportCost_embed [DecidableEq I] [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (rsol : ReducedPlan N P₁ P₂ P₃ C) :
    net.transportCost (rsol.embed net) = net.reducedTransportCost rsol :=
  rfl

/-- Every feasible plan of the reduced model $(W2BLP)$ lifts to a feasible plan of $(W2BLP)_0$. -/
theorem LogisticsNetwork.IsReducedFeasible.embed [DecidableEq I] [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {rsol : ReducedPlan N P₁ P₂ P₃ C}
    (h : net.IsReducedFeasible rsol) :
    net.IsFeasible (rsol.embed net) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  refine ⟨?_, h2, ?_, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13, h14, ?_,
    h16, h17, ?_, h19, h20, h21, h22, ?_, h24, h25, h26, ?_, h28, h29⟩
  · simpa using h1
  · intro j
    simpa [ReducedPlan.embed] using h3 j
  · simpa [ReducedPlan.embed] using h8
  · intro j ℓ
    by_cases hℓ : ℓ = net.cheapestInjection j
    · subst hℓ
      simpa [ReducedPlan.embed] using h15 j
    · simp [ReducedPlan.embed, hℓ]
  · intro j ℓ
    by_cases hℓ : ℓ = net.cheapestInjection j
    · subst hℓ
      simpa [ReducedPlan.embed] using h18 j
    · simp [ReducedPlan.embed, hℓ, (h20 j).nonneg]
  · intro j ℓ
    by_cases hℓ : ℓ = net.cheapestInjection j
    · subst hℓ
      simpa [ReducedPlan.embed] using h23 j
    · simp [ReducedPlan.embed, hℓ]
  · intro j ℓ
    by_cases hℓ : ℓ = net.cheapestInjection j
    · subst hℓ
      simpa [ReducedPlan.embed] using h27 j
    · simp [ReducedPlan.embed, hℓ]

/-- Project a two-index plan of $(W2BLP)_0$ to a one-index plan of $(W2BLP)$ by aggregating GPN
flows at each AD plant `j` and activating `t_j = 1` iff at least one injection link `t_{jℓ} = 1`
is open. -/
noncomputable def FullPlan.project (sol : FullPlan N P₁ P₂ P₃ I C) :
    ReducedPlan N P₁ P₂ P₃ C where
  y₁ := sol.y₁
  y₂ := sol.y₂
  y₃ := sol.y₃
  z := sol.z
  t := fun j ↦ by
    classical
    exact if ∃ ℓ, sol.t j ℓ = 1 then 1 else 0
  x₁ := sol.x₁
  x₂ := sol.x₂
  x₃ := sol.x₃
  xI := fun j ↦ ∑ ℓ, sol.xI j ℓ
  xN := sol.xN
  xC := sol.xC

@[simp]
lemma LogisticsNetwork.reducedTransportCost_project
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (sol : FullPlan N P₁ P₂ P₃ I C) :
    net.reducedTransportCost sol.project = net.transportCost sol :=
  rfl

/-- Projecting a feasible plan of $(W2BLP)_0$ does not increase set-up cost. -/
theorem LogisticsNetwork.IsFeasible.reducedSetupCost_project_le [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}
    (h : net.IsFeasible sol) :
    net.reducedSetupCost sol.project ≤ net.setupCost sol := by
  have hsum :
      ∑ j, net.minInjectionCost j * sol.project.t j ≤ ∑ j, ∑ ℓ, net.g j ℓ * sol.t j ℓ := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [FullPlan.project]
    split_ifs with hex
    · rcases hex with ⟨ℓ₀, hℓ₀⟩
      rw [mul_one]
      have hsingle : net.g j ℓ₀ * sol.t j ℓ₀ ≤ ∑ ℓ, net.g j ℓ * sol.t j ℓ :=
        Finset.single_le_sum (fun ℓ _ ↦ mul_nonneg (net.g_nonneg j ℓ) (h.t_binary j ℓ).nonneg)
          (Finset.mem_univ ℓ₀)
      rw [hℓ₀, mul_one] at hsingle
      exact le_trans (net.minInjectionCost_le j ℓ₀) hsingle
    · rw [mul_zero]
      exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (net.g_nonneg j ℓ) (h.t_binary j ℓ).nonneg
  rw [LogisticsNetwork.reducedSetupCost, LogisticsNetwork.setupCost_def]
  have hy1 : sol.project.y₁ = sol.y₁ := rfl
  have hy2 : sol.project.y₂ = sol.y₂ := rfl
  have hy3 : sol.project.y₃ = sol.y₃ := rfl
  have hz : sol.project.z = sol.z := rfl
  rw [hy1, hy2, hy3, hz]
  linarith

/-- Every feasible plan of $(W2BLP)_0$ projects to a feasible plan of $(W2BLP)$. -/
theorem LogisticsNetwork.IsFeasible.project [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}
    (h : net.IsFeasible sol) :
    net.IsReducedFeasible sol.project := by
  refine ⟨le_trans h.reducedSetupCost_project_le h.setupCost_le,
    h.flow_pt, h.flow_ad_biomethane, h.flow_ad_fertilizer, h.flow_bl, h.ws_supply_le,
    h.ws_total_collected_ge, h.gpn_injection_share_ge, h.ec_demand_le, h.ec_share_eq,
    h.ws_fertilizer_share_eq, h.pt_capacity_le, h.ad_capacity_le, h.bl_link_capacity_le, ?_,
    h.bl_link_open_bl, h.bl_link_open_ad, ?_, h.y₁_binary, h.y₂_binary, h.y₃_binary,
    h.z_binary, ?_, h.x₁_nonneg, h.x₂_nonneg, h.x₃_nonneg, ?_, h.xN_nonneg, h.xC_nonneg⟩
  · intro j
    dsimp only [FullPlan.project]
    split_ifs with hex
    · rw [mul_one]
      exact h.sum_xI_row_le j
    · rw [mul_zero]
      have hzero : ∀ ℓ, sol.xI j ℓ = 0 := by
        intro ℓ
        have ht0 : sol.t j ℓ = 0 := (h.t_binary j ℓ).eq_zero_of_ne_one fun h1 ↦ hex ⟨ℓ, h1⟩
        have hle := h.gpn_link_capacity_le j ℓ
        rw [ht0, mul_zero] at hle
        exact le_antisymm hle (h.xI_nonneg j ℓ)
      simp [hzero]
  · intro j
    dsimp only [FullPlan.project]
    split_ifs with hex
    · rcases hex with ⟨ℓ₀, hℓ₀⟩
      simpa [hℓ₀] using h.gpn_link_open_ad j ℓ₀
    · exact (h.y₂_binary j).nonneg
  · intro j
    dsimp only [FullPlan.project]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  · intro j
    exact Finset.sum_nonneg fun ℓ _ ↦ h.xI_nonneg j ℓ

/-- $(W2BLP)_0$ is feasible if and only if the reduced model $(W2BLP)$ is feasible. -/
theorem LogisticsNetwork.feasible_iff_reducedFeasible [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) :
    (∃ sol, net.IsFeasible sol) ↔ (∃ rsol, net.IsReducedFeasible rsol) := by
  classical
  constructor
  · rintro ⟨sol, hsol⟩
    exact ⟨sol.project, hsol.project⟩
  · rintro ⟨rsol, hrsol⟩
    exact ⟨rsol.embed net, hrsol.embed⟩

/-- A reduced plan `rsol` is optimal for $(W2BLP)$ if and only if its lifted plan `rsol.embed net`
is optimal for $(W2BLP)_0$. -/
theorem LogisticsNetwork.isReducedOptimal_iff_isOptimal_embed [DecidableEq I] [Nonempty I]
    (net : LogisticsNetwork N P₁ P₂ P₃ I C) (rsol : ReducedPlan N P₁ P₂ P₃ C) :
    net.IsReducedOptimal rsol ↔ net.IsOptimal (rsol.embed net) := by
  constructor
  · rintro ⟨hrfeas, hropt⟩
    refine ⟨hrfeas.embed, fun sol hsol ↦ ?_⟩
    rw [net.transportCost_embed, ← net.reducedTransportCost_project sol]
    exact hropt sol.project hsol.project
  · rintro ⟨hfeas, hopt⟩
    have hp := hfeas.project
    have hproj_eq : (rsol.embed net).project = rsol := by
      ext j
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only [FullPlan.project, ReducedPlan.embed]
        have hbin : IsBinary (rsol.t j) := by
          have := hfeas.t_binary j (net.cheapestInjection j)
          simpa [ReducedPlan.embed] using this
        rcases hbin with h0 | h1
        · simp [h0]
        · simp [h1]
      · rfl
      · rfl
      · rfl
      · simp [FullPlan.project, ReducedPlan.embed]
      · rfl
      · rfl
    rw [hproj_eq] at hp
    refine ⟨hp, fun rsol' hrsol' ↦ ?_⟩
    rw [← net.transportCost_embed rsol, ← net.transportCost_embed rsol']
    exact hopt (rsol'.embed net) hrsol'.embed

/-- Every optimal solution `sol` of $(W2BLP)_0$ projects to an optimal solution `sol.project` of the
reduced model $(W2BLP)$ with identical transportation cost. -/
theorem LogisticsNetwork.IsOptimal.exists_isReducedOptimal [Nonempty I]
    {net : LogisticsNetwork N P₁ P₂ P₃ I C} {sol : FullPlan N P₁ P₂ P₃ I C}
    (hopt : net.IsOptimal sol) :
    ∃ rsol : ReducedPlan N P₁ P₂ P₃ C,
      net.IsReducedOptimal rsol ∧ net.reducedTransportCost rsol = net.transportCost sol := by
  classical
  refine ⟨sol.project, ?_, net.reducedTransportCost_project sol⟩
  refine ⟨hopt.isFeasible.project, fun rsol' hrsol' ↦ ?_⟩
  rw [net.reducedTransportCost_project, ← net.transportCost_embed rsol']
  exact hopt.le_transportCost hrsol'.embed

end ReducedModel

end Papers.arxiv_2312_01995
