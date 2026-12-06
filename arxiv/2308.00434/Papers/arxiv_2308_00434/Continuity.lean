module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2308_00434.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Constructions

/-!
# Continuity and Monotonicity of Equilibrium Costs, Invertible Costs, and Fisk's Network Paradox

This module formalizes Proposition 1 (and its proof in Appendix A via the optimal Beckmann
potential value function), Remark 2 (uniqueness and continuity of equilibrium loads under strictly
increasing resource costs), and Fisk's three-commodity network paradox (Figure 1, Example 3) from
Roberto Cominetti, Valerio Dose, and Marco Scarsini,
*"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.CongestionGame.sum_cost_mul_sub_le_sum_eqCost_mul_sub`,
  `Papers.arxiv_2308_00434.CongestionGame.sum_sub_cost_mul_sub_le_sum_sub_eqCost_mul_sub`,
  `Papers.arxiv_2308_00434.CongestionGame.eqCost_monotone_pairing`,
  `Papers.arxiv_2308_00434.CongestionGame.eqCost_le_eqCost_update`,
  `Papers.arxiv_2308_00434.CongestionGame.eqCost_mono_ownDemand`,
  `Papers.arxiv_2308_00434.CongestionGame.monotoneOn_eqCost_update`:
  monotonicity of the equilibrium cost map `μ ↦ G.eqCost μ` as a monotone operator on `ℝ_+^H`
  and coordinatewise monotonicity of each commodity's equilibrium cost with respect to its own
  demand.
- `Papers.arxiv_2308_00434.CongestionGame.minBeckmannValue`,
  `Papers.arxiv_2308_00434.CongestionGame.minBeckmannValue_eq_of_isEquilibriumLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.sum_eqCost_mul_sub_le_minBeckmannValue_sub`,
  `Papers.arxiv_2308_00434.CongestionGame.convexOn_minBeckmannValue`:
  the optimal Beckmann value function `V(μ) = min_{x ∈ X_μ} ∑_{r ∈ R} C_r(x_r)`, its subgradient
  inequality with respect to `G.eqCost`, and its convexity on `{μ | IsDemand μ}`.
- `Papers.arxiv_2308_00434.CongestionGame.continuousOn_eqResourceCost`,
  `Papers.arxiv_2308_00434.CongestionGame.continuousOn_eqCost`,
  `Papers.arxiv_2308_00434.CongestionGame.continuousOn_eqCost_pi`,
  `Papers.arxiv_2308_00434.CongestionGame.continuousOn_socialCost`:
  continuity of equilibrium resource costs, equilibrium commodity costs, and social cost on the
  nonnegative demand orthant.
- `Papers.arxiv_2308_00434.CongestionGame.eq_of_isEquilibriumLoad_of_strictMonoOn`,
  `Papers.arxiv_2308_00434.CongestionGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn`,
  `Papers.arxiv_2308_00434.CongestionGame.continuousOn_eqLoad_of_strictMonoOn`,
  `Papers.arxiv_2308_00434.CongestionGame.continuousOn_eqLoad_apply_of_strictMonoOn`:
  uniqueness and continuity of equilibrium loads when resource cost functions are strictly
  increasing on `[0, ∞)`.
- `Papers.arxiv_2308_00434.fiskGame`,
  `Papers.arxiv_2308_00434.fiskDemand1`,
  `Papers.arxiv_2308_00434.fiskDemand2`,
  `Papers.arxiv_2308_00434.fiskGame_eqCost_demand1`,
  `Papers.arxiv_2308_00434.fiskGame_eqCost_demand2`,
  `Papers.arxiv_2308_00434.fiskGame_paradox`,
  `Papers.arxiv_2308_00434.fiskGame_not_hasMES`:
  Fisk's network paradox demonstrating that doubling all commodity demands can strictly decrease
  an individual commodity's equilibrium cost and resource load, precluding a monotonic equilibrium
  selection.

## Source correspondence

- Proposition 1 and Appendix A proof:
  `sum_sub_cost_mul_sub_le_sum_sub_eqCost_mul_sub`, `eqCost_monotone_pairing`,
  `eqCost_le_eqCost_update`, `eqCost_mono_ownDemand`, `minBeckmannValue`,
  `minBeckmannValue_eq_of_isEquilibriumLoad`, `sum_eqCost_mul_sub_le_minBeckmannValue_sub`,
  `convexOn_minBeckmannValue`, `continuousOn_eqResourceCost`, `continuousOn_eqCost`,
  `continuousOn_eqCost_pi`, `continuousOn_socialCost`.
- Remark 2:
  `eq_of_isEquilibriumLoad_of_strictMonoOn`, `eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn`,
  `continuousOn_eqLoad_of_strictMonoOn`, `continuousOn_eqLoad_apply_of_strictMonoOn`.
- Section 2, Example 3 (Figure 1):
  `fiskGame`, `fiskDemand1`, `fiskDemand2`, `fiskGame_eqCost_demand1`, `fiskGame_eqCost_demand2`,
  `fiskGame_paradox`, `fiskGame_not_hasMES`.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators

namespace CongestionGame

variable {R H : Type*}

/-! ### Monotonicity of Equilibrium Costs -/

/-- Variational pairing upper bound between an equilibrium load `x₁` for demand `μ₁` and any
feasible load `x₂` for demand `μ₂`:
`∑_{r ∈ R} c_r(x_{1,r}) (x_{1,r} - x_{2,r}) ≤ ∑_{h ∈ H} λ^h(μ₁) (μ_1^h - μ_2^h)`. -/
theorem sum_cost_mul_sub_le_sum_eqCost_mul_sub [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ₁ μ₂ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ₁ x₁) (hx₂ : G.IsFeasibleLoad μ₂ x₂) :
    ∑ r : R, G.cost r (x₁ r) * (x₁ r - x₂ r) ≤
      ∑ h : H, G.eqCost μ₁ h * (μ₁ h - μ₂ h) := by
  rcases (G.isEquilibriumLoad_def μ₁ x₁).mp hx₁ with ⟨f₁, hf₁, rfl⟩
  rcases (G.isFeasibleLoad_def μ₂ x₂).mp hx₂ with ⟨f₂, hf₂, rfl⟩
  have hwith₁ := G.isWardropEquilibriumWith_eqCost hf₁
  have hident :
      ∑ r : R, G.cost r (G.flowLoad f₁ r) * (G.flowLoad f₁ r - G.flowLoad f₂ r) =
        (∑ h : H, ∑ s ∈ G.strategies h, f₁ h s * G.strategyCost f₁ s) -
          (∑ h : H, ∑ s ∈ G.strategies h, f₂ h s * G.strategyCost f₁ s) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (G.cost _ _)]
    rw [G.sum_load_mul f₁, G.sum_load_mul f₂]
    simp_rw [G.strategyCost_def]
  rw [hident]
  have hsum₁ :
      ∑ h : H, ∑ s ∈ G.strategies h, f₁ h s * G.strategyCost f₁ s =
        ∑ h : H, μ₁ h * G.eqCost μ₁ h :=
    Finset.sum_congr rfl fun h _ ↦ hwith₁.sum_mul_strategyCost h
  have hsum₂ :
      ∑ h : H, μ₂ h * G.eqCost μ₁ h ≤
        ∑ h : H, ∑ s ∈ G.strategies h, f₂ h s * G.strategyCost f₁ s := by
    refine Finset.sum_le_sum fun h _ ↦ ?_
    calc
      μ₂ h * G.eqCost μ₁ h
        = (∑ s ∈ G.strategies h, f₂ h s) * G.eqCost μ₁ h := by rw [hf₂.sum_eq h]
      _ = ∑ s ∈ G.strategies h, f₂ h s * G.eqCost μ₁ h := by rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ G.strategies h, f₂ h s * G.strategyCost f₁ s :=
            Finset.sum_le_sum fun s hs ↦
              mul_le_mul_of_nonneg_left (G.eqCost_le_strategyCost hf₁ hs) (hf₂.nonneg h s)
  have hrhs :
      ∑ h : H, G.eqCost μ₁ h * (μ₁ h - μ₂ h) =
        (∑ h : H, μ₁ h * G.eqCost μ₁ h) - (∑ h : H, μ₂ h * G.eqCost μ₁ h) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  linarith

/-- For any equilibrium loads `x₁` at demand `μ₁` and `x₂` at demand `μ₂`,
`∑_{r ∈ R} (c_r(x_{1,r}) - c_r(x_{2,r})) (x_{1,r} - x_{2,r}) ≤
  ∑_{h ∈ H} (λ^h(μ₁) - λ^h(μ₂)) (μ_1^h - μ_2^h)`. -/
theorem sum_sub_cost_mul_sub_le_sum_sub_eqCost_mul_sub [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ₁ μ₂ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ₁ x₁) (hx₂ : G.IsEquilibriumLoad μ₂ x₂) :
    ∑ r : R, (G.cost r (x₁ r) - G.cost r (x₂ r)) * (x₁ r - x₂ r) ≤
      ∑ h : H, (G.eqCost μ₁ h - G.eqCost μ₂ h) * (μ₁ h - μ₂ h) := by
  have h1 := G.sum_cost_mul_sub_le_sum_eqCost_mul_sub hx₁ hx₂.isFeasibleLoad
  have h2 := G.sum_cost_mul_sub_le_sum_eqCost_mul_sub hx₂ hx₁.isFeasibleLoad
  have hCost :
      ∑ r : R, (G.cost r (x₁ r) - G.cost r (x₂ r)) * (x₁ r - x₂ r) =
        (∑ r : R, G.cost r (x₁ r) * (x₁ r - x₂ r)) +
          (∑ r : R, G.cost r (x₂ r) * (x₂ r - x₁ r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hEqCost :
      ∑ h : H, (G.eqCost μ₁ h - G.eqCost μ₂ h) * (μ₁ h - μ₂ h) =
        (∑ h : H, G.eqCost μ₁ h * (μ₁ h - μ₂ h)) +
          (∑ h : H, G.eqCost μ₂ h * (μ₂ h - μ₁ h)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  linarith

/-- The equilibrium cost map `μ ↦ G.eqCost μ` is a monotone operator on the nonnegative demand
orthant: `⟨λ(μ₁) - λ(μ₂), μ₁ - μ₂⟩ ≥ 0` for all nonnegative demands `μ₁, μ₂`. -/
theorem eqCost_monotone_pairing [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ₁ μ₂ : H → ℝ}
    (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) :
    0 ≤ ∑ h : H, (G.eqCost μ₁ h - G.eqCost μ₂ h) * (μ₁ h - μ₂ h) := by
  cases nonempty_fintype R
  have hx₁ := G.isEquilibriumLoad_eqLoad hμ₁
  have hx₂ := G.isEquilibriumLoad_eqLoad hμ₂
  have hnonneg :
      0 ≤ ∑ r : R,
        (G.cost r (G.eqLoad μ₁ r) - G.cost r (G.eqLoad μ₂ r)) *
          (G.eqLoad μ₁ r - G.eqLoad μ₂ r) :=
    Finset.sum_nonneg fun r _ ↦
      G.mul_sub_cost_nonneg r (hx₁.nonneg r) (hx₂.nonneg r)
  exact hnonneg.trans (G.sum_sub_cost_mul_sub_le_sum_sub_eqCost_mul_sub hx₁ hx₂)

/-- Each commodity's equilibrium cost `λ^h(μ)` is nondecreasing with respect to an additive
increase `t ≥ 0` in its own demand `μ h`. -/
theorem eqCost_le_eqCost_update [Finite R] [Fintype H] [DecidableEq R] [DecidableEq H]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) (h : H) {t : ℝ} (ht : 0 ≤ t) :
    G.eqCost μ h ≤ G.eqCost (Function.update μ h (μ h + t)) h := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let μ' := Function.update μ h (μ h + t)
    have hμ' : IsDemand μ' := hμ.update h (add_nonneg (hμ.nonneg h) ht)
    have hpair := G.eqCost_monotone_pairing hμ' hμ
    have hsum :
        ∑ h' : H, (G.eqCost μ' h' - G.eqCost μ h') * (μ' h' - μ h') =
          (G.eqCost μ' h - G.eqCost μ h) * t := by
      rw [Finset.sum_eq_single h]
      · simp [μ']
      · intro h' _ hh'
        simp [μ', Function.update_of_ne hh']
      · intro hh
        exact False.elim (hh (Finset.mem_univ h))
    rw [hsum] at hpair
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hpair ht_pos)

/-- Each commodity's equilibrium cost `λ^h(μ)` is nondecreasing with respect to its own demand
component on `[0, ∞)`. -/
theorem eqCost_mono_ownDemand [Finite R] [Fintype H] [DecidableEq R] [DecidableEq H]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) (h : H) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    G.eqCost (Function.update μ h t₁) h ≤ G.eqCost (Function.update μ h t₂) h := by
  let μ₁ := Function.update μ h t₁
  have hμ₁ : IsDemand μ₁ := hμ.update h ht₁
  have hstep := G.eqCost_le_eqCost_update hμ₁ h (sub_nonneg.mpr ht)
  have hupd : Function.update μ₁ h (μ₁ h + (t₂ - t₁)) = Function.update μ h t₂ := by
    ext h'
    by_cases hh : h' = h
    · subst hh
      simp [μ₁]
    · simp [μ₁, Function.update_of_ne hh]
  rwa [hupd] at hstep

/-- The map `t ↦ G.eqCost (Function.update μ h t) h` is monotone on `[0, ∞)` for any nonnegative
demand profile `μ`. -/
theorem monotoneOn_eqCost_update [Finite R] [Fintype H] [DecidableEq R] [DecidableEq H]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) (h : H) :
    MonotoneOn (fun t ↦ G.eqCost (Function.update μ h t) h) (Set.Ici 0) :=
  fun _ ht₁ _ _ ht ↦ G.eqCost_mono_ownDemand hμ h ht₁ ht

/-! ### Optimal Beckmann Value Function and Convexity -/

/-- The minimum value `V(μ) = min_{x ∈ X_μ} ∑_{r ∈ R} C_r(x_r)` of the Beckmann potential at
demand `μ`. -/
noncomputable def minBeckmannValue [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : ℝ :=
  G.beckmannPotential (G.eqLoad μ)

theorem minBeckmannValue_def [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    G.minBeckmannValue μ = G.beckmannPotential (G.eqLoad μ) := by rfl

/-- Any equilibrium load profile `x` for demand `μ` attains the optimal Beckmann value
`G.minBeckmannValue μ`. -/
theorem minBeckmannValue_eq_of_isEquilibriumLoad [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsEquilibriumLoad μ x) :
    G.minBeckmannValue μ = G.beckmannPotential x := by
  have h₀ : G.IsEquilibriumLoad μ (G.eqLoad μ) := G.isEquilibriumLoad_eqLoad hx.isDemand
  have h₁ := (G.isEquilibriumLoad_iff_beckmannPotential_le μ (G.eqLoad μ)).mp h₀
  have h₂ := (G.isEquilibriumLoad_iff_beckmannPotential_le μ x).mp hx
  exact le_antisymm (h₁.2 x h₂.1) (h₂.2 (G.eqLoad μ) h₁.1)

/-- The optimal Beckmann value `G.minBeckmannValue μ` is a lower bound for the Beckmann potential
of every feasible load profile `x` at demand `μ`. -/
theorem minBeckmannValue_le_of_isFeasibleLoad [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ}
    (hx : G.IsFeasibleLoad μ x) :
    G.minBeckmannValue μ ≤ G.beckmannPotential x := by
  have h₀ : G.IsEquilibriumLoad μ (G.eqLoad μ) := G.isEquilibriumLoad_eqLoad hx.isDemand
  exact ((G.isEquilibriumLoad_iff_beckmannPotential_le μ (G.eqLoad μ)).mp h₀).2 x hx

/-- Subgradient inequality for the optimal Beckmann value function `V`: the equilibrium cost vector
`G.eqCost μ₁` is a subgradient of `G.minBeckmannValue` at any nonnegative demand `μ₁`, i.e.,
`∑_{h ∈ H} λ^h(μ₁) (μ_2^h - μ_1^h) ≤ V(μ₂) - V(μ₁)` for all nonnegative demands `μ₁, μ₂`. -/
theorem sum_eqCost_mul_sub_le_minBeckmannValue_sub [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ₁ μ₂ : H → ℝ}
    (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) :
    ∑ h : H, G.eqCost μ₁ h * (μ₂ h - μ₁ h) ≤
      G.minBeckmannValue μ₂ - G.minBeckmannValue μ₁ := by
  have hx₁ := G.isEquilibriumLoad_eqLoad hμ₁
  have hx₂ := G.isEquilibriumLoad_eqLoad hμ₂
  have hvar := G.sum_cost_mul_sub_le_sum_eqCost_mul_sub hx₁ hx₂.isFeasibleLoad
  have hpot :
      ∑ r : R, G.cost r (G.eqLoad μ₁ r) * (G.eqLoad μ₂ r - G.eqLoad μ₁ r) ≤
        G.minBeckmannValue μ₂ - G.minBeckmannValue μ₁ := by
    rw [G.minBeckmannValue_def, G.minBeckmannValue_def,
      G.beckmannPotential_def, G.beckmannPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mul_comm]
    exact G.mul_cost_le_resourcePotential_sub r (hx₁.nonneg r) (hx₂.nonneg r)
  have hneg_r :
      ∑ r : R, G.cost r (G.eqLoad μ₁ r) * (G.eqLoad μ₂ r - G.eqLoad μ₁ r) =
        -∑ r : R, G.cost r (G.eqLoad μ₁ r) * (G.eqLoad μ₁ r - G.eqLoad μ₂ r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hneg_h :
      ∑ h : H, G.eqCost μ₁ h * (μ₂ h - μ₁ h) =
        -∑ h : H, G.eqCost μ₁ h * (μ₁ h - μ₂ h) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  linarith

/-- The set `{μ : H → ℝ | IsDemand μ}` of nonnegative demand profiles is convex. -/
theorem convex_setOf_isDemand : Convex ℝ {μ : H → ℝ | IsDemand μ} := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb _
  exact (hμ₁.smul ha).add (hμ₂.smul hb)

/-- The optimal Beckmann value function `G.minBeckmannValue` is convex on the nonnegative demand
orthant `{μ : H → ℝ | IsDemand μ}`. -/
theorem convexOn_minBeckmannValue [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) :
    ConvexOn ℝ {μ : H → ℝ | IsDemand μ} G.minBeckmannValue := by
  refine ⟨convex_setOf_isDemand, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  let μ₀ : H → ℝ := a • μ₁ + b • μ₂
  have hμ₀ : IsDemand μ₀ := (hμ₁.smul ha).add (hμ₂.smul hb)
  have hsub₁ := G.sum_eqCost_mul_sub_le_minBeckmannValue_sub hμ₀ hμ₁
  have hsub₂ := G.sum_eqCost_mul_sub_le_minBeckmannValue_sub hμ₀ hμ₂
  have hmul₁ := mul_le_mul_of_nonneg_left hsub₁ ha
  have hmul₂ := mul_le_mul_of_nonneg_left hsub₂ hb
  have hcomb :
      a * (∑ h : H, G.eqCost μ₀ h * (μ₁ h - μ₀ h)) +
        b * (∑ h : H, G.eqCost μ₀ h * (μ₂ h - μ₀ h)) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hμ₀_apply : μ₀ h = a * μ₁ h + b * μ₂ h := rfl
    have hlin : a * (μ₁ h - μ₀ h) + b * (μ₂ h - μ₀ h) = (1 - (a + b)) * μ₀ h := by
      rw [hμ₀_apply]
      ring
    calc
      a * (G.eqCost μ₀ h * (μ₁ h - μ₀ h)) + b * (G.eqCost μ₀ h * (μ₂ h - μ₀ h))
        = G.eqCost μ₀ h * (a * (μ₁ h - μ₀ h) + b * (μ₂ h - μ₀ h)) := by ring
      _ = G.eqCost μ₀ h * ((1 - (a + b)) * μ₀ h) := by rw [hlin]
      _ = 0 := by rw [hab, sub_self, zero_mul, mul_zero]
  have hval :
      a * (G.minBeckmannValue μ₁ - G.minBeckmannValue μ₀) +
        b * (G.minBeckmannValue μ₂ - G.minBeckmannValue μ₀) =
          a * G.minBeckmannValue μ₁ + b * G.minBeckmannValue μ₂ - G.minBeckmannValue μ₀ := by
    calc
      a * (G.minBeckmannValue μ₁ - G.minBeckmannValue μ₀) +
          b * (G.minBeckmannValue μ₂ - G.minBeckmannValue μ₀)
        = a * G.minBeckmannValue μ₁ + b * G.minBeckmannValue μ₂ -
            (a + b) * G.minBeckmannValue μ₀ := by ring
      _ = a * G.minBeckmannValue μ₁ + b * G.minBeckmannValue μ₂ - G.minBeckmannValue μ₀ := by
            rw [hab, one_mul]
  change G.minBeckmannValue μ₀ ≤ a * G.minBeckmannValue μ₁ + b * G.minBeckmannValue μ₂
  linarith

/-! ### Continuity of Equilibrium Resource Costs, Equilibrium Costs, and Social Cost -/

/-- A chosen Wardrop equilibrium flow for demand `μ` (defaulting to `0` when no Wardrop
equilibrium exists). -/
private noncomputable def eqFlow [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) : H → Finset R → ℝ := by
  classical
  exact if h : ∃ f, G.IsWardropEquilibrium μ f then Classical.choose h else 0

private theorem isWardropEquilibrium_eqFlow [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    G.IsWardropEquilibrium μ (G.eqFlow μ) := by
  classical
  have hex : ∃ f, G.IsWardropEquilibrium μ f := G.exists_isWardropEquilibrium hμ
  simp only [eqFlow, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem continuousOn_sum {α ι : Type*} [TopologicalSpace α] {t : Set α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_sum {α ι : Type*} (l : Filter α) (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Stability of Wardrop equilibrium flows along a convergent filter: if `F μ` is a Wardrop
equilibrium flow for `μ` eventually along a `NeBot` filter `l`, `μ → μ₀`, and `F μ → f₀`, then
`f₀` is a Wardrop equilibrium flow for `μ₀`, `G.flowLoad (F μ) → G.flowLoad f₀`, and
`G.cost r (G.flowLoad (F μ) r) → G.cost r (G.flowLoad f₀ r)` for every resource `r`. -/
private theorem isWardropEquilibrium_of_tendsto [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {l : Filter (H → ℝ)} [l.NeBot]
    {F : (H → ℝ) → H → Finset R → ℝ} {μ₀ : H → ℝ} {f₀ : H → Finset R → ℝ}
    (hF : ∀ᶠ μ in l, G.IsWardropEquilibrium μ (F μ))
    (hμ : Filter.Tendsto id l (nhds μ₀))
    (hf : Filter.Tendsto F l (nhds f₀)) :
    G.IsWardropEquilibrium μ₀ f₀ ∧
      Filter.Tendsto (fun μ ↦ G.flowLoad (F μ)) l (nhds (G.flowLoad f₀)) ∧
      ∀ r, Filter.Tendsto (fun μ ↦ G.cost r (G.flowLoad (F μ) r)) l
        (nhds (G.cost r (G.flowLoad f₀ r))) := by
  have hf_apply : ∀ h s, Filter.Tendsto (fun μ ↦ F μ h s) l (nhds (f₀ h s)) := by
    intro h s
    have h1 : Filter.Tendsto (fun μ ↦ F μ h) l (nhds (f₀ h)) :=
      ((continuous_apply h).tendsto f₀).comp hf
    exact ((continuous_apply s).tendsto (f₀ h)).comp h1
  have hμ_apply : ∀ h, Filter.Tendsto (fun μ ↦ μ h) l (nhds (μ₀ h)) :=
    fun h ↦ ((continuous_apply h).tendsto μ₀).comp hμ
  have hfeas₀ : G.IsFeasibleFlow μ₀ f₀ := by
    rw [G.isFeasibleFlow_def]
    refine ⟨?_, ?_, ?_⟩
    · intro h s
      exact ge_of_tendsto (hf_apply h s) (hF.mono fun μ hμF ↦ hμF.isFeasibleFlow.nonneg h s)
    · intro h s hs
      have hzero : (fun _ : H → ℝ ↦ (0 : ℝ)) =ᶠ[l] (fun μ ↦ F μ h s) :=
        hF.mono fun μ hμF ↦ (hμF.isFeasibleFlow.eq_zero_of_not_mem hs).symm
      exact tendsto_nhds_unique (hf_apply h s) (tendsto_const_nhds.congr' hzero)
    · intro h
      have hsum_tendsto :
          Filter.Tendsto (fun μ ↦ ∑ s ∈ G.strategies h, F μ h s) l
            (nhds (∑ s ∈ G.strategies h, f₀ h s)) :=
        tendsto_sum l (G.strategies h) (fun s μ ↦ F μ h s) (fun s ↦ f₀ h s)
          fun s _ ↦ hf_apply h s
      have hsum_eq : (fun μ ↦ ∑ s ∈ G.strategies h, F μ h s) =ᶠ[l] (fun μ ↦ μ h) :=
        hF.mono fun μ hμF ↦ hμF.isFeasibleFlow.sum_eq h
      exact tendsto_nhds_unique hsum_tendsto ((hμ_apply h).congr' hsum_eq.symm)
  have hload_tendsto : Filter.Tendsto (fun μ ↦ G.flowLoad (F μ)) l (nhds (G.flowLoad f₀)) :=
    (G.continuous_flowLoad.tendsto f₀).comp hf
  have hcost_tendsto :
      ∀ r, Filter.Tendsto (fun μ ↦ G.cost r (G.flowLoad (F μ) r)) l
        (nhds (G.cost r (G.flowLoad f₀ r))) := by
    intro r
    have hload_r : Filter.Tendsto (fun μ ↦ G.flowLoad (F μ) r) l (nhds (G.flowLoad f₀ r)) :=
      ((continuous_apply r).tendsto (G.flowLoad f₀)).comp hload_tendsto
    have hload_nonneg : ∀ᶠ μ in l, G.flowLoad (F μ) r ∈ Set.Ici (0 : ℝ) :=
      hF.mono fun μ hμF ↦ hμF.isFeasibleFlow.flowLoad_nonneg r
    have hnhdsWithin :
        Filter.Tendsto (fun μ ↦ G.flowLoad (F μ) r) l
          (nhdsWithin (G.flowLoad f₀ r) (Set.Ici 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hload_r, hload_nonneg⟩
    exact (G.cost_continuousOn r (G.flowLoad f₀ r) (hfeas₀.flowLoad_nonneg r)).tendsto.comp
      hnhdsWithin
  have hstrat_tendsto :
      ∀ s : Finset R, Filter.Tendsto (fun μ ↦ G.strategyCost (F μ) s) l
        (nhds (G.strategyCost f₀ s)) := by
    intro s
    simp_rw [G.strategyCost_def]
    exact tendsto_sum l s (fun r μ ↦ G.cost r (G.flowLoad (F μ) r))
      (fun r ↦ G.cost r (G.flowLoad f₀ r)) fun r _ ↦ hcost_tendsto r
  have hward₀ : G.IsWardropEquilibrium μ₀ f₀ := by
    rw [G.isWardropEquilibrium_def]
    refine ⟨hfeas₀, fun h s hs hpos s' hs' ↦ ?_⟩
    have hprod_tendsto :
        Filter.Tendsto
          (fun μ ↦ F μ h s * (G.strategyCost (F μ) s' - G.strategyCost (F μ) s)) l
          (nhds (f₀ h s * (G.strategyCost f₀ s' - G.strategyCost f₀ s))) :=
      (hf_apply h s).mul ((hstrat_tendsto s').sub (hstrat_tendsto s))
    have hprod_nonneg :
        ∀ᶠ μ in l, 0 ≤ F μ h s * (G.strategyCost (F μ) s' - G.strategyCost (F μ) s) := by
      refine hF.mono fun μ hμF ↦ ?_
      rcases eq_or_lt_of_le (hμF.isFeasibleFlow.nonneg h s) with hzero | hlt
      · simp [← hzero]
      · exact mul_nonneg hlt.le (sub_nonneg.mpr (hμF.strategyCost_le hs hlt hs'))
    have hlim_nonneg : 0 ≤ f₀ h s * (G.strategyCost f₀ s' - G.strategyCost f₀ s) :=
      ge_of_tendsto hprod_tendsto hprod_nonneg
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hlim_nonneg hpos)
  exact ⟨hward₀, hload_tendsto, hcost_tendsto⟩

/-- Compactness criterion for continuity on `{μ | IsDemand μ}` via cluster points of the chosen
Wardrop equilibrium flow map `G.eqFlow`. -/
private theorem continuousWithinAt_of_tendsto_eqFlow [Finite R] [Fintype H] [DecidableEq R]
    {Y : Type*} [TopologicalSpace Y] (G : CongestionGame R H) (g : (H → ℝ) → Y)
    (μ₀ : H → ℝ)
    (hg : ∀ (l : Filter (H → ℝ)) [l.NeBot] (f₀ : H → Finset R → ℝ),
      (∀ᶠ μ in l, IsDemand μ) →
      G.IsWardropEquilibrium μ₀ f₀ →
      Filter.Tendsto (fun μ ↦ G.flowLoad (G.eqFlow μ)) l (nhds (G.flowLoad f₀)) →
      (∀ r, Filter.Tendsto (fun μ ↦ G.cost r (G.flowLoad (G.eqFlow μ) r)) l
        (nhds (G.cost r (G.flowLoad f₀ r)))) →
      Filter.Tendsto g l (nhds (g μ₀))) :
    ContinuousWithinAt g {μ : H → ℝ | IsDemand μ} μ₀ := by
  by_contra hnot
  change ¬ Filter.Tendsto g (nhdsWithin μ₀ {μ : H → ℝ | IsDemand μ}) (nhds (g μ₀)) at hnot
  rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨V, hV_mem, hfreq⟩ := hnot
  let U : Set (H → ℝ) := {μ : H → ℝ | ∀ h : H, μ h ≤ μ₀ h + 1}
  have hU_mem : U ∈ nhds μ₀ := by
    have hU_eq : U = ⋂ h : H, {μ : H → ℝ | μ h ≤ μ₀ h + 1} := by
      ext μ; simp [U]
    rw [hU_eq, Filter.iInter_mem]
    intro h
    exact (continuous_apply h).tendsto μ₀ (Iic_mem_nhds (by linarith))
  let D : Set (H → ℝ) := {μ : H → ℝ | IsDemand μ}
  let l₁ : Filter (H → ℝ) := nhdsWithin μ₀ D ⊓ Filter.principal (g ⁻¹' Vᶜ)
  have hl₁_neBot : l₁.NeBot := Filter.frequently_iff_neBot.mp hfreq
  let K : Set (H → Finset R → ℝ) :=
    Set.pi Set.univ fun h : H ↦ Set.pi Set.univ fun _ : Finset R ↦ Set.Icc (0 : ℝ) (μ₀ h + 1)
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun h ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hD_mem : D ∈ l₁ := Filter.mem_inf_of_left self_mem_nhdsWithin
  have hU_l₁ : U ∈ l₁ := Filter.mem_inf_of_left (mem_nhdsWithin_of_mem_nhds hU_mem)
  have hV_l₁ : g ⁻¹' Vᶜ ∈ l₁ := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hmap_K : Filter.map G.eqFlow l₁ ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem hD_mem hU_l₁) ?_
    rintro μ ⟨hμD, hμU⟩ h _ s _
    have hfeas := (G.isWardropEquilibrium_eqFlow hμD).isFeasibleFlow
    exact ⟨hfeas.nonneg h s, (hfeas.le_demand h s).trans (hμU h)⟩
  obtain ⟨f₀, _, hf₀_cluster⟩ := hK_compact hmap_K
  let l₂ : Filter (H → ℝ) := l₁ ⊓ Filter.comap G.eqFlow (nhds f₀)
  have hl₂_neBot : l₂.NeBot := by
    have hmap : (Filter.map G.eqFlow l₂).NeBot := by
      dsimp [l₂]
      rw [Filter.push_pull, inf_comm]
      exact hf₀_cluster
    exact hmap.of_map
  have hl₂_demand : ∀ᶠ μ in l₂, IsDemand μ := Filter.mem_inf_of_left hD_mem
  have hl₂_ward : ∀ᶠ μ in l₂, G.IsWardropEquilibrium μ (G.eqFlow μ) :=
    hl₂_demand.mono fun μ hμ ↦ G.isWardropEquilibrium_eqFlow hμ
  have hl₂_μ₀ : Filter.Tendsto id l₂ (nhds μ₀) :=
    Filter.Tendsto.mono_left Filter.tendsto_id
      (inf_le_left.trans (inf_le_left.trans nhdsWithin_le_nhds))
  have hl₂_f₀ : Filter.Tendsto G.eqFlow l₂ (nhds f₀) :=
    Filter.Tendsto.mono_left Filter.tendsto_comap inf_le_right
  obtain ⟨hward₀, hload₀, hcost₀⟩ :=
    G.isWardropEquilibrium_of_tendsto hl₂_ward hl₂_μ₀ hl₂_f₀
  have hg_tendsto : Filter.Tendsto g l₂ (nhds (g μ₀)) :=
    hg l₂ f₀ hl₂_demand hward₀ hload₀ hcost₀
  have hV_l₂ : g ⁻¹' V ∈ l₂ := hg_tendsto hV_mem
  have hVc_l₂ : g ⁻¹' Vᶜ ∈ l₂ := Filter.mem_inf_of_left hV_l₁
  have hempty : (∅ : Set (H → ℝ)) ∈ l₂ := by
    convert Filter.inter_mem hV_l₂ hVc_l₂
    ext μ
    simp
  exact Filter.empty_notMem l₂ hempty

/-- For every resource `r ∈ R`, the equilibrium resource cost map `μ ↦ G.eqResourceCost μ r`
is continuous on the nonnegative demand orthant `{μ : H → ℝ | IsDemand μ}`. -/
theorem continuousOn_eqResourceCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (r : R) :
    ContinuousOn (fun μ ↦ G.eqResourceCost μ r) {μ : H → ℝ | IsDemand μ} := by
  intro μ₀ _
  refine G.continuousWithinAt_of_tendsto_eqFlow (fun μ ↦ G.eqResourceCost μ r) μ₀ ?_
  intro l _ f₀ hdemand hward₀ _ hcost₀
  have heq :
      (fun μ ↦ G.cost r (G.flowLoad (G.eqFlow μ) r)) =ᶠ[l]
        (fun μ ↦ G.eqResourceCost μ r) :=
    hdemand.mono fun μ hμ ↦
      (G.eqResourceCost_eq_of_isWardropEquilibrium (G.isWardropEquilibrium_eqFlow hμ) r).symm
  rw [G.eqResourceCost_eq_of_isWardropEquilibrium hward₀ r]
  exact (hcost₀ r).congr' heq

private theorem continuousOn_inf' {α ι : Type*} [TopologicalSpace α] {t : Set α}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ s.inf' hs fun i ↦ f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert j s hj ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.insert_empty, Finset.inf'_singleton]
      exact hf j (Finset.mem_singleton_self j)
    · simp_rw [Finset.inf'_insert hne]
      exact (hf j (Finset.mem_insert_self j s)).inf
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For every commodity `h ∈ H`, the equilibrium cost map `μ ↦ G.eqCost μ h` is continuous on the
nonnegative demand orthant `{μ : H → ℝ | IsDemand μ}`. -/
theorem continuousOn_eqCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (h : H) :
    ContinuousOn (fun μ ↦ G.eqCost μ h) {μ : H → ℝ | IsDemand μ} := by
  simp_rw [G.eqCost_def]
  exact continuousOn_inf' (G.strategies h) (G.strategies_nonempty h) _ fun s _ ↦
    continuousOn_sum s (fun r μ ↦ G.eqResourceCost μ r)
      fun r _ ↦ G.continuousOn_eqResourceCost r

/-- The equilibrium cost vector map `μ ↦ G.eqCost μ` is continuous on the nonnegative demand
orthant `{μ : H → ℝ | IsDemand μ}`. -/
theorem continuousOn_eqCost_pi [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) :
    ContinuousOn G.eqCost {μ : H → ℝ | IsDemand μ} :=
  continuousOn_pi.mpr fun h ↦ G.continuousOn_eqCost h

/-- The social cost map `μ ↦ G.socialCost μ = ∑_{h ∈ H} μ^h λ^h(μ)` is continuous on the
nonnegative demand orthant `{μ : H → ℝ | IsDemand μ}`. -/
theorem continuousOn_socialCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) :
    ContinuousOn G.socialCost {μ : H → ℝ | IsDemand μ} := by
  have hdef : G.socialCost = fun μ ↦ ∑ h : H, μ h * G.eqCost μ h :=
    funext G.socialCost_def
  rw [hdef]
  refine continuousOn_sum Finset.univ _ fun h _ ↦ ?_
  exact ((continuous_apply h).continuousOn).mul (G.continuousOn_eqCost h)

/-! ### Remark 2: Uniqueness and Continuity of Equilibrium Loads under Strictly Increasing Costs -/

/-- When all resource cost functions `c_r` are strictly increasing on `[0, ∞)`, the equilibrium
load profile is unique for every demand `μ`. -/
theorem eq_of_isEquilibriumLoad_of_strictMonoOn [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {μ : H → ℝ} {x₁ x₂ : R → ℝ}
    (hx₁ : G.IsEquilibriumLoad μ x₁) (hx₂ : G.IsEquilibriumLoad μ x₂) :
    x₁ = x₂ := by
  ext r
  exact (hstrict r).injOn (hx₁.nonneg r) (hx₂.nonneg r)
    (G.cost_eq_of_isEquilibriumLoad hx₁ hx₂ r)

/-- When all resource cost functions `c_r` are strictly increasing on `[0, ∞)`, any equilibrium
load profile `x` at demand `μ` coincides with `G.eqLoad μ`. -/
theorem eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0))
    {μ : H → ℝ} {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x) :
    G.eqLoad μ = x :=
  G.eq_of_isEquilibriumLoad_of_strictMonoOn hstrict (G.isEquilibriumLoad_eqLoad hx.isDemand) hx

/-- When all resource cost functions `c_r` are strictly increasing on `[0, ∞)`, the equilibrium
load map `μ ↦ G.eqLoad μ` is continuous on `{μ : H → ℝ | IsDemand μ}`. -/
theorem continuousOn_eqLoad_of_strictMonoOn [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0)) :
    ContinuousOn G.eqLoad {μ : H → ℝ | IsDemand μ} := by
  intro μ₀ _
  refine G.continuousWithinAt_of_tendsto_eqFlow G.eqLoad μ₀ ?_
  intro l _ f₀ hdemand hward₀ hload₀ _
  have heq : (fun μ ↦ G.flowLoad (G.eqFlow μ)) =ᶠ[l] G.eqLoad :=
    hdemand.mono fun μ hμ ↦
      (G.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn hstrict
        ((G.isEquilibriumLoad_def _ _).mpr
          ⟨G.eqFlow μ, G.isWardropEquilibrium_eqFlow hμ, rfl⟩)).symm
  have h₀ : G.eqLoad μ₀ = G.flowLoad f₀ :=
    G.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn hstrict
      ((G.isEquilibriumLoad_def _ _).mpr ⟨f₀, hward₀, rfl⟩)
  rw [h₀]
  exact hload₀.congr' heq

/-- When all resource cost functions `c_r` are strictly increasing on `[0, ∞)`, each component
`μ ↦ G.eqLoad μ r` of the equilibrium load map is continuous on `{μ : H → ℝ | IsDemand μ}`. -/
theorem continuousOn_eqLoad_apply_of_strictMonoOn [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (hstrict : ∀ r, StrictMonoOn (G.cost r) (Set.Ici 0)) (r : R) :
    ContinuousOn (fun μ ↦ G.eqLoad μ r) {μ : H → ℝ | IsDemand μ} :=
  continuousOn_pi.mp (G.continuousOn_eqLoad_of_strictMonoOn hstrict) r

end CongestionGame

export CongestionGame (
  sum_cost_mul_sub_le_sum_eqCost_mul_sub
  sum_sub_cost_mul_sub_le_sum_sub_eqCost_mul_sub
  eqCost_monotone_pairing
  eqCost_le_eqCost_update
  eqCost_mono_ownDemand
  monotoneOn_eqCost_update
  minBeckmannValue
  minBeckmannValue_def
  minBeckmannValue_eq_of_isEquilibriumLoad
  minBeckmannValue_le_of_isFeasibleLoad
  sum_eqCost_mul_sub_le_minBeckmannValue_sub
  convex_setOf_isDemand
  convexOn_minBeckmannValue
  continuousOn_eqResourceCost
  continuousOn_eqCost
  continuousOn_eqCost_pi
  continuousOn_socialCost
  eq_of_isEquilibriumLoad_of_strictMonoOn
  eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn
  continuousOn_eqLoad_of_strictMonoOn
  continuousOn_eqLoad_apply_of_strictMonoOn
)

/-! ### Fisk's Three-Commodity Network Paradox (Figure 1) -/

/-- Resource cost functions for Fisk's three-link network:
link `0` (`ab`) has cost `x`, link `1` (`bc`) has cost `x`, and link `2` (`ac`) has cost
`x + 90`. -/
def fiskCost (r : Fin 3) (x : ℝ) : ℝ :=
  match r with
  | 0 => x
  | 1 => x
  | 2 => x + 90

@[simp]
theorem fiskCost_zero (x : ℝ) : fiskCost 0 x = x := by rfl

@[simp]
theorem fiskCost_one (x : ℝ) : fiskCost 1 x = x := by rfl

@[simp]
theorem fiskCost_two (x : ℝ) : fiskCost 2 x = x + 90 := by rfl

/-- Strategy sets for the three commodities in Fisk's network:
commodity `0` (`(a,b)`) uses `{{0}}`, commodity `1` (`(b,c)`) uses `{{1}}`, and commodity `2`
(`(a,c)`) can choose between the two-link path `{0, 1}` and the direct link `{2}`. -/
def fiskStrategies (h : Fin 3) : Finset (Finset (Fin 3)) :=
  match h with
  | 0 => {{0}}
  | 1 => {{1}}
  | 2 => {{0, 1}, {2}}

@[simp]
theorem fiskStrategies_zero : fiskStrategies 0 = {{0}} := by rfl

@[simp]
theorem fiskStrategies_one : fiskStrategies 1 = {{1}} := by rfl

@[simp]
theorem fiskStrategies_two : fiskStrategies 2 = {{0, 1}, {2}} := by rfl

/-- Fisk's three-commodity network congestion game structure (Figure 1). -/
def fiskGame : CongestionGame (Fin 3) (Fin 3) where
  cost := fiskCost
  cost_continuousOn := by
    intro r
    fin_cases r
    · exact continuousOn_id
    · exact continuousOn_id
    · exact continuousOn_id.add continuousOn_const
  cost_monotoneOn := by
    intro r
    fin_cases r <;> intro x _ y _ hxy <;> dsimp [fiskCost] <;> linarith
  cost_nonneg := by
    intro r x hx
    fin_cases r <;> dsimp [fiskCost] <;> linarith
  strategies := fiskStrategies
  strategies_nonempty := by
    intro h
    fin_cases h <;> simp
  strategy_nonempty := by
    intro h s hs
    fin_cases h <;> simp only [fiskStrategies, Finset.mem_insert, Finset.mem_singleton] at hs <;>
      rcases hs with rfl | rfl <;> simp

@[simp]
theorem fiskGame_cost : fiskGame.cost = fiskCost := by rfl

@[simp]
theorem fiskGame_strategies : fiskGame.strategies = fiskStrategies := by rfl

/-- All resource cost functions in Fisk's network are strictly increasing on `[0, ∞)`. -/
theorem fiskGame_cost_strictMonoOn (r : Fin 3) :
    StrictMonoOn (fiskGame.cost r) (Set.Ici 0) := by
  fin_cases r <;> intro x _ y _ hxy <;> simp <;> linarith

/-- Base demand vector `d = (60, 6, 30)` in Fisk's network paradox (`d_{(a,b)} = 60`,
`d_{(b,c)} = 6`, `d_{(a,c)} = 30`). -/
def fiskDemand1 : Fin 3 → ℝ := ![60, 6, 30]

/-- Doubled demand vector `2d = (120, 12, 60)` in Fisk's network paradox (`d_{(a,b)} = 120`,
`d_{(b,c)} = 12`, `d_{(a,c)} = 60`). -/
def fiskDemand2 : Fin 3 → ℝ := ![120, 12, 60]

theorem isDemand_fiskDemand1 : IsDemand fiskDemand1 := by
  rw [isDemand_def]
  intro h
  fin_cases h <;> simp [fiskDemand1]

theorem isDemand_fiskDemand2 : IsDemand fiskDemand2 := by
  rw [isDemand_def]
  intro h
  fin_cases h <;> simp [fiskDemand2]

theorem fiskDemand1_le_fiskDemand2 : fiskDemand1 ≤ fiskDemand2 := by
  intro h
  fin_cases h <;> simp [fiskDemand1, fiskDemand2] <;> norm_num

/-- The unique Wardrop equilibrium flow for `fiskDemand1 = (60, 6, 30)`, routing `18` units of
commodity `(a,c)` along `{0, 1}` and `12` units along `{2}`. -/
def fiskFlow1 (h : Fin 3) (s : Finset (Fin 3)) : ℝ :=
  match h with
  | 0 => if s = {0} then 60 else 0
  | 1 => if s = {1} then 6 else 0
  | 2 => if s = {0, 1} then 18 else if s = {2} then 12 else 0

/-- The unique Wardrop equilibrium flow for `fiskDemand2 = (120, 12, 60)`, routing `6` units of
commodity `(a,c)` along `{0, 1}` and `54` units along `{2}`. -/
def fiskFlow2 (h : Fin 3) (s : Finset (Fin 3)) : ℝ :=
  match h with
  | 0 => if s = {0} then 120 else 0
  | 1 => if s = {1} then 12 else 0
  | 2 => if s = {0, 1} then 6 else if s = {2} then 54 else 0

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem pair_ne_singleton_two : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide

private theorem singleton_two_ne_pair : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide

private theorem fiskFlow1_flowLoad :
    fiskGame.flowLoad fiskFlow1 = ![78, 24, 12] := by
  ext r
  revert r
  refine fin3_forall ?_ ?_ ?_ <;>
    rw [fiskGame.flowLoad_def, Fin.sum_univ_three] <;>
    simp [fiskFlow1, pair_ne_singleton_two, singleton_two_ne_pair] <;>
    norm_num

private theorem fiskFlow2_flowLoad :
    fiskGame.flowLoad fiskFlow2 = ![126, 18, 54] := by
  ext r
  revert r
  refine fin3_forall ?_ ?_ ?_ <;>
    rw [fiskGame.flowLoad_def, Fin.sum_univ_three] <;>
    simp [fiskFlow2, pair_ne_singleton_two, singleton_two_ne_pair] <;>
    norm_num

private theorem fiskFlow1_isWardropEquilibriumWith :
    fiskGame.IsWardropEquilibriumWith fiskDemand1 fiskFlow1 ![78, 24, 102] := by
  rw [fiskGame.isWardropEquilibriumWith_def, fiskGame.isFeasibleFlow_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine fin3_forall ?_ ?_ ?_ <;> intro s <;> dsimp [fiskFlow1] <;> split_ifs <;> norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> intro s hs
    · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      simp [fiskFlow1, hs]
    · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      simp [fiskFlow1, hs]
    · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      push Not at hs
      simp [fiskFlow1, hs.1, hs.2]
  · refine fin3_forall ?_ ?_ ?_ <;>
      simp [fiskFlow1, fiskDemand1, pair_ne_singleton_two, singleton_two_ne_pair]
    norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> intro s hs _ <;>
      rw [fiskGame.strategyCost_def, fiskFlow1_flowLoad]
    · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp <;> norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> intro s hs _ <;>
      rw [fiskGame.strategyCost_def, fiskFlow1_flowLoad]
    · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp <;> norm_num

private theorem fiskFlow2_isWardropEquilibriumWith :
    fiskGame.IsWardropEquilibriumWith fiskDemand2 fiskFlow2 ![126, 18, 144] := by
  rw [fiskGame.isWardropEquilibriumWith_def, fiskGame.isFeasibleFlow_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine fin3_forall ?_ ?_ ?_ <;> intro s <;> dsimp [fiskFlow2] <;> split_ifs <;> norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> intro s hs
    · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      simp [fiskFlow2, hs]
    · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      simp [fiskFlow2, hs]
    · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      push Not at hs
      simp [fiskFlow2, hs.1, hs.2]
  · refine fin3_forall ?_ ?_ ?_ <;>
      simp [fiskFlow2, fiskDemand2, pair_ne_singleton_two, singleton_two_ne_pair]
    norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> intro s hs _ <;>
      rw [fiskGame.strategyCost_def, fiskFlow2_flowLoad]
    · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp <;> norm_num
  · refine fin3_forall ?_ ?_ ?_ <;> intro s hs _ <;>
      rw [fiskGame.strategyCost_def, fiskFlow2_flowLoad]
    · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
      subst hs
      simp
    · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp <;> norm_num

/-- The unique equilibrium load vector of `fiskGame` at `fiskDemand1 = (60, 6, 30)` is
`(78, 24, 12)`. -/
theorem fiskGame_eqLoad_demand1 :
    fiskGame.eqLoad fiskDemand1 = ![78, 24, 12] :=
  fiskGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn fiskGame_cost_strictMonoOn
    ((fiskGame.isEquilibriumLoad_def _ _).mpr
      ⟨fiskFlow1, fiskFlow1_isWardropEquilibriumWith.isWardropEquilibrium, fiskFlow1_flowLoad⟩)

/-- The unique equilibrium load vector of `fiskGame` at `fiskDemand2 = (120, 12, 60)` is
`(126, 18, 54)`. -/
theorem fiskGame_eqLoad_demand2 :
    fiskGame.eqLoad fiskDemand2 = ![126, 18, 54] :=
  fiskGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn fiskGame_cost_strictMonoOn
    ((fiskGame.isEquilibriumLoad_def _ _).mpr
      ⟨fiskFlow2, fiskFlow2_isWardropEquilibriumWith.isWardropEquilibrium, fiskFlow2_flowLoad⟩)

/-- At demand `fiskDemand1 = (60, 6, 30)`, the equilibrium cost of commodity `1` (`(b,c)`) in
Fisk's network is `24`. -/
theorem fiskGame_eqCost_demand1 :
    fiskGame.eqCost fiskDemand1 1 = 24 := by
  have h1 := fiskFlow1_isWardropEquilibriumWith.lam_eq_inf_of_pos (h := 1) (by
    simp [fiskDemand1])
  have h2 := fiskGame.eqCost_eq_inf_strategyCost
    fiskFlow1_isWardropEquilibriumWith.isWardropEquilibrium 1
  rw [h2, ← h1]
  rfl

/-- At the doubled demand `fiskDemand2 = (120, 12, 60)`, the equilibrium cost of commodity `1`
(`(b,c)`) in Fisk's network drops to `18`. -/
theorem fiskGame_eqCost_demand2 :
    fiskGame.eqCost fiskDemand2 1 = 18 := by
  have h1 := fiskFlow2_isWardropEquilibriumWith.lam_eq_inf_of_pos (h := 1) (by
    simp [fiskDemand2])
  have h2 := fiskGame.eqCost_eq_inf_strategyCost
    fiskFlow2_isWardropEquilibriumWith.isWardropEquilibrium 1
  rw [h2, ← h1]
  rfl

/-- Fisk's network paradox: doubling all commodity demands from `fiskDemand1 = (60, 6, 30)` to
`fiskDemand2 = (120, 12, 60)` satisfies `fiskDemand1 ≤ fiskDemand2` while strictly decreasing
the equilibrium cost of commodity `1` (`(b,c)`) from `24` to `18`. -/
theorem fiskGame_paradox :
    fiskDemand1 ≤ fiskDemand2 ∧
      fiskGame.eqCost fiskDemand2 1 < fiskGame.eqCost fiskDemand1 1 := by
  refine ⟨fiskDemand1_le_fiskDemand2, ?_⟩
  rw [fiskGame_eqCost_demand1, fiskGame_eqCost_demand2]
  norm_num

/-- Fisk's network does not admit a monotonic equilibrium selection (MES). -/
theorem fiskGame_not_hasMES : ¬ fiskGame.HasMES := by
  rw [fiskGame.hasMES_def]
  rintro ⟨x, hx⟩
  have hx1 : x fiskDemand1 = ![78, 24, 12] := by
    rw [← fiskGame_eqLoad_demand1]
    exact (fiskGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn fiskGame_cost_strictMonoOn
      (hx.isEquilibriumLoad isDemand_fiskDemand1)).symm
  have hx2 : x fiskDemand2 = ![126, 18, 54] := by
    rw [← fiskGame_eqLoad_demand2]
    exact (fiskGame.eqLoad_eq_of_isEquilibriumLoad_of_strictMonoOn fiskGame_cost_strictMonoOn
      (hx.isEquilibriumLoad isDemand_fiskDemand2)).symm
  have hle := hx.monotone isDemand_fiskDemand1 isDemand_fiskDemand2 fiskDemand1_le_fiskDemand2 1
  rw [hx1, hx2] at hle
  norm_num at hle

attribute [nolint defsWithUnderscore] CongestionGame.minBeckmannValue
  fiskCost fiskStrategies fiskGame fiskDemand1 fiskDemand2 fiskFlow1 fiskFlow2

end Papers.arxiv_2308_00434
