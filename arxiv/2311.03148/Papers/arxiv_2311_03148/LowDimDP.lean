module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rebecca Richter, Alberto De Marchi, Matthias Gerdts, "Collision Avoidance using Iterative Dynamic
and Nonlinear Programming with Adaptive Grid Refinements", arXiv:2311.03148,
https://arxiv.org/abs/2311.03148 (DOI: 10.23919/ECC64448.2024.10591064). Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical problem formulations, operators, and structural properties translated
and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2311_03148/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_03148.OverallProblem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Low-Dimensional Dynamic Programming Problem, Mayer Term, and Penalty Function

Formalization of the continuous-time low-dimensional optimal control problem `\label{eq:DPProb}`
(`LDP`), the Mayer terminal cost $\mathcal{M}$, and the collision avoidance penalty function
$\mathcal{P}$ from Section 2 (`Text/dynamic_programming.tex`,
lines 1–25) of Rebecca Richter, Alberto De Marchi, and Matthias Gerdts, *Collision Avoidance using
Iterative Dynamic and Nonlinear Programming with Adaptive Grid Refinements* (`arXiv:2311.03148`).

## Main declarations

- `Papers.arxiv_2311_03148.mayerCost`, `Papers.arxiv_2311_03148.mayerCostENNReal`,
  `Papers.arxiv_2311_03148.mayerCost_nonneg`, `Papers.arxiv_2311_03148.mayerCost_le_norm`,
  `Papers.arxiv_2311_03148.mayerCost_eq_zero_of_feasible`,
  `Papers.arxiv_2311_03148.exists_minimizer_mayerCost_of_isCompact`,
  `Papers.arxiv_2311_03148.mayerCost_eq_zero_iff_of_isCompact`,
  `Papers.arxiv_2311_03148.mayerCostENNReal_eq_top_iff`,
  `Papers.arxiv_2311_03148.mayerCostENNReal_ne_top_iff`,
  `Papers.arxiv_2311_03148.mayerCostENNReal_eq_ofReal`: real-valued and extended-nonnegative Mayer
  terminal cost $\mathcal{M}(w)$, minimizer attainment on compact state spaces, `⊤`
  characterization for unreachable targets, and agreement on reachable targets.
- `Papers.arxiv_2311_03148.penaltyFun`, `Papers.arxiv_2311_03148.penaltyFun_nonneg`,
  `Papers.arxiv_2311_03148.penaltyFun_le`,
  `Papers.arxiv_2311_03148.penaltyFun_eq_zero_of_feasible`,
  `Papers.arxiv_2311_03148.penaltyFun_lipschitz`,
  `Papers.arxiv_2311_03148.penaltyFun_continuous`,
  `Papers.arxiv_2311_03148.exists_minimizer_penaltyFun_of_isCompact`,
  `Papers.arxiv_2311_03148.penaltyFun_eq_zero_iff_of_isCompact`: collision penalty function
  $\mathcal{P}(w)$, global $1$-Lipschitz continuity on nonempty `X`, and zero-level
  characterization on compact `X`.
- `Papers.arxiv_2311_03148.IsLDPFeasible`, `Papers.arxiv_2311_03148.ldpCost`,
  `Papers.arxiv_2311_03148.intervalIntegrable_penaltyFun_of_continuousOn`,
  `Papers.arxiv_2311_03148.ldpCost_nonneg`,
  `Papers.arxiv_2311_03148.isLDPFeasible_comp_and_ldpCost_eq_zero_of_overallFeasible`,
  `Papers.arxiv_2311_03148.isMinOn_ldpCost_of_overallFeasible`,
  `Papers.arxiv_2311_03148.isLDPFeasible_comp_of_hasFDerivAt`: continuous-time low-dimensional
  problem `\label{eq:DPProb}`, interval integrability and nonnegativity of the objective, and the
  projection optimality bridge from `Papers.arxiv_2311_03148.IsOverallFeasible`.
- `Papers.arxiv_2311_03148.exists_ldp_projection_zero_cost_witness`,
  `Papers.arxiv_2311_03148.exists_mayerCostENNReal_top_witness`: concrete non-degenerate 2D-to-1D
  projection witness with zero `Papers.arxiv_2311_03148.ldpCost` and unreachable-target `⊤`
  witness.

## Source correspondence

- `Text/dynamic_programming.tex` (lines 1–25): `Papers.arxiv_2311_03148.IsLDPFeasible`,
  `Papers.arxiv_2311_03148.ldpCost`, `Papers.arxiv_2311_03148.mayerCost`,
  `Papers.arxiv_2311_03148.mayerCostENNReal`, `Papers.arxiv_2311_03148.penaltyFun`, and all
  structural
  and projection-optimality theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

open scoped ENNReal

/-! ### Mayer terminal cost -/

section MayerCost

/-- Mayer terminal cost $\mathcal{M}(w) = \inf \{\|b(x)\| \mid x \in X,\, \Omega(x) = w\}$ in
`ℝ` (evaluating to `sInf ∅ = 0` when the preimage fiber `{x ∈ X | Ω x = w}` is empty; see
`Papers.arxiv_2311_03148.mayerCostENNReal` for the `ℝ≥0∞`-valued variant returning `⊤` on empty
fibers). -/
noncomputable def mayerCost {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) : ℝ :=
  sInf ((fun x ↦ ‖b x‖) '' {x ∈ X | Ω x = w})

/-- Definitional unfolding of `Papers.arxiv_2311_03148.mayerCost`. -/
lemma mayerCost_def {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    mayerCost X Ω b w = sInf ((fun x ↦ ‖b x‖) '' {x ∈ X | Ω x = w}) :=
  rfl

/-- `Papers.arxiv_2311_03148.mayerCost` is unconditionally nonnegative in `ℝ`. -/
theorem mayerCost_nonneg {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ mayerCost X Ω b w := by
  rw [mayerCost_def]
  refine Real.sInf_nonneg fun y hy ↦ ?_
  rcases hy with ⟨x, _, rfl⟩
  exact norm_nonneg (b x)

private lemma bddBelow_mayerCost_image {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    BddBelow ((fun x ↦ ‖b x‖) '' {x ∈ X | Ω x = w}) :=
  ⟨0, fun _ ⟨x, _, hy⟩ ↦ hy ▸ norm_nonneg (b x)⟩

/-- Any `x ∈ X` projecting to `Ω x = w` upper-bounds `Papers.arxiv_2311_03148.mayerCost X Ω b w`
by
`‖b x‖`. -/
theorem mayerCost_le_norm {n_x n_w n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {w : EuclideanSpace ℝ (Fin n_w)} {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ X) (hΩ : Ω x = w) :
    mayerCost X Ω b w ≤ ‖b x‖ := by
  rw [mayerCost_def]
  exact csInf_le (bddBelow_mayerCost_image X Ω b w) ⟨x, ⟨hx, hΩ⟩, rfl⟩

/-- If some `x ∈ X` satisfies `Ω x = w` and `b x = 0`, then `mayerCost X Ω b w = 0`. -/
theorem mayerCost_eq_zero_of_feasible {n_x n_w n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {w : EuclideanSpace ℝ (Fin n_w)} {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ X) (hΩ : Ω x = w) (hb : b x = 0) :
    mayerCost X Ω b w = 0 := by
  refine le_antisymm ?_ (mayerCost_nonneg X Ω b w)
  exact (mayerCost_le_norm b hx hΩ).trans_eq (by rw [hb, norm_zero])

/-- When `X` is compact, the fiber `{x ∈ X | Ω x = w}` is nonempty, and both `Ω` and `b` are
continuous on `X`, the infimum defining `Papers.arxiv_2311_03148.mayerCost X Ω b w` is attained by
some `x ∈ X` with `Ω x = w`. -/
theorem exists_minimizer_mayerCost_of_isCompact {n_x n_w n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    (hX : IsCompact X) (hne : {x ∈ X | Ω x = w}.Nonempty)
    (hΩ : ContinuousOn Ω X) (hb : ContinuousOn b X) :
    ∃ x ∈ X, Ω x = w ∧ mayerCost X Ω b w = ‖b x‖ := by
  have hS_closed : IsClosed (X ∩ Ω ⁻¹' {w}) :=
    hΩ.preimage_isClosed_of_isClosed hX.isClosed isClosed_singleton
  have hS_compact : IsCompact {x ∈ X | Ω x = w} :=
    hX.of_isClosed_subset hS_closed (fun _ hx ↦ hx.1)
  have hb_norm : ContinuousOn (fun x ↦ ‖b x‖) {x ∈ X | Ω x = w} :=
    (continuous_norm.comp_continuousOn hb).mono (fun _ hx ↦ hx.1)
  obtain ⟨x, hx, hmin⟩ := hS_compact.exists_sInf_image_eq hne hb_norm
  exact ⟨x, hx.1, hx.2, hmin⟩

/-- When `X` is compact, `{x ∈ X | Ω x = w}` is nonempty, and `Ω`, `b` are continuous on `X`,
`mayerCost X Ω b w = 0` iff there exists `x ∈ X` with `Ω x = w` and `b x = 0`. -/
theorem mayerCost_eq_zero_iff_of_isCompact {n_x n_w n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    (hX : IsCompact X) (hne : {x ∈ X | Ω x = w}.Nonempty)
    (hΩ : ContinuousOn Ω X) (hb : ContinuousOn b X) :
    mayerCost X Ω b w = 0 ↔ ∃ x ∈ X, Ω x = w ∧ b x = 0 := by
  constructor
  · intro h0
    obtain ⟨x, hx, hΩx, hmin⟩ := exists_minimizer_mayerCost_of_isCompact hX hne hΩ hb
    refine ⟨x, hx, hΩx, norm_eq_zero.mp ?_⟩
    exact hmin.symm.trans h0
  · rintro ⟨x, hx, hΩx, hbx⟩
    exact mayerCost_eq_zero_of_feasible hx hΩx hbx

/-- Extended-nonnegative Mayer terminal cost in `ℝ≥0∞`, returning `⊤` whenever the fiber
`{x ∈ X | Ω x = w}` is empty (unreachable `w`). -/
noncomputable def mayerCostENNReal {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) : ℝ≥0∞ :=
  sInf ((fun x ↦ (‖b x‖₊ : ℝ≥0∞)) '' {x ∈ X | Ω x = w})

/-- Definitional unfolding of `Papers.arxiv_2311_03148.mayerCostENNReal`. -/
lemma mayerCostENNReal_def {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    mayerCostENNReal X Ω b w = sInf ((fun x ↦ (‖b x‖₊ : ℝ≥0∞)) '' {x ∈ X | Ω x = w}) :=
  rfl

/-- Any `x ∈ X` with `Ω x = w` upper-bounds `mayerCostENNReal X Ω b w` by `(‖b x‖₊ : ℝ≥0∞)`. -/
theorem mayerCostENNReal_le_coe {n_x n_w n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {w : EuclideanSpace ℝ (Fin n_w)} {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ X) (hΩ : Ω x = w) :
    mayerCostENNReal X Ω b w ≤ (‖b x‖₊ : ℝ≥0∞) := by
  rw [mayerCostENNReal_def]
  exact sInf_le ⟨x, ⟨hx, hΩ⟩, rfl⟩

/-- `mayerCostENNReal X Ω b w = ⊤` if and only if `w` has no preimage in `X` under `Ω`. -/
theorem mayerCostENNReal_eq_top_iff {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    mayerCostENNReal X Ω b w = ⊤ ↔ {x ∈ X | Ω x = w} = ∅ := by
  rw [mayerCostENNReal_def, sInf_eq_top]
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    exact ENNReal.coe_ne_top (h _ ⟨x, hx, rfl⟩)
  · rintro h a ⟨x, hx, _⟩
    rw [h] at hx
    exact False.elim hx

/-- `mayerCostENNReal X Ω b w ≠ ⊤` if and only if the fiber `{x ∈ X | Ω x = w}` is nonempty. -/
theorem mayerCostENNReal_ne_top_iff {n_x n_w n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    mayerCostENNReal X Ω b w ≠ ⊤ ↔ {x ∈ X | Ω x = w}.Nonempty := by
  rw [ne_eq, mayerCostENNReal_eq_top_iff, Set.nonempty_iff_ne_empty]

/-- On reachable targets (`{x ∈ X | Ω x = w}.Nonempty`), `mayerCostENNReal` agrees with
`ENNReal.ofReal (mayerCost X Ω b w)`. -/
theorem mayerCostENNReal_eq_ofReal {n_x n_w n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {w : EuclideanSpace ℝ (Fin n_w)} (hne : {x ∈ X | Ω x = w}.Nonempty) :
    mayerCostENNReal X Ω b w = ENNReal.ofReal (mayerCost X Ω b w) := by
  have hne_top : mayerCostENNReal X Ω b w ≠ ⊤ :=
    (mayerCostENNReal_ne_top_iff X Ω b w).mpr hne
  have htoReal : (mayerCostENNReal X Ω b w).toReal = mayerCost X Ω b w := by
    rw [mayerCostENNReal_def, ENNReal.toReal_sInf, Set.image_image, mayerCost_def]
    · simp only [ENNReal.coe_toReal, coe_nnNorm]
    · rintro _ ⟨_, _, rfl⟩
      exact ENNReal.coe_ne_top
  rw [← htoReal, ENNReal.ofReal_toReal hne_top]

end MayerCost

/-! ### Collision avoidance penalty function -/

section PenaltyFunction

/-- Collision avoidance penalty function
$\mathcal{P}(w) = \inf_{x \in X} \{\|\Omega(x) - w\| + \|\max\{0, g(x)\}\|\}$ in `ℝ`. -/
noncomputable def penaltyFun {n_x n_w n_g : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) : ℝ :=
  sInf ((fun x ↦ ‖Ω x - w‖ + ‖posPartVec (g x)‖) '' X)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.penaltyFun`. -/
lemma penaltyFun_def {n_x n_w n_g : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    penaltyFun X Ω g w = sInf ((fun x ↦ ‖Ω x - w‖ + ‖posPartVec (g x)‖) '' X) :=
  rfl

/-- `Papers.arxiv_2311_03148.penaltyFun` is unconditionally nonnegative in `ℝ`. -/
theorem penaltyFun_nonneg {n_x n_w n_g : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ penaltyFun X Ω g w := by
  rw [penaltyFun_def]
  refine Real.sInf_nonneg fun y hy ↦ ?_
  rcases hy with ⟨x, _, rfl⟩
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma bddBelow_penaltyFun_image {n_x n_w n_g : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) :
    BddBelow ((fun x ↦ ‖Ω x - w‖ + ‖posPartVec (g x)‖) '' X) :=
  ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ add_nonneg (norm_nonneg _) (norm_nonneg _)⟩

/-- Any `x ∈ X` upper-bounds `Papers.arxiv_2311_03148.penaltyFun X Ω g w` by
`‖Ω x - w‖ + ‖posPartVec (g x)‖`. -/
theorem penaltyFun_le {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ X) :
    penaltyFun X Ω g w ≤ ‖Ω x - w‖ + ‖posPartVec (g x)‖ := by
  rw [penaltyFun_def]
  exact csInf_le (bddBelow_penaltyFun_image X Ω g w) ⟨x, hx, rfl⟩

/-- If some `x ∈ X` satisfies `Ω x = w` and `IsCompNonpos (g x)`, then `penaltyFun X Ω g w = 0`.
-/
theorem penaltyFun_eq_zero_of_feasible {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)} {x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ X) (hΩ : Ω x = w) (hg : IsCompNonpos (g x)) :
    penaltyFun X Ω g w = 0 := by
  refine le_antisymm ?_ (penaltyFun_nonneg X Ω g w)
  have h1 : ‖Ω x - w‖ = 0 := by rw [hΩ, sub_self, norm_zero]
  have h2 : ‖posPartVec (g x)‖ = 0 := (norm_posPartVec_eq_zero_iff (g x)).mpr hg
  exact (penaltyFun_le Ω g w hx).trans_eq (by rw [h1, h2, add_zero])

private lemma penaltyFun_sub_le_norm {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (hX : X.Nonempty) (u v : EuclideanSpace ℝ (Fin n_w)) :
    penaltyFun X Ω g u - penaltyFun X Ω g v ≤ ‖u - v‖ := by
  have h_le : penaltyFun X Ω g u - ‖u - v‖ ≤ penaltyFun X Ω g v := by
    rw [penaltyFun_def (w := v)]
    refine le_csInf (hX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have htri : ‖Ω x - u‖ ≤ ‖Ω x - v‖ + ‖u - v‖ :=
      (norm_sub_le_norm_sub_add_norm_sub (Ω x) v u).trans_eq (by rw [norm_sub_rev v u])
    linarith [penaltyFun_le Ω g u hx]
  linarith

/-- On nonempty `X`, `Papers.arxiv_2311_03148.penaltyFun X Ω g` is globally `1`-Lipschitz:
`|penaltyFun X Ω g w₁ - penaltyFun X Ω g w₂| ≤ ‖w₁ - w₂‖`. -/
theorem penaltyFun_lipschitz {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (hX : X.Nonempty) (w₁ w₂ : EuclideanSpace ℝ (Fin n_w)) :
    |penaltyFun X Ω g w₁ - penaltyFun X Ω g w₂| ≤ ‖w₁ - w₂‖ := by
  refine abs_sub_le_iff.mpr ⟨penaltyFun_sub_le_norm Ω g hX w₁ w₂, ?_⟩
  rw [norm_sub_rev w₁ w₂]
  exact penaltyFun_sub_le_norm Ω g hX w₂ w₁

/-- On nonempty `X`, `Papers.arxiv_2311_03148.penaltyFun X Ω g` is continuous everywhere. -/
theorem penaltyFun_continuous {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (hX : X.Nonempty) :
    Continuous (penaltyFun X Ω g) := by
  have hLip : LipschitzWith 1 (penaltyFun X Ω g) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact penaltyFun_lipschitz Ω g hX w₁ w₂
  exact hLip.continuous

/-- When `X` is compact and nonempty and `Ω`, `g` are continuous on `X`, the infimum defining
`Papers.arxiv_2311_03148.penaltyFun X Ω g w` is attained by some `x ∈ X`. -/
theorem exists_minimizer_penaltyFun_of_isCompact {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    (hX : IsCompact X) (hne : X.Nonempty)
    (hΩ : ContinuousOn Ω X) (hg : ContinuousOn g X)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    ∃ x ∈ X, penaltyFun X Ω g w = ‖Ω x - w‖ + ‖posPartVec (g x)‖ := by
  have h1 : ContinuousOn (fun x ↦ ‖Ω x - w‖) X :=
    continuous_norm.comp_continuousOn (hΩ.sub continuousOn_const)
  have h2 : ContinuousOn (fun x ↦ ‖posPartVec (g x)‖) X :=
    continuous_norm.comp_continuousOn (continuous_posPartVec.comp_continuousOn hg)
  exact hX.exists_sInf_image_eq hne (h1.add h2)

/-- When `X` is compact and nonempty and `Ω`, `g` are continuous on `X`,
`penaltyFun X Ω g w = 0` iff there exists `x ∈ X` with `Ω x = w` and `IsCompNonpos (g x)`. -/
theorem penaltyFun_eq_zero_iff_of_isCompact {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    (hX : IsCompact X) (hne : X.Nonempty)
    (hΩ : ContinuousOn Ω X) (hg : ContinuousOn g X)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    penaltyFun X Ω g w = 0 ↔ ∃ x ∈ X, Ω x = w ∧ IsCompNonpos (g x) := by
  constructor
  · intro h0
    obtain ⟨x, hx, hmin⟩ := exists_minimizer_penaltyFun_of_isCompact hX hne hΩ hg w
    have hsum : ‖Ω x - w‖ + ‖posPartVec (g x)‖ = 0 := hmin.symm.trans h0
    have hpair := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp hsum
    refine ⟨x, hx, ?_, (norm_posPartVec_eq_zero_iff (g x)).mp hpair.2⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp hpair.1)
  · rintro ⟨x, hx, hΩx, hgx⟩
    exact penaltyFun_eq_zero_of_feasible hx hΩx hgx

end PenaltyFunction

/-! ### Continuous low-dimensional dynamic programming problem (`LDP`) -/

section LowDimProblem

/-- Feasibility for the continuous-time low-dimensional optimal control problem
`\label{eq:DPProb}` (`LDP`): `(w, v, τ_f)` satisfies `0 < τ_f`, `τ_f ∈ [T_min, T_max]`, initial
condition `w 0 = Ω x₀`, and for every `τ ∈ [0, τ_f]`, state/control inclusion `w τ ∈ W`,
`v τ ∈ V`, and ODE dynamics `HasDerivWithinAt w (f_bar (w τ) (v τ)) (Set.Icc 0 τ_f) τ`. -/
def IsLDPFeasible {n_x n_w n_v : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin n_w))) (V : Set (EuclideanSpace ℝ (Fin n_v)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n_w)) (v : ℝ → EuclideanSpace ℝ (Fin n_v))
    (τ_f : ℝ) : Prop :=
  0 < τ_f ∧ τ_f ∈ Set.Icc T_min T_max ∧ w 0 = Ω x₀ ∧
    ∀ τ ∈ Set.Icc 0 τ_f,
      w τ ∈ W ∧ v τ ∈ V ∧ HasDerivWithinAt w (f_bar (w τ) (v τ)) (Set.Icc 0 τ_f) τ

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsLDPFeasible`. -/
lemma isLDPFeasible_def {n_x n_w n_v : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin n_w))) (V : Set (EuclideanSpace ℝ (Fin n_v)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin n_w)) (v : ℝ → EuclideanSpace ℝ (Fin n_v))
    (τ_f : ℝ) :
    IsLDPFeasible W V Ω f_bar x₀ T_min T_max w v τ_f =
      (0 < τ_f ∧ τ_f ∈ Set.Icc T_min T_max ∧ w 0 = Ω x₀ ∧
        ∀ τ ∈ Set.Icc 0 τ_f,
          w τ ∈ W ∧ v τ ∈ V ∧ HasDerivWithinAt w (f_bar (w τ) (v τ)) (Set.Icc 0 τ_f) τ) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2311_03148.IsLDPFeasible`. -/
@[simp, grind =]
lemma isLDPFeasible_iff {n_x n_w n_v : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n_w)} {v : ℝ → EuclideanSpace ℝ (Fin n_v)}
    {τ_f : ℝ} :
    IsLDPFeasible W V Ω f_bar x₀ T_min T_max w v τ_f ↔
      0 < τ_f ∧ τ_f ∈ Set.Icc T_min T_max ∧ w 0 = Ω x₀ ∧
        ∀ τ ∈ Set.Icc 0 τ_f,
          w τ ∈ W ∧ v τ ∈ V ∧ HasDerivWithinAt w (f_bar (w τ) (v τ)) (Set.Icc 0 τ_f) τ :=
  Iff.rfl

/-- Objective functional of the continuous-time low-dimensional problem `\label{eq:DPProb}`:
$\mathcal{M}(w(\tau_f)) + \rho \int_0^{\tau_f} \mathcal{P}(w(\tau))\,\mathrm{d}\tau$. -/
noncomputable def ldpCost {n_x n_w n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin n_w)) (τ_f : ℝ) : ℝ :=
  mayerCost X Ω b (w τ_f) + ρ * ∫ τ in (0 : ℝ)..τ_f, penaltyFun X Ω g (w τ)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.ldpCost`. -/
lemma ldpCost_def {n_x n_w n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin n_w)) (τ_f : ℝ) :
    ldpCost X Ω g b ρ w τ_f =
      mayerCost X Ω b (w τ_f) + ρ * ∫ τ in (0 : ℝ)..τ_f, penaltyFun X Ω g (w τ) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2311_03148.ldpCost`. -/
@[simp, grind =]
lemma ldpCost_apply {n_x n_w n_g n_b : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin n_w)) (τ_f : ℝ) :
    ldpCost X Ω g b ρ w τ_f =
      mayerCost X Ω b (w τ_f) + ρ * ∫ τ in (0 : ℝ)..τ_f, penaltyFun X Ω g (w τ) :=
  rfl

/-- If `X` is nonempty and `w` is continuous on `[0, τ_f]` with `0 ≤ τ_f`, then
`τ ↦ penaltyFun X Ω g (w τ)` is interval integrable on `0..τ_f`. -/
theorem intervalIntegrable_penaltyFun_of_continuousOn {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (hX : X.Nonempty) {w : ℝ → EuclideanSpace ℝ (Fin n_w)} {τ_f : ℝ}
    (hτ : 0 ≤ τ_f) (hw : ContinuousOn w (Set.Icc 0 τ_f)) :
    IntervalIntegrable (fun τ ↦ penaltyFun X Ω g (w τ)) MeasureTheory.volume 0 τ_f :=
  ((penaltyFun_continuous Ω g hX).comp_continuousOn hw).intervalIntegrable_of_Icc hτ

/-- If `0 ≤ ρ`, `0 ≤ τ_f`, `X` is nonempty, and `w` is continuous on `[0, τ_f]`, then
`0 ≤ ldpCost X Ω g b ρ w τ_f`. -/
theorem ldpCost_nonneg {n_x n_w n_g n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hX : X.Nonempty)
    {w : ℝ → EuclideanSpace ℝ (Fin n_w)} {τ_f : ℝ}
    (hτ : 0 ≤ τ_f) (hw : ContinuousOn w (Set.Icc 0 τ_f)) :
    0 ≤ ldpCost X Ω g b ρ w τ_f := by
  rw [ldpCost_def]
  have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..τ_f, penaltyFun X Ω g (w τ) := by
    have hmono := intervalIntegral.integral_mono_on hτ intervalIntegrable_const
      (intervalIntegrable_penaltyFun_of_continuousOn Ω g hX hτ hw)
      fun _ _ ↦ penaltyFun_nonneg X Ω g _
    simpa only [intervalIntegral.integral_zero] using hmono
  exact add_nonneg (mayerCost_nonneg X Ω b (w τ_f)) (mul_nonneg hρ hint_nonneg)

/-- Any `IsLDPFeasible` trajectory has nonnegative `ldpCost` when `0 ≤ ρ` and `X.Nonempty`. -/
theorem ldpCost_nonneg_of_isLDPFeasible {n_x n_w n_v n_g n_b : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n_w)} {v : ℝ → EuclideanSpace ℝ (Fin n_v)} {τ_f : ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hX : X.Nonempty)
    (h_ldp : IsLDPFeasible W V Ω f_bar x₀ T_min T_max w v τ_f) :
    0 ≤ ldpCost X Ω g b ρ w τ_f := by
  rcases (isLDPFeasible_iff).mp h_ldp with ⟨hτ_pos, _, _, hall⟩
  have hw : ContinuousOn w (Set.Icc 0 τ_f) :=
    HasDerivWithinAt.continuousOn fun τ hτ ↦ (hall τ hτ).2.2
  exact ldpCost_nonneg Ω g b hρ hX hτ_pos.le hw

/-- **Projection optimality bridge**: any overall-feasible trajectory `(x, u, T)` satisfying
`IsOverallFeasible` under a mapping `Set.MapsTo Ω X W` and reduced-order dynamics
`HasDerivWithinAt (Ω ∘ x) (f_bar (Ω (x t)) (v t)) (Set.Icc 0 T) t` with `v t ∈ V` yields an
`IsLDPFeasible` trajectory `(Ω ∘ x, v, T)` with zero objective `ldpCost X Ω g b ρ (Ω ∘ x) T = 0`.
-/
theorem isLDPFeasible_comp_and_ldpCost_eq_zero_of_overallFeasible
    {n_x n_u n_g n_b n_w n_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h_ov : IsOverallFeasible X U f g b x₀ T_min T_max x u T)
    (hΩ_map : Set.MapsTo Ω X W)
    (v : ℝ → EuclideanSpace ℝ (Fin n_v))
    (hv : ∀ t ∈ Set.Icc 0 T,
      v t ∈ V ∧ HasDerivWithinAt (Ω ∘ x) (f_bar (Ω (x t)) (v t)) (Set.Icc 0 T) t)
    (ρ : ℝ) :
    IsLDPFeasible W V Ω f_bar x₀ T_min T_max (Ω ∘ x) v T ∧
      ldpCost X Ω g b ρ (Ω ∘ x) T = 0 := by
  rcases (isOverallFeasible_iff).mp h_ov with ⟨hT, hTIcc, hx0, hb, hall⟩
  refine ⟨(isLDPFeasible_iff).mpr ⟨hT, hTIcc, congrArg Ω hx0, fun τ hτ ↦ ?_⟩, ?_⟩
  · exact ⟨hΩ_map (hall τ hτ).1, (hv τ hτ).1, (hv τ hτ).2⟩
  · rw [ldpCost_def]
    have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
    have hm : mayerCost X Ω b ((Ω ∘ x) T) = 0 :=
      mayerCost_eq_zero_of_feasible (hall T hT_mem).1 rfl hb
    have hint_zero : ∫ τ in (0 : ℝ)..T, penaltyFun X Ω g ((Ω ∘ x) τ) = 0 := by
      have hcongr :
          Set.EqOn (fun τ ↦ penaltyFun X Ω g ((Ω ∘ x) τ)) (fun _ ↦ 0) (Set.uIcc 0 T) := by
        intro τ hτ
        rw [Set.uIcc_of_le hT.le] at hτ
        exact penaltyFun_eq_zero_of_feasible (hall τ hτ).1 rfl (hall τ hτ).2.2.1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hm, hint_zero, mul_zero, add_zero]

/-- Under `0 ≤ ρ`, the projected trajectory `(Ω ∘ x, v, T)` from an overall-feasible trajectory
`(x, u, T)` is `IsLDPFeasible` and is a global minimizer (`IsMinOn`) of `ldpCost` over all
`IsLDPFeasible` trajectories. -/
theorem isMinOn_ldpCost_of_overallFeasible
    {n_x n_u n_g n_b n_w n_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h_ov : IsOverallFeasible X U f g b x₀ T_min T_max x u T)
    (hΩ_map : Set.MapsTo Ω X W)
    (v : ℝ → EuclideanSpace ℝ (Fin n_v))
    (hv : ∀ t ∈ Set.Icc 0 T,
      v t ∈ V ∧ HasDerivWithinAt (Ω ∘ x) (f_bar (Ω (x t)) (v t)) (Set.Icc 0 T) t)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsLDPFeasible W V Ω f_bar x₀ T_min T_max (Ω ∘ x) v T ∧
      IsMinOn
        (fun q : (ℝ → EuclideanSpace ℝ (Fin n_w)) ×
            (ℝ → EuclideanSpace ℝ (Fin n_v)) × ℝ ↦
          ldpCost X Ω g b ρ q.1 q.2.2)
        {q | IsLDPFeasible W V Ω f_bar x₀ T_min T_max q.1 q.2.1 q.2.2}
        (Ω ∘ x, v, T) := by
  obtain ⟨h_feas, h_zero⟩ :=
    isLDPFeasible_comp_and_ldpCost_eq_zero_of_overallFeasible f_bar h_ov hΩ_map v hv ρ
  rcases (isOverallFeasible_iff).mp h_ov with ⟨hT, _, _, _, hall⟩
  have hX : X.Nonempty := ⟨x 0, (hall 0 ⟨le_rfl, hT.le⟩).1⟩
  refine ⟨h_feas, fun q hq ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq] at hq ⊢
  rw [h_zero]
  exact ldpCost_nonneg_of_isLDPFeasible g b hρ hX hq

/-- Fréchet-chain-rule specialization of the projection optimality bridge: if `Ω` is Fréchet
differentiable at every `y ∈ X` with derivative `DΩ y` and satisfies the projection identity
`DΩ (x t) (f (x t) (u t)) = f_bar (Ω (x t)) (v t)` on `[0, T]`, then any `IsOverallFeasible`
trajectory `(x, u, T)` projects to an `IsLDPFeasible` trajectory `(Ω ∘ x, v, T)` with zero
`ldpCost`. -/
theorem isLDPFeasible_comp_of_hasFDerivAt
    {n_x n_u n_g n_b n_w n_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h_ov : IsOverallFeasible X U f g b x₀ T_min T_max x u T)
    (hΩ_map : Set.MapsTo Ω X W)
    (DΩ : EuclideanSpace ℝ (Fin n_x) →
      EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_w))
    (hDΩ : ∀ y ∈ X, HasFDerivAt Ω (DΩ y) y)
    (v : ℝ → EuclideanSpace ℝ (Fin n_v))
    (hv : ∀ t ∈ Set.Icc 0 T,
      v t ∈ V ∧ DΩ (x t) (f (x t) (u t)) = f_bar (Ω (x t)) (v t))
    (ρ : ℝ) :
    IsLDPFeasible W V Ω f_bar x₀ T_min T_max (Ω ∘ x) v T ∧
      ldpCost X Ω g b ρ (Ω ∘ x) T = 0 := by
  have hall := ((isOverallFeasible_iff).mp h_ov).2.2.2.2
  refine isLDPFeasible_comp_and_ldpCost_eq_zero_of_overallFeasible f_bar h_ov hΩ_map v
    (fun t ht ↦ ?_) ρ
  have hx_mem : x t ∈ X := (hall t ht).1
  have hx_deriv : HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t := (hall t ht).2.2.2
  have hcomp : HasDerivWithinAt (Ω ∘ x) (DΩ (x t) (f (x t) (u t))) (Set.Icc 0 T) t :=
    (hDΩ (x t) hx_mem).comp_hasDerivWithinAt t hx_deriv
  exact ⟨(hv t ht).1, (hv t ht).2 ▸ hcomp⟩

end LowDimProblem

/-! ### Non-degenerate 2D-to-1D projection witness -/

section Witness

/-- Concrete non-degenerate `2D → 1D` projection witness obtained by projecting the 2D
double-integrator trajectory witness
(`Papers.arxiv_2311_03148.exists_overallFeasible_doubleIntegrator_witness`) under `Ω(x₀, x₁) =
x₀`,
`f_bar(w, v) = v`, and `v(t) = 1`, yielding an `IsLDPFeasible` trajectory with zero `ldpCost` and
distinct endpoints `w 0 ≠ w τ_f`. -/
theorem exists_ldp_projection_zero_cost_witness (ρ : ℝ) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
    let W : Set (EuclideanSpace ℝ (Fin 1)) :=
      {w | w 0 ∈ Set.Icc 0 1}
    let V : Set (EuclideanSpace ℝ (Fin 1)) :=
      {v | v 0 ∈ Set.Icc (-1) 1}
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x 0]
    let f_bar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ v ↦ v
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1 / 25 - ((x 0 - 1 / 2) ^ 2 + (x 1) ^ 2)]
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
    ∃ (w : ℝ → EuclideanSpace ℝ (Fin 1)) (v : ℝ → EuclideanSpace ℝ (Fin 1)) (τ_f : ℝ),
      IsLDPFeasible W V Ω f_bar x₀ (1 / 2) 2 w v τ_f ∧
        ldpCost X Ω g b ρ w τ_f = 0 ∧
        w 0 ≠ w τ_f := by
  intro X W V Ω f_bar g b x₀
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    {v | v 0 ∈ Set.Icc (-1) 1}
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun _ v ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, v 0]
  obtain ⟨x, u, T, h_ov⟩ := exists_overallFeasible_doubleIntegrator_witness
  change IsOverallFeasible X U f g b x₀ (1 / 2) 2 x u T at h_ov
  let projCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hproj_eq : ∀ y : EuclideanSpace ℝ (Fin 2), Ω y = projCLM y := by
    intro y
    ext i
    fin_cases i
    simp [projCLM, Ω]
  have hΩ_eq : Ω = projCLM := funext hproj_eq
  have hDΩ : ∀ y ∈ X, HasFDerivAt Ω projCLM y := by
    intro y _
    rw [hΩ_eq]
    exact projCLM.hasFDerivAt
  have hΩ_map : Set.MapsTo Ω X W := fun y hy ↦ hy.1
  let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
  have hv : ∀ t ∈ Set.Icc 0 T,
      v t ∈ V ∧ projCLM (f (x t) (u t)) = f_bar (Ω (x t)) (v t) := by
    intro t _
    refine ⟨?_, ?_⟩
    · simp only [V, Set.mem_ofPred_eq, Set.mem_Icc, v]
      norm_num
    · ext i
      fin_cases i
      simp [projCLM, f, f_bar, v]
  obtain ⟨h_feas, h_cost⟩ := isLDPFeasible_comp_of_hasFDerivAt f_bar h_ov hΩ_map
    (fun _ ↦ projCLM) hDΩ v hv ρ
  refine ⟨Ω ∘ x, v, T, h_feas, h_cost, ?_⟩
  rcases (isOverallFeasible_iff).mp h_ov with ⟨_, _, hx0, hb, _⟩
  intro heq
  have h0_eq : (Ω ∘ x) 0 0 = 0 := by
    simp [Ω, hx0, x₀]
  have hb0 : x T 0 - 1 = 0 := by
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hb
    simpa [b] using h
  have hT_eq : (Ω ∘ x) T 0 = 1 := by
    change x T 0 = 1
    linarith
  have heq0 := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) heq
  linarith

/-- Unreachable-target witness on the 2D-to-1D projection setup: for `w = (2)`, the fiber
`{x ∈ X | Ω x = w}` is empty, so `mayerCostENNReal X Ω b w = ⊤` (whereas `ℝ`-valued
`mayerCost X Ω b w` defaults to `sInf ∅ = 0`). -/
theorem exists_mayerCostENNReal_top_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x 0]
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let w : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![2]
    mayerCostENNReal X Ω b w = ⊤ ∧ mayerCost X Ω b w = 0 := by
  intro X Ω b w
  have hempty : {x ∈ X | Ω x = w} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxX, hxΩ⟩ ↦ ?_
    have h0 : x 0 = 2 := by
      have h := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hxΩ
      simpa [Ω, w] using h
    have hle : x 0 ≤ 1 := hxX.1.2
    linarith
  refine ⟨(mayerCostENNReal_eq_top_iff X Ω b w).mpr hempty, ?_⟩
  rw [mayerCost_def, hempty, Set.image_empty, Real.sInf_empty]

end Witness

end Papers.arxiv_2311_03148
