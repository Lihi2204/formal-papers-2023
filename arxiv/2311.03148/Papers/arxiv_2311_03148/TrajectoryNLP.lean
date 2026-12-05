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

public import Papers.arxiv_2311_03148.OverallProblem

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# High-Dimensional Trajectory NLP, Full Time Discretization, and Inverse Space Mapping

Formalization of the high-dimensional trajectory generation problem (`HDP`), its full
time-discretized nonlinear program counterpart, and the inverse
problem from Sections 3 and 3.1 of Rebecca Richter, Alberto De Marchi,
and Matthias Gerdts, *Collision Avoidance using Iterative Dynamic and Nonlinear Programming with
Adaptive Grid Refinements* (`arXiv:2311.03148`).

## Main declarations

- `Papers.arxiv_2311_03148.IsHDPFeasible`, `Papers.arxiv_2311_03148.isHDPFeasible_def`,
  `Papers.arxiv_2311_03148.isHDPFeasible_iff`,
  `Papers.arxiv_2311_03148.IsHDPFeasible.waypoint_eq`,
  `Papers.arxiv_2311_03148.IsHDPFeasible.waypoint_eq_of_eq_last`:
  continuous-time trajectory feasibility for `\label{eq:LL_Problem}` (`HDP`) and waypoint recovery
  under $p_j(x) = \Omega(x) - w_j$.
- `Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible`,
  `Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible_of_terminal_imp`:
  embedding of obstacle-avoiding `HDP` trajectories into
  `Papers.arxiv_2311_03148.IsOverallFeasible`
  under explicit terminal compatibility.
- `Papers.arxiv_2311_03148.erratum_hdp_without_terminal_condition`:
  concrete $2$-state counterexample showing that obstacle-avoiding `HDP` feasibility with a
  terminal-compatible low-dimensional waypoint $w_M$ need not satisfy $b(x(T)) = 0$ without an
  explicit terminal implication on the fiber of $\Omega$.
- `Papers.arxiv_2311_03148.IsDiscHDPFeasible`, `Papers.arxiv_2311_03148.isDiscHDPFeasible_def`,
  `Papers.arxiv_2311_03148.isDiscHDPFeasible_iff`,
  `Papers.arxiv_2311_03148.IsDiscHDPFeasible.explicitEuler`,
  `Papers.arxiv_2311_03148.IsDiscHDPFeasible.explicitEuler_of_isCompNonpos`:
  full time-discretized NLP feasibility and specialization to explicit Euler dynamics and
  obstacle-avoiding state sequences.
- `Papers.arxiv_2311_03148.IsSpaceMappingFeasible`,
`Papers.arxiv_2311_03148.isSpaceMappingFeasible_def`,
  `Papers.arxiv_2311_03148.isSpaceMappingFeasible_iff`,
  `Papers.arxiv_2311_03148.spaceMappingObj`,
  `Papers.arxiv_2311_03148.spaceMappingObj_def`,
  `Papers.arxiv_2311_03148.spaceMappingObj_apply`,
  `Papers.arxiv_2311_03148.exists_isSpaceMappingFeasible_iff`,
  `Papers.arxiv_2311_03148.isMinOn_spaceMapping_slack`,
  `Papers.arxiv_2311_03148.eq_of_isMinOn_spaceMapping_slack`,
  `Papers.arxiv_2311_03148.isMinOn_spaceMapping_iff_reduced`,
  `Papers.arxiv_2311_03148.exists_spaceMapping_feasible_and_infeasible_witness`:
  inverse space-mapping problem `\label{eq:SpaceMapping}`, slack-variable elimination for
  $\varrho_2 \ge 0$, uniqueness of $\sigma = g(x)$ when $\varrho_2 > 0$, and concrete reachable vs.
  obstacle-infeasible waypoint witness.

## Source correspondence

- `Text/nonlinear_programming.tex` (`\label{eq:LL_Problem}`,
  lines 1–29): `Papers.arxiv_2311_03148.IsHDPFeasible`,
  `Papers.arxiv_2311_03148.IsHDPFeasible.waypoint_eq`,
  `Papers.arxiv_2311_03148.IsHDPFeasible.waypoint_eq_of_eq_last`,
  `Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible`,
  `Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible_of_terminal_imp`,
  `Papers.arxiv_2311_03148.erratum_hdp_without_terminal_condition`,
  `Papers.arxiv_2311_03148.IsDiscHDPFeasible`,
  `Papers.arxiv_2311_03148.IsDiscHDPFeasible.explicitEuler`,
  `Papers.arxiv_2311_03148.IsDiscHDPFeasible.explicitEuler_of_isCompNonpos`.
- `Text/space_mapping.tex` (`\label{eq:SpaceMapping}`,
  lines 1–21): `Papers.arxiv_2311_03148.IsSpaceMappingFeasible`,
  `Papers.arxiv_2311_03148.spaceMappingObj`,
  `Papers.arxiv_2311_03148.exists_isSpaceMappingFeasible_iff`,
  `Papers.arxiv_2311_03148.isMinOn_spaceMapping_slack`,
  `Papers.arxiv_2311_03148.eq_of_isMinOn_spaceMapping_slack`,
  `Papers.arxiv_2311_03148.isMinOn_spaceMapping_iff_reduced`,
  `Papers.arxiv_2311_03148.exists_spaceMapping_feasible_and_infeasible_witness`.

## Formalization Notes

In `Text/nonlinear_programming.tex` (line 27), it is stated that if
a trajectory solving `\label{eq:LL_Problem}` avoids obstacles ($g(x(t)) \le 0$), then it is a
valid solution to `\label{eq:OverallProb}`. Because `\label{eq:LL_Problem}` omits the terminal
constraint $b(x(T)) = 0$ and the waypoint constraint $p_M(x(T)) = \Omega(x(T)) - w_M = 0$ only
constrains $\Omega(x(T))$ rather than the full fiber $\Omega^{-1}(w_M)$, an obstacle-avoiding
`HDP` trajectory can satisfy `IsHDPFeasible` even when $w_M$ admits some $y \in X$ with
$\Omega(y) = w_M$ and $b(y) = 0$ while $b(x(T)) \ne 0$
(`Papers.arxiv_2311_03148.erratum_hdp_without_terminal_condition`). Requiring `τ (Fin.last M) ≠ 0`
and
the terminal implication `p (Fin.last M) z = 0 → b z = 0` on `X` repairs the deduction
(`Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible_of_terminal_imp`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

/-! ### High-dimensional trajectory generation problem (HDP) -/

section HighDimProblem

/-- Continuous-time feasibility for the high-dimensional trajectory generation problem (`HDP`):
`(x, u, T)` satisfies `0 < T`, `T ∈ [T_min, T_max]`, initial condition
`x 0 = x₀`, waypoint constraints `p j (x (scaledWaypointTime T τ j)) = 0` for all `j : Fin (M + 1)`,
and for every `t ∈ [0, T]`, `x t ∈ X`, `u t ∈ U`, and ODE dynamics
`HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t`. -/
def IsHDPFeasible {n_x n_u n_p M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p))
    (τ : Fin (M + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u))
    (T : ℝ) : Prop :=
  0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧
    (∀ j : Fin (M + 1), p j (x (scaledWaypointTime T τ j)) = 0) ∧
    ∀ t ∈ Set.Icc 0 T, x t ∈ X ∧ u t ∈ U ∧ HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsHDPFeasible`. -/
lemma isHDPFeasible_def {n_x n_u n_p M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p))
    (τ : Fin (M + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n_x)) (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) :
    IsHDPFeasible X U f p τ x₀ T_min T_max x u T =
      (0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧
        (∀ j : Fin (M + 1), p j (x (scaledWaypointTime T τ j)) = 0) ∧
        ∀ t ∈ Set.Icc 0 T,
          x t ∈ X ∧ u t ∈ U ∧ HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2311_03148.IsHDPFeasible`. -/
@[simp, grind =]
lemma isHDPFeasible_iff {n_x n_u n_p M : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {τ : Fin (M + 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ} :
    IsHDPFeasible X U f p τ x₀ T_min T_max x u T ↔
      0 < T ∧ T ∈ Set.Icc T_min T_max ∧ x 0 = x₀ ∧
        (∀ j : Fin (M + 1), p j (x (scaledWaypointTime T τ j)) = 0) ∧
        ∀ t ∈ Set.Icc 0 T,
          x t ∈ X ∧ u t ∈ U ∧ HasDerivWithinAt x (f (x t) (u t)) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Under `p j z = Ω z - w j`, an `IsHDPFeasible` trajectory hits waypoint `w j` at the rescaled
timestamp `scaledWaypointTime T τ j`. -/
theorem IsHDPFeasible.waypoint_eq {n_x n_u n_w M : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {τ : Fin (M + 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsHDPFeasible X U f p τ x₀ T_min T_max x u T)
    (hp : ∀ j z, p j z = Ω z - w j) (j : Fin (M + 1)) :
    Ω (x (scaledWaypointTime T τ j)) = w j := by
  have hpj := (isHDPFeasible_iff.mp h).2.2.2.1 j
  rw [hp] at hpj
  exact sub_eq_zero.mp hpj

/-- Under `p j z = Ω z - w j`, fixing `T = τ (Fin.last M)` with `τ (Fin.last M) ≠ 0` recovers the
unscaled waypoint identity `Ω (x (τ j)) = w j`. -/
theorem IsHDPFeasible.waypoint_eq_of_eq_last {n_x n_u n_w M : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {τ : Fin (M + 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsHDPFeasible X U f p τ x₀ T_min T_max x u T)
    (hp : ∀ j z, p j z = Ω z - w j)
    (hT : T = τ (Fin.last M)) (hτM : τ (Fin.last M) ≠ 0) (j : Fin (M + 1)) :
    Ω (x (τ j)) = w j := by
  rw [← scaledWaypointTime_eq_self_of_eq_last hT hτM j]
  exact h.waypoint_eq hp j

/-- An `IsHDPFeasible` trajectory that avoids obstacles (`∀ t ∈ [0, T], IsCompNonpos (g (x t))`)
and meets the terminal condition `b (x T) = 0` is `IsOverallFeasible`. -/
theorem isOverallFeasible_of_isHDPFeasible {n_x n_u n_p n_g n_b M : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {τ : Fin (M + 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsHDPFeasible X U f p τ x₀ T_min T_max x u T)
    (hg : ∀ t ∈ Set.Icc 0 T, IsCompNonpos (g (x t)))
    (hb : b (x T) = 0) :
    IsOverallFeasible X U f g b x₀ T_min T_max x u T := by
  rcases isHDPFeasible_iff.mp h with ⟨hT, hTIcc, hx0, _, hall⟩
  refine isOverallFeasible_iff.mpr ⟨hT, hTIcc, hx0, hb, fun t ht ↦ ?_⟩
  rcases hall t ht with ⟨hx, hu, hderiv⟩
  exact ⟨hx, hu, hg t ht, hderiv⟩

/-- Repaired transfer from `IsHDPFeasible` to `IsOverallFeasible`: when `τ (Fin.last M) ≠ 0` and
the final waypoint constraint `p (Fin.last M) z = 0` implies `b z = 0` for `z ∈ X`, any
obstacle-avoiding `IsHDPFeasible` trajectory is `IsOverallFeasible`. -/
theorem isOverallFeasible_of_isHDPFeasible_of_terminal_imp {n_x n_u n_p n_g n_b M : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b)}
    {τ : Fin (M + 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsHDPFeasible X U f p τ x₀ T_min T_max x u T)
    (hτM : τ (Fin.last M) ≠ 0)
    (hterm : ∀ z ∈ X, p (Fin.last M) z = 0 → b z = 0)
    (hg : ∀ t ∈ Set.Icc 0 T, IsCompNonpos (g (x t))) :
    IsOverallFeasible X U f g b x₀ T_min T_max x u T := by
  rcases isHDPFeasible_iff.mp h with ⟨hT, _, _, hp, hall⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hxT_mem : x T ∈ X := (hall T hT_mem).1
  have hp_last : p (Fin.last M) (x T) = 0 := by
    simpa only [scaledWaypointTime_last T hτM] using hp (Fin.last M)
  exact isOverallFeasible_of_isHDPFeasible h hg (hterm (x T) hxT_mem hp_last)

/-- **Erratum witness for obstacle-avoiding `HDP` without terminal implication**: in `2D` state
and control spaces with `Ω(x₀, x₁) = x₀`, `b(x₀, x₁) = (x₀ - 1, x₁)`, `p j z = Ω z - w j`,
`g = 0`, `w = (0, 1)`, `τ = (0, 1)`, `x(t) = (t, t)`, `u(t) = (1, 1)`, `T = 1`, the trajectory is
`IsHDPFeasible` and obstacle-free, and the terminal waypoint `w 1 = (1)` has a zero-terminal-cost
preimage `y = (1, 0) ∈ X` (`b y = 0`), yet `b (x T) ≠ 0` so `¬ IsOverallFeasible ... x u T`. -/
theorem erratum_hdp_without_terminal_condition :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ v ↦ v
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![z 0]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ 0
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z 0 - 1, z 1]
    let w : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![0], (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]]
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun j z ↦ Ω z - w j
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let τ : Fin 2 → ℝ := ![0, 1]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, t]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let T : ℝ := 1
    IsHDPFeasible X U f p τ x₀ (1 / 2) 2 x u T ∧
      (∀ t ∈ Set.Icc 0 T, IsCompNonpos (g (x t))) ∧
      (∃ y ∈ X, Ω y = w (Fin.last 1) ∧ b y = 0) ∧
      b (x T) ≠ 0 ∧
      ¬ IsOverallFeasible X U f g b x₀ (1 / 2) 2 x u T := by
  intro X U f Ω g b w p x₀ τ x u T
  have hb_ne : b (x T) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [b, x, T] at h1
  refine ⟨?_, ?_, ?_, hb_ne, ?_⟩
  · refine isHDPFeasible_iff.mpr ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [x, x₀]
    · intro j
      have hτ_last : τ (Fin.last 1) = 1 := rfl
      fin_cases j
      · dsimp only
        have hs0 : scaledWaypointTime T τ 0 = 0 := by
          have hτ0 : τ 0 = 0 := rfl
          rw [scaledWaypointTime_apply, hτ_last, hτ0, zero_div, mul_zero]
        change p 0 (x (scaledWaypointTime T τ 0)) = 0
        rw [hs0]
        ext r
        fin_cases r
        simp [p, Ω, w, x]
      · dsimp only
        have hs1 : scaledWaypointTime T τ 1 = 1 := by
          have hτ1 : τ 1 = 1 := rfl
          have hT1 : T = 1 := rfl
          rw [scaledWaypointTime_apply, hτ_last, hτ1, hT1, div_one, mul_one]
        change p 1 (x (scaledWaypointTime T τ 1)) = 0
        rw [hs1]
        ext r
        fin_cases r
        simp [p, Ω, w, x]
    · intro t _
      refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
      have hx_decomp : x = fun s : ℝ ↦
          s • (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] := by
        ext s i
        fin_cases i <;> simp [x]
      have hd : HasDerivAt x ((1 : ℝ) • (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]) t := by
        rw [hx_decomp]
        exact (hasDerivAt_id t).smul_const _
      have hval : (1 : ℝ) • (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] = f (x t) (u t) := by
        ext i
        fin_cases i <;> simp [f, u]
      rw [hval] at hd
      exact hd.hasDerivWithinAt
  · intro t _
    exact isCompNonpos_iff.mpr fun r ↦ by simp [g]
  · refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0], Set.mem_univ _, ?_, ?_⟩
    · ext r
      fin_cases r
      simp [Ω, w]
    · ext i
      fin_cases i <;> simp [b]
  · intro hov
    exact hb_ne (isOverallFeasible_iff.mp hov).2.2.2.1

/-- Full time-discretized NLP feasibility (`nonlinear_programming.tex`, lines 23–26): discrete grid
`tGrid : Fin (N + 1) → ℝ` with `tGrid 0 = 0`, `tGrid (Fin.last N) = T`, `Monotone tGrid`,
initial state `xSeq 0 = x₀`, state inclusions `xSeq i ∈ X`, control inclusions `uSeq i ∈ U`,
step-transition relation `stepRel` between consecutive nodes, and embedded waypoint constraints
`p j (xSeq (emb j)) = 0`. -/
def IsDiscHDPFeasible {n_x n_u n_p M N : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop)
    (p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (tGrid : Fin (N + 1) → ℝ) (emb : Fin (M + 1) → Fin (N + 1))
    (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) : Prop :=
  0 < T ∧ T ∈ Set.Icc T_min T_max ∧ tGrid 0 = 0 ∧ tGrid (Fin.last N) = T ∧
    Monotone tGrid ∧ xSeq 0 = x₀ ∧ (∀ i : Fin (N + 1), xSeq i ∈ X) ∧
    (∀ i : Fin N, uSeq i ∈ U ∧
      stepRel (tGrid i.castSucc) (tGrid i.succ) (xSeq i.castSucc) (uSeq i) (xSeq i.succ)) ∧
    ∀ j : Fin (M + 1), p j (xSeq (emb j)) = 0

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsDiscHDPFeasible`. -/
lemma isDiscHDPFeasible_def {n_x n_u n_p M N : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop)
    (p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (tGrid : Fin (N + 1) → ℝ) (emb : Fin (M + 1) → Fin (N + 1))
    (xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)) (T : ℝ) :
    IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T =
      (0 < T ∧ T ∈ Set.Icc T_min T_max ∧ tGrid 0 = 0 ∧ tGrid (Fin.last N) = T ∧
        Monotone tGrid ∧ xSeq 0 = x₀ ∧ (∀ i : Fin (N + 1), xSeq i ∈ X) ∧
        (∀ i : Fin N, uSeq i ∈ U ∧
          stepRel (tGrid i.castSucc) (tGrid i.succ) (xSeq i.castSucc) (uSeq i) (xSeq i.succ)) ∧
        ∀ j : Fin (M + 1), p j (xSeq (emb j)) = 0) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2311_03148.IsDiscHDPFeasible`. -/
@[simp, grind =]
lemma isDiscHDPFeasible_iff {n_x n_u n_p M N : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)}
    {uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)} {T : ℝ} :
    IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T ↔
      0 < T ∧ T ∈ Set.Icc T_min T_max ∧ tGrid 0 = 0 ∧ tGrid (Fin.last N) = T ∧
        Monotone tGrid ∧ xSeq 0 = x₀ ∧ (∀ i : Fin (N + 1), xSeq i ∈ X) ∧
        (∀ i : Fin N, uSeq i ∈ U ∧
          stepRel (tGrid i.castSucc) (tGrid i.succ) (xSeq i.castSucc) (uSeq i) (xSeq i.succ)) ∧
        ∀ j : Fin (M + 1), p j (xSeq (emb j)) = 0 :=
  Iff.rfl

/-- Specialization of `Papers.arxiv_2311_03148.IsDiscHDPFeasible` to explicit Euler dynamics
`stepRel t₀ t₁ x u x' ↔ x' = x + (t₁ - t₀) • f x u` yields the state recurrence at each step. -/
theorem IsDiscHDPFeasible.explicitEuler {n_x n_u n_p M N : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)}
    {uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T)
    (hstep : ∀ t₀ t₁ x u x', stepRel t₀ t₁ x u x' ↔ x' = x + (t₁ - t₀) • f x u)
    (i : Fin N) :
    xSeq i.succ =
      xSeq i.castSucc + (tGrid i.succ - tGrid i.castSucc) • f (xSeq i.castSucc) (uSeq i) :=
  (hstep _ _ _ _ _).mp ((isDiscHDPFeasible_iff.mp h).2.2.2.2.2.2.2.1 i).2

/-- Specialization of `Papers.arxiv_2311_03148.IsDiscHDPFeasible` to explicit Euler dynamics and
obstacle-avoiding state nodes `∀ i, IsCompNonpos (g (xSeq i))` yields the explicit Euler state
recurrence and vanishing positive-part obstacle violation `posPartVec (g (xSeq i)) = 0`. -/
theorem IsDiscHDPFeasible.explicitEuler_of_isCompNonpos {n_x n_u n_p n_g M N : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {stepRel : ℝ → ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x) → Prop}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {p : Fin (M + 1) → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_p)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {tGrid : Fin (N + 1) → ℝ} {emb : Fin (M + 1) → Fin (N + 1)}
    {xSeq : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)}
    {uSeq : Fin N → EuclideanSpace ℝ (Fin n_u)} {T : ℝ}
    (h : IsDiscHDPFeasible X U stepRel p x₀ T_min T_max tGrid emb xSeq uSeq T)
    (hstep : ∀ t₀ t₁ x u x', stepRel t₀ t₁ x u x' ↔ x' = x + (t₁ - t₀) • f x u)
    (hg : ∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i))) :
    (∀ i : Fin N, xSeq i.succ =
        xSeq i.castSucc + (tGrid i.succ - tGrid i.castSucc) • f (xSeq i.castSucc) (uSeq i)) ∧
      ∀ i : Fin (N + 1), posPartVec (g (xSeq i)) = 0 :=
  ⟨fun i ↦ h.explicitEuler hstep i, fun i ↦ (posPartVec_eq_zero_iff (g (xSeq i))).mpr (hg i)⟩

end HighDimProblem

/-! ### Inverse space mapping -/

section SpaceMapping

/-- Feasibility predicate for the inverse space-mapping problem:
`x ∈ X`, `Ω x = w`, and slack vector `σ` satisfies `g x r ≤ σ r ≤ 0` for every coordinate
`r : Fin n_g`. -/
def IsSpaceMappingFeasible {n_x n_w n_g : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w))
    (x : EuclideanSpace ℝ (Fin n_x)) (σ : EuclideanSpace ℝ (Fin n_g)) : Prop :=
  x ∈ X ∧ Ω x = w ∧ ∀ r : Fin n_g, g x r ≤ σ r ∧ σ r ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsSpaceMappingFeasible`. -/
lemma isSpaceMappingFeasible_def {n_x n_w n_g : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w))
    (x : EuclideanSpace ℝ (Fin n_x)) (σ : EuclideanSpace ℝ (Fin n_g)) :
    IsSpaceMappingFeasible X Ω g w x σ =
      (x ∈ X ∧ Ω x = w ∧ ∀ r : Fin n_g, g x r ≤ σ r ∧ σ r ≤ 0) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2311_03148.IsSpaceMappingFeasible`. -/
@[simp, grind =]
lemma isSpaceMappingFeasible_iff {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    {x : EuclideanSpace ℝ (Fin n_x)} {σ : EuclideanSpace ℝ (Fin n_g)} :
    IsSpaceMappingFeasible X Ω g w x σ ↔
      x ∈ X ∧ Ω x = w ∧ ∀ r : Fin n_g, g x r ≤ σ r ∧ σ r ≤ 0 :=
  Iff.rfl

/-- Objective function of the inverse space-mapping problem:
`ϱ₁ * ‖x - x_prev‖ ^ 2 + ϱ₂ * ∑ r, σ r`, where `∑ r, σ r` is the Euclidean inner product
`\langle 1, \sigma \rangle`. -/
noncomputable def spaceMappingObj {n_x n_g : ℕ} (ϱ₁ ϱ₂ : ℝ)
    (x_prev x : EuclideanSpace ℝ (Fin n_x)) (σ : EuclideanSpace ℝ (Fin n_g)) : ℝ :=
  ϱ₁ * ‖x - x_prev‖ ^ 2 + ϱ₂ * ∑ r : Fin n_g, σ r

/-- Definitional unfolding of `Papers.arxiv_2311_03148.spaceMappingObj`. -/
lemma spaceMappingObj_def {n_x n_g : ℕ} (ϱ₁ ϱ₂ : ℝ)
    (x_prev x : EuclideanSpace ℝ (Fin n_x)) (σ : EuclideanSpace ℝ (Fin n_g)) :
    spaceMappingObj ϱ₁ ϱ₂ x_prev x σ = ϱ₁ * ‖x - x_prev‖ ^ 2 + ϱ₂ * ∑ r : Fin n_g, σ r :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2311_03148.spaceMappingObj`. -/
@[simp, grind =]
lemma spaceMappingObj_apply {n_x n_g : ℕ} (ϱ₁ ϱ₂ : ℝ)
    (x_prev x : EuclideanSpace ℝ (Fin n_x)) (σ : EuclideanSpace ℝ (Fin n_g)) :
    spaceMappingObj ϱ₁ ϱ₂ x_prev x σ = ϱ₁ * ‖x - x_prev‖ ^ 2 + ϱ₂ * ∑ r : Fin n_g, σ r :=
  rfl

/-- A state `x` admits a feasible slack vector `σ` for `IsSpaceMappingFeasible X Ω g w x σ`
if and only if `x ∈ X`, `Ω x = w`, and `IsCompNonpos (g x)`. -/
theorem exists_isSpaceMappingFeasible_iff {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)} {x : EuclideanSpace ℝ (Fin n_x)} :
    (∃ σ, IsSpaceMappingFeasible X Ω g w x σ) ↔ x ∈ X ∧ Ω x = w ∧ IsCompNonpos (g x) := by
  constructor
  · rintro ⟨σ, hσ⟩
    rcases isSpaceMappingFeasible_iff.mp hσ with ⟨hx, hΩ, hle⟩
    refine ⟨hx, hΩ, isCompNonpos_iff.mpr fun r ↦ le_trans (hle r).1 (hle r).2⟩
  · rintro ⟨hx, hΩ, hg⟩
    refine ⟨g x, isSpaceMappingFeasible_iff.mpr ⟨hx, hΩ, fun r ↦ ?_⟩⟩
    exact ⟨le_rfl, isCompNonpos_iff.mp hg r⟩

/-- For fixed feasible `x` (`x ∈ X`, `Ω x = w`, `IsCompNonpos (g x)`) and `0 ≤ ϱ₂`, the slack
choice `σ = g x` is feasible and minimizes `spaceMappingObj ϱ₁ ϱ₂ x_prev x` over
`{σ | IsSpaceMappingFeasible X Ω g w x σ}`. -/
theorem isMinOn_spaceMapping_slack {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    {ϱ₁ ϱ₂ : ℝ} {x_prev x : EuclideanSpace ℝ (Fin n_x)}
    (hx : x ∈ X) (hΩ : Ω x = w) (hg : IsCompNonpos (g x)) (hϱ₂ : 0 ≤ ϱ₂) :
    IsSpaceMappingFeasible X Ω g w x (g x) ∧
      IsMinOn (spaceMappingObj ϱ₁ ϱ₂ x_prev x)
        {σ | IsSpaceMappingFeasible X Ω g w x σ} (g x) := by
  refine ⟨isSpaceMappingFeasible_iff.mpr ⟨hx, hΩ, fun r ↦ ⟨le_rfl, isCompNonpos_iff.mp hg r⟩⟩,
    fun σ hσ ↦ ?_⟩
  have hsum : ∑ r : Fin n_g, g x r ≤ ∑ r : Fin n_g, σ r :=
    Finset.sum_le_sum fun r _ ↦ ((isSpaceMappingFeasible_iff.mp hσ).2.2 r).1
  simp only [spaceMappingObj_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hϱ₂) _

/-- When `0 < ϱ₂`, any feasible slack minimizer `σ` of `spaceMappingObj ϱ₁ ϱ₂ x_prev x` over
`{σ' | IsSpaceMappingFeasible X Ω g w x σ'}` must equal `g x`. -/
theorem eq_of_isMinOn_spaceMapping_slack {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    {ϱ₁ ϱ₂ : ℝ} {x_prev x : EuclideanSpace ℝ (Fin n_x)} {σ : EuclideanSpace ℝ (Fin n_g)}
    (hσ : IsSpaceMappingFeasible X Ω g w x σ)
    (hmin : IsMinOn (spaceMappingObj ϱ₁ ϱ₂ x_prev x)
      {σ' | IsSpaceMappingFeasible X Ω g w x σ'} σ)
    (hϱ₂ : 0 < ϱ₂) :
    σ = g x := by
  rcases isSpaceMappingFeasible_iff.mp hσ with ⟨hx, hΩ, hle⟩
  have hg : IsCompNonpos (g x) := isCompNonpos_iff.mpr fun r ↦ le_trans (hle r).1 (hle r).2
  have hg_mem : g x ∈ {σ' | IsSpaceMappingFeasible X Ω g w x σ'} :=
    isSpaceMappingFeasible_iff.mpr ⟨hx, hΩ, fun r ↦ ⟨le_rfl, isCompNonpos_iff.mp hg r⟩⟩
  have hobj : spaceMappingObj ϱ₁ ϱ₂ x_prev x σ ≤ spaceMappingObj ϱ₁ ϱ₂ x_prev x (g x) :=
    hmin hg_mem
  simp only [spaceMappingObj_apply] at hobj
  have hsum_le : ∑ r : Fin n_g, σ r ≤ ∑ r : Fin n_g, g x r := by
    have hmul : ϱ₂ * ∑ r : Fin n_g, σ r ≤ ϱ₂ * ∑ r : Fin n_g, g x r := by linarith
    exact le_of_mul_le_mul_left hmul hϱ₂
  have hdiff_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin n_g)), 0 ≤ σ r - g x r := fun r _ ↦
    sub_nonneg.mpr (hle r).1
  have hdiff_sum : ∑ r : Fin n_g, (σ r - g x r) = 0 := by
    have hge : ∑ r : Fin n_g, g x r ≤ ∑ r : Fin n_g, σ r :=
      Finset.sum_le_sum fun r _ ↦ (hle r).1
    rw [Finset.sum_sub_distrib]
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
  ext r
  exact sub_eq_zero.mp (hzero r (Finset.mem_univ r))

/-- For `0 ≤ ϱ₂`, minimizing `spaceMappingObj ϱ₁ ϱ₂ x_prev` over feasible pairs `(x, σ)` at
`(xBar, g xBar)` is equivalent to minimizing the reduced objective
`x ↦ ϱ₁ * ‖x - x_prev‖ ^ 2 + ϱ₂ * ∑ r, g x r` over `{x ∈ X | Ω x = w ∧ IsCompNonpos (g x)}`
at `xBar`. -/
theorem isMinOn_spaceMapping_iff_reduced {n_x n_w n_g : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g)}
    {w : EuclideanSpace ℝ (Fin n_w)}
    {ϱ₁ ϱ₂ : ℝ} (hϱ₂ : 0 ≤ ϱ₂)
    (x_prev xBar : EuclideanSpace ℝ (Fin n_x)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_g) ↦
        spaceMappingObj ϱ₁ ϱ₂ x_prev p.1 p.2)
      {p | IsSpaceMappingFeasible X Ω g w p.1 p.2} (xBar, g xBar) ↔
    IsMinOn (fun x ↦ ϱ₁ * ‖x - x_prev‖ ^ 2 + ϱ₂ * ∑ r : Fin n_g, g x r)
      {x ∈ X | Ω x = w ∧ IsCompNonpos (g x)} xBar := by
  constructor
  · intro hmin
    rw [isMinOn_iff]
    intro x hx
    rcases hx with ⟨hxX, hΩ, hg⟩
    have hp_mem : (x, g x) ∈ {p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_g) |
        IsSpaceMappingFeasible X Ω g w p.1 p.2} :=
      isSpaceMappingFeasible_iff.mpr ⟨hxX, hΩ, fun r ↦ ⟨le_rfl, isCompNonpos_iff.mp hg r⟩⟩
    have hle := isMinOn_iff.mp hmin (x, g x) hp_mem
    simpa only [spaceMappingObj_apply] using hle
  · intro hred
    rw [isMinOn_iff]
    intro p hp
    have hx_mem : p.1 ∈ {x ∈ X | Ω x = w ∧ IsCompNonpos (g x)} :=
      exists_isSpaceMappingFeasible_iff.mp ⟨p.2, hp⟩
    have hle_x : ϱ₁ * ‖xBar - x_prev‖ ^ 2 + ϱ₂ * ∑ r : Fin n_g, g xBar r ≤
        ϱ₁ * ‖p.1 - x_prev‖ ^ 2 + ϱ₂ * ∑ r : Fin n_g, g p.1 r :=
      isMinOn_iff.mp hred p.1 hx_mem
    have hsum : ∑ r : Fin n_g, g p.1 r ≤ ∑ r : Fin n_g, p.2 r :=
      Finset.sum_le_sum fun r _ ↦ ((isSpaceMappingFeasible_iff.mp hp).2.2 r).1
    have hmul : ϱ₂ * ∑ r : Fin n_g, g p.1 r ≤ ϱ₂ * ∑ r : Fin n_g, p.2 r :=
      mul_le_mul_of_nonneg_left hsum hϱ₂
    simp only [spaceMappingObj_apply]
    linarith

/-- Concrete `n_x = 2`, `n_w = 1`, `n_g = 1` witness for `\label{eq:SpaceMapping}` on the box
`[0, 3] × [-1, 1]` with `Ω(x₀, x₁) = x₀`, circular obstacle `g(x) = 9/4 - ((x₀ - 2)^2 + x₁^2)`,
`ϱ₁ = 2`, `ϱ₂ = 1`, `x_prev = (1/2, 0)`:
1. For the reachable collision-free waypoint `w_good = (0)`, `(x*, g x*)` with `x* = (0, 0)` is
   the unique feasible global minimizer;
2. For the waypoint `w_bad = (2)`, the fiber `Ω⁻¹({w_bad}) ∩ X` is nonempty (`(2, 0)` lies in it),
   every point in `Ω⁻¹({w_bad}) ∩ X` satisfies `0 < g x 0`, and no `(x, σ)` is feasible for
   `IsSpaceMappingFeasible X Ω g w_bad x σ`. -/
theorem exists_spaceMapping_feasible_and_infeasible_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc 0 3 ∧ x 1 ∈ Set.Icc (-1) 1}
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x 0]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![9 / 4 - ((x 0 - 2) ^ 2 + (x 1) ^ 2)]
    let x_prev : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
    let w_good : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![0]
    let w_bad : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![2]
    let x_opt : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
    IsSpaceMappingFeasible X Ω g w_good x_opt (g x_opt) ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
          spaceMappingObj 2 1 x_prev p.1 p.2)
        {p | IsSpaceMappingFeasible X Ω g w_good p.1 p.2} (x_opt, g x_opt) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
        IsSpaceMappingFeasible X Ω g w_good p.1 p.2 →
        IsMinOn (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
            spaceMappingObj 2 1 x_prev q.1 q.2)
          {q | IsSpaceMappingFeasible X Ω g w_good q.1 q.2} p →
        p = (x_opt, g x_opt)) ∧
      (∃ x ∈ X, Ω x = w_bad) ∧
      (∀ x ∈ X, Ω x = w_bad → 0 < g x 0) ∧
      ∀ x σ, ¬ IsSpaceMappingFeasible X Ω g w_bad x σ := by
  intro X Ω g x_prev w_good w_bad x_opt
  have hxopt_feas : IsSpaceMappingFeasible X Ω g w_good x_opt (g x_opt) := by
    refine isSpaceMappingFeasible_iff.mpr ⟨⟨?_, ?_⟩, ?_, fun r ↦ ?_⟩
    · have hx0 : x_opt 0 = 0 := rfl
      rw [hx0]
      exact ⟨by norm_num, by norm_num⟩
    · have hx1 : x_opt 1 = 0 := rfl
      rw [hx1]
      exact ⟨by norm_num, by norm_num⟩
    · ext i
      fin_cases i
      rfl
    · fin_cases r
      refine ⟨le_rfl, ?_⟩
      change (9 / 4 : ℝ) - ((0 - 2) ^ 2 + 0 ^ 2) ≤ 0
      norm_num
  have hobj_opt : spaceMappingObj 2 1 x_prev x_opt (g x_opt) = -5 / 4 := by
    rw [spaceMappingObj_apply, Fin.sum_univ_one]
    have hnorm : ‖x_opt - x_prev‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      have h0 : x_opt 0 - x_prev 0 = -1 / 2 := by
        have hx0 : x_opt 0 = 0 := rfl
        have hxp0 : x_prev 0 = 1 / 2 := rfl
        rw [hx0, hxp0]
        norm_num
      have h1 : x_opt 1 - x_prev 1 = 0 := by
        have hx1 : x_opt 1 = 0 := rfl
        have hxp1 : x_prev 1 = 0 := rfl
        rw [hx1, hxp1]
        norm_num
      rw [h0, h1]
      norm_num
    have hg0 : g x_opt 0 = -7 / 4 := by
      change (9 / 4 : ℝ) - ((0 - 2) ^ 2 + 0 ^ 2) = -7 / 4
      norm_num
    rw [hnorm, hg0]
    norm_num
  have hobj_lb : ∀ (x : EuclideanSpace ℝ (Fin 2)) (σ : EuclideanSpace ℝ (Fin 1)),
      IsSpaceMappingFeasible X Ω g w_good x σ →
      spaceMappingObj 2 1 x_prev x σ = -5 / 4 + (x 1) ^ 2 + (σ 0 - g x 0) := by
    intro x σ hfeas
    rcases isSpaceMappingFeasible_iff.mp hfeas with ⟨_, hΩ, _⟩
    have hx0 : x 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hΩ
      simpa [Ω, w_good] using h0
    rw [spaceMappingObj_apply, Fin.sum_univ_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    have hxp0 : x_prev 0 = 1 / 2 := rfl
    have hxp1 : x_prev 1 = 0 := rfl
    have hg0 : g x 0 = 9 / 4 - ((x 0 - 2) ^ 2 + (x 1) ^ 2) := rfl
    rw [hg0, hx0, hxp0, hxp1]
    ring
  have hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      spaceMappingObj 2 1 x_prev p.1 p.2)
      {p | IsSpaceMappingFeasible X Ω g w_good p.1 p.2} (x_opt, g x_opt) := by
    rw [isMinOn_iff]
    intro p hp
    dsimp only
    rw [hobj_opt, hobj_lb p.1 p.2 hp]
    have hsq : 0 ≤ (p.1 1) ^ 2 := sq_nonneg _
    have hslack : 0 ≤ p.2 0 - g p.1 0 :=
      sub_nonneg.mpr ((isSpaceMappingFeasible_iff.mp hp).2.2 0).1
    linarith
  refine ⟨hxopt_feas, hmin, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, σ⟩ hfeas hpmin
    have hle := isMinOn_iff.mp hpmin (x_opt, g x_opt) (show (x_opt, g x_opt) ∈
        {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          IsSpaceMappingFeasible X Ω g w_good q.1 q.2} from hxopt_feas)
    dsimp only at hle
    rw [hobj_opt, hobj_lb x σ hfeas] at hle
    have hsq : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    have hslack : 0 ≤ σ 0 - g x 0 :=
      sub_nonneg.mpr ((isSpaceMappingFeasible_iff.mp hfeas).2.2 0).1
    have hx1_sq : (x 1) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp hx1_sq
    have hσ0 : σ 0 = g x 0 := by linarith
    have hx0 : x 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (isSpaceMappingFeasible_iff.mp hfeas).2.1
      simpa [Ω, w_good] using h0
    have hx_eq : x = x_opt := by
      ext i
      fin_cases i
      · simp [hx0, x_opt]
      · simp [hx1, x_opt]
    have hσ_eq : σ = g x_opt := by
      ext r
      fin_cases r
      dsimp only
      change σ 0 = g x_opt 0
      rw [hσ0, hx_eq]
    exact Prod.ext hx_eq hσ_eq
  · refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0],
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    ext r
    fin_cases r
    rfl
  · intro x hxX hΩ
    have hx0 : x 0 = 2 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hΩ
      simpa [Ω, w_bad] using h0
    have hx1_bounds : x 1 ∈ Set.Icc (-1 : ℝ) 1 := hxX.2
    have hx1_sq : (x 1) ^ 2 ≤ 1 := by nlinarith [hx1_bounds.1, hx1_bounds.2]
    change 0 < (9 / 4 : ℝ) - ((x 0 - 2) ^ 2 + (x 1) ^ 2)
    rw [hx0]
    linarith
  · intro x σ hfeas
    rcases isSpaceMappingFeasible_iff.mp hfeas with ⟨hxX, hΩ, hle⟩
    have hx0 : x 0 = 2 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hΩ
      simpa [Ω, w_bad] using h0
    have hx1_bounds : x 1 ∈ Set.Icc (-1 : ℝ) 1 := hxX.2
    have hx1_sq : (x 1) ^ 2 ≤ 1 := by nlinarith [hx1_bounds.1, hx1_bounds.2]
    have hpos : 0 < g x 0 := by
      change 0 < (9 / 4 : ℝ) - ((x 0 - 2) ^ 2 + (x 1) ^ 2)
      rw [hx0]
      linarith
    have hle0 := hle 0
    linarith

end SpaceMapping

end Papers.arxiv_2311_03148
