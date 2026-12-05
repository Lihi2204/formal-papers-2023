module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.LatticeWalk.TorusHeatKernel
public import Papers.arxiv_2302_09866.Model
public import Papers.arxiv_2302_09866.Nonlinearities

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Reaction-Diffusion PDE on the Torus: Well-Posedness, Invariance, and Gradient Estimates

This module formalizes Section 5 (together with `\label{eq:discretPDE}` in Section 4 and
`\label{eq:discretPDE-H}` in Section 7) of `arXiv:2302.09866v4` for the discrete Schelling
reaction-diffusion equation on $(\mathbb{Z}/N\mathbb{Z})^d$:
$$
  \partial_t u^N(t, i)
  = 2\alpha N^2 \Delta u^N(t, i) + \beta (1 - 2 u^N(t, i)) + G(i, u^N(t)).
$$
All results are proved under standard Lean axioms.

## Main declarations

- **Discrete PDE operator and solution predicates**: `discretePDERhs`, `IsDiscretePDESolutionOn`,
  `IsDiscretePDESubsolutionOn`, `IsDiscretePDESupersolutionOn`, `IsDiscretePDESolution`,
  `IsDiscretePDESubsolution`, and `IsDiscretePDESupersolution`.
- **Global existence and uniqueness via Picard contraction**: `discretePicard`,
  `schellingDiscreteSol`, `hasDerivAt_schellingDiscreteSol`,
  `isDiscretePDESolution_schellingDiscreteSol`,
  `eq_schellingDiscreteSol_of_isDiscretePDESolutionOn`, and
  `eq_schellingDiscreteSol_of_isDiscretePDESolution`.
- **Centered transformation `\label{eq:discretPDE-H}`**: `schellingCenteredDiscreteSol`,
  `hasDerivAt_schellingCenteredDiscreteSol`, and `schellingCenteredDiscreteSol_mem_Icc`.
- **Comparison principle (`\label{prop:subsuper_sol_G}`)**: `discretePDE_sub_le_super`,
  `discretePDE_sub_le_super_nonneg`, and `discretePDE_const_sub_le_super`.
- **Sharp invariant interval (`\label{prop:u^Nin01}`)**: `schellingDiscreteSol_mem_Icc_zero_one`,
  `schellingDiscreteSol_mem_Icc`, `schellingDiscreteSol_mem_Ioo_of_hasUniformDensityMargin`, and
  `schellingDiscreteSol_strict_margin_witness`.
- **Discrete Duhamel representations and gradient estimate (`\label{prop:gradient_est}`)**:
  `schellingDiscreteSol_eq_duhamel`, `schellingCenteredDiscreteSol_eq_damped_duhamel`,
  `discreteGradSup_schellingDiscreteSol_le`,
  `discreteGradSup_schellingDiscreteSol_le_of_div`, and
  `discreteGradSup_schellingDiscreteSol_witness`.

## Source correspondence

Corresponds to `schelling_arxiv_jan2024.tex`:
- Section 4 (`\label{eq:discretPDE}`): `discretePDERhs`, `IsDiscretePDESolution`.
- Section 5 (`\label{prop:subsuper_sol_G}`): `IsDiscretePDESubsolutionOn`,
  `IsDiscretePDESupersolutionOn`, `discretePDE_sub_le_super`, `discretePDE_sub_le_super_nonneg`.
- Section 5 (`\label{prop:u^Nin01}`): `schellingDiscreteSol_mem_Icc_zero_one`,
  `schellingDiscreteSol_mem_Icc`, `schellingDiscreteSol_mem_Ioo_of_hasUniformDensityMargin`.
- Section 5 (`\label{prop:gradient_est}`): `discreteGradSup_schellingDiscreteSol_le`,
  `discreteGradSup_schellingDiscreteSol_le_of_div`.
- Section 7 (`\label{eq:discretPDE-H}`): `schellingCenteredDiscreteSol`,
  `hasDerivAt_schellingCenteredDiscreteSol`, `schellingCenteredDiscreteSol_eq_damped_duhamel`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09866

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.Probability (discreteTorusLaplacian discreteTorusLaplacian_def)
open scoped BigOperators NNReal Topology

/-! ### 1. Discrete PDE Operator, Solution Predicates, and Global Existence/Uniqueness -/

section DiscretePDEOperator

variable {d N : ℕ}

/-- Right-hand side of the discrete Schelling reaction-diffusion PDE:
$$
  F(u)_i = 2\alpha N^2 \Delta u_i + \beta(1 - 2u_i) + G(i, u).
$$ -/
def discretePDERhs (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) : ℝ :=
  2 * α * (N : ℝ) ^ 2 * discreteTorusLaplacian u i + β * (1 - 2 * u i) + schellingDrift V T i u

/-- Definitional expansion of `discretePDERhs`. -/
theorem discretePDERhs_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discretePDERhs V T α β u i =
      2 * α * (N : ℝ) ^ 2 * discreteTorusLaplacian u i + β * (1 - 2 * u i) +
        schellingDrift V T i u := rfl

/-- Explicit nearest-neighbor sum expansion of `discretePDERhs`. -/
theorem discretePDERhs_eq_sum (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discretePDERhs V T α β u i =
      2 * α * (N : ℝ) ^ 2 *
        (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) +
        β * (1 - 2 * u i) + schellingDrift V T i u := by
  rw [discretePDERhs_def, discreteTorusLaplacian_def]

/-- Global Lipschitz bound on `u ↦ discretePDERhs V T α β u` over `(Fin d → ZMod N) → ℝ`. -/
theorem lipschitzWith_discretePDERhs [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (fun u : (Fin d → ZMod N) → ℝ ↦ discretePDERhs V T α β u) := by
  let Llap : ℝ := 2 * |α| * (N : ℝ) ^ 2 * (4 * (d : ℝ))
  let Lβ : ℝ := 2 * |β|
  let LG : ℝ := ((V.card + 1 : ℕ) : ℝ)
  let L : ℝ≥0 := Real.toNNReal (Llap + Lβ + LG)
  have hL_nn : 0 ≤ Llap + Lβ + LG := by positivity
  refine ⟨L, LipschitzWith.of_dist_le_mul fun u w ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg L) dist_nonneg)]
  intro i
  rw [Real.dist_eq, discretePDERhs_eq_sum, discretePDERhs_eq_sum]
  have hlap : |2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) -
      2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i))| ≤
      Llap * dist u w := by
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    have hcoeff : |2 * α * (N : ℝ) ^ 2| = 2 * |α| * (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg (N : ℝ))]
    have hsum : |∑ k : Fin d, ((u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i) -
        (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i))| ≤
        (4 * (d : ℝ)) * dist u w := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin d, |(u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i) -
            (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i)|
          ≤ ∑ _k : Fin d, 4 * dist u w := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 : |u (i + Pi.single k 1) - w (i + Pi.single k 1)| ≤ dist u w := by
              simpa [Real.dist_eq] using dist_le_pi_dist u w (i + Pi.single k 1)
            have h2 : |u (i - Pi.single k 1) - w (i - Pi.single k 1)| ≤ dist u w := by
              simpa [Real.dist_eq] using dist_le_pi_dist u w (i - Pi.single k 1)
            have h3 : |u i - w i| ≤ dist u w := by
              simpa [Real.dist_eq] using dist_le_pi_dist u w i
            rw [show (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i) -
                (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i) =
                (u (i + Pi.single k 1) - w (i + Pi.single k 1)) +
                (u (i - Pi.single k 1) - w (i - Pi.single k 1)) - 2 * (u i - w i) by ring]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
            linarith [abs_add_le (u (i + Pi.single k 1) - w (i + Pi.single k 1))
              (u (i - Pi.single k 1) - w (i - Pi.single k 1))]
        _ = (4 * (d : ℝ)) * dist u w := by simp [mul_comm, mul_assoc]
    rw [hcoeff]
    calc (2 * |α| * (N : ℝ) ^ 2) * |∑ k : Fin d, _|
        ≤ (2 * |α| * (N : ℝ) ^ 2) * ((4 * (d : ℝ)) * dist u w) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Llap * dist u w := by dsimp only [Llap]; ring
  have hlin : |β * (1 - 2 * u i) - β * (1 - 2 * w i)| ≤ Lβ * dist u w := by
    rw [show β * (1 - 2 * u i) - β * (1 - 2 * w i) = (-2 * β) * (u i - w i) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have h3 : |u i - w i| ≤ dist u w := by
      simpa [Real.dist_eq] using dist_le_pi_dist u w i
    calc (2 * |β|) * |u i - w i| ≤ (2 * |β|) * dist u w :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Lβ * dist u w := rfl
  have hdrift : |schellingDrift V T i u - schellingDrift V T i w| ≤ LG * dist u w := by
    have hG := (lipschitzWith_schellingDrift hV T).dist_le_mul u w
    have hi := (dist_le_pi_dist (fun i ↦ schellingDrift V T i u)
      (fun i ↦ schellingDrift V T i w) i).trans hG
    simpa [Real.dist_eq, LG] using hi
  have hrew : (2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) +
      β * (1 - 2 * u i) + schellingDrift V T i u) -
      (2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i)) +
      β * (1 - 2 * w i) + schellingDrift V T i w) =
      (2 * α * (N : ℝ) ^ 2 *
        (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) -
        2 * α * (N : ℝ) ^ 2 *
        (∑ k : Fin d, (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i))) +
      (β * (1 - 2 * u i) - β * (1 - 2 * w i)) +
      (schellingDrift V T i u - schellingDrift V T i w) := by ring
  rw [hrew]
  have htri : |2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) -
      2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i)) +
      (β * (1 - 2 * u i) - β * (1 - 2 * w i)) +
      (schellingDrift V T i u - schellingDrift V T i w)| ≤
      (2 * α * (N : ℝ) ^ 2 *
        (∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)) -
        2 * α * (N : ℝ) ^ 2 *
        (∑ k : Fin d, (w (i + Pi.single k 1) + w (i - Pi.single k 1) - 2 * w i)) |> abs) +
      |β * (1 - 2 * u i) - β * (1 - 2 * w i)| +
      |schellingDrift V T i u - schellingDrift V T i w| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [show (L : ℝ) = Llap + Lβ + LG from Real.coe_toNNReal _ hL_nn, add_mul, add_mul]
  exact htri.trans (add_le_add (add_le_add hlap hlin) hdrift)

/-- Continuity of `u ↦ discretePDERhs V T α β u` on `(Fin d → ZMod N) → ℝ`. -/
theorem continuous_discretePDERhs [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) :
    Continuous (fun u : (Fin d → ZMod N) → ℝ ↦ discretePDERhs V T α β u) :=
  let ⟨_, hL⟩ := lipschitzWith_discretePDERhs hV T α β; hL.continuous

/-- Subsolution predicate on `[0, τ]`: continuous on `[0, τ]` and satisfying
$\partial_t v(t, i) \le F(v(t))_i$ for $t \in (0, \tau]$. -/
def IsDiscretePDESubsolutionOn (V : Finset (Fin d → ZMod N)) (T α β τ : ℝ)
    (v : ℝ → (Fin d → ZMod N) → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun s ↦ v s i) (Icc 0 τ)) ∧
    ∀ t ∈ Ioc 0 τ, ∀ i, ∃ d_i : ℝ,
      HasDerivWithinAt (fun s ↦ v s i) d_i (Icc 0 τ) t ∧ d_i ≤ discretePDERhs V T α β (v t) i

/-- Definitional expansion of `IsDiscretePDESubsolutionOn`. -/
theorem isDiscretePDESubsolutionOn_def (V : Finset (Fin d → ZMod N)) (T α β τ : ℝ)
    (v : ℝ → (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESubsolutionOn V T α β τ v =
      ((∀ i, ContinuousOn (fun s ↦ v s i) (Icc 0 τ)) ∧
        ∀ t ∈ Ioc 0 τ, ∀ i, ∃ d_i : ℝ,
          HasDerivWithinAt (fun s ↦ v s i) d_i (Icc 0 τ) t ∧
            d_i ≤ discretePDERhs V T α β (v t) i) := rfl
/-- Simp characterization of `IsDiscretePDESubsolutionOn`. -/
@[simp] theorem isDiscretePDESubsolutionOn_iff {V : Finset (Fin d → ZMod N)} {T α β τ : ℝ}
    {v : ℝ → (Fin d → ZMod N) → ℝ} :
    IsDiscretePDESubsolutionOn V T α β τ v ↔
      (∀ i, ContinuousOn (fun s ↦ v s i) (Icc 0 τ)) ∧
        ∀ t ∈ Ioc 0 τ, ∀ i, ∃ d_i : ℝ,
          HasDerivWithinAt (fun s ↦ v s i) d_i (Icc 0 τ) t ∧
            d_i ≤ discretePDERhs V T α β (v t) i := Iff.rfl

/-- Supersolution predicate on `[0, τ]`: continuous on `[0, τ]` and satisfying
$\partial_t u(t, i) \ge F(u(t))_i$ for $t \in (0, \tau]$. -/
def IsDiscretePDESupersolutionOn (V : Finset (Fin d → ZMod N)) (T α β τ : ℝ)
    (u : ℝ → (Fin d → ZMod N) → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ)) ∧
    ∀ t ∈ Ioc 0 τ, ∀ i, ∃ d_i : ℝ,
      HasDerivWithinAt (fun s ↦ u s i) d_i (Icc 0 τ) t ∧ discretePDERhs V T α β (u t) i ≤ d_i
/-- Definitional expansion of `IsDiscretePDESupersolutionOn`. -/
theorem isDiscretePDESupersolutionOn_def (V : Finset (Fin d → ZMod N)) (T α β τ : ℝ)
    (u : ℝ → (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESupersolutionOn V T α β τ u =
      ((∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ)) ∧
        ∀ t ∈ Ioc 0 τ, ∀ i, ∃ d_i : ℝ,
          HasDerivWithinAt (fun s ↦ u s i) d_i (Icc 0 τ) t ∧
            discretePDERhs V T α β (u t) i ≤ d_i) := rfl
/-- Simp characterization of `IsDiscretePDESupersolutionOn`. -/
@[simp] theorem isDiscretePDESupersolutionOn_iff {V : Finset (Fin d → ZMod N)} {T α β τ : ℝ}
    {u : ℝ → (Fin d → ZMod N) → ℝ} :
    IsDiscretePDESupersolutionOn V T α β τ u ↔
      (∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ)) ∧
        ∀ t ∈ Ioc 0 τ, ∀ i, ∃ d_i : ℝ,
          HasDerivWithinAt (fun s ↦ u s i) d_i (Icc 0 τ) t ∧
            discretePDERhs V T α β (u t) i ≤ d_i := Iff.rfl

/-- Classical solution predicate on `[0, τ]` for the discrete Schelling reaction-diffusion
equation. -/
def IsDiscretePDESolutionOn (V : Finset (Fin d → ZMod N)) (T α β τ : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (u : ℝ → (Fin d → ZMod N) → ℝ) : Prop :=
  (∀ i, u 0 i = u₀ i) ∧ (∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ)) ∧
    ∀ t ∈ Icc 0 τ, ∀ i, HasDerivAt (fun s ↦ u s i) (discretePDERhs V T α β (u t) i) t
/-- Definitional expansion of `IsDiscretePDESolutionOn`. -/
theorem isDiscretePDESolutionOn_def (V : Finset (Fin d → ZMod N)) (T α β τ : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (u : ℝ → (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESolutionOn V T α β τ u₀ u =
      ((∀ i, u 0 i = u₀ i) ∧ (∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ)) ∧
        ∀ t ∈ Icc 0 τ, ∀ i,
          HasDerivAt (fun s ↦ u s i) (discretePDERhs V T α β (u t) i) t) := rfl
/-- Simp characterization of `IsDiscretePDESolutionOn`. -/
@[simp] theorem isDiscretePDESolutionOn_iff {V : Finset (Fin d → ZMod N)} {T α β τ : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ} :
    IsDiscretePDESolutionOn V T α β τ u₀ u ↔
      (∀ i, u 0 i = u₀ i) ∧ (∀ i, ContinuousOn (fun s ↦ u s i) (Icc 0 τ)) ∧
        ∀ t ∈ Icc 0 τ, ∀ i,
          HasDerivAt (fun s ↦ u s i) (discretePDERhs V T α β (u t) i) t := Iff.rfl

/-- Global classical solution predicate on `[0, ∞)` for the discrete Schelling reaction-diffusion
equation. -/
def IsDiscretePDESolution (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (u : ℝ → (Fin d → ZMod N) → ℝ) : Prop :=
  (∀ i, u 0 i = u₀ i) ∧ (∀ i, Continuous (fun s ↦ u s i)) ∧
    ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ u s i) (discretePDERhs V T α β (u t) i) t
/-- Definitional expansion of `IsDiscretePDESolution`. -/
theorem isDiscretePDESolution_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (u : ℝ → (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESolution V T α β u₀ u =
      ((∀ i, u 0 i = u₀ i) ∧ (∀ i, Continuous (fun s ↦ u s i)) ∧
        ∀ t ≥ 0, ∀ i,
          HasDerivAt (fun s ↦ u s i) (discretePDERhs V T α β (u t) i) t) := rfl
/-- Simp characterization of `IsDiscretePDESolution`. -/
@[simp] theorem isDiscretePDESolution_iff {V : Finset (Fin d → ZMod N)} {T α β : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ} :
    IsDiscretePDESolution V T α β u₀ u ↔
      (∀ i, u 0 i = u₀ i) ∧ (∀ i, Continuous (fun s ↦ u s i)) ∧
        ∀ t ≥ 0, ∀ i,
          HasDerivAt (fun s ↦ u s i) (discretePDERhs V T α β (u t) i) t := Iff.rfl

/-- Global subsolution predicate on `[0, ∞)`. -/
def IsDiscretePDESubsolution (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (v : ℝ → (Fin d → ZMod N) → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun s ↦ v s i) (Ici 0)) ∧
    ∀ t > 0, ∀ i, HasDerivAt (fun s ↦ v s i) (deriv (fun s ↦ v s i) t) t ∧
      deriv (fun s ↦ v s i) t ≤ discretePDERhs V T α β (v t) i
/-- Definitional expansion of `IsDiscretePDESubsolution`. -/
theorem isDiscretePDESubsolution_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (v : ℝ → (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESubsolution V T α β v =
      ((∀ i, ContinuousOn (fun s ↦ v s i) (Ici 0)) ∧
        ∀ t > 0, ∀ i, HasDerivAt (fun s ↦ v s i) (deriv (fun s ↦ v s i) t) t ∧
          deriv (fun s ↦ v s i) t ≤ discretePDERhs V T α β (v t) i) := rfl
/-- Simp characterization of `IsDiscretePDESubsolution`. -/
@[simp] theorem isDiscretePDESubsolution_iff {V : Finset (Fin d → ZMod N)} {T α β : ℝ}
    {v : ℝ → (Fin d → ZMod N) → ℝ} :
    IsDiscretePDESubsolution V T α β v ↔
      (∀ i, ContinuousOn (fun s ↦ v s i) (Ici 0)) ∧
        ∀ t > 0, ∀ i, HasDerivAt (fun s ↦ v s i) (deriv (fun s ↦ v s i) t) t ∧
          deriv (fun s ↦ v s i) t ≤ discretePDERhs V T α β (v t) i := Iff.rfl

/-- Global supersolution predicate on `[0, ∞)`. -/
def IsDiscretePDESupersolution (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u : ℝ → (Fin d → ZMod N) → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun s ↦ u s i) (Ici 0)) ∧
    ∀ t > 0, ∀ i, HasDerivAt (fun s ↦ u s i) (deriv (fun s ↦ u s i) t) t ∧
      discretePDERhs V T α β (u t) i ≤ deriv (fun s ↦ u s i) t
/-- Definitional expansion of `IsDiscretePDESupersolution`. -/
theorem isDiscretePDESupersolution_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u : ℝ → (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESupersolution V T α β u =
      ((∀ i, ContinuousOn (fun s ↦ u s i) (Ici 0)) ∧
        ∀ t > 0, ∀ i, HasDerivAt (fun s ↦ u s i) (deriv (fun s ↦ u s i) t) t ∧
          discretePDERhs V T α β (u t) i ≤ deriv (fun s ↦ u s i) t) := rfl
/-- Simp characterization of `IsDiscretePDESupersolution`. -/
@[simp] theorem isDiscretePDESupersolution_iff {V : Finset (Fin d → ZMod N)} {T α β : ℝ}
    {u : ℝ → (Fin d → ZMod N) → ℝ} :
    IsDiscretePDESupersolution V T α β u ↔
      (∀ i, ContinuousOn (fun s ↦ u s i) (Ici 0)) ∧
        ∀ t > 0, ∀ i, HasDerivAt (fun s ↦ u s i) (deriv (fun s ↦ u s i) t) t ∧
          discretePDERhs V T α β (u t) i ≤ deriv (fun s ↦ u s i) t := Iff.rfl

/-- Restriction of a global solution to `[0, τ]` satisfies `IsDiscretePDESolutionOn`. -/
theorem IsDiscretePDESolution.on_Icc {V : Finset (Fin d → ZMod N)} {T α β : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ}
    (hu : IsDiscretePDESolution V T α β u₀ u) (τ : ℝ) :
    IsDiscretePDESolutionOn V T α β τ u₀ u :=
  ⟨hu.1, fun i ↦ (hu.2.1 i).continuousOn, fun t ht i ↦ hu.2.2 t ht.1 i⟩

/-- Any solution on `[0, τ]` is a subsolution on `[0, τ]`. -/
theorem IsDiscretePDESolutionOn.isSubsolution {V : Finset (Fin d → ZMod N)} {T α β τ : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ}
    (hu : IsDiscretePDESolutionOn V T α β τ u₀ u) :
    IsDiscretePDESubsolutionOn V T α β τ u :=
  ⟨hu.2.1, fun t ht i ↦ ⟨_, (hu.2.2 t ⟨ht.1.le, ht.2⟩ i).hasDerivWithinAt, le_rfl⟩⟩

/-- Any solution on `[0, τ]` is a supersolution on `[0, τ]`. -/
theorem IsDiscretePDESolutionOn.isSupersolution {V : Finset (Fin d → ZMod N)} {T α β τ : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ}
    (hu : IsDiscretePDESolutionOn V T α β τ u₀ u) :
    IsDiscretePDESupersolutionOn V T α β τ u :=
  ⟨hu.2.1, fun t ht i ↦ ⟨_, (hu.2.2 t ⟨ht.1.le, ht.2⟩ i).hasDerivWithinAt, le_rfl⟩⟩

/-- A global subsolution restricts to a subsolution on `[0, τ]`. -/
theorem IsDiscretePDESubsolution.on_Icc {V : Finset (Fin d → ZMod N)} {T α β : ℝ}
    {v : ℝ → (Fin d → ZMod N) → ℝ} (hv : IsDiscretePDESubsolution V T α β v) {τ : ℝ} :
    IsDiscretePDESubsolutionOn V T α β τ v :=
  ⟨fun i ↦ (hv.1 i).mono Icc_subset_Ici_self, fun t ht i ↦
    ⟨_, (hv.2 t ht.1 i).1.hasDerivWithinAt, (hv.2 t ht.1 i).2⟩⟩

/-- A global supersolution restricts to a supersolution on `[0, τ]`. -/
theorem IsDiscretePDESupersolution.on_Icc {V : Finset (Fin d → ZMod N)} {T α β : ℝ}
    {u : ℝ → (Fin d → ZMod N) → ℝ} (hu : IsDiscretePDESupersolution V T α β u) {τ : ℝ} :
    IsDiscretePDESupersolutionOn V T α β τ u :=
  ⟨fun i ↦ (hu.1 i).mono Icc_subset_Ici_self, fun t ht i ↦
    ⟨_, (hu.2 t ht.1 i).1.hasDerivWithinAt, (hu.2 t ht.1 i).2⟩⟩

/-- Constant profiles satisfying `discretePDERhs V T α β (fun _ ↦ c) 0 ≥ 0` are global
subsolutions. -/
theorem isDiscretePDESubsolution_const {V : Finset (Fin d → ZMod N)} {T α β c : ℝ}
    (hc : 0 ≤ discretePDERhs V T α β (fun _ ↦ c) 0) :
    IsDiscretePDESubsolution V T α β (fun _ _ ↦ c) := by
  refine ⟨fun _ ↦ continuousOn_const, fun t _ i ↦ ?_⟩
  have hd : HasDerivAt (fun _ : ℝ ↦ c) 0 t := hasDerivAt_const t c
  refine ⟨by simpa [hd.deriv] using hd, ?_⟩
  rw [hd.deriv, discretePDERhs_def]
  rw [discretePDERhs_def] at hc
  have hlap : discreteTorusLaplacian (fun _ : Fin d → ZMod N ↦ c) i = 0 := by
    simp [discreteTorusLaplacian_def]; ring
  have hlap0 : discreteTorusLaplacian (fun _ : Fin d → ZMod N ↦ c) 0 = 0 := by
    simp [discreteTorusLaplacian_def]; ring
  rw [hlap0] at hc
  rw [hlap, schellingDrift_shift]
  simpa [schellingDrift_shift] using hc

/-- Constant profiles satisfying `discretePDERhs V T α β (fun _ ↦ c) 0 ≤ 0` are global
supersolutions. -/
theorem isDiscretePDESupersolution_const {V : Finset (Fin d → ZMod N)} {T α β c : ℝ}
    (hc : discretePDERhs V T α β (fun _ ↦ c) 0 ≤ 0) :
    IsDiscretePDESupersolution V T α β (fun _ _ ↦ c) := by
  refine ⟨fun _ ↦ continuousOn_const, fun t _ i ↦ ?_⟩
  have hd : HasDerivAt (fun _ : ℝ ↦ c) 0 t := hasDerivAt_const t c
  refine ⟨by simpa [hd.deriv] using hd, ?_⟩
  rw [hd.deriv, discretePDERhs_def]
  rw [discretePDERhs_def] at hc
  have hlap : discreteTorusLaplacian (fun _ : Fin d → ZMod N ↦ c) i = 0 := by
    simp [discreteTorusLaplacian_def]; ring
  have hlap0 : discreteTorusLaplacian (fun _ : Fin d → ZMod N ↦ c) 0 = 0 := by
    simp [discreteTorusLaplacian_def]; ring
  rw [hlap0] at hc
  rw [hlap, schellingDrift_shift]
  simpa [schellingDrift_shift] using hc

/-! ### 2. Global Existence and Uniqueness by Picard Iteration -/

/-- Picard iterates for the global discrete reaction-diffusion ODE on $\mathbb{R}$. -/
def discretePicard (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) : ℕ → ℝ → (Fin d → ZMod N) → ℝ
  | 0 => fun _ ↦ u₀
  | n + 1 => fun t i ↦
      u₀ i + ∫ s in (0 : ℝ)..t, discretePDERhs V T α β (discretePicard V T α β u₀ n s) i
/-- Zeroth Picard iterate equals the constant-in-time profile `u₀`. -/
@[simp] theorem discretePicard_zero (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) :
    discretePicard V T α β u₀ 0 t = u₀ := rfl
/-- Successor step of `discretePicard`. -/
theorem discretePicard_succ (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (n : ℕ) (t : ℝ) (i : Fin d → ZMod N) :
    discretePicard V T α β u₀ (n + 1) t i =
      u₀ i + ∫ s in (0 : ℝ)..t, discretePDERhs V T α β (discretePicard V T α β u₀ n s) i := rfl

private lemma continuous_discretePicard [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) (n : ℕ) :
    Continuous (discretePicard V T α β u₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      refine continuous_pi fun i ↦ continuous_const.add ?_
      have hcont : Continuous (fun s ↦ discretePDERhs V T α β (discretePicard V T α β u₀ n s) i) :=
        (continuous_apply i).comp ((continuous_discretePDERhs hV T α β).comp ih)
      exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0

private lemma discretePicard_zero_eq (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (n : ℕ) :
    discretePicard V T α β u₀ n 0 = u₀ := by
  cases n with
  | zero => rfl
  | succ n => ext i; simp [discretePicard]

/-- Global unique solution $u^N(t, i)$ of the discrete Schelling reaction-diffusion PDE. -/
def schellingDiscreteSol (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) (i : Fin d → ZMod N) : ℝ :=
  limUnder atTop fun n ↦ discretePicard V T α β u₀ n t i

/-- Definitional expansion of `schellingDiscreteSol`. -/
theorem schellingDiscreteSol_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) :
    schellingDiscreteSol V T α β u₀ =
      fun t i ↦ limUnder atTop fun n ↦ discretePicard V T α β u₀ n t i := rfl

/-- Initial value `schellingDiscreteSol V T α β u₀ 0 i = u₀ i`. -/
@[simp]
theorem schellingDiscreteSol_zero (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    schellingDiscreteSol V T α β u₀ 0 i = u₀ i := by
  have hc : (fun n ↦ discretePicard V T α β u₀ n 0 i) = fun _ ↦ u₀ i := by
    ext n; rw [discretePicard_zero_eq]
  rw [schellingDiscreteSol_def]; dsimp only; rw [hc]; exact tendsto_const_nhds.limUnder_eq

private lemma dist_discretePicard_succ_le [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) :
    ∃ (L C₀ : ℝ), 0 < L ∧ 0 ≤ C₀ ∧ ∀ n : ℕ, ∀ t : ℝ,
      dist (discretePicard V T α β u₀ (n + 1) t) (discretePicard V T α β u₀ n t) ≤
        (C₀ / L) * (L * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨L₀, hL₀⟩ := lipschitzWith_discretePDERhs hV T α β
  let L : ℝ := max (L₀ : ℝ) 1
  have hL : 0 < L := by positivity
  let C₀ : ℝ := dist (discretePDERhs V T α β u₀) 0
  have hC₀ : 0 ≤ C₀ := dist_nonneg
  refine ⟨L, C₀, hL, hC₀, fun n ↦ ?_⟩
  induction n with
  | zero =>
      intro t
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        show (C₀ / L) * (L * |t|) = C₀ * |t| by field_simp [hL.ne'],
        dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      change |(u₀ i + ∫ s in (0 : ℝ)..t, discretePDERhs V T α β u₀ i) - u₀ i| ≤ C₀ * |t|
      rw [add_sub_cancel_left, intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_mul,
        mul_comm |t|]
      have hi : |discretePDERhs V T α β u₀ i| ≤ C₀ := by
        simpa [C₀, Real.dist_eq] using dist_le_pi_dist (discretePDERhs V T α β u₀) 0 i
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg t)
  | succ n ih =>
      intro t
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      change |(u₀ i + ∫ s in (0 : ℝ)..t,
          discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i) -
          (u₀ i + ∫ s in (0 : ℝ)..t,
          discretePDERhs V T α β (discretePicard V T α β u₀ n s) i)| ≤ _
      have hcont1 : Continuous (fun s ↦
          discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i) :=
        (continuous_apply i).comp ((continuous_discretePDERhs hV T α β).comp
          (continuous_discretePicard hV T α β u₀ (n + 1)))
      have hcont0 : Continuous (fun s ↦
          discretePDERhs V T α β (discretePicard V T α β u₀ n s) i) :=
        (continuous_apply i).comp ((continuous_discretePDERhs hV T α β).comp
          (continuous_discretePicard hV T α β u₀ n))
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (hcont1.intervalIntegrable 0 t) (hcont0.intervalIntegrable 0 t), ← Real.norm_eq_abs]
      have hpt (s : ℝ) : ‖discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i -
          discretePDERhs V T α β (discretePicard V T α β u₀ n s) i‖ ≤
          L * ((C₀ / L) * (L * |s|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [Real.norm_eq_abs]
        have hd1 : |discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i -
            discretePDERhs V T α β (discretePicard V T α β u₀ n s) i| ≤
            (L₀ : ℝ) * dist (discretePicard V T α β u₀ (n + 1) s)
              (discretePicard V T α β u₀ n s) := by
          have := (dist_le_pi_dist
            (discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s))
            (discretePDERhs V T α β (discretePicard V T α β u₀ n s)) i).trans
            (hL₀.dist_le_mul _ _)
          simpa [Real.dist_eq] using this
        refine hd1.trans ?_
        calc (L₀ : ℝ) * dist (discretePicard V T α β u₀ (n + 1) s)
              (discretePicard V T α β u₀ n s)
            ≤ L * dist (discretePicard V T α β u₀ (n + 1) s) (discretePicard V T α β u₀ n s) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
          _ ≤ L * ((C₀ / L) * (L * |s|) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih s) hL.le
      have hint_eq : (∫ s in (0 : ℝ)..t, |s| ^ (n + 1)) =
          |t| ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ∨
          (∫ s in (0 : ℝ)..t, |s| ^ (n + 1)) =
          -(|t| ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
        rcases le_total 0 t with ht | ht
        · left
          rw [abs_of_nonneg ht]
          have hcon : ∫ s in (0 : ℝ)..t, |s| ^ (n + 1) = ∫ s in (0 : ℝ)..t, s ^ (n + 1) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1]
          rw [hcon, integral_pow]; push_cast; simp; ring
        · right
          rw [abs_of_nonpos ht]
          have hcon : ∫ s in (0 : ℝ)..t, |s| ^ (n + 1) =
              ∫ s in (0 : ℝ)..t, (-s) ^ (n + 1) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_ge ht] at hs; rw [abs_of_nonpos hs.2]
          rw [hcon]
          have hd (s : ℝ) :
              HasDerivAt (fun r : ℝ ↦ -((-r) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)))
                ((-s) ^ (n + 1)) s := by
            have h1 := ((hasDerivAt_neg s).pow (n + 2)).div_const ((n + 2 : ℕ) : ℝ)
            refine h1.neg.congr_deriv ?_
            have hne : (n : ℝ) + 2 ≠ 0 := by positivity
            push_cast
            field_simp [hne]
          have hcont_neg : Continuous (fun s : ℝ ↦ (-s) ^ (n + 1)) :=
            continuous_neg.pow (n + 1)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
            (hcont_neg.intervalIntegrable 0 t)]
          simp
      have hint_abs : |∫ s in (0 : ℝ)..t, L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
            ((n + 1).factorial : ℝ))| =
          (C₀ / L) * (L * |t|) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
        have hrew : (fun s : ℝ ↦
              L * ((C₀ / L) * (L * |s|) ^ (n + 1) / ((n + 1).factorial : ℝ))) =
            fun s ↦ (C₀ * L ^ (n + 1) / ((n + 1).factorial : ℝ)) * |s| ^ (n + 1) := by
          ext s; rw [mul_pow]; field_simp [hL.ne']
        rw [hrew, intervalIntegral.integral_const_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ C₀ * L ^ (n + 1) / ((n + 1).factorial : ℝ))]
        have hpow_abs : |∫ s in (0 : ℝ)..t, |s| ^ (n + 1)| = |t| ^ (n + 2) / ((n + 2 : ℕ) : ℝ) := by
          rcases hint_eq with h1 | h1 <;> rw [h1]
          · exact abs_of_nonneg (by positivity)
          · rw [abs_neg]; exact abs_of_nonneg (by positivity)
        have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
          rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul]
        rw [hpow_abs, hfac, mul_pow]
        field_simp [hL.ne']; ring
      have hle_abs : ‖∫ s in (0 : ℝ)..t,
          (discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i -
          discretePDERhs V T α β (discretePicard V T α β u₀ n s) i)‖ ≤
          |∫ s in (0 : ℝ)..t, L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
            ((n + 1).factorial : ℝ))| := by
        have hmono : |∫ s in (0 : ℝ)..t,
            ‖discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i -
              discretePDERhs V T α β (discretePicard V T α β u₀ n s) i‖| ≤
            |∫ s in (0 : ℝ)..t, L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
              ((n + 1).factorial : ℝ))| := by
          rcases le_total 0 t with ht | ht
          · have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..t,
                ‖discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i -
                  discretePDERhs V T α β (discretePicard V T α β u₀ n s) i‖ :=
              intervalIntegral.integral_nonneg ht (fun _ _ ↦ norm_nonneg _)
            have hnn2 : 0 ≤ ∫ s in (0 : ℝ)..t, L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
                ((n + 1).factorial : ℝ)) :=
              intervalIntegral.integral_nonneg ht (fun _ _ ↦ by positivity)
            rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
            exact intervalIntegral.integral_mono_on ht
              ((hcont1.sub hcont0).norm.intervalIntegrable 0 t)
              ((by fun_prop : Continuous fun s ↦ L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
                ((n + 1).factorial : ℝ))).intervalIntegrable 0 t)
              (fun s _ ↦ hpt s)
          · rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_symm t 0,
              abs_neg, abs_neg]
            have hnn1 : 0 ≤ ∫ s in t..(0 : ℝ),
                ‖discretePDERhs V T α β (discretePicard V T α β u₀ (n + 1) s) i -
                  discretePDERhs V T α β (discretePicard V T α β u₀ n s) i‖ :=
              intervalIntegral.integral_nonneg ht (fun _ _ ↦ norm_nonneg _)
            have hnn2 : 0 ≤ ∫ s in t..(0 : ℝ), L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
                ((n + 1).factorial : ℝ)) :=
              intervalIntegral.integral_nonneg ht (fun _ _ ↦ by positivity)
            rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
            exact intervalIntegral.integral_mono_on ht
              ((hcont1.sub hcont0).norm.intervalIntegrable t 0)
              ((by fun_prop : Continuous fun s ↦ L * ((C₀ / L) * (L * |s|) ^ (n + 1) /
                ((n + 1).factorial : ℝ))).intervalIntegrable t 0)
              (fun s _ ↦ hpt s)
        exact (intervalIntegral.norm_integral_le_abs_integral_norm).trans hmono
      exact hle_abs.trans_eq hint_abs

private lemma tendstoUniformlyOn_discretePicard [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) (a b : ℝ) :
    TendstoUniformlyOn (discretePicard V T α β u₀) (schellingDiscreteSol V T α β u₀)
      atTop (Icc a b) := by
  obtain ⟨L, C₀, hL, hC₀, hstep⟩ := dist_discretePicard_succ_le hV T α β u₀
  let R : ℝ := max |a| |b|
  have hR : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  have hab (t : ℝ) (ht : t ∈ Icc a b) : |t| ≤ R :=
    abs_le.mpr ⟨by linarith [ht.1, neg_le_abs a, le_max_left |a| |b|],
      by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
  let u : ℕ → ℝ := fun n ↦ (C₀ / L) * (L * R) ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hu_sum : Summable u := by
    have hpow := (Real.summable_pow_div_factorial (L * R)).comp_injective Nat.succ_injective
    have hmu : Summable fun n : ℕ ↦ (C₀ / L) * ((L * R) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      hpow.mul_left (C₀ / L)
    exact hmu.congr fun n ↦ by dsimp [u]; ring
  have hcauchy : UniformCauchySeqOn (discretePicard V T α β u₀) atTop (Icc a b) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp
      (hu_sum.hasSum.tendsto_sum_nat.cauchySeq) ε hε
    refine ⟨N₀, fun m hm n hn t ht ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have htel : dist (discretePicard V T α β u₀ m t) (discretePicard V T α β u₀ (m + k) t) ≤
        ∑ j ∈ Finset.range k, u (m + j) := by
      refine (dist_le_range_sum_dist (fun j ↦ discretePicard V T α β u₀ (m + j) t) k).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [dist_comm]
      refine (hstep (m + j) t).trans ?_
      have hle_t : L * |t| ≤ L * R := mul_le_mul_of_nonneg_left (hab t ht) hL.le
      dsimp only [u]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_t _) (by positivity))
        (Nat.cast_nonneg _)
    have hdiff : ∑ j ∈ Finset.range k, u (m + j) =
        (∑ j ∈ Finset.range (m + k), u j) - ∑ j ∈ Finset.range m, u j := by
      rw [Finset.sum_range_add, add_sub_cancel_left]
    have hlt := hN₀ (m + k) (by omega) m hm
    rw [Real.dist_eq, abs_of_nonneg (by
      rw [← hdiff]; exact Finset.sum_nonneg fun j _ ↦ by dsimp [u]; positivity)] at hlt
    linarith
  refine hcauchy.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy.cauchySeq ht)
  have heq : schellingDiscreteSol V T α β u₀ t = y := by
    ext i
    rw [schellingDiscreteSol_def]
    exact ((continuous_apply i).tendsto y |>.comp hy).limUnder_eq
  rw [heq]; exact hy

/-- Global continuity of `schellingDiscreteSol V T α β u₀` on `ℝ`. -/
theorem continuous_schellingDiscreteSol [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) :
    Continuous (schellingDiscreteSol V T α β u₀) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hunif := tendstoUniformlyOn_discretePicard hV T α β u₀ (t₀ - 1) (t₀ + 1)
  have hcontOn : ContinuousOn (schellingDiscreteSol V T α β u₀) (Icc (t₀ - 1) (t₀ + 1)) :=
    hunif.continuousOn (Filter.Eventually.of_forall fun n ↦
      (continuous_discretePicard hV T α β u₀ n).continuousOn).frequently
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Integral equation satisfied by `schellingDiscreteSol` on all of `ℝ`. -/
theorem schellingDiscreteSol_eq_integral [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) (i : Fin d → ZMod N) :
    schellingDiscreteSol V T α β u₀ t i =
      u₀ i + ∫ s in (0 : ℝ)..t,
        discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s) i := by
  have hunif := tendstoUniformlyOn_discretePicard hV T α β u₀ (min 0 t) (max 0 t)
  have ht_mem : t ∈ Icc (min 0 t) (max 0 t) := ⟨min_le_right 0 t, le_max_right 0 t⟩
  have hlim_lhs : Tendsto (fun n ↦ discretePicard V T α β u₀ (n + 1) t i) atTop
      (𝓝 (schellingDiscreteSol V T α β u₀ t i)) :=
    ((continuous_apply i).tendsto _ |>.comp (hunif.tendsto_at ht_mem)).comp
      (tendsto_add_atTop_nat 1)
  have hcont_rhs : Continuous (fun s ↦
      discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s) i) :=
    (continuous_apply i).comp
      ((continuous_discretePDERhs hV T α β).comp (continuous_schellingDiscreteSol hV T α β u₀))
  have hlim_rhs : Tendsto (fun n ↦ discretePicard V T α β u₀ (n + 1) t i) atTop
      (𝓝 (u₀ i + ∫ s in (0 : ℝ)..t,
        discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s) i)) := by
    obtain ⟨L, hL⟩ := lipschitzWith_discretePDERhs hV T α β
    refine tendsto_const_nhds.add ?_
    have hint_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
        discretePDERhs V T α β (discretePicard V T α β u₀ n s) i) atTop
        (𝓝 (∫ s in (0 : ℝ)..t,
          discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s) i)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      let M : ℝ := (L : ℝ) * (|t| + 1) + 1
      have hM : 0 < M := by positivity
      obtain ⟨N₀, hN₀⟩ :=
        ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / M) (by positivity)).exists_forall_of_atTop
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hcont_n : Continuous (fun s ↦
          discretePDERhs V T α β (discretePicard V T α β u₀ n s) i) :=
        (continuous_apply i).comp ((continuous_discretePDERhs hV T α β).comp
          (continuous_discretePicard hV T α β u₀ n))
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcont_n.intervalIntegrable 0 t)
        (hcont_rhs.intervalIntegrable 0 t), ← Real.norm_eq_abs]
      have hpt : ∀ s ∈ uIoc (0 : ℝ) t,
          ‖discretePDERhs V T α β (discretePicard V T α β u₀ n s) i -
            discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s) i‖ ≤
          (L : ℝ) * (ε / M) := fun s hs ↦ by
        have hs_mem : s ∈ Icc (min 0 t) (max 0 t) := by
          have hs' : s ∈ uIcc (0 : ℝ) t := Ioc_subset_Icc_self hs
          rcases le_total 0 t with ht | ht
          · rw [uIcc_of_le ht] at hs'; rw [min_eq_left ht, max_eq_right ht]; exact hs'
          · rw [uIcc_of_ge ht] at hs'; rw [min_eq_right ht, max_eq_left ht]; exact hs'
        have hdist := hN₀ n hn s hs_mem
        rw [Real.norm_eq_abs]
        have hd := (dist_le_pi_dist
          (discretePDERhs V T α β (discretePicard V T α β u₀ n s))
          (discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s)) i).trans
          (hL.dist_le_mul _ _)
        rw [Real.dist_eq] at hd
        refine hd.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        rw [dist_comm]; exact hdist.le
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      refine hbound.trans_lt ?_
      rw [sub_zero]
      have hle_M : (L : ℝ) * |t| < M := by dsimp [M]; nlinarith [L.coe_nonneg, abs_nonneg t]
      calc (L : ℝ) * (ε / M) * |t| = ((L : ℝ) * |t| / M) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hM).mpr hle_M) hε
        _ = ε := one_mul ε
    exact hint_lim
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Global differentiability: `schellingDiscreteSol` satisfies the discrete PDE at every `t : ℝ`
with `HasDerivAt` (hence at every `t ≥ 0` and every `t > 0`). -/
theorem hasDerivAt_schellingDiscreteSol [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) (i : Fin d → ZMod N) :
    HasDerivAt (fun s ↦ schellingDiscreteSol V T α β u₀ s i)
      (discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ t) i) t := by
  have hcont : Continuous (fun s ↦
      discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s) i) :=
    (continuous_apply i).comp
      ((continuous_discretePDERhs hV T α β).comp (continuous_schellingDiscreteSol hV T α β u₀))
  have hd := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (u₀ i)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  exact schellingDiscreteSol_eq_integral hV T α β u₀ s i

/-- Global existence: `schellingDiscreteSol` is a global classical solution of the discrete
Schelling reaction-diffusion PDE. -/
theorem isDiscretePDESolution_schellingDiscreteSol [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) :
    IsDiscretePDESolution V T α β u₀ (schellingDiscreteSol V T α β u₀) :=
  ⟨schellingDiscreteSol_zero V T α β u₀,
   fun i ↦ (continuous_apply i).comp (continuous_schellingDiscreteSol hV T α β u₀),
   fun t _ i ↦ hasDerivAt_schellingDiscreteSol hV T α β u₀ t i⟩

/-- Uniqueness: any classical solution on `[0, τ]` equals `schellingDiscreteSol V T α β u₀`
everywhere on `[0, τ]`. -/
theorem eq_schellingDiscreteSol_of_isDiscretePDESolutionOn [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) {T α β τ : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ}
    (hu : IsDiscretePDESolutionOn V T α β τ u₀ u) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    u t = schellingDiscreteSol V T α β u₀ t := by
  obtain ⟨L, hL⟩ := lipschitzWith_discretePDERhs hV T α β
  have hu_cont : ContinuousOn u (Icc 0 τ) := continuousOn_pi.mpr hu.2.1
  have hw_cont : ContinuousOn (schellingDiscreteSol V T α β u₀) (Icc 0 τ) :=
    (continuous_schellingDiscreteSol hV T α β u₀).continuousOn
  have hu_deriv : ∀ s ∈ Ico 0 τ, HasDerivWithinAt u (discretePDERhs V T α β (u s)) (Ici s) s :=
    fun s hs ↦ (hasDerivAt_pi.mpr (hu.2.2 s ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt
  have hw_deriv : ∀ s ∈ Ico 0 τ,
      HasDerivWithinAt (schellingDiscreteSol V T α β u₀)
        (discretePDERhs V T α β (schellingDiscreteSol V T α β u₀ s)) (Ici s) s :=
    fun s _ ↦ (hasDerivAt_pi.mpr (hasDerivAt_schellingDiscreteSol hV T α β u₀ s)).hasDerivWithinAt
  have h0 : u 0 = schellingDiscreteSol V T α β u₀ 0 := by
    ext i; rw [hu.1 i, schellingDiscreteSol_zero]
  exact ODE_solution_unique (fun _ ↦ hL) hu_cont hu_deriv hw_cont hw_deriv h0 ht

/-- Global uniqueness: any global classical solution equals `schellingDiscreteSol`
at all `t ≥ 0`. -/
theorem eq_schellingDiscreteSol_of_isDiscretePDESolution [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) {T α β : ℝ}
    {u₀ : (Fin d → ZMod N) → ℝ} {u : ℝ → (Fin d → ZMod N) → ℝ}
    (hu : IsDiscretePDESolution V T α β u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    u t = schellingDiscreteSol V T α β u₀ t :=
  eq_schellingDiscreteSol_of_isDiscretePDESolutionOn hV (hu.on_Icc t) ⟨ht, le_rfl⟩

end DiscretePDEOperator

/-! ### 3. Centered Discrete Transformation (`\label{eq:discretPDE-H}`) -/

section CenteredDiscretePDE

variable {d N : ℕ}

/-- Centered discrete solution $v^N(t, i) = 2 u^N(t, i) - 1$. -/
def schellingCenteredDiscreteSol (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) (i : Fin d → ZMod N) : ℝ :=
  2 * schellingDiscreteSol V T α β u₀ t i - 1
/-- Definitional expansion of `schellingCenteredDiscreteSol`. -/
theorem schellingCenteredDiscreteSol_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) (i : Fin d → ZMod N) :
    schellingCenteredDiscreteSol V T α β u₀ t i =
      2 * schellingDiscreteSol V T α β u₀ t i - 1 := rfl
/-- Initial condition $v^N(0, i) = 2 u_0(i) - 1$. -/
@[simp] theorem schellingCenteredDiscreteSol_zero (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (u₀ : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    schellingCenteredDiscreteSol V T α β u₀ 0 i = 2 * u₀ i - 1 := by
  simp [schellingCenteredDiscreteSol_def]
/-- Continuity of `t ↦ schellingCenteredDiscreteSol V T α β u₀ t i`. -/
theorem continuous_schellingCenteredDiscreteSol [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    Continuous (fun s ↦ schellingCenteredDiscreteSol V T α β u₀ s i) :=
  (continuous_const.mul ((continuous_apply i).comp
    (continuous_schellingDiscreteSol hV T α β u₀))).sub continuous_const

/-- Centered discrete PDE satisfied by `schellingCenteredDiscreteSol`:
$\partial_t v^N(t, i) = 2\alpha N^2 \Delta v^N(t, i) - (2\beta + 1) v^N(t, i) + H(i, v^N(t))$. -/
theorem hasDerivAt_schellingCenteredDiscreteSol [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T α β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) (t : ℝ) (i : Fin d → ZMod N) :
    HasDerivAt (fun s ↦ schellingCenteredDiscreteSol V T α β u₀ s i)
      (2 * α * (N : ℝ) ^ 2 *
          discreteTorusLaplacian (schellingCenteredDiscreteSol V T α β u₀ t) i -
        (2 * β + 1) * schellingCenteredDiscreteSol V T α β u₀ t i +
        schellingCenteredDrift V T i (schellingCenteredDiscreteSol V T α β u₀ t)) t := by
  have hbase := ((hasDerivAt_schellingDiscreteSol hV T α β u₀ t i).const_mul 2).sub_const 1
  refine hbase.congr_deriv ?_
  have hlap : discreteTorusLaplacian (schellingCenteredDiscreteSol V T α β u₀ t) i =
      2 * discreteTorusLaplacian (schellingDiscreteSol V T α β u₀ t) i := by
    simp only [discreteTorusLaplacian_def, schellingCenteredDiscreteSol_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdrift : schellingCenteredDrift V T i (schellingCenteredDiscreteSol V T α β u₀ t) =
      2 * schellingDrift V T i (schellingDiscreteSol V T α β u₀ t) +
        (2 * schellingDiscreteSol V T α β u₀ t i - 1) := by
    rw [schellingCenteredDrift_def]
    have hin : (fun j ↦ (schellingCenteredDiscreteSol V T α β u₀ t j + 1) / 2) =
        schellingDiscreteSol V T α β u₀ t := by
      ext j; simp [schellingCenteredDiscreteSol_def]
    rw [hin, schellingCenteredDiscreteSol_def]
  rw [hlap, hdrift, discretePDERhs_def, schellingCenteredDiscreteSol_def]
  ring

end CenteredDiscretePDE

/-! ### 4. Discrete Comparison Principle (`\label{prop:subsuper_sol_G}`) -/

section DiscreteComparison

variable {d N : ℕ}

private lemma discreteLaplacian_sub_nonneg_of_argmax {u : (Fin d → ZMod N) → ℝ}
    {i₀ : Fin d → ZMod N} (hmax : ∀ j, u j ≤ u i₀) : discreteTorusLaplacian u i₀ ≤ 0 := by
  rw [discreteTorusLaplacian_def]
  exact Finset.sum_nonpos fun k _ ↦ by
    linarith [hmax (i₀ + Pi.single k 1), hmax (i₀ - Pi.single k 1)]

/-- **Discrete parabolic comparison principle** on `[0, τ]`: if `v` is a subsolution and `u` is
a supersolution on `[0, τ]` with `0 ≤ α` and `v 0 i ≤ u 0 i` for all `i`, then `v t i ≤ u t i`
for all `t ∈ [0, τ]` and all `i`. -/
theorem discretePDE_sub_le_super [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    {T α β τ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) {v u : ℝ → (Fin d → ZMod N) → ℝ}
    (hv : IsDiscretePDESubsolutionOn V T α β τ v)
    (hu : IsDiscretePDESupersolutionOn V T α β τ u)
    (hinit : ∀ i, v 0 i ≤ u 0 i) {t : ℝ} (ht : t ∈ Icc 0 τ) (i : Fin d → ZMod N) :
    v t i ≤ u t i := by
  have hN_pos : (0 : ℝ) ≤ 2 * α * (N : ℝ) ^ 2 := by positivity
  let M : ℝ := 2 * |β| + ((V.card + 1 : ℕ) : ℝ) + 1
  have hM : 0 < M := by positivity
  by_contra! hnot
  let ψ : (Fin d → ZMod N) → ℝ → ℝ := fun j r ↦ (v r j - u r j) * Real.exp (-M * r)
  have hψ_cont (j : Fin d → ZMod N) : ContinuousOn (ψ j) (Icc 0 τ) :=
    ((hv.1 j).sub (hu.1 j)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hne_Icc : (Icc (0 : ℝ) τ).Nonempty := ⟨0, le_rfl, hτ⟩
  have hmax_j (j : Fin d → ZMod N) : ∃ s ∈ Icc 0 τ, IsMaxOn (ψ j) (Icc 0 τ) s :=
    isCompact_Icc.exists_isMaxOn hne_Icc (hψ_cont j)
  choose tj htj_mem htj_max using hmax_j
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ ψ j (tj j)) Finset.univ_nonempty
  let t₀ : ℝ := tj i₀
  have ht₀_mem : t₀ ∈ Icc 0 τ := htj_mem i₀
  have ht₀_max : ∀ r ∈ Icc 0 τ, ∀ j, ψ j r ≤ ψ i₀ t₀ := fun r hr j ↦
    (htj_max j hr).trans (hi₀_max j (Finset.mem_univ j))
  have hψ_pos : 0 < ψ i₀ t₀ :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hnot) (Real.exp_pos _)) (ht₀_max t ht i)
  have ht₀_ne : t₀ ≠ 0 := by
    rintro h0
    have hle0 : ψ i₀ t₀ ≤ 0 := by
      dsimp only [ψ]; rw [h0, mul_zero, Real.exp_zero, mul_one]; linarith [hinit i₀]
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 ht₀_ne.symm
  have ht₀_Ioc : t₀ ∈ Ioc 0 τ := ⟨ht₀_pos, ht₀_mem.2⟩
  obtain ⟨dv, hdv, hdv_le⟩ := hv.2 t₀ ht₀_Ioc i₀
  obtain ⟨du, hdu, hdu_ge⟩ := hu.2 t₀ ht₀_Ioc i₀
  have hde : HasDerivWithinAt (fun r ↦ Real.exp (-M * r))
      (-M * Real.exp (-M * t₀)) (Icc 0 τ) t₀ := by
    have h1 := (((hasDerivAt_id t₀).const_mul (-M)).exp).hasDerivWithinAt (s := Icc 0 τ)
    refine h1.congr_deriv ?_; simp; ring
  let δ : ℝ := v t₀ i₀ - u t₀ i₀
  have hpos_diff : 0 < δ := by
    by_contra hle; push Not at hle
    have hnp : ψ i₀ t₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    linarith
  have hdψ : HasDerivWithinAt (ψ i₀)
      ((dv - du - M * δ) * Real.exp (-M * t₀)) (Icc 0 τ) t₀ :=
    ((hdv.sub hdu).mul hde).congr_deriv (by dsimp [δ]; ring)
  have hmax_r : IsMaxOn (ψ i₀) (Icc 0 τ) t₀ := htj_max i₀
  have hderiv_nn : 0 ≤ (dv - du - M * δ) * Real.exp (-M * t₀) := by
    by_contra hneg
    push Not at hneg
    have hd_left : HasDerivWithinAt (ψ i₀)
        ((dv - du - M * δ) * Real.exp (-M * t₀)) (Icc 0 t₀) t₀ :=
      hdψ.mono (Icc_subset_Icc_right ht₀_Ioc.2)
    have htend : Tendsto (fun r ↦ (ψ i₀ r - ψ i₀ t₀) / (r - t₀))
        (𝓝[<] t₀) (𝓝 ((dv - du - M * δ) * Real.exp (-M * t₀))) := by
      have hd_nhds := hasDerivWithinAt_iff_tendsto_slope.mp hd_left
      have hnhds_lt : (Ioo 0 t₀) ⊆ Icc 0 t₀ \ {t₀} := fun r hr ↦ ⟨⟨hr.1.le, hr.2.le⟩, hr.2.ne⟩
      exact (hd_nhds.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) hnhds_lt))).congr fun r ↦
        slope_def_field (ψ i₀) t₀ r
    obtain ⟨r, hr_lt, hr_mem⟩ := ((htend.eventually (gt_mem_nhds hneg)).and
      (Ioo_mem_nhdsLT ht₀_pos)).exists
    have hnum_nn : ψ i₀ r - ψ i₀ t₀ ≤ 0 :=
      sub_nonpos.mpr (hmax_r ⟨hr_mem.1.le, hr_mem.2.le.trans ht₀_Ioc.2⟩)
    have hden_neg : r - t₀ < 0 := sub_neg.mpr hr_mem.2
    have hquo_nn : 0 ≤ (ψ i₀ r - ψ i₀ t₀) / (r - t₀) :=
      div_nonneg_of_nonpos hnum_nn hden_neg.le
    linarith
  have hdvdu_ge : M * δ ≤ dv - du := by
    have h1 : 0 ≤ dv - du - M * δ :=
      nonneg_of_mul_nonneg_left hderiv_nn (Real.exp_pos _)
    linarith
  have hmax_space : ∀ j, v t₀ j - u t₀ j ≤ δ := fun j ↦ by
    have h := ht₀_max t₀ ht₀_mem j
    dsimp only [ψ] at h
    exact le_of_mul_le_mul_right h (Real.exp_pos _)
  have hlap_diff : discreteTorusLaplacian (v t₀) i₀ - discreteTorusLaplacian (u t₀) i₀ ≤ 0 := by
    have hsub : discreteTorusLaplacian (v t₀) i₀ - discreteTorusLaplacian (u t₀) i₀ =
        discreteTorusLaplacian (fun j ↦ v t₀ j - u t₀ j) i₀ := by
      simp only [discreteTorusLaplacian_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]; exact discreteLaplacian_sub_nonneg_of_argmax hmax_space
  let w : (Fin d → ZMod N) → ℝ := fun j ↦ u t₀ j + δ
  have hvw : ∀ j, v t₀ j ≤ w j := fun j ↦ by dsimp [w]; linarith [hmax_space j]
  have hwi : v t₀ i₀ = w i₀ := by dsimp [w, δ]; ring
  have hG_mono : schellingDrift V T i₀ (v t₀) ≤ schellingDrift V T i₀ w :=
    schellingDrift_mono V T i₀ (fun j _ ↦ hvw (i₀ + j)) hwi.symm
  have hG_lip : schellingDrift V T i₀ w - schellingDrift V T i₀ (u t₀) ≤
      ((V.card + 1 : ℕ) : ℝ) * δ := by
    have habs := abs_schellingDrift_sub_le hV T i₀ w (u t₀)
    have hdiff : ∀ j, |w j - u t₀ j| = δ := fun j ↦ by
      rw [show w j - u t₀ j = δ by dsimp [w]; ring, abs_of_pos hpos_diff]
    simp_rw [hdiff, Finset.sum_const, nsmul_eq_mul] at habs
    have hrew : (V.card : ℝ) * δ + δ = ((V.card + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    rw [hrew] at habs
    exact (le_abs_self _).trans habs
  have hβ_diff : β * (1 - 2 * v t₀ i₀) - β * (1 - 2 * u t₀ i₀) ≤ 2 * |β| * δ := by
    rw [show β * (1 - 2 * v t₀ i₀) - β * (1 - 2 * u t₀ i₀) = (-2 * β) * δ by dsimp [δ]; ring]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, show (-2 * β : ℝ) = -(2 * β) by ring, abs_neg, abs_mul,
      abs_of_pos two_pos, abs_of_pos hpos_diff]
  have hrhs_diff : discretePDERhs V T α β (v t₀) i₀ - discretePDERhs V T α β (u t₀) i₀ ≤
      (2 * |β| + ((V.card + 1 : ℕ) : ℝ)) * δ := by
    rw [discretePDERhs_def, discretePDERhs_def]
    have h1 : 2 * α * (N : ℝ) ^ 2 * discreteTorusLaplacian (v t₀) i₀ -
        2 * α * (N : ℝ) ^ 2 * discreteTorusLaplacian (u t₀) i₀ ≤ 0 := by
      rw [← mul_sub]; exact mul_nonpos_of_nonneg_of_nonpos hN_pos hlap_diff
    linarith
  have hcomb : M * δ ≤ (2 * |β| + ((V.card + 1 : ℕ) : ℝ)) * δ := by linarith
  dsimp only [M] at hcomb
  linarith

/-- Global discrete parabolic comparison principle for global sub- and supersolutions on
`[0, ∞)`. -/
theorem discretePDE_sub_le_super_nonneg [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    {T α β : ℝ} (hα : 0 ≤ α) {v u : ℝ → (Fin d → ZMod N) → ℝ}
    (hv : IsDiscretePDESubsolution V T α β v)
    (hu : IsDiscretePDESupersolution V T α β u)
    (hinit : ∀ i, v 0 i ≤ u 0 i) {t : ℝ} (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    v t i ≤ u t i :=
  discretePDE_sub_le_super hV hα ht hv.on_Icc hu.on_Icc hinit ⟨ht, le_rfl⟩ i

/-- Comparison with a constant subsolution or supersolution for `schellingDiscreteSol`. -/
theorem discretePDE_const_sub_le_super [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    {T α β c₀ c₁ : ℝ} (hα : 0 ≤ α)
    (hc₀ : 0 ≤ discretePDERhs V T α β (fun _ ↦ c₀) 0)
    (hc₁ : discretePDERhs V T α β (fun _ ↦ c₁) 0 ≤ 0)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc c₀ c₁)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    schellingDiscreteSol V T α β u₀ t i ∈ Set.Icc c₀ c₁ := by
  have hsol := isDiscretePDESolution_schellingDiscreteSol hV T α β u₀
  have hsub_const := isDiscretePDESubsolution_const (d := d) (N := N) hc₀
  have hsup_const := isDiscretePDESupersolution_const (d := d) (N := N) hc₁
  refine ⟨?_, ?_⟩
  · exact discretePDE_sub_le_super hV hα ht hsub_const.on_Icc
      (hsol.on_Icc t).isSupersolution (fun j ↦ by
        rw [schellingDiscreteSol_zero]; exact (hu₀ j).1) ⟨ht, le_rfl⟩ i
  · exact discretePDE_sub_le_super hV hα ht (hsol.on_Icc t).isSubsolution
      hsup_const.on_Icc (fun j ↦ by
        rw [schellingDiscreteSol_zero]; exact (hu₀ j).2) ⟨ht, le_rfl⟩ i

end DiscreteComparison

/-! ### 5. Sharp Invariant Interval (`\label{prop:u^Nin01}`) -/

section InvariantInterval

variable {d N : ℕ}

private lemma discretePDERhs_const_eq {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T α β p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    discretePDERhs V T α β (fun _ ↦ p) 0 = β * (1 - 2 * p) + schellingG V.card T p := by
  rw [discretePDERhs_def, schellingDrift_const hV T 0 hp]
  have hlap : discreteTorusLaplacian (fun _ : Fin d → ZMod N ↦ p) 0 = 0 := by
    simp [discreteTorusLaplacian_def]; ring
  rw [hlap, mul_zero, zero_add]

/-- **Invariant interval `[0, 1]`**: for `[NeZero N]`, nonempty `V`, `0 ≤ α`, `0 ≤ β`, and any
`T : ℝ`, if `u₀ i ∈ [0, 1]` for all `i`, then `schellingDiscreteSol V T α β u₀ t i ∈ [0, 1]`
for all `t ≥ 0` and all `i`. -/
theorem schellingDiscreteSol_mem_Icc_zero_one [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    schellingDiscreteSol V T α β u₀ t i ∈ Set.Icc 0 1 := by
  have hc0 : 0 ≤ discretePDERhs V T α β (fun _ ↦ (0 : ℝ)) 0 := by
    rw [discretePDERhs_const_eq hV T α β 0 ⟨le_rfl, zero_le_one⟩, schellingG_zero hV.card_pos T]
    linarith
  have hc1 : discretePDERhs V T α β (fun _ ↦ (1 : ℝ)) 0 ≤ 0 := by
    rw [discretePDERhs_const_eq hV T α β 1 ⟨zero_le_one, le_rfl⟩, schellingG_one hV.card_pos T]
    linarith
  exact discretePDE_const_sub_le_super hV hα hc0 hc1 hu₀ ht i

/-- Centered discrete solution $v^N(t, i) = 2 u^N(t, i) - 1$ remains in `[-1, 1]` for `t ≥ 0`
whenever `u₀ i ∈ [0, 1]` (`0 ≤ α`, `0 ≤ β`). -/
theorem schellingCenteredDiscreteSol_mem_Icc [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    schellingCenteredDiscreteSol V T α β u₀ t i ∈ Set.Icc (-1) 1 := by
  have h := schellingDiscreteSol_mem_Icc_zero_one hV T hα hβ hu₀ ht i
  rw [schellingCenteredDiscreteSol_def]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Sharp invariant-interval preservation**: for `[NeZero N]`, nonempty `V`, `0 ≤ α`, `0 < β`,
ANY `T : ℝ`, and ANY `0 ≤ ε ≤ p^ℓ(β) = β / (1 + 2β)`, constant `ε` is a subsolution and constant
`1 - ε` is a supersolution; hence if `u₀ i ∈ [ε, 1 - ε]` for all `i`, then
`schellingDiscreteSol V T α β u₀ t i ∈ [ε, 1 - ε]` for all `t ≥ 0` and all `i`. -/
theorem schellingDiscreteSol_mem_Icc [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) {α β ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hε0 : 0 ≤ ε)
    (hε_le : ε ≤ schellingPhaseLeft β) {u₀ : (Fin d → ZMod N) → ℝ}
    (hu₀ : ∀ i, u₀ i ∈ Set.Icc ε (1 - ε)) {t : ℝ} (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    schellingDiscreteSol V T α β u₀ t i ∈ Set.Icc ε (1 - ε) := by
  have hord := schellingPhase_strict_order hβ
  have hε_half : ε < 1 / 2 := hε_le.trans_lt (hord.2.1.trans hord.2.2.1)
  have hε_Icc : ε ∈ Set.Icc 0 1 := ⟨hε0, by linarith⟩
  have h1ε_Icc : 1 - ε ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hden : 0 < 1 + 2 * β := by linarith
  have hlin_nn : 0 ≤ β - (1 + 2 * β) * ε := by
    rw [schellingPhaseLeft_def, le_div_iff₀ hden] at hε_le; linarith
  have hg_lo : -ε ≤ schellingG V.card T ε := (schellingG_bounds V.card T hε_Icc).1
  have hg_hi : schellingG V.card T (1 - ε) ≤ ε := by
    have h := (schellingG_bounds V.card T h1ε_Icc).2; linarith
  have hc0 : 0 ≤ discretePDERhs V T α β (fun _ ↦ ε) 0 := by
    rw [discretePDERhs_const_eq hV T α β ε hε_Icc]; linarith
  have hc1 : discretePDERhs V T α β (fun _ ↦ 1 - ε) 0 ≤ 0 := by
    rw [discretePDERhs_const_eq hV T α β (1 - ε) h1ε_Icc]; linarith
  exact discretePDE_const_sub_le_super hV hα hc0 hc1 hu₀ ht i

/-- Uniform interior margin preservation for initial data satisfying `HasUniformDensityMargin`:
taking `ε' = min ε₀ (schellingPhaseLeft β) > 0`, every discrete PDE solution remains in
`[ε', 1 - ε'] ⊂ (0, 1)` uniformly in `N : ℕ+`, `t ≥ 0`, and `i`. -/
theorem schellingDiscreteSol_mem_Ioo_of_hasUniformDensityMargin
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV : ∀ N : ℕ+, (V N).Nonempty) (T : ℝ)
    {α β ε₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀ : HasUniformDensityMargin ε₀ u₀) :
    let ε' : ℝ := min ε₀ (schellingPhaseLeft β)
    0 < ε' ∧ ∀ (N : ℕ+) {t : ℝ}, 0 ≤ t → ∀ i : Fin d → ZMod N,
      schellingDiscreteSol (V N) T α β (u₀ N) t i ∈ Set.Icc ε' (1 - ε') ∧
        schellingDiscreteSol (V N) T α β (u₀ N) t i ∈ Set.Ioo 0 1 := by
  intro ε'
  have hε'_pos : 0 < ε' := lt_min hu₀.1 (schellingPhase_strict_order hβ).1
  refine ⟨hε'_pos, fun N {t} ht i ↦ ?_⟩
  have hmem := schellingDiscreteSol_mem_Icc (V := V N) (hV N) T hα hβ hε'_pos.le
    (min_le_right _ _) (fun j ↦
      ⟨(min_le_left _ _).trans (hu₀.2 N j).1,
       (hu₀.2 N j).2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩) ht i
  exact ⟨hmem, ⟨hε'_pos.trans_le hmem.1, hmem.2.trans_lt (by linarith)⟩⟩

/-- Concrete non-vacuity witness in `d = 1, N = 4, α = 1, β = 1, T = 1/3`, showing preservation
of `[1/3, 2/3]` (`p^ℓ(1) = 1/3`). -/
theorem schellingDiscreteSol_strict_margin_witness :
    let V : Finset (Fin 1 → ZMod 4) := {fun _ ↦ 1}
    ∀ {u₀ : (Fin 1 → ZMod 4) → ℝ}, (∀ i, u₀ i ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ i : Fin 1 → ZMod 4,
        schellingDiscreteSol V (1 / 3) 1 1 u₀ t i ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  intro V u₀ hu₀ t ht i
  have hV : V.Nonempty := ⟨fun _ ↦ 1, Finset.mem_singleton_self _⟩
  have hpl : (1 / 3 : ℝ) ≤ schellingPhaseLeft 1 := by
    rw [schellingPhaseLeft_def]; norm_num
  have h := schellingDiscreteSol_mem_Icc hV (1 / 3) zero_le_one zero_lt_one (by norm_num) hpl
    (fun j ↦ ⟨(hu₀ j).1, (hu₀ j).2.trans_eq (by norm_num)⟩) ht i
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

end InvariantInterval

/-! ### 6. Duhamel Representations and Discrete Gradient Estimate (`\label{prop:gradient_est}`) -/

section DiscreteDuhamelAndGradient

variable {d N : ℕ}

/-- Diffusively rescaled discrete torus heat kernel `p_N(t, i, j)` for the generator
`2 * α * N^2 * Δ`, expressed via `PaperLib.Probability.discreteTorusHeatKernel`. -/
abbrev discreteTorusHeatKernel (d N : ℕ) (α t : ℝ) (i j : Fin d → ZMod N) : ℝ :=
  PaperLib.Probability.discreteTorusHeatKernel d N (4 * α) ((N : ℝ) ^ 2 * t) i j

/-- Nonnegativity of the diffusively rescaled `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_nonneg (d N : ℕ) (α t : ℝ) (i j : Fin d → ZMod N) :
    0 ≤ discreteTorusHeatKernel d N α t i j :=
  PaperLib.Probability.discreteTorusHeatKernel_nonneg d N (4 * α) ((N : ℝ) ^ 2 * t) i j

/-- Initial Dirac-delta value of the diffusively rescaled `discreteTorusHeatKernel` at `t = 0`. -/
theorem discreteTorusHeatKernel_zero {d N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (i j : Fin d → ZMod N) : discreteTorusHeatKernel d N α 0 i j = if i = j then 1 else 0 := by
  simpa [discreteTorusHeatKernel] using PaperLib.Probability.discreteTorusHeatKernel_zero
    (d := d) (N := N) (show 0 < 4 * α by positivity) i j

/-- Spatial shift invariance of the diffusively rescaled `discreteTorusHeatKernel`. -/
theorem discreteTorusHeatKernel_add_right (d N : ℕ) [NeZero N] (α t : ℝ)
    (i j z : Fin d → ZMod N) :
    discreteTorusHeatKernel d N α t (i + z) (j + z) = discreteTorusHeatKernel d N α t i j :=
  PaperLib.Probability.discreteTorusHeatKernel_add_right d N (4 * α) ((N : ℝ) ^ 2 * t) i j z

/-- Total mass conservation for the diffusively rescaled `discreteTorusHeatKernel`. -/
theorem sum_discreteTorusHeatKernel_eq_one {d N : ℕ} [NeZero N] {α t : ℝ} (hα : 0 < α)
    (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t i j) = 1 :=
  PaperLib.Probability.sum_discreteTorusHeatKernel_eq_one (show 0 < 4 * α by positivity)
    (mul_nonneg (sq_nonneg _) ht) i

/-- Continuity of `t ↦ discreteTorusHeatKernel d N α t i j` on `[0, ∞)`. -/
theorem continuousOn_discreteTorusHeatKernel_Ici {d N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (i j : Fin d → ZMod N) :
    ContinuousOn (fun t ↦ discreteTorusHeatKernel d N α t i j) (Ici 0) :=
  (PaperLib.Probability.continuousOn_discreteTorusHeatKernel_Ici (show 0 < 4 * α by positivity)
    i j).comp (continuous_const.mul continuous_id).continuousOn fun _ ht ↦
      mul_nonneg (sq_nonneg _) ht

/-- Nearest-neighbor `ℓ¹` gradient bound for the diffusively rescaled `discreteTorusHeatKernel`. -/
theorem sum_abs_discreteTorusHeatKernel_sub_step_le {d N : ℕ} [NeZero N] {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (k : Fin d) (i : Fin d → ZMod N) :
    (∑ j : Fin d → ZMod N, |discreteTorusHeatKernel d N α t (i + Pi.single k 1) j -
        discreteTorusHeatKernel d N α t i j|) ≤ 2 / ((N : ℝ) * Real.sqrt (α * t)) := by
  have h := PaperLib.Probability.sum_abs_discreteTorusHeatKernel_diffusive_sub_step_le
    (d := d) (N := N) (show 0 < 4 * α by positivity) ht k i
  have hsq : Real.sqrt (4 * α * t) = 2 * Real.sqrt (α * t) := by
    rw [show 4 * α * t = (2 : ℝ) ^ 2 * (α * t) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num)]
  refine h.trans_eq ?_
  rw [hsq]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrt : Real.sqrt (α * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hα ht)).ne'
  field_simp [hN, hrt]; norm_num

/-- **Duhamel representation** for the discrete Schelling PDE solution `schellingDiscreteSol`:
$$
  u^N(t, i) = \sum_{j \in (\mathbb{Z}/N\mathbb{Z})^d} p_N(t, i, j) u_0(j) +
    \int_0^t \sum_{j \in (\mathbb{Z}/N\mathbb{Z})^d} p_N(t - s, i, j)
      \bigl(\beta(1 - 2 u^N(s, j)) + G(j, u^N(s))\bigr)\,\mathrm{d}s.
$$ -/
theorem schellingDiscreteSol_eq_duhamel [NeZero N] {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty)
    (T : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d → ZMod N) :
    schellingDiscreteSol V T α β u₀ t i =
      (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t i j * u₀ j) +
        ∫ s in (0 : ℝ)..t, ∑ j : Fin d → ZMod N,
          discreteTorusHeatKernel d N α (t - s) i j *
            (β * (1 - 2 * schellingDiscreteSol V T α β u₀ s j) +
              schellingDrift V T j (schellingDiscreteSol V T α β u₀ s)) := by
  let u := schellingDiscreteSol V T α β u₀
  let F : ℝ → (Fin d → ZMod N) → ℝ := fun s j ↦
    β * (1 - 2 * u s j) + schellingDrift V T j (u s)
  have hu_cont : ∀ j, ContinuousOn (fun s ↦ u s j) (Icc 0 t) := fun j ↦
    ((continuous_apply j).comp (continuous_schellingDiscreteSol hV T α β u₀)).continuousOn
  have hF_cont : ∀ j, ContinuousOn (fun s ↦ F s j) (Icc 0 t) := by
    intro j
    have h1 : Continuous (fun s ↦ β * (1 - 2 * u s j)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul
        ((continuous_apply j).comp (continuous_schellingDiscreteSol hV T α β u₀))))
    have h2 : Continuous (fun s ↦ schellingDrift V T j (u s)) := by
      have hG := (lipschitzWith_schellingDrift hV T).continuous
      exact (continuous_apply j).comp (hG.comp (continuous_schellingDiscreteSol hV T α β u₀))
    exact (h1.add h2).continuousOn
  have hode : ∀ s ∈ Ioo 0 t, ∀ j,
      HasDerivAt (fun r ↦ u r j) (2 * α * (N : ℝ) ^ 2 * discreteTorusLaplacian (u s) j + F s j) s :=
    fun s _ j ↦ (hasDerivAt_schellingDiscreteSol hV T α β u₀ s j).congr_deriv (by
      rw [discretePDERhs_def]; dsimp only [F]; ring)
  simpa [u, F, discreteTorusHeatKernel, show 2 * (2 * α) = 4 * α by ring] using
    PaperLib.Probability.discreteTorus_duhamel_diffusive (show 0 < 2 * α by positivity)
      hu_cont hF_cont hode ⟨ht, le_rfl⟩ i

/-- **Damped Duhamel representation** for the centered discrete solution
$v^N(t, i) = 2 u^N(t, i) - 1$:
$$
  v^N(t, i) = e^{-(2\beta + 1)t} \sum_j p_N(t, i, j) v_0(j) +
    \int_0^t e^{-(2\beta + 1)(t - s)} \sum_j p_N(t - s, i, j) H(j, v^N(s))\,\mathrm{d}s.
$$ -/
theorem schellingCenteredDiscreteSol_eq_damped_duhamel [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) (u₀ : (Fin d → ZMod N) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d → ZMod N) :
    schellingCenteredDiscreteSol V T α β u₀ t i =
      Real.exp (-(2 * β + 1) * t) *
          (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t i j * (2 * u₀ j - 1)) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(2 * β + 1) * (t - s)) *
          ∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α (t - s) i j *
            schellingCenteredDrift V T j (schellingCenteredDiscreteSol V T α β u₀ s) := by
  let v := schellingCenteredDiscreteSol V T α β u₀
  let F : ℝ → (Fin d → ZMod N) → ℝ := fun s j ↦ schellingCenteredDrift V T j (v s)
  have hv_cont : ∀ j, ContinuousOn (fun s ↦ v s j) (Icc 0 t) := fun j ↦
    (continuous_schellingCenteredDiscreteSol hV T α β u₀ j).continuousOn
  have hF_cont : ∀ j, ContinuousOn (fun s ↦ F s j) (Icc 0 t) := by
    intro j
    have hv_full : Continuous v := continuous_pi fun k ↦
      continuous_schellingCenteredDiscreteSol hV T α β u₀ k
    have hshift : Continuous (fun w : (Fin d → ZMod N) → ℝ ↦ fun k ↦ (w k + 1) / 2) :=
      continuous_pi fun k ↦ ((continuous_apply k).add continuous_const).div_const 2
    have hH : Continuous (fun w : (Fin d → ZMod N) → ℝ ↦ schellingCenteredDrift V T j w) := by
      have hG : Continuous (fun w : (Fin d → ZMod N) → ℝ ↦
          schellingDrift V T j (fun k ↦ (w k + 1) / 2)) :=
        (continuous_apply j).comp ((lipschitzWith_schellingDrift hV T).continuous.comp hshift)
      exact (continuous_const.mul hG).add (continuous_apply j)
    exact (hH.comp hv_full).continuousOn
  have hode : ∀ s ∈ Ioo 0 t, ∀ j,
      HasDerivAt (fun r ↦ v r j)
        (2 * α * (N : ℝ) ^ 2 * discreteTorusLaplacian (v s) j - (2 * β + 1) * v s j + F s j) s :=
    fun s _ j ↦ hasDerivAt_schellingCenteredDiscreteSol hV T α β u₀ s j
  have h := PaperLib.Probability.discreteTorus_damped_duhamel_diffusive
    (show 0 < 2 * α by positivity) (2 * β + 1) hv_cont hF_cont hode ⟨ht, le_rfl⟩ i
  simpa [v, F, schellingCenteredDiscreteSol_zero, discreteTorusHeatKernel,
    show 2 * (2 * α) = 4 * α by ring] using h

private lemma abs_sum_discreteTorusHeatKernel_sub_step_mul_le {d N : ℕ} [NeZero N]
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (k : Fin d) (i : Fin d → ZMod N)
    {g : (Fin d → ZMod N) → ℝ} {M : ℝ} (hg : ∀ j, |g j| ≤ M) :
    |(∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α s (i + Pi.single k 1) j * g j) -
        (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α s i j * g j)| ≤
      2 * M / ((N : ℝ) * Real.sqrt (α * s)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg 0)
  rw [← Finset.sum_sub_distrib]
  calc |∑ j : Fin d → ZMod N,
        (discreteTorusHeatKernel d N α s (i + Pi.single k 1) j * g j -
          discreteTorusHeatKernel d N α s i j * g j)|
      ≤ ∑ j : Fin d → ZMod N,
          |(discreteTorusHeatKernel d N α s (i + Pi.single k 1) j -
            discreteTorusHeatKernel d N α s i j) * g j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ by rw [← sub_mul])
    _ ≤ ∑ j : Fin d → ZMod N,
          |discreteTorusHeatKernel d N α s (i + Pi.single k 1) j -
            discreteTorusHeatKernel d N α s i j| * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
    _ = (∑ j : Fin d → ZMod N, |discreteTorusHeatKernel d N α s (i + Pi.single k 1) j -
          discreteTorusHeatKernel d N α s i j|) * M := by rw [← Finset.sum_mul]
    _ ≤ (2 / ((N : ℝ) * Real.sqrt (α * s))) * M :=
        mul_le_mul_of_nonneg_right (sum_abs_discreteTorusHeatKernel_sub_step_le hα hs k i) hM
    _ = 2 * M / ((N : ℝ) * Real.sqrt (α * s)) := by ring

/-- **Discrete supremum gradient bound**: for `[NeZero N]`, `0 < α`, `0 ≤ β`, nonempty `V`,
`∀ i, u₀ i ∈ [0, 1]`, and `t ≥ 0`, the discrete supremum gradient of `schellingDiscreteSol`
satisfies
$$
  \|\nabla u^N(t)\|_\infty \le \|\nabla u_0\|_\infty + \frac{4(\beta + 1)\sqrt{t}}{N\sqrt{\alpha}}.
$$ -/
theorem discreteGradSup_schellingDiscreteSol_le [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    discreteGradSup (schellingDiscreteSol V T α β u₀ t) ≤
      discreteGradSup u₀ + 4 * (β + 1) * Real.sqrt t / ((N : ℝ) * Real.sqrt α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hC_nn : 0 ≤ discreteGradSup u₀ + 4 * (β + 1) * Real.sqrt t / ((N : ℝ) * Real.sqrt α) := by
    have h1 := discreteGradSup_nonneg u₀
    positivity
  rw [discreteGradSup_le_iff hC_nn]
  intro i k
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [schellingDiscreteSol_zero, abs_sub_le_discreteGradSup u₀ i k]
  let u := schellingDiscreteSol V T α β u₀
  let F : ℝ → (Fin d → ZMod N) → ℝ := fun s j ↦
    β * (1 - 2 * u s j) + schellingDrift V T j (u s)
  have hF_bd : ∀ s ∈ Icc 0 t, ∀ j, |F s j| ≤ β + 1 := fun s hs j ↦ by
    have hu_mem : u s j ∈ Set.Icc 0 1 :=
      schellingDiscreteSol_mem_Icc_zero_one hV T hα.le hβ hu₀ hs.1 j
    have hβ_term : |β * (1 - 2 * u s j)| ≤ β := by
      rw [abs_mul, abs_of_nonneg hβ]
      have h12 : |1 - 2 * u s j| ≤ 1 := abs_le.mpr ⟨by linarith [hu_mem.2], by linarith [hu_mem.1]⟩
      exact mul_le_of_le_one_right hβ h12
    have hG_term : |schellingDrift V T j (u s)| ≤ 1 := by
      rw [schellingDrift_eq_of_mem_Icc V T j hu_mem]
      set cp := cPlusProfile V T j (u s)
      set cm := cMinusProfile V T j (u s)
      have hcp0 : 0 ≤ cp := cPlusProfile_nonneg _ _ _ _
      have hcm0 : 0 ≤ cm := cMinusProfile_nonneg _ _ _ _
      have hsum : cp + cm ≤ 1 := cPlusProfile_add_cMinusProfile_le_one hV _ _ _
      rw [abs_le]; constructor <;> nlinarith [hu_mem.1, hu_mem.2]
    exact (abs_add_le _ _).trans (add_le_add hβ_term hG_term)
  have hduh1 := schellingDiscreteSol_eq_duhamel hV T hα β u₀ ht (i + Pi.single k 1)
  have hduh0 := schellingDiscreteSol_eq_duhamel hV T hα β u₀ ht i
  -- Part 1: initial datum contribution via shift invariance + integration by parts on ZMod N
  have hinit_diff :
      |(∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) -
        (∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t i j * u₀ j)| ≤
        discreteGradSup u₀ := by
    have hshift : (∑ j : Fin d → ZMod N,
          discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) =
        ∑ j : Fin d → ZMod N,
          discreteTorusHeatKernel d N α t i j * u₀ (j + Pi.single k 1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (Pi.single k (1 : ZMod N)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change discreteTorusHeatKernel d N α t (i + Pi.single k 1) (j + Pi.single k 1) *
          u₀ (j + Pi.single k 1) =
        discreteTorusHeatKernel d N α t i j * u₀ (j + Pi.single k 1)
      rw [← discreteTorusHeatKernel_add_right d N α t i j (Pi.single k 1)]
    rw [hshift, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin d → ZMod N,
          (discreteTorusHeatKernel d N α t i j * u₀ (j + Pi.single k 1) -
            discreteTorusHeatKernel d N α t i j * u₀ j)|
        ≤ ∑ j : Fin d → ZMod N,
            discreteTorusHeatKernel d N α t i j * |u₀ (j + Pi.single k 1) - u₀ j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, abs_mul,
            abs_of_nonneg (discreteTorusHeatKernel_nonneg d N α t i j)]
      _ ≤ ∑ j : Fin d → ZMod N, discreteTorusHeatKernel d N α t i j * discreteGradSup u₀ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (abs_sub_le_discreteGradSup u₀ j k)
              (discreteTorusHeatKernel_nonneg d N α t i j)
      _ = discreteGradSup u₀ := by
          rw [← Finset.sum_mul, sum_discreteTorusHeatKernel_eq_one hα ht i, one_mul]
  -- Part 2: Duhamel integral contribution
  have hu_cont : Continuous (schellingDiscreteSol V T α β u₀) :=
    continuous_schellingDiscreteSol hV T α β u₀
  have hF_cont (j : Fin d → ZMod N) : Continuous (fun s ↦ F s j) := by
    have h1 : Continuous (fun s ↦ β * (1 - 2 * u s j)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul
        ((continuous_apply j).comp hu_cont)))
    have h2 : Continuous (fun s ↦ schellingDrift V T j (u s)) :=
      (continuous_apply j).comp ((lipschitzWith_schellingDrift hV T).continuous.comp hu_cont)
    exact h1.add h2
  have hker_cont (z : Fin d → ZMod N) (j : Fin d → ZMod N) :
      ContinuousOn (fun s ↦ discreteTorusHeatKernel d N α (t - s) z j * F s j) (Icc 0 t) :=
    ((continuousOn_discreteTorusHeatKernel_Ici hα z j).comp
      (continuous_const.sub continuous_id).continuousOn fun _ hs ↦ by
        exact sub_nonneg.mpr hs.2).mul
      (hF_cont j).continuousOn
  have hI1 : IntervalIntegrable (fun s ↦ ∑ j : Fin d → ZMod N,
      discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) volume 0 t :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦
      hker_cont (i + Pi.single k 1) j).intervalIntegrable_of_Icc ht
  have hI0 : IntervalIntegrable (fun s ↦ ∑ j : Fin d → ZMod N,
      discreteTorusHeatKernel d N α (t - s) i j * F s j) volume 0 t :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦ hker_cont i j).intervalIntegrable_of_Icc ht
  have hint_diff :
      |(∫ s in (0 : ℝ)..t, ∑ j : Fin d → ZMod N,
          discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
        (∫ s in (0 : ℝ)..t, ∑ j : Fin d → ZMod N,
          discreteTorusHeatKernel d N α (t - s) i j * F s j)| ≤
        4 * (β + 1) * Real.sqrt t / ((N : ℝ) * Real.sqrt α) := by
    rw [← intervalIntegral.integral_sub hI1 hI0]
    let C : ℝ := 2 * (β + 1) / ((N : ℝ) * Real.sqrt α)
    have hC_nn : 0 ≤ C := by positivity
    have hinv_sqrt_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
      have h1 : IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (h1.comp_sub_left t).symm
    have hdom_int : IntervalIntegrable (fun s : ℝ ↦ C * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t :=
      hinv_sqrt_int.const_mul C
    have hpt_bound : ∀ s ∈ Ico 0 t,
        |(∑ j : Fin d → ZMod N,
            discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
          (∑ j : Fin d → ZMod N,
            discreteTorusHeatKernel d N α (t - s) i j * F s j)| ≤
          C * (t - s) ^ (-(1 / 2 : ℝ)) := fun s hs ↦ by
      have hts_pos : 0 < t - s := sub_pos.mpr hs.2
      have h1 := abs_sum_discreteTorusHeatKernel_sub_step_mul_le hα hts_pos k i
        (hF_bd s ⟨hs.1, hs.2.le⟩)
      refine h1.trans_eq ?_
      rw [Real.sqrt_mul hα.le, Real.sqrt_eq_rpow (t - s), Real.rpow_neg hts_pos.le]
      dsimp only [C]; field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hα).ne',
        (Real.rpow_pos_of_pos hts_pos (1 / 2 : ℝ)).ne']
    have hmono : |∫ s in (0 : ℝ)..t,
          ((∑ j : Fin d → ZMod N,
              discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
            (∑ j : Fin d → ZMod N,
              discreteTorusHeatKernel d N α (t - s) i j * F s j))| ≤
        ∫ s in (0 : ℝ)..t, C * (t - s) ^ (-(1 / 2 : ℝ)) := by
      have habs_le : ‖∫ s in (0 : ℝ)..t,
            ((∑ j : Fin d → ZMod N,
                discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
              (∑ j : Fin d → ZMod N,
                discreteTorusHeatKernel d N α (t - s) i j * F s j))‖ ≤
          ∫ s in (0 : ℝ)..t, C * (t - s) ^ (-(1 / 2 : ℝ)) := by
        refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht (fun _ _ ↦ norm_nonneg _))]
        refine intervalIntegral.integral_mono_ae_restrict ht (hI1.sub hI0).norm hdom_int ?_
        have hIco : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Ico 0 t := by
          rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
          exact ae_restrict_mem measurableSet_Ico
        filter_upwards [hIco] with s hs
        rw [Real.norm_eq_abs]; exact hpt_bound s hs
      rwa [Real.norm_eq_abs] at habs_le
    refine hmono.trans_eq ?_
    have hint_rpow : ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt t := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)))
        (a := (0 : ℝ)) (b := t) t
      rw [sub_zero, sub_self, integral_rpow (Or.inl (by norm_num))] at hsub
      rw [hsub, Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
      ring
    rw [intervalIntegral.integral_const_mul, hint_rpow]
    dsimp only [C]; ring
  change |schellingDiscreteSol V T α β u₀ t (i + Pi.single k 1) -
    schellingDiscreteSol V T α β u₀ t i| ≤ _
  rw [hduh1, hduh0]
  have hrew :
      ((∑ j, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) +
        ∫ s in (0 : ℝ)..t, ∑ j,
          discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
      ((∑ j, discreteTorusHeatKernel d N α t i j * u₀ j) +
        ∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j) =
      ((∑ j, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) -
        ∑ j, discreteTorusHeatKernel d N α t i j * u₀ j) +
      ((∫ s in (0 : ℝ)..t, ∑ j,
          discreteTorusHeatKernel d N α (t - s) (i + Pi.single k 1) j * F s j) -
        ∫ s in (0 : ℝ)..t, ∑ j, discreteTorusHeatKernel d N α (t - s) i j * F s j) := by ring
  change |((∑ j, discreteTorusHeatKernel d N α t (i + Pi.single k 1) j * u₀ j) + _) -
    ((∑ j, discreteTorusHeatKernel d N α t i j * u₀ j) + _)| ≤ _
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add hinit_diff hint_diff)

/-- **Rescaled discrete gradient bound**: if `discreteGradSup u₀ ≤ C₀ / N`, then
`discreteGradSup (u^N(t)) ≤ (C₀ + C * √t) / N` with explicit `C = 4 * (β + 1) / √α`. -/
theorem discreteGradSup_schellingDiscreteSol_le_of_div [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α β C₀ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc 0 1)
    (hgrad₀ : discreteGradSup u₀ ≤ C₀ / (N : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    discreteGradSup (schellingDiscreteSol V T α β u₀ t) ≤
      (C₀ + (4 * (β + 1) / Real.sqrt α) * Real.sqrt t) / (N : ℝ) := by
  refine (discreteGradSup_schellingDiscreteSol_le hV T hα hβ hu₀ ht).trans ?_
  have hrew : discreteGradSup u₀ + 4 * (β + 1) * Real.sqrt t / ((N : ℝ) * Real.sqrt α) =
      discreteGradSup u₀ + ((4 * (β + 1) / Real.sqrt α) * Real.sqrt t) / (N : ℝ) := by ring
  rw [hrew, add_div]
  exact add_le_add hgrad₀ le_rfl

/-- Concrete non-vacuity witness for the discrete gradient bound in `d = 1, N = 4, α = 1, β = 1`,
`T = 1/2`, with `u₀(i) = 1/2` (so `discreteGradSup u₀ = 0`) and `t = 1`. -/
theorem discreteGradSup_schellingDiscreteSol_witness :
    let V : Finset (Fin 1 → ZMod 4) := {fun _ ↦ 1}
    discreteGradSup (schellingDiscreteSol V (1 / 2) 1 1 (fun _ ↦ 1 / 2) 1) ≤ 2 := by
  intro V
  have hV : V.Nonempty := ⟨fun _ ↦ 1, Finset.mem_singleton_self _⟩
  have h := discreteGradSup_schellingDiscreteSol_le hV (1 / 2) zero_lt_one zero_le_one
    (u₀ := fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) zero_le_one
  rw [discreteGradSup_const] at h
  norm_num at h; exact h

end DiscreteDuhamelAndGradient

end Papers.arxiv_2302_09866
