/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Nonexistence of Classical Solutions for Inhomogeneous Matching Conditions (Section 3)

This module formalizes Section 3 of Korzyuk–Rudzko (`arXiv:2303.17483v1`, 2023-03-21):

* `Papers.arxiv_2303_17483.firstMixed_matching_conditions_of_sol` and
  `Papers.arxiv_2303_17483.assertion1_repaired`: the necessary matching conditions at `(0, 0)`
  for the first mixed problem (`B = I`), repairing the printed `a^2 * φ(0)` term in `main.tex` to
  `a^2 * φ''(0)` (and making routine continuity of `F` and `f` at the corner explicit).
* `Papers.arxiv_2303_17483.assertion1_counterexample`: an explicit `C^∞` classical solution
  `u(t, x) = x² + t²` with `a = 1`, `f = 0`, `F = 0` demonstrating that the literal printed
  condition `μ''(0) = ... + a^2 * φ(0)` fails for genuine classical solutions.
* `Papers.arxiv_2303_17483.assertion1_discontinuous_F_counterexample`: an explicit solution
  `u ≡ 0` showing that continuity of `F` at `(0, 0)` within `Q̄` is necessary for the corner
  matching condition.
* `Papers.arxiv_2303_17483.secondMixed_matching_conditions_of_sol` and
  `Papers.arxiv_2303_17483.assertion2`: the matching conditions `μ(0) = φ'(0)` and
  `μ'(0) = ψ'(0)` for the second mixed problem (`B = ∂_x`), derived unconditionally from
  Schwarz–Clairaut symmetry of second derivatives on `closedQuadrant`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 3:
  * Assertion 1 (see `README.md#formalization-notes` for the `+ a^2 φ(0)` vs `+ a^2 φ''(0)` note):
    `firstMixed_matching_conditions_of_sol`, `assertion1_repaired`,
    `assertion1_counterexample`, `assertion1_discontinuous_F_counterexample`.
  * Assertion 2: `secondMixed_matching_conditions_of_sol`, `assertion2`.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter Set Topology
open scoped ContDiff

/-! ### 1. First Mixed Problem (`B = I`) -/

section FirstMixed

/-- Any classical solution `u` of the first mixed problem (`B = I`) with data `(f, F, φ, ψ, μ)`
where `F` and `f` are continuous within `Q̄` and `Q̄ × ℝ` at `(0, 0)` satisfies the three corner
matching conditions at `(0, 0)`, with second spatial derivative term `a^2 * φ''(0)`. -/
theorem firstMixed_matching_conditions_of_sol {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hF : ContinuousWithinAt F closedQuadrant (0, 0))
    (hf : ContinuousWithinAt (fun p : (ℝ × ℝ) × ℝ ↦ f p.1 p.2)
      (closedQuadrant ×ˢ univ) ((0, 0), φ 0))
    (hu : IsClassicalMixedSol a f F φ ψ μ .dirichlet u) :
    μ 0 = φ 0 ∧
      derivWithin μ (Set.Ici 0) 0 = ψ 0 ∧
      derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 =
        (f (0, 0) (φ 0) + f (0, 0) (μ 0)) / 2 + F (0, 0) +
          a ^ 2 * derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 := by
  have hμ0 : μ 0 = φ 0 := by
    rw [← hu.boundary le_rfl, BoundaryOp.apply_dirichlet, hu.initial_val le_rfl]
  have hμ_eq : EqOn μ (fun t ↦ u (t, 0)) (Set.Ici 0) :=
    fun t ht ↦ by simpa using (hu.boundary ht).symm
  have hμ'_eq : EqOn (derivWithin μ (Set.Ici 0)) (fun t ↦ partialT u (t, 0)) (Set.Ici 0) := by
    intro t ht
    dsimp only
    rw [partialT_def]
    exact derivWithin_congr (fun s hs ↦ hμ_eq hs) (hμ_eq ht)
  have hμ'0 : derivWithin μ (Set.Ici 0) 0 = ψ 0 := by
    rw [hμ'_eq (le_rfl : (0 : ℝ) ∈ Set.Ici 0)]
    exact hu.initial_deriv le_rfl
  have hμ''0 : derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 = partialTT u (0, 0) := by
    rw [partialTT_def]
    exact derivWithin_congr (fun s hs ↦ hμ'_eq hs) (hμ'_eq (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
  have hφ_eq : EqOn φ (fun x ↦ u (0, x)) (Set.Ici 0) :=
    fun x hx ↦ (hu.initial_val hx).symm
  have hφ'_eq : EqOn (derivWithin φ (Set.Ici 0)) (fun x ↦ partialX u (0, x)) (Set.Ici 0) := by
    intro x hx
    dsimp only
    rw [partialX_def]
    exact derivWithin_congr (fun y hy ↦ hφ_eq hy) (hφ_eq hx)
  have hφ''0 : derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0 = partialXX u (0, 0) := by
    rw [partialXX_def]
    exact derivWithin_congr (fun y hy ↦ hφ'_eq hy) (hφ'_eq (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
  -- Pass to the limit along the diagonal `t ↦ (t, t)` in `(0, ∞)` to relate `∂_t^2 u(0,0)` and
  -- `∂_x^2 u(0,0)` via the PDE.
  have hdiag_t : Tendsto (fun t : ℝ ↦ (t, t)) (𝓝[>] (0 : ℝ))
      (𝓝[closedQuadrant] ((0 : ℝ), (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_closedQuadrant.mpr ⟨le_of_lt ht, le_of_lt ht⟩
  have hdiag_u : Tendsto (fun t : ℝ ↦ ((t, t), u (t, t))) (𝓝[>] (0 : ℝ))
      (𝓝[closedQuadrant ×ˢ univ] (((0 : ℝ), (0 : ℝ)), φ 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hucont : Tendsto (fun t : ℝ ↦ u (t, t)) (𝓝[>] (0 : ℝ)) (𝓝 (u (0, 0))) :=
        (hu.contDiffOn.continuousOn.continuousWithinAt zero_mem_closedQuadrant).tendsto.comp
          hdiag_t
      rw [hu.initial_val le_rfl] at hucont
      have h0 : Tendsto (fun t : ℝ ↦ (t, t)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
        ((continuous_id.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      exact h0.prodMk_nhds hucont
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨mem_closedQuadrant.mpr ⟨le_of_lt ht, le_of_lt ht⟩, mem_univ _⟩
  have hlim_lhs : Tendsto
      (fun t : ℝ ↦ partialTT u (t, t) - a ^ 2 * partialXX u (t, t) - f (t, t) (u (t, t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (partialTT u (0, 0) - a ^ 2 * partialXX u (0, 0) - f (0, 0) (φ 0))) := by
    have htt : Tendsto (fun t : ℝ ↦ partialTT u (t, t)) (𝓝[>] (0 : ℝ))
        (𝓝 (partialTT u (0, 0))) :=
      ((continuousOn_partialTT hu.contDiffOn).continuousWithinAt
        zero_mem_closedQuadrant).tendsto.comp hdiag_t
    have hxx : Tendsto (fun t : ℝ ↦ partialXX u (t, t)) (𝓝[>] (0 : ℝ))
        (𝓝 (partialXX u (0, 0))) :=
      ((continuousOn_partialXX hu.contDiffOn).continuousWithinAt
        zero_mem_closedQuadrant).tendsto.comp hdiag_t
    have hff : Tendsto (fun t : ℝ ↦ f (t, t) (u (t, t))) (𝓝[>] (0 : ℝ))
        (𝓝 (f (0, 0) (φ 0))) := hf.tendsto.comp hdiag_u
    exact (htt.sub (tendsto_const_nhds.mul hxx)).sub hff
  have hlim_rhs : Tendsto (fun t : ℝ ↦ F (t, t)) (𝓝[>] (0 : ℝ)) (𝓝 (F (0, 0))) :=
    hF.tendsto.comp hdiag_t
  have heq_diag :
      (fun t : ℝ ↦ partialTT u (t, t) - a ^ 2 * partialXX u (t, t) - f (t, t) (u (t, t)))
        =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ F (t, t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hu.pde ht ht
  have hpde0 : partialTT u (0, 0) - a ^ 2 * partialXX u (0, 0) - f (0, 0) (φ 0) = F (0, 0) :=
    tendsto_nhds_unique (hlim_lhs.congr' heq_diag) hlim_rhs
  refine ⟨hμ0, hμ'0, ?_⟩
  rw [hμ''0, hφ''0, hμ0]
  linarith

/-- Necessary matching condition for the first mixed problem (`B = I`): if `F` and `f` are
continuous at `(0, 0)` within `Q̄` and `Q̄ × ℝ` and the corner compatibility conditions with
`+ a^2 * φ''(0)` fail, then the problem has no classical solution on `Q̄`. -/
theorem assertion1_repaired {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ}
    (hF : ContinuousWithinAt F closedQuadrant (0, 0))
    (hf : ContinuousWithinAt (fun p : (ℝ × ℝ) × ℝ ↦ f p.1 p.2)
      (closedQuadrant ×ˢ univ) ((0, 0), φ 0))
    (hfail : ¬ (μ 0 = φ 0 ∧
      derivWithin μ (Set.Ici 0) 0 = ψ 0 ∧
      derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 =
        (f (0, 0) (φ 0) + f (0, 0) (μ 0)) / 2 + F (0, 0) +
          a ^ 2 * derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0)) :
    ¬ ∃ u : ℝ × ℝ → ℝ, IsClassicalMixedSol a f F φ ψ μ .dirichlet u := by
  rintro ⟨_, hu⟩
  exact hfail (firstMixed_matching_conditions_of_sol hF hf hu)

/-- Counterexample showing that replacing `+ a^2 * φ''(0)` with `+ a^2 * φ(0)` in the third
corner matching condition fails: taking `a = 1 > 0`, `f = 0`, `F = 0`, `φ(x) = x²`, `ψ = 0`, and
`μ(t) = t²`, the smooth function `u(t, x) = t² + x²` is a classical solution of the first mixed
problem satisfying the first two matching conditions, yet `μ''(0) = 2 ≠ 0 = ... + a^2 * φ(0)`. -/
theorem assertion1_counterexample :
    let a : ℝ := 1
    let f : ℝ × ℝ → ℝ → ℝ := 0
    let F : ℝ × ℝ → ℝ := 0
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let ψ : ℝ → ℝ := 0
    let μ : ℝ → ℝ := fun t ↦ t ^ 2
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    0 < a ∧
      IsClassicalMixedSol a f F φ ψ μ .dirichlet u ∧
      μ 0 = φ 0 ∧
      derivWithin μ (Set.Ici 0) 0 = ψ 0 ∧
      ¬ (derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 =
        (f (0, 0) (φ 0) + f (0, 0) (μ 0)) / 2 + F (0, 0) + a ^ 2 * φ 0) := by
  intro a f F φ ψ μ u
  have hcont : ContDiff ℝ 2 u := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
    fun_prop
  have hsol : IsClassicalMixedSol a f F φ ψ μ .dirichlet u := by
    rw [isClassicalMixedSol_iff]
    refine ⟨hcont.contDiffOn, ?_, ?_, ?_⟩
    · intro t ht x hx
      have ht0 : 0 ≤ t := le_of_lt ht
      have hx0 : 0 ≤ x := le_of_lt hx
      have hpt : EqOn (fun s ↦ partialT u (s, x)) (fun s ↦ 2 * s) (Set.Ici 0) := by
        intro s hs
        have hds : HasDerivAt (fun r : ℝ ↦ r ^ 2 + x ^ 2) (2 * s) s := by
          simpa using ((hasDerivAt_pow 2 s).add_const (x ^ 2))
        exact partialT_eq_deriv_of_hasDerivAt hs hds
      have hptt : partialTT u (t, x) = 2 := by
        rw [partialTT_def, derivWithin_congr hpt (hpt ht0)]
        have hds : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        exact hds.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht0)
      have hpx : EqOn (fun y ↦ partialX u (t, y)) (fun y ↦ 2 * y) (Set.Ici 0) := by
        intro y hy
        have hdy : HasDerivAt (fun z : ℝ ↦ t ^ 2 + z ^ 2) (2 * y) y := by
          simpa using ((hasDerivAt_pow 2 y).const_add (t ^ 2))
        exact partialX_eq_deriv_of_hasDerivAt hy hdy
      have hpxx : partialXX u (t, x) = 2 := by
        rw [partialXX_def, derivWithin_congr hpx (hpx hx0)]
        have hdy : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        exact hdy.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x hx0)
      rw [hptt, hpxx]
      simp [a, f, F]
    · intro x _
      refine ⟨?_, ?_⟩
      · simp [u, φ]
      · have hdt : HasDerivAt (fun s : ℝ ↦ u (s, x)) (2 * (0 : ℝ)) 0 := by
          change HasDerivAt (fun s : ℝ ↦ s ^ 2 + x ^ 2) (2 * (0 : ℝ)) 0
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (x ^ 2))
        simpa [ψ] using partialT_eq_deriv_of_hasDerivAt le_rfl hdt
    · intro t _
      simp [u, μ]
  have hμ' : EqOn (derivWithin μ (Set.Ici 0)) (fun t ↦ 2 * t) (Set.Ici 0) := by
    intro t ht
    have hdt : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hdt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have hμ'0 : derivWithin μ (Set.Ici 0) 0 = ψ 0 := by
    rw [hμ' (le_rfl : (0 : ℝ) ∈ Set.Ici 0)]
    simp [ψ]
  have hμ'' : derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 = 2 := by
    rw [derivWithin_congr hμ' (hμ' (le_rfl : (0 : ℝ) ∈ Set.Ici 0))]
    have hdt : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact hdt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 le_rfl)
  refine ⟨one_pos, hsol, by simp [φ, μ], hμ'0, ?_⟩
  rw [hμ'']
  simp [a, f, F, φ, μ]

/-- Counterexample showing that corner continuity of `F` in `firstMixed_matching_conditions_of_sol`
is necessary: defining `F(0, 0) = 1` and `F(t, x) = 0` for `(t, x) ≠ (0, 0)` with `f = 0`,
`φ = ψ = μ = 0`, `u ≡ 0` is a classical solution of the first mixed problem on `Q̄`, while the
second-order corner matching equality evaluates `0 = 1`. -/
theorem assertion1_discontinuous_F_counterexample :
    let a : ℝ := 1
    let f : ℝ × ℝ → ℝ → ℝ := 0
    let F : ℝ × ℝ → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let φ : ℝ → ℝ := 0
    let ψ : ℝ → ℝ := 0
    let μ : ℝ → ℝ := 0
    let u : ℝ × ℝ → ℝ := 0
    0 < a ∧
      IsClassicalMixedSol a f F φ ψ μ .dirichlet u ∧
      ¬ (derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 =
        (f (0, 0) (φ 0) + f (0, 0) (μ 0)) / 2 + F (0, 0) +
          a ^ 2 * derivWithin (derivWithin φ (Set.Ici 0)) (Set.Ici 0) 0) := by
  intro a f F φ ψ μ u
  have hsol : IsClassicalMixedSol a f F φ ψ μ .dirichlet u := by
    rw [isClassicalMixedSol_iff]
    refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
    · intro t ht x hx
      have hne : (t, x) ≠ ((0 : ℝ), (0 : ℝ)) := fun h ↦ by
        have := congrArg Prod.fst h
        linarith
      simp [u, f, F, hne]
    · intro x _
      simp [u, φ, ψ]
    · intro t _
      simp [u, μ]
  refine ⟨one_pos, hsol, ?_⟩
  simp [a, f, F, φ, μ]

end FirstMixed

/-! ### 2. Second Mixed Problem (`B = ∂_x`) -/

section SecondMixed

/-- Any classical solution `u` of the second mixed problem (`B = ∂_x`) satisfies the matching
conditions `μ(0) = φ'(0)` and `μ'(0) = ψ'(0)`, regardless of smoothness of `f` and `F`. -/
theorem secondMixed_matching_conditions_of_sol {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsClassicalMixedSol a f F φ ψ μ .neumann u) :
    μ 0 = derivWithin φ (Set.Ici 0) 0 ∧
      derivWithin μ (Set.Ici 0) 0 = derivWithin ψ (Set.Ici 0) 0 := by
  have hφ_eq : EqOn φ (fun x ↦ u (0, x)) (Set.Ici 0) :=
    fun x hx ↦ (hu.initial_val hx).symm
  have hμ0 : μ 0 = derivWithin φ (Set.Ici 0) 0 := by
    rw [← hu.boundary le_rfl, BoundaryOp.apply_neumann, partialX_def]
    exact (derivWithin_congr (fun y hy ↦ hφ_eq hy) (hφ_eq (le_rfl : (0 : ℝ) ∈ Set.Ici 0))).symm
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hμ_eq : EqOn μ (fun t ↦ fderivWithin ℝ u closedQuadrant (t, 0) (0, 1)) (Set.Ici 0) := by
    intro t ht
    rw [← hu.boundary ht, BoundaryOp.apply_neumann]
    exact partialX_eq_fderivWithin (hu.contDiffOn.of_le h12) (mem_closedQuadrant.mpr ⟨ht, le_rfl⟩)
  have hψ_eq : EqOn ψ (fun x ↦ fderivWithin ℝ u closedQuadrant (0, x) (1, 0)) (Set.Ici 0) := by
    intro x hx
    rw [← hu.initial_deriv hx]
    exact partialT_eq_fderivWithin (hu.contDiffOn.of_le h12) (mem_closedQuadrant.mpr ⟨le_rfl, hx⟩)
  have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ u closedQuadrant) closedQuadrant :=
    hu.contDiffOn.fderivWithin uniqueDiffOn_closedQuadrant (by norm_num)
  have hfd2 : HasFDerivWithinAt (fderivWithin ℝ u closedQuadrant)
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant (0, 0))
      closedQuadrant (0, 0) :=
    (hfd1.differentiableOn one_ne_zero (0, 0) zero_mem_closedQuadrant).hasFDerivWithinAt
  have hdμ : HasDerivWithinAt (fun t ↦ fderivWithin ℝ u closedQuadrant (t, 0) (0, 1))
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant (0, 0) (1, 0) (0, 1))
      (Set.Ici 0) 0 := by
    let γ : ℝ → ℝ × ℝ := fun t ↦ (t, (0 : ℝ))
    have hline : HasDerivWithinAt γ (1, 0) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).prodMk
        (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ))
    have hclm : HasFDerivWithinAt (fun p ↦ fderivWithin ℝ u closedQuadrant p (0, 1))
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) ∘L
          fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant ((0 : ℝ), (0 : ℝ)))
        closedQuadrant (γ 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasFDerivWithinAt
        (0, 0) hfd2
    simpa [Function.comp_def, γ] using
      (hclm.comp (0 : ℝ) hline.hasFDerivWithinAt
        (fun t ht ↦ mem_closedQuadrant.mpr ⟨ht, le_rfl⟩)).hasDerivWithinAt
  have hdψ : HasDerivWithinAt (fun x ↦ fderivWithin ℝ u closedQuadrant (0, x) (1, 0))
      (fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant (0, 0) (0, 1) (1, 0))
      (Set.Ici 0) 0 := by
    have hline : HasDerivWithinAt (fun x : ℝ ↦ ((0 : ℝ), x)) (0, 1) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).prodMk
        (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0))
    have hclm : HasFDerivWithinAt (fun p ↦ fderivWithin ℝ u closedQuadrant p (1, 0))
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) ∘L
          fderivWithin ℝ (fderivWithin ℝ u closedQuadrant) closedQuadrant (0, 0))
        closedQuadrant (0, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasFDerivWithinAt
        (0, 0) hfd2
    have hcomp := hclm.comp_hasDerivWithinAt (0 : ℝ) hline
      (fun x hx ↦ mem_closedQuadrant.mpr ⟨le_rfl, hx⟩)
    simpa [Function.comp_def] using hcomp
  have hsymm : IsSymmSndFDerivWithinAt ℝ u closedQuadrant (0, 0) := by
    refine (hu.contDiffOn (0, 0) zero_mem_closedQuadrant).isSymmSndFDerivWithinAt
      (by simp) uniqueDiffOn_closedQuadrant
      (mem_closure_interior_closedQuadrant zero_mem_closedQuadrant) zero_mem_closedQuadrant
  refine ⟨hμ0, ?_⟩
  rw [derivWithin_congr hμ_eq (hμ_eq (le_rfl : (0 : ℝ) ∈ Set.Ici 0)),
    derivWithin_congr hψ_eq (hψ_eq (le_rfl : (0 : ℝ) ∈ Set.Ici 0)),
    hdμ.derivWithin ((uniqueDiffOn_Ici 0) 0 le_rfl),
    hdψ.derivWithin ((uniqueDiffOn_Ici 0) 0 le_rfl)]
  exact hsymm.eq (1, 0) (0, 1)

/-- Necessary matching condition for the second mixed problem (`B = ∂_x`): if `μ(0) = φ'(0)` and
`μ'(0) = ψ'(0)` fail, then the second mixed problem has no classical solution defined on `Q̄`,
regardless of smoothness of `f, φ, ψ, μ, F`. -/
theorem assertion2 {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ : ℝ → ℝ}
    (hfail : ¬ (μ 0 = derivWithin φ (Set.Ici 0) 0 ∧
      derivWithin μ (Set.Ici 0) 0 = derivWithin ψ (Set.Ici 0) 0)) :
    ¬ ∃ u : ℝ × ℝ → ℝ, IsClassicalMixedSol a f F φ ψ μ .neumann u := by
  rintro ⟨_, hu⟩
  exact hfail (secondMixed_matching_conditions_of_sol hu)

end SecondMixed

end Papers.arxiv_2303_17483
