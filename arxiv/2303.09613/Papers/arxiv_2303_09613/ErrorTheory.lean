module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stepwise global error
   control in Euler's method using the DP853 triple and the Taylor remainder term",
   arXiv:2303.09613 (v1), https://arxiv.org/abs/2303.09613v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09613.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor

/-!
# Explicit Runge–Kutta Consistency, Shared-Stage Triples, and Stepwise Error Theory

Formalization of Sections 2.2, 2.2.1, 2.3, and 2.4 of J. S. C. Prentice, "Stepwise global error
control in Euler's method using the DP853 triple and the Taylor remainder term",
`arXiv:2303.09613v1` (2023), built on shared definitions from `Papers.arxiv_2303_09613.Defs`
and verified with standard Lean axioms.

## Main declarations

- **Consistency limits (Section 2.2)**: `explicitStepNonauto_eq_add_mul_rkIncrementNonauto`,
  `rkIncrementNonauto_zero`, `tendsto_rkIncrementNonauto_zero`,
  `contDiffAt_rkIncrementNonauto_pair`, `contDiff_rkIncrementNonauto`,
  `tendsto_deriv_rkIncrementNonauto_zero`, `tendsto_iteratedDeriv_two_rkIncrementNonauto_zero`.
- **Shared-stage embedded triples (Section 2.2.1)**: `EmbeddedRKTriple.sharedStages_zero`,
  `EmbeddedRKTriple.sharedStages_zero_step`,
  `EmbeddedRKTriple.sharedStages_eq_explicitStagesNonauto`,
  `EmbeddedRKTriple.sharedIncrement_weightsLow_eq_rkIncrementNonauto`,
  `EmbeddedRKTriple.sharedIncrement_weightsHigh_eq_rkIncrementNonauto`,
  `EmbeddedRKTriple.sharedIncrement_weightsVeryHigh_eq_rkIncrementNonauto`,
  `EmbeddedRKTriple.sharedIncrement_weightsLow_eq_mrrkDirection`,
  `EmbeddedRKTriple.sharedIncrement_weightsHigh_eq_mrrkDirection`,
  `EmbeddedRKTriple.sharedIncrement_weightsVeryHigh_eq_mrrkDirection`,
  `EmbeddedRKTriple.veryHighStep_eq_explicitStepNonauto`,
  `EmbeddedRKTriple.modifiedLowStep_self_eq_explicitStepNonauto`, autonomous step
  specializations, `EmbeddedRKTriple.sharedIncrement_weightsLow_eq_of_isDP853WeightSparsity`,
  `EmbeddedRKTriple.sharedIncrement_weightsHigh_eq_of_isDP853WeightSparsity`, and
  `EmbeddedRKTriple.highStep_sub_modifiedLowStep_eq`.
- **Local/global error propagation, error density, and hinge control (Sections 2.3–2.4)**:
  `rkLocalError`, `rkGlobalError`, `rkGlobalError_propagation_exact`,
  `rkGlobalError_propagation_taylor`, `modifiedLowStep_globalError_propagation_exact`,
  `modifiedLowStep_globalError_propagation_general`, `modifiedLowStep_globalError_propagation`,
  `abs_propagated_error_lt_of_abs_lt`, `errorPerStepStep`, `errorDensityStep`,
  `errorPerStepStep_satisfies_bound`, `errorDensityStep_satisfies_density`,
  `errorDensityStep_lt_errorPerStepStep`, `errorDensity`, `abs_le_of_errorDensity_le`,
  `globalError_le_epsRho_mul_interval`, `globalError_le_of_epsRho_le_div`,
  `globalError_le_of_localError_pow_succ`, `signed_globalError_le_epsRho_mul_interval`, and
  `hingeScale` / `linearScale` comparison bounds.

## Source correspondence

- `GEC_Euler_Taylor_Lagrange_arXiv.tex` (`arXiv:2303.09613v1`):
  - Section 2.2: `rkIncrementNonauto_zero`,
    `tendsto_rkIncrementNonauto_zero`, `tendsto_deriv_rkIncrementNonauto_zero`,
    `tendsto_iteratedDeriv_two_rkIncrementNonauto_zero`.
  - Section 2.2.1:
    `EmbeddedRKTriple.sharedStages_eq_explicitStagesNonauto`,
    `EmbeddedRKTriple.sharedIncrement_weightsLow_eq_mrrkDirection`,
    `EmbeddedRKTriple.sharedIncrement_weightsHigh_eq_mrrkDirection`,
    `EmbeddedRKTriple.sharedIncrement_weightsVeryHigh_eq_mrrkDirection`,
    `EmbeddedRKTriple.sharedIncrement_weightsLow_eq_of_isDP853WeightSparsity`,
    `EmbeddedRKTriple.sharedIncrement_weightsHigh_eq_of_isDP853WeightSparsity`,
    `EmbeddedRKTriple.highStep_sub_modifiedLowStep_eq`, and autonomous step specializations.
  - Section 2.3: `rkLocalError`, `rkGlobalError`,
    `rkGlobalError_propagation_exact`, `rkGlobalError_propagation_taylor`,
    `modifiedLowStep_globalError_propagation_exact`,
    `modifiedLowStep_globalError_propagation_general`,
    `modifiedLowStep_globalError_propagation`, `abs_propagated_error_lt_of_abs_lt`.
  - Section 2.4: `errorPerStepStep`,
    `errorDensityStep`, `errorPerStepStep_satisfies_bound`, `errorDensityStep_satisfies_density`,
    `errorDensityStep_lt_errorPerStepStep`, `errorDensity`, `abs_le_of_errorDensity_le`,
    `globalError_le_epsRho_mul_interval`, `globalError_le_of_epsRho_le_div`,
    `globalError_le_of_localError_pow_succ`, `signed_globalError_le_epsRho_mul_interval`,
    `one_le_hingeScale`, `abs_le_hingeScale`, `hingeScale_pos`, `one_le_linearScale`,
    `linearScale_pos`, `hingeScale_le_linearScale`, `hingeScale_lt_linearScale_of_ne_zero`,
    `hingeScale_eq_linearScale_iff`, `one_lt_one_div_abs_add_one`, `div_abs_le_of_le_hingeScale`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_09613

open scoped Topology ContDiff

/-! ### Non-Autonomous Explicit Runge–Kutta Increment and Consistency Limits -/

section ConsistencyLimits

/-- An explicit non-autonomous Runge–Kutta step expands as
`\mu + h * rkIncrementNonauto T g h x \mu`. -/
theorem explicitStepNonauto_eq_add_mul_rkIncrementNonauto {s : ℕ} (T : ButcherTableau s)
    (g : ℝ → ℝ → ℝ) (x h μ : ℝ) :
    T.explicitStepNonauto g x h μ = μ + h * rkIncrementNonauto T g h x μ := by
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, smul_eq_mul]
  simp only [smul_eq_mul, rkIncrementNonauto_apply]

/-- At step size `h = 0`, any order-1 Runge–Kutta tableau has increment equal to `g x \mu`. -/
theorem rkIncrementNonauto_zero {s : ℕ} {T : ButcherTableau s} (hOrder : T.IsOrderOne)
    (g : ℝ → ℝ → ℝ) (x μ : ℝ) :
    rkIncrementNonauto T g 0 x μ = g x μ := by
  rw [rkIncrementNonauto_apply]
  have hsum :
      (∑ i : Fin s,
          T.weights i * g (x + 0 * T.nodes i) (T.explicitStagesNonauto g x 0 μ i)) =
        (∑ i : Fin s, T.weights i) * g x μ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ButcherTableau.explicitStagesNonauto_zero_step]
  rw [hsum, ButcherTableau.isOrderOne_iff.mp hOrder, one_mul]

private lemma tendsto_explicitStagesNonauto_zero {s : ℕ} (T : ButcherTableau s)
    {g : ℝ → ℝ → ℝ} {x μ : ℝ} (hg : ContinuousAt (Function.uncurry g) (x, μ)) :
    ∀ i : Fin s, Filter.Tendsto (fun h ↦ T.explicitStagesNonauto g x h μ i) (𝓝 0) (𝓝 μ) := by
  intro i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      Filter.Tendsto (fun h ↦ T.explicitStagesNonauto g x h μ m) (𝓝 0) (𝓝 μ) from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hid0 : Filter.Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := Filter.tendsto_id
    have hsum : Filter.Tendsto (fun h ↦
        ∑ j : Fin s, if j.1 < m.1 then
          T.matrix m j * g (x + h * T.nodes j) (T.explicitStagesNonauto g x h μ j)
        else 0) (𝓝 0)
        (𝓝 (∑ j : Fin s, if j.1 < m.1 then T.matrix m j * g x μ else 0)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      by_cases hj : j.1 < m.1
      · simp only [hj, ↓reduceIte]
        have hx : Filter.Tendsto (fun h : ℝ ↦ x + h * T.nodes j) (𝓝 0) (𝓝 x) := by
          simpa using tendsto_const_nhds.add (hid0.mul_const (T.nodes j))
        have hy := ih j.1 (hm ▸ hj) j rfl
        exact tendsto_const_nhds.mul (hg.tendsto.comp (hx.prodMk_nhds hy))
      · simp [hj]
    have hmul : Filter.Tendsto (fun h : ℝ ↦ μ + h * ∑ j : Fin s, if j.1 < m.1 then
        T.matrix m j * g (x + h * T.nodes j) (T.explicitStagesNonauto g x h μ j) else 0)
        (𝓝 0) (𝓝 (μ + 0 * ∑ j : Fin s,
          if j.1 < m.1 then T.matrix m j * g x μ else 0)) :=
      tendsto_const_nhds.add (hid0.mul hsum)
    simp only [zero_mul, add_zero] at hmul
    refine hmul.congr fun h ↦ ?_
    rw [ButcherTableau.explicitStagesNonauto_apply, smul_eq_mul]
    simp only [smul_eq_mul]

/-- Consistency limit for the Runge–Kutta increment function: if `T` has order at least 1 and
`g` is jointly continuous at `(x, \mu)`, then `rkIncrementNonauto T g h x \mu \to g x \mu` as
`h \to 0`. -/
theorem tendsto_rkIncrementNonauto_zero {s : ℕ} {T : ButcherTableau s} (hOrder : T.IsOrderOne)
    {g : ℝ → ℝ → ℝ} {x μ : ℝ} (hg : ContinuousAt (Function.uncurry g) (x, μ)) :
    Filter.Tendsto (fun h ↦ rkIncrementNonauto T g h x μ) (𝓝 0) (𝓝 (g x μ)) := by
  have hid0 : Filter.Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := Filter.tendsto_id
  have hsum : Filter.Tendsto (fun h ↦ rkIncrementNonauto T g h x μ) (𝓝 0)
      (𝓝 (∑ i : Fin s, T.weights i * g x μ)) := by
    simp_rw [rkIncrementNonauto_apply]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hx : Filter.Tendsto (fun h : ℝ ↦ x + h * T.nodes i) (𝓝 0) (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hid0.mul_const (T.nodes i))
    have hy := tendsto_explicitStagesNonauto_zero T hg i
    exact tendsto_const_nhds.mul (hg.tendsto.comp (hx.prodMk_nhds hy))
  have hval : (∑ i : Fin s, T.weights i * g x μ) = g x μ := by
    rw [← Finset.sum_mul, ButcherTableau.isOrderOne_iff.mp hOrder, one_mul]
  rwa [hval] at hsum

private lemma contDiffAt_uncurry_stage {g : ℝ → ℝ → ℝ} {x μ c : ℝ} {n : ℕ∞ω}
    {st : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ n (Function.uncurry g) (x, μ))
    (hst : ContDiffAt ℝ n st (0, μ)) (hst0 : st (0, μ) = μ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Function.uncurry g (x + p.1 * c, st p)) (0, μ) := by
  have harg1 : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ x + p.1 * c) (0, μ) :=
    contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)
  have hpt : (x + (0 : ℝ) * c, st (0, μ)) = (x, μ) := by simp [hst0]
  have hg' : ContDiffAt ℝ n (Function.uncurry g) (x + (0 : ℝ) * c, st (0, μ)) := hpt ▸ hg
  exact hg'.fun_comp (0, μ) (harg1.prodMk hst)

private lemma contDiffAt_explicitStagesNonauto {s : ℕ} (T : ButcherTableau s)
    {g : ℝ → ℝ → ℝ} {x μ : ℝ} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n (Function.uncurry g) (x, μ)) :
    ∀ i : Fin s, ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ T.explicitStagesNonauto g x p.1 p.2 i) (0, μ) := by
  intro i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ T.explicitStagesNonauto g x p.1 p.2 m) (0, μ) from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hfun : (fun p : ℝ × ℝ ↦ T.explicitStagesNonauto g x p.1 p.2 m) =
        fun p : ℝ × ℝ ↦ p.2 + p.1 * ∑ j : Fin s,
          if j.1 < m.1 then
            T.matrix m j * Function.uncurry g (x + p.1 * T.nodes j,
              T.explicitStagesNonauto g x p.1 p.2 j)
          else 0 := by
      ext p
      rw [ButcherTableau.explicitStagesNonauto_apply, smul_eq_mul]
      rfl
    rw [hfun]
    refine contDiffAt_snd.add (contDiffAt_fst.mul (ContDiffAt.sum fun j _ ↦ ?_))
    by_cases hj : j.1 < m.1
    · simp only [hj, ↓reduceIte]
      exact contDiffAt_const.mul
        (contDiffAt_uncurry_stage hg (ih j.1 (hm ▸ hj) j rfl)
          (ButcherTableau.explicitStagesNonauto_zero_step T g x μ j))
    · simp only [hj, ↓reduceIte]
      exact contDiffAt_const

/-- Joint `C^n` regularity of `(h, m) ↦ rkIncrementNonauto T g h x m` at `(0, μ)` for
`Function.uncurry g` that is `C^n` at `(x, μ)`. -/
theorem contDiffAt_rkIncrementNonauto_pair {s : ℕ} (T : ButcherTableau s)
    {g : ℝ → ℝ → ℝ} {x μ : ℝ} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n (Function.uncurry g) (x, μ)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ rkIncrementNonauto T g p.1 x p.2) (0, μ) := by
  have hfun : (fun p : ℝ × ℝ ↦ rkIncrementNonauto T g p.1 x p.2) =
      fun p : ℝ × ℝ ↦ ∑ i : Fin s, T.weights i *
        Function.uncurry g (x + p.1 * T.nodes i, T.explicitStagesNonauto g x p.1 p.2 i) := by
    ext p
    simp [rkIncrementNonauto_apply, Function.uncurry_apply_pair]
  rw [hfun]
  refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_
  exact contDiffAt_uncurry_stage hg (contDiffAt_explicitStagesNonauto T hg i)
    (ButcherTableau.explicitStagesNonauto_zero_step T g x μ i)

/-- Global `C^n` regularity in the state argument `m ↦ rkIncrementNonauto T g h x m` when
`Function.uncurry g` is globally `C^n`. -/
theorem contDiff_rkIncrementNonauto {s : ℕ} (T : ButcherTableau s)
    {g : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hg : ContDiff ℝ n (Function.uncurry g)) (h x : ℝ) :
    ContDiff ℝ n (fun m ↦ rkIncrementNonauto T g h x m) := by
  have hstage : ∀ i : Fin s, ContDiff ℝ n (fun m ↦ T.explicitStagesNonauto g x h m i) := by
    intro i
    suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
        ContDiff ℝ n (fun y ↦ T.explicitStagesNonauto g x h y m) from
      hrec i.1 i rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm
      have hfun : (fun y ↦ T.explicitStagesNonauto g x h y m) =
          fun y ↦ y + h * ∑ j : Fin s,
            if j.1 < m.1 then
              T.matrix m j * Function.uncurry g (x + h * T.nodes j,
                T.explicitStagesNonauto g x h y j)
            else 0 := by
        ext y
        rw [ButcherTableau.explicitStagesNonauto_apply, smul_eq_mul]
        rfl
      rw [hfun]
      refine contDiff_id.add (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
      by_cases hj : j.1 < m.1
      · simp only [hj, ↓reduceIte]
        exact contDiff_const.mul
          (hg.comp (contDiff_const.prodMk (ih j.1 (hm ▸ hj) j rfl)))
      · simp only [hj, ↓reduceIte]
        exact contDiff_const
  have hfun : (fun m ↦ rkIncrementNonauto T g h x m) =
      fun m ↦ ∑ i : Fin s, T.weights i *
        Function.uncurry g (x + h * T.nodes i, T.explicitStagesNonauto g x h m i) := by
    ext m
    simp [rkIncrementNonauto_apply, Function.uncurry_apply_pair]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hg.comp (contDiff_const.prodMk (hstage i)))

private lemma hasDerivAt_slice_of_differentiableAt {Ψ : ℝ × ℝ → ℝ} {h m : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (h, m)) :
    HasDerivAt (fun y ↦ Ψ (h, y)) (fderiv ℝ Ψ (h, m) (0, 1)) m :=
  hΨ.hasFDerivAt.comp_hasDerivAt m ((hasDerivAt_const m h).prodMk (hasDerivAt_id m))

private lemma tendsto_deriv_slice_zero {Ψ : ℝ × ℝ → ℝ} {μ : ℝ}
    (hΨ : ContDiffAt ℝ 1 Ψ (0, μ)) :
    Filter.Tendsto (fun h ↦ deriv (fun m ↦ Ψ (h, m)) μ) (𝓝 0)
      (𝓝 (deriv (fun m ↦ Ψ (0, m)) μ)) := by
  rcases hΨ.contDiffOn' le_rfl (by simp) with ⟨U, hUo, h0U, hCU⟩
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hCU
  have hdiffU : DifferentiableOn ℝ Ψ U := hCU.differentiableOn one_ne_zero
  have hcontF : ContinuousOn (fderiv ℝ Ψ) U := hCU.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hline0 : ContinuousAt (fun h : ℝ ↦ (h, μ)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hcontSlice : ContinuousAt (fun h ↦ fderiv ℝ Ψ (h, μ) (0, 1)) 0 := by
    have hcontAt : ContinuousAt (fun p : ℝ × ℝ ↦ fderiv ℝ Ψ p (0, 1)) (0, μ) :=
      (hcontF.continuousAt (hUo.mem_nhds h0U)).clm_apply continuousAt_const
    exact Filter.Tendsto.comp hcontAt.tendsto hline0.tendsto
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), deriv (fun m ↦ Ψ (h, m)) μ = fderiv ℝ Ψ (h, μ) (0, 1) := by
    have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), (h, μ) ∈ U := hline0.preimage_mem_nhds (hUo.mem_nhds h0U)
    refine hmem.mono fun h hhU ↦ ?_
    exact (hasDerivAt_slice_of_differentiableAt (hdiffU.differentiableAt (hUo.mem_nhds hhU))).deriv
  have h0eq : deriv (fun m ↦ Ψ (0, m)) μ = fderiv ℝ Ψ (0, μ) (0, 1) :=
    (hasDerivAt_slice_of_differentiableAt (hdiffU.differentiableAt (hUo.mem_nhds h0U))).deriv
  rw [h0eq]
  exact hcontSlice.tendsto.congr' (hev.mono fun _ hh ↦ hh.symm)

private lemma tendsto_iteratedDeriv_two_slice_zero {Ψ : ℝ × ℝ → ℝ} {μ : ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ (0, μ)) :
    Filter.Tendsto (fun h ↦ iteratedDeriv 2 (fun m ↦ Ψ (h, m)) μ) (𝓝 0)
      (𝓝 (iteratedDeriv 2 (fun m ↦ Ψ (0, m)) μ)) := by
  rcases hΨ.contDiffOn' le_rfl (by simp) with ⟨U, hUo, h0U, hCU⟩
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hCU
  have hdiffU : DifferentiableOn ℝ Ψ U := hCU.differentiableOn (by decide)
  let Ψ₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Ψ p (0, 1)
  have hCf : ContDiffOn ℝ 1 (fderiv ℝ Ψ) U := hCU.fderiv_of_isOpen hUo (by norm_num)
  have hCΨ₁ : ContDiffOn ℝ 1 Ψ₁ U :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn hCf
  have hlim1 := tendsto_deriv_slice_zero (hCΨ₁.contDiffAt (hUo.mem_nhds h0U))
  have heq : ∀ h : ℝ, (h, μ) ∈ U →
      iteratedDeriv 2 (fun m ↦ Ψ (h, m)) μ = deriv (fun m ↦ Ψ₁ (h, m)) μ := by
    intro h hhU
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hlineμ : ContinuousAt (fun m : ℝ ↦ (h, m)) μ := continuousAt_const.prodMk continuousAt_id
    have hnh : ∀ᶠ m in 𝓝 μ, (h, m) ∈ U := hlineμ.preimage_mem_nhds (hUo.mem_nhds hhU)
    have hev : deriv (fun m ↦ Ψ (h, m)) =ᶠ[𝓝 μ] fun m ↦ Ψ₁ (h, m) := by
      refine hnh.mono fun m hmU ↦ ?_
      have hmAt := hdiffU.differentiableAt (hUo.mem_nhds hmU)
      exact (hasDerivAt_slice_of_differentiableAt hmAt).deriv
    exact hev.deriv_eq
  have hev0 : ∀ᶠ h in 𝓝 (0 : ℝ),
      iteratedDeriv 2 (fun m ↦ Ψ (h, m)) μ = deriv (fun m ↦ Ψ₁ (h, m)) μ := by
    have hline0 : ContinuousAt (fun h : ℝ ↦ (h, μ)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), (h, μ) ∈ U := hline0.preimage_mem_nhds (hUo.mem_nhds h0U)
    exact hmem.mono fun h hhU ↦ heq h hhU
  rw [heq 0 h0U]
  exact hlim1.congr' (hev0.mono fun _ hh ↦ hh.symm)

/-- Consistency limit for the first state derivative of the Runge–Kutta increment function:
if `T` has order at least 1 and `Function.uncurry g` is `C^1` at `(x, \mu)`, then
`\partial_\mu \Phi(h, x, \mu) \to \partial_\mu g(x, \mu)` as `h \to 0`. -/
theorem tendsto_deriv_rkIncrementNonauto_zero {s : ℕ} {T : ButcherTableau s}
    (hOrder : T.IsOrderOne) {g : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (x, μ)) :
    Filter.Tendsto (fun h ↦ deriv (fun m ↦ rkIncrementNonauto T g h x m) μ) (𝓝 0)
      (𝓝 (deriv (fun m ↦ g x m) μ)) := by
  have hlim := tendsto_deriv_slice_zero (contDiffAt_rkIncrementNonauto_pair T hg)
  have hzero : (fun m ↦ rkIncrementNonauto T g 0 x m) = fun m ↦ g x m :=
    funext fun m ↦ rkIncrementNonauto_zero hOrder g x m
  rwa [hzero] at hlim

/-- Consistency limit for the second state derivative of the Runge–Kutta increment function:
if `T` has order at least 1 and `Function.uncurry g` is `C^2` at `(x, \mu)`, then
`\partial_{\mu\mu} \Phi(h, x, \mu) \to \partial_{\mu\mu} g(x, \mu)` as `h \to 0`. -/
theorem tendsto_iteratedDeriv_two_rkIncrementNonauto_zero {s : ℕ} {T : ButcherTableau s}
    (hOrder : T.IsOrderOne) {g : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, μ)) :
    Filter.Tendsto (fun h ↦ iteratedDeriv 2 (fun m ↦ rkIncrementNonauto T g h x m) μ) (𝓝 0)
      (𝓝 (iteratedDeriv 2 (fun m ↦ g x m) μ)) := by
  have hlim := tendsto_iteratedDeriv_two_slice_zero (contDiffAt_rkIncrementNonauto_pair T hg)
  have hzero : (fun m ↦ rkIncrementNonauto T g 0 x m) = fun m ↦ g x m :=
    funext fun m ↦ rkIncrementNonauto_zero hOrder g x m
  rwa [hzero] at hlim

end ConsistencyLimits

/-! ### Embedded Runge–Kutta Triples and Shared-Stage Identities -/

namespace EmbeddedRKTriple

section SharedSteps

variable {s : ℕ}

/-- Stage `0` of `EmbeddedRKTriple.sharedStages` equals `\mu^V`. -/
@[simp, grind =] lemma sharedStages_zero [NeZero s] (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μV : ℝ) : T.sharedStages g x h μV 0 = μV :=
  T.toVeryHighTableau.explicitStagesNonauto_zero g x h μV

/-- At step size `h = 0`, every stage of `EmbeddedRKTriple.sharedStages` equals `\mu^V`. -/
@[simp, grind =] lemma sharedStages_zero_step (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x μV : ℝ) (i : Fin s) : T.sharedStages g x 0 μV i = μV :=
  T.toVeryHighTableau.explicitStagesNonauto_zero_step g x μV i

/-- `T.sharedStages` coincides with `T.toVeryHighTableau.explicitStagesNonauto`. -/
theorem sharedStages_eq_explicitStagesNonauto (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μV : ℝ) :
    T.sharedStages g x h μV = T.toVeryHighTableau.explicitStagesNonauto g x h μV := rfl

private lemma explicitStagesNonauto_congr_tableau {T₁ T₂ : ButcherTableau s} (g : ℝ → ℝ → ℝ)
    (x h μ : ℝ) (hA : T₁.matrix = T₂.matrix) (hc : T₁.nodes = T₂.nodes) :
    T₁.explicitStagesNonauto g x h μ = T₂.explicitStagesNonauto g x h μ := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      T₁.explicitStagesNonauto g x h μ m = T₂.explicitStagesNonauto g x h μ m from
    hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply,
      smul_eq_mul, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1
    · simp [hj, hA, hc, ih j.1 (hm ▸ hj) j rfl]
    · simp [hj]

/-- `T.sharedIncrement T.weightsLow` equals `rkIncrementNonauto T.toLowTableau`. -/
theorem sharedIncrement_weightsLow_eq_rkIncrementNonauto (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (h x μ : ℝ) :
    T.sharedIncrement T.weightsLow g h x μ = rkIncrementNonauto T.toLowTableau g h x μ := by
  have hst :
      T.toVeryHighTableau.explicitStagesNonauto g x h μ =
        T.toLowTableau.explicitStagesNonauto g x h μ :=
    explicitStagesNonauto_congr_tableau g x h μ rfl rfl
  simp [sharedIncrement_apply, rkIncrementNonauto_apply, sharedStages_eq_explicitStagesNonauto,
    hst]

/-- `T.sharedIncrement T.weightsHigh` equals `rkIncrementNonauto T.toHighTableau`. -/
theorem sharedIncrement_weightsHigh_eq_rkIncrementNonauto (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (h x μ : ℝ) :
    T.sharedIncrement T.weightsHigh g h x μ = rkIncrementNonauto T.toHighTableau g h x μ := by
  have hst :
      T.toVeryHighTableau.explicitStagesNonauto g x h μ =
        T.toHighTableau.explicitStagesNonauto g x h μ :=
    explicitStagesNonauto_congr_tableau g x h μ rfl rfl
  simp [sharedIncrement_apply, rkIncrementNonauto_apply, sharedStages_eq_explicitStagesNonauto,
    hst]

/-- `T.sharedIncrement T.weightsVeryHigh` equals `rkIncrementNonauto T.toVeryHighTableau`. -/
theorem sharedIncrement_weightsVeryHigh_eq_rkIncrementNonauto (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (h x μ : ℝ) :
    T.sharedIncrement T.weightsVeryHigh g h x μ =
      rkIncrementNonauto T.toVeryHighTableau g h x μ := by
  simp [sharedIncrement_apply, rkIncrementNonauto_apply, sharedStages_eq_explicitStagesNonauto]

/-- `T.sharedIncrement T.weightsLow` coincides with component `0` of
`NumericalAnalysis.EmbeddedButcherSet.mrrkDirection` applied to `T.sharedStages`. -/
theorem sharedIncrement_weightsLow_eq_mrrkDirection (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (h x μV : ℝ) :
    T.sharedIncrement T.weightsLow g h x μV =
      T.mrrkDirection g x h (T.sharedStages g x h μV) 0 := by
  rw [sharedIncrement_apply, NumericalAnalysis.EmbeddedButcherSet.mrrkDirection_apply]
  rfl

/-- `T.sharedIncrement T.weightsHigh` coincides with component `1` of
`NumericalAnalysis.EmbeddedButcherSet.mrrkDirection` applied to `T.sharedStages`. -/
theorem sharedIncrement_weightsHigh_eq_mrrkDirection (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (h x μV : ℝ) :
    T.sharedIncrement T.weightsHigh g h x μV =
      T.mrrkDirection g x h (T.sharedStages g x h μV) 1 := by
  rw [sharedIncrement_apply, NumericalAnalysis.EmbeddedButcherSet.mrrkDirection_apply]
  rfl

/-- `T.sharedIncrement T.weightsVeryHigh` coincides with component `2` of
`NumericalAnalysis.EmbeddedButcherSet.mrrkDirection` applied to `T.sharedStages`. -/
theorem sharedIncrement_weightsVeryHigh_eq_mrrkDirection (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (h x μV : ℝ) :
    T.sharedIncrement T.weightsVeryHigh g h x μV =
      T.mrrkDirection g x h (T.sharedStages g x h μV) 2 := by
  rw [sharedIncrement_apply, NumericalAnalysis.EmbeddedButcherSet.mrrkDirection_apply]
  rfl

/-- `T.veryHighStep` coincides with `T.toVeryHighTableau.explicitStepNonauto`. -/
theorem veryHighStep_eq_explicitStepNonauto (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μV : ℝ) :
    T.veryHighStep g x h μV = T.toVeryHighTableau.explicitStepNonauto g x h μV := by
  rw [veryHighStep_apply, sharedIncrement_weightsVeryHigh_eq_rkIncrementNonauto,
    explicitStepNonauto_eq_add_mul_rkIncrementNonauto]

/-- When the stage base state is `\mu^H`, `T.modifiedLowStep` equals
`T.toLowTableau.explicitStepNonauto g x h \mu^H`. -/
theorem modifiedLowStep_self_eq_explicitStepNonauto (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μH : ℝ) :
    T.modifiedLowStep g x h μH μH = T.toLowTableau.explicitStepNonauto g x h μH := by
  rw [modifiedLowStep_apply, sharedIncrement_weightsLow_eq_rkIncrementNonauto,
    explicitStepNonauto_eq_add_mul_rkIncrementNonauto]

/-- For an autonomous vector field `fun _ ↦ f`, `T.sharedStages` reduces to
`T.toVeryHighTableau.explicitStages f h \mu_0`. -/
theorem sharedStages_autonomous_eq (T : EmbeddedRKTriple s) (f : ℝ → ℝ) (x h μ₀ : ℝ) :
    T.sharedStages (fun _ ↦ f) x h μ₀ = T.toVeryHighTableau.explicitStages f h μ₀ := by
  rw [sharedStages_eq_explicitStagesNonauto, ButcherTableau.explicitStagesNonauto_const]

/-- For an autonomous vector field `fun _ ↦ f` with equal base states `\mu_0`,
`T.standardLowStep` equals `T.toLowTableau.explicitStep f h \mu_0`. -/
theorem standardLowStep_autonomous_eq (T : EmbeddedRKTriple s) (f : ℝ → ℝ) (x h μ₀ : ℝ) :
    T.standardLowStep (fun _ ↦ f) x h μ₀ μ₀ = T.toLowTableau.explicitStep f h μ₀ := by
  rw [standardLowStep_apply, sharedIncrement_weightsLow_eq_rkIncrementNonauto,
    ← explicitStepNonauto_eq_add_mul_rkIncrementNonauto, ButcherTableau.explicitStepNonauto_const]

/-- For an autonomous vector field `fun _ ↦ f` with equal base states `\mu_0`,
`T.modifiedLowStep` equals `T.toLowTableau.explicitStep f h \mu_0`. -/
theorem modifiedLowStep_autonomous_eq (T : EmbeddedRKTriple s) (f : ℝ → ℝ) (x h μ₀ : ℝ) :
    T.modifiedLowStep (fun _ ↦ f) x h μ₀ μ₀ = T.toLowTableau.explicitStep f h μ₀ :=
  standardLowStep_autonomous_eq T f x h μ₀

/-- For an autonomous vector field `fun _ ↦ f` with equal base states `\mu_0`,
`T.highStep` equals `T.toHighTableau.explicitStep f h \mu_0`. -/
theorem highStep_autonomous_eq (T : EmbeddedRKTriple s) (f : ℝ → ℝ) (x h μ₀ : ℝ) :
    T.highStep (fun _ ↦ f) x h μ₀ μ₀ = T.toHighTableau.explicitStep f h μ₀ := by
  rw [highStep_apply, sharedIncrement_weightsHigh_eq_rkIncrementNonauto,
    ← explicitStepNonauto_eq_add_mul_rkIncrementNonauto, ButcherTableau.explicitStepNonauto_const]

/-- For an autonomous vector field `fun _ ↦ f`, `T.veryHighStep` equals
`T.toVeryHighTableau.explicitStep f h \mu_0`. -/
theorem veryHighStep_autonomous_eq (T : EmbeddedRKTriple s) (f : ℝ → ℝ) (x h μ₀ : ℝ) :
    T.veryHighStep (fun _ ↦ f) x h μ₀ = T.toVeryHighTableau.explicitStep f h μ₀ := by
  rw [veryHighStep_eq_explicitStepNonauto, ButcherTableau.explicitStepNonauto_const]

/-- Under the 12-stage DP853 weight-sparsity pattern, `T.sharedIncrement T.weightsLow`
reduces to a three-stage sum over `{0, 8, 11}`. -/
theorem sharedIncrement_weightsLow_eq_of_isDP853WeightSparsity
    {T : EmbeddedRKTriple 12} (hSparse : T.IsDP853WeightSparsity)
    (g : ℝ → ℝ → ℝ) (h x μV : ℝ) :
    T.sharedIncrement T.weightsLow g h x μV =
      ∑ q ∈ ({0, 8, 11} : Finset (Fin 12)),
        T.weightsLow q * g (x + h * T.nodes q) (T.sharedStages g x h μV q) := by
  rw [sharedIncrement_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
  have hmem : q.1 ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) := by
    fin_cases q <;> simp at hq ⊢
  rw [(hSparse q).2 hmem, zero_mul]

/-- Under the 12-stage DP853 weight-sparsity pattern, `T.sharedIncrement T.weightsHigh`
drops stages `{1, 2, 3, 4}` and sums over `{0, 5, 6, 7, 8, 9, 10, 11}`. -/
theorem sharedIncrement_weightsHigh_eq_of_isDP853WeightSparsity
    {T : EmbeddedRKTriple 12} (hSparse : T.IsDP853WeightSparsity)
    (g : ℝ → ℝ → ℝ) (h x μV : ℝ) :
    T.sharedIncrement T.weightsHigh g h x μV =
      ∑ q ∈ ({0, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)),
        T.weightsHigh q * g (x + h * T.nodes q) (T.sharedStages g x h μV q) := by
  rw [sharedIncrement_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
  have hmem : q.1 ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    fin_cases q <;> simp at hq ⊢
  rw [((hSparse q).1 hmem).1, zero_mul]

/-- The difference between `T.highStep` and `T.modifiedLowStep` cancels the shared input `\mu^H`
and equals `h` times the difference of the high and low shared increments. -/
theorem highStep_sub_modifiedLowStep_eq (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (x h μH μV : ℝ) :
    T.highStep g x h μH μV - T.modifiedLowStep g x h μH μV =
      h * (T.sharedIncrement T.weightsHigh g h x μV -
        T.sharedIncrement T.weightsLow g h x μV) := by
  rw [highStep_apply, modifiedLowStep_apply]
  ring

end SharedSteps

end EmbeddedRKTriple

/-! ### Local and Global Error Propagation, Error Density, and Hinge Control -/

section ErrorPropagation

/-- Runge–Kutta local truncation error `\delta_{i+1}` on `[x₀, x₁]` for increment function `\Phi`
and exact solution `\mu`. -/
@[expose] def rkLocalError (Φ : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  μ x₁ - (μ x₀ + (x₁ - x₀) * Φ (x₁ - x₀) x₀ (μ x₀))

/-- Definitional unfolding of `rkLocalError`. -/
lemma rkLocalError_def (Φ : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) :
    rkLocalError Φ μ = fun x₀ x₁ ↦ μ x₁ - (μ x₀ + (x₁ - x₀) * Φ (x₁ - x₀) x₀ (μ x₀)) := rfl

/-- Evaluation formula for `rkLocalError`. -/
@[simp, grind =] lemma rkLocalError_apply (Φ : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (x₀ x₁ : ℝ) :
    rkLocalError Φ μ x₀ x₁ = μ x₁ - (μ x₀ + (x₁ - x₀) * Φ (x₁ - x₀) x₀ (μ x₀)) := rfl

/-- Runge–Kutta global error `\Delta_1 = \mu(x_1) - \mu_1` against exact solution `\mu`. -/
@[expose] def rkGlobalError (μ : ℝ → ℝ) (x₁ μ₁ : ℝ) : ℝ := μ x₁ - μ₁

/-- Definitional unfolding of `rkGlobalError`. -/
lemma rkGlobalError_def (μ : ℝ → ℝ) : rkGlobalError μ = fun x₁ μ₁ ↦ μ x₁ - μ₁ := rfl

/-- Evaluation formula for `rkGlobalError`. -/
@[simp, grind =] lemma rkGlobalError_apply (μ : ℝ → ℝ) (x₁ μ₁ : ℝ) :
    rkGlobalError μ x₁ μ₁ = μ x₁ - μ₁ := rfl

/-- Exact one-step global error propagation identity splitting `rkGlobalError` into local error,
input global error `\mu(x_0) - \mu_0`, and increment discrepancy. -/
theorem rkGlobalError_propagation_exact (Φ : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (x₀ x₁ μ₀ : ℝ) :
    rkGlobalError μ x₁ (μ₀ + (x₁ - x₀) * Φ (x₁ - x₀) x₀ μ₀) =
      rkLocalError Φ μ x₀ x₁ + (μ x₀ - μ₀) +
        (x₁ - x₀) * (Φ (x₁ - x₀) x₀ (μ x₀) - Φ (x₁ - x₀) x₀ μ₀) := by
  simp only [rkGlobalError_apply, rkLocalError_apply]
  ring

private lemma taylor_first_order_remainder_bound {ϕ : ℝ → ℝ} {a b M : ℝ}
    (hdiff : DifferentiableAt ℝ ϕ a) (hC2 : ContDiffOn ℝ 2 ϕ (Set.uIcc a b))
    (hM : ∀ ξ ∈ Set.uIcc a b, |deriv (deriv ϕ) ξ| ≤ M) :
    ∃ R : ℝ, |R| ≤ M / 2 * (b - a) ^ 2 ∧ ϕ b - (ϕ a + deriv ϕ a * (b - a)) = R := by
  refine ⟨ϕ b - (ϕ a + deriv ϕ a * (b - a)), ?_, rfl⟩
  by_cases hab : a = b
  · subst hab
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a Set.left_mem_uIcc)
    simp
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hab hC2
    have htw : taylorWithinEval ϕ 1 (Set.uIcc a b) a b = ϕ a + deriv ϕ a * (b - a) := by
      have hd : derivWithin ϕ (Set.uIcc a b) a = deriv ϕ a :=
        hdiff.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc hab) a Set.left_mem_uIcc)
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [iteratedDerivWithin_one, hd, mul_comm]
    rw [htw, iteratedDeriv_succ, iteratedDeriv_one] at hrem
    rw [hrem, Nat.factorial_two, Nat.cast_ofNat]
    calc
      |deriv (deriv ϕ) ξ * (b - a) ^ 2 / 2|
          = |deriv (deriv ϕ) ξ| / 2 * (b - a) ^ 2 := by
            rw [abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
      _ ≤ M / 2 * (b - a) ^ 2 := by
            gcongr
            exact hM ξ (Set.Ioo_subset_Icc_self hξ)

private lemma abs_mul_taylor_rem_le {h r M d : ℝ} (hr : |r| ≤ M / 2 * d ^ 2) :
    |h * r| ≤ |h| * M / 2 * d ^ 2 := by
  calc
    |h * r| = |h| * |r| := abs_mul _ _
    _ ≤ |h| * (M / 2 * d ^ 2) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    _ = |h| * M / 2 * d ^ 2 := by ring

/-- Second-order Taylor propagation of one-step Runge–Kutta global error:
`\Delta_1 = \delta_1 + (1 + h \Phi_\mu(h, x_0, \mu_0)) \Delta_0 + R`, with
`|R| \le |h| M / 2 \cdot \Delta_0^2`. -/
theorem rkGlobalError_propagation_taylor (Φ : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) {x₀ x₁ μ₀ M : ℝ}
    (hdiff : DifferentiableAt ℝ (Φ (x₁ - x₀) x₀) μ₀)
    (hC2 : ContDiffOn ℝ 2 (Φ (x₁ - x₀) x₀) (Set.uIcc μ₀ (μ x₀)))
    (hM : ∀ ξ ∈ Set.uIcc μ₀ (μ x₀), |deriv (deriv (Φ (x₁ - x₀) x₀)) ξ| ≤ M) :
    ∃ R : ℝ, |R| ≤ |x₁ - x₀| * M / 2 * (μ x₀ - μ₀) ^ 2 ∧
      rkGlobalError μ x₁ (μ₀ + (x₁ - x₀) * Φ (x₁ - x₀) x₀ μ₀) =
        rkLocalError Φ μ x₀ x₁ +
          (1 + (x₁ - x₀) * deriv (Φ (x₁ - x₀) x₀) μ₀) * (μ x₀ - μ₀) + R := by
  obtain ⟨r, hr_le, hr_eq⟩ := taylor_first_order_remainder_bound hdiff hC2 hM
  refine ⟨(x₁ - x₀) * r, abs_mul_taylor_rem_le hr_le, ?_⟩
  rw [rkGlobalError_propagation_exact, ← hr_eq]
  ring

/-- Exact global error propagation identity for `EmbeddedRKTriple.modifiedLowStep`, splitting
the error into the lower-order local error, the higher-order input error `\mu(x_0) - \mu_0^H`,
and the shared-stage increment discrepancy. -/
theorem modifiedLowStep_globalError_propagation_exact {s : ℕ} (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (x₀ x₁ μH μV : ℝ) :
    let Φ := fun τ x m ↦ T.sharedIncrement T.weightsLow g τ x m
    rkGlobalError μ x₁ (T.modifiedLowStep g x₀ (x₁ - x₀) μH μV) =
      rkLocalError Φ μ x₀ x₁ + (μ x₀ - μH) +
        (x₁ - x₀) * (Φ (x₁ - x₀) x₀ (μ x₀) - Φ (x₁ - x₀) x₀ μV) := by
  simp only [EmbeddedRKTriple.modifiedLowStep_apply, rkGlobalError_apply, rkLocalError_apply]
  ring

/-- General Taylor global error propagation for `EmbeddedRKTriple.modifiedLowStep` with distinct
higher-order step base `\mu^H` and stage base `\mu^V`. -/
theorem modifiedLowStep_globalError_propagation_general {s : ℕ} (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) {x₀ x₁ μH μV M : ℝ}
    (hdiff : DifferentiableAt ℝ (T.sharedIncrement T.weightsLow g (x₁ - x₀) x₀) μV)
    (hC2 : ContDiffOn ℝ 2 (T.sharedIncrement T.weightsLow g (x₁ - x₀) x₀) (Set.uIcc μV (μ x₀)))
    (hM : ∀ ξ ∈ Set.uIcc μV (μ x₀),
      |deriv (deriv (T.sharedIncrement T.weightsLow g (x₁ - x₀) x₀)) ξ| ≤ M) :
    let Φ := fun τ x m ↦ T.sharedIncrement T.weightsLow g τ x m
    ∃ R : ℝ, |R| ≤ |x₁ - x₀| * M / 2 * (μ x₀ - μV) ^ 2 ∧
      rkGlobalError μ x₁ (T.modifiedLowStep g x₀ (x₁ - x₀) μH μV) =
        rkLocalError Φ μ x₀ x₁ + (μ x₀ - μH) +
          (x₁ - x₀) * deriv (Φ (x₁ - x₀) x₀) μV * (μ x₀ - μV) + R := by
  obtain ⟨r, hr_le, hr_eq⟩ := taylor_first_order_remainder_bound hdiff hC2 hM
  refine ⟨(x₁ - x₀) * r, abs_mul_taylor_rem_le hr_le, ?_⟩
  rw [modifiedLowStep_globalError_propagation_exact, ← hr_eq]
  ring

/-- Taylor global error propagation for `EmbeddedRKTriple.modifiedLowStep` seeded at `\mu^H`:
the propagated global error multiplies `\Delta_0^H = \mu(x_0) - \mu_0^H` instead of `\Delta_0^L`.
-/
theorem modifiedLowStep_globalError_propagation {s : ℕ} (T : EmbeddedRKTriple s)
    (g : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) {x₀ x₁ μH M : ℝ}
    (hdiff : DifferentiableAt ℝ (T.sharedIncrement T.weightsLow g (x₁ - x₀) x₀) μH)
    (hC2 : ContDiffOn ℝ 2 (T.sharedIncrement T.weightsLow g (x₁ - x₀) x₀) (Set.uIcc μH (μ x₀)))
    (hM : ∀ ξ ∈ Set.uIcc μH (μ x₀),
      |deriv (deriv (T.sharedIncrement T.weightsLow g (x₁ - x₀) x₀)) ξ| ≤ M) :
    let Φ := fun τ x m ↦ T.sharedIncrement T.weightsLow g τ x m
    ∃ R : ℝ, |R| ≤ |x₁ - x₀| * M / 2 * (μ x₀ - μH) ^ 2 ∧
      rkGlobalError μ x₁ (T.modifiedLowStep g x₀ (x₁ - x₀) μH μH) =
        rkLocalError Φ μ x₀ x₁ +
          (1 + (x₁ - x₀) * deriv (Φ (x₁ - x₀) x₀) μH) * (μ x₀ - μH) + R := by
  simpa only [EmbeddedRKTriple.modifiedLowStep_apply] using
    rkGlobalError_propagation_taylor (fun τ x m ↦ T.sharedIncrement T.weightsLow g τ x m)
      μ hdiff hC2 hM

/-- Input-error reduction comparison (Section 2.3): when `|\Delta^H| < |\Delta^L|` and
`1 + h * \Phi_\mu \ne 0`, seeding the lower-order step with `\mu^H` strictly reduces
the magnitude of the propagated global error term `|(1 + h * \Phi_\mu) * \Delta|`. -/
theorem abs_propagated_error_lt_of_abs_lt {ΔH ΔL h φMu : ℝ} (hΔ : |ΔH| < |ΔL|)
    (hfac : 1 + h * φMu ≠ 0) :
    |(1 + h * φMu) * ΔH| < |(1 + h * φMu) * ΔL| := by
  rw [abs_mul, abs_mul]
  exact mul_lt_mul_of_pos_left hΔ (abs_pos.mpr hfac)

private lemma abs_mul_stepsize_pow_le {eta eps L : ℝ} {k : ℕ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (heps : 0 ≤ eps) (hL : L ≠ 0) (hk : k ≠ 0) :
    |L| * (eta * (eps / |L|) ^ ((1 : ℝ) / k)) ^ k ≤ eps := by
  have hL_pos : 0 < |L| := abs_pos.mpr hL
  have hbase_nn : 0 ≤ eps / |L| := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [mul_pow, ← Real.rpow_natCast ((eps / |L|) ^ ((1 : ℝ) / k)) k,
    ← Real.rpow_mul hbase_nn, one_div_mul_cancel hk_ne, Real.rpow_one]
  have hid : |L| * (eta ^ k * (eps / |L|)) = eta ^ k * eps := by field_simp [hL_pos.ne']
  rw [hid]
  exact mul_le_of_le_one_left heps (pow_le_one₀ heta0.le heta1)

/-- Stepsize for controlling local error per step:
`h = \eta (\varepsilon_\delta / |L|) ^ (1 / (p + 1))`. -/
@[expose] noncomputable def errorPerStepStep (eta epsDelta L : ℝ) (p : ℕ) : ℝ :=
  eta * (epsDelta / |L|) ^ ((1 : ℝ) / (p + 1))

/-- Definitional unfolding of `errorPerStepStep`. -/
lemma errorPerStepStep_def (eta epsDelta L : ℝ) (p : ℕ) :
    errorPerStepStep eta epsDelta L p = eta * (epsDelta / |L|) ^ ((1 : ℝ) / (p + 1)) := rfl

/-- Evaluation formula for `errorPerStepStep`. -/
@[simp, grind =] lemma errorPerStepStep_apply (eta epsDelta L : ℝ) (p : ℕ) :
    errorPerStepStep eta epsDelta L p = eta * (epsDelta / |L|) ^ ((1 : ℝ) / (p + 1)) := rfl

/-- The error-per-step stepsize satisfies `|L| * h ^ (p + 1) \le \varepsilon_\delta` for
`0 < \eta \le 1`, `0 \le \varepsilon_\delta`, and `L \ne 0`. -/
theorem errorPerStepStep_satisfies_bound {eta epsDelta L : ℝ} {p : ℕ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (heps : 0 ≤ epsDelta) (hL : L ≠ 0) :
    |L| * (errorPerStepStep eta epsDelta L p) ^ (p + 1) ≤ epsDelta := by
  rw [errorPerStepStep_apply]
  convert abs_mul_stepsize_pow_le heta0 heta1 heps hL (Nat.succ_ne_zero p)
  push_cast
  rfl

/-- Stepsize for controlling local error density (local error per unit step):
`h = \eta (\varepsilon_\rho / |L|) ^ (1 / p)`. -/
@[expose] noncomputable def errorDensityStep (eta epsRho L : ℝ) (p : ℕ) : ℝ :=
  eta * (epsRho / |L|) ^ ((1 : ℝ) / p)

/-- Definitional unfolding of `errorDensityStep`. -/
lemma errorDensityStep_def (eta epsRho L : ℝ) (p : ℕ) :
    errorDensityStep eta epsRho L p = eta * (epsRho / |L|) ^ ((1 : ℝ) / p) := rfl

/-- Evaluation formula for `errorDensityStep`. -/
@[simp, grind =] lemma errorDensityStep_apply (eta epsRho L : ℝ) (p : ℕ) :
    errorDensityStep eta epsRho L p = eta * (epsRho / |L|) ^ ((1 : ℝ) / p) := rfl

/-- The error-density stepsize satisfies `|L| * h ^ p \le \varepsilon_\rho` for
`0 < \eta \le 1`, `0 \le \varepsilon_\rho`, `L \ne 0`, and `1 \le p`. -/
theorem errorDensityStep_satisfies_density {eta epsRho L : ℝ} {p : ℕ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (heps : 0 ≤ epsRho) (hL : L ≠ 0) (hp : 1 ≤ p) :
    |L| * (errorDensityStep eta epsRho L p) ^ p ≤ epsRho :=
  abs_mul_stepsize_pow_le heta0 heta1 heps hL (by omega)

/-- For the same tolerance ratio `\varepsilon / |L| \in (0, 1)`, error-density control selects a
strictly smaller stepsize than error-per-step control (`1 / p > 1 / (p + 1)`). -/
theorem errorDensityStep_lt_errorPerStepStep {eta eps L : ℝ} {p : ℕ}
    (heta : 0 < eta) (heps : 0 < eps) (hL : L ≠ 0) (hlt : eps / |L| < 1) (hp : 1 ≤ p) :
    errorDensityStep eta eps L p < errorPerStepStep eta eps L p := by
  have hq_pos : 0 < eps / |L| := div_pos heps (abs_pos.mpr hL)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hexp : (1 : ℝ) / (p + 1) < (1 : ℝ) / p := one_div_lt_one_div_of_lt hp_pos (by linarith)
  rw [errorDensityStep_apply, errorPerStepStep_apply]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt hq_pos hlt hexp) heta

/-- Local error density (local error per unit step) `\rho = |\delta| / h`. -/
@[expose] noncomputable def errorDensity (δ h : ℝ) : ℝ := |δ| / h

/-- Definitional unfolding of `errorDensity`. -/
lemma errorDensity_def (δ h : ℝ) : errorDensity δ h = |δ| / h := rfl

/-- Evaluation formula for `errorDensity`. -/
@[simp, grind =] lemma errorDensity_apply (δ h : ℝ) : errorDensity δ h = |δ| / h := rfl

/-- When `0 < h \le 1` and `0 \le \varepsilon`, bounding `errorDensity \delta h \le \varepsilon`
also bounds the absolute local error `|\delta| \le \varepsilon`. -/
theorem abs_le_of_errorDensity_le {δ h ε : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hε : 0 ≤ ε)
    (hdens : errorDensity δ h ≤ ε) :
    |δ| ≤ ε := by
  rw [errorDensity_apply] at hdens
  exact ((div_le_iff₀ hh0).mp hdens).trans (mul_le_of_le_one_right hε hh1)

/-- Signed global error bound: if `\Delta 0 = 0`, `\Delta (i + 1) \le |\delta i| + \Delta i`,
and `errorDensity (\delta i) (x (i + 1) - x i) \le \varepsilon_\rho` on a strictly increasing
mesh, then `\Delta N \le \varepsilon_\rho * (x N - x 0)`. -/
theorem signed_globalError_le_epsRho_mul_interval (Δ δ x : ℕ → ℝ) (N : ℕ) (ερ : ℝ)
    (h0 : Δ 0 = 0) (hx : ∀ i < N, x i < x (i + 1))
    (hstep : ∀ i < N, Δ (i + 1) ≤ |δ i| + Δ i)
    (hdens : ∀ i < N, errorDensity (δ i) (x (i + 1) - x i) ≤ ερ) :
    Δ N ≤ ερ * (x N - x 0) := by
  induction N with
  | zero => simp [h0]
  | succ k ih =>
    have hik : Δ k ≤ ερ * (x k - x 0) :=
      ih (fun i hi ↦ hx i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hdens i (Nat.lt_succ_of_lt hi))
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hh_pos : 0 < x (k + 1) - x k := sub_pos.mpr (hx k hk_lt)
    have hδ_le : |δ k| ≤ ερ * (x (k + 1) - x k) := (div_le_iff₀ hh_pos).mp (hdens k hk_lt)
    calc
      Δ (k + 1) ≤ |δ k| + Δ k := hstep k hk_lt
      _ ≤ ερ * (x (k + 1) - x k) + ερ * (x k - x 0) := add_le_add hδ_le hik
      _ = ερ * (x (k + 1) - x 0) := by ring

/-- If `\Delta 0 = 0`, `|\Delta (i + 1)| \le |\delta i| + |\Delta i|`, and every step satisfies
`errorDensity (\delta i) (x (i + 1) - x i) \le \varepsilon_\rho` on a strictly increasing mesh,
then `|\Delta N| \le \varepsilon_\rho * (x N - x 0)`. -/
theorem globalError_le_epsRho_mul_interval (Δ δ x : ℕ → ℝ) (N : ℕ) (ερ : ℝ)
    (h0 : Δ 0 = 0) (hx : ∀ i < N, x i < x (i + 1))
    (hstep : ∀ i < N, |Δ (i + 1)| ≤ |δ i| + |Δ i|)
    (hdens : ∀ i < N, errorDensity (δ i) (x (i + 1) - x i) ≤ ερ) :
    |Δ N| ≤ ερ * (x N - x 0) :=
  signed_globalError_le_epsRho_mul_interval (fun i ↦ |Δ i|) δ x N ερ (by simp [h0]) hx hstep hdens

/-- A priori global error tolerance theorem (Section 2.4.1):
if `\varepsilon_\rho \le \Delta_{\mathrm{tol}} / (x_N - x_0)`, then
`|\Delta_N| \le \Delta_{\mathrm{tol}}`. -/
theorem globalError_le_of_epsRho_le_div (Δ δ x : ℕ → ℝ) (N : ℕ) (ερ ΔTol : ℝ)
    (h0 : Δ 0 = 0) (hx : ∀ i < N, x i < x (i + 1))
    (hstep : ∀ i < N, |Δ (i + 1)| ≤ |δ i| + |Δ i|)
    (hdens : ∀ i < N, errorDensity (δ i) (x (i + 1) - x i) ≤ ερ)
    (hxN : x 0 < x N) (hTol : ερ ≤ ΔTol / (x N - x 0)) :
    |Δ N| ≤ ΔTol := by
  have hmul : ερ * (x N - x 0) ≤ ΔTol := (le_div_iff₀ (sub_pos.mpr hxN)).mp hTol
  exact (globalError_le_epsRho_mul_interval Δ δ x N ερ h0 hx hstep hdens).trans hmul

/-- Order-`p` global error accumulation bound from order-`(p + 1)` local error bounds
`|\delta_i| \le C (x_{i+1} - x_i)^{p+1}` on a strictly increasing mesh of step size at most
`h_{\max}`: `|\Delta_N| \le C h_{\max}^p (x_N - x_0)`. -/
theorem globalError_le_of_localError_pow_succ (Δ δ x : ℕ → ℝ) (N p : ℕ) (C hMax : ℝ)
    (h0 : Δ 0 = 0) (hx : ∀ i < N, x i < x (i + 1))
    (hh : ∀ i < N, x (i + 1) - x i ≤ hMax) (hC : 0 ≤ C)
    (hstep : ∀ i < N, |Δ (i + 1)| ≤ |δ i| + |Δ i|)
    (hloc : ∀ i < N, |δ i| ≤ C * (x (i + 1) - x i) ^ (p + 1)) :
    |Δ N| ≤ C * hMax ^ p * (x N - x 0) := by
  refine globalError_le_epsRho_mul_interval Δ δ x N (C * hMax ^ p) h0 hx hstep fun i hi ↦ ?_
  have hh_pos : 0 < x (i + 1) - x i := sub_pos.mpr (hx i hi)
  rw [errorDensity_apply, div_le_iff₀ hh_pos]
  calc
    |δ i| ≤ C * (x (i + 1) - x i) ^ (p + 1) := hloc i hi
    _ = C * (x (i + 1) - x i) ^ p * (x (i + 1) - x i) := by ring
    _ ≤ C * hMax ^ p * (x (i + 1) - x i) := by
      gcongr
      exact hh i hi

/-- `hingeScale u` is always at least `1`. -/
theorem one_le_hingeScale (u : ℝ) : 1 ≤ hingeScale u := le_max_left 1 |u|

/-- `hingeScale u` always dominates `|u|`. -/
theorem abs_le_hingeScale (u : ℝ) : |u| ≤ hingeScale u := le_max_right 1 |u|

/-- `hingeScale u` is strictly positive for all `u : \mathbb{R}`. -/
theorem hingeScale_pos (u : ℝ) : 0 < hingeScale u :=
  lt_of_lt_of_le zero_lt_one (one_le_hingeScale u)

/-- `linearScale u` is always at least `1`. -/
theorem one_le_linearScale (u : ℝ) : 1 ≤ linearScale u := by
  simp [linearScale_apply]

/-- `linearScale u` is strictly positive for all `u : \mathbb{R}`. -/
theorem linearScale_pos (u : ℝ) : 0 < linearScale u :=
  lt_of_lt_of_le zero_lt_one (one_le_linearScale u)

/-- The hinge scaling function never exceeds the linear scaling function `1 + |u|`. -/
theorem hingeScale_le_linearScale (u : ℝ) : hingeScale u ≤ linearScale u := by
  rw [hingeScale_apply, linearScale_apply]
  exact max_le (by linarith [abs_nonneg u]) (by linarith)

/-- For every nonzero `u`, the hinge scaling function is strictly smaller than `1 + |u|`. -/
theorem hingeScale_lt_linearScale_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    hingeScale u < linearScale u := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  rw [hingeScale_apply, linearScale_apply]
  exact max_lt (by linarith) (by linarith)

/-- `hingeScale u = linearScale u` holds if and only if `u = 0`. -/
theorem hingeScale_eq_linearScale_iff (u : ℝ) : hingeScale u = linearScale u ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hu
    exact (hingeScale_lt_linearScale_of_ne_zero hu).ne h
  · rintro rfl
    simp

/-- For nonzero `u`, the relative-error amplification factor `1 / |u| + 1` of linear scaling
strictly exceeds `1`. -/
theorem one_lt_one_div_abs_add_one {u : ℝ} (hu : u ≠ 0) : 1 < 1 / |u| + 1 := by
  have hpos : 0 < 1 / |u| := one_div_pos.mpr (abs_pos.mpr hu)
  linarith

/-- In the relative-error regime `1 \le |u|`, the hinge bound `\rho \le \varepsilon_\rho \cdot
\mathrm{hingeScale}(u)` enforces the relative bound `\rho / |u| \le \varepsilon_\rho`. -/
theorem div_abs_le_of_le_hingeScale {ρ ερ u : ℝ} (hu : 1 ≤ |u|)
    (h : ρ ≤ ερ * hingeScale u) :
    ρ / |u| ≤ ερ := by
  have hu_pos : 0 < |u| := lt_of_lt_of_le zero_lt_one hu
  have hscale : hingeScale u = |u| := max_eq_right hu
  rw [hscale] at h
  exact (div_le_iff₀ hu_pos).mpr h

end ErrorPropagation

end Papers.arxiv_2303_09613
