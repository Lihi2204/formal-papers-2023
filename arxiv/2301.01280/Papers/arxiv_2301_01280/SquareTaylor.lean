module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Ioan Rasa, "An asymptotic
   formula for Aldaz-Kounchev-Render operators on the hypercube", arXiv:2301.01280 (v1),
   https://arxiv.org/abs/2301.01280v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Compactness.Compact

/-!
# Second-Order Taylor Calculus on the Unit Interval and Unit Square

Second-order differential and Taylor remainder infrastructure on the closed unit interval
`unitInterval = Set.Icc (0 : ℝ) 1` and the closed unit square
`unitInterval ×ˢ unitInterval : Set (ℝ × ℝ)` under standard Lean axioms, supporting univariate
and bivariate Voronovskaja-type asymptotic expansions for Bernstein and Aldaz–Kounchev–Render
operators.

## Main declarations

- Univariate $C^2([0, 1])$ derivatives and Taylor remainders:
  `derivWithin_unitInterval_eq_deriv_of_contDiff`,
  `iteratedDerivWithin_two_unitInterval_eq_iteratedDeriv_of_contDiff`,
  `continuousOn_derivWithin_unitInterval`, `continuousOn_iteratedDerivWithin_two_unitInterval`,
  `exists_abs_derivWithin_unitInterval_le`, `exists_abs_iteratedDerivWithin_two_unitInterval_le`,
  `exists_lagrange_remainder_unitInterval`, `tendsto_peano_remainder_unitInterval`.
- Bivariate $C^2([0, 1]^2)$ partial-derivative bridges, Schwarz symmetry, and compact bounds:
  `derivWithin_slice_fst_eq_fderivWithin`, `derivWithin_slice_snd_eq_fderivWithin`,
  `iteratedDerivWithin_two_slice_fst_eq_iteratedFDerivWithin`,
  `iteratedDerivWithin_two_slice_fst_eq`,
  `iteratedDerivWithin_two_slice_snd_eq_iteratedFDerivWithin`,
  `iteratedDerivWithin_two_slice_snd_eq`, `isSymmSndFDerivWithinAt_unitSquare`,
  `derivWithin_mixed_slice_eq`, `derivWithin_mixed_slice_swap_eq`, `derivWithin_mixed_slice_symm`,
  `derivWithin_slice_fst_of_contDiff`, `derivWithin_slice_snd_of_contDiff`,
  `iteratedDerivWithin_two_slice_fst_of_contDiff`, `iteratedDerivWithin_two_slice_snd_of_contDiff`,
  `derivWithin_mixed_slice_of_contDiff`, `continuous_partialX`, `continuous_partialY`,
  `continuous_partialXX`, `continuous_partialXY`, `continuous_partialYY`,
  `exists_first_partials_bound_unitSquare`, `exists_second_partials_bound_unitSquare`.
- Bivariate Lagrange Taylor remainder and quartic-localized second-order Taylor error bound:
  `exists_lagrange_remainder_unitSquare`, `abs_taylor1_remainder_unitSquare_le`,
  `forall_eps_exists_taylor2_bound_unitSquare`, `exists_nontrivial_c2_unitSquare_witness`.

## Source correspondence
- `main.tex`: Section 2 bivariate Taylor decomposition of
  $n (B_{n,2}^{[2]} f - B_n^{[2]} f)$ into $E_n f + F_n f + G_n f$, quadratic remainder vanishing
  , classical bivariate Bernstein Voronovskaja , and main
  Voronovskaja-type formula .

## Formalization Notes
None.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval ContDiff

namespace Papers.arxiv_2301_01280

/-! ### Univariate $C^2([0, 1])$ derivatives and Taylor remainders -/

private lemma uniqueDiffOn_unitInterval : UniqueDiffOn ℝ unitInterval :=
  uniqueDiffOn_Icc zero_lt_one

private lemma exists_nonneg_bound_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {φ : X → ℝ} (hφ : Continuous φ) : ∃ M ≥ 0, ∀ x : X, |φ x| ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.abs.continuousOn
  exact ⟨|φ x₀|, abs_nonneg _, fun x ↦ hx₀ (mem_univ x)⟩

/-- On the closed unit interval `unitInterval`, the within-domain derivative of a globally $C^1$
function `g : ℝ → ℝ` agrees with its global derivative `deriv g`. -/
theorem derivWithin_unitInterval_eq_deriv_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : unitInterval) : derivWithin g unitInterval x = deriv g x := by
  rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
  exact iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_unitInterval hg.contDiffAt x.2

/-- On the closed unit interval `unitInterval`, the second within-domain derivative of a globally
$C^2$ function `g : ℝ → ℝ` agrees with its global second derivative `iteratedDeriv 2 g`. -/
theorem iteratedDerivWithin_two_unitInterval_eq_iteratedDeriv_of_contDiff {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : unitInterval) :
    iteratedDerivWithin 2 g unitInterval x = iteratedDeriv 2 g x :=
  iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_unitInterval hg.contDiffAt x.2

/-- Continuity on `unitInterval` of the first within-domain derivative `derivWithin g unitInterval`
for $g \in C^1([0, 1])$. -/
theorem continuousOn_derivWithin_unitInterval {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g unitInterval) :
    ContinuousOn (derivWithin g unitInterval) unitInterval :=
  hg.continuousOn_derivWithin uniqueDiffOn_unitInterval le_rfl

/-- Continuity on `unitInterval` of the second within-domain derivative
`iteratedDerivWithin 2 g unitInterval` for $g \in C^2([0, 1])$. -/
theorem continuousOn_iteratedDerivWithin_two_unitInterval {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitInterval) :
    ContinuousOn (iteratedDerivWithin 2 g unitInterval) unitInterval :=
  hg.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_unitInterval

/-- Uniform bound on `|derivWithin g unitInterval x|` across `x : unitInterval` for any
$g \in C^1([0, 1])$. -/
theorem exists_abs_derivWithin_unitInterval_le {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g unitInterval) :
    ∃ M ≥ 0, ∀ x : unitInterval, |derivWithin g unitInterval x| ≤ M :=
  exists_nonneg_bound_of_continuous <|
    (continuousOn_derivWithin_unitInterval hg).comp_continuous continuous_subtype_val fun x ↦ x.2

/-- Uniform bound on `|iteratedDerivWithin 2 g unitInterval x|` across `x : unitInterval` for any
$g \in C^2([0, 1])$. -/
theorem exists_abs_iteratedDerivWithin_two_unitInterval_le {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitInterval) :
    ∃ M ≥ 0, ∀ x : unitInterval, |iteratedDerivWithin 2 g unitInterval x| ≤ M :=
  exists_nonneg_bound_of_continuous <|
    (continuousOn_iteratedDerivWithin_two_unitInterval hg).comp_continuous
      continuous_subtype_val fun x ↦ x.2

/-- Second-order Taylor expansion with Lagrange remainder on `unitInterval` for any
$g \in C^2([0, 1])$ and any endpoints `u v : unitInterval`. -/
theorem exists_lagrange_remainder_unitInterval {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitInterval) (u v : unitInterval) :
    ∃ ξ : unitInterval,
      g v - g u - ((v : ℝ) - u) * derivWithin g unitInterval u =
        ((v : ℝ) - u) ^ 2 / 2 * iteratedDerivWithin 2 g unitInterval ξ := by
  by_cases huv : (u : ℝ) = v
  · refine ⟨u, ?_⟩
    rw [huv]
    ring
  · let J : Set ℝ := uIcc (u : ℝ) v
    have hJ_sub : J ⊆ unitInterval :=
      Icc_subset_Icc (le_min u.2.1 v.2.1) (max_le u.2.2 v.2.2)
    have hJ_uniq : UniqueDiffOn ℝ J := uniqueDiffOn_uIcc huv
    have hgJ : ContDiffOn ℝ 2 g J := hg.mono hJ_sub
    have hdiff1 : DifferentiableOn ℝ (iteratedDerivWithin 1 g J) (uIoo (u : ℝ) v) :=
      (hgJ.differentiableOn_iteratedDerivWithin (by norm_cast) hJ_uniq).mono Ioo_subset_Icc_self
    obtain ⟨ξ₀, hξ₀, hrem⟩ :=
      taylor_mean_remainder_lagrange (n := 1) huv (hgJ.of_le (by norm_num)) hdiff1
    have hξJ : ξ₀ ∈ J := Ioo_subset_Icc_self hξ₀
    have huJ : (u : ℝ) ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
    have hderiv_u : derivWithin g J u = derivWithin g unitInterval u := by
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one,
        iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hJ_sub hJ_uniq uniqueDiffOn_unitInterval
          (hg.of_le (by norm_num)) huJ]
    have hderiv2_ξ : iteratedDerivWithin 2 g J ξ₀ = iteratedDerivWithin 2 g unitInterval ξ₀ := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hJ_sub hJ_uniq uniqueDiffOn_unitInterval hg hξJ]
    refine ⟨⟨ξ₀, hJ_sub hξJ⟩, ?_⟩
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero, Nat.cast_zero,
      Nat.cast_one, zero_add, one_mul, inv_one, pow_one, smul_eq_mul,
      iteratedDerivWithin_one] at hrem
    rw [hderiv_u, hderiv2_ξ] at hrem
    linarith [hrem]

/-- Second-order Peano Taylor remainder limit on `unitInterval` for $g \in C^2([0, 1])$, matching
the pointwise Taylor hypothesis of Voronovskaja's theorem on `C(unitInterval, ℝ)`. -/
theorem tendsto_peano_remainder_unitInterval {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitInterval) (x : unitInterval) :
    Tendsto (fun t : unitInterval ↦
      if (t : ℝ) = x then 0
      else (g t - g x - derivWithin g unitInterval x * ((t : ℝ) - x) -
        iteratedDerivWithin 2 g unitInterval x / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0) := by
  have htaylor := Real.taylor_tendsto (convex_Icc (0 : ℝ) 1) x.2 hg
  have hsub : Tendsto (Subtype.val : unitInterval → ℝ) (𝓝 x) (𝓝[unitInterval] (x : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun t ↦ t.2⟩
  refine (htaylor.comp hsub).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases htx : (t : ℝ) = x
  · simp [htx]
  · simp only [htx, ↓reduceIte, taylorWithinEval_succ, taylor_within_zero_eval,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, zero_add, one_mul,
      inv_one, pow_one, smul_eq_mul, iteratedDerivWithin_one]
    ring

/-! ### Bivariate $C^2([0, 1]^2)$ partial-derivative bridges and Schwarz symmetry -/

private lemma convex_unitSquare : Convex ℝ (unitInterval ×ˢ unitInterval) :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

private lemma uniqueDiffOn_unitSquare : UniqueDiffOn ℝ (unitInterval ×ˢ unitInterval) :=
  uniqueDiffOn_convex convex_unitSquare ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

private lemma mem_closure_interior_unitSquare (x y : unitInterval) :
    ((x : ℝ), (y : ℝ)) ∈ closure (interior (unitInterval ×ˢ unitInterval)) := by
  rw [interior_prod_eq, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one]
  exact ⟨x.2, y.2⟩

private lemma contLinear_lineMap_one (p₀ p₁ : ℝ × ℝ) :
    (ContinuousAffineMap.lineMap p₀ p₁ : ℝ →ᴬ[ℝ] ℝ × ℝ).contLinear 1 = p₁ - p₀ := by
  rw [← sub_zero (1 : ℝ), ← vsub_eq_sub, ContinuousAffineMap.contLinear_apply_vsub]
  simp [vsub_eq_sub, ContinuousAffineMap.coe_lineMap_eq]

private lemma hasFTaylorSeriesUpToOn_comp_lineMap_unitSquare {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (unitInterval ×ˢ unitInterval)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitInterval ×ˢ unitInterval) (hp₁ : p₁ ∈ unitInterval ×ˢ unitInterval) :
    let g : ℝ →ᴬ[ℝ] ℝ × ℝ := ContinuousAffineMap.lineMap p₀ p₁
    HasFTaylorSeriesUpToOn n (f ∘ g)
      (fun θ k ↦ (iteratedFDerivWithin ℝ k f (unitInterval ×ˢ unitInterval) (g θ))
        |>.compContinuousLinearMap fun _ ↦ g.contLinear)
      unitInterval := by
  intro g
  have hsub : unitInterval ⊆ g ⁻¹' (unitInterval ×ˢ unitInterval) := fun θ hθ ↦ by
    simpa [g, ContinuousAffineMap.coe_lineMap_eq] using convex_unitSquare.lineMap_mem hp₀ hp₁ hθ
  exact ((hf.ftaylorSeriesWithin uniqueDiffOn_unitSquare).comp_continuousAffineMap g).mono hsub

private lemma contDiffOn_comp_lineMap_unitSquare {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (unitInterval ×ˢ unitInterval)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitInterval ×ˢ unitInterval) (hp₁ : p₁ ∈ unitInterval ×ˢ unitInterval) :
    ContDiffOn ℝ n (fun θ : ℝ ↦ f (AffineMap.lineMap p₀ p₁ θ)) unitInterval :=
  (hasFTaylorSeriesUpToOn_comp_lineMap_unitSquare hf hp₀ hp₁).contDiffOn

private lemma derivWithin_comp_lineMap_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitInterval ×ˢ unitInterval) (hp₁ : p₁ ∈ unitInterval ×ˢ unitInterval)
    (θ : unitInterval) :
    derivWithin (fun t : ℝ ↦ f (AffineMap.lineMap p₀ p₁ t)) unitInterval θ =
      fderivWithin ℝ f (unitInterval ×ˢ unitInterval)
        (AffineMap.lineMap p₀ p₁ (θ : ℝ)) (p₁ - p₀) := by
  have hser := hasFTaylorSeriesUpToOn_comp_lineMap_unitSquare (n := 1) hf hp₀ hp₁
  have heq := (hser.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl
    uniqueDiffOn_unitInterval θ.2).symm
  have hmem : AffineMap.lineMap p₀ p₁ (θ : ℝ) ∈ unitInterval ×ˢ unitInterval :=
    convex_unitSquare.lineMap_mem hp₀ hp₁ θ.2
  rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedFDerivWithin]
  change iteratedFDerivWithin ℝ 1 (f ∘ ContinuousAffineMap.lineMap p₀ p₁) unitInterval θ
      (fun _ ↦ 1) = _
  rw [heq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, contLinear_lineMap_one,
    ContinuousAffineMap.coe_lineMap_eq,
    iteratedFDerivWithin_one_apply (uniqueDiffOn_unitSquare _ hmem)]

private lemma iteratedDerivWithin_two_comp_lineMap_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ unitInterval ×ˢ unitInterval) (hp₁ : p₁ ∈ unitInterval ×ˢ unitInterval)
    (θ : unitInterval) :
    iteratedDerivWithin 2 (fun t : ℝ ↦ f (AffineMap.lineMap p₀ p₁ t)) unitInterval θ =
      iteratedFDerivWithin ℝ 2 f (unitInterval ×ˢ unitInterval)
        (AffineMap.lineMap p₀ p₁ (θ : ℝ)) ![p₁ - p₀, p₁ - p₀] := by
  have hser := hasFTaylorSeriesUpToOn_comp_lineMap_unitSquare (n := 2) hf hp₀ hp₁
  have heq := (hser.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl
    uniqueDiffOn_unitInterval θ.2).symm
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
  change iteratedFDerivWithin ℝ 2 (f ∘ ContinuousAffineMap.lineMap p₀ p₁) unitInterval θ
      (fun _ ↦ 1) = _
  rw [heq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, contLinear_lineMap_one,
    ContinuousAffineMap.coe_lineMap_eq]
  congr 1; funext i; fin_cases i <;> rfl

private lemma lineMap_slice_fst (y : ℝ) (s : ℝ) :
    AffineMap.lineMap ((0 : ℝ), y) ((1 : ℝ), y) s = (s, y) := by
  simp [AffineMap.lineMap_apply_module]; ring

private lemma lineMap_slice_snd (x : ℝ) (t : ℝ) :
    AffineMap.lineMap (x, (0 : ℝ)) (x, (1 : ℝ)) t = (x, t) := by
  simp [AffineMap.lineMap_apply_module]; ring

/-- First horizontal partial derivative on `unitInterval` expressed via `fderivWithin` on
`unitInterval ×ˢ unitInterval` along direction `(1, 0)`. -/
theorem derivWithin_slice_fst_eq_fderivWithin {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    derivWithin (fun s ↦ f (s, y)) unitInterval x =
      fderivWithin ℝ f (unitInterval ×ˢ unitInterval) (x, y) (1, 0) := by
  simpa [lineMap_slice_fst] using derivWithin_comp_lineMap_unitSquare hf
    (p₀ := (0, (y : ℝ))) (p₁ := (1, (y : ℝ)))
    ⟨left_mem_Icc.mpr zero_le_one, y.2⟩ ⟨right_mem_Icc.mpr zero_le_one, y.2⟩ x

/-- First vertical partial derivative on `unitInterval` expressed via `fderivWithin` on
`unitInterval ×ˢ unitInterval` along direction `(0, 1)`. -/
theorem derivWithin_slice_snd_eq_fderivWithin {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    derivWithin (fun t ↦ f (x, t)) unitInterval y =
      fderivWithin ℝ f (unitInterval ×ˢ unitInterval) (x, y) (0, 1) := by
  simpa [lineMap_slice_snd] using derivWithin_comp_lineMap_unitSquare hf
    (p₀ := ((x : ℝ), 0)) (p₁ := ((x : ℝ), 1))
    ⟨x.2, left_mem_Icc.mpr zero_le_one⟩ ⟨x.2, right_mem_Icc.mpr zero_le_one⟩ y

/-- Second horizontal partial derivative on `unitInterval` expressed via `iteratedFDerivWithin`
on `unitInterval ×ˢ unitInterval` at `![(1, 0), (1, 0)]`. -/
theorem iteratedDerivWithin_two_slice_fst_eq_iteratedFDerivWithin {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x =
      iteratedFDerivWithin ℝ 2 f (unitInterval ×ˢ unitInterval) (x, y) ![(1, 0), (1, 0)] := by
  simpa [lineMap_slice_fst] using iteratedDerivWithin_two_comp_lineMap_unitSquare hf
    (p₀ := (0, (y : ℝ))) (p₁ := (1, (y : ℝ)))
    ⟨left_mem_Icc.mpr zero_le_one, y.2⟩ ⟨right_mem_Icc.mpr zero_le_one, y.2⟩ x

/-- Second horizontal partial derivative on `unitInterval` expressed via nested `fderivWithin`
on `unitInterval ×ˢ unitInterval` along `(1, 0)` and `(1, 0)`. -/
theorem iteratedDerivWithin_two_slice_fst_eq {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x =
      fderivWithin ℝ (fderivWithin ℝ f (unitInterval ×ˢ unitInterval))
        (unitInterval ×ˢ unitInterval) (x, y) (1, 0) (1, 0) := by
  rw [iteratedDerivWithin_two_slice_fst_eq_iteratedFDerivWithin hf x y,
    iteratedFDerivWithin_two_apply' f uniqueDiffOn_unitSquare ⟨x.2, y.2⟩]

/-- Second vertical partial derivative on `unitInterval` expressed via `iteratedFDerivWithin`
on `unitInterval ×ˢ unitInterval` at `![(0, 1), (0, 1)]`. -/
theorem iteratedDerivWithin_two_slice_snd_eq_iteratedFDerivWithin {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y =
      iteratedFDerivWithin ℝ 2 f (unitInterval ×ˢ unitInterval) (x, y) ![(0, 1), (0, 1)] := by
  simpa [lineMap_slice_snd] using iteratedDerivWithin_two_comp_lineMap_unitSquare hf
    (p₀ := ((x : ℝ), 0)) (p₁ := ((x : ℝ), 1))
    ⟨x.2, left_mem_Icc.mpr zero_le_one⟩ ⟨x.2, right_mem_Icc.mpr zero_le_one⟩ y

/-- Second vertical partial derivative on `unitInterval` expressed via nested `fderivWithin`
on `unitInterval ×ˢ unitInterval` along `(0, 1)` and `(0, 1)`. -/
theorem iteratedDerivWithin_two_slice_snd_eq {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y =
      fderivWithin ℝ (fderivWithin ℝ f (unitInterval ×ˢ unitInterval))
        (unitInterval ×ˢ unitInterval) (x, y) (0, 1) (0, 1) := by
  rw [iteratedDerivWithin_two_slice_snd_eq_iteratedFDerivWithin hf x y,
    iteratedFDerivWithin_two_apply' f uniqueDiffOn_unitSquare ⟨x.2, y.2⟩]

/-- Symmetry of the second within-domain Fréchet derivative of $f \in C^2([0, 1]^2)$ at every point
`(x, y)` of the closed unit square `unitInterval ×ˢ unitInterval`. -/
theorem isSymmSndFDerivWithinAt_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    IsSymmSndFDerivWithinAt ℝ f (unitInterval ×ˢ unitInterval) (x, y) :=
  (hf (x, y) ⟨x.2, y.2⟩).isSymmSndFDerivWithinAt (by simp) uniqueDiffOn_unitSquare
    (mem_closure_interior_unitSquare x y) ⟨x.2, y.2⟩

/-- Mixed second partial derivative $\partial_y \partial_x f(x, y)$ on `unitInterval` expressed via
nested `fderivWithin` on `unitInterval ×ˢ unitInterval` along `(0, 1)` and `(1, 0)`. -/
theorem derivWithin_mixed_slice_eq {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x) unitInterval y =
      fderivWithin ℝ (fderivWithin ℝ f (unitInterval ×ˢ unitInterval))
        (unitInterval ×ˢ unitInterval) (x, y) (0, 1) (1, 0) := by
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hf' := hf.fderivWithin uniqueDiffOn_unitSquare (m := 1) le_rfl
  have hcongr : EqOn (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x)
      (fun t ↦ (ev ∘ fderivWithin ℝ f (unitInterval ×ˢ unitInterval)) (x, t)) unitInterval :=
    fun t ht ↦ derivWithin_slice_fst_eq_fderivWithin (hf.of_le (by norm_num)) x ⟨t, ht⟩
  have hcomp_fd := (ev.hasFDerivAt.comp_hasFDerivWithinAt ((x : ℝ), (y : ℝ))
    ((hf'.differentiableOn one_ne_zero) (x, y) ⟨x.2, y.2⟩).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_unitSquare (x, y) ⟨x.2, y.2⟩)
  rw [derivWithin_congr hcongr (hcongr y.2),
    derivWithin_slice_snd_eq_fderivWithin (hf'.continuousLinearMap_comp ev) x y, hcomp_fd]
  rfl

/-- Mixed second partial derivative $\partial_x \partial_y f(x, y)$ on `unitInterval` expressed via
nested `fderivWithin` on `unitInterval ×ˢ unitInterval` along `(1, 0)` and `(0, 1)`. -/
theorem derivWithin_mixed_slice_swap_eq {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    derivWithin (fun s ↦ derivWithin (fun t ↦ f (s, t)) unitInterval y) unitInterval x =
      fderivWithin ℝ (fderivWithin ℝ f (unitInterval ×ˢ unitInterval))
        (unitInterval ×ˢ unitInterval) (x, y) (1, 0) (0, 1) := by
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  have hf' := hf.fderivWithin uniqueDiffOn_unitSquare (m := 1) le_rfl
  have hcongr : EqOn (fun s ↦ derivWithin (fun t ↦ f (s, t)) unitInterval y)
      (fun s ↦ (ev ∘ fderivWithin ℝ f (unitInterval ×ˢ unitInterval)) (s, y)) unitInterval :=
    fun s hs ↦ derivWithin_slice_snd_eq_fderivWithin (hf.of_le (by norm_num)) ⟨s, hs⟩ y
  have hcomp_fd := (ev.hasFDerivAt.comp_hasFDerivWithinAt ((x : ℝ), (y : ℝ))
    ((hf'.differentiableOn one_ne_zero) (x, y) ⟨x.2, y.2⟩).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_unitSquare (x, y) ⟨x.2, y.2⟩)
  rw [derivWithin_congr hcongr (hcongr x.2),
    derivWithin_slice_fst_eq_fderivWithin (hf'.continuousLinearMap_comp ev) x y, hcomp_fd]
  rfl

/-- Schwarz symmetry of mixed second partial derivatives on the closed unit square: for any
$f \in C^2([0, 1]^2)$ and `x y : unitInterval`, $\partial_y \partial_x f(x, y) =
\partial_x \partial_y f(x, y)$. -/
theorem derivWithin_mixed_slice_symm {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (x y : unitInterval) :
    derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x) unitInterval y =
      derivWithin (fun s ↦ derivWithin (fun t ↦ f (s, t)) unitInterval y) unitInterval x := by
  rw [derivWithin_mixed_slice_eq hf x y, derivWithin_mixed_slice_swap_eq hf x y]
  exact isSymmSndFDerivWithinAt_unitSquare hf x y (0, 1) (1, 0)

/-- For globally $C^2$ functions `f : ℝ × ℝ → ℝ`, the horizontal slice `derivWithin` on
`unitInterval` reduces to `deriv`. -/
theorem derivWithin_slice_fst_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : unitInterval) :
    derivWithin (fun s ↦ f (s, y)) unitInterval x = deriv (fun s ↦ f (s, y)) x :=
  derivWithin_unitInterval_eq_deriv_of_contDiff
    ((hf.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)) x

/-- For globally $C^2$ functions `f : ℝ × ℝ → ℝ`, the vertical slice `derivWithin` on
`unitInterval` reduces to `deriv`. -/
theorem derivWithin_slice_snd_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : unitInterval) :
    derivWithin (fun t ↦ f (x, t)) unitInterval y = deriv (fun t ↦ f (x, t)) y :=
  derivWithin_unitInterval_eq_deriv_of_contDiff
    ((hf.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) y

/-- For globally $C^2$ functions `f : ℝ × ℝ → ℝ`, the second horizontal slice
`iteratedDerivWithin 2` on `unitInterval` reduces to `iteratedDeriv 2`. -/
theorem iteratedDerivWithin_two_slice_fst_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : unitInterval) :
    iteratedDerivWithin 2 (fun s ↦ f (s, y)) unitInterval x =
      iteratedDeriv 2 (fun s ↦ f (s, y)) x :=
  iteratedDerivWithin_two_unitInterval_eq_iteratedDeriv_of_contDiff
    (hf.comp (contDiff_id.prodMk contDiff_const)) x

/-- For globally $C^2$ functions `f : ℝ × ℝ → ℝ`, the second vertical slice
`iteratedDerivWithin 2` on `unitInterval` reduces to `iteratedDeriv 2`. -/
theorem iteratedDerivWithin_two_slice_snd_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : unitInterval) :
    iteratedDerivWithin 2 (fun t ↦ f (x, t)) unitInterval y =
      iteratedDeriv 2 (fun t ↦ f (x, t)) y :=
  iteratedDerivWithin_two_unitInterval_eq_iteratedDeriv_of_contDiff
    (hf.comp (contDiff_const.prodMk contDiff_id)) y

/-- For globally $C^2$ functions `f : ℝ × ℝ → ℝ`, the mixed partial `derivWithin` on `unitInterval`
reduces to nested global `deriv`. -/
theorem derivWithin_mixed_slice_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : unitInterval) :
    derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x) unitInterval y =
      deriv (fun t ↦ deriv (fun s ↦ f (s, t)) x) y := by
  have hcongr : EqOn (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval x)
      (fun t ↦ deriv (fun s ↦ f (s, t)) x) unitInterval :=
    fun t ht ↦ derivWithin_slice_fst_of_contDiff hf x ⟨t, ht⟩
  rw [derivWithin_congr hcongr (hcongr y.2)]
  have hfun_eq : (fun t : ℝ ↦ deriv (fun s ↦ f (s, t)) x) =
      fun t : ℝ ↦ fderiv ℝ f (x, t) (1, 0) := by
    ext t
    let g : ℝ →ᴬ[ℝ] ℝ × ℝ := ContinuousAffineMap.lineMap (0, t) (1, t)
    have hg_eq : (fun s : ℝ ↦ f (s, t)) = f ∘ g := by
      ext s; simp [g, ContinuousAffineMap.coe_lineMap_eq, lineMap_slice_fst]
    have hgx : g (x : ℝ) = ((x : ℝ), t) := by
      simp [g, ContinuousAffineMap.coe_lineMap_eq, lineMap_slice_fst]
    have hdiff : DifferentiableAt ℝ f (g (x : ℝ)) :=
      (hf.differentiable (by norm_num)) (g (x : ℝ))
    rw [hg_eq, ((hdiff.hasFDerivAt.comp (x : ℝ) g.hasFDerivAt).hasDerivAt).deriv, hgx]
    simp [g, contLinear_lineMap_one]
  have hcontDiff : ContDiff ℝ 1 (fun t : ℝ ↦ deriv (fun s ↦ f (s, t)) x) := by
    rw [hfun_eq]
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) := by
      rw [← contDiffOn_univ] at hf ⊢
      exact hf.fderiv_of_isOpen isOpen_univ le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp
      (hf'.comp (contDiff_const.prodMk contDiff_id))
  exact derivWithin_unitInterval_eq_deriv_of_contDiff hcontDiff y

/-- Continuity of the first horizontal partial derivative $p \mapsto f'_x(p_1, p_2)$ on
`unitInterval × unitInterval` for $f \in C^1([0, 1]^2)$. -/
theorem continuous_partialX {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval)) :
    Continuous (fun p : unitInterval × unitInterval ↦
      derivWithin (fun s ↦ f (s, p.2)) unitInterval p.1) := by
  refine Continuous.congr ?_ fun p ↦ (derivWithin_slice_fst_eq_fderivWithin hf p.1 p.2).symm
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp <|
    (hf.continuousOn_fderivWithin uniqueDiffOn_unitSquare le_rfl).comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦ ⟨p.1.2, p.2.2⟩

/-- Continuity of the first vertical partial derivative $p \mapsto f'_y(p_1, p_2)$ on
`unitInterval × unitInterval` for $f \in C^1([0, 1]^2)$. -/
theorem continuous_partialY {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval)) :
    Continuous (fun p : unitInterval × unitInterval ↦
      derivWithin (fun t ↦ f (p.1, t)) unitInterval p.2) := by
  refine Continuous.congr ?_ fun p ↦ (derivWithin_slice_snd_eq_fderivWithin hf p.1 p.2).symm
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp <|
    (hf.continuousOn_fderivWithin uniqueDiffOn_unitSquare le_rfl).comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦ ⟨p.1.2, p.2.2⟩

private lemma continuous_sndFDerivWithin_apply {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) (v w : ℝ × ℝ) :
    Continuous (fun p : unitInterval × unitInterval ↦
      fderivWithin ℝ (fderivWithin ℝ f (unitInterval ×ˢ unitInterval))
        (unitInterval ×ˢ unitInterval) (p.1, p.2) v w) := by
  have hf2 := (hf.fderivWithin uniqueDiffOn_unitSquare le_rfl).continuousOn_fderivWithin
    uniqueDiffOn_unitSquare le_rfl
  exact (((ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v)).continuous).comp <|
    hf2.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p ↦ ⟨p.1.2, p.2.2⟩

/-- Continuity of the pure second horizontal partial derivative $p \mapsto f''_{x^2}(p_1, p_2)$ on
`unitInterval × unitInterval` for $f \in C^2([0, 1]^2)$. -/
theorem continuous_partialXX {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) :
    Continuous (fun p : unitInterval × unitInterval ↦
      iteratedDerivWithin 2 (fun s ↦ f (s, p.2)) unitInterval p.1) :=
  (continuous_sndFDerivWithin_apply hf (1, 0) (1, 0)).congr fun p ↦
    (iteratedDerivWithin_two_slice_fst_eq hf p.1 p.2).symm

/-- Continuity of the mixed second partial derivative $p \mapsto f''_{xy}(p_1, p_2)$ on
`unitInterval × unitInterval` for $f \in C^2([0, 1]^2)$. -/
theorem continuous_partialXY {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) :
    Continuous (fun p : unitInterval × unitInterval ↦
      derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p.1) unitInterval p.2) :=
  (continuous_sndFDerivWithin_apply hf (0, 1) (1, 0)).congr fun p ↦
    (derivWithin_mixed_slice_eq hf p.1 p.2).symm

/-- Continuity of the pure second vertical partial derivative $p \mapsto f''_{y^2}(p_1, p_2)$ on
`unitInterval × unitInterval` for $f \in C^2([0, 1]^2)$. -/
theorem continuous_partialYY {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) :
    Continuous (fun p : unitInterval × unitInterval ↦
      iteratedDerivWithin 2 (fun t ↦ f (p.1, t)) unitInterval p.2) :=
  (continuous_sndFDerivWithin_apply hf (0, 1) (0, 1)).congr fun p ↦
    (iteratedDerivWithin_two_slice_snd_eq hf p.1 p.2).symm

/-- Simultaneous uniform bound on both first partial derivatives $|f'_x|$ and $|f'_y|$ across the
compact unit square `unitInterval × unitInterval` for $f \in C^1([0, 1]^2)$. -/
theorem exists_first_partials_bound_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (unitInterval ×ˢ unitInterval)) :
    ∃ M ≥ 0, ∀ p : unitInterval × unitInterval,
      |derivWithin (fun s ↦ f (s, p.2)) unitInterval p.1| ≤ M ∧
      |derivWithin (fun t ↦ f (p.1, t)) unitInterval p.2| ≤ M := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_nonneg_bound_of_continuous (continuous_partialX hf)
  obtain ⟨M₂, -, hM₂⟩ := exists_nonneg_bound_of_continuous (continuous_partialY hf)
  exact ⟨max M₁ M₂, hM₁_nonneg.trans (le_max_left M₁ M₂), fun p ↦
    ⟨(hM₁ p).trans (le_max_left M₁ M₂), (hM₂ p).trans (le_max_right M₁ M₂)⟩⟩

/-- Simultaneous uniform bound on all three second partial derivatives $|f''_{x^2}|$, $|f''_{xy}|$,
and $|f''_{y^2}|$ across `unitInterval × unitInterval` for $f \in C^2([0, 1]^2)$. -/
theorem exists_second_partials_bound_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) :
    ∃ M ≥ 0, ∀ p : unitInterval × unitInterval,
      |iteratedDerivWithin 2 (fun s ↦ f (s, p.2)) unitInterval p.1| ≤ M ∧
      |derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p.1)
        unitInterval p.2| ≤ M ∧
      |iteratedDerivWithin 2 (fun t ↦ f (p.1, t)) unitInterval p.2| ≤ M := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_nonneg_bound_of_continuous (continuous_partialXX hf)
  obtain ⟨M₂, -, hM₂⟩ := exists_nonneg_bound_of_continuous (continuous_partialXY hf)
  obtain ⟨M₃, -, hM₃⟩ := exists_nonneg_bound_of_continuous (continuous_partialYY hf)
  exact ⟨max M₁ (max M₂ M₃), hM₁_nonneg.trans (le_max_left M₁ _), fun p ↦
    ⟨(hM₁ p).trans (le_max_left M₁ _),
      (hM₂ p).trans ((le_max_left M₂ M₃).trans (le_max_right M₁ _)),
      (hM₃ p).trans ((le_max_right M₂ M₃).trans (le_max_right M₁ _))⟩⟩

/-! ### Bivariate Lagrange Taylor remainder and quartic-localized Taylor error bound -/

private lemma clm_apply_pair_expand (L : ℝ × ℝ →L[ℝ] ℝ) (Δ₁ Δ₂ : ℝ) :
    L (Δ₁, Δ₂) = Δ₁ * L (1, 0) + Δ₂ * L (0, 1) := by
  have hv : (Δ₁, Δ₂) = Δ₁ • ((1 : ℝ), (0 : ℝ)) + Δ₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma bilinear_apply_pair_expand (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (Δ₁ Δ₂ : ℝ) :
    B (Δ₁, Δ₂) (Δ₁, Δ₂) =
      Δ₁ ^ 2 * B (1, 0) (1, 0) + Δ₁ * Δ₂ * B (1, 0) (0, 1) +
        Δ₂ * Δ₁ * B (0, 1) (1, 0) + Δ₂ ^ 2 * B (0, 1) (0, 1) := by
  have hv : (Δ₁, Δ₂) = Δ₁ • ((1 : ℝ), (0 : ℝ)) + Δ₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring

private lemma dist_le_max_abs_of_mem_segment (p₀ p w : unitInterval × unitInterval)
    (hw : ((w.1 : ℝ), (w.2 : ℝ)) ∈ segment ℝ ((p₀.1 : ℝ), (p₀.2 : ℝ)) ((p.1 : ℝ), (p.2 : ℝ))) :
    dist w p₀ ≤ max |(p.1 : ℝ) - p₀.1| |(p.2 : ℝ) - p₀.2| := by
  rcases hw with ⟨a, b, ha, hb, hab, hw_eq⟩
  have hb1 : b ≤ 1 := by linarith
  have hw1 : (w.1 : ℝ) - p₀.1 = b * ((p.1 : ℝ) - p₀.1) := by
    have h1 : a * (p₀.1 : ℝ) + b * (p.1 : ℝ) = w.1 := congrArg Prod.fst hw_eq
    linarith [show (a + b) * (p₀.1 : ℝ) = 1 * p₀.1 by rw [hab]]
  have hw2 : (w.2 : ℝ) - p₀.2 = b * ((p.2 : ℝ) - p₀.2) := by
    have h2 : a * (p₀.2 : ℝ) + b * (p.2 : ℝ) = w.2 := congrArg Prod.snd hw_eq
    linarith [show (a + b) * (p₀.2 : ℝ) = 1 * p₀.2 by rw [hab]]
  change max (dist w.1 p₀.1) (dist w.2 p₀.2) ≤ _
  simp only [Subtype.dist_eq, Real.dist_eq, hw1, hw2, abs_mul, abs_of_nonneg hb]
  exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) hb1)
    (mul_le_of_le_one_left (abs_nonneg _) hb1)

/-- Exact bivariate second-order Taylor formula with Lagrange remainder on the closed unit square:
for $f \in C^2([0, 1]^2)$ and `u v : unitInterval × unitInterval`, there exists an intermediate
point `w : unitInterval × unitInterval` on the Euclidean line segment joining `u` and `v` realizing
the quadratic partial-derivative remainder. -/
theorem exists_lagrange_remainder_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    (u v : unitInterval × unitInterval) :
    let Δ₁ : ℝ := (v.1 : ℝ) - u.1
    let Δ₂ : ℝ := (v.2 : ℝ) - u.2
    ∃ w : unitInterval × unitInterval,
      ((w.1 : ℝ), (w.2 : ℝ)) ∈ segment ℝ ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ)) ∧
      f (v.1, v.2) - f (u.1, u.2) -
          Δ₁ * derivWithin (fun s ↦ f (s, u.2)) unitInterval u.1 -
          Δ₂ * derivWithin (fun t ↦ f (u.1, t)) unitInterval u.2 =
        1 / 2 * (Δ₁ ^ 2 * iteratedDerivWithin 2 (fun s ↦ f (s, w.2)) unitInterval w.1 +
          2 * Δ₁ * Δ₂ *
            derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval w.1)
              unitInterval w.2 +
          Δ₂ ^ 2 * iteratedDerivWithin 2 (fun t ↦ f (w.1, t)) unitInterval w.2) := by
  intro Δ₁ Δ₂
  let uR : ℝ × ℝ := (u.1, u.2)
  let vR : ℝ × ℝ := (v.1, v.2)
  have huR : uR ∈ unitInterval ×ˢ unitInterval := ⟨u.1.2, u.2.2⟩
  have hvR : vR ∈ unitInterval ×ˢ unitInterval := ⟨v.1.2, v.2.2⟩
  let φ : ℝ → ℝ := fun θ ↦ f (AffineMap.lineMap uR vR θ)
  have hφ : ContDiffOn ℝ 2 φ unitInterval := contDiffOn_comp_lineMap_unitSquare hf huR hvR
  obtain ⟨θ, hlag⟩ := exists_lagrange_remainder_unitInterval hφ 0 1
  have hw_mem : AffineMap.lineMap uR vR (θ : ℝ) ∈ unitInterval ×ˢ unitInterval :=
    convex_unitSquare.lineMap_mem huR hvR θ.2
  let w : unitInterval × unitInterval :=
    (⟨(AffineMap.lineMap uR vR (θ : ℝ)).1, hw_mem.1⟩,
      ⟨(AffineMap.lineMap uR vR (θ : ℝ)).2, hw_mem.2⟩)
  have hw_eq : ((w.1 : ℝ), (w.2 : ℝ)) = AffineMap.lineMap uR vR (θ : ℝ) := rfl
  have hw_seg : ((w.1 : ℝ), (w.2 : ℝ)) ∈ segment ℝ uR vR := by
    rw [hw_eq, segment_eq_image_lineMap]
    exact mem_image_of_mem _ θ.2
  have hv_sub_u : vR - uR = (Δ₁, Δ₂) := rfl
  have hφ0 : φ (0 : unitInterval) = f (u.1, u.2) := by simp [φ, uR]
  have hφ1 : φ (1 : unitInterval) = f (v.1, v.2) := by simp [φ, vR]
  have hφ'_0 : derivWithin φ unitInterval (0 : unitInterval) =
      Δ₁ * derivWithin (fun s ↦ f (s, u.2)) unitInterval u.1 +
        Δ₂ * derivWithin (fun t ↦ f (u.1, t)) unitInterval u.2 := by
    rw [derivWithin_comp_lineMap_unitSquare (hf.of_le (by norm_num)) huR hvR 0, hv_sub_u]
    simp only [Icc.coe_zero, AffineMap.lineMap_apply_zero, uR]
    rw [clm_apply_pair_expand, derivWithin_slice_fst_eq_fderivWithin (hf.of_le (by norm_num)),
      derivWithin_slice_snd_eq_fderivWithin (hf.of_le (by norm_num))]
  have hφ''_θ : iteratedDerivWithin 2 φ unitInterval θ =
      Δ₁ ^ 2 * iteratedDerivWithin 2 (fun s ↦ f (s, w.2)) unitInterval w.1 +
        2 * Δ₁ * Δ₂ *
          derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval w.1) unitInterval w.2 +
        Δ₂ ^ 2 * iteratedDerivWithin 2 (fun t ↦ f (w.1, t)) unitInterval w.2 := by
    rw [iteratedDerivWithin_two_comp_lineMap_unitSquare hf huR hvR θ, hv_sub_u, ← hw_eq,
      iteratedFDerivWithin_two_apply' f uniqueDiffOn_unitSquare ⟨w.1.2, w.2.2⟩,
      bilinear_apply_pair_expand,
      isSymmSndFDerivWithinAt_unitSquare hf w.1 w.2 (1, 0) (0, 1),
      ← iteratedDerivWithin_two_slice_fst_eq hf w.1 w.2,
      ← derivWithin_mixed_slice_eq hf w.1 w.2,
      ← iteratedDerivWithin_two_slice_snd_eq hf w.1 w.2]
    ring
  refine ⟨w, hw_seg, ?_⟩
  rw [hφ0, hφ1, hφ'_0, hφ''_θ] at hlag
  simp only [Icc.coe_one, Icc.coe_zero] at hlag
  linarith [hlag]

private lemma abs_half_quadratic_le_add_sq {Δ₁ Δ₂ A B C M : ℝ}
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hC : |C| ≤ M) :
    |1 / 2 * (Δ₁ ^ 2 * A + 2 * Δ₁ * Δ₂ * B + Δ₂ ^ 2 * C)| ≤ M / 2 * (|Δ₁| + |Δ₂|) ^ 2 := by
  have htri : |Δ₁ ^ 2 * A + 2 * Δ₁ * Δ₂ * B + Δ₂ ^ 2 * C| ≤
      |Δ₁ ^ 2 * A| + |2 * Δ₁ * Δ₂ * B| + |Δ₂ ^ 2 * C| := by
    linarith [abs_add_le (Δ₁ ^ 2 * A + 2 * Δ₁ * Δ₂ * B) (Δ₂ ^ 2 * C),
      abs_add_le (Δ₁ ^ 2 * A) (2 * Δ₁ * Δ₂ * B)]
  have h1 : |Δ₁ ^ 2 * A| ≤ |Δ₁| ^ 2 * M := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left hA (sq_nonneg |Δ₁|)
  have h2 : |2 * Δ₁ * Δ₂ * B| ≤ 2 * |Δ₁| * |Δ₂| * M := by
    rw [show |2 * Δ₁ * Δ₂ * B| = (2 * |Δ₁| * |Δ₂|) * |B| by simp only [abs_mul, Nat.abs_ofNat]]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have h3 : |Δ₂ ^ 2 * C| ≤ |Δ₂| ^ 2 * M := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left hC (sq_nonneg |Δ₂|)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- Uniform quadratic bound on the first-order Taylor remainder over the closed unit square: if `M`
bounds $|f''_{x^2}|$, $|f''_{xy}|$, and $|f''_{y^2}|$ on `unitInterval × unitInterval`, then the
first-order Taylor error is bounded by $\frac{M}{2} (|\Delta_1| + |\Delta_2|)^2$. -/
theorem abs_taylor1_remainder_unitSquare_le {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval)) {M : ℝ}
    (hM : ∀ p : unitInterval × unitInterval,
      |iteratedDerivWithin 2 (fun s ↦ f (s, p.2)) unitInterval p.1| ≤ M ∧
      |derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p.1)
        unitInterval p.2| ≤ M ∧
      |iteratedDerivWithin 2 (fun t ↦ f (p.1, t)) unitInterval p.2| ≤ M)
    (u v : unitInterval × unitInterval) :
    let Δ₁ : ℝ := (v.1 : ℝ) - u.1
    let Δ₂ : ℝ := (v.2 : ℝ) - u.2
    |f (v.1, v.2) - f (u.1, u.2) -
        Δ₁ * derivWithin (fun s ↦ f (s, u.2)) unitInterval u.1 -
        Δ₂ * derivWithin (fun t ↦ f (u.1, t)) unitInterval u.2| ≤
      M / 2 * (|Δ₁| + |Δ₂|) ^ 2 := by
  intro Δ₁ Δ₂
  obtain ⟨w, -, hw_eq⟩ := exists_lagrange_remainder_unitSquare hf u v
  obtain ⟨hXX, hXY, hYY⟩ := hM w
  rw [hw_eq]
  exact abs_half_quadratic_le_add_sq hXX hXY hYY

private lemma abs_quadratic_form_le_of_bounds {δ₁ δ₂ a b c K : ℝ}
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K) :
    |1 / 2 * (δ₁ ^ 2 * a + 2 * δ₁ * δ₂ * b + δ₂ ^ 2 * c)| ≤ K * (δ₁ ^ 2 + δ₂ ^ 2) := by
  have hK : 0 ≤ K := (abs_nonneg a).trans ha
  have h2ab : 2 * |δ₁| * |δ₂| ≤ δ₁ ^ 2 + δ₂ ^ 2 := by
    nlinarith [sq_nonneg (|δ₁| - |δ₂|), sq_abs δ₁, sq_abs δ₂]
  have h := abs_half_quadratic_le_add_sq (Δ₁ := δ₁) (Δ₂ := δ₂) ha hb hc
  refine h.trans ?_
  have hsq : (|δ₁| + |δ₂|) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂ ^ 2) := by
    nlinarith [sq_abs δ₁, sq_abs δ₂, h2ab]
  nlinarith

private lemma max_abs_lt_of_sq_add_sq_lt {δ₁ δ₂ η : ℝ} (hη : 0 ≤ η) (h : δ₁ ^ 2 + δ₂ ^ 2 < η ^ 2) :
    max |δ₁| |δ₂| < η := by
  refine max_lt ?_ ?_
  · by_contra! hle
    nlinarith [sq_abs δ₁, sq_nonneg δ₂, mul_self_le_mul_self hη hle]
  · by_contra! hle
    nlinarith [sq_abs δ₂, sq_nonneg δ₁, mul_self_le_mul_self hη hle]

private lemma two_mul_sq_add_sq_le_quartic {δ₁ δ₂ η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hge : η ^ 2 ≤ δ₁ ^ 2 + δ₂ ^ 2) :
    2 * M * (δ₁ ^ 2 + δ₂ ^ 2) ≤ (4 * M / η ^ 2) * (δ₁ ^ 4 + δ₂ ^ 4) := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hdom : δ₁ ^ 2 + δ₂ ^ 2 ≤ 2 * (δ₁ ^ 4 + δ₂ ^ 4) / η ^ 2 := by
    rw [le_div_iff₀ hη2]
    nlinarith [sq_nonneg (δ₁ ^ 2 - δ₂ ^ 2), sq_nonneg δ₁, sq_nonneg δ₂]
  have hm := mul_le_mul_of_nonneg_left hdom (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
  refine hm.trans_eq ?_
  ring

/-- Quartic-localized second-order Taylor error bound on the closed unit square: for any
$f \in C^2([0, 1]^2)$, basepoint `p₀ : unitInterval × unitInterval`, and `ε > 0`, there exists
`C ≥ 0` bounding the second-order Taylor remainder globally on `unitInterval × unitInterval` by
`ε * (δ₁ ^ 2 + δ₂ ^ 2) + C * (δ₁ ^ 4 + δ₂ ^ 4)`. -/
theorem forall_eps_exists_taylor2_bound_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval))
    (p₀ : unitInterval × unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : unitInterval × unitInterval,
      let δ₁ : ℝ := (p.1 : ℝ) - p₀.1
      let δ₂ : ℝ := (p.2 : ℝ) - p₀.2
      |f (p.1, p.2) - f (p₀.1, p₀.2) -
          δ₁ * derivWithin (fun s ↦ f (s, p₀.2)) unitInterval p₀.1 -
          δ₂ * derivWithin (fun t ↦ f (p₀.1, t)) unitInterval p₀.2 -
          1 / 2 * δ₁ ^ 2 * iteratedDerivWithin 2 (fun s ↦ f (s, p₀.2)) unitInterval p₀.1 -
          δ₁ * δ₂ *
            derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p₀.1)
              unitInterval p₀.2 -
          1 / 2 * δ₂ ^ 2 * iteratedDerivWithin 2 (fun t ↦ f (p₀.1, t)) unitInterval p₀.2| ≤
        ε * (δ₁ ^ 2 + δ₂ ^ 2) + C * (δ₁ ^ 4 + δ₂ ^ 4) := by
  have hosc_cont : Continuous (fun q : unitInterval × unitInterval ↦
      max |iteratedDerivWithin 2 (fun s ↦ f (s, q.2)) unitInterval q.1 -
            iteratedDerivWithin 2 (fun s ↦ f (s, p₀.2)) unitInterval p₀.1|
        (max |derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval q.1)
                unitInterval q.2 -
              derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p₀.1)
                unitInterval p₀.2|
          |iteratedDerivWithin 2 (fun t ↦ f (q.1, t)) unitInterval q.2 -
            iteratedDerivWithin 2 (fun t ↦ f (p₀.1, t)) unitInterval p₀.2|)) :=
    ((continuous_partialXX hf).sub continuous_const).abs.max
      (((continuous_partialXY hf).sub continuous_const).abs.max
        ((continuous_partialYY hf).sub continuous_const).abs)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hosc_cont.continuousAt ε hε
  obtain ⟨M, hM_nonneg, hM⟩ := exists_second_partials_bound_unitSquare hf
  refine ⟨4 * M / η ^ 2, div_nonneg (mul_nonneg (by norm_num) hM_nonneg) (sq_nonneg η), fun p ↦ ?_⟩
  intro δ₁ δ₂
  obtain ⟨w, hw_seg, hw_eq⟩ := exists_lagrange_remainder_unitSquare hf p₀ p
  have hrem_id :
      f (p.1, p.2) - f (p₀.1, p₀.2) -
          δ₁ * derivWithin (fun s ↦ f (s, p₀.2)) unitInterval p₀.1 -
          δ₂ * derivWithin (fun t ↦ f (p₀.1, t)) unitInterval p₀.2 -
          1 / 2 * δ₁ ^ 2 * iteratedDerivWithin 2 (fun s ↦ f (s, p₀.2)) unitInterval p₀.1 -
          δ₁ * δ₂ *
            derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p₀.1)
              unitInterval p₀.2 -
          1 / 2 * δ₂ ^ 2 * iteratedDerivWithin 2 (fun t ↦ f (p₀.1, t)) unitInterval p₀.2 =
        1 / 2 * (δ₁ ^ 2 * (iteratedDerivWithin 2 (fun s ↦ f (s, w.2)) unitInterval w.1 -
            iteratedDerivWithin 2 (fun s ↦ f (s, p₀.2)) unitInterval p₀.1) +
          2 * δ₁ * δ₂ *
            (derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval w.1)
              unitInterval w.2 -
            derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p₀.1)
              unitInterval p₀.2) +
          δ₂ ^ 2 * (iteratedDerivWithin 2 (fun t ↦ f (w.1, t)) unitInterval w.2 -
            iteratedDerivWithin 2 (fun t ↦ f (p₀.1, t)) unitInterval p₀.2)) := by
    linarith [hw_eq]
  rw [hrem_id]
  by_cases hsmall : δ₁ ^ 2 + δ₂ ^ 2 < η ^ 2
  · have hdist_w : dist w p₀ < η :=
      (dist_le_max_abs_of_mem_segment p₀ p w hw_seg).trans_lt
        (max_abs_lt_of_sq_add_sq_lt hη_pos.le hsmall)
    have hd := hη hdist_w
    simp only [sub_self, abs_zero, max_self, Real.dist_eq, sub_zero] at hd
    rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))] at hd
    have hq := abs_quadratic_form_le_of_bounds (δ₁ := δ₁) (δ₂ := δ₂)
      ((le_max_left _ _).trans hd.le)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hd.le)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hd.le)
    have hpos4 : 0 ≤ (4 * M / η ^ 2) * (δ₁ ^ 4 + δ₂ ^ 4) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hM_nonneg) (sq_nonneg η)) (by positivity)
    exact hq.trans (le_add_of_nonneg_right hpos4)
  · push Not at hsmall
    obtain ⟨hXX_w, hXY_w, hYY_w⟩ := hM w
    obtain ⟨hXX_0, hXY_0, hYY_0⟩ := hM p₀
    have ha : |iteratedDerivWithin 2 (fun s ↦ f (s, w.2)) unitInterval w.1 -
        iteratedDerivWithin 2 (fun s ↦ f (s, p₀.2)) unitInterval p₀.1| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith)
    have hb : |derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval w.1)
          unitInterval w.2 -
        derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p₀.1)
          unitInterval p₀.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith)
    have hc : |iteratedDerivWithin 2 (fun t ↦ f (w.1, t)) unitInterval w.2 -
        iteratedDerivWithin 2 (fun t ↦ f (p₀.1, t)) unitInterval p₀.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith)
    have hq := (abs_quadratic_form_le_of_bounds (δ₁ := δ₁) (δ₂ := δ₂) ha hb hc).trans
      (two_mul_sq_add_sq_le_quartic hη_pos hM_nonneg hsmall)
    exact hq.trans (le_add_of_nonneg_left (mul_nonneg hε.le (by positivity)))

/-- Non-vacuity witness on `unitInterval × unitInterval`: there exists a genuinely coupled bivariate
function $f \in C^2([0, 1]^2)$ with simultaneously nonvanishing pure and mixed second partial
derivatives at an interior point of the unit square. -/
theorem exists_nontrivial_c2_unitSquare_witness :
    ∃ (f : ℝ × ℝ → ℝ) (p : unitInterval × unitInterval),
      ContDiffOn ℝ 2 f (unitInterval ×ˢ unitInterval) ∧
      iteratedDerivWithin 2 (fun s ↦ f (s, p.2)) unitInterval p.1 ≠ 0 ∧
      derivWithin (fun t ↦ derivWithin (fun s ↦ f (s, t)) unitInterval p.1) unitInterval p.2 ≠ 0 ∧
      iteratedDerivWithin 2 (fun t ↦ f (p.1, t)) unitInterval p.2 ≠ 0 := by
  let f : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  refine ⟨f, (half, half), hf.contDiffOn, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_two_slice_fst_of_contDiff hf half half, iteratedDeriv_succ,
      iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦ f (s, half)) = fun x ↦ 2 * x + (half : ℝ) := by
      ext x; dsimp [f]
      have h : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s * (half : ℝ) + (half : ℝ) ^ 2)
          ((2 : ℕ) * x ^ (2 - 1) * 1 + 1 * (half : ℝ)) x :=
        (((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).mul_const _)).add_const _
      rw [h.deriv]; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x + (half : ℝ)) (2 * 1) half :=
      ((hasDerivAt_id' (half : ℝ)).const_mul 2).add_const (half : ℝ)
    rw [hd1, hd2.deriv]; norm_num
  · rw [derivWithin_mixed_slice_of_contDiff hf half half]
    have hd1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (s, t)) half) = fun t ↦ 2 * (half : ℝ) + t := by
      ext t; dsimp [f]
      have h : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s * t + t ^ 2)
          ((2 : ℕ) * (half : ℝ) ^ (2 - 1) * 1 + 1 * t) half :=
        (((hasDerivAt_id' (half : ℝ)).pow 2).add ((hasDerivAt_id' _).mul_const t)).add_const _
      rw [h.deriv]; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (half : ℝ) + t) 1 half :=
      (hasDerivAt_id' (half : ℝ)).const_add (2 * (half : ℝ))
    rw [hd1, hd2.deriv]; norm_num
  · rw [iteratedDerivWithin_two_slice_snd_of_contDiff hf half half, iteratedDeriv_succ,
      iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ ↦ f (half, t)) = fun y ↦ (half : ℝ) + 2 * y := by
      ext y; dsimp [f]
      have h : HasDerivAt (fun t : ℝ ↦ (half : ℝ) ^ 2 + (half : ℝ) * t + t ^ 2)
          ((half : ℝ) * 1 + (2 : ℕ) * y ^ (2 - 1) * 1) y :=
        (((hasDerivAt_id' y).const_mul _).const_add _).add ((hasDerivAt_id' y).pow 2)
      rw [h.deriv]; ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ (half : ℝ) + 2 * y) (2 * 1) half :=
      ((hasDerivAt_id' (half : ℝ)).const_mul 2).const_add (half : ℝ)
    rw [hd1, hd2.deriv]; norm_num

end Papers.arxiv_2301_01280
