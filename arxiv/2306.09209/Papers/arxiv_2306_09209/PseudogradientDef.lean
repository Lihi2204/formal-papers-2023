module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v1), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2306_09209.BayesianGame
public import Papers.arxiv_2306_09209.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudogradient Operator, Tight Budget Simplex, and Two-User Riesz Gradient

This module formalizes Definition 2 (`\label{eq:11}`) and the two-user weighted pseudogradient
(`\label{eq:13}`–`\label{eq:14}`, lines 127–197) from Section III-A of Rashid, Haddad, and Shah
(`arXiv:2306.09209v1`):

1. **EuclideanSpace bridge and positive weighted pseudogradient (`\label{eq:11}`)**:
   `lpStrategySet`, `budgetSimplexSet`, `posWeightedPseudogradient` linked to
   `GameTheory.weightedNegPseudogradient`, positive-scalar weight invariance
   `isDiagonallyStrictlyConcaveOn_const_iff` for $\lambda = c^+ \mathbf{1}$ ($c^+ > 0$), and
   Rosen's symmetrized-Jacobian negative-definiteness criterion
   `isDiagonallyStrictlyConcaveOn_of_negDef_jac`.
2. **Two-user weighted utility sum and Riesz gradient (`\label{eq:13}`–`\label{eq:14}`)**:
   `weightedAvgUtilitySum`, `twoUserPosWeightedPseudogradient`,
   `hasGradientAt_twoUserDegradedAvgUtility_lp`, and
   `twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient`.

## Main declarations

- `lpStrategySet`, `budgetSimplexSet`, `posWeightedPseudogradient`,
  `isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg`,
  `isDiagonallyStrictlyConcaveOn_const_iff`, `isDiagonallyStrictlyConcaveOn_of_negDef_jac`.
- `weightedAvgUtilitySum`, `twoUserPosWeightedPseudogradient`,
  `hasGradientAt_twoUserDegradedAvgUtility_lp`,
  `twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v1`, Section III-A):
- `\label{eq:11}` (Definition 2, lines 127–140): `posWeightedPseudogradient`,
  `isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg`,
  `isDiagonallyStrictlyConcaveOn_of_negDef_jac`.
- `\label{eq:13}`–`\label{eq:14}` (lines 151–167, 187–197): `weightedAvgUtilitySum`,
  `twoUserPosWeightedPseudogradient`, `hasGradientAt_twoUserDegradedAvgUtility_lp`,
  `twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient`.
-/

public section

namespace Papers.arxiv_2306_09209

open GameTheory Set

/-! ### 1. EuclideanSpace bridge and positive weighted pseudogradient (`\label{eq:11}`) -/

section EuclideanBridgeAndPseudogradient

/-- Lift a strategy subset `S : Set (M → ℝ)` into `EuclideanSpace ℝ M` via `WithLp.ofLp`. -/
def lpStrategySet {M : Type*} (S : Set (M → ℝ)) : Set (EuclideanSpace ℝ M) :=
  WithLp.ofLp ⁻¹' S

/-- Definitional equality for `lpStrategySet`. -/
theorem lpStrategySet_def {M : Type*} (S : Set (M → ℝ)) :
    lpStrategySet S = WithLp.ofLp ⁻¹' S := by rfl

/-- Membership characterization for `lpStrategySet`. -/
@[simp, grind =]
theorem mem_lpStrategySet_iff {M : Type*} {S : Set (M → ℝ)} {P : EuclideanSpace ℝ M} :
    P ∈ lpStrategySet S ↔ WithLp.ofLp P ∈ S := Iff.rfl

/-- `lpStrategySet S` is nonempty whenever `S` is nonempty. -/
theorem nonempty_lpStrategySet {M : Type*} {S : Set (M → ℝ)} (hne : S.Nonempty) :
    (lpStrategySet S).Nonempty := ⟨WithLp.toLp 2 hne.some, hne.some_mem⟩

/-- `lpStrategySet S` is convex whenever `S` is convex. -/
theorem convex_lpStrategySet {M : Type*} {S : Set (M → ℝ)} (hconv : Convex ℝ S) :
    Convex ℝ (lpStrategySet S) := fun _ hx _ hy _ _ ha hb hab ↦ hconv hx hy ha hb hab

/-- `lpStrategySet S` is closed in `EuclideanSpace ℝ M` whenever `S` is closed. -/
theorem isClosed_lpStrategySet {M : Type*} {S : Set (M → ℝ)} (hclosed : IsClosed S) :
    IsClosed (lpStrategySet S) := hclosed.preimage (PiLp.continuous_ofLp 2 (fun _ : M ↦ ℝ))

/-- `lpStrategySet S` is compact in `EuclideanSpace ℝ M` whenever `S` is compact. -/
theorem isCompact_lpStrategySet {M : Type*} {S : Set (M → ℝ)}
    (hcomp : IsCompact S) : IsCompact (lpStrategySet S) := by
  have himg : WithLp.toLp 2 '' S = lpStrategySet S := by
    ext P; simp only [Set.mem_image, mem_lpStrategySet_iff]
    exact ⟨fun ⟨y, hy, hyP⟩ ↦ hyP ▸ hy, fun hP ↦ ⟨WithLp.ofLp P, hP, WithLp.toLp_ofLp 2 P⟩⟩
  rw [← himg]; exact hcomp.image (PiLp.continuous_toLp 2 (fun _ : M ↦ ℝ))

variable {M : Type*} [Fintype M]

/-- Tight average-power budget simplex $\{P \mid (\forall i, 0 \le P_i) \land \sum_i \gamma_i P_i =
\overline{P}\}$. -/
def budgetSimplexSet (gamma : M → ℝ) (pBar : ℝ) : Set (M → ℝ) :=
  {P | (∀ i, 0 ≤ P i) ∧ ∑ i, gamma i * P i = pBar}

/-- Definitional equality for `budgetSimplexSet`. -/
theorem budgetSimplexSet_def (gamma : M → ℝ) (pBar : ℝ) :
    budgetSimplexSet gamma pBar = {P | (∀ i, 0 ≤ P i) ∧ ∑ i, gamma i * P i = pBar} := by rfl

/-- Membership characterization for `budgetSimplexSet`. -/
@[simp, grind =]
theorem mem_budgetSimplexSet_iff {gamma : M → ℝ} {pBar : ℝ} {P : M → ℝ} :
    P ∈ budgetSimplexSet gamma pBar ↔ (∀ i, 0 ≤ P i) ∧ ∑ i, gamma i * P i = pBar := Iff.rfl

/-- Every strategy in `budgetSimplexSet gamma pBar` belongs to `avgPowerStrategySet gamma pBar`. -/
theorem budgetSimplexSet_subset_avgPowerStrategySet (gamma : M → ℝ) (pBar : ℝ) :
    budgetSimplexSet gamma pBar ⊆ avgPowerStrategySet gamma pBar := fun _ hP ↦ ⟨hP.1, hP.2.le⟩

/-- `budgetSimplexSet gamma pBar` is nonempty when `M` is nonempty, `0 < gamma i`, and
`0 ≤ pBar`. -/
theorem nonempty_budgetSimplexSet [Nonempty M] {gamma : M → ℝ} (hgamma : ∀ i, 0 < gamma i)
    {pBar : ℝ} (hp : 0 ≤ pBar) : (budgetSimplexSet gamma pBar).Nonempty := by
  classical
  let i₀ : M := Classical.arbitrary M
  refine ⟨fun i ↦ if i = i₀ then pBar / gamma i₀ else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg hp (hgamma i₀).le
    · exact le_rfl
  · rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]; exact mul_div_cancel₀ _ (hgamma i₀).ne'
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- `budgetSimplexSet gamma pBar` is convex over `ℝ`. -/
theorem convex_budgetSimplexSet (gamma : M → ℝ) (pBar : ℝ) :
    Convex ℝ (budgetSimplexSet gamma pBar) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hP₁.1 i)) (mul_nonneg hb (hP₂.1 i)), ?_⟩
  have hsum : (∑ i, gamma i * (a * P₁ i + b * P₂ i)) =
      a * (∑ i, gamma i * P₁ i) + b * (∑ i, gamma i * P₂ i) := by
    simp_rw [mul_add, ← mul_assoc, mul_comm (gamma _) a, mul_comm (gamma _) b, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, hP₁.2, hP₂.2]; linear_combination pBar * hab

private lemma continuous_sum_apply {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]; exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `budgetSimplexSet gamma pBar` is closed in `M → ℝ`. -/
theorem isClosed_budgetSimplexSet (gamma : M → ℝ) (pBar : ℝ) :
    IsClosed (budgetSimplexSet gamma pBar) := by
  have heq : budgetSimplexSet gamma pBar =
      (⋂ i : M, {P : M → ℝ | 0 ≤ P i}) ∩ {P : M → ℝ | ∑ i, gamma i * P i = pBar} := by
    ext P; simp [budgetSimplexSet_def]
  rw [heq]
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (continuous_sum_apply Finset.univ _ fun i _ ↦
      continuous_const.mul (continuous_apply i)) continuous_const)

/-- When every `gamma i > 0`, `budgetSimplexSet gamma pBar` is compact in `M → ℝ`. -/
theorem isCompact_budgetSimplexSet {gamma : M → ℝ} (hgamma : ∀ i, 0 < gamma i) (pBar : ℝ) :
    IsCompact (budgetSimplexSet gamma pBar) :=
  (isCompact_avgPowerStrategySet hgamma pBar).of_isClosed_subset
    (isClosed_budgetSimplexSet gamma pBar) (budgetSimplexSet_subset_avgPowerStrategySet gamma pBar)

/-- Positive `r`-weighted pseudogradient operator on `PiLp 2 E` (`\label{eq:11}`). -/
noncomputable def posWeightedPseudogradient {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (r : ι → ℝ) (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦
    r i • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))

/-- Definitional equality for `posWeightedPseudogradient`. -/
theorem posWeightedPseudogradient_def {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (r : ι → ℝ) (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) :
    posWeightedPseudogradient r u x = WithLp.toLp 2 (fun i ↦
      r i • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) := by rfl

/-- Coordinatewise evaluation of `posWeightedPseudogradient`. -/
@[simp, grind =]
theorem posWeightedPseudogradient_apply {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (r : ι → ℝ) (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) (i : ι) :
    posWeightedPseudogradient r u x i =
      r i • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i) := by rfl

/-- `posWeightedPseudogradient` is the negation of `GameTheory.weightedNegPseudogradient`. -/
theorem posWeightedPseudogradient_eq_neg_weightedNegPseudogradient
    {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (r : ι → ℝ) (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) :
    posWeightedPseudogradient r u x = -GameTheory.weightedNegPseudogradient r u x := by
  ext i
  simp [posWeightedPseudogradient_apply, GameTheory.weightedNegPseudogradient_apply, neg_smul]

/-- Characterization of `IsDiagonallyStrictlyConcaveOn` via strict decrease of
`posWeightedPseudogradient` (`\label{eq:11}`). -/
theorem isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg
    {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {r : ι → ℝ} {u : ι → (∀ j, E j) → ℝ} :
    GameTheory.IsDiagonallyStrictlyConcaveOn S r u ↔
      ∀ x ∈ GameTheory.piLpStrategySet S, ∀ y ∈ GameTheory.piLpStrategySet S, x ≠ y →
        inner ℝ (posWeightedPseudogradient r u x - posWeightedPseudogradient r u y)
          (x - y) < 0 := by
  rw [GameTheory.isDiagonallyStrictlyConcaveOn_iff, GameTheory.isStrictlyMonotoneOperatorOn_iff]
  refine forall₅_congr fun x _ y _ _ ↦ ?_
  have hneg : GameTheory.weightedNegPseudogradient r u x -
      GameTheory.weightedNegPseudogradient r u y =
      -(posWeightedPseudogradient r u x - posWeightedPseudogradient r u y) := by
    rw [posWeightedPseudogradient_eq_neg_weightedNegPseudogradient,
      posWeightedPseudogradient_eq_neg_weightedNegPseudogradient]; abel
  rw [hneg, inner_neg_left, lt_neg, neg_zero]

/-- Positive uniform scaling invariance: for any positive scalar $c^+ > 0$, diagonal strict
concavity with weights $\lambda = c^+ \mathbf{1}$ is equivalent to diagonal strict concavity with
unit weights $\mathbf{1}$ (Lemma 1, line 141). -/
theorem isDiagonallyStrictlyConcaveOn_const_iff
    {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ} {c : ℝ} (hc : 0 < c) :
    GameTheory.IsDiagonallyStrictlyConcaveOn S (fun _ ↦ c) u ↔
      GameTheory.IsDiagonallyStrictlyConcaveOn S (fun _ ↦ 1) u := by
  rw [isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg,
    isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg]
  refine forall₅_congr fun x _ y _ _ ↦ ?_
  have hscale : posWeightedPseudogradient (fun _ ↦ c) u x -
      posWeightedPseudogradient (fun _ ↦ c) u y =
      c • (posWeightedPseudogradient (fun _ ↦ 1) u x -
        posWeightedPseudogradient (fun _ ↦ 1) u y) := by
    ext i
    simp [posWeightedPseudogradient_apply, smul_sub]
  rw [hscale, real_inner_smul_left]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Sufficient condition for diagonal strict concavity (`\label{eq:11}`, Definition 2,
lines 127–140): differentiability of `posWeightedPseudogradient r u` on convex `S` plus strict
negativity of `inner ℝ ((DG z + (DG z).adjoint) (y - x)) (y - x)` along segments yields
`IsDiagonallyStrictlyConcaveOn`. -/
theorem isDiagonallyStrictlyConcaveOn_of_negDef_jac
    {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} {r : ι → ℝ} {u : ι → (∀ j, E j) → ℝ}
    {DG : PiLp 2 E → (PiLp 2 E →L[ℝ] PiLp 2 E)}
    (hconv : ∀ i, Convex ℝ (S i))
    (hderiv : ∀ z ∈ GameTheory.piLpStrategySet S,
      HasFDerivAt (posWeightedPseudogradient r u) (DG z) z)
    (hneg : ∀ x ∈ GameTheory.piLpStrategySet S, ∀ y ∈ GameTheory.piLpStrategySet S, x ≠ y →
      ∀ z ∈ GameTheory.piLpStrategySet S,
        inner ℝ ((DG z + ContinuousLinearMap.adjoint (DG z)) (y - x)) (y - x) < 0) :
    GameTheory.IsDiagonallyStrictlyConcaveOn S r u := by
  rw [isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg]
  intro x hx y hy hxy
  have hpiConv := GameTheory.convex_piLpStrategySet hconv
  let z : ℝ → PiLp 2 E := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (posWeightedPseudogradient r u (z t)) (y - x)
  have hz_mem : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ GameTheory.piLpStrategySet S := fun t ht ↦ by
    have hcomb : z t = (1 - t) • x + t • y := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]; exact hpiConv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (DG (z t) (y - x)) (y - x)) t := fun t ht ↦ by
    have hz_d : HasDerivAt z (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have hG_d : HasDerivAt (fun s ↦ posWeightedPseudogradient r u (z s)) (DG (z t) (y - x)) t :=
      (hderiv (z t) (hz_mem t ht)).comp_hasDerivAt t hz_d
    simpa only [φ, inner_zero_right, zero_add] using
      HasDerivAt.inner (𝕜 := ℝ) (E := PiLp 2 E) hG_d (hasDerivAt_const t (y - x))
  have hφ_anti : StrictAntiOn φ (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hφ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have hsym : inner ℝ ((DG (z t) + ContinuousLinearMap.adjoint (DG (z t))) (y - x)) (y - x) =
        2 * inner ℝ (DG (z t) (y - x)) (y - x) := by
      rw [add_apply, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm (y - x) (DG (z t) (y - x))]; ring
    linarith [hneg x hx y hy hxy (z t) (hz_mem t ⟨ht.1.le, ht.2.le⟩)]
  have hlt := hφ_anti (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
  have hz0 : z 0 = x := by simp [z]
  have hz1 : z 1 = y := by simp [z]
  have hsub : φ 1 - φ 0 =
      inner ℝ (posWeightedPseudogradient r u x - posWeightedPseudogradient r u y) (x - y) := by
    dsimp only [φ]; rw [hz0, hz1, ← inner_sub_left]
    have h1 : posWeightedPseudogradient r u y - posWeightedPseudogradient r u x =
        -(posWeightedPseudogradient r u x - posWeightedPseudogradient r u y) := by abel
    have h2 : y - x = -(x - y) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  linarith

end EuclideanBridgeAndPseudogradient

/-! ### 2. Two-user weighted utility sum and Riesz gradient (`\label{eq:13}`–`\label{eq:14}`) -/

section TwoUserPseudogradient

/-- Weighted sum $f^u(\mathbf{P}, \lambda) = \sum_{k=1}^2 \lambda_k \overline{U}_k(\mathbf{P})$
of two-user degraded average secrecy utilities (`\label{eq:13}`). -/
noncomputable def weightedAvgUtilitySum {M : Type*} [Fintype M] (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (lam : Fin 2 → ℝ) (P : Fin 2 → M → ℝ) : ℝ :=
  ∑ k : Fin 2, lam k * twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k P

/-- Definitional equality for `weightedAvgUtilitySum`. -/
theorem weightedAvgUtilitySum_def {M : Type*} [Fintype M] (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (lam : Fin 2 → ℝ) (P : Fin 2 → M → ℝ) :
    weightedAvgUtilitySum sigmaSq gamma hGain gGain lam P =
      ∑ k : Fin 2, lam k * twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k P := by rfl

/-- Explicit two-user positive weighted pseudogradient `\label{eq:14}` (lines 187–197). -/
noncomputable def twoUserPosWeightedPseudogradient {M : Type*} [Fintype M] (sigmaSq : ℝ)
    (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) :=
  WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (fun i ↦
    r k * avgUtilityPartialDeriv sigmaSq gamma hGain gGain (fun j ↦ WithLp.ofLp (P j)) k i))

/-- Definitional equality for `twoUserPosWeightedPseudogradient`. -/
theorem twoUserPosWeightedPseudogradient_def {M : Type*} [Fintype M] (sigmaSq : ℝ)
    (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)) :
    twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r P =
      WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (fun i ↦ r k *
        avgUtilityPartialDeriv sigmaSq gamma hGain gGain (fun j ↦ WithLp.ofLp (P j)) k i)) := by rfl

/-- Coordinatewise evaluation of `twoUserPosWeightedPseudogradient`. -/
@[simp, grind =]
theorem twoUserPosWeightedPseudogradient_apply {M : Type*} [Fintype M] (sigmaSq : ℝ)
    (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)) (k : Fin 2) (i : M) :
    twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r P k i =
      r k * avgUtilityPartialDeriv sigmaSq gamma hGain gGain
        (fun j ↦ WithLp.ofLp (P j)) k i := by rfl

/-- Exact Riesz gradient of `twoUserDegradedAvgUtility` on `EuclideanSpace ℝ M`. -/
theorem hasGradientAt_twoUserDegradedAvgUtility_lp {M : Type*} [Fintype M] {sigmaSq : ℝ}
    {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {P : Fin 2 → EuclideanSpace ℝ M} {k : Fin 2}
    (hB : ∀ i j : M, 1 + effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j)
      (WithLp.ofLp (P (oppPlayer k)) j) * WithLp.ofLp (P k) i ≠ 0)
    (hE : ∀ i j : M, 1 + effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j)
      (WithLp.ofLp (P (oppPlayer k)) j) * WithLp.ofLp (P k) i ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ M ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain
        gGain k (fun j ↦ WithLp.ofLp (Function.update P k y j)))
      (WithLp.toLp 2 (fun i ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
        (fun j ↦ WithLp.ofLp (P j)) k i)) (P k) := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : EuclideanSpace ℝ M ↦
      twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (fun j ↦ WithLp.ofLp (Function.update P k y j))) =
      fun y : EuclideanSpace ℝ M ↦ ∑ j : M, ∑ i : M, gamma j * gamma i * degradedStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (EuclideanSpace.proj (𝕜 := ℝ) i y) := by
    ext y; simp only [twoUserDegradedAvgUtility_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k), EuclideanSpace.proj, PiLp.proj_apply]
  have hterm : ∀ j i : M, HasFDerivAt
      (fun y : EuclideanSpace ℝ M ↦ gamma j * gamma i * degradedStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (EuclideanSpace.proj (𝕜 := ℝ) i y))
      ((gamma j * gamma i * degradedStateSecrecyDeriv
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i)) • EuclideanSpace.proj (𝕜 := ℝ) i) (P k) := fun j i ↦
    (((hasDerivAt_degradedStateSecrecy (hB i j) (hE i j)).comp_hasFDerivAt (P k)
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).const_mul (gamma j * gamma i)).congr_fderiv
      (by ext v; simp [smul_eq_mul, mul_assoc])
  rw [hfun]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm j i).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj,
    PiLp.proj_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, avgUtilityPartialDeriv_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, mul_comm _ (WithLp.ofLp v i)]

/-- `twoUserPosWeightedPseudogradient` agrees with `posWeightedPseudogradient` for
`twoUserDegradedAvgUtility` whenever all denominators `1 + ζ P_{ki}` are nonzero. -/
theorem twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {r : Fin 2 → ℝ}
    {P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hB : ∀ k : Fin 2, ∀ i j : M, 1 + effectiveGain (hGain k i) sigmaSq
      (hGain (oppPlayer k) j) (WithLp.ofLp (P (oppPlayer k)) j) * WithLp.ofLp (P k) i ≠ 0)
    (hE : ∀ k : Fin 2, ∀ i j : M, 1 + effectiveGain (gGain k i) sigmaSq
      (gGain (oppPlayer k) j) (WithLp.ofLp (P (oppPlayer k)) j) * WithLp.ofLp (P k) i ≠ 0) :
    twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r P =
      posWeightedPseudogradient r (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain
        gGain k (fun j ↦ WithLp.ofLp (Q j))) P := by
  ext k i
  have hgrad := hasGradientAt_twoUserDegradedAvgUtility_lp (gamma := gamma) (hB k) (hE k)
  rw [twoUserPosWeightedPseudogradient_apply, posWeightedPseudogradient_apply, hgrad.gradient]; rfl

end TwoUserPseudogradient

end Papers.arxiv_2306_09209

end
