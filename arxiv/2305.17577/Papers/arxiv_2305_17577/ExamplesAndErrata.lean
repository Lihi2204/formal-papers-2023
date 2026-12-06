module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Deride, A. Jofré, R. T. Rockafellar,
   "Reaching an equilibrium of prices and holdings of goods through direct buying and selling",
   arXiv:2305.17577, https://arxiv.org/abs/2305.17577v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_17577.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Sequences

/-!
# Examples, Walrasian Comparison, and Counterexample for Bilateral Trading

Formalizes Section 5 and the Theorem 2 counterexample of J. Deride, A. Jofré, and
R. T. Rockafellar, *"Reaching an equilibrium of prices and holdings of goods through direct
buying and selling"* (`arXiv:2305.17577v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `cobbDouglasUtility`, `cobbDouglasLogLin`, `cobbDouglasUtility_partialDeriv`,
  `cobbDouglasUtility_priceThreshold`, `cobbDouglasUtility_isAdmissibleUtility`: Cobb-Douglas
  utility family `(5.2)` and verification of all Section 2 utility assumptions `(2.4)–(2.6)` on
  `ℝ^{n+1}_{++}`.
- `walrasNormalizedExponents`, `IsWalrasCobbDouglasSolution`, `walrasEquilibriumHoldings`,
  `walrasCobbDouglas_totalSupply`, `walrasCobbDouglas_isPriceHoldingsEquilibrium`: the Walrasian
  Cobb-Douglas linear system `(5.3)` and verification that its induced holdings and
  money-denominated prices form a market-clearing price-holdings equilibrium.
- `example1Exponents`, `example1InitHoldings`, `example1_joint_hypotheses`, `example2Exponents`,
  `example2InitHoldings`, `example2_joint_hypotheses`, `example2_walras_solution_exists`:
  concrete instantiations of Example 1 (`m = 5`, `n = 9`, Table 1) and Example 2 (`m = 3`,
  `n = 2`, Table 3) verifying joint satisfiability, trade availability, and the exact rational
  Walrasian equilibrium of Example 2.
- `theorem2_unamended_counterexample`: genuine-carrier counterexample at `x = x₀` showing that
  the symmetric lower bound `μ δ_{ij}^2` in unamended Eq. `(4.2)` of Theorem 2 fails uniformly
  as the buyer's premium `δ_{1,1} = δ_2 / 2 → 0^+` while `δ_{0,1} = 1 - δ_2` stays bounded away
  from zero.
- `separableQuadUtility`, `separableQuadUtility_contDiffOn`,
  `separableQuadUtility_partialDeriv_pos`, `separableQuadUtility_concaveOn`,
  `separableQuadUtility_priceThreshold`, `separableQuadUtility_sellUtility_eq`,
  `separableQuadUtility_buyUtility_eq`, `example3_boundary_stagnation_mechanism`,
  `example3_boundary_satisfies_equilibrium_threshold`: separable quadratic utility family
  `(5.4)–(5.9)` in Example 3 and the zero-holding boundary stagnation and threshold mechanisms
  when `(4.1)` is relaxed.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2305_17577

/-! ### 1. Cobb-Douglas Utility Family (`Eq. (5.2)`) -/

/-- Cobb-Douglas utility function `u(x) = ∏_{j=0}^n x_j^{β_j}` in Eq. `(5.2)`. -/
@[nolint defsWithUnderscore]
noncomputable def cobbDouglasUtility {n : ℕ} (β : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∏ j : Fin (n + 1), (x.ofLp j) ^ (β j)

theorem cobbDouglasUtility_def {n : ℕ} (β : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cobbDouglasUtility β x = ∏ j : Fin (n + 1), (x.ofLp j) ^ (β j) := by rfl

@[simp]
theorem cobbDouglasUtility_apply {n : ℕ} (β : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cobbDouglasUtility β x = ∏ j : Fin (n + 1), (x.ofLp j) ^ (β j) := by rfl

/-- On `ℝ^{n+1}_{++}`, any Cobb-Douglas utility is strictly positive. -/
theorem cobbDouglasUtility_pos {n : ℕ} (β : Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n) :
    0 < cobbDouglasUtility β x := by
  simp only [mem_positiveOrthant_iff] at hx
  rw [cobbDouglasUtility_def]
  exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx j) (β j)

private lemma essentialOrthant_univ (n : ℕ) :
    essentialOrthant (Set.univ : Set (Fin (n + 1))) = positiveOrthant n := by
  ext x
  simp only [mem_essentialOrthant_iff, mem_positiveOrthant_iff, Set.mem_univ, forall_true_left]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ (h j).le, h⟩⟩

/-- Logarithmic-linear derivative functional `v ↦ ∑_{j=0}^n (β_j / x_j) v_j` for Cobb-Douglas
utilities on `ℝ^{n+1}_{++}`. -/
@[nolint defsWithUnderscore]
noncomputable def cobbDouglasLogLin {n : ℕ} (β : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  ∑ j : Fin (n + 1), (β j / x.ofLp j) • (PiLp.proj 2 (fun _ : Fin (n + 1) ↦ ℝ) j)

theorem cobbDouglasLogLin_def {n : ℕ} (β : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cobbDouglasLogLin β x =
      ∑ j : Fin (n + 1), (β j / x.ofLp j) • (PiLp.proj 2 (fun _ : Fin (n + 1) ↦ ℝ) j) := by
  rfl

@[simp]
theorem cobbDouglasLogLin_apply {n : ℕ} (β : Fin (n + 1) → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    cobbDouglasLogLin β x v = ∑ j : Fin (n + 1), β j * v.ofLp j / x.ofLp j := by
  simp only [cobbDouglasLogLin_def, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hasFDerivAt_prod_rpow {n : ℕ} (β : Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n)
    (s : Finset (Fin (n + 1))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ s, (y.ofLp j) ^ (β j))
      ((∏ j ∈ s, (x.ofLp j) ^ (β j)) •
        ∑ j ∈ s, (β j / x.ofLp j) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j))
      x := by
  simp only [mem_positiveOrthant_iff] at hx
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have ha_pos : 0 < x.ofLp a := hx a
    have ha_ne : x.ofLp a ≠ 0 := ha_pos.ne'
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y.ofLp a)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) a) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) a).hasFDerivAt
    have hrpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (y.ofLp a) ^ (β a))
        ((β a * (x.ofLp a) ^ (β a - 1)) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) a)) x :=
      hproj.rpow_const (Or.inl ha_ne)
    have hmul := hrpow.mul ih
    have hsimp :
        ((fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (y.ofLp a) ^ (β a)) *
          fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ s, (y.ofLp j) ^ (β j)) =
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ insert a s, (y.ofLp j) ^ (β j)) := by
      funext y
      exact (Finset.prod_insert (f := fun j ↦ (y.ofLp j) ^ (β j)) ha).symm
    rw [hsimp] at hmul
    convert hmul using 1
    ext v
    rw [Finset.prod_insert (f := fun j ↦ (x.ofLp j) ^ (β j)) ha, Finset.sum_insert ha]
    simp only [add_apply, smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul]
    have hpow_sub : (x.ofLp a) ^ (β a - 1) = (x.ofLp a) ^ (β a) / x.ofLp a := by
      rw [Real.rpow_sub ha_pos, Real.rpow_one]
    rw [hpow_sub]
    ring

/-- Fréchet derivative of a Cobb-Douglas utility on `ℝ^{n+1}_{++}`. -/
theorem cobbDouglasUtility_hasFDerivAt {n : ℕ} (β : Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n) :
    HasFDerivAt (cobbDouglasUtility β)
      (cobbDouglasUtility β x • cobbDouglasLogLin β x) x := by
  have heq : cobbDouglasUtility β =
      fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ Finset.univ, (y.ofLp j) ^ (β j) :=
    funext (cobbDouglasUtility_def β)
  rw [cobbDouglasUtility_def, cobbDouglasLogLin_def, heq]
  exact hasFDerivAt_prod_rpow β hx Finset.univ

/-- Partial marginal utility `∂u/∂x_j(x) = (β_j / x_j) u(x)` for Cobb-Douglas utilities on
`ℝ^{n+1}_{++}`. -/
theorem cobbDouglasUtility_partialDeriv {n : ℕ} (β : Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n) (j : Fin (n + 1)) :
    partialDeriv (cobbDouglasUtility β) x j = (β j / x.ofLp j) * cobbDouglasUtility β x := by
  rw [partialDeriv_def, (cobbDouglasUtility_hasFDerivAt β hx).fderiv]
  simp only [smul_apply, cobbDouglasLogLin_apply, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    ring
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Price threshold `p_{ij}(x_i) = (β_j / β_0) (x_{i0} / x_{ij})` in Eq. `(2.8)` for
Cobb-Douglas utilities on `ℝ^{n+1}_{++}`. -/
theorem cobbDouglasUtility_priceThreshold {n : ℕ} (β : Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n)
    (hβ₀ : β 0 ≠ 0) (j : Fin (n + 1)) :
    priceThreshold (cobbDouglasUtility β) x j = (β j / β 0) * (x.ofLp 0 / x.ofLp j) := by
  have hx' := mem_positiveOrthant_iff.mp hx
  rw [priceThreshold_def, cobbDouglasUtility_partialDeriv β hx j,
    cobbDouglasUtility_partialDeriv β hx 0]
  have hu : cobbDouglasUtility β x ≠ 0 := (cobbDouglasUtility_pos β hx).ne'
  have hx₀ : x.ofLp 0 ≠ 0 := (hx' 0).ne'
  have hxj : x.ofLp j ≠ 0 := (hx' j).ne'
  field_simp [hu, hx₀, hxj, hβ₀]

private lemma isOpen_positiveOrthant (n : ℕ) : IsOpen (positiveOrthant n) := by
  have heq : positiveOrthant n =
      ⋂ j : Fin (n + 1), {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x.ofLp j} := by
    ext x
    simp [mem_positiveOrthant_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j)

private lemma cobbDouglasUtility_contDiffOn {n : ℕ} (β : Fin (n + 1) → ℝ) :
    ContDiffOn ℝ 2 (cobbDouglasUtility β) (positiveOrthant n) := by
  have hprod : ∀ s : Finset (Fin (n + 1)),
      ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ s, (x.ofLp j) ^ (β j))
        (positiveOrthant n) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using contDiffOn_const (c := (1 : ℝ))
    | @insert a s ha ih =>
      have hcoord : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp a)
          (positiveOrthant n) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff).contDiffOn
      have hrpow : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (x.ofLp a) ^ (β a))
          (positiveOrthant n) :=
        hcoord.rpow_const_of_ne fun x hx ↦ ((mem_positiveOrthant_iff.mp hx) a).ne'
      have hmul := hrpow.mul ih
      have hsimp :
          (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (x.ofLp a) ^ (β a) * ∏ j ∈ s, (x.ofLp j) ^ (β j)) =
          (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ insert a s, (x.ofLp j) ^ (β j)) := by
        funext x
        exact (Finset.prod_insert (f := fun j ↦ (x.ofLp j) ^ (β j)) ha).symm
      rwa [hsimp] at hmul
  have heq : cobbDouglasUtility β =
      fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ j ∈ Finset.univ, (x.ofLp j) ^ (β j) := by
    funext x
    exact cobbDouglasUtility_def β x
  rw [heq]
  exact hprod Finset.univ

private lemma cobbDouglasUtility_concaveOn {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_sum : ∑ j : Fin (n + 1), β j < 1) :
    ConcaveOn ℝ (positiveOrthant n) (cobbDouglasUtility β) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [mem_positiveOrthant_iff] at hx hy ⊢
    intro j
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, hy j]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx j)) (mul_nonneg hb (hy j).le)
  · intro x hx y hy a b ha hb hab
    simp only [mem_positiveOrthant_iff] at hx hy
    have hxy_pos : ∀ j, 0 < a * x.ofLp j + b * y.ofLp j := fun j ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; simp [hab, hy j]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx j)) (mul_nonneg hb (hy j).le)
    let w : Option (Fin (n + 1)) → ℝ := fun o ↦
      match o with | some j => β j | none => 1 - ∑ j : Fin (n + 1), β j
    have hw_nonneg : ∀ o ∈ Finset.univ, 0 ≤ w o := fun o _ ↦ by
      cases o with | some j => exact (hβ_pos j).le | none => linarith
    have hw_sum : ∑ o ∈ Finset.univ, w o = 1 := by rw [Fintype.sum_option]; simp [w]
    let zx : Option (Fin (n + 1)) → ℝ := fun o ↦
      match o with | some j => x.ofLp j / (a * x.ofLp j + b * y.ofLp j) | none => 1
    let zy : Option (Fin (n + 1)) → ℝ := fun o ↦
      match o with | some j => y.ofLp j / (a * x.ofLp j + b * y.ofLp j) | none => 1
    have hzx_nonneg : ∀ o ∈ Finset.univ, 0 ≤ zx o := fun o _ ↦ by
      cases o with | some j => exact div_nonneg (hx j).le (hxy_pos j).le | none => exact zero_le_one
    have hzy_nonneg : ∀ o ∈ Finset.univ, 0 ≤ zy o := fun o _ ↦ by
      cases o with | some j => exact div_nonneg (hy j).le (hxy_pos j).le | none => exact zero_le_one
    have hamgm_x :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ w zx hw_nonneg hw_sum hzx_nonneg
    have hamgm_y :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ w zy hw_nonneg hw_sum hzy_nonneg
    rw [Fintype.prod_option, Fintype.sum_option] at hamgm_x hamgm_y
    simp only [w, zx, zy, Real.one_rpow, one_mul, mul_one] at hamgm_x hamgm_y
    have hcomb :
        a * (∏ j : Fin (n + 1), (x.ofLp j / (a * x.ofLp j + b * y.ofLp j)) ^ (β j)) +
          b * (∏ j : Fin (n + 1), (y.ofLp j / (a * x.ofLp j + b * y.ofLp j)) ^ (β j)) ≤ 1 := by
      have hterm : ∀ j : Fin (n + 1),
          a * (β j * (x.ofLp j / (a * x.ofLp j + b * y.ofLp j))) +
            b * (β j * (y.ofLp j / (a * x.ofLp j + b * y.ofLp j))) = β j := fun j ↦ by
        have hne := (hxy_pos j).ne'; field_simp [hne]
      have h1 :
          a * ((1 - ∑ j : Fin (n + 1), β j) +
            ∑ j : Fin (n + 1), β j * (x.ofLp j / (a * x.ofLp j + b * y.ofLp j))) +
          b * ((1 - ∑ j : Fin (n + 1), β j) +
            ∑ j : Fin (n + 1), β j * (y.ofLp j / (a * x.ofLp j + b * y.ofLp j))) = 1 := by
        simp only [mul_add, Finset.mul_sum]
        have hsum :
            ∑ j : Fin (n + 1), a * (β j * (x.ofLp j / (a * x.ofLp j + b * y.ofLp j))) +
              ∑ j : Fin (n + 1), b * (β j * (y.ofLp j / (a * x.ofLp j + b * y.ofLp j))) =
            ∑ j : Fin (n + 1), β j := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
        have h1' : a * (1 - ∑ j, β j) + b * (1 - ∑ j, β j) = 1 - ∑ j, β j := by
          rw [← add_mul, hab, one_mul]
        linarith
      nlinarith
    have hu_xy : 0 < cobbDouglasUtility β (a • x + b • y) := cobbDouglasUtility_pos β <| by
      simpa only [mem_positiveOrthant_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hxy_pos
    have hdiv_x :
        ∏ j : Fin (n + 1), (x.ofLp j / (a * x.ofLp j + b * y.ofLp j)) ^ (β j) =
          cobbDouglasUtility β x / cobbDouglasUtility β (a • x + b • y) := by
      simp only [cobbDouglasUtility_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact Real.div_rpow (hx j).le (hxy_pos j).le (β j)
    have hdiv_y :
        ∏ j : Fin (n + 1), (y.ofLp j / (a * x.ofLp j + b * y.ofLp j)) ^ (β j) =
          cobbDouglasUtility β y / cobbDouglasUtility β (a • x + b • y) := by
      simp only [cobbDouglasUtility_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact Real.div_rpow (hy j).le (hxy_pos j).le (β j)
    rw [hdiv_x, hdiv_y] at hcomb
    have hmul := mul_le_mul_of_nonneg_right hcomb hu_xy.le
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hu_xy.ne',
      mul_assoc, div_mul_cancel₀ _ hu_xy.ne', one_mul] at hmul
    exact hmul

/-- Second Fréchet quadratic form `D²u(x)[v, v]` for Cobb-Douglas utilities on `ℝ^{n+1}_{++}`. -/
theorem cobbDouglasUtility_secondFDeriv {n : ℕ} (β : Fin (n + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fderiv ℝ (cobbDouglasUtility β)) x v v =
      cobbDouglasUtility β x *
        ((∑ j : Fin (n + 1), β j * v.ofLp j / x.ofLp j) ^ 2 -
          ∑ j : Fin (n + 1), β j * (v.ofLp j / x.ofLp j) ^ 2) := by
  have hx' := mem_positiveOrthant_iff.mp hx
  have hev : fderiv ℝ (cobbDouglasUtility β) =ᶠ[𝓝 x]
      fun y ↦ cobbDouglasUtility β y • cobbDouglasLogLin β y := by
    filter_upwards [(isOpen_positiveOrthant n).mem_nhds hx] with y hy
    exact (cobbDouglasUtility_hasFDerivAt β hy).fderiv
  have hd1 : HasFDerivAt (cobbDouglasUtility β)
      (cobbDouglasUtility β x • cobbDouglasLogLin β x) x :=
    cobbDouglasUtility_hasFDerivAt β hx
  have hd2 : HasFDerivAt (cobbDouglasLogLin β)
      (∑ j : Fin (n + 1),
        (-(β j / (x.ofLp j) ^ 2) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)).smulRight
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)) x := by
    have hdj : ∀ j : Fin (n + 1),
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (β j / y.ofLp j) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j))
          ((-(β j / (x.ofLp j) ^ 2) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)).smulRight
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)) x := by
      intro j
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y.ofLp j)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j) x :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j).hasFDerivAt
      have hinv := ((hasFDerivAt_inv (hx' j).ne').comp x hproj).const_smul (β j)
      have hfun : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ β j / y.ofLp j) =
          (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
            β j • ((fun t : ℝ ↦ t⁻¹) ∘
              fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y.ofLp j) y) := by
        funext y
        simp [div_eq_mul_inv]
      have hder : (-(β j / (x.ofLp j) ^ 2) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)) =
          β j • ((ContinuousLinearMap.toSpanSingleton ℝ (-((x.ofLp j) ^ 2)⁻¹)).comp
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)) := by
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      have hcoeff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ β j / y.ofLp j)
          (-(β j / (x.ofLp j) ^ 2) •
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)) x := by
        rw [hfun, hder]
        exact hinv
      exact hcoeff.smul_const (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j)
    have hlin_eq : cobbDouglasLogLin β =
        ∑ j : Fin (n + 1), fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (β j / y.ofLp j) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) j) := by
      funext y
      simp only [cobbDouglasLogLin_def, Finset.sum_apply]
    rw [hlin_eq]
    exact HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hdj j
  have hprod := hd1.smul hd2
  have hfn : (fun y ↦ cobbDouglasUtility β y • cobbDouglasLogLin β y) =
      cobbDouglasUtility β • cobbDouglasLogLin β := rfl
  rw [hev.fderiv_eq, hfn, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sum_apply,
    PiLp.proj_apply, smul_eq_mul, cobbDouglasLogLin_apply]
  have hsum2 :
      (∑ j : Fin (n + 1), -(β j / (x.ofLp j) ^ 2) * v.ofLp j * v.ofLp j) =
        -(∑ j : Fin (n + 1), β j * (v.ofLp j / x.ofLp j) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum2]
  ring

private lemma tendsto_finset_prod' {α ι : Type*} {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (s : Finset ι) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cobbDouglasUtility_closed_upperLevel {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ_pos : ∀ j, 0 < β j) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ positiveOrthant n) :
    IsClosed {x' ∈ positiveOrthant n | cobbDouglasUtility β x ≤ cobbDouglasUtility β x'} := by
  refine IsSeqClosed.isClosed fun s y hs hy ↦ ?_
  have hcoord : ∀ j : Fin (n + 1),
      Filter.Tendsto (fun k ↦ (s k).ofLp j) Filter.atTop (𝓝 (y.ofLp j)) := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).tendsto y).comp hy
  have hy_nonneg : ∀ j : Fin (n + 1), 0 ≤ y.ofLp j := fun j ↦
    ge_of_tendsto' (hcoord j) fun k ↦ ((mem_positiveOrthant_iff.mp (hs k).1) j).le
  have hy_pos : y ∈ positiveOrthant n := by
    rw [mem_positiveOrthant_iff]
    intro j₀
    by_contra hle
    have hy₀ : y.ofLp j₀ = 0 := le_antisymm (not_lt.mp hle) (hy_nonneg j₀)
    have hlim₀ : Filter.Tendsto (fun k ↦ ((s k).ofLp j₀) ^ (β j₀)) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun k ↦ (s k).ofLp j₀) Filter.atTop (𝓝 0) := hy₀ ▸ hcoord j₀
      simpa [Real.zero_rpow (hβ_pos j₀).ne'] using h0.rpow_const (Or.inr (hβ_pos j₀).le)
    have hlim_rest :
        Filter.Tendsto
          (fun k ↦ ∏ j ∈ Finset.univ.erase j₀, ((s k).ofLp j) ^ (β j))
          Filter.atTop (𝓝 (∏ j ∈ Finset.univ.erase j₀, (y.ofLp j) ^ (β j))) :=
      tendsto_finset_prod' (Finset.univ.erase j₀) fun j _ ↦
        (hcoord j).rpow_const (Or.inr (hβ_pos j).le)
    have hlim_u : Filter.Tendsto (fun k ↦ cobbDouglasUtility β (s k)) Filter.atTop (𝓝 0) := by
      have heq : (fun k ↦ cobbDouglasUtility β (s k)) = (fun k ↦ ((s k).ofLp j₀) ^ (β j₀) *
          ∏ j ∈ Finset.univ.erase j₀, ((s k).ofLp j) ^ (β j)) := by
        ext k
        rw [cobbDouglasUtility_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      rw [heq]
      simpa using hlim₀.mul hlim_rest
    exact not_lt.mpr (ge_of_tendsto' hlim_u fun k ↦ (hs k).2) (cobbDouglasUtility_pos β hx)
  refine ⟨hy_pos, ?_⟩
  have hlim_u : Filter.Tendsto (fun k ↦ cobbDouglasUtility β (s k))
      Filter.atTop (𝓝 (cobbDouglasUtility β y)) := by
    simp only [cobbDouglasUtility_def]
    exact tendsto_finset_prod' Finset.univ fun j _ ↦ (hcoord j).rpow_const (Or.inr (hβ_pos j).le)
  exact ge_of_tendsto' hlim_u fun k ↦ (hs k).2

/-- Any Cobb-Douglas utility with `β_j > 0` and `∑_{j=0}^n β_j < 1` satisfies all Section 2
admissibility assumptions `(2.4)–(2.6)` on `X_i = ℝ^{n+1}_{++}` (`J = Set.univ`). -/
theorem cobbDouglasUtility_isAdmissibleUtility {n : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_sum : ∑ j : Fin (n + 1), β j < 1) :
    IsAdmissibleUtility (cobbDouglasUtility β) Set.univ := by
  rw [isAdmissibleUtility_iff, essentialOrthant_univ]
  refine ⟨Set.mem_univ 0, cobbDouglasUtility_concaveOn hβ_pos hβ_sum, ?_, ?_, ?_, ?_⟩
  · exact ⟨positiveOrthant n, isOpen_positiveOrthant n, Set.Subset.rfl,
      cobbDouglasUtility_contDiffOn β⟩
  · intro x hx j
    rw [cobbDouglasUtility_partialDeriv β hx j]
    exact mul_pos (div_pos (hβ_pos j) (mem_positiveOrthant_iff.mp hx j))
      (cobbDouglasUtility_pos β hx)
  · intro x hx v hv hgrad
    rw [(cobbDouglasUtility_hasFDerivAt β hx).fderiv] at hgrad
    simp only [smul_apply, smul_eq_mul, cobbDouglasLogLin_apply] at hgrad
    have hu : 0 < cobbDouglasUtility β x := cobbDouglasUtility_pos β hx
    have hsum0 : ∑ j : Fin (n + 1), β j * v.ofLp j / x.ofLp j = 0 :=
      (mul_eq_zero.mp hgrad).resolve_left hu.ne'
    rw [cobbDouglasUtility_secondFDeriv β hx v, hsum0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, mul_neg,
      Left.neg_neg_iff]
    refine mul_pos hu ?_
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), v.ofLp j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (PiLp.ext hall)
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact mul_nonneg (hβ_pos j).le (sq_nonneg _)
    · exact mul_pos (hβ_pos j₀) (sq_pos_of_ne_zero (div_ne_zero hj₀
        ((mem_positiveOrthant_iff.mp hx) j₀).ne'))
  · intro x hx
    exact cobbDouglasUtility_closed_upperLevel hβ_pos hx

/-! ### 2. Walrasian Cobb-Douglas Linear System (`Eq. (5.3)`) -/

/-- Normalized Cobb-Douglas exponents `β̃_{ij} = β_{ij} / ∑_{k=0}^n β_{ik}` in Eq. `(5.3)`. -/
@[nolint defsWithUnderscore]
noncomputable def walrasNormalizedExponents {m n : ℕ} (β : Fin m → Fin (n + 1) → ℝ)
    (i : Fin m) (j : Fin (n + 1)) : ℝ :=
  β i j / ∑ k : Fin (n + 1), β i k

theorem walrasNormalizedExponents_def {m n : ℕ} (β : Fin m → Fin (n + 1) → ℝ)
    (i : Fin m) (j : Fin (n + 1)) :
    walrasNormalizedExponents β i j = β i j / ∑ k : Fin (n + 1), β i k := by rfl

/-- Solution `(x̃, p̃, p̄^W)` to the Walrasian Cobb-Douglas linear system `(5.3)`:
- `p̃_j > 0` for all `j` and `∑_{j=1}^n p̃_j = 1`,
- expenditure variables `x̃_{ij} = β̃_{ij} ∑_{k=0}^n p̃_k x^0_{ik}`,
- aggregate balance `p̃_j ∑_{i=1}^m x^0_{ij} = ∑_{i=1}^m β̃_{ij} ∑_{k=0}^n p̃_k x^0_{ik}`,
- money-denominated prices `p̄^W_j = p̃_j / p̃_0`. -/
@[nolint defsWithUnderscore]
def IsWalrasCobbDouglasSolution {m n : ℕ}
    (β : Fin m → Fin (n + 1) → ℝ)
    (x₀ xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (pTilde pBarW : Fin (n + 1) → ℝ) : Prop :=
  (∀ j : Fin (n + 1), 0 < pTilde j) ∧
    (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), pTilde j = 1) ∧
    (∀ i : Fin m, ∀ j : Fin (n + 1),
      (xTilde i).ofLp j =
        walrasNormalizedExponents β i j *
          ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) ∧
    (∀ j : Fin (n + 1),
      pTilde j * totalSupply x₀ j =
        ∑ i : Fin m, walrasNormalizedExponents β i j *
          ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) ∧
    (∀ j : Fin (n + 1), pBarW j = pTilde j / pTilde 0)

theorem isWalrasCobbDouglasSolution_def {m n : ℕ}
    (β : Fin m → Fin (n + 1) → ℝ)
    (x₀ xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (pTilde pBarW : Fin (n + 1) → ℝ) :
    IsWalrasCobbDouglasSolution β x₀ xTilde pTilde pBarW =
      ((∀ j : Fin (n + 1), 0 < pTilde j) ∧
        (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), pTilde j = 1) ∧
        (∀ i : Fin m, ∀ j : Fin (n + 1),
          (xTilde i).ofLp j =
            walrasNormalizedExponents β i j *
              ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) ∧
        (∀ j : Fin (n + 1),
          pTilde j * totalSupply x₀ j =
            ∑ i : Fin m, walrasNormalizedExponents β i j *
              ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) ∧
        (∀ j : Fin (n + 1), pBarW j = pTilde j / pTilde 0)) := by rfl

theorem isWalrasCobbDouglasSolution_iff {m n : ℕ}
    {β : Fin m → Fin (n + 1) → ℝ}
    {x₀ xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {pTilde pBarW : Fin (n + 1) → ℝ} :
    IsWalrasCobbDouglasSolution β x₀ xTilde pTilde pBarW ↔
      (∀ j : Fin (n + 1), 0 < pTilde j) ∧
        (∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), pTilde j = 1) ∧
        (∀ i : Fin m, ∀ j : Fin (n + 1),
          (xTilde i).ofLp j =
            walrasNormalizedExponents β i j *
              ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) ∧
        (∀ j : Fin (n + 1),
          pTilde j * totalSupply x₀ j =
            ∑ i : Fin m, walrasNormalizedExponents β i j *
              ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) ∧
        (∀ j : Fin (n + 1), pBarW j = pTilde j / pTilde 0) := by exact Iff.rfl

/-- Walrasian physical holdings `x^W_{ij} = x̃_{ij} / p̃_j` recovered from a solution `(x̃, p̃)` to
the linearized system `(5.3)`. -/
@[nolint defsWithUnderscore]
noncomputable def walrasEquilibriumHoldings {m n : ℕ}
    (xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (pTilde : Fin (n + 1) → ℝ) :
    Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun i ↦ WithLp.toLp 2 (fun j ↦ (xTilde i).ofLp j / pTilde j)

theorem walrasEquilibriumHoldings_def {m n : ℕ}
    (xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (pTilde : Fin (n + 1) → ℝ) :
    walrasEquilibriumHoldings xTilde pTilde =
      fun i ↦ WithLp.toLp 2 (fun j ↦ (xTilde i).ofLp j / pTilde j) := by rfl

@[simp]
theorem walrasEquilibriumHoldings_apply {m n : ℕ}
    (xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    (pTilde : Fin (n + 1) → ℝ) (i : Fin m) (j : Fin (n + 1)) :
    (walrasEquilibriumHoldings xTilde pTilde i).ofLp j = (xTilde i).ofLp j / pTilde j := by rfl

/-- Any solution to the Walrasian Cobb-Douglas system `(5.3)` preserves total supply of every
good `j = 0, …, n`. -/
theorem walrasCobbDouglas_totalSupply {m n : ℕ}
    {β : Fin m → Fin (n + 1) → ℝ}
    {x₀ xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    {pTilde pBarW : Fin (n + 1) → ℝ}
    (hsol : IsWalrasCobbDouglasSolution β x₀ xTilde pTilde pBarW)
    (j : Fin (n + 1)) :
    totalSupply (walrasEquilibriumHoldings xTilde pTilde) j = totalSupply x₀ j := by
  obtain ⟨hp_pos, _, hx_eq, hbal, _⟩ := (isWalrasCobbDouglasSolution_iff.mp hsol)
  rw [totalSupply_def]
  simp only [walrasEquilibriumHoldings_apply]
  have hsum :
      ∑ i : Fin m, (xTilde i).ofLp j / pTilde j =
        (∑ i : Fin m, (xTilde i).ofLp j) / pTilde j := by
    rw [Finset.sum_div]
  rw [hsum]
  have hnum : ∑ i : Fin m, (xTilde i).ofLp j = pTilde j * totalSupply x₀ j := by
    rw [hbal j]
    exact Finset.sum_congr rfl fun i _ ↦ hx_eq i j
  rw [hnum, mul_div_cancel_left₀ _ (hp_pos j).ne']

/-- Any solution to the Walrasian Cobb-Douglas linear system `(5.3)` induces a price-holdings
equilibrium `(x^W, p̄^W)` in the sense of Eq. `(3.6)`. -/
theorem walrasCobbDouglas_isPriceHoldingsEquilibrium {m n : ℕ}
    {β : Fin m → Fin (n + 1) → ℝ}
    (hβ_pos : ∀ i j, 0 < β i j)
    {x₀ xTilde : Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : ∀ i, x₀ i ∈ positiveOrthant n)
    {pTilde pBarW : Fin (n + 1) → ℝ}
    (hsol : IsWalrasCobbDouglasSolution β x₀ xTilde pTilde pBarW) :
    IsPriceHoldingsEquilibrium
      (fun i ↦ cobbDouglasUtility (β i)) (fun _ ↦ Set.univ)
      (walrasEquilibriumHoldings xTilde pTilde) pBarW := by
  obtain ⟨hp_pos, _, hx_eq, _, hpBar⟩ := (isWalrasCobbDouglasSolution_iff.mp hsol)
  rw [isPriceHoldingsEquilibrium_def]
  have hpBar_pos : ∀ j : Fin (n + 1), 0 < pBarW j := fun j ↦ by
    rw [hpBar j]
    exact div_pos (hp_pos j) (hp_pos 0)
  have hβ_sum_pos : ∀ i : Fin m, 0 < ∑ k : Fin (n + 1), β i k := fun i ↦
    Finset.sum_pos (fun k _ ↦ hβ_pos i k) Finset.univ_nonempty
  have hbetaTilde_pos : ∀ i j, 0 < walrasNormalizedExponents β i j := fun i j ↦
    div_pos (hβ_pos i j) (hβ_sum_pos i)
  have hbetaTilde_sum : ∀ i : Fin m, ∑ j : Fin (n + 1), walrasNormalizedExponents β i j = 1 := by
    intro i
    simp only [walrasNormalizedExponents_def, ← Finset.sum_div]
    exact div_self (hβ_sum_pos i).ne'
  have hW_pos : ∀ i : Fin m, walrasEquilibriumHoldings xTilde pTilde i ∈
      essentialOrthant Set.univ := by
    intro i
    rw [essentialOrthant_univ, mem_positiveOrthant_iff]
    intro j
    rw [walrasEquilibriumHoldings_apply, hx_eq i j]
    refine div_pos (mul_pos (hbetaTilde_pos i j) ?_) (hp_pos j)
    exact Finset.sum_pos (fun k _ ↦ mul_pos (hp_pos k) ((mem_positiveOrthant_iff.mp (hx₀ i)) k))
      Finset.univ_nonempty
  refine ⟨?_, fun j _ ↦ hpBar_pos j, hW_pos, ?_⟩
  · rw [hpBar 0, div_self (hp_pos 0).ne']
  · intro i y hy hbud
    rw [essentialOrthant_univ, mem_positiveOrthant_iff] at hy
    have hxi_pos := mem_positiveOrthant_iff.mp ((essentialOrthant_univ n) ▸ hW_pos i)
    let B : ℝ := budgetValue pBarW (walrasEquilibriumHoldings xTilde pTilde i)
    have hB_pos : 0 < B := by
      dsimp [B]
      rw [budgetValue_def]
      exact Finset.sum_pos (fun j _ ↦ mul_pos (hpBar_pos j) (hxi_pos j)) Finset.univ_nonempty
    have hB_eq : B = (∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) / pTilde 0 := by
      simp only [B, budgetValue_def, walrasEquilibriumHoldings_apply, hpBar]
      calc
        ∑ j : Fin (n + 1), pTilde j / pTilde 0 * ((xTilde i).ofLp j / pTilde j)
            = ∑ j : Fin (n + 1), (xTilde i).ofLp j / pTilde 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hpj := (hp_pos j).ne'
              field_simp [hpj]
        _ = (∑ j : Fin (n + 1), (xTilde i).ofLp j) / pTilde 0 := by rw [Finset.sum_div]
        _ = (∑ j : Fin (n + 1), walrasNormalizedExponents β i j *
              ∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) / pTilde 0 := by
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ hx_eq i j
        _ = (∑ k : Fin (n + 1), pTilde k * (x₀ i).ofLp k) / pTilde 0 := by
              rw [← Finset.sum_mul, hbetaTilde_sum i, one_mul]
    have hcoord_rel : ∀ j : Fin (n + 1),
        pBarW j * (walrasEquilibriumHoldings xTilde pTilde i).ofLp j =
          walrasNormalizedExponents β i j * B := by
      intro j
      rw [walrasEquilibriumHoldings_apply, hpBar j, hx_eq i j, hB_eq]
      have hpj := (hp_pos j).ne'
      have hp0 := (hp_pos 0).ne'
      field_simp [hpj, hp0]
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun j ↦ walrasNormalizedExponents β i j)
      (fun j ↦ y.ofLp j / (walrasEquilibriumHoldings xTilde pTilde i).ofLp j)
      (fun j _ ↦ (hbetaTilde_pos i j).le) (hbetaTilde_sum i)
      (fun j _ ↦ div_nonneg (hy j).le (hxi_pos j).le)
    have hrhs :
        ∑ j : Fin (n + 1),
          walrasNormalizedExponents β i j *
            (y.ofLp j / (walrasEquilibriumHoldings xTilde pTilde i).ofLp j) = 1 := by
      have hterm :
          ∑ j : Fin (n + 1),
            walrasNormalizedExponents β i j *
              (y.ofLp j / (walrasEquilibriumHoldings xTilde pTilde i).ofLp j) =
          (∑ j : Fin (n + 1), pBarW j * y.ofLp j) / B := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcr := hcoord_rel j
        have hxi_ne := (hxi_pos j).ne'
        have hpj_ne := (hpBar_pos j).ne'
        have hB_ne := hB_pos.ne'
        have hw_eq : walrasNormalizedExponents β i j =
            pBarW j * (walrasEquilibriumHoldings xTilde pTilde i).ofLp j / B := by
          rw [hcr, mul_div_cancel_right₀ _ hB_ne]
        rw [hw_eq]
        field_simp [hxi_ne, hpj_ne, hB_ne]
      rw [hterm, ← budgetValue_def, hbud]
      exact div_self hB_pos.ne'
    rw [hrhs] at hamgm
    have hpow := Real.rpow_le_rpow
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg
        (div_nonneg (hy j).le (hxi_pos j).le) _)
      hamgm (hβ_sum_pos i).le
    rw [Real.one_rpow] at hpow
    have hprod_eq :
        (∏ j : Fin (n + 1),
          (y.ofLp j / (walrasEquilibriumHoldings xTilde pTilde i).ofLp j) ^
            walrasNormalizedExponents β i j) ^ (∑ k : Fin (n + 1), β i k) =
        cobbDouglasUtility (β i) y /
          cobbDouglasUtility (β i) (walrasEquilibriumHoldings xTilde pTilde i) := by
      have hprod_rpow : ∀ s : Finset (Fin (n + 1)),
          (∏ j ∈ s,
            (y.ofLp j / (walrasEquilibriumHoldings xTilde pTilde i).ofLp j) ^
              walrasNormalizedExponents β i j) ^ (∑ k : Fin (n + 1), β i k) =
          ∏ j ∈ s,
            ((y.ofLp j / (walrasEquilibriumHoldings xTilde pTilde i).ofLp j) ^
              walrasNormalizedExponents β i j) ^ (∑ k : Fin (n + 1), β i k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
            (Real.rpow_nonneg (div_nonneg (hy a).le (hxi_pos a).le) _)
            (Finset.prod_nonneg fun j _ ↦
              Real.rpow_nonneg (div_nonneg (hy j).le (hxi_pos j).le) _), ih]
      rw [hprod_rpow Finset.univ]
      simp only [cobbDouglasUtility_def, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (div_nonneg (hy j).le (hxi_pos j).le),
        walrasNormalizedExponents_def, div_mul_cancel₀ _ (hβ_sum_pos i).ne',
        Real.div_rpow (hy j).le (hxi_pos j).le (β i j)]
    rw [hprod_eq] at hpow
    have hu_den := cobbDouglasUtility_pos (β i) ((essentialOrthant_univ n) ▸ hW_pos i)
    exact (div_le_one hu_den).mp hpow

/-! ### 3. Concrete Instantiations of Example 1 (Table 1) and Example 2 (Table 3) -/

/-- Cobb-Douglas exponents `β_{ij}` for the `m = 5`, `n = 9` economy in Table 1 of Example 1. -/
@[nolint defsWithUnderscore]
noncomputable def example1Exponents : Fin 5 → Fin 10 → ℝ :=
  ![![9 / 100, 9 / 100, 9 / 100, 9 / 100, 9 / 100,
      9 / 100, 9 / 100, 9 / 100, 9 / 100, 9 / 100],
    ![5 / 100, 10 / 100, 17 / 100, 2 / 100, 16 / 100,
      10 / 100, 16 / 100, 7 / 100, 3 / 100, 4 / 100],
    ![6 / 100, 5 / 100, 9 / 100, 15 / 100, 7 / 100,
      8 / 100, 14 / 100, 2 / 100, 11 / 100, 13 / 100],
    ![1 / 100, 15 / 100, 1 / 100, 11 / 100, 11 / 100,
      16 / 100, 3 / 100, 14 / 100, 9 / 100, 9 / 100],
    ![3 / 100, 13 / 100, 5 / 100, 16 / 100, 16 / 100,
      7 / 100, 8 / 100, 10 / 100, 8 / 100, 4 / 100]]

theorem example1Exponents_def :
    example1Exponents =
      ![![9 / 100, 9 / 100, 9 / 100, 9 / 100, 9 / 100,
          9 / 100, 9 / 100, 9 / 100, 9 / 100, 9 / 100],
        ![5 / 100, 10 / 100, 17 / 100, 2 / 100, 16 / 100,
          10 / 100, 16 / 100, 7 / 100, 3 / 100, 4 / 100],
        ![6 / 100, 5 / 100, 9 / 100, 15 / 100, 7 / 100,
          8 / 100, 14 / 100, 2 / 100, 11 / 100, 13 / 100],
        ![1 / 100, 15 / 100, 1 / 100, 11 / 100, 11 / 100,
          16 / 100, 3 / 100, 14 / 100, 9 / 100, 9 / 100],
        ![3 / 100, 13 / 100, 5 / 100, 16 / 100, 16 / 100,
          7 / 100, 8 / 100, 10 / 100, 8 / 100, 4 / 100]] := by
  rfl

/-- Initial holdings `x^0_i ∈ ℝ^{10}_{++}` for the `m = 5`, `n = 9` economy in Table 1 of
Example 1. -/
@[nolint defsWithUnderscore]
noncomputable def example1InitHoldings : Fin 5 → EuclideanSpace ℝ (Fin 10) :=
  ![WithLp.toLp 2 ![59, 76, 10, 37, 54, 99, 73, 30, 25, 20],
    WithLp.toLp 2 ![14, 40, 63, 57, 69, 39, 34, 86, 10, 56],
    WithLp.toLp 2 ![19, 57, 43, 65, 78, 40, 9, 82, 71, 82],
    WithLp.toLp 2 ![10, 65, 35, 43, 63, 74, 79, 38, 20, 27],
    WithLp.toLp 2 ![37, 70, 40, 94, 83, 15, 34, 97, 35, 34]]

theorem example1InitHoldings_def :
    example1InitHoldings =
      ![WithLp.toLp 2 ![59, 76, 10, 37, 54, 99, 73, 30, 25, 20],
        WithLp.toLp 2 ![14, 40, 63, 57, 69, 39, 34, 86, 10, 56],
        WithLp.toLp 2 ![19, 57, 43, 65, 78, 40, 9, 82, 71, 82],
        WithLp.toLp 2 ![10, 65, 35, 43, 63, 74, 79, 38, 20, 27],
        WithLp.toLp 2 ![37, 70, 40, 94, 83, 15, 34, 97, 35, 34]] := by
  rfl

/-- Joint satisfiability of all Section 2–4 assumptions and initial bilateral trade availability
for Example 1 (Table 1). -/
theorem example1_joint_hypotheses :
    (∀ i : Fin 5, IsAdmissibleUtility (cobbDouglasUtility (example1Exponents i)) Set.univ) ∧
      (∀ i : Fin 5, example1InitHoldings i ∈ positiveOrthant 9) ∧
      (∀ j : Fin 10, 0 < totalSupply example1InitHoldings j) ∧
      ∃ i₁ i₂ : Fin 5, ∃ j : Fin 10, ∃ π : ℝ,
        IsTradeAvailable (fun i ↦ cobbDouglasUtility (example1Exponents i))
          example1InitHoldings (fun _ _ ↦ (1 / 10 : ℝ)) i₁ i₂ j π := by
  have hx₀ : ∀ i : Fin 5, example1InitHoldings i ∈ positiveOrthant 9 := by
    intro i
    rw [mem_positiveOrthant_iff]
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [example1InitHoldings_def]
  refine ⟨?_, hx₀, ?_, ?_⟩
  · intro i
    refine cobbDouglasUtility_isAdmissibleUtility ?_ ?_
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [example1Exponents_def]
    · fin_cases i <;> norm_num [Fin.sum_univ_succ, example1Exponents_def]
  · intro j
    rw [totalSupply_def]
    exact Finset.sum_pos (fun i _ ↦ mem_positiveOrthant_iff.mp (hx₀ i) j) Finset.univ_nonempty
  · refine ⟨0, 3, 1, 3 / 2, ?_⟩
    rw [isTradeAvailable_iff, askPrice_def, bidPrice_def,
      cobbDouglasUtility_priceThreshold _ (hx₀ 0),
      cobbDouglasUtility_priceThreshold _ (hx₀ 3)]
    · norm_num [example1Exponents_def, example1InitHoldings_def]
    · norm_num [example1Exponents_def]
    · norm_num [example1Exponents_def]

/-- Cobb-Douglas exponents `β_{ij}` for the unbalanced `m = 3`, `n = 2` economy in Table 3 of
Example 2. -/
@[nolint defsWithUnderscore]
noncomputable def example2Exponents : Fin 3 → Fin 3 → ℝ :=
  ![![60 / 100, 15 / 100, 15 / 100],
    ![1 / 100, 85 / 100, 4 / 100],
    ![1 / 100, 9 / 100, 80 / 100]]

theorem example2Exponents_def :
    example2Exponents =
      ![![60 / 100, 15 / 100, 15 / 100],
        ![1 / 100, 85 / 100, 4 / 100],
        ![1 / 100, 9 / 100, 80 / 100]] := by rfl

/-- Initial holdings `x^0_i ∈ ℝ^3_{++}` for the unbalanced `m = 3`, `n = 2` economy in Table 3 of
Example 2. -/
@[nolint defsWithUnderscore]
noncomputable def example2InitHoldings : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![10, 10, 10],
    WithLp.toLp 2 ![2, 8, 80],
    WithLp.toLp 2 ![2, 80, 8]]

theorem example2InitHoldings_def :
    example2InitHoldings =
      ![WithLp.toLp 2 ![10, 10, 10],
        WithLp.toLp 2 ![2, 8, 80],
        WithLp.toLp 2 ![2, 80, 8]] := by rfl

/-- Joint satisfiability of all Section 2–4 assumptions and initial bilateral trade availability
for Example 2 (Table 3). -/
theorem example2_joint_hypotheses :
    (∀ i : Fin 3, IsAdmissibleUtility (cobbDouglasUtility (example2Exponents i)) Set.univ) ∧
      (∀ i : Fin 3, example2InitHoldings i ∈ positiveOrthant 2) ∧
      (∀ j : Fin 3, 0 < totalSupply example2InitHoldings j) ∧
      ∃ i₁ i₂ : Fin 3, ∃ j : Fin 3, ∃ π : ℝ,
        IsTradeAvailable (fun i ↦ cobbDouglasUtility (example2Exponents i))
          example2InitHoldings (fun _ _ ↦ (1 : ℝ)) i₁ i₂ j π := by
  have hx₀ : ∀ i : Fin 3, example2InitHoldings i ∈ positiveOrthant 2 := by
    intro i
    rw [mem_positiveOrthant_iff]
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [example2InitHoldings_def]
  refine ⟨?_, hx₀, ?_, ?_⟩
  · intro i
    refine cobbDouglasUtility_isAdmissibleUtility ?_ ?_
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [example2Exponents_def]
    · fin_cases i <;> norm_num [Fin.sum_univ_succ, example2Exponents_def]
  · intro j
    rw [totalSupply_def]
    exact Finset.sum_pos (fun i _ ↦ mem_positiveOrthant_iff.mp (hx₀ i) j) Finset.univ_nonempty
  · refine ⟨2, 1, 1, 10, ?_⟩
    rw [isTradeAvailable_iff, askPrice_def, bidPrice_def,
      cobbDouglasUtility_priceThreshold _ (hx₀ 2),
      cobbDouglasUtility_priceThreshold _ (hx₀ 1)]
    · norm_num [example2Exponents_def, example2InitHoldings_def]
    · norm_num [example2Exponents_def]
    · norm_num [example2Exponents_def]

/-- Exact rational solution `(x̃, p̃, p̄^W)` to the Walrasian Cobb-Douglas linear system `(5.3)`
and induced market-clearing price-holdings equilibrium `(x^W, p̄^W)` for Example 2 (Table 3). -/
theorem example2_walras_solution_exists :
    ∃ xTilde : Fin 3 → EuclideanSpace ℝ (Fin 3),
      ∃ pTilde pBarW : Fin 3 → ℝ,
        pTilde = ![43 / 41, 8401 / 16277, 7876 / 16277] ∧
          pBarW = ![1, 8401 / 17071, 7876 / 17071] ∧
          xTilde =
            ![WithLp.toLp 2 ![560 / 41, 140 / 41, 140 / 41],
              WithLp.toLp 2 ![8127 / 16277, 690795 / 16277, 32508 / 16277],
              WithLp.toLp 2 ![8547 / 16277, 76923 / 16277, 683760 / 16277]] ∧
          IsWalrasCobbDouglasSolution example2Exponents example2InitHoldings
            xTilde pTilde pBarW ∧
          IsPriceHoldingsEquilibrium (fun i ↦ cobbDouglasUtility (example2Exponents i))
            (fun _ ↦ Set.univ) (walrasEquilibriumHoldings xTilde pTilde) pBarW ∧
          ∀ j : Fin 3, totalSupply (walrasEquilibriumHoldings xTilde pTilde) j =
            totalSupply example2InitHoldings j := by
  let pTilde : Fin 3 → ℝ := ![43 / 41, 8401 / 16277, 7876 / 16277]
  let pBarW : Fin 3 → ℝ := ![1, 8401 / 17071, 7876 / 17071]
  let xTilde : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![560 / 41, 140 / 41, 140 / 41],
      WithLp.toLp 2 ![8127 / 16277, 690795 / 16277, 32508 / 16277],
      WithLp.toLp 2 ![8547 / 16277, 76923 / 16277, 683760 / 16277]]
  have hsol : IsWalrasCobbDouglasSolution example2Exponents example2InitHoldings
      xTilde pTilde pBarW := by
    rw [isWalrasCobbDouglasSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [pTilde]
    · have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      norm_num [pTilde]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Fin.sum_univ_succ, walrasNormalizedExponents_def, example2Exponents_def,
          example2InitHoldings_def, pTilde, xTilde]
    · intro j
      fin_cases j <;>
        norm_num [Fin.sum_univ_succ, totalSupply_def, walrasNormalizedExponents_def,
          example2Exponents_def, example2InitHoldings_def, pTilde]
    · intro j
      fin_cases j <;> norm_num [pBarW, pTilde]
  have hβ_pos : ∀ i j : Fin 3, 0 < example2Exponents i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [example2Exponents_def]
  have hx₀ : ∀ i : Fin 3, example2InitHoldings i ∈ positiveOrthant 2 := by
    intro i
    rw [mem_positiveOrthant_iff]
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [example2InitHoldings_def]
  refine ⟨xTilde, pTilde, pBarW, rfl, rfl, rfl, hsol,
    walrasCobbDouglas_isPriceHoldingsEquilibrium hβ_pos hx₀ hsol,
    fun j ↦ walrasCobbDouglas_totalSupply hsol j⟩

/-! ### 4. Genuine-Carrier Counterexample to Unamended Theorem 2 (`Eq. (4.2)`) -/

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma rpow_quarter_pow_four {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma fourth_root_le_linear {a : ℝ} (ha : 0 ≤ a) :
    a ^ (1 / 4 : ℝ) ≤ 1 + (a - 1) / 4 := by
  have h1 : 0 ≤ 1 + (a - 1) / 4 := by linarith
  have h2 : a ≤ (1 + (a - 1) / 4) ^ (4 : ℕ) := by
    have hsq : 0 ≤ ((a - 1) / 4) ^ 2 * (((a - 1) / 4 + 2) ^ 2 + 2) := by positivity
    linarith [show (1 + (a - 1) / 4) ^ (4 : ℕ) =
      1 + 4 * ((a - 1) / 4) + ((a - 1) / 4) ^ 2 * (((a - 1) / 4 + 2) ^ 2 + 2) by ring]
  have hpow : (a ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 + (a - 1) / 4) ^ (4 : ℕ) := by
    rwa [rpow_quarter_pow_four ha]
  exact le_of_pow_le_pow_left₀ (by norm_num) h1 hpow

/-- Counterexample to unamended Theorem 2 (`Eq. (4.2)`, lines 942–954): with `m = 2` agents,
`n = 1` non-money good, symmetric Cobb-Douglas utilities `u_i(x_0, x_1) = x_0^{1/4} x_1^{1/4}`,
initial and current holdings `x = x_0` with `x_0^0 = (1, 1)` and `x_1^0 = (2, 1)`, seller premium
`δ_{0,1} = 1 - δ_2`, buyer premium `δ_{1,1} = δ_2 / 2` where `δ_2 = min(1/4, μ/2)`, and price
`π = 2 - δ_2 / 2`, the trade quantity is capped by `ξ ≤ δ_2 / 7`, limiting the seller's utility
gain to `δ_2 / 28 ≤ μ / 56 < (9 / 16) μ ≤ μ δ_{0,1}^2`. -/
theorem theorem2_unamended_counterexample :
    ¬ ∀ (m n : ℕ) [NeZero m]
      (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (x₀ : Fin m → EuclideanSpace ℝ (Fin (n + 1))),
      (∀ i, IsAdmissibleUtility (u i) Set.univ) →
      (∀ i, x₀ i ∈ positiveOrthant n) →
      ∃ μ > 0, ∀ (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
        (δ : Fin m → Fin (n + 1) → ℝ) (i₁ i₂ : Fin m) (j : Fin (n + 1)) (π : ℝ),
        (∀ i, x i ∈ holdingInvariantSet (u i) Set.univ (x₀ i) (totalSupply x₀)) →
        (∀ i k, 0 < δ i k) →
        IsTradeAvailable u x δ i₁ i₂ j π →
        u i₁ (x i₁) + μ * (δ i₁ j) ^ 2 ≤
          u i₁ (executeTrade u (fun _ ↦ Set.univ) x i₁ i₂ j π i₁) ∧
        u i₂ (x i₂) + μ * (δ i₂ j) ^ 2 ≤
          u i₂ (executeTrade u (fun _ ↦ Set.univ) x i₁ i₂ j π i₂) := by
  intro hthm
  let β : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ cobbDouglasUtility β
  have hu_adm : ∀ i : Fin 2, IsAdmissibleUtility (u i) Set.univ := by
    intro _
    refine cobbDouglasUtility_isAdmissibleUtility (fun _ ↦ by norm_num [β]) ?_
    norm_num [Fin.sum_univ_two, β]
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 1]]
  have hx₀_pos : ∀ i : Fin 2, x₀ i ∈ positiveOrthant 1 := by
    intro i
    rw [mem_positiveOrthant_iff]
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [x₀]
  obtain ⟨μ, hμ_pos, hbound⟩ := hthm 2 1 u x₀ hu_adm hx₀_pos
  let δ₂ : ℝ := min (1 / 4 : ℝ) (μ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (half_pos hμ_pos)
  have hδ₂_le_quarter : δ₂ ≤ 1 / 4 := min_le_left _ _
  have hδ₂_le_mu : δ₂ ≤ μ / 2 := min_le_right _ _
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := x₀
  have hx_pos : ∀ i : Fin 2, x i ∈ positiveOrthant 1 := hx₀_pos
  have hx_inv : ∀ i : Fin 2, x i ∈ holdingInvariantSet (u i) Set.univ (x₀ i) (totalSupply x₀) := by
    intro i
    rw [mem_holdingInvariantSet_iff, essentialOrthant_univ]
    refine ⟨hx_pos i, le_rfl, fun k ↦ ?_⟩
    rw [totalSupply_def]
    exact Finset.single_le_sum
      (fun r _ ↦ ((mem_positiveOrthant_iff.mp (hx₀_pos r)) k).le) (Finset.mem_univ i)
  let δ : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 - δ₂ else δ₂ / 2
  have hδ_pos : ∀ i k, 0 < δ i k := by
    intro i k
    fin_cases i <;> simp [δ] <;> linarith
  let π : ℝ := 2 - δ₂ / 2
  have hπ_pos : 0 < π := by dsimp [π]; linarith
  have havail : IsTradeAvailable u x δ 0 1 1 π := by
    rw [isTradeAvailable_iff, askPrice_def, bidPrice_def,
      cobbDouglasUtility_priceThreshold _ (hx_pos 0),
      cobbDouglasUtility_priceThreshold _ (hx_pos 1)]
    · simp only [ne_eq, fin2_one_ne_zero, x, x₀, β, δ, π, ↓reduceIte, Set.mem_Icc]
      norm_num
      linarith
    · norm_num [β]
    · norm_num [β]
  have hsell := (hbound x δ 0 1 1 π hx_inv hδ_pos havail).1
  let ξ : ℝ := tradeQuantity u (fun _ ↦ Set.univ) x 0 1 1 π
  have hξ_nonneg : 0 ≤ ξ := by
    rw [show ξ = tradeQuantity u (fun _ ↦ Set.univ) x 0 1 1 π from rfl, tradeQuantity_def]
    refine le_min ?_ ?_
    · rw [sellerOptimalQty_def]; split_ifs with h
      exacts [(isSellerOptimalQty_iff.mp (Classical.choose_spec h)).1, le_rfl]
    · rw [buyerOptimalQty_def]; split_ifs with h
      exacts [(isBuyerOptimalQty_iff.mp (Classical.choose_spec h)).1, le_rfl]
  have hξ_le : ξ ≤ δ₂ / 7 := by
    have hle_b : ξ ≤ buyerOptimalQty (u 1) Set.univ (x 1) 1 π := by
      rw [show ξ = tradeQuantity u (fun _ ↦ Set.univ) x 0 1 1 π from rfl, tradeQuantity_def]
      exact min_le_right _ _
    refine hle_b.trans ?_
    rw [buyerOptimalQty_def]
    split_ifs with hex
    · set ξb := Classical.choose hex
      have hξb := isBuyerOptimalQty_iff.mp (Classical.choose_spec hex)
      let ξ' : ℝ := δ₂ / (4 * π)
      have hξ'_nonneg : 0 ≤ ξ' := by positivity
      have hξ'_feas : x 1 - ξ' • tradeStep 1 π ∈ essentialOrthant Set.univ := by
        rw [essentialOrthant_univ, mem_positiveOrthant_iff]
        intro k
        fin_cases k
        · simp only [Fin.zero_eta, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, x, x₀, tradeStep_apply_zero fin2_one_ne_zero]
          norm_num
          have hcalc : 2 - ξ' * π = 2 - δ₂ / 4 := by dsimp [ξ']; field_simp [hπ_pos.ne']
          linarith
        · simp only [Fin.mk_one, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, x, x₀, tradeStep_apply_self fin2_one_ne_zero]
          norm_num
          linarith
      have hopt := hξb.2.2 ξ' hξ'_nonneg hξ'_feas
      have h1_pos : ∀ η : ℝ, 0 ≤ 2 - η * π → 0 ≤ 1 + η →
          (buyUtility (u 1) (x 1) 1 π η) ^ (4 : ℕ) = (2 - η * π) * (1 + η) := by
        intro η hη0 hη1
        simp only [buyUtility_apply, u, cobbDouglasUtility_apply, β, x, x₀]
        rw [Fin.prod_univ_two]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          tradeStep_apply_zero fin2_one_ne_zero, tradeStep_apply_self fin2_one_ne_zero]
        norm_num
        rw [mul_pow, rpow_quarter_pow_four hη0, rpow_quarter_pow_four hη1]
      have hξb_c0 : 0 ≤ 2 - ξb * π := by
        have hmem := mem_positiveOrthant_iff.mp ((essentialOrthant_univ 1) ▸ hξb.2.1) 0
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          tradeStep_apply_zero fin2_one_ne_zero, x, x₀] at hmem
        norm_num at hmem
        exact sub_nonneg.mpr hmem.le
      have hξb_c1 : 0 ≤ 1 + ξb := by linarith [hξb.1]
      have hξ'_c0 : 0 ≤ 2 - ξ' * π := by dsimp [ξ']; field_simp [hπ_pos.ne']; linarith
      have hξ'_c1 : 0 ≤ 1 + ξ' := by linarith
      have hbuy_nonneg : 0 ≤ buyUtility (u 1) (x 1) 1 π ξ' := by
        simp only [buyUtility_apply, u, cobbDouglasUtility_apply, β, x, x₀]
        rw [Fin.prod_univ_two]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          tradeStep_apply_zero fin2_one_ne_zero, tradeStep_apply_self fin2_one_ne_zero]
        norm_num
        exact mul_nonneg (Real.rpow_nonneg hξ'_c0 _) (Real.rpow_nonneg hξ'_c1 _)
      have hpow4 := pow_le_pow_left₀ hbuy_nonneg hopt 4
      rw [h1_pos ξ' hξ'_c0 hξ'_c1, h1_pos ξb hξb_c0 hξb_c1] at hpow4
      have hquad : (2 - ξ' * π) * (1 + ξ') - (2 - ξb * π) * (1 + ξb) = π * (ξb - ξ') ^ 2 := by
        dsimp [ξ']
        have hne : (4 * π : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        dsimp [π]
        ring
      have hsq_le : π * (ξb - ξ') ^ 2 ≤ 0 := by linarith
      have hsq_zero : (ξb - ξ') ^ 2 = 0 := by nlinarith [sq_nonneg (ξb - ξ')]
      have hξb_eq : ξb = ξ' := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
      rw [hξb_eq]
      dsimp [ξ']
      have hden : (7 : ℝ) ≤ 4 * π := by dsimp [π]; linarith
      exact div_le_div_of_nonneg_left hδ₂_pos.le (by norm_num) hden
    · positivity
  have hexec0 : executeTrade u (fun _ ↦ Set.univ) x 0 1 1 π 0 = x 0 + ξ • tradeStep 1 π :=
    executeTrade_apply_seller _ _ _ _ _ _ _
  rw [hexec0] at hsell
  have hc0 : 0 ≤ 1 + ξ * π := by positivity
  have hc1 : 0 ≤ 1 - ξ := by linarith
  have hu0_init : u 0 (x 0) = 1 := by
    simp [u, cobbDouglasUtility_apply, β, x, x₀, Fin.prod_univ_two]
  have hu0_post : u 0 (x 0 + ξ • tradeStep 1 π) ≤ 1 + δ₂ / 28 := by
    have hprod_eq :
        u 0 (x 0 + ξ • tradeStep 1 π) = ((1 + ξ * π) * (1 - ξ)) ^ (1 / 4 : ℝ) := by
      simp only [u, cobbDouglasUtility_apply, β, x, x₀]
      rw [Fin.prod_univ_two]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tradeStep_apply_zero fin2_one_ne_zero, tradeStep_apply_self fin2_one_ne_zero]
      norm_num
      rw [← sub_eq_add_neg (1 : ℝ) ξ, ← Real.mul_rpow hc0 hc1]
    rw [hprod_eq]
    have hlin := fourth_root_le_linear (mul_nonneg hc0 hc1)
    have hquad_bound : (1 + ξ * π) * (1 - ξ) - 1 ≤ δ₂ / 7 := by
      have hsub : (1 + ξ * π) * (1 - ξ) - 1 = ξ * (1 - δ₂ / 2) - ξ ^ 2 * π := by
        dsimp [π]
        ring
      have hsq_nonneg : 0 ≤ ξ ^ 2 * π := by positivity
      have hle_prod : ξ * (1 - δ₂ / 2) ≤ ξ := by nlinarith
      linarith
    linarith
  have hδ01 : δ 0 1 = 1 - δ₂ := by simp [δ]
  have hδ01_sq : (9 / 16 : ℝ) ≤ (δ 0 1) ^ 2 := by
    rw [hδ01]
    nlinarith
  have hmul_mu : (9 / 16 : ℝ) * μ ≤ μ * (δ 0 1) ^ 2 := by nlinarith
  rw [hu0_init] at hsell
  linarith

/-! ### 5. Example 3 Separable Utility (`Eqs. (5.4)–(5.9)`) and Boundary Stagnation -/

/-- Separable utility function `u(x) = x_0^α + ∑_{j=1}^2 (a_j x_j - (1/2) b_j x_j^2)` in
Eqs. `(5.4)–(5.5)` of Example 3. -/
@[nolint defsWithUnderscore]
noncomputable def separableQuadUtility (α : ℝ) (a b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x.ofLp 0) ^ α + ∑ j : Fin 2, (a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2)

theorem separableQuadUtility_def (α : ℝ) (a b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    separableQuadUtility α a b x =
      (x.ofLp 0) ^ α +
        ∑ j : Fin 2, (a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2) := by
  rfl

@[simp]
theorem separableQuadUtility_apply (α : ℝ) (a b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    separableQuadUtility α a b x =
      (x.ofLp 0) ^ α +
        ∑ j : Fin 2, (a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2) := by
  rfl

/-- Twice continuous differentiability of `separableQuadUtility α a b` on
`{x : EuclideanSpace ℝ (Fin 3) | 0 < x.ofLp 0}` (`Eqs. (5.4)–(5.5)`). -/
theorem separableQuadUtility_contDiffOn (α : ℝ) (a b : Fin 2 → ℝ) :
    ContDiffOn ℝ 2 (separableQuadUtility α a b)
      {x : EuclideanSpace ℝ (Fin 3) | 0 < x.ofLp 0} := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x.ofLp 0}
  have h0 : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x.ofLp 0) ^ α) S :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn).rpow_const_of_ne
      fun x hx ↦ ne_of_gt hx
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦
        a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2) S := by
    intro j _
    have hcoord : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp j.succ) S :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).contDiff).contDiffOn
    exact (contDiffOn_const.mul hcoord).sub (contDiffOn_const.mul (hcoord.pow 2))
  have heq : separableQuadUtility α a b = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (x.ofLp 0) ^ α + ∑ j : Fin 2,
        (a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2) := by
    funext x
    exact separableQuadUtility_def α a b x
  rw [heq]
  exact h0.add (ContDiffOn.sum hj)

/-- Concavity of `separableQuadUtility α a b` on `{x : EuclideanSpace ℝ (Fin 3) | 0 < x.ofLp 0}`
when `α ∈ Set.Ioo 0 1` and `∀ j, 0 ≤ b j` (`Eqs. (5.4)–(5.5)`). -/
theorem separableQuadUtility_concaveOn {α : ℝ} {a b : Fin 2 → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ j : Fin 2, 0 ≤ b j) :
    ConcaveOn ℝ {x : EuclideanSpace ℝ (Fin 3) | 0 < x.ofLp 0} (separableQuadUtility α a b) := by
  refine ⟨fun x hx y hy c d hc hd hcd ↦ ?_, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  · change 0 < x.ofLp 0 at hx
    change 0 < y.ofLp 0 at hy
    change 0 < (c • x + d • y).ofLp 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hc with rfl | hc'
    · simp only [zero_add] at hcd
      simp [hcd, hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos hc' hx) (mul_nonneg hd hy.le)
  · change 0 < x.ofLp 0 at hx
    change 0 < y.ofLp 0 at hy
    have h0 := (Real.concaveOn_rpow hα.1.le hα.2.le).2 hx.le hy.le hc hd hcd
    simp only [smul_eq_mul] at h0
    have hsum :
        ∑ j : Fin 2, (c * (a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2) +
          d * (a j * y.ofLp j.succ - (1 / 2 : ℝ) * b j * (y.ofLp j.succ) ^ 2)) ≤
        ∑ j : Fin 2, (a j * (c * x.ofLp j.succ + d * y.ofLp j.succ) -
          (1 / 2 : ℝ) * b j * (c * x.ofLp j.succ + d * y.ofLp j.succ) ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc_eq : c = 1 - d := by linarith
      have hdiff :
          (a j * (c * x.ofLp j.succ + d * y.ofLp j.succ) -
            (1 / 2 : ℝ) * b j * (c * x.ofLp j.succ + d * y.ofLp j.succ) ^ 2) -
          (c * (a j * x.ofLp j.succ - (1 / 2 : ℝ) * b j * (x.ofLp j.succ) ^ 2) +
            d * (a j * y.ofLp j.succ - (1 / 2 : ℝ) * b j * (y.ofLp j.succ) ^ 2)) =
          (1 / 2 : ℝ) * b j * c * d * (x.ofLp j.succ - y.ofLp j.succ) ^ 2 := by
        rw [hc_eq]
        ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * b j * c * d * (x.ofLp j.succ - y.ofLp j.succ) ^ 2 := by
        have hbj := hb j
        positivity
      linarith
    simp only [separableQuadUtility_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hsum ⊢
    linarith

private lemma separableQuadUtility_hasFDerivAt (α : ℝ) (a b : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx₀ : 0 < x.ofLp 0) :
    HasFDerivAt (separableQuadUtility α a b)
      ((α * (x.ofLp 0) ^ (α - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        ∑ j : Fin 2, (a j - b j * x.ofLp j.succ) • (EuclideanSpace.proj (𝕜 := ℝ) j.succ)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y.ofLp 0) ^ α)
      ((α * (x.ofLp 0) ^ (α - 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    hp0.rpow_const (Or.inl hx₀.ne')
  have hdj : ∀ j : Fin 2,
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          a j * y.ofLp j.succ - (1 / 2 : ℝ) * b j * (y.ofLp j.succ) ^ 2)
        ((a j - b j * x.ofLp j.succ) • (EuclideanSpace.proj (𝕜 := ℝ) j.succ)) x := by
    intro j
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp j.succ)
        (EuclideanSpace.proj (𝕜 := ℝ) j.succ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j.succ).hasFDerivAt
    have h1 := hp.const_mul (a j)
    have h2 := (hp.mul hp).const_mul ((1 / 2 : ℝ) * b j)
    have hsub :
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          a j * y.ofLp j.succ - (1 / 2 : ℝ) * b j * (y.ofLp j.succ) ^ 2) =
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ a j * y.ofLp j.succ) -
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            (1 / 2 : ℝ) * b j *
              ((fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp j.succ) *
                (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp j.succ)) y) := by
      funext y
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have hder :
        (a j - b j * x.ofLp j.succ) • (EuclideanSpace.proj (𝕜 := ℝ) j.succ) =
        a j • (EuclideanSpace.proj (𝕜 := ℝ) j.succ) -
          ((1 / 2 : ℝ) * b j) •
            (x.ofLp j.succ • (EuclideanSpace.proj (𝕜 := ℝ) j.succ) +
              x.ofLp j.succ • (EuclideanSpace.proj (𝕜 := ℝ) j.succ)) := by
      ext v
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsub, hder]
    exact h1.sub h2
  have heq : separableQuadUtility α a b =
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y.ofLp 0) ^ α) +
        ∑ j : Fin 2, fun y : EuclideanSpace ℝ (Fin 3) ↦
          a j * y.ofLp j.succ - (1 / 2 : ℝ) * b j * (y.ofLp j.succ) ^ 2 := by
    funext y
    simp only [separableQuadUtility_apply, Pi.add_apply, Fin.sum_univ_two]
  rw [heq]
  exact hd0.add (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hdj j)

/-- Partial marginal utility of money `∂u/∂x_0(x) = α x_0^{α - 1}` for the separable quadratic
utility in Example 3. -/
theorem separableQuadUtility_partialDeriv_zero (α : ℝ) (a b : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx₀ : 0 < x.ofLp 0) :
    partialDeriv (separableQuadUtility α a b) x 0 = α * (x.ofLp 0) ^ (α - 1) := by
  rw [partialDeriv_def, (separableQuadUtility_hasFDerivAt α a b hx₀).fderiv]
  simp only [add_apply, smul_apply, sum_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  simp [Fin.succ_ne_zero]

/-- Partial marginal utility of non-money good `j + 1` (`j ∈ {0, 1}`):
`∂u/∂x_{j+1}(x) = a_j - b_j x_{j+1}` in Example 3. -/
theorem separableQuadUtility_partialDeriv_succ (α : ℝ) (a b : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx₀ : 0 < x.ofLp 0) (j : Fin 2) :
    partialDeriv (separableQuadUtility α a b) x j.succ = a j - b j * x.ofLp j.succ := by
  rw [partialDeriv_def, (separableQuadUtility_hasFDerivAt α a b hx₀).fderiv]
  simp only [add_apply, smul_apply, sum_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero j).symm),
    mul_zero, zero_add, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Fin.succ_inj, hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Positive coordinate marginal utilities on the bounded box `{x | x_0 > 0, 0 ≤ x_{j+1} ≤ s_j}`
under `0 < α` and `0 < a_j`, `0 < b_j`, `s_j < a_j / b_j` (`Eq. (5.5)`). -/
theorem separableQuadUtility_partialDeriv_pos {α : ℝ} {a b s : Fin 2 → ℝ}
    (hα : 0 < α) (hab : ∀ j : Fin 2, 0 < a j ∧ 0 < b j ∧ s j < a j / b j)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin 3) |
      0 < y.ofLp 0 ∧ ∀ j : Fin 2, y.ofLp j.succ ∈ Set.Icc 0 (s j)})
    (r : Fin 3) :
    0 < partialDeriv (separableQuadUtility α a b) x r := by
  change 0 < x.ofLp 0 ∧ ∀ j : Fin 2, x.ofLp j.succ ∈ Set.Icc 0 (s j) at hx
  cases r using Fin.cases with
  | zero =>
    rw [separableQuadUtility_partialDeriv_zero α a b hx.1]
    exact mul_pos hα (Real.rpow_pos_of_pos hx.1 _)
  | succ j =>
    rw [separableQuadUtility_partialDeriv_succ α a b hx.1 j]
    obtain ⟨_, hbj_pos, hsj⟩ := hab j
    have hlt : s j * b j < a j := (lt_div_iff₀ hbj_pos).mp hsj
    nlinarith [(hx.2 j).2]

/-- Explicit price threshold `p_{ij}(x_i) = (a_{ij} - b_{ij} x_{ij}) / (α_i x_{i0}^{α_i - 1})`
in Eq. `(5.7)` for Example 3. -/
theorem separableQuadUtility_priceThreshold (α : ℝ) (a b : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx₀ : 0 < x.ofLp 0) (j : Fin 2) :
    priceThreshold (separableQuadUtility α a b) x j.succ =
      (a j - b j * x.ofLp j.succ) / (α * (x.ofLp 0) ^ (α - 1)) := by
  rw [priceThreshold_def, separableQuadUtility_partialDeriv_succ α a b hx₀ j,
    separableQuadUtility_partialDeriv_zero α a b hx₀]

/-- Explicit seller objective `u_i(x_i + ξ_j [π_j, -1])` in Eq. `(5.8)` of Example 3. -/
theorem separableQuadUtility_sellUtility_eq (α : ℝ) (a b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (π ξ : ℝ) :
    sellUtility (separableQuadUtility α a b) x j.succ π ξ =
      (x.ofLp 0 + ξ * π) ^ α +
        (a j * (x.ofLp j.succ - ξ) - (1 / 2 : ℝ) * b j * (x.ofLp j.succ - ξ) ^ 2) +
        ∑ k ∈ Finset.univ.erase j,
          (a k * x.ofLp k.succ - (1 / 2 : ℝ) * b k * (x.ofLp k.succ) ^ 2) := by
  simp only [sellUtility_apply, separableQuadUtility_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, tradeStep_apply_zero (Fin.succ_ne_zero j)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    tradeStep_apply_self (Fin.succ_ne_zero j)]
  have hrest :
      ∑ k ∈ Finset.univ.erase j,
        (a k * (x.ofLp k.succ + ξ * (tradeStep j.succ π).ofLp k.succ) -
          (1 / 2 : ℝ) * b k * (x.ofLp k.succ + ξ * (tradeStep j.succ π).ofLp k.succ) ^ 2) =
      ∑ k ∈ Finset.univ.erase j,
        (a k * x.ofLp k.succ - (1 / 2 : ℝ) * b k * (x.ofLp k.succ) ^ 2) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k.succ ≠ j.succ := Fin.succ_inj.ne.mpr (Finset.ne_of_mem_erase hk)
    rw [tradeStep_apply_of_ne (Fin.succ_ne_zero k) hkj]
    ring
  rw [hrest]
  ring

/-- Seller feasibility domain `0 ≤ ξ_j ≤ x_{ij}` in Eq. `(5.8)` for `X_i` in Eq. `(5.6)`. -/
theorem separableQuadUtility_sellFeasible_iff
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ essentialOrthant ({0} : Set (Fin 3)))
    (j : Fin 2) {π ξ : ℝ} (hπ : 0 ≤ π) (hξ : 0 ≤ ξ) :
    x + ξ • tradeStep j.succ π ∈ essentialOrthant ({0} : Set (Fin 3)) ↔ ξ ≤ x.ofLp j.succ := by
  rw [mem_essentialOrthant_iff] at hx ⊢
  have hx0 : 0 < x.ofLp 0 := hx.2 0 (Set.mem_singleton 0)
  simp only [Set.mem_singleton_iff, forall_eq, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, tradeStep_apply_zero (Fin.succ_ne_zero j)]
  constructor
  · intro h
    have hle := h.1 j.succ
    rw [tradeStep_apply_self (Fin.succ_ne_zero j)] at hle
    linarith
  · intro hξ_le
    refine ⟨fun r ↦ ?_, by linarith [mul_nonneg hξ hπ]⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [tradeStep_apply_zero (Fin.succ_ne_zero j)]
      linarith [hx0, mul_nonneg hξ hπ]
    · rcases eq_or_ne r j.succ with rfl | hrj
      · rw [tradeStep_apply_self (Fin.succ_ne_zero j)]
        linarith
      · rw [tradeStep_apply_of_ne hr0 hrj, mul_zero, add_zero]
        exact hx.1 r

/-- Explicit buyer objective `u_i(x_i - ξ_j [π_j, -1])` in Eq. `(5.9)` of Example 3. -/
theorem separableQuadUtility_buyUtility_eq (α : ℝ) (a b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (π ξ : ℝ) :
    buyUtility (separableQuadUtility α a b) x j.succ π ξ =
      (x.ofLp 0 - ξ * π) ^ α +
        (a j * (x.ofLp j.succ + ξ) - (1 / 2 : ℝ) * b j * (x.ofLp j.succ + ξ) ^ 2) +
        ∑ k ∈ Finset.univ.erase j,
          (a k * x.ofLp k.succ - (1 / 2 : ℝ) * b k * (x.ofLp k.succ) ^ 2) := by
  simp only [buyUtility_apply, separableQuadUtility_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tradeStep_apply_zero (Fin.succ_ne_zero j)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    tradeStep_apply_self (Fin.succ_ne_zero j)]
  have hrest :
      ∑ k ∈ Finset.univ.erase j,
        (a k * (x.ofLp k.succ - ξ * (tradeStep j.succ π).ofLp k.succ) -
          (1 / 2 : ℝ) * b k * (x.ofLp k.succ - ξ * (tradeStep j.succ π).ofLp k.succ) ^ 2) =
      ∑ k ∈ Finset.univ.erase j,
        (a k * x.ofLp k.succ - (1 / 2 : ℝ) * b k * (x.ofLp k.succ) ^ 2) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k.succ ≠ j.succ := Fin.succ_inj.ne.mpr (Finset.ne_of_mem_erase hk)
    rw [tradeStep_apply_of_ne (Fin.succ_ne_zero k) hkj]
    ring
  rw [hrest]
  ring

/-- Buyer feasibility domain `0 ≤ ξ_j < x_{i0} / π_j` in Eq. `(5.9)` for `X_i` in Eq. `(5.6)`. -/
theorem separableQuadUtility_buyFeasible_iff
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ essentialOrthant ({0} : Set (Fin 3)))
    (j : Fin 2) {π ξ : ℝ} (hπ : 0 < π) (hξ : 0 ≤ ξ) :
    x - ξ • tradeStep j.succ π ∈ essentialOrthant ({0} : Set (Fin 3)) ↔ ξ < x.ofLp 0 / π := by
  rw [mem_essentialOrthant_iff] at hx ⊢
  simp only [Set.mem_singleton_iff, forall_eq, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tradeStep_apply_zero (Fin.succ_ne_zero j)]
  constructor
  · intro h
    exact (lt_div_iff₀ hπ).mpr (by linarith [h.2])
  · intro hξ_lt
    have hpos0 : 0 < x.ofLp 0 - ξ * π := by
      have := (lt_div_iff₀ hπ).mp hξ_lt
      linarith
    refine ⟨fun r ↦ ?_, hpos0⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [tradeStep_apply_zero (Fin.succ_ne_zero j)]
      exact hpos0.le
    · rcases eq_or_ne r j.succ with rfl | hrj
      · rw [tradeStep_apply_self (Fin.succ_ne_zero j)]
        linarith [hx.1 j.succ]
      · rw [tradeStep_apply_of_ne hr0 hrj, mul_zero, sub_zero]
        exact hx.1 r

/-- Boundary stagnation mechanism in Example 3 (Trial `ν = 2`, lines 1586–1593): when agent `i₀`
holds zero of good `j` (`(x i₀)_j = 0`) while valuing good `j` strictly less than agent `i₁`
(`p_{i₀, j}(x_{i₀}) < p_{i₁, j}(x_{i₁})`), no bilateral trade in good `j` is available in either
direction at any positive premiums `δ > 0`, even though price thresholds do not agree. -/
theorem example3_boundary_stagnation_mechanism {m n : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin (n + 1)))
    {i₀ i₁ : Fin m} {j : Fin (n + 1)}
    (hx₀ : (x i₀).ofLp j = 0)
    (hp : priceThreshold (u i₀) (x i₀) j < priceThreshold (u i₁) (x i₁) j)
    {δ : Fin m → Fin (n + 1) → ℝ} (hδ : ∀ i k, 0 < δ i k) (π : ℝ) :
    ¬ IsTradeAvailable u x δ i₀ i₁ j π ∧ ¬ IsTradeAvailable u x δ i₁ i₀ j π := by
  refine ⟨?_, ?_⟩
  · rw [isTradeAvailable_iff]
    intro h
    linarith [h.2.1]
  · rw [isTradeAvailable_iff, askPrice_def, bidPrice_def]
    intro h
    linarith [h.2.2.1, hδ i₁ j, hδ i₀ j]

/-- When `m = 2`, agent `i₀` holds zero of good `j ≠ 0` (`(x i₀)_j = 0`), and
`p_{i₀, j}(x_{i₀}) ≤ p_{i₁, j}(x_{i₁})`, the equilibrium price formula `(3.5)` gives
`p̄_j = p_{i₁, j}(x_{i₁})`, which satisfies condition `(3.11)` for both agents on good `j` even when
the threshold spread `|p_{i₀, j}(x_{i₀}) - p_{i₁, j}(x_{i₁})|` remains strictly positive. -/
theorem example3_boundary_satisfies_equilibrium_threshold {n : ℕ}
    (u : Fin 2 → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin 2 → EuclideanSpace ℝ (Fin (n + 1)))
    {i₀ i₁ : Fin 2} (hi : i₀ ≠ i₁) {j : Fin (n + 1)} (hj : j ≠ 0)
    (hx₀ : (x i₀).ofLp j = 0)
    (hp : priceThreshold (u i₀) (x i₀) j ≤ priceThreshold (u i₁) (x i₁) j) :
    let pBar : Fin (n + 1) → ℝ :=
      fun k ↦ if k = 0 then 1
        else max (priceThreshold (u i₀) (x i₀) k) (priceThreshold (u i₁) (x i₁) k)
    pBar j = priceThreshold (u i₁) (x i₁) j ∧
      (∀ i : Fin 2,
        (0 < (x i).ofLp j → priceThreshold (u i) (x i) j = pBar j) ∧
          ((x i).ofLp j = 0 → priceThreshold (u i) (x i) j ≤ pBar j)) ∧
      (priceThreshold (u i₀) (x i₀) j < priceThreshold (u i₁) (x i₁) j →
        |priceThreshold (u i₀) (x i₀) j - priceThreshold (u i₁) (x i₁) j| ≠ 0) := by
  intro pBar
  have hpBar : pBar j = priceThreshold (u i₁) (x i₁) j := by
    dsimp [pBar]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact max_eq_right hp
  refine ⟨hpBar, fun i ↦ ?_, fun hlt ↦ abs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne)⟩
  rw [hpBar]
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i <;>
    first
    | exact absurd rfl hi
    | exact ⟨fun hpos ↦ by linarith, fun _ ↦ hp⟩
    | exact ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩

end Papers.arxiv_2305_17577
