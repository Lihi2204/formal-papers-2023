module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concave Inner-Approximation LP, KKT Strong Duality, and Big-M Linearization

Formalizes the one-dimensional concave inner-approximation linear program, its Karush–Kuhn–Tucker
(KKT) single-level reformulation, and the Big-$M$ complementary slackness linearization from
Section 2.1 of Arka Das, Ankur Sinha, and Sachin Jayaswal, *An Exact Algorithm for Optimization
Problems with Inverse S-shaped Function* (`arXiv:2307.13781`):

1. **Inner-approximation LP (`eq:innerapproximation`)**: `innerApproxFeasible`, `innerApproxObj`,
   and `innerApproxVal` define the piecewise-linear inner approximation of a concave function `ψ`
   on `[e, K]` over a finite grid `S ⊆ [e, K]` containing `{e, K}`, together with upper-bound,
   interpolation, monotonicity-in-grid, concavity, nonnegativity, right-endpoint, and strict-gap
   properties.
2. **KKT conditions & exact strong duality (`eq:origConst16`–`eq:origConst22`)**:
   `IsInnerApproxKKT` encodes primal feasibility, stationarity, dual nonnegativity, and
   complementary slackness. Using an elementary adjacent-bracket construction on `S`, we establish
   weak duality, exact attainment, existence of KKT primal-dual tuples, and the exact equivalence
   between LP optimality and existence of KKT multipliers `(α, β, γ)`.
3. **Complementary slackness Big-$M$ linearization (`eq:lin1`–`eq:lin3`)**:
   `IsCompSlackLinearized` models the binary Big-$M$ reformulation via `Optimization.IsBinary`,
   justifies the tight bound `M₃ = 1`, proves equivalence with complementary slackness, and
   constructs a uniform finite bound `M₂ ≥ 0` valid across all `z ∈ [e, K]`.

All proofs use standard Lean axioms.

## Main declarations

- **Inner approximation LP**: `innerApproxFeasible`, `innerApproxObj`, `innerApproxVal`,
  `innerApproxFeasible_mem_Icc`, `innerApproxObj_bddAbove`, `innerApproxObj_le_of_concaveOn`,
  `innerApproxFeasible_nonempty`, `innerApproxVal_le`, `innerApproxObj_le_innerApproxVal`,
  `innerApproxVal_eq_of_mem`, `innerApproxVal_mono`, `concaveOn_innerApproxVal`,
  `innerApproxVal_nonneg`, `innerApproxVal_le_right`, `innerApproxVal_eq_linear_interp`,
  `innerApproxVal_lt_of_strictConcaveOn`.
- **KKT strong duality**: `IsInnerApproxKKT`, `IsInnerApproxKKT.obj_eq_affine`,
  `IsInnerApproxKKT.le_obj`, `IsInnerApproxKKT.obj_eq_innerApproxVal`,
  `exists_isInnerApproxKKT`, `innerApproxVal_attained`,
  `exists_multipliers_of_innerApprox_optimal`, `exists_innerApproxKKT_iff_optimal`.
- **Big-$M$ linearization**: `IsCompSlackLinearized`, `IsCompSlackLinearized.mul_eq_zero`,
  `innerApproxFeasible_le_one`, `exists_compSlackLinearized_of_mul_eq_zero`,
  `exists_compSlackLinearized_one_of_feasible`, `IsInnerApproxKKT.exists_compSlackLinearized`,
  `isInnerApproxKKT_of_compSlackLinearized`, `exists_uniform_bigM2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.13781`), Section 2.1:
- `\label{eq:innerapproximation}`: `innerApproxFeasible`, `innerApproxObj`, `innerApproxVal`.
- `\label{eq:origConst16}`–`\label{eq:origConst22}`: `IsInnerApproxKKT` and strong duality.
- `\label{eq:lin1}`–`\label{eq:lin3}`: `IsCompSlackLinearized`, `innerApproxFeasible_le_one`,
  and `exists_uniform_bigM2`.
-/

public section

namespace Papers.arxiv_2307_13781

/-! ### 1. Inner-approximation linear program (`eq:innerapproximation`) -/

section InnerApproxLP

/-- Feasibility of convex-combination weights `μ` for representing `z` over the finite point set
`S` in the inner-approximation LP (`eq:innerapproximation`). -/
def innerApproxFeasible (S : Finset ℝ) (z : ℝ) (μ : ℝ → ℝ) : Prop :=
  (∀ q ∈ S, 0 ≤ μ q) ∧ (∑ q ∈ S, μ q = 1) ∧ (∑ q ∈ S, μ q * q = z)

/-- Definitional expansion of `innerApproxFeasible`. -/
lemma innerApproxFeasible_def (S : Finset ℝ) (z : ℝ) (μ : ℝ → ℝ) :
    innerApproxFeasible S z μ =
      ((∀ q ∈ S, 0 ≤ μ q) ∧ (∑ q ∈ S, μ q = 1) ∧ (∑ q ∈ S, μ q * q = z)) := by rfl

/-- Characterization of `innerApproxFeasible` as nonnegativity, unit sum, and barycenter `z`. -/
@[simp]
lemma innerApproxFeasible_iff (S : Finset ℝ) (z : ℝ) (μ : ℝ → ℝ) :
    innerApproxFeasible S z μ ↔
      (∀ q ∈ S, 0 ≤ μ q) ∧ (∑ q ∈ S, μ q = 1) ∧ (∑ q ∈ S, μ q * q = z) := by rfl

/-- Objective value `∑_{q ∈ S} μ(q) ψ(q)` of the inner-approximation LP (`eq:innerapproximation`).
-/
def innerApproxObj (ψ : ℝ → ℝ) (S : Finset ℝ) (μ : ℝ → ℝ) : ℝ :=
  ∑ q ∈ S, μ q * ψ q

/-- Definitional expansion of `innerApproxObj`. -/
lemma innerApproxObj_def (ψ : ℝ → ℝ) (S : Finset ℝ) (μ : ℝ → ℝ) :
    innerApproxObj ψ S μ = ∑ q ∈ S, μ q * ψ q := by rfl

/-- Optimal value `ψ̂(z | S)` of the inner-approximation LP (`eq:innerapproximation`). -/
noncomputable def innerApproxVal (ψ : ℝ → ℝ) (S : Finset ℝ) (z : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ, innerApproxFeasible S z μ ∧ v = innerApproxObj ψ S μ}

/-- Definitional expansion of `innerApproxVal`. -/
lemma innerApproxVal_def (ψ : ℝ → ℝ) (S : Finset ℝ) (z : ℝ) :
    innerApproxVal ψ S z =
      sSup {v : ℝ | ∃ μ, innerApproxFeasible S z μ ∧ v = innerApproxObj ψ S μ} := by rfl

private def pointMass [DecidableEq ℝ] (a : ℝ) : ℝ → ℝ :=
  fun q ↦ if q = a then 1 else 0

private lemma sum_pointMass_mul [DecidableEq ℝ] (f : ℝ → ℝ) {S : Finset ℝ} {a : ℝ} (ha : a ∈ S) :
    (∑ q ∈ S, pointMass a q * f q) = f a := by
  have hsum : (∑ q ∈ S, pointMass a q * f q) = ∑ q ∈ S, if q = a then f a else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [pointMass]
    split_ifs with h
    · subst h; ring
    · ring
  rw [hsum]
  simp [ha]

private lemma innerApproxFeasible_pointMass [DecidableEq ℝ] {S : Finset ℝ} {a : ℝ} (ha : a ∈ S) :
    innerApproxFeasible S a (pointMass a) := by
  refine ⟨fun q _ ↦ ?_, ?_, sum_pointMass_mul id ha⟩
  · dsimp [pointMass]
    split_ifs <;> norm_num
  · simpa [mul_one] using sum_pointMass_mul (fun _ ↦ (1 : ℝ)) ha

private noncomputable def twoPointWeight [DecidableEq ℝ] (a b z : ℝ) : ℝ → ℝ :=
  fun q ↦ if q = a then (b - z) / (b - a) else if q = b then (z - a) / (b - a) else 0

private lemma sum_twoPointWeight_mul [DecidableEq ℝ] (f : ℝ → ℝ) {S : Finset ℝ} {a b z : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    (∑ q ∈ S, twoPointWeight a b z q * f q) =
      ((b - z) / (b - a)) * f a + ((z - a) / (b - a)) * f b := by
  have hsub : ({a, b} : Finset ℝ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hsum : (∑ q ∈ S, twoPointWeight a b z q * f q) =
      ∑ q ∈ ({a, b} : Finset ℝ), twoPointWeight a b z q * f q := by
    symm
    refine Finset.sum_subset hsub fun q _ hq ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [twoPointWeight, hq.1, hq.2]
  rw [hsum, Finset.sum_pair hne]
  simp [twoPointWeight, hne.symm]

private lemma innerApproxFeasible_twoPointWeight [DecidableEq ℝ] {S : Finset ℝ} {a b z : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hz : z ∈ Set.Icc a b) :
    innerApproxFeasible S z (twoPointWeight a b z) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hba : b - a ≠ 0 := ne_of_gt hpos
  refine ⟨fun q _ ↦ ?_, ?_, ?_⟩
  · dsimp [twoPointWeight]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr hz.2) (le_of_lt hpos)
    · exact div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hpos)
    · exact le_rfl
  · have h1 := sum_twoPointWeight_mul (z := z) (fun _ ↦ (1 : ℝ)) ha hb (ne_of_lt hab)
    simp only [mul_one] at h1
    rw [h1]
    field_simp [hba]; ring
  · have h2 := sum_twoPointWeight_mul (z := z) id ha hb (ne_of_lt hab)
    simp only [id_eq] at h2
    rw [h2]
    field_simp [hba]; ring

/-- Every feasible barycenter of a grid `S ⊆ [e, K]` lies in `[e, K]`. -/
theorem innerApproxFeasible_mem_Icc {e K : ℝ} {S : Finset ℝ} {z : ℝ} {μ : ℝ → ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hμ : innerApproxFeasible S z μ) :
    z ∈ Set.Icc e K := by
  refine ⟨?_, ?_⟩
  · calc
      e = (∑ q ∈ S, μ q) * e := by rw [hμ.2.1, one_mul]
      _ = ∑ q ∈ S, μ q * e := Finset.sum_mul S μ e
      _ ≤ ∑ q ∈ S, μ q * q := Finset.sum_le_sum fun q hq ↦
          mul_le_mul_of_nonneg_left (hS hq).1 (hμ.1 q hq)
      _ = z := hμ.2.2
  · calc
      z = ∑ q ∈ S, μ q * q := hμ.2.2.symm
      _ ≤ ∑ q ∈ S, μ q * K := Finset.sum_le_sum fun q hq ↦
          mul_le_mul_of_nonneg_left (hS hq).2 (hμ.1 q hq)
      _ = (∑ q ∈ S, μ q) * K := (Finset.sum_mul S μ K).symm
      _ = K := by rw [hμ.2.1, one_mul]

/-- The set of feasible objective values of the inner-approximation LP is bounded above for any
finite grid `S` and any function `ψ`. -/
theorem innerApproxObj_bddAbove (ψ : ℝ → ℝ) (S : Finset ℝ) (z : ℝ) :
    BddAbove {v : ℝ | ∃ μ, innerApproxFeasible S z μ ∧ v = innerApproxObj ψ S μ} := by
  classical
  by_cases hne : S.Nonempty
  · refine ⟨(S.image ψ).max' (hne.image ψ), ?_⟩
    rintro v ⟨μ, hμ, rfl⟩
    rw [innerApproxObj_def]
    calc
      ∑ q ∈ S, μ q * ψ q ≤ ∑ q ∈ S, μ q * (S.image ψ).max' (hne.image ψ) :=
        Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (Finset.le_max' _ _ (Finset.mem_image_of_mem ψ hq)) (hμ.1 q hq)
      _ = (∑ q ∈ S, μ q) * (S.image ψ).max' (hne.image ψ) := (Finset.sum_mul S μ _).symm
      _ = (S.image ψ).max' (hne.image ψ) := by rw [hμ.2.1, one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨0, ?_⟩
    rintro v ⟨μ, hμ, _⟩
    exact absurd (by simpa using hμ.2.1 : (0 : ℝ) = 1) zero_ne_one

/-- For a concave function `ψ` on `[e, K]` and `S ⊆ [e, K]`, every feasible convex combination has
objective value bounded above by `ψ z` (Jensen's inequality). -/
theorem innerApproxObj_le_of_concaveOn {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ} {z : ℝ} {μ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (hμ : innerApproxFeasible S z μ) :
    innerApproxObj ψ S μ ≤ ψ z := by
  have h := hconc.le_map_sum (t := S) (w := μ) (p := id)
    (fun q hq ↦ hμ.1 q hq) hμ.2.1 (fun q hq ↦ hS hq)
  simpa [innerApproxObj_def, smul_eq_mul, hμ.2.2] using h

/-- Whenever `e ∈ S` and `K ∈ S`, every `z ∈ [e, K]` has a feasible weight vector `μ`. -/
theorem innerApproxFeasible_nonempty {e K : ℝ} {S : Finset ℝ} {z : ℝ}
    (he : e ∈ S) (hK : K ∈ S) (hz : z ∈ Set.Icc e K) :
    ∃ μ, innerApproxFeasible S z μ := by
  classical
  rcases eq_or_lt_of_le (hz.1.trans hz.2) with rfl | hlt
  · have hze : z = e := le_antisymm hz.2 hz.1
    subst hze
    exact ⟨pointMass z, innerApproxFeasible_pointMass he⟩
  · exact ⟨twoPointWeight e K z, innerApproxFeasible_twoPointWeight he hK hlt hz⟩

/-- Any feasible solution achieves objective value at most the optimal LP value `innerApproxVal`.
-/
theorem innerApproxObj_le_innerApproxVal {ψ : ℝ → ℝ} {S : Finset ℝ} {z : ℝ} {μ : ℝ → ℝ}
    (hμ : innerApproxFeasible S z μ) :
    innerApproxObj ψ S μ ≤ innerApproxVal ψ S z :=
  le_csSup (innerApproxObj_bddAbove ψ S z) ⟨μ, hμ, rfl⟩

/-- The inner-approximation value `ψ̂(z | S)` underestimates a concave function `ψ` on `[e, K]`.
-/
theorem innerApproxVal_le {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ} {z : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hz : z ∈ Set.Icc e K) :
    innerApproxVal ψ S z ≤ ψ z := by
  obtain ⟨μ₀, hμ₀⟩ := innerApproxFeasible_nonempty he hK hz
  rw [innerApproxVal_def]
  refine csSup_le ⟨innerApproxObj ψ S μ₀, μ₀, hμ₀, rfl⟩ ?_
  rintro v ⟨μ, hμ, rfl⟩
  exact innerApproxObj_le_of_concaveOn hconc hS hμ

/-- Exact interpolation at grid points: if `z ∈ S`, then `innerApproxVal ψ S z = ψ z`. -/
theorem innerApproxVal_eq_of_mem {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ} {z : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hz : z ∈ S) :
    innerApproxVal ψ S z = ψ z := by
  classical
  have hpm : innerApproxFeasible S z (pointMass z) := innerApproxFeasible_pointMass hz
  refine le_antisymm ?_ ?_
  · rw [innerApproxVal_def]
    refine csSup_le ⟨innerApproxObj ψ S (pointMass z), pointMass z, hpm, rfl⟩ ?_
    rintro v ⟨μ, hμ, rfl⟩
    exact innerApproxObj_le_of_concaveOn hconc hS hμ
  · calc
      ψ z = innerApproxObj ψ S (pointMass z) := by
        rw [innerApproxObj_def, sum_pointMass_mul ψ hz]
      _ ≤ innerApproxVal ψ S z := innerApproxObj_le_innerApproxVal hpm

/-- Monotonicity of the inner approximation with respect to enlarging the approximation set
`S ⊆ S'`. -/
theorem innerApproxVal_mono {ψ : ℝ → ℝ} {e K : ℝ} {S S' : Finset ℝ} {z : ℝ}
    (he : e ∈ S) (hK : K ∈ S) (hz : z ∈ Set.Icc e K) (hSS' : S ⊆ S') :
    innerApproxVal ψ S z ≤ innerApproxVal ψ S' z := by
  classical
  obtain ⟨μ₀, hμ₀⟩ := innerApproxFeasible_nonempty he hK hz
  rw [innerApproxVal_def, innerApproxVal_def]
  refine csSup_le_csSup (innerApproxObj_bddAbove ψ S' z)
    ⟨innerApproxObj ψ S μ₀, μ₀, hμ₀, rfl⟩ ?_
  rintro v ⟨μ, hμ, rfl⟩
  let μ' : ℝ → ℝ := fun q ↦ if q ∈ S then μ q else 0
  have hsum : ∀ f : ℝ → ℝ, (∑ q ∈ S', μ' q * f q) = ∑ q ∈ S, μ q * f q := fun f ↦ by
    rw [← Finset.sum_subset hSS' (fun q _ hq ↦ by simp [μ', hq])]
    exact Finset.sum_congr rfl fun q hq ↦ by simp [μ', hq]
  refine ⟨μ', ⟨fun q _ ↦ ?_, ?_, ?_⟩, ?_⟩
  · dsimp [μ']
    split_ifs with hq
    · exact hμ.1 q hq
    · exact le_rfl
  · simpa [mul_one, hμ.2.1] using hsum (fun _ ↦ (1 : ℝ))
  · simpa [hμ.2.2] using hsum id
  · rw [innerApproxObj_def, innerApproxObj_def, hsum ψ]

/-- The inner-approximation value function `z ↦ innerApproxVal ψ S z` is concave on `[e, K]`. -/
theorem concaveOn_innerApproxVal {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ}
    (he : e ∈ S) (hK : K ∈ S) :
    ConcaveOn ℝ (Set.Icc e K) (innerApproxVal ψ S) := by
  refine ⟨convex_Icc e K, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set V := innerApproxVal ψ S (a * x + b * y)
  have hcomb : ∀ μ₁ μ₂, innerApproxFeasible S x μ₁ → innerApproxFeasible S y μ₂ →
      a * innerApproxObj ψ S μ₁ + b * innerApproxObj ψ S μ₂ ≤ V := by
    intro μ₁ μ₂ hμ₁ hμ₂
    let μ : ℝ → ℝ := fun q ↦ a * μ₁ q + b * μ₂ q
    have hlin : ∀ f : ℝ → ℝ, (∑ q ∈ S, μ q * f q) =
        a * (∑ q ∈ S, μ₁ q * f q) + b * (∑ q ∈ S, μ₂ q * f q) := fun f ↦ by
      have hterm : ∀ q ∈ S, μ q * f q = a * (μ₁ q * f q) + b * (μ₂ q * f q) :=
        fun q _ ↦ by dsimp [μ]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hμ : innerApproxFeasible S (a * x + b * y) μ := by
      refine ⟨fun q hq ↦ add_nonneg (mul_nonneg ha (hμ₁.1 q hq)) (mul_nonneg hb (hμ₂.1 q hq)),
        ?_, ?_⟩
      · have h1 := hlin (fun _ ↦ (1 : ℝ))
        simp only [mul_one] at h1
        rw [h1, hμ₁.2.1, hμ₂.2.1]; linarith
      · simpa [hμ₁.2.2, hμ₂.2.2] using hlin id
    have hobj : innerApproxObj ψ S μ = a * innerApproxObj ψ S μ₁ + b * innerApproxObj ψ S μ₂ := by
      simpa [innerApproxObj_def] using hlin ψ
    rw [← hobj]
    exact innerApproxObj_le_innerApproxVal hμ
  obtain ⟨μx₀, hμx₀⟩ := innerApproxFeasible_nonempty he hK hx
  obtain ⟨μy₀, hμy₀⟩ := innerApproxFeasible_nonempty he hK hy
  have hstep1 : ∀ μ₂, innerApproxFeasible S y μ₂ →
      a * innerApproxVal ψ S x + b * innerApproxObj ψ S μ₂ ≤ V := by
    intro μ₂ hμ₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa using hcomb μx₀ μ₂ hμx₀ hμ₂
    · have hsup : innerApproxVal ψ S x ≤ (V - b * innerApproxObj ψ S μ₂) / a := by
        rw [innerApproxVal_def]
        refine csSup_le ⟨innerApproxObj ψ S μx₀, μx₀, hμx₀, rfl⟩ ?_
        rintro v ⟨μ₁, hμ₁, rfl⟩
        rw [le_div_iff₀ ha_pos]
        linarith [hcomb μ₁ μ₂ hμ₁ hμ₂]
      linarith [(le_div_iff₀ ha_pos).mp hsup]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using hstep1 μy₀ hμy₀
  · have hsup : innerApproxVal ψ S y ≤ (V - a * innerApproxVal ψ S x) / b := by
      rw [innerApproxVal_def]
      refine csSup_le ⟨innerApproxObj ψ S μy₀, μy₀, hμy₀, rfl⟩ ?_
      rintro v ⟨μ₂, hμ₂, rfl⟩
      rw [le_div_iff₀ hb_pos]
      linarith [hstep1 μ₂ hμ₂]
    linarith [(le_div_iff₀ hb_pos).mp hsup]

/-- Nonnegativity of `innerApproxVal ψ S z` whenever `ψ` is nonnegative on `S`. -/
theorem innerApproxVal_nonneg {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ} {z : ℝ}
    (he : e ∈ S) (hK : K ∈ S) (hz : z ∈ Set.Icc e K) (hψ : ∀ q ∈ S, 0 ≤ ψ q) :
    0 ≤ innerApproxVal ψ S z := by
  obtain ⟨μ, hμ⟩ := innerApproxFeasible_nonempty he hK hz
  have h0 : 0 ≤ innerApproxObj ψ S μ := by
    rw [innerApproxObj_def]
    exact Finset.sum_nonneg fun q hq ↦ mul_nonneg (hμ.1 q hq) (hψ q hq)
  exact h0.trans (innerApproxObj_le_innerApproxVal hμ)

/-- Upper bound `innerApproxVal ψ S z ≤ ψ K` for a nondecreasing function `ψ` on `[e, K]`. -/
theorem innerApproxVal_le_right {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ} {z : ℝ}
    (hmono : MonotoneOn ψ (Set.Icc e K)) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hz : z ∈ Set.Icc e K) :
    innerApproxVal ψ S z ≤ ψ K := by
  obtain ⟨μ₀, hμ₀⟩ := innerApproxFeasible_nonempty he hK hz
  have hK_mem : K ∈ Set.Icc e K := ⟨hz.1.trans hz.2, le_rfl⟩
  rw [innerApproxVal_def]
  refine csSup_le ⟨innerApproxObj ψ S μ₀, μ₀, hμ₀, rfl⟩ ?_
  rintro v ⟨μ, hμ, rfl⟩
  rw [innerApproxObj_def]
  calc
    ∑ q ∈ S, μ q * ψ q ≤ ∑ q ∈ S, μ q * ψ K := Finset.sum_le_sum fun q hq ↦
        mul_le_mul_of_nonneg_left (hmono (hS hq) hK_mem (hS hq).2) (hμ.1 q hq)
    _ = (∑ q ∈ S, μ q) * ψ K := (Finset.sum_mul S μ (ψ K)).symm
    _ = ψ K := by rw [hμ.2.1, one_mul]

end InnerApproxLP

/-! ### 2. KKT conditions and exact strong duality (`eq:origConst16`–`eq:origConst22`) -/

section KKTDuality

/-- KKT optimality system (`eq:origConst16`–`eq:origConst22`) for the inner-approximation LP
at `z` with primal weights `μ`, affine dual multipliers `(α, β)`, and nonnegativity multipliers
`γ`. -/
def IsInnerApproxKKT (ψ : ℝ → ℝ) (S : Finset ℝ) (z : ℝ)
    (μ : ℝ → ℝ) (α β : ℝ) (γ : ℝ → ℝ) : Prop :=
  innerApproxFeasible S z μ ∧
  (∀ q ∈ S, ψ q - α - β * q + γ q = 0) ∧
  (∀ q ∈ S, 0 ≤ γ q) ∧
  (∀ q ∈ S, μ q * γ q = 0)

/-- Definitional expansion of `IsInnerApproxKKT`. -/
lemma isInnerApproxKKT_def (ψ : ℝ → ℝ) (S : Finset ℝ) (z : ℝ)
    (μ : ℝ → ℝ) (α β : ℝ) (γ : ℝ → ℝ) :
    IsInnerApproxKKT ψ S z μ α β γ =
      (innerApproxFeasible S z μ ∧
        (∀ q ∈ S, ψ q - α - β * q + γ q = 0) ∧
        (∀ q ∈ S, 0 ≤ γ q) ∧
        (∀ q ∈ S, μ q * γ q = 0)) := by rfl

/-- Characterization of `IsInnerApproxKKT`. -/
@[simp]
lemma isInnerApproxKKT_iff (ψ : ℝ → ℝ) (S : Finset ℝ) (z : ℝ)
    (μ : ℝ → ℝ) (α β : ℝ) (γ : ℝ → ℝ) :
    IsInnerApproxKKT ψ S z μ α β γ ↔
      innerApproxFeasible S z μ ∧
      (∀ q ∈ S, ψ q - α - β * q + γ q = 0) ∧
      (∀ q ∈ S, 0 ≤ γ q) ∧
      (∀ q ∈ S, μ q * γ q = 0) := by rfl

/-- Lagrangian identity linking primal objective, dual affine value, and complementarity sum. -/
lemma innerApproxObj_eq_affine_sub {ψ : ℝ → ℝ} {S : Finset ℝ} {z : ℝ} {μ : ℝ → ℝ}
    {α β : ℝ} {γ : ℝ → ℝ} (hμ : innerApproxFeasible S z μ)
    (hstat : ∀ q ∈ S, ψ q - α - β * q + γ q = 0) :
    innerApproxObj ψ S μ = α + β * z - ∑ q ∈ S, μ q * γ q := by
  rw [innerApproxObj_def]
  have hterm : ∀ q ∈ S, μ q * ψ q = α * μ q + β * (μ q * q) - μ q * γ q := by
    intro q hq
    have hq' : ψ q = α + β * q - γ q := by linarith [hstat q hq]
    rw [hq']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hμ.2.1, hμ.2.2, mul_one]

/-- Under the KKT conditions, the primal objective equals the dual affine value `α + β * z`. -/
theorem IsInnerApproxKKT.obj_eq_affine {ψ : ℝ → ℝ} {S : Finset ℝ} {z : ℝ}
    {μ : ℝ → ℝ} {α β : ℝ} {γ : ℝ → ℝ} (h : IsInnerApproxKKT ψ S z μ α β γ) :
    innerApproxObj ψ S μ = α + β * z := by
  rw [innerApproxObj_eq_affine_sub h.1 h.2.1, Finset.sum_eq_zero h.2.2.2, sub_zero]

/-- KKT sufficiency (weak duality + complementary slackness): any KKT primal solution maximizes
`innerApproxObj` over all feasible weight vectors. -/
theorem IsInnerApproxKKT.le_obj {ψ : ℝ → ℝ} {S : Finset ℝ} {z : ℝ}
    {μ μ' : ℝ → ℝ} {α β : ℝ} {γ : ℝ → ℝ} (h : IsInnerApproxKKT ψ S z μ α β γ)
    (hμ' : innerApproxFeasible S z μ') :
    innerApproxObj ψ S μ' ≤ innerApproxObj ψ S μ := by
  rw [h.obj_eq_affine, innerApproxObj_eq_affine_sub hμ' h.2.1]
  have hnonneg : 0 ≤ ∑ q ∈ S, μ' q * γ q :=
    Finset.sum_nonneg fun q hq ↦ mul_nonneg (hμ'.1 q hq) (h.2.2.1 q hq)
  linarith

/-- Any KKT primal solution attains the optimal inner-approximation value `innerApproxVal`. -/
theorem IsInnerApproxKKT.obj_eq_innerApproxVal {ψ : ℝ → ℝ} {S : Finset ℝ} {z : ℝ}
    {μ : ℝ → ℝ} {α β : ℝ} {γ : ℝ → ℝ} (h : IsInnerApproxKKT ψ S z μ α β γ) :
    innerApproxObj ψ S μ = innerApproxVal ψ S z := by
  refine le_antisymm (innerApproxObj_le_innerApproxVal h.1) ?_
  rw [innerApproxVal_def]
  refine csSup_le ⟨innerApproxObj ψ S μ, μ, h.1, rfl⟩ ?_
  rintro v ⟨μ', hμ', rfl⟩
  exact h.le_obj hμ'

private lemma concaveOn_chord_le {ψ : ℝ → ℝ} {e K x y z : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hx : x ∈ Set.Icc e K) (hz : z ∈ Set.Icc e K)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z - y) * ψ x + (y - x) * ψ z ≤ (z - x) * ψ y := by
  have hzx : 0 < z - x := sub_pos.mpr hxz
  have hne : z - x ≠ 0 := ne_of_gt hzx
  have hcomb := hconc.2 hx hz (div_nonneg (sub_nonneg.mpr hyz) (le_of_lt hzx))
    (div_nonneg (sub_nonneg.mpr hxy) (le_of_lt hzx)) (by field_simp [hne]; ring)
  simp only [smul_eq_mul] at hcomb
  rw [show ((z - y) / (z - x)) * x + ((y - x) / (z - x)) * z = y by field_simp [hne]; ring]
    at hcomb
  have h1 := mul_le_mul_of_nonneg_left hcomb (le_of_lt hzx)
  rwa [show (z - x) * (((z - y) / (z - x)) * ψ x + ((y - x) / (z - x)) * ψ z) =
    (z - y) * ψ x + (y - x) * ψ z by field_simp [hne]] at h1

private lemma secant_dual_valid {ψ : ℝ → ℝ} {e K u v : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) (hgap : ∀ q ∈ S, q ≤ u ∨ v ≤ q) :
    ∃ (α β : ℝ) (γ : ℝ → ℝ), (∀ q ∈ S, ψ q - α - β * q + γ q = 0) ∧ (∀ q ∈ S, 0 ≤ γ q) ∧
      γ u = 0 ∧ γ v = 0 ∧
      ∀ q, γ q = ψ u + ((ψ v - ψ u) / (v - u)) * (q - u) - ψ q := by
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hne : v - u ≠ 0 := ne_of_gt hvu
  set β := (ψ v - ψ u) / (v - u)
  set α := ψ u - β * u
  set γ : ℝ → ℝ := fun q ↦ α + β * q - ψ q
  refine ⟨α, β, γ, fun q _ ↦ by dsimp [γ]; ring, fun q hq ↦ ?_, by dsimp [γ, α]; ring,
    by dsimp [γ, α, β]; field_simp [hne]; ring, fun q ↦ by dsimp [γ, α, β]; ring⟩
  have hscaled : (v - u) * ψ q ≤ (v - u) * (α + β * q) := by
    rw [show (v - u) * (α + β * q) = (v - u) * ψ u + (ψ v - ψ u) * (q - u) by
      dsimp [α, β]; field_simp [hne]; ring]
    rcases hgap q hq with hqu | hvq
    · linarith [concaveOn_chord_le hconc (hS hq) (hS hv) hqu (le_of_lt huv)
        (lt_of_le_of_lt hqu huv)]
    · linarith [concaveOn_chord_le hconc (hS hu) (hS hq) (le_of_lt huv) hvq
        (lt_of_lt_of_le huv hvq)]
  have hle : ψ q ≤ α + β * q := le_of_mul_le_mul_left hscaled hvu
  dsimp [γ]; linarith

private lemma exists_adjacent_bracket {e K z : ℝ} {S : Finset ℝ}
    (he : e ∈ S) (hK : K ∈ S) (hz : z ∈ Set.Icc e K) :
    ∃ a ∈ S, ∃ b ∈ S, a ≤ z ∧ z ≤ b ∧ ∀ q ∈ S, q ≤ a ∨ b ≤ q := by
  classical
  let SL := S.filter (· ≤ z)
  let SR := S.filter (z ≤ ·)
  have hSL : SL.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, hz.1⟩⟩
  have hSR : SR.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨hK, hz.2⟩⟩
  refine ⟨SL.max' hSL, (Finset.mem_filter.mp (Finset.max'_mem SL hSL)).1,
    SR.min' hSR, (Finset.mem_filter.mp (Finset.min'_mem SR hSR)).1,
    (Finset.mem_filter.mp (Finset.max'_mem SL hSL)).2,
    (Finset.mem_filter.mp (Finset.min'_mem SR hSR)).2, fun q hq ↦ ?_⟩
  rcases le_total q z with hqz | hzq
  · exact Or.inl (Finset.le_max' SL q (Finset.mem_filter.mpr ⟨hq, hqz⟩))
  · exact Or.inr (Finset.min'_le SR q (Finset.mem_filter.mpr ⟨hq, hzq⟩))

/-- On any gap `[a, b]` between adjacent points of `S`, `innerApproxVal ψ S z` equals the linear
interpolation between `(a, ψ a)` and `(b, ψ b)`. -/
theorem innerApproxVal_eq_linear_interp {ψ : ℝ → ℝ} {e K a b z : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hgap : ∀ q ∈ S, q ≤ a ∨ b ≤ q)
    (hz : z ∈ Set.Icc a b) :
    innerApproxVal ψ S z = ((b - z) / (b - a)) * ψ a + ((z - a) / (b - a)) * ψ b := by
  classical
  obtain ⟨α, β, γ, hstat, hnn, hγa, hγb, _⟩ := secant_dual_valid hconc hS ha hb hab hgap
  have hKKT : IsInnerApproxKKT ψ S z (twoPointWeight a b z) α β γ := by
    refine ⟨innerApproxFeasible_twoPointWeight ha hb hab hz, hstat, hnn, fun q _ ↦ ?_⟩
    dsimp [twoPointWeight]
    split_ifs with h1 h2
    · subst h1; simp [hγa]
    · subst h2; simp [hγb]
    · simp
  rw [← hKKT.obj_eq_innerApproxVal, innerApproxObj_def,
    sum_twoPointWeight_mul ψ ha hb (ne_of_lt hab)]

/-- Strict inner-approximation gap: if `ψ` is concave on `[e, K]` and strictly concave on
`[e, z₀]` with `z₀ ≤ K`, then `innerApproxVal ψ S z < ψ z` at every `z ∈ [e, z₀] \ S`. -/
theorem innerApproxVal_lt_of_strictConcaveOn {ψ : ℝ → ℝ} {e z₀ K z : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hstrict : StrictConcaveOn ℝ (Set.Icc e z₀) ψ)
    (hz₀K : z₀ ≤ K) (he : e ∈ S) (hK : K ∈ S) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (hz : z ∈ Set.Icc e z₀) (hzS : z ∉ S) :
    innerApproxVal ψ S z < ψ z := by
  obtain ⟨a, haS, b, hbS, haz_le, hzb_le, hgap⟩ :=
    exists_adjacent_bracket he hK ⟨hz.1, hz.2.trans hz₀K⟩
  have haz : a < z := lt_of_le_of_ne haz_le fun h ↦ hzS (h ▸ haS)
  have hzb : z < b := lt_of_le_of_ne hzb_le fun h ↦ hzS (h.symm ▸ hbS)
  have hab : a < b := haz.trans hzb
  rw [innerApproxVal_eq_linear_interp hconc hS haS hbS hab hgap ⟨haz_le, hzb_le⟩]
  set m := (a + z) / 2
  have ha_Icc : a ∈ Set.Icc e z₀ := ⟨(hS haS).1, haz_le.trans hz.2⟩
  have hm_Icc : m ∈ Set.Icc e K :=
    ⟨by dsimp [m]; linarith [(hS haS).1, haz], by dsimp [m]; linarith [hz.2, hz₀K, haz]⟩
  have hmid : (1 / 2 : ℝ) * ψ a + (1 / 2 : ℝ) * ψ z < ψ m := by
    have h := hstrict.2 ha_Icc hz (ne_of_lt haz) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * z = m by dsimp [m]; ring] at h
    exact h
  have hmul_mb : (b - z) * ψ m + (z - m) * ψ b ≤ (b - m) * ψ z :=
    concaveOn_chord_le hconc hm_Icc (hS hbS) (by dsimp [m]; linarith) hzb_le
      (by dsimp [m]; linarith)
  have hstrict_scaled : (b - z) * ψ a + (z - a) * ψ b < (b - a) * ψ z := by
    rw [show z - m = (z - a) / 2 by dsimp [m]; ring,
      show b - m = (b - z) + (z - a) / 2 by dsimp [m]; ring] at hmul_mb
    have hstrict_diff : (b - z) * (ψ z - ψ m) < (b - z) * ((ψ z - ψ a) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hzb)
    linarith
  have hpos_ba : 0 < b - a := sub_pos.mpr hab
  refine lt_of_mul_lt_mul_left ?_ (le_of_lt hpos_ba)
  rw [show (b - a) * (((b - z) / (b - a)) * ψ a + ((z - a) / (b - a)) * ψ b) =
    (b - z) * ψ a + (z - a) * ψ b by field_simp [ne_of_gt hpos_ba]]
  exact hstrict_scaled

private lemma exists_isInnerApproxKKT_secant {ψ : ℝ → ℝ} {e K z : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hz : z ∈ Set.Icc e K) :
    ∃ μ α β γ, IsInnerApproxKKT ψ S z μ α β γ ∧
      ((∀ q ∈ S, γ q = 0) ∨
        ∃ u ∈ S, ∃ v ∈ S, u < v ∧
          ∀ q ∈ S, γ q = ψ u + ((ψ v - ψ u) / (v - u)) * (q - u) - ψ q) := by
  classical
  obtain ⟨a, haS, b, hbS, haz, hzb, hgap⟩ := exists_adjacent_bracket he hK hz
  rcases eq_or_lt_of_le (haz.trans hzb) with hab_eq | hab_lt
  · have hzS : z ∈ S := (le_antisymm haz (hab_eq ▸ hzb)) ▸ haS
    let Slt := S.filter (· < z)
    let Sgt := S.filter (z < ·)
    by_cases hlt : Slt.Nonempty
    · set a' := Slt.max' hlt
      have ha'S : a' ∈ S := (Finset.mem_filter.mp (Finset.max'_mem Slt hlt)).1
      have ha'lt : a' < z := (Finset.mem_filter.mp (Finset.max'_mem Slt hlt)).2
      have hgap' : ∀ q ∈ S, q ≤ a' ∨ z ≤ q := fun q hq ↦
        (lt_or_ge q z).imp (fun hqz ↦ Finset.le_max' Slt q (Finset.mem_filter.mpr ⟨hq, hqz⟩)) id
      obtain ⟨α, β, γ, hstat, hnn, _, hγz, hγeq⟩ :=
        secant_dual_valid hconc hS ha'S hzS ha'lt hgap'
      refine ⟨pointMass z, α, β, γ, ⟨innerApproxFeasible_pointMass hzS, hstat, hnn, fun q _ ↦ ?_⟩,
        Or.inr ⟨a', ha'S, z, hzS, ha'lt, fun q _ ↦ hγeq q⟩⟩
      dsimp [pointMass]; split_ifs with hq
      · subst hq; simp [hγz]
      · simp
    · by_cases hgt : Sgt.Nonempty
      · set b' := Sgt.min' hgt
        have hb'S : b' ∈ S := (Finset.mem_filter.mp (Finset.min'_mem Sgt hgt)).1
        have hzb' : z < b' := (Finset.mem_filter.mp (Finset.min'_mem Sgt hgt)).2
        have hgap' : ∀ q ∈ S, q ≤ z ∨ b' ≤ q := fun q hq ↦
          (le_or_gt q z).imp id (fun hzq ↦ Finset.min'_le Sgt q (Finset.mem_filter.mpr ⟨hq, hzq⟩))
        obtain ⟨α, β, γ, hstat, hnn, hγz, _, hγeq⟩ :=
          secant_dual_valid hconc hS hzS hb'S hzb' hgap'
        refine ⟨pointMass z, α, β, γ, ⟨innerApproxFeasible_pointMass hzS, hstat, hnn, fun q _ ↦ ?_⟩,
          Or.inr ⟨z, hzS, b', hb'S, hzb', fun q _ ↦ hγeq q⟩⟩
        dsimp [pointMass]; split_ifs with hq
        · subst hq; simp [hγz]
        · simp
      · have hsing : ∀ q ∈ S, q = z := fun q hq ↦ by
          rcases lt_trichotomy q z with h1 | h2 | h3
          · exact absurd ⟨q, Finset.mem_filter.mpr ⟨hq, h1⟩⟩ hlt
          · exact h2
          · exact absurd ⟨q, Finset.mem_filter.mpr ⟨hq, h3⟩⟩ hgt
        exact ⟨pointMass z, ψ z, 0, fun _ ↦ 0,
          ⟨innerApproxFeasible_pointMass hzS, fun q hq ↦ by rw [hsing q hq]; ring,
            fun _ _ ↦ le_rfl, fun _ _ ↦ mul_zero _⟩, Or.inl (fun _ _ ↦ rfl)⟩
  · obtain ⟨α, β, γ, hstat, hnn, hγa, hγb, hγeq⟩ :=
      secant_dual_valid hconc hS haS hbS hab_lt hgap
    refine ⟨twoPointWeight a b z, α, β, γ,
      ⟨innerApproxFeasible_twoPointWeight haS hbS hab_lt ⟨haz, hzb⟩, hstat, hnn, fun q _ ↦ ?_⟩,
      Or.inr ⟨a, haS, b, hbS, hab_lt, fun q _ ↦ hγeq q⟩⟩
    dsimp [twoPointWeight]; split_ifs with h1 h2
    · subst h1; simp [hγa]
    · subst h2; simp [hγb]
    · simp

/-- Existence of a primal-dual KKT solution to the inner-approximation LP for any concave `ψ` on
`[e, K]` and grid `S ⊆ [e, K]` containing `{e, K}`. -/
theorem exists_isInnerApproxKKT {ψ : ℝ → ℝ} {e K z : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hz : z ∈ Set.Icc e K) :
    ∃ μ α β γ, IsInnerApproxKKT ψ S z μ α β γ := by
  obtain ⟨μ, α, β, γ, hKKT, _⟩ := exists_isInnerApproxKKT_secant hconc he hK hS hz
  exact ⟨μ, α, β, γ, hKKT⟩

/-- Attainment of the supremum in `innerApproxVal`. -/
theorem innerApproxVal_attained {ψ : ℝ → ℝ} {e K z : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hz : z ∈ Set.Icc e K) :
    ∃ μ, innerApproxFeasible S z μ ∧ innerApproxObj ψ S μ = innerApproxVal ψ S z := by
  obtain ⟨μ, _, _, _, hKKT⟩ := exists_isInnerApproxKKT hconc he hK hS hz
  exact ⟨μ, hKKT.1, hKKT.obj_eq_innerApproxVal⟩

/-- KKT necessity (exact strong duality): every optimal primal weight vector `μ` admits KKT
multipliers `(α, β, γ)` satisfying `IsInnerApproxKKT`. -/
theorem exists_multipliers_of_innerApprox_optimal {ψ : ℝ → ℝ} {e K z : ℝ} {S : Finset ℝ}
    {μ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) (hμ : innerApproxFeasible S z μ)
    (hopt : innerApproxObj ψ S μ = innerApproxVal ψ S z) :
    ∃ α β γ, IsInnerApproxKKT ψ S z μ α β γ := by
  have hz : z ∈ Set.Icc e K := innerApproxFeasible_mem_Icc hS hμ
  obtain ⟨_, α, β, γ, hKKT⟩ := exists_isInnerApproxKKT hconc he hK hS hz
  have hval : innerApproxVal ψ S z = α + β * z := by
    rw [← hKKT.obj_eq_innerApproxVal, hKKT.obj_eq_affine]
  have hsum_zero : (∑ q ∈ S, μ q * γ q) = 0 := by
    linarith [innerApproxObj_eq_affine_sub hμ hKKT.2.1]
  have hcs : ∀ q ∈ S, μ q * γ q = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      mul_nonneg (hμ.1 q hq) (hKKT.2.2.1 q hq)).mp hsum_zero
  exact ⟨α, β, γ, hμ, hKKT.2.1, hKKT.2.2.1, hcs⟩

/-- Exact equivalence between LP optimality of `μ` for `eq:innerapproximation` and existence of
KKT multipliers `(α, β, γ)` satisfying `eq:origConst16`–`eq:origConst22`. -/
theorem exists_innerApproxKKT_iff_optimal {ψ : ℝ → ℝ} {e K z : ℝ} {S : Finset ℝ} {μ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) :
    (∃ α β γ, IsInnerApproxKKT ψ S z μ α β γ) ↔
      innerApproxFeasible S z μ ∧ innerApproxObj ψ S μ = innerApproxVal ψ S z :=
  ⟨fun ⟨_, _, _, h⟩ ↦ ⟨h.1, h.obj_eq_innerApproxVal⟩, fun ⟨hμ, hopt⟩ ↦
    exists_multipliers_of_innerApprox_optimal hconc he hK hS hμ hopt⟩

end KKTDuality

/-! ### 3. Complementary slackness Big-$M$ linearization (`eq:lin1`–`eq:lin3`) -/

section BigMLinearization

/-- Big-$M$ binary linearization (`eq:lin1`–`eq:lin3`) of the complementary slackness constraints
`μ q * γ q = 0` (`eq:origConst19`) with binary switches `u q ∈ {0, 1}`. -/
def IsCompSlackLinearized (S : Finset ℝ) (M₂ M₃ : ℝ) (μ γ u : ℝ → ℝ) : Prop :=
  ∀ q ∈ S, 0 ≤ γ q ∧ 0 ≤ μ q ∧ Optimization.IsBinary (u q) ∧
    γ q ≤ M₂ * u q ∧ μ q ≤ M₃ * (1 - u q)

/-- Definitional expansion of `IsCompSlackLinearized`. -/
lemma isCompSlackLinearized_def (S : Finset ℝ) (M₂ M₃ : ℝ) (μ γ u : ℝ → ℝ) :
    IsCompSlackLinearized S M₂ M₃ μ γ u =
      (∀ q ∈ S, 0 ≤ γ q ∧ 0 ≤ μ q ∧ Optimization.IsBinary (u q) ∧
        γ q ≤ M₂ * u q ∧ μ q ≤ M₃ * (1 - u q)) := by rfl

/-- Characterization of `IsCompSlackLinearized`. -/
@[simp]
lemma isCompSlackLinearized_iff (S : Finset ℝ) (M₂ M₃ : ℝ) (μ γ u : ℝ → ℝ) :
    IsCompSlackLinearized S M₂ M₃ μ γ u ↔
      ∀ q ∈ S, 0 ≤ γ q ∧ 0 ≤ μ q ∧ Optimization.IsBinary (u q) ∧
        γ q ≤ M₂ * u q ∧ μ q ≤ M₃ * (1 - u q) := by rfl

/-- The Big-$M$ binary constraints enforce exact complementary slackness `μ q * γ q = 0`. -/
theorem IsCompSlackLinearized.mul_eq_zero {S : Finset ℝ} {M₂ M₃ : ℝ} {μ γ u : ℝ → ℝ}
    (h : IsCompSlackLinearized S M₂ M₃ μ γ u) :
    ∀ q ∈ S, μ q * γ q = 0 := by
  intro q hq
  obtain ⟨hγ0, hμ0, hu, hγM, hμM⟩ := h q hq
  rcases (Optimization.isBinary_iff (u q)).mp hu with h0 | h1
  · have hγeq : γ q = 0 := le_antisymm (by simpa [h0] using hγM) hγ0
    rw [hγeq, mul_zero]
  · have hμeq : μ q = 0 := le_antisymm (by simpa [h1] using hμM) hμ0
    rw [hμeq, zero_mul]

/-- Every primal weight `μ q` in a feasible inner-approximation solution satisfies `μ q ≤ 1`,
justifying the choice `M₃ = 1` in `eq:lin2`. -/
theorem innerApproxFeasible_le_one {S : Finset ℝ} {z : ℝ} {μ : ℝ → ℝ}
    (hμ : innerApproxFeasible S z μ) :
    ∀ q ∈ S, μ q ≤ 1 := by
  intro q hq
  rw [← hμ.2.1]
  exact Finset.single_le_sum hμ.1 hq

/-- Converse of Big-$M$ linearization: complementary slackness with uniform bounds `γ ≤ M₂` and
`μ ≤ M₃` admits a binary selector `u` satisfying `IsCompSlackLinearized`. -/
theorem exists_compSlackLinearized_of_mul_eq_zero {S : Finset ℝ} {M₂ M₃ : ℝ} {μ γ : ℝ → ℝ}
    (h : ∀ q ∈ S, 0 ≤ γ q ∧ γ q ≤ M₂ ∧ 0 ≤ μ q ∧ μ q ≤ M₃ ∧ μ q * γ q = 0) :
    ∃ u : ℝ → ℝ, IsCompSlackLinearized S M₂ M₃ μ γ u := by
  classical
  refine ⟨fun q ↦ if γ q = 0 then 0 else 1, fun q hq ↦ ?_⟩
  obtain ⟨hγ0, hγM, hμ0, hμM, hmul⟩ := h q hq
  by_cases h0 : γ q = 0
  · refine ⟨hγ0, hμ0, by simp [h0], by simp [h0], by simpa [h0] using hμM⟩
  · have hμ_zero : μ q = 0 := (mul_eq_zero.mp hmul).resolve_right h0
    refine ⟨hγ0, hμ0, by simp [h0], by simpa [h0] using hγM, by simp [h0, hμ_zero]⟩

/-- Specialization of `exists_compSlackLinearized_of_mul_eq_zero` to `M₃ = 1` for feasible primal
weights `μ`. -/
theorem exists_compSlackLinearized_one_of_feasible {S : Finset ℝ} {z M₂ : ℝ} {μ γ : ℝ → ℝ}
    (hμ : innerApproxFeasible S z μ)
    (hγ : ∀ q ∈ S, 0 ≤ γ q ∧ γ q ≤ M₂ ∧ μ q * γ q = 0) :
    ∃ u : ℝ → ℝ, IsCompSlackLinearized S M₂ 1 μ γ u :=
  exists_compSlackLinearized_of_mul_eq_zero fun q hq ↦
    ⟨(hγ q hq).1, (hγ q hq).2.1, hμ.1 q hq, innerApproxFeasible_le_one hμ q hq, (hγ q hq).2.2⟩

/-- Any KKT tuple whose dual slacks satisfy `γ q ≤ M₂` on `S` admits a Big-$M$ binary
linearization with `M₃ = 1`. -/
theorem IsInnerApproxKKT.exists_compSlackLinearized {ψ : ℝ → ℝ} {S : Finset ℝ} {z M₂ : ℝ}
    {μ : ℝ → ℝ} {α β : ℝ} {γ : ℝ → ℝ}
    (h : IsInnerApproxKKT ψ S z μ α β γ) (hM₂ : ∀ q ∈ S, γ q ≤ M₂) :
    ∃ u : ℝ → ℝ, IsCompSlackLinearized S M₂ 1 μ γ u :=
  exists_compSlackLinearized_one_of_feasible h.1 fun q hq ↦
    ⟨h.2.2.1 q hq, hM₂ q hq, h.2.2.2 q hq⟩

/-- Replacing complementary slackness by its Big-$M$ linearization preserves `IsInnerApproxKKT`. -/
theorem isInnerApproxKKT_of_compSlackLinearized {ψ : ℝ → ℝ} {S : Finset ℝ} {z M₂ M₃ : ℝ}
    {μ : ℝ → ℝ} {α β : ℝ} {γ u : ℝ → ℝ}
    (hfeas : innerApproxFeasible S z μ) (hstat : ∀ q ∈ S, ψ q - α - β * q + γ q = 0)
    (hlin : IsCompSlackLinearized S M₂ M₃ μ γ u) :
    IsInnerApproxKKT ψ S z μ α β γ :=
  ⟨hfeas, hstat, fun q hq ↦ (hlin q hq).1, hlin.mul_eq_zero⟩

/-- Existence of a uniform Big-$M$ constant `M₂ ≥ 0` (independent of `z ∈ [e, K]`) such that every
`z ∈ [e, K]` admits a KKT solution whose complementary slackness is linearized with `(M₂, 1)`. -/
theorem exists_uniform_bigM2 {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z ∈ Set.Icc e K,
      ∃ μ α β γ u, IsInnerApproxKKT ψ S z μ α β γ ∧
        IsCompSlackLinearized S M₂ 1 μ γ u := by
  let term : ℝ → ℝ → ℝ → ℝ :=
    fun u v q ↦ |ψ u + ((ψ v - ψ u) / (v - u)) * (q - u) - ψ q|
  let M₂ : ℝ := ∑ u ∈ S, ∑ v ∈ S, ∑ q ∈ S, term u v q
  have hterm_nn : ∀ u v q, 0 ≤ term u v q := fun _ _ _ ↦ abs_nonneg _
  have hinner_nn : ∀ u v, 0 ≤ ∑ q ∈ S, term u v q :=
    fun u v ↦ Finset.sum_nonneg fun q _ ↦ hterm_nn u v q
  have hmid_nn : ∀ u, 0 ≤ ∑ v ∈ S, ∑ q ∈ S, term u v q :=
    fun u ↦ Finset.sum_nonneg fun v _ ↦ hinner_nn u v
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun u _ ↦ hmid_nn u
  refine ⟨M₂, hM₂_nn, fun z hz ↦ ?_⟩
  obtain ⟨μ, α, β, γ, hKKT, hγ_form⟩ := exists_isInnerApproxKKT_secant hconc he hK hS hz
  have hγ_le : ∀ q ∈ S, γ q ≤ M₂ := by
    intro q hq
    rcases hγ_form with hzero | ⟨u₀, hu₀, v₀, hv₀, _, hγ_eq⟩
    · rw [hzero q hq]; exact hM₂_nn
    · calc
        γ q ≤ term u₀ v₀ q := by rw [hγ_eq q hq]; exact le_abs_self _
        _ ≤ ∑ q' ∈ S, term u₀ v₀ q' := Finset.single_le_sum (fun q' _ ↦ hterm_nn u₀ v₀ q') hq
        _ ≤ ∑ v' ∈ S, ∑ q' ∈ S, term u₀ v' q' :=
          Finset.single_le_sum (fun v' _ ↦ hinner_nn u₀ v') hv₀
        _ ≤ M₂ := Finset.single_le_sum (fun u' _ ↦ hmid_nn u') hu₀
  obtain ⟨u, hu⟩ := hKKT.exists_compSlackLinearized hγ_le
  exact ⟨μ, α, β, γ, u, hKKT, hu⟩

end BigMLinearization

end Papers.arxiv_2307_13781

end
