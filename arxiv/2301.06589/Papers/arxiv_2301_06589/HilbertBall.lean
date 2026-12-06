module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Plastic pairs of
   metric spaces", arXiv:2301.06589, https://arxiv.org/abs/2301.06589v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127435. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Plasticity
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Introductory Plasticity Characterizations and the Real Hilbert Unit Ball

This module formalizes the introductory definitions and counterexample of V. Kadets and
O. Zavarzina, *Plastic pairs of metric spaces* (`arXiv:2301.06589v1`, Section 1). We establish
characterization theorems connecting expand-contract plasticity, strong plasticity, uniform
plasticity, plastic pairs, and plasticity moduli directly to the canonical predicates and moduli
in `PaperLib.Topology.MetricSpace.Plasticity`, and construct the nonlinear sphere-valued shift
`x ↦ (√(1 - ‖x‖²), x₀, x₁, …)` on the closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2`, proving that
the unit ball of `ℓ₂` is expand-contract plastic but not strongly plastic under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2301_06589.isECPlasticSpace_iff_bijective_isNoncontractive`,
  `Papers.arxiv_2301_06589.isStronglyPlasticSpace_iff_expand_contract`,
  `Papers.arxiv_2301_06589.self_expand_contract_iff_isNoncontractive_isometry`,
  `Papers.arxiv_2301_06589.isUniformlyStronglyPlasticSpace_iff_forall_eps`,
  `Papers.arxiv_2301_06589.isUniformlyECPlasticSpace_iff_forall_eps`: single-space plasticity
  characterizations on `Metric.*`.
- `Papers.arxiv_2301_06589.isECPlasticPair_iff_bijective_isNoncontractive`,
  `Papers.arxiv_2301_06589.isStronglyPlasticPair_iff_isNoncontractive_isometry`,
  `Papers.arxiv_2301_06589.plasticityModulus_eq_sSup_bijective_defects`,
  `Papers.arxiv_2301_06589.strongPlasticityModulus_eq_sSup_map_defects`,
  `Papers.arxiv_2301_06589.isUniformlyECPlasticPair_iff_modulus_pos`,
  `Papers.arxiv_2301_06589.isUniformlyStronglyPlasticPair_iff_modulus_pos`: pair plasticity and
  modulus characterizations on `Metric.*`.
- `Papers.arxiv_2301_06589.HilbertSeq`, `Papers.arxiv_2301_06589.HilbertUnitBall`,
  `Papers.arxiv_2301_06589.hilbertBallShift`,
  `Papers.arxiv_2301_06589.isNoncontractive_hilbertBallShift`,
  `Papers.arxiv_2301_06589.isMetricExpansion_hilbertBallShift`,
  `Papers.arxiv_2301_06589.isECPlasticSpace_hilbertUnitBall`,
  `Papers.arxiv_2301_06589.not_isStronglyPlasticSpace_hilbertUnitBall`,
  `Papers.arxiv_2301_06589.hilbertUnitBall_ecPlastic_and_not_stronglyPlastic`: the nonlinear
  `ℓ₂`-ball shift and proof that `B_{ℓ₂}` is EC-plastic yet not strongly plastic.

## Source correspondence

- Definition 1.1 (`main.tex`, lines 100–101): `isECPlasticSpace_iff_bijective_isNoncontractive`,
  `isECPlasticSpace_iff_expand_contract`
- Definition 1.2 (`main.tex`, lines 105–106): `isStronglyPlasticSpace_iff_expand_contract`,
  `isStronglyPlasticSpace_iff_isNoncontractive_isometry`,
  `self_expand_contract_iff_isNoncontractive_isometry`
- Example 1.3 (`main.tex`, lines 112–123): `HilbertSeq`, `HilbertUnitBall`, `hilbertBallShift`,
  `isNoncontractive_hilbertBallShift`, `dist_hilbertZero_hilbertBasisZero`,
  `dist_hilbertBallShift_hilbertZero_hilbertBasisZero`, `isMetricExpansion_hilbertBallShift`,
  `not_isometry_hilbertBallShift`, `isECPlasticSpace_hilbertUnitBall`,
  `not_isStronglyPlasticSpace_hilbertUnitBall`,
  `hilbertUnitBall_ecPlastic_and_not_stronglyPlastic`
- Definition 1.4 (`main.tex`, lines 127–135): `isUniformlyStronglyPlasticSpace_iff_forall_eps`,
  `isUniformlyECPlasticSpace_iff_forall_eps`
- Definition 1.5 (`main.tex`, lines 139–140): `isECPlasticPair_iff_bijective_isNoncontractive`,
  `isECPlasticPair_iff_expand_contract`, `isStronglyPlasticPair_iff_isNoncontractive_isometry`,
  `isStronglyPlasticPair_iff_expand_contract`
- Definition 1.6 (`main.tex`, lines 146–149): `plasticityModulus_eq_sSup_bijective_defects`,
  `strongPlasticityModulus_eq_sSup_map_defects`, `isUniformlyECPlasticPair_iff_modulus_pos`,
  `isUniformlyECPlasticPair_iff_forall_eps`, `isUniformlyStronglyPlasticPair_iff_modulus_pos`,
  `isUniformlyStronglyPlasticPair_iff_forall_eps`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06589

open Function Metric Set
open scoped ENNReal NNReal

/-! ### Introductory characterizations of space and pair plasticity -/

section IntroductoryCharacterizations
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A metric space `X` is expand-contract plastic if and only if every self-bijection `f : X → X`
satisfying `dist x y ≤ dist (f x) (f y)` for all `x, y : X` is an isometry. -/
theorem isECPlasticSpace_iff_bijective_isNoncontractive :
    IsECPlasticSpace X ↔
      ∀ f : X → X, Bijective f → (∀ x y : X, dist x y ≤ dist (f x) (f y)) → Isometry f := by
  simp only [isECPlasticSpace_iff, isNoncontractive_iff]

/-- A metric space `X` is expand-contract plastic if and only if every self-bijection `f : X → X`
that strictly increases some pairwise distance also strictly decreases some pairwise distance. -/
theorem isECPlasticSpace_iff_expand_contract :
    IsECPlasticSpace X ↔
      ∀ f : X → X, Bijective f →
        (∃ x y : X, dist x y < dist (f x) (f y)) → ∃ x' y' : X, dist (f x') (f y') < dist x' y' :=
  isECPlasticSpace_iff_exists_lt

/-- A metric space `X` is strongly plastic if and only if for every map `f : X → X`, the existence
of `x, y : X` with `dist x y < dist (f x) (f y)` implies the existence of `x', y' : X` with
`dist (f x') (f y') < dist x' y'`. -/
theorem isStronglyPlasticSpace_iff_expand_contract :
    IsStronglyPlasticSpace X ↔
      ∀ f : X → X,
        (∃ x y : X, dist x y < dist (f x) (f y)) → ∃ x' y' : X, dist (f x') (f y') < dist x' y' :=
  isStronglyPlasticSpace_iff_exists_lt

/-- A metric space `X` is strongly plastic if and only if every noncontractive map `f : X → X` is
an isometric embedding. -/
theorem isStronglyPlasticSpace_iff_isNoncontractive_isometry :
    IsStronglyPlasticSpace X ↔ ∀ f : X → X, IsNoncontractive f → Isometry f :=
  isStronglyPlasticSpace_iff

/-- On any metric space `X`, the expand-contract property for arbitrary self-maps `f : X → X` is
equivalent to requiring every noncontractive self-map `f : X → X` to be an isometric embedding. -/
theorem self_expand_contract_iff_isNoncontractive_isometry :
    (∀ f : X → X,
        (∃ x y : X, dist x y < dist (f x) (f y)) → ∃ x' y' : X, dist (f x') (f y') < dist x' y') ↔
      ∀ f : X → X, IsNoncontractive f → Isometry f :=
  isStronglyPlasticSpace_iff_exists_lt.symm.trans isStronglyPlasticSpace_iff

/-- A metric space `X` is uniformly strongly plastic if and only if for every `ε > 0` there exists
`δ > 0` such that every self-map `f : X → X` expanding some pairwise distance by strictly more
than `ε` contracts some pairwise distance by strictly more than `δ`. -/
theorem isUniformlyStronglyPlasticSpace_iff_forall_eps :
    IsUniformlyStronglyPlasticSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → X,
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ :=
  isUniformlyStronglyPlasticSpace_iff_exists_pos

/-- A metric space `X` is uniformly expand-contract plastic if and only if for every `ε > 0` there
exists `δ > 0` such that every self-bijection `f : X → X` expanding some pairwise distance by
strictly more than `ε` contracts some pairwise distance by strictly more than `δ`. -/
theorem isUniformlyECPlasticSpace_iff_forall_eps :
    IsUniformlyECPlasticSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → X, Bijective f →
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ :=
  isUniformlyECPlasticSpace_iff_exists_pos

/-- A pair `(X, Y)` of metric spaces is expand-contract plastic if and only if every
noncontractive bijection `f : X → Y` is an isometry. -/
theorem isECPlasticPair_iff_bijective_isNoncontractive :
    IsECPlasticPair X Y ↔ ∀ f : X → Y, Bijective f → IsNoncontractive f → Isometry f :=
  isECPlasticPair_iff

/-- A pair `(X, Y)` of metric spaces is expand-contract plastic if and only if every bijection
`f : X → Y` strictly increasing some pairwise distance also strictly decreases some pairwise
distance. -/
theorem isECPlasticPair_iff_expand_contract :
    IsECPlasticPair X Y ↔
      ∀ f : X → Y, Bijective f →
        (∃ x y : X, dist x y < dist (f x) (f y)) → ∃ x' y' : X, dist (f x') (f y') < dist x' y' :=
  isECPlasticPair_iff_exists_lt

/-- A pair `(X, Y)` of metric spaces is strongly plastic if and only if every noncontractive map
`f : X → Y` is an isometric embedding. -/
theorem isStronglyPlasticPair_iff_isNoncontractive_isometry :
    IsStronglyPlasticPair X Y ↔ ∀ f : X → Y, IsNoncontractive f → Isometry f :=
  isStronglyPlasticPair_iff

/-- A pair `(X, Y)` of metric spaces is strongly plastic if and only if every map `f : X → Y`
strictly increasing some pairwise distance also strictly decreases some pairwise distance. -/
theorem isStronglyPlasticPair_iff_expand_contract :
    IsStronglyPlasticPair X Y ↔
      ∀ f : X → Y,
        (∃ x y : X, dist x y < dist (f x) (f y)) → ∃ x' y' : X, dist (f x') (f y') < dist x' y' :=
  isStronglyPlasticPair_iff_exists_lt

/-- For any pair `(X, Y)` of metric spaces and any `ε : ℝ`, `plasticityModulus X Y ε` equals the
supremum in `ℝ≥0∞` of all `δ ≥ 0` such that every bijection `f : X → Y` expanding some pairwise
distance by strictly more than `ε` contracts some pairwise distance by strictly more than `δ`. -/
theorem plasticityModulus_eq_sSup_bijective_defects (ε : ℝ) :
    plasticityModulus X Y ε =
      sSup {r : ℝ≥0∞ | ∃ δ : ℝ,
        (0 ≤ δ ∧ ∀ f : X → Y, Bijective f →
          (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
          ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ) ∧ r = ENNReal.ofReal δ} := by
  simp only [plasticityModulus_def, isAdmissiblePlasticityDefect_iff]

/-- For any pair `(X, Y)` of metric spaces and any `ε : ℝ`, `strongPlasticityModulus X Y ε` equals
the supremum in `ℝ≥0∞` of all `δ ≥ 0` such that every map `f : X → Y` expanding some pairwise
distance by strictly more than `ε` contracts some pairwise distance by strictly more than `δ`. -/
theorem strongPlasticityModulus_eq_sSup_map_defects (ε : ℝ) :
    strongPlasticityModulus X Y ε =
      sSup {r : ℝ≥0∞ | ∃ δ : ℝ,
        (0 ≤ δ ∧ ∀ f : X → Y,
          (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
          ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ) ∧ r = ENNReal.ofReal δ} := by
  simp only [strongPlasticityModulus_def, isAdmissibleStrongPlasticityDefect_iff]

/-- A pair `(X, Y)` of metric spaces is uniformly expand-contract plastic if and only if its
plasticity modulus `plasticityModulus X Y ε` is strictly positive for every `ε > 0`. -/
theorem isUniformlyECPlasticPair_iff_modulus_pos :
    IsUniformlyECPlasticPair X Y ↔ ∀ ε > 0, 0 < plasticityModulus X Y ε :=
  isUniformlyECPlasticPair_iff

/-- A pair `(X, Y)` of metric spaces is uniformly expand-contract plastic if and only if for every
`ε > 0` there exists `δ > 0` such that every bijection `f : X → Y` expanding some pairwise
distance by strictly more than `ε` contracts some pairwise distance by strictly more than `δ`. -/
theorem isUniformlyECPlasticPair_iff_forall_eps :
    IsUniformlyECPlasticPair X Y ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → Y, Bijective f →
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ :=
  isUniformlyECPlasticPair_iff_exists_pos

/-- A pair `(X, Y)` of metric spaces is uniformly strongly plastic if and only if its strong
plasticity modulus `strongPlasticityModulus X Y ε` is strictly positive for every `ε > 0`. -/
theorem isUniformlyStronglyPlasticPair_iff_modulus_pos :
    IsUniformlyStronglyPlasticPair X Y ↔ ∀ ε > 0, 0 < strongPlasticityModulus X Y ε :=
  isUniformlyStronglyPlasticPair_iff

/-- A pair `(X, Y)` of metric spaces is uniformly strongly plastic if and only if for every
`ε > 0` there exists `δ > 0` such that every map `f : X → Y` expanding some pairwise distance by
strictly more than `ε` contracts some pairwise distance by strictly more than `δ`. -/
theorem isUniformlyStronglyPlasticPair_iff_forall_eps :
    IsUniformlyStronglyPlasticPair X Y ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → Y,
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ :=
  isUniformlyStronglyPlasticPair_iff_exists_pos

end IntroductoryCharacterizations

/-! ### The closed unit ball of `ℓ₂` is expand-contract plastic but not strongly plastic -/

/-- The canonical real Hilbert sequence space `ℓ₂ = lp (fun _ : ℕ ↦ ℝ) 2`. -/
abbrev HilbertSeq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The closed unit ball `{x : HilbertSeq | dist x 0 ≤ 1}` of `ℓ₂`. -/
abbrev HilbertUnitBall : Type := Metric.closedBall (0 : HilbertSeq) 1

private def prependSeq (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => x n

private lemma hasSum_prependSeq_rpow (a : ℝ) (x : HilbertSeq) :
    HasSum (fun n : ℕ ↦ ‖prependSeq a x n‖ ^ (2 : ℝ≥0∞).toReal) (a ^ 2 + ‖x‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hx : HasSum (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm hp x
  have hshift :
      HasSum (fun n : ℕ ↦ ‖prependSeq a x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ 2) := hx
  have hzero : ‖prependSeq a x 0‖ ^ (2 : ℝ≥0∞).toReal = a ^ 2 := by simp [prependSeq]
  have hsum := HasSum.zero_add (f := fun n : ℕ ↦ ‖prependSeq a x n‖ ^ (2 : ℝ≥0∞).toReal) hshift
  rwa [hzero] at hsum

private lemma memℓp_prependSeq (a : ℝ) (x : HilbertSeq) : Memℓp (prependSeq a x) 2 :=
  memℓp_gen (hasSum_prependSeq_rpow a x).summable

private noncomputable def hilbertCons (a : ℝ) (x : HilbertSeq) : HilbertSeq :=
  ⟨prependSeq a x, memℓp_prependSeq a x⟩

private lemma norm_hilbertCons_sq (a : ℝ) (x : HilbertSeq) :
    ‖hilbertCons a x‖ ^ 2 = a ^ 2 + ‖x‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have h1 :
      HasSum (fun n : ℕ ↦ ‖hilbertCons a x n‖ ^ (2 : ℝ≥0∞).toReal) (‖hilbertCons a x‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm hp (hilbertCons a x)
  exact h1.unique (hasSum_prependSeq_rpow a x)

private lemma hilbertCons_sub (a b : ℝ) (x y : HilbertSeq) :
    hilbertCons a x - hilbertCons b y = hilbertCons (a - b) (x - y) := by
  ext n; cases n <;> rfl

/-- For every `x` in the closed unit ball of `HilbertSeq`, the sequence with initial coordinate
`√(1 - ‖x‖²)` followed by the coordinates of `x` belongs to `ℓ₂`. -/
theorem memℓp_hilbertBallShiftSeq (x : Metric.closedBall (0 : HilbertSeq) 1) :
    Memℓp (fun n : ℕ ↦ match n with
      | 0 => Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)
      | k + 1 => (x : HilbertSeq) k) 2 :=
  memℓp_prependSeq (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)) (x : HilbertSeq)

private lemma norm_hilbertBallShift_val_sq (x : Metric.closedBall (0 : HilbertSeq) 1) :
    ‖hilbertCons (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)) (x : HilbertSeq)‖ ^ 2 = 1 := by
  have hx : ‖(x : HilbertSeq)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have hsub : 0 ≤ 1 - ‖(x : HilbertSeq)‖ ^ 2 := by nlinarith [norm_nonneg (x : HilbertSeq)]
  rw [norm_hilbertCons_sq, Real.sq_sqrt hsub]; ring

private lemma hilbertBallShift_val_mem (x : Metric.closedBall (0 : HilbertSeq) 1) :
    hilbertCons (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)) (x : HilbertSeq) ∈
      Metric.closedBall (0 : HilbertSeq) 1 := by
  rw [mem_closedBall_zero_iff]
  have hsq := norm_hilbertBallShift_val_sq x
  nlinarith [norm_nonneg (hilbertCons (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)) (x : HilbertSeq))]

/-- The nonlinear coordinate shift on the closed unit ball of `ℓ₂`, sending
`x = (x₀, x₁, …)` to `(√(1 - ‖x‖²), x₀, x₁, …)`. -/
noncomputable def hilbertBallShift :
    Metric.closedBall (0 : HilbertSeq) 1 → Metric.closedBall (0 : HilbertSeq) 1 :=
  fun x ↦ ⟨hilbertCons (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)) (x : HilbertSeq),
    hilbertBallShift_val_mem x⟩

@[simp] theorem hilbertBallShift_apply_zero (x : Metric.closedBall (0 : HilbertSeq) 1) :
    (hilbertBallShift x : HilbertSeq) 0 = Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2) := by rfl

@[simp] theorem hilbertBallShift_apply_succ (x : Metric.closedBall (0 : HilbertSeq) 1) (n : ℕ) :
    (hilbertBallShift x : HilbertSeq) (n + 1) = (x : HilbertSeq) n := by rfl

/-- Every vector in the image of `hilbertBallShift` has squared norm equal to `1`. -/
theorem norm_hilbertBallShift_sq (x : Metric.closedBall (0 : HilbertSeq) 1) :
    ‖(hilbertBallShift x : HilbertSeq)‖ ^ 2 = 1 :=
  norm_hilbertBallShift_val_sq x

/-- Every vector in the image of `hilbertBallShift` has norm equal to `1`. -/
theorem norm_hilbertBallShift (x : Metric.closedBall (0 : HilbertSeq) 1) :
    ‖(hilbertBallShift x : HilbertSeq)‖ = 1 := by
  have hsq := norm_hilbertBallShift_sq x
  nlinarith [norm_nonneg (hilbertBallShift x : HilbertSeq)]

/-- `hilbertBallShift` maps the closed unit ball of `ℓ₂` into the unit sphere of `ℓ₂`. -/
theorem hilbertBallShift_mem_sphere (x : Metric.closedBall (0 : HilbertSeq) 1) :
    (hilbertBallShift x : HilbertSeq) ∈ Metric.sphere (0 : HilbertSeq) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_hilbertBallShift x)

/-- Squared-distance identity for `hilbertBallShift`: the squared distance between
`hilbertBallShift x` and `hilbertBallShift y` equals
`(√(1 - ‖x‖²) - √(1 - ‖y‖²))² + dist x y ^ 2`. -/
theorem dist_hilbertBallShift_sq (x y : Metric.closedBall (0 : HilbertSeq) 1) :
    dist (hilbertBallShift x) (hilbertBallShift y) ^ 2 =
      (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2) - Real.sqrt (1 - ‖(y : HilbertSeq)‖ ^ 2)) ^ 2 +
        dist x y ^ 2 := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖hilbertCons (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2)) (x : HilbertSeq) -
      hilbertCons (Real.sqrt (1 - ‖(y : HilbertSeq)‖ ^ 2)) (y : HilbertSeq)‖ ^ 2 = _
  rw [hilbertCons_sub, norm_hilbertCons_sq]

/-- The nonlinear shift `hilbertBallShift` on the closed unit ball of `ℓ₂` is noncontractive. -/
theorem isNoncontractive_hilbertBallShift : IsNoncontractive hilbertBallShift := by
  rw [isNoncontractive_iff]
  intro x y
  have hsq : dist x y ^ 2 ≤ dist (hilbertBallShift x) (hilbertBallShift y) ^ 2 := by
    rw [dist_hilbertBallShift_sq]
    linarith [sq_nonneg
      (Real.sqrt (1 - ‖(x : HilbertSeq)‖ ^ 2) - Real.sqrt (1 - ‖(y : HilbertSeq)‖ ^ 2))]
  nlinarith [dist_nonneg (x := x) (y := y),
    dist_nonneg (x := hilbertBallShift x) (y := hilbertBallShift y)]

/-- The origin `0` viewed as an element of the closed unit ball of `HilbertSeq`. -/
noncomputable def hilbertZero : Metric.closedBall (0 : HilbertSeq) 1 := ⟨0, by simp⟩

/-- The first standard unit vector `(1, 0, 0, …)` in the closed unit ball of `HilbertSeq`. -/
noncomputable def hilbertBasisZero : Metric.closedBall (0 : HilbertSeq) 1 :=
  ⟨lp.single 2 0 (1 : ℝ), by rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num)]; simp⟩

/-- The distance between `hilbertZero` and `hilbertBasisZero` in `B_{ℓ₂}` is `1`. -/
theorem dist_hilbertZero_hilbertBasisZero : dist hilbertZero hilbertBasisZero = 1 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(0 : HilbertSeq) - lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
  rw [zero_sub, norm_neg, lp.norm_single (by norm_num)]; simp

/-- `hilbertBallShift` maps `hilbertZero` and `hilbertBasisZero` to distance `√2`. -/
theorem dist_hilbertBallShift_hilbertZero_hilbertBasisZero :
    dist (hilbertBallShift hilbertZero) (hilbertBallShift hilbertBasisZero) = Real.sqrt 2 := by
  have hnorm0 : ‖(hilbertZero : HilbertSeq)‖ = 0 := norm_zero
  have hnorm1 : ‖(hilbertBasisZero : HilbertSeq)‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single (by norm_num)]; simp
  have hsq :
      dist (hilbertBallShift hilbertZero) (hilbertBallShift hilbertBasisZero) ^ 2 = 2 := by
    rw [dist_hilbertBallShift_sq, hnorm0, hnorm1, dist_hilbertZero_hilbertBasisZero]; norm_num
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  nlinarith [dist_nonneg
      (x := hilbertBallShift hilbertZero) (y := hilbertBallShift hilbertBasisZero),
    Real.sqrt_nonneg 2]

/-- `hilbertBallShift` is a metric expansion on the closed unit ball of `ℓ₂`. -/
theorem isMetricExpansion_hilbertBallShift : IsMetricExpansion hilbertBallShift := by
  rw [isMetricExpansion_iff]
  refine ⟨isNoncontractive_hilbertBallShift, hilbertZero, hilbertBasisZero, ?_⟩
  rw [dist_hilbertZero_hilbertBasisZero, dist_hilbertBallShift_hilbertZero_hilbertBasisZero]
  have hlt : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- `hilbertBallShift` is not an isometric embedding on the closed unit ball of `ℓ₂`. -/
theorem not_isometry_hilbertBallShift : ¬ Isometry hilbertBallShift :=
  isNoncontractive_hilbertBallShift.not_isometry_iff_isMetricExpansion.mpr
    isMetricExpansion_hilbertBallShift

/-- The closed unit ball of the real Hilbert space `ℓ₂` is expand-contract plastic. -/
theorem isECPlasticSpace_hilbertUnitBall :
    IsECPlasticSpace (Metric.closedBall (0 : HilbertSeq) 1) :=
  isECPlasticSpace_closedBall_of_innerProductSpace (0 : HilbertSeq) 1

/-- The closed unit ball of the real Hilbert space `ℓ₂` is not strongly plastic. -/
theorem not_isStronglyPlasticSpace_hilbertUnitBall :
    ¬ IsStronglyPlasticSpace (Metric.closedBall (0 : HilbertSeq) 1) := by
  rw [isStronglyPlasticSpace_iff_not_exists_isMetricExpansion]
  push Not
  exact ⟨hilbertBallShift, isMetricExpansion_hilbertBallShift⟩

/-- The closed unit ball of the real Hilbert space `ℓ₂` is not uniformly strongly plastic. -/
theorem not_isUniformlyStronglyPlasticSpace_hilbertUnitBall :
    ¬ IsUniformlyStronglyPlasticSpace (Metric.closedBall (0 : HilbertSeq) 1) :=
  fun h ↦ not_isStronglyPlasticSpace_hilbertUnitBall h.isStronglyPlasticSpace

/-- The closed unit ball of `ℓ₂` is expand-contract plastic yet fails to be strongly plastic. -/
theorem hilbertUnitBall_ecPlastic_and_not_stronglyPlastic :
    IsECPlasticSpace (Metric.closedBall (0 : HilbertSeq) 1) ∧
      ¬ IsStronglyPlasticSpace (Metric.closedBall (0 : HilbertSeq) 1) :=
  ⟨isECPlasticSpace_hilbertUnitBall, not_isStronglyPlasticSpace_hilbertUnitBall⟩

end Papers.arxiv_2301_06589
