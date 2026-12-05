module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02515.SummabilityPreservers
public import Papers.arxiv_2307_02515.KorovkinAlgebraic
public import Papers.arxiv_2307_02515.KorovkinPeriodic
public import PaperLib.Analysis.SequenceSpace.Summability.LacunaryCesaro
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Korovkin Statements I & II, `ℓ^∞` Extension, Ideal Convergence, and Strong `w^p`-Cesàro

This module formalizes Remark 2.4 (in `ℓ^∞([a, b], ℝ)`) and the first group of applications in
Section 3 of `main.tex` (`arXiv:2307.02515v1`):
* Korovkin's Statement I on `C([0, 1], ℝ)` and Statement II on `C(AddCircle (2 * Real.pi), ℝ)` for
  general linear summability methods, together with their verification via relaxed norm or order
  inequality preservation and classical uniform norm convergence.
* Remark 2.4 for positive linear operators `C([a, b], ℝ) →ₚ[ℝ] lp (fun _ : Set.Icc a b ↦ ℝ) ∞`
  taking values in the Banach lattice `ℓ^∞([a, b], ℝ)` of all bounded real-valued functions.
* Theorem 3.1 and Corollary 3.2: Korovkin's Statements I and II for `I`-convergence induced by any
  proper ideal `I : Order.Ideal (Set ℕ)`.
* Example 3.3: the perturbed Bernstein operator family `(1 + 1_A(n)) B_n` for an infinite set
  `A ∈ I` in a regular proper ideal `I`, which `I`-converges on `C([0, 1], ℝ)` while failing to
  converge uniformly on every test monomial `1`, `t`, `t^2`.
* Remark 3.4: natural summability methods agreeing with an admissible proper ideal `I` on bounded
  sequences, satisfying Korovkin's Statements I and II for operator sequences with bounded
  `(L_n 1)`.
* Corollary 3.5: strong `w^p`-Cesàro convergence (`0 < p < ∞`), its regularity and relaxed
  inequality preservation, Connor's (1988) equivalence with statistical convergence on bounded
  sequences, and Korovkin's Statements I and II for statistical and strong `w^p`-Cesàro convergence.

## Main declarations

* `Papers.arxiv_2307_02515.KorovkinStatementI`, `Papers.arxiv_2307_02515.KorovkinStatementII`,
  `Papers.arxiv_2307_02515.korovkinStatementI_of_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.korovkinStatementI_of_preservesRelaxedOrderInequalities`,
  `Papers.arxiv_2307_02515.korovkinStatementII_of_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.korovkinStatementII_of_preservesRelaxedOrderInequalities`,
  `Papers.arxiv_2307_02515.normSummabilityMethod_korovkinStatementI`,
  `Papers.arxiv_2307_02515.normSummabilityMethod_korovkinStatementII`.
* `Papers.arxiv_2307_02515.continuousMapToLpInfty`,
  `Papers.arxiv_2307_02515.norm_continuousMapToLpInfty`,
  `Papers.arxiv_2307_02515.korovkin_Icc_to_lpInfty_iff`.
* `Papers.arxiv_2307_02515.idealSummabilityMethod_korovkinStatementI`,
  `Papers.arxiv_2307_02515.idealSummabilityMethod_korovkinStatementII`.
* `Papers.arxiv_2307_02515.bernsteinIdealPerturbation`,
  `Papers.arxiv_2307_02515.bernsteinIdealPerturbation_convergesTo`,
  `Papers.arxiv_2307_02515.bernsteinIdealPerturbation_convergesTo_test`,
  `Papers.arxiv_2307_02515.not_tendsto_bernsteinIdealPerturbation_test`.
* `Papers.arxiv_2307_02515.SummabilityMethod.IsNatural`,
  `Papers.arxiv_2307_02515.SummabilityMethod.IsNatural.korovkinStatementI_of_bdd`,
  `Papers.arxiv_2307_02515.SummabilityMethod.IsNatural.korovkinStatementII_of_bdd`.
* `Papers.arxiv_2307_02515.TendstoStrongCesaroP`,
  `Papers.arxiv_2307_02515.strongCesaroPSummabilityMethod`,
  `Papers.arxiv_2307_02515.strongCesaroPSummabilityMethod_isRegular`,
  `Papers.arxiv_2307_02515.strongCesaroPSummabilityMethod_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.strongCesaroPSummabilityMethod_preservesInequalities`,
  `Papers.arxiv_2307_02515.tendstoStrongCesaroP_iff_statistical_of_bounded`,
  `Papers.arxiv_2307_02515.statisticalSummabilityMethod_korovkinStatementI`,
  `Papers.arxiv_2307_02515.statisticalSummabilityMethod_korovkinStatementII`,
  `Papers.arxiv_2307_02515.strongCesaroPSummabilityMethod_korovkinStatementI`,
  `Papers.arxiv_2307_02515.strongCesaroPSummabilityMethod_korovkinStatementII`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 2 Remark 2.4
and Section 3):
* Remark 2.4 (lines 283–285): `continuousMapToLpInfty`, `norm_continuousMapToLpInfty`,
  `korovkin_Icc_to_lpInfty_iff`.
* Korovkin's Statement I & Statement II (lines 335–353): `KorovkinStatementI`,
  `KorovkinStatementII`, and preservation/norm corollaries.
* Theorem 3.1 & Corollary 3.2 (lines 377–403): `idealSummabilityMethod_korovkinStatementI`,
  `idealSummabilityMethod_korovkinStatementII`.
* Example 3.3 (lines 407–418): `bernsteinIdealPerturbation`,
  `bernsteinIdealPerturbation_convergesTo`, `bernsteinIdealPerturbation_convergesTo_test`,
  `not_tendsto_bernsteinIdealPerturbation_test`.
* Remark 3.4 (`\label{nota}`, lines 420–425): `SummabilityMethod.IsNatural`,
  `SummabilityMethod.IsNatural.korovkinStatementI_of_bdd`,
  `SummabilityMethod.IsNatural.korovkinStatementII_of_bdd`.
* Corollary 3.5 (lines 427–437): `TendstoStrongCesaroP`, `strongCesaroPSummabilityMethod`,
  `tendstoStrongCesaroP_iff_statistical_of_bounded`, and Korovkin Statements I & II for
  statistical and strong `w^p`-Cesàro convergence.

## Formalization Notes

None beyond those documented in `KorovkinAlgebraic.lean` and `KorovkinPeriodic.lean` (the
`ε`-relaxed inequality hypothesis inherited from Theorem 2.3 and Theorem 2.7, and the admissibility
hypothesis `Order.Ideal.fin ℕ ≤ I` in Example 3.3 so finite initial indices such as `n = 0` lie in
`I`).
-/

public section

namespace Papers.arxiv_2307_02515

open Filter Finset Set PaperLib
open scoped ENNReal Topology

local instance instFactPosTwoMulPiApps : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Korovkin's Statement I and Statement II -/

section KorovkinStatements

/-- Korovkin's Statement I for a summability method `R` on `C([0, 1], ℝ)`: every sequence of
positive linear operators `L_n : C([0, 1], ℝ) →ₚ[ℝ] C([0, 1], ℝ)` `R`-converges to the identity
on all of `C([0, 1], ℝ)` if and only if it `R`-converges on `1`, `t`, and `t^2`. -/
@[expose]
def KorovkinStatementI (R : SummabilityMethod C(unitInterval, ℝ)) : Prop :=
  ∀ L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ),
    (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo

/-- Definitional unfolding of `KorovkinStatementI`. -/
lemma korovkinStatementI_def (R : SummabilityMethod C(unitInterval, ℝ)) :
    KorovkinStatementI R =
      (∀ L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ),
        (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
          R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
            R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
            R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo) := rfl

/-- Characterization of `KorovkinStatementI`. -/
@[simp, grind =]
lemma korovkinStatementI_iff {R : SummabilityMethod C(unitInterval, ℝ)} :
    KorovkinStatementI R ↔
      ∀ L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ),
        (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
          R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
            R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
            R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo := Iff.rfl

/-- Korovkin's Statement II for a summability method `R` on `C(AddCircle (2 * Real.pi), ℝ)`: every
sequence of positive linear operators `L_n` `R`-converges to the identity on all of
`C(AddCircle (2 * Real.pi), ℝ)` if and only if it `R`-converges on `1`, `sin`, and `cos`. -/
@[expose]
def KorovkinStatementII (R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)) : Prop :=
  ∀ L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ),
    (∀ f : C(AddCircle (2 * Real.pi), ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n periodicOne) periodicOne ∧
        R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos

/-- Definitional unfolding of `KorovkinStatementII`. -/
lemma korovkinStatementII_def (R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)) :
    KorovkinStatementII R =
      (∀ L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ),
        (∀ f : C(AddCircle (2 * Real.pi), ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
          R.ConvergesTo (fun n ↦ L n periodicOne) periodicOne ∧
            R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
            R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos) := rfl

/-- Characterization of `KorovkinStatementII`. -/
@[simp, grind =]
lemma korovkinStatementII_iff {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)} :
    KorovkinStatementII R ↔
      ∀ L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ),
        (∀ f : C(AddCircle (2 * Real.pi), ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
          R.ConvergesTo (fun n ↦ L n periodicOne) periodicOne ∧
            R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
            R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos := Iff.rfl

/-- Any summability method on `C([0, 1], ℝ)` preserving relaxed norm inequalities satisfies
Korovkin's Statement I. -/
theorem korovkinStatementI_of_preservesRelaxedInequalities
    {R : SummabilityMethod C(unitInterval, ℝ)} (hR : R.PreservesRelaxedInequalities) :
    KorovkinStatementI R :=
  fun L ↦ korovkin_algebraic_of_preservesRelaxedInequalities R hR L

/-- Any summability method on `C([0, 1], ℝ)` preserving relaxed order-inequalities satisfies
Korovkin's Statement I. -/
theorem korovkinStatementI_of_preservesRelaxedOrderInequalities
    {R : SummabilityMethod C(unitInterval, ℝ)} (hR : R.PreservesRelaxedOrderInequalities) :
    KorovkinStatementI R :=
  fun L ↦ korovkin_algebraic_of_preservesRelaxedOrderInequalities R hR L

/-- Any summability method on `C(AddCircle (2 * Real.pi), ℝ)` preserving relaxed norm inequalities
satisfies Korovkin's Statement II. -/
theorem korovkinStatementII_of_preservesRelaxedInequalities
    {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)} (hR : R.PreservesRelaxedInequalities) :
    KorovkinStatementII R :=
  fun L ↦ korovkin_periodic_iff (Or.inl hR) L

/-- Any summability method on `C(AddCircle (2 * Real.pi), ℝ)` preserving relaxed
order-inequalities satisfies Korovkin's Statement II. -/
theorem korovkinStatementII_of_preservesRelaxedOrderInequalities
    {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)}
    (hR : R.PreservesRelaxedOrderInequalities) :
    KorovkinStatementII R :=
  fun L ↦ korovkin_periodic_iff (Or.inr hR) L

/-- Classical uniform norm convergence on `C([0, 1], ℝ)` satisfies Korovkin's Statement I. -/
theorem normSummabilityMethod_korovkinStatementI :
    KorovkinStatementI (normSummabilityMethod C(unitInterval, ℝ)) :=
  korovkinStatementI_of_preservesRelaxedInequalities
    (normSummabilityMethod_preservesRelaxedInequalities _)

/-- Classical uniform norm convergence on `C(AddCircle (2 * Real.pi), ℝ)` satisfies Korovkin's
Statement II. -/
theorem normSummabilityMethod_korovkinStatementII :
    KorovkinStatementII (normSummabilityMethod C(AddCircle (2 * Real.pi), ℝ)) :=
  korovkinStatementII_of_preservesRelaxedInequalities
    (normSummabilityMethod_preservesRelaxedInequalities _)

end KorovkinStatements

/-! ### Bounded Real-Valued Functions `ℓ^∞([a, b], ℝ)` -/

section BoundedFunctionsLpInfty

/-- Canonical embedding of `C([a, b], ℝ)` into `lp (fun _ : Set.Icc a b ↦ ℝ) ∞`, the Banach
lattice of all bounded real-valued functions on `[a, b]` equipped with the supremum norm. -/
@[expose]
noncomputable def continuousMapToLpInfty {a b : ℝ} (f : C(Set.Icc a b, ℝ)) :
    lp (fun _ : Set.Icc a b ↦ ℝ) ∞ :=
  ⟨fun x ↦ f x, memℓp_infty ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩⟩

/-- Definitional unfolding of `continuousMapToLpInfty`. -/
lemma continuousMapToLpInfty_def {a b : ℝ} (f : C(Set.Icc a b, ℝ)) :
    continuousMapToLpInfty f =
      ⟨fun x ↦ f x, memℓp_infty ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩⟩ := rfl

/-- Pointwise evaluation of `continuousMapToLpInfty`. -/
@[simp, grind =]
lemma continuousMapToLpInfty_apply {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    continuousMapToLpInfty f x = f x := rfl

/-- The embedding `continuousMapToLpInfty : C([a, b], ℝ) → lp (fun _ : Set.Icc a b ↦ ℝ) ∞` is
isometric. -/
theorem norm_continuousMapToLpInfty {a b : ℝ} (f : C(Set.Icc a b, ℝ)) :
    ‖continuousMapToLpInfty f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦ ?_
    rw [continuousMapToLpInfty_apply]
    exact f.norm_coe_le_norm x
  · rw [ContinuousMap.norm_le f (norm_nonneg _)]
    intro x
    rw [← continuousMapToLpInfty_apply f x]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (continuousMapToLpInfty f) x

private lemma abs_apply_le_apply_abs_lpInfty {X ι : Type*} [TopologicalSpace X]
    (L : C(X, ℝ) →ₚ[ℝ] lp (fun _ : ι ↦ ℝ) ∞) (g : C(X, ℝ)) (x : ι) :
    |L g x| ≤ L |g| x := by
  have hle : L g ≤ L |g| := L.monotone (ContinuousMap.le_def.mpr fun t ↦ le_abs_self (g t))
  have hneg : L (-|g|) ≤ L g := L.monotone (ContinuousMap.le_def.mpr fun t ↦ neg_abs_le (g t))
  rw [map_neg] at hneg
  exact abs_le.mpr ⟨hneg x, hle x⟩

private lemma abs_apply_sub_le_korovkin_Icc_to_lpInfty {a b : ℝ}
    (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (L : C(Set.Icc a b, ℝ) →ₚ[ℝ] lp (fun _ : Set.Icc a b ↦ ℝ) ∞) (x : Set.Icc a b),
      |L f x - f x| ≤
        ε + C * (|L 1 x - 1| + |L (iccTestOne a b) x - (x : ℝ)| +
          |L (iccTestTwo a b) x - (x : ℝ) ^ 2|) := by
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  let K : ℝ := 2 * M / δ ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hosc : ∀ (x t : Set.Icc a b), |f t - f x| ≤ ε / 2 + K * ((t : ℝ) - x) ^ 2 := by
    intro x t
    by_cases htx : dist t x < δ
    · have hlt := hδ htx
      rw [Real.dist_eq] at hlt
      linarith [show 0 ≤ K * ((t : ℝ) - x) ^ 2 by positivity]
    · have hsq : 1 ≤ ((t : ℝ) - x) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ_pos)]
        have hdist : δ ≤ |(t : ℝ) - x| := by
          simpa [Subtype.dist_eq, Real.dist_eq] using not_lt.mp htx
        simpa [sq_abs] using pow_le_pow_left₀ hδ_pos.le hdist 2
      have hfx : |f t - f x| ≤ 2 * M := by
        have ht : |f t| ≤ ‖f‖ := f.norm_coe_le_norm t
        have hx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
        linarith [abs_sub (f t) (f x)]
      have hscale : 2 * M ≤ K * ((t : ℝ) - x) ^ 2 := by
        dsimp only [K]
        calc
          2 * M = 2 * M * 1 := (mul_one _).symm
          _ ≤ 2 * M * (((t : ℝ) - x) ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (2 * M / δ ^ 2) * ((t : ℝ) - x) ^ 2 := by ring
      linarith
  let R : ℝ := max |a| |b|
  let C : ℝ := max 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun L x ↦ ?_⟩
  let ψ : C(Set.Icc a b, ℝ) := (iccTestOne a b - .const _ (x : ℝ)) ^ 2
  have hpt : |f - f x • (1 : C(Set.Icc a b, ℝ))| ≤ (ε / 2) • (1 : C(Set.Icc a b, ℝ)) + K • ψ :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |f t - f x * 1| ≤ ε / 2 * 1 + K * ((t : ℝ) - x) ^ 2
      simpa using hosc x t
  have hL : |L (f - f x • 1) x| ≤ (ε / 2) * L 1 x + K * L ψ x := by
    calc
      |L (f - f x • 1) x| ≤ L |f - f x • 1| x := abs_apply_le_apply_abs_lpInfty L _ x
      _ ≤ L ((ε / 2) • (1 : C(Set.Icc a b, ℝ)) + K • ψ) x := L.monotone hpt x
      _ = (ε / 2) * L 1 x + K * L ψ x := by
        rw [map_add, map_smul, map_smul]
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hψ_expand : ψ = iccTestTwo a b - (2 * (x : ℝ)) • iccTestOne a b +
      ((x : ℝ) ^ 2) • (1 : C(Set.Icc a b, ℝ)) := by
    ext t; simp [ψ, iccTestOne_def, iccTestTwo_def, smul_eq_mul]; ring
  have hψ_id : L ψ x = L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x +
      (x : ℝ) ^ 2 * L 1 x := by
    rw [hψ_expand, map_add, map_sub, map_smul, map_smul]
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  have hstep : |L f x - f x| ≤ (ε / 2) * L 1 x +
      K * (L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x + (x : ℝ) ^ 2 * L 1 x) +
      |f x| * |L 1 x - 1| := by
    rw [← hψ_id, show L f x - f x = L (f - f x • 1) x + f x * (L 1 x - 1) by
      rw [map_sub, map_smul]
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add hL le_rfl)
  have hxR : |(x : ℝ)| ≤ R :=
    abs_le.mpr ⟨(by linarith [le_max_left |a| |b|, neg_abs_le a] : -R ≤ a).trans x.2.1,
      x.2.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hm : L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x + (x : ℝ) ^ 2 * L 1 x ≤
      |L (iccTestTwo a b) x - (x : ℝ) ^ 2| + 2 * R * |L (iccTestOne a b) x - (x : ℝ)| +
        R ^ 2 * |L 1 x - 1| := by
    have ht2 : |-2 * (x : ℝ) * (L (iccTestOne a b) x - (x : ℝ))| ≤
        2 * R * |L (iccTestOne a b) x - (x : ℝ)| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxR zero_le_two) (abs_nonneg _)
    have ht3 : |(x : ℝ) ^ 2 * (L 1 x - 1)| ≤ R ^ 2 * |L 1 x - 1| := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxR 2) (abs_nonneg _)
    calc
      L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x + (x : ℝ) ^ 2 * L 1 x
        = (L (iccTestTwo a b) x - (x : ℝ) ^ 2) +
            (-2 * (x : ℝ) * (L (iccTestOne a b) x - (x : ℝ))) +
            (x : ℝ) ^ 2 * (L 1 x - 1) := by ring
      _ ≤ |L (iccTestTwo a b) x - (x : ℝ) ^ 2| +
            |-2 * (x : ℝ) * (L (iccTestOne a b) x - (x : ℝ))| +
            |(x : ℝ) ^ 2 * (L 1 x - 1)| :=
          add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
      _ ≤ |L (iccTestTwo a b) x - (x : ℝ) ^ 2| + 2 * R * |L (iccTestOne a b) x - (x : ℝ)| +
            R ^ 2 * |L 1 x - 1| := by linarith
  have hv0 : L 1 x ≤ 1 + |L 1 x - 1| := by linarith [le_abs_self (L 1 x - 1)]
  have hC1 : ε / 2 + |f x| + K * R ^ 2 ≤ C := by
    have hfx : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
    have hKR2 : K * R ^ 2 ≤ K * max 1 (max (2 * R) (R ^ 2)) :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hK0
    linarith [le_max_right 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))]
  have hC2 : K * (2 * R) ≤ C := by
    have hK2R : K * (2 * R) ≤ K * max 1 (max (2 * R) (R ^ 2)) :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hK0
    have hnn : 0 ≤ ε / 2 + ‖f‖ := by positivity
    linarith [le_max_right 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))]
  have hC3 : K ≤ C := by
    have hK1 : K ≤ K * max 1 (max (2 * R) (R ^ 2)) := by
      simpa using mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (max (2 * R) (R ^ 2))) hK0
    have hnn : 0 ≤ ε / 2 + ‖f‖ := by positivity
    linarith [le_max_right 1 (ε / 2 + ‖f‖ + K * max 1 (max (2 * R) (R ^ 2)))]
  calc
    |L f x - f x| ≤ (ε / 2) * L 1 x +
          K * (L (iccTestTwo a b) x - 2 * (x : ℝ) * L (iccTestOne a b) x + (x : ℝ) ^ 2 * L 1 x) +
          |f x| * |L 1 x - 1| := hstep
    _ ≤ (ε / 2) * (1 + |L 1 x - 1|) +
          K * (|L (iccTestTwo a b) x - (x : ℝ) ^ 2| + 2 * R * |L (iccTestOne a b) x - (x : ℝ)| +
            R ^ 2 * |L 1 x - 1|) +
          |f x| * |L 1 x - 1| := by gcongr
    _ = ε / 2 + (ε / 2 + |f x| + K * R ^ 2) * |L 1 x - 1| +
          (K * (2 * R)) * |L (iccTestOne a b) x - (x : ℝ)| +
          K * |L (iccTestTwo a b) x - (x : ℝ) ^ 2| := by ring
    _ ≤ ε + C * |L 1 x - 1| + C * |L (iccTestOne a b) x - (x : ℝ)| +
          C * |L (iccTestTwo a b) x - (x : ℝ) ^ 2| := by
      have ha1 : 0 ≤ |L 1 x - 1| := abs_nonneg _
      have ha2 : 0 ≤ |L (iccTestOne a b) x - (x : ℝ)| := abs_nonneg _
      have ha3 : 0 ≤ |L (iccTestTwo a b) x - (x : ℝ) ^ 2| := abs_nonneg _
      nlinarith
    _ = ε + C * (|L 1 x - 1| + |L (iccTestOne a b) x - (x : ℝ)| +
          |L (iccTestTwo a b) x - (x : ℝ) ^ 2|) := by ring

/-- Korovkin three-monomial equivalence for sequences of positive linear operators
`L_n : C([a, b], ℝ) →ₚ[ℝ] lp (fun _ : Set.Icc a b ↦ ℝ) ∞` taking values in the space of all
bounded real-valued functions on `[a, b]` when `R` preserves relaxed norm inequalities or
relaxed order-inequalities. -/
theorem korovkin_Icc_to_lpInfty_iff {a b : ℝ}
    (R : SummabilityMethod (lp (fun _ : Set.Icc a b ↦ ℝ) ∞))
    (hR : R.PreservesRelaxedInequalities ∨ R.PreservesRelaxedOrderInequalities)
    (L : ℕ → C(Set.Icc a b, ℝ) →ₚ[ℝ] lp (fun _ : Set.Icc a b ↦ ℝ) ∞) :
    (∀ f : C(Set.Icc a b, ℝ),
        R.ConvergesTo (fun n ↦ L n f) (continuousMapToLpInfty f)) ↔
      R.ConvergesTo (fun n ↦ L n (iccTestZero a b))
          (continuousMapToLpInfty (iccTestZero a b)) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestOne a b))
          (continuousMapToLpInfty (iccTestOne a b)) ∧
        R.ConvergesTo (fun n ↦ L n (iccTestTwo a b))
          (continuousMapToLpInfty (iccTestTwo a b)) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ f
  rcases hR with hnorm | hord
  · refine hnorm (fun ε hε ↦ ?_) h0 h1 h2
    obtain ⟨C, hC, hbound⟩ := abs_apply_sub_le_korovkin_Icc_to_lpInfty f hε
    refine ⟨C, hC, fun n ↦ lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, continuousMapToLpInfty_apply, Real.norm_eq_abs]
    have hp0 : |L n 1 x - 1| ≤ ‖L n (iccTestZero a b) - continuousMapToLpInfty (iccTestZero a b)‖ :=
      by simpa [iccTestZero_def] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero
          (L n (iccTestZero a b) - continuousMapToLpInfty (iccTestZero a b)) x
    have hp1 : |L n (iccTestOne a b) x - (x : ℝ)| ≤
        ‖L n (iccTestOne a b) - continuousMapToLpInfty (iccTestOne a b)‖ := by
      simpa [iccTestOne_apply] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero
          (L n (iccTestOne a b) - continuousMapToLpInfty (iccTestOne a b)) x
    have hp2 : |L n (iccTestTwo a b) x - (x : ℝ) ^ 2| ≤
        ‖L n (iccTestTwo a b) - continuousMapToLpInfty (iccTestTwo a b)‖ := by
      simpa [iccTestTwo_apply] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero
          (L n (iccTestTwo a b) - continuousMapToLpInfty (iccTestTwo a b)) x
    calc
      |L n f x - f x| ≤ ε + C * (|L n 1 x - 1| + |L n (iccTestOne a b) x - (x : ℝ)| +
            |L n (iccTestTwo a b) x - (x : ℝ) ^ 2|) := hbound (L n) x
      _ ≤ ε + C * (‖L n (iccTestZero a b) - continuousMapToLpInfty (iccTestZero a b)‖ +
            ‖L n (iccTestOne a b) - continuousMapToLpInfty (iccTestOne a b)‖ +
            ‖L n (iccTestTwo a b) - continuousMapToLpInfty (iccTestTwo a b)‖) := by gcongr
  · refine hord (fun ε hε ↦ ?_) h0 h1 h2
    obtain ⟨C, hC, hbound⟩ := abs_apply_sub_le_korovkin_Icc_to_lpInfty f hε
    let u : lp (fun _ : Set.Icc a b ↦ ℝ) ∞ :=
      ⟨fun _ ↦ ε, memℓp_infty ⟨ε, by rintro _ ⟨_, rfl⟩; simp [abs_of_pos hε]⟩⟩
    refine ⟨u, C, lp.norm_le_of_forall_le hε.le fun _ ↦ by simp [u, abs_of_pos hε], hC, fun n ↦ ?_⟩
    refine ⟨lp.le_def.mpr fun x ↦ ?_, lp.le_def.mpr fun x ↦ ?_⟩
    · obtain ⟨hlo, _⟩ := abs_le.mp (hbound (L n) x)
      simp only [u, lp.coeFn_neg, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_abs,
        Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.abs_apply,
        continuousMapToLpInfty_apply, iccTestZero_def, ContinuousMap.one_apply, iccTestOne_apply,
        iccTestTwo_apply, smul_eq_mul]
      exact hlo
    · obtain ⟨_, hhi⟩ := abs_le.mp (hbound (L n) x)
      simp only [u, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_abs,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.abs_apply,
        continuousMapToLpInfty_apply, iccTestZero_def, ContinuousMap.one_apply, iccTestOne_apply,
        iccTestTwo_apply, smul_eq_mul]
      exact hhi

end BoundedFunctionsLpInfty

/-! ### Ideal Convergence Applications and Perturbed Bernstein Operators -/

section IdealApplications

/-- For every proper ideal `I : Order.Ideal (Set ℕ)`, `idealSummabilityMethod I` satisfies
Korovkin's Statement I. -/
theorem idealSummabilityMethod_korovkinStatementI (I : Order.Ideal (Set ℕ)) [I.IsProper] :
    KorovkinStatementI (idealSummabilityMethod I) :=
  korovkinStatementI_of_preservesRelaxedInequalities
    (idealSummabilityMethod_preservesRelaxedInequalities I)

/-- For every proper ideal `I : Order.Ideal (Set ℕ)`, `idealSummabilityMethod I` satisfies
Korovkin's Statement II. -/
theorem idealSummabilityMethod_korovkinStatementII (I : Order.Ideal (Set ℕ)) [I.IsProper] :
    KorovkinStatementII (idealSummabilityMethod I) :=
  korovkinStatementII_of_preservesRelaxedInequalities
    (idealSummabilityMethod_preservesRelaxedInequalities
      (X := C(AddCircle (2 * Real.pi), ℝ)) I)

/-- Perturbed Bernstein operator `(1 + 1_A(n)) B_n` on `C([0, 1], ℝ)` indexed by `A : Set ℕ`. -/
@[expose]
noncomputable def bernsteinIdealPerturbation (A : Set ℕ) (n : ℕ) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) where
  toLinearMap :=
    (1 + A.indicator (fun _ : ℕ ↦ (1 : ℝ)) n) • (bernsteinPosLinearMap n).toLinearMap
  monotone' f g hfg x := by
    have hc : 0 ≤ 1 + A.indicator (fun _ : ℕ ↦ (1 : ℝ)) n := by
      by_cases hnA : n ∈ A <;> simp [hnA]
    exact mul_le_mul_of_nonneg_left ((bernsteinPosLinearMap n).monotone hfg x) hc

/-- Definitional unfolding of `bernsteinIdealPerturbation`. -/
lemma bernsteinIdealPerturbation_def (A : Set ℕ) (n : ℕ) :
    bernsteinIdealPerturbation A n =
      { toLinearMap :=
          (1 + A.indicator (fun _ : ℕ ↦ (1 : ℝ)) n) • (bernsteinPosLinearMap n).toLinearMap
        monotone' := fun f g hfg x ↦ by
          have hc : 0 ≤ 1 + A.indicator (fun _ : ℕ ↦ (1 : ℝ)) n := by
            by_cases hnA : n ∈ A <;> simp [hnA]
          exact mul_le_mul_of_nonneg_left ((bernsteinPosLinearMap n).monotone hfg x) hc } := rfl

/-- Pointwise evaluation of `bernsteinIdealPerturbation`. -/
@[simp, grind =]
lemma bernsteinIdealPerturbation_apply (A : Set ℕ) (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    bernsteinIdealPerturbation A n f x =
      (1 + A.indicator (fun _ : ℕ ↦ (1 : ℝ)) n) * bernsteinPosLinearMap n f x := rfl

/-- For any admissible proper ideal `I` (`Order.Ideal.fin ℕ ≤ I`) and `A ∈ I`, the perturbed
Bernstein sequence `bernsteinIdealPerturbation A n f` `I`-converges to `f` for every
`f : C([0, 1], ℝ)`. -/
theorem bernsteinIdealPerturbation_convergesTo {I : Order.Ideal (Set ℕ)} [I.IsProper]
    (hfin : Order.Ideal.fin ℕ ≤ I) {A : Set ℕ} (hA : A ∈ I) (f : C(unitInterval, ℝ)) :
    (idealSummabilityMethod I).ConvergesTo (fun n ↦ bernsteinIdealPerturbation A n f) f := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_bernsteinPosLinearMap f)) ε hε
  refine I.lower ?_ (I.sup_mem hA (hfin (Order.Ideal.mem_fin_iff.mpr (Set.finite_Iio N))))
  intro n hn
  simp only [mem_ofPred_eq, mem_union, Set.mem_Iio] at hn ⊢
  by_contra hnot
  push Not at hnot
  obtain ⟨hnA, hNn⟩ := hnot
  have heq : bernsteinIdealPerturbation A n f = bernsteinPosLinearMap n f := by
    ext x
    simp [bernsteinIdealPerturbation_apply, Set.indicator_of_notMem hnA]
  have hdist : ‖bernsteinPosLinearMap n f - f‖ < ε := by
    simpa [dist_eq_norm] using hN n hNn
  rw [heq] at hn
  linarith

/-- For any admissible proper ideal `I` (`Order.Ideal.fin ℕ ≤ I`) and `A ∈ I`, the perturbed
Bernstein operators `I`-converge on the three test monomials `1`, `t`, and `t^2`. -/
theorem bernsteinIdealPerturbation_convergesTo_test {I : Order.Ideal (Set ℕ)} [I.IsProper]
    (hfin : Order.Ideal.fin ℕ ≤ I) {A : Set ℕ} (hA : A ∈ I) :
    (idealSummabilityMethod I).ConvergesTo
        (fun n ↦ bernsteinIdealPerturbation A n algTestZero) algTestZero ∧
      (idealSummabilityMethod I).ConvergesTo
        (fun n ↦ bernsteinIdealPerturbation A n algTestOne) algTestOne ∧
      (idealSummabilityMethod I).ConvergesTo
        (fun n ↦ bernsteinIdealPerturbation A n algTestTwo) algTestTwo :=
  ⟨bernsteinIdealPerturbation_convergesTo hfin hA algTestZero,
    bernsteinIdealPerturbation_convergesTo hfin hA algTestOne,
    bernsteinIdealPerturbation_convergesTo hfin hA algTestTwo⟩

private lemma bernsteinPosLinearMap_eval_one {n : ℕ} (hn : 1 ≤ n) (f : C(unitInterval, ℝ)) :
    bernsteinPosLinearMap n f 1 = f 1 := by
  rw [bernsteinPosLinearMap_apply]
  have h1val : (1 : unitInterval) = (⟨1, zero_le_one, le_rfl⟩ : unitInterval) := rfl
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hz : bernstein.z (Fin.last n) = 1 := by
      ext
      have hne : (n : ℝ) ≠ 0 := (Nat.cast_ne_zero (R := ℝ)).mpr (by omega)
      simp [bernstein.z, div_self hne]
    rw [hz, h1val, bernstein_apply]
    simp
  · intro k _ hkne
    have hkne' : (k : ℕ) ≠ n := fun h ↦ hkne (Fin.ext h)
    have hsub_ne : n - (k : ℕ) ≠ 0 := by omega
    rw [h1val, bernstein_apply]
    simp [zero_pow hsub_ne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Whenever `A : Set ℕ` is infinite, `bernsteinIdealPerturbation A n e` fails to converge
uniformly to `e` on every test monomial `e ∈ {algTestZero, algTestOne, algTestTwo}`. -/
theorem not_tendsto_bernsteinIdealPerturbation_test {A : Set ℕ} (hAinf : A.Infinite) :
    ∀ e ∈ ({algTestZero, algTestOne, algTestTwo} : Set C(unitInterval, ℝ)),
      ¬ Filter.Tendsto (fun n ↦ bernsteinIdealPerturbation A n e) Filter.atTop (nhds e) := by
  intro e he hlim
  have he1 : e 1 = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> simp
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  obtain ⟨n, hnA, hngt⟩ := hAinf.exists_gt (max N 1)
  have hnN : N ≤ n := (le_max_left N 1).trans hngt.le
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hngt.le
  have hval : bernsteinIdealPerturbation A n e 1 = 2 := by
    rw [bernsteinIdealPerturbation_apply, Set.indicator_of_mem hnA,
      bernsteinPosLinearMap_eval_one hn1 e, he1]
    norm_num
  have hnorm_ge : (1 : ℝ) ≤ ‖bernsteinIdealPerturbation A n e - e‖ := by
    have hpt := (bernsteinIdealPerturbation A n e - e).norm_coe_le_norm 1
    rw [ContinuousMap.sub_apply, hval, he1, Real.norm_eq_abs] at hpt
    norm_num at hpt
    exact hpt
  have hdist : ‖bernsteinIdealPerturbation A n e - e‖ < 1 / 2 := by
    simpa [dist_eq_norm] using hN n hnN
  linarith

end IdealApplications

/-! ### Natural Summability Methods -/

section NaturalSummability

/-- A summability method `R` on a real normed space `X` is *natural* if there exists an admissible
proper ideal `I : Order.Ideal (Set ℕ)` (`Order.Ideal.fin ℕ ≤ I`) such that `R`-convergence and
`I`-convergence coincide on all norm-bounded sequences in `X`. -/
@[expose]
def SummabilityMethod.IsNatural {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : SummabilityMethod X) : Prop :=
  ∃ (I : Order.Ideal (Set ℕ)) (_ : I.IsProper),
    Order.Ideal.fin ℕ ≤ I ∧
      ∀ (x : ℕ → X), Bornology.IsBounded (Set.range x) → ∀ (L : X),
        R.ConvergesTo x L ↔ (idealSummabilityMethod I).ConvergesTo x L

/-- Definitional unfolding of `SummabilityMethod.IsNatural`. -/
lemma SummabilityMethod.isNatural_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : SummabilityMethod X) :
    R.IsNatural =
      (∃ (I : Order.Ideal (Set ℕ)) (_ : I.IsProper),
        Order.Ideal.fin ℕ ≤ I ∧
          ∀ (x : ℕ → X), Bornology.IsBounded (Set.range x) → ∀ (L : X),
            R.ConvergesTo x L ↔ (idealSummabilityMethod I).ConvergesTo x L) := rfl

/-- Characterization of `SummabilityMethod.IsNatural`. -/
@[simp, grind =]
lemma SummabilityMethod.isNatural_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : SummabilityMethod X} :
    R.IsNatural ↔
      ∃ (I : Order.Ideal (Set ℕ)) (_ : I.IsProper),
        Order.Ideal.fin ℕ ≤ I ∧
          ∀ (x : ℕ → X), Bornology.IsBounded (Set.range x) → ∀ (L : X),
            R.ConvergesTo x L ↔ (idealSummabilityMethod I).ConvergesTo x L := Iff.rfl

private lemma isBounded_posLinearMap_apply_of_one {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (L : ℕ → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) (hbdd : Bornology.IsBounded (Set.range fun n ↦ L n 1))
    (f : C(K, ℝ)) :
    Bornology.IsBounded (Set.range fun n ↦ L n f) := by
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : C(K, ℝ))) (r := ‖f‖ * max M 0)).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall_zero_iff]
  have h1le : ‖L n 1‖ ≤ max M 0 :=
    (mem_closedBall_zero_iff.mp (hM ⟨n, rfl⟩)).trans (le_max_left M 0)
  have hnorm_f : ‖L n f‖ ≤ ‖f‖ * ‖L n 1‖ := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg _))]
    intro x
    have hdom : |f| ≤ ‖f‖ • (1 : C(K, ℝ)) := ContinuousMap.le_def.mpr fun t ↦ by
      change |f t| ≤ ‖f‖ * 1
      simpa using f.norm_coe_le_norm t
    calc
      |L n f x| ≤ L n |f| x := (L n).abs_apply_le_apply_abs f x
      _ ≤ L n (‖f‖ • (1 : C(K, ℝ))) x := (L n).monotone hdom x
      _ = ‖f‖ * L n 1 x := by rw [map_smul]; simp [smul_eq_mul]
      _ ≤ ‖f‖ * ‖L n 1‖ := mul_le_mul_of_nonneg_left ((L n 1).apply_le_norm x) (norm_nonneg f)
  exact hnorm_f.trans (mul_le_mul_of_nonneg_left h1le (norm_nonneg f))

/-- Korovkin's Statement I for any natural summability method `R` on `C([0, 1], ℝ)` and any
sequence of positive linear operators `(L_n)` with `(L_n 1)` norm-bounded. -/
theorem SummabilityMethod.IsNatural.korovkinStatementI_of_bdd
    {R : SummabilityMethod C(unitInterval, ℝ)} (hR : R.IsNatural)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ))
    (hbdd : Bornology.IsBounded (Set.range fun n ↦ L n 1)) :
    (∀ f : C(unitInterval, ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        R.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        R.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo := by
  obtain ⟨I, hIprop, _, hIeq⟩ := hR
  have : I.IsProper := hIprop
  have hconv : ∀ f : C(unitInterval, ℝ),
      R.ConvergesTo (fun n ↦ L n f) f ↔ (idealSummabilityMethod I).ConvergesTo (fun n ↦ L n f) f :=
    fun f ↦ hIeq (fun n ↦ L n f) (isBounded_posLinearMap_apply_of_one L hbdd f) f
  simp only [hconv]
  exact idealSummabilityMethod_korovkinStatementI I L

/-- Korovkin's Statement II for any natural summability method `R` on
`C(AddCircle (2 * Real.pi), ℝ)` and any sequence of positive linear operators `(L_n)` with
`(L_n 1)` norm-bounded. -/
theorem SummabilityMethod.IsNatural.korovkinStatementII_of_bdd
    {R : SummabilityMethod C(AddCircle (2 * Real.pi), ℝ)} (hR : R.IsNatural)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (hbdd : Bornology.IsBounded (Set.range fun n ↦ L n 1)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ), R.ConvergesTo (fun n ↦ L n f) f) ↔
      R.ConvergesTo (fun n ↦ L n periodicOne) periodicOne ∧
        R.ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        R.ConvergesTo (fun n ↦ L n periodicCos) periodicCos := by
  obtain ⟨I, hIprop, _, hIeq⟩ := hR
  have : I.IsProper := hIprop
  have hconv : ∀ f : C(AddCircle (2 * Real.pi), ℝ),
      R.ConvergesTo (fun n ↦ L n f) f ↔ (idealSummabilityMethod I).ConvergesTo (fun n ↦ L n f) f :=
    fun f ↦ hIeq (fun n ↦ L n f) (isBounded_posLinearMap_apply_of_one L hbdd f) f
  simp only [hconv]
  exact idealSummabilityMethod_korovkinStatementII I L

end NaturalSummability

/-! ### Strong `w^p`-Cesàro Convergence and Connor's Equivalence -/

section StrongCesaroP

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) in a normed abelian group `X`:
`x_k →^{w^p} L` iff `(1 / n) ∑_{k=1}^n ‖x_k - L‖^p → 0` as `n → ∞`. -/
@[expose]
def TendstoStrongCesaroP {X : Type*} [NormedAddCommGroup X] (p : ℝ) (x : ℕ → X) (L : X) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p) Filter.atTop (nhds 0)

/-- Definitional unfolding of `TendstoStrongCesaroP`. -/
lemma tendstoStrongCesaroP_def {X : Type*} [NormedAddCommGroup X] (p : ℝ) (x : ℕ → X) (L : X) :
    TendstoStrongCesaroP p x L =
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p)
        Filter.atTop (nhds 0) := rfl

/-- Characterization of `TendstoStrongCesaroP`. -/
@[simp, grind =]
lemma tendstoStrongCesaroP_iff {X : Type*} [NormedAddCommGroup X] {p : ℝ} {x : ℕ → X} {L : X} :
    TendstoStrongCesaroP p x L ↔
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p)
        Filter.atTop (nhds 0) := Iff.rfl

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  let m : ℝ := max a b
  have hm0 : 0 ≤ m := le_max_of_le_left ha
  have hab : a + b ≤ 2 * m := by
    have ha' : a ≤ m := le_max_left a b
    have hb' : b ≤ m := le_max_right a b
    linarith
  have hmp : m ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · have hm : m = b := max_eq_right h
      rw [hm]
      linarith [Real.rpow_nonneg ha p]
    · have hm : m = a := max_eq_left h
      rw [hm]
      linarith [Real.rpow_nonneg hb p]
  calc
    (a + b) ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hab hp.le
    _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow zero_le_two hm0
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
      mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg zero_le_two p)

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) on a real normed space `X` as a linear
summability method. -/
noncomputable def strongCesaroPSummabilityMethod {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : ℝ) (hp : 0 < p) : SummabilityMethod X where
  ConvergesTo x L := TendstoStrongCesaroP p x L
  unique_limit {x L₁ L₂} h₁ h₂ := by
    by_contra hne
    have hpos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := ‖L₁ - L₂‖ / 3
    have hε : 0 < ε := div_pos hpos (by norm_num)
    have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₂‖ ^ p) Filter.atTop (nhds 0) := by
      simpa only [add_zero] using h₁.add h₂
    have hge : ∀ᶠ n : ℕ in Filter.atTop,
        ε ^ p ≤
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₂‖ ^ p := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm : ∀ k ∈ Finset.Icc 1 n, ε ^ p ≤ ‖x k - L₁‖ ^ p + ‖x k - L₂‖ ^ p := by
        intro k _
        have htri : ‖L₁ - L₂‖ ≤ ‖x k - L₁‖ + ‖x k - L₂‖ := by
          calc
            ‖L₁ - L₂‖ = ‖(L₁ - x k) + (x k - L₂)‖ := by abel_nf
            _ ≤ ‖L₁ - x k‖ + ‖x k - L₂‖ := norm_add_le _ _
            _ = ‖x k - L₁‖ + ‖x k - L₂‖ := by rw [norm_sub_rev]
        rcases le_or_gt ε ‖x k - L₁‖ with h1 | h1
        · exact (Real.rpow_le_rpow hε.le h1 hp.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p))
        · have h2 : ε ≤ ‖x k - L₂‖ := by dsimp [ε] at h1 ⊢; linarith
          exact (Real.rpow_le_rpow hε.le h2 hp.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p))
      have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast (show n + 1 - 1 = n by omega)
      have hsum_ge : (n : ℝ) * ε ^ p ≤
          ∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p + ∑ k ∈ Finset.Icc 1 n, ‖x k - L₂‖ ^ p := by
        calc
          (n : ℝ) * ε ^ p = ∑ _k ∈ Finset.Icc 1 n, ε ^ p := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ k ∈ Finset.Icc 1 n, (‖x k - L₁‖ ^ p + ‖x k - L₂‖ ^ p) := Finset.sum_le_sum hterm
          _ = ∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p + ∑ k ∈ Finset.Icc 1 n, ‖x k - L₂‖ ^ p :=
            Finset.sum_add_distrib
      calc
        ε ^ p = (n : ℝ)⁻¹ * ((n : ℝ) * ε ^ p) := by field_simp
        _ ≤ (n : ℝ)⁻¹ *
              (∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p + ∑ k ∈ Finset.Icc 1 n, ‖x k - L₂‖ ^ p) :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p +
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₂‖ ^ p := by ring
    linarith [ge_of_tendsto hsum hge]
  convergesTo_zero := by
    rw [tendstoStrongCesaroP_iff]
    simp [Real.zero_rpow hp.ne']
  convergesTo_add {x y L₁ L₂} hx hy := by
    rw [tendstoStrongCesaroP_iff] at hx hy ⊢
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      (by simpa only [add_zero, mul_zero] using (hx.add hy).const_mul ((2 : ℝ) ^ p))
    have hsum : ∑ k ∈ Finset.Icc 1 n, ‖(x + y) k - (L₁ + L₂)‖ ^ p ≤
        (2 : ℝ) ^ p *
          (∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p + ∑ k ∈ Finset.Icc 1 n, ‖y k - L₂‖ ^ p) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have htri : ‖(x + y) k - (L₁ + L₂)‖ ≤ ‖x k - L₁‖ + ‖y k - L₂‖ := by
        calc
          ‖(x + y) k - (L₁ + L₂)‖ = ‖(x k - L₁) + (y k - L₂)‖ := by
            simp only [Pi.add_apply]; abel_nf
          _ ≤ ‖x k - L₁‖ + ‖y k - L₂‖ := norm_add_le _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp.le).trans
        (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp)
    calc
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖(x + y) k - (L₁ + L₂)‖ ^ p
        ≤ (n : ℝ)⁻¹ * ((2 : ℝ) ^ p *
            (∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p + ∑ k ∈ Finset.Icc 1 n, ‖y k - L₂‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
      _ = (2 : ℝ) ^ p *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L₁‖ ^ p +
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y k - L₂‖ ^ p) := by ring
  convergesTo_smul c {x L} hx := by
    rw [tendstoStrongCesaroP_iff] at hx ⊢
    have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖(c • x) k - c • L‖ ^ p) =
        fun n : ℕ ↦ ‖c‖ ^ p * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p) := by
      ext n
      have hsum : ∑ k ∈ Finset.Icc 1 n, ‖(c • x) k - c • L‖ ^ p =
          ‖c‖ ^ p * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply, ← smul_sub, norm_smul]
        exact Real.mul_rpow (norm_nonneg c) (norm_nonneg _)
      rw [hsum]
      ring
    rw [heq]
    simpa only [mul_zero] using hx.const_mul (‖c‖ ^ p)

/-- Convergence characterization for `strongCesaroPSummabilityMethod`. -/
@[simp, grind =]
lemma strongCesaroPSummabilityMethod_convergesTo_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : ℝ} {hp : 0 < p} {x : ℕ → X} {L : X} :
    (strongCesaroPSummabilityMethod p hp).ConvergesTo x L ↔ TendstoStrongCesaroP p x L :=
  Iff.rfl

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) is regular. -/
theorem strongCesaroPSummabilityMethod_isRegular {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : ℝ) (hp : 0 < p) :
    (strongCesaroPSummabilityMethod (X := X) p hp).IsRegular := by
  intro x L hx
  rw [strongCesaroPSummabilityMethod_convergesTo_iff, tendstoStrongCesaroP_iff]
  have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖x (k + 1) - L‖) Filter.atTop (nhds 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx).comp (tendsto_add_atTop_nat 1)
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hrpow : Filter.Tendsto (fun k : ℕ ↦ ‖x (k + 1) - L‖ ^ p) Filter.atTop (nhds 0) := by
    have hcomp := hcont.tendsto.comp hnorm
    rw [Function.comp_def, Real.zero_rpow hp.ne'] at hcomp
    exact hcomp
  refine hrpow.cesaro.congr fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.range n, ‖x (k + 1) - L‖ ^ p =
      ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p := by
    refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, by simp; omega, by dsimp only; omega⟩
  rw [hsum]

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) preserves relaxed norm inequalities. -/
theorem strongCesaroPSummabilityMethod_preservesRelaxedInequalities {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ) (hp : 0 < p) :
    (strongCesaroPSummabilityMethod (X := X) p hp).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz
  rw [strongCesaroPSummabilityMethod_convergesTo_iff, tendstoStrongCesaroP_iff] at hx hy hz ⊢
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  let ε : ℝ := (δ / (4 * (2 : ℝ) ^ p)) ^ (1 / p)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) (1 / p)
  have hεp : ε ^ p = δ / (4 * (2 : ℝ) ^ p) := by
    dsimp only [ε]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  obtain ⟨C, hC, hbound⟩ := hrel ε hε
  let K : ℝ := (2 : ℝ) ^ (3 * p) * C ^ p
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos zero_lt_two (3 * p))
    (Real.rpow_pos_of_pos hC p)
  have hlim_xyz : Filter.Tendsto
      (fun n : ℕ ↦
        K * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p)) Filter.atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using ((hx.add hy).add hz).const_mul K
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_xyz) (δ / 4) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show n + 1 - 1 = n by omega)
  have h2p_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow one_le_two hp.le
  have h2p_pow3 : (2 : ℝ) ^ (3 * p) = (2 : ℝ) ^ p * (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [show 3 * p = p + p + p by ring, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
  have hpt : ∀ k : ℕ,
      ‖w_seq k - w‖ ^ p ≤
        δ / 4 + K * (‖x_seq k - x‖ ^ p + ‖y_seq k - y‖ ^ p + ‖z_seq k - z‖ ^ p) := by
    intro k
    set A : ℝ := ‖x_seq k - x‖
    set B : ℝ := ‖y_seq k - y‖
    set D : ℝ := ‖z_seq k - z‖
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hD : 0 ≤ D := norm_nonneg _
    have hABD : (A + B + D) ^ p ≤ (2 : ℝ) ^ (2 * p) * (A ^ p + B ^ p + D ^ p) := by
      have h1 := rpow_add_le_two_rpow_mul (add_nonneg hA hB) hD hp
      have h2 := rpow_add_le_two_rpow_mul hA hB hp
      have h2p2 : (2 : ℝ) ^ (2 * p) = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
        rw [two_mul, Real.rpow_add zero_lt_two]
      have hDp : 0 ≤ D ^ p := Real.rpow_nonneg hD p
      rw [h2p2]
      calc
        (A + B + D) ^ p ≤ (2 : ℝ) ^ p * ((A + B) ^ p + D ^ p) := h1
        _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (A ^ p + B ^ p) + D ^ p) := by gcongr
        _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (A ^ p + B ^ p) + (2 : ℝ) ^ p * D ^ p) := by
          gcongr
          nlinarith
        _ = (2 : ℝ) ^ p * (2 : ℝ) ^ p * (A ^ p + B ^ p + D ^ p) := by ring
    calc
      ‖w_seq k - w‖ ^ p ≤ (ε + C * (A + B + D)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hbound k) hp.le
      _ ≤ (2 : ℝ) ^ p * (ε ^ p + (C * (A + B + D)) ^ p) :=
        rpow_add_le_two_rpow_mul hε.le (by positivity) hp
      _ = (2 : ℝ) ^ p * ε ^ p + (2 : ℝ) ^ p * C ^ p * (A + B + D) ^ p := by
        rw [Real.mul_rpow hC.le (by positivity)]; ring
      _ ≤ (2 : ℝ) ^ p * ε ^ p +
            (2 : ℝ) ^ p * C ^ p * ((2 : ℝ) ^ (2 * p) * (A ^ p + B ^ p + D ^ p)) := by gcongr
      _ = δ / 4 + K * (A ^ p + B ^ p + D ^ p) := by
        have hK_eq : (2 : ℝ) ^ p * C ^ p * (2 : ℝ) ^ (2 * p) = K := by
          dsimp only [K]
          rw [h2p_pow3, show 2 * p = p + p by ring, Real.rpow_add zero_lt_two]
          ring
        have hδ4 : (2 : ℝ) ^ p * ε ^ p = δ / 4 := by
          rw [hεp]
          field_simp
        rw [hδ4, ← mul_assoc, hK_eq]
  have hsum_le :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ^ p ≤
        δ / 4 +
          K * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) := by
    have hsum1 : ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ^ p ≤
        (n : ℝ) * (δ / 4) +
          K * (∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
            ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
            ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) := by
      calc
        ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ^ p
          ≤ ∑ k ∈ Finset.Icc 1 n,
              (δ / 4 + K * (‖x_seq k - x‖ ^ p + ‖y_seq k - y‖ ^ p + ‖z_seq k - z‖ ^ p)) :=
            Finset.sum_le_sum fun k _ ↦ hpt k
        _ = (n : ℝ) * (δ / 4) +
              K * (∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
                ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
                ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
            Finset.sum_add_distrib, Finset.sum_add_distrib]
    calc
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ^ p
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (δ / 4) +
            K * (∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
              ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
              ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hn_pos.le)
      _ = δ / 4 +
            K * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) := by
        have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
        calc
          (n : ℝ)⁻¹ * ((n : ℝ) * (δ / 4) +
              K * (∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
                ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
                ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p))
            = ((n : ℝ)⁻¹ * (n : ℝ)) * (δ / 4) +
                K * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
                  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
                  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) := by ring
          _ = δ / 4 +
                K * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
                  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
                  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) := by rw [hinv, one_mul]
  have hNn_lt :
      K * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x_seq k - x‖ ^ p +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖y_seq k - y‖ ^ p +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖z_seq k - z‖ ^ p) < δ / 4 := by
    have hdist := hN n hnN
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖w_seq k - w‖ ^ p := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) preserves inequalities. -/
theorem strongCesaroPSummabilityMethod_preservesInequalities {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ) (hp : 0 < p) :
    (strongCesaroPSummabilityMethod (X := X) p hp).PreservesInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    (strongCesaroPSummabilityMethod_preservesRelaxedInequalities p hp)

/-- Connor's equivalence: on norm-bounded sequences in a real normed space `X`, strong
`w^p`-Cesàro convergence (`0 < p < ∞`) and statistical convergence coincide. -/
theorem tendstoStrongCesaroP_iff_statistical_of_bounded {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : ℝ} (hp : 0 < p) {x : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range x)) (L : X) :
    TendstoStrongCesaroP p x L ↔ (statisticalSummabilityMethod (X := X)).ConvergesTo x L := by
  have hstat_iff : (statisticalSummabilityMethod (X := X)).ConvergesTo x L ↔
      ∀ ε > 0, Filter.Tendsto
        (fun n : ℕ ↦ (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
    refine forall₂_congr fun ε _ ↦ ?_
    rw [Order.Ideal.mem_statisticalIdeal_iff_tendsto_prefixCardIcc]
    simp_rw [Dynamics.prefixCardIcc_eq_card_filter]
    rfl
  rw [hstat_iff]
  constructor
  · intro hces ε hε
    have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hces.const_mul (ε ^ p)⁻¹)
    have hmarkov : ε ^ p * (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p := by
      calc
        ε ^ p * (((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ)
          = ∑ _k ∈ (Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖), ε ^ p := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖), ‖x k - L‖ ^ p :=
          Finset.sum_le_sum fun k hk ↦
            Real.rpow_le_rpow hε.le (Finset.mem_filter.mp hk).2.le hp.le
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rw [div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹, ← mul_assoc, mul_comm (ε ^ p)⁻¹ (n : ℝ)⁻¹,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
    rw [← le_div_iff₀' hεp, div_eq_inv_mul] at hmarkov
    exact hmarkov
  · intro hstat
    obtain ⟨M₀, hM₀⟩ := hbdd.subset_closedBall 0
    let M : ℝ := max (M₀ + ‖L‖) 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
    have hMp_pos : 0 < M ^ p := Real.rpow_pos_of_pos hM_pos p
    have hxk : ∀ k : ℕ, ‖x k - L‖ ≤ M := fun k ↦ by
      have hk0 : ‖x k‖ ≤ M₀ := mem_closedBall_zero_iff.mp (hM₀ ⟨k, rfl⟩)
      calc
        ‖x k - L‖ ≤ ‖x k‖ + ‖L‖ := norm_sub_le _ _
        _ ≤ M₀ + ‖L‖ := add_le_add_left hk0 _
        _ ≤ M := le_max_left _ _
    rw [tendstoStrongCesaroP_iff, Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := (δ / 4) ^ (1 / p)
    have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) (1 / p)
    have hεp : ε ^ p = δ / 4 := by
      dsimp only [ε]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    have hlim_card : Filter.Tendsto
        (fun n : ℕ ↦
          M ^ p * ((((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (hstat ε hε).const_mul (M ^ p)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_card) (δ / 4) (by positivity)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let S₁ : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)
    let S₂ : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ ¬ ε < ‖x k - L‖)
    have hsplit : ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p =
        ∑ k ∈ S₁, ‖x k - L‖ ^ p + ∑ k ∈ S₂, ‖x k - L‖ ^ p :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k ↦ ε < ‖x k - L‖)
        (fun k ↦ ‖x k - L‖ ^ p)).symm
    have hS₁ : ∑ k ∈ S₁, ‖x k - L‖ ^ p ≤ (S₁.card : ℝ) * M ^ p := by
      calc
        ∑ k ∈ S₁, ‖x k - L‖ ^ p ≤ ∑ _k ∈ S₁, M ^ p :=
          Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hxk k) hp.le
        _ = (S₁.card : ℝ) * M ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
    have hS₂_card : (S₂.card : ℝ) ≤ (n : ℝ) := by
      have hsub : S₂ ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
      have hle : S₂.card ≤ n := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact_mod_cast hle
    have hS₂ : ∑ k ∈ S₂, ‖x k - L‖ ^ p ≤ (n : ℝ) * (δ / 4) := by
      calc
        ∑ k ∈ S₂, ‖x k - L‖ ^ p ≤ ∑ _k ∈ S₂, ε ^ p := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hle : ‖x k - L‖ ≤ ε := not_lt.mp (Finset.mem_filter.mp hk).2
          exact Real.rpow_le_rpow (norm_nonneg _) hle hp.le
        _ = (S₂.card : ℝ) * (δ / 4) := by rw [Finset.sum_const, nsmul_eq_mul, hεp]
        _ ≤ (n : ℝ) * (δ / 4) := mul_le_mul_of_nonneg_right hS₂_card (by positivity)
    have havg_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p ≤
        M ^ p * ((S₁.card : ℝ) / (n : ℝ)) + δ / 4 := by
      have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
      calc
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p
          ≤ (n : ℝ)⁻¹ * ((S₁.card : ℝ) * M ^ p + (n : ℝ) * (δ / 4)) := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (add_le_add hS₁ hS₂) (inv_nonneg.mpr hn_pos.le)
        _ = M ^ p * ((S₁.card : ℝ) / (n : ℝ)) + ((n : ℝ)⁻¹ * (n : ℝ)) * (δ / 4) := by
            rw [div_eq_mul_inv]; ring
        _ = M ^ p * ((S₁.card : ℝ) / (n : ℝ)) + δ / 4 := by rw [hinv, one_mul]
    have hS₁_lt : M ^ p * ((S₁.card : ℝ) / (n : ℝ)) < δ / 4 := by
      have hdist := hN n hnN
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖x k - L‖ ^ p := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith

/-- Statistical convergence satisfies Korovkin's Statement I. -/
theorem statisticalSummabilityMethod_korovkinStatementI :
    KorovkinStatementI (statisticalSummabilityMethod (X := C(unitInterval, ℝ))) :=
  idealSummabilityMethod_korovkinStatementI Order.Ideal.statisticalIdeal

/-- Statistical convergence satisfies Korovkin's Statement II. -/
theorem statisticalSummabilityMethod_korovkinStatementII :
    KorovkinStatementII (statisticalSummabilityMethod (X := C(AddCircle (2 * Real.pi), ℝ))) :=
  idealSummabilityMethod_korovkinStatementII Order.Ideal.statisticalIdeal

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) satisfies Korovkin's Statement I. -/
theorem strongCesaroPSummabilityMethod_korovkinStatementI (p : ℝ) (hp : 0 < p) :
    KorovkinStatementI (strongCesaroPSummabilityMethod (X := C(unitInterval, ℝ)) p hp) :=
  korovkinStatementI_of_preservesRelaxedInequalities
    (strongCesaroPSummabilityMethod_preservesRelaxedInequalities p hp)

/-- Strong `w^p`-Cesàro convergence (`0 < p < ∞`) satisfies Korovkin's Statement II. -/
theorem strongCesaroPSummabilityMethod_korovkinStatementII (p : ℝ) (hp : 0 < p) :
    KorovkinStatementII
      (strongCesaroPSummabilityMethod (X := C(AddCircle (2 * Real.pi), ℝ)) p hp) :=
  korovkinStatementII_of_preservesRelaxedInequalities
    (strongCesaroPSummabilityMethod_preservesRelaxedInequalities p hp)

end StrongCesaroP

end Papers.arxiv_2307_02515
