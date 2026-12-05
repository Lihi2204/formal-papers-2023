module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.AnalyticSemigroupEquiv
public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.Semigroups.GearhartPruss
public import PaperLib.Analysis.Semigroups.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Complex Lax–Milgram and Semigroup Generation, Regularity, and Stability Tools

This module establishes the functional-analytic and operator-semigroup tools used in the
well-posedness, regularity, exponential stability, and analyticity proofs for `arXiv:2309.04906v1`
under standard Lean axioms:

1. **Complex Lax–Milgram theorem** (`IsCoerciveSesquilinear`, `coerciveSesquilinearEquiv`,
   `existsUnique_of_isCoerciveSesquilinear`).
2. **Dissipative contraction generation with `0 ∈ ρ(B)`** (`tLiuZ`, `tLiuZ_real`).
3. **Mild Cauchy well-posedness and higher classical regularity** (`cauchyProblem_mild_unique`,
   `contDiffOn_realOperator_Ici`, `cauchyProblem_classical_higher_regularity`,
   `cauchyProblem_classical_higher_regularity_complex`).
4. **Hille–Yosida contraction theorem** (`tHY`, `tHY_complex`).
5. **Gearhart–Prüss–Huang exponential stability theorem** (`liuZExponential`,
   `liuZExponential_bounded`, `eqvExponential`).
6. **Imaginary-axis resolvent extension from a priori estimates**
   (`imag_subset_resolventSet_of_zero_mem_of_apriori`).
7. **Liu–Zheng analyticity criterion and observability reduction** (`liuZAnaliticity`,
   `liuZAnaliticity_bounded`, `liuZAnaliticity_isAnalyticSemigroup`, `obsEquivAnaly`).

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 2, lines 404–406 (`Theorem \ref{TLiuZ}`),
  lines 413–418 (mild and $C^{k-j}([0, +\infty), \mathfrak{D}(\mathbb{B}^j))$ regularity),
  lines 420–426 (`Theorem \ref{THY}`), and Section 3.2, lines 747–751 (complex Lax–Milgram).
* `DWCNTsFredy.tex`, Section 3.1, lines 433–451 (`Theorem \ref{LiuZExponential}` and
  `Remark \ref{EqvExponential}`), and Section 3.3.1, lines 899–941 (`Theorem \ref{LiuZAnaliticity}`
  and `Remark \ref{ObsEquivAnaly}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap NNReal Real

namespace Papers.arxiv_2309_04906

open TauCeti.Semigroups

/-! ### 1. Complex Lax–Milgram Theorem -/

section ComplexLaxMilgram

/-- A bounded sesquilinear form `B : H →L⋆[ℂ] H →L[ℂ] ℂ` (conjugate-linear in the first slot,
linear in the second) is coercive with constant `α > 0` if `α * ‖u‖ ^ 2 ≤ Re (B u u)` for all
`u : H`. -/
def IsCoerciveSesquilinear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ RCLike.re (B u u)

theorem isCoerciveSesquilinear_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (α : ℝ) :
    IsCoerciveSesquilinear B α = (0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) := by
  rfl

@[simp, grind =]
theorem isCoerciveSesquilinear_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (α : ℝ) :
    IsCoerciveSesquilinear B α ↔ 0 < α ∧ ∀ u : H, α * ‖u‖ ^ 2 ≤ RCLike.re (B u u) := Iff.rfl

private lemma coercive_norm_le_continuousLinearMapOfBilin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) (v : H) :
    α * ‖v‖ ≤ ‖continuousLinearMapOfBilin B v‖ := by
  by_cases hv : 0 < ‖v‖
  · refine (mul_le_mul_iff_left₀ hv).mp ?_
    calc α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by ring
      _ ≤ RCLike.re (B v v) := hB.2 v
      _ = RCLike.re ⟪continuousLinearMapOfBilin B v, v⟫_ℂ := by
          rw [continuousLinearMapOfBilin_apply]
      _ ≤ ‖⟪continuousLinearMapOfBilin B v, v⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖continuousLinearMapOfBilin B v‖ * ‖v‖ := norm_inner_le_norm _ _
  · have hv0 : v = 0 := by simpa using hv
    simp [hv0]

private lemma coercive_antilipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) :
    AntilipschitzWith α⁻¹.toNNReal (continuousLinearMapOfBilin B) := by
  refine ContinuousLinearMap.antilipschitz_of_bound (continuousLinearMapOfBilin B) fun v ↦ ?_
  have hα : 0 < α⁻¹ := inv_pos.mpr hB.1
  rw [Real.coe_toNNReal _ hα.le, ← inv_mul_le_iff₀ hα, inv_inv]
  exact coercive_norm_le_continuousLinearMapOfBilin hB v

private lemma coercive_ker_eq_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) :
    LinearMap.ker (continuousLinearMapOfBilin B : H →ₗ[ℂ] H) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (coercive_antilipschitz hB).injective

private lemma coercive_range_eq_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) :
    LinearMap.range (continuousLinearMapOfBilin B : H →ₗ[ℂ] H) = ⊤ := by
  have hcl : IsClosed (LinearMap.range (continuousLinearMapOfBilin B : H →ₗ[ℂ] H) : Set H) :=
    (coercive_antilipschitz hB).isClosed_range (continuousLinearMapOfBilin B).uniformContinuous
  have := hcl.completeSpace_coe
  rw [← (LinearMap.range (continuousLinearMapOfBilin B : H →ₗ[ℂ] H)).orthogonal_orthogonal,
    Submodule.eq_top_iff']
  intro v w hw
  have hww0 : ⟪continuousLinearMapOfBilin B w, w⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ w).mp hw _ ⟨w, rfl⟩)
  have hw0 : w = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    have hmul : α * ‖w‖ ^ 2 ≤ 0 := by
      calc α * ‖w‖ ^ 2 ≤ RCLike.re (B w w) := hB.2 w
        _ = RCLike.re ⟪continuousLinearMapOfBilin B w, w⟫_ℂ := by
            rw [continuousLinearMapOfBilin_apply]
        _ = 0 := by rw [hww0, map_zero]
    exact nonpos_of_mul_nonpos_right hmul hB.1
  rw [hw0, inner_zero_left]

/-- Complex Lax–Milgram equivalence: a coercive bounded sesquilinear form on a complex Hilbert
space induces a continuous `ℂ`-linear equivalence `H ≃L[ℂ] H` satisfying `⟪T u, v⟫_ℂ = B u v`. -/
def coerciveSesquilinearEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective (continuousLinearMapOfBilin B)
    (coercive_ker_eq_bot hB) (coercive_range_eq_top hB)

@[simp]
theorem coerciveSesquilinearEquiv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) (u v : H) :
    ⟪coerciveSesquilinearEquiv hB u, v⟫_ℂ = B u v :=
  continuousLinearMapOfBilin_apply B u v

/-- A priori norm bound for any solution of `∀ v, B u v = ℓ v` under coercivity. -/
theorem norm_le_of_isCoerciveSesquilinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) {ℓ : StrongDual ℂ H} {u : H}
    (hu : ∀ v : H, B u v = ℓ v) :
    ‖u‖ ≤ α⁻¹ * ‖ℓ‖ := by
  by_cases hu0 : u = 0
  · subst hu0; simp only [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hB.1.le) (norm_nonneg _)
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hmul : α * ‖u‖ ≤ ‖ℓ‖ := by
      refine (mul_le_mul_iff_left₀ hpos).mp ?_
      calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ RCLike.re (B u u) := hB.2 u
        _ = RCLike.re (ℓ u) := by rw [hu u]
        _ ≤ ‖ℓ u‖ := RCLike.re_le_norm _
        _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
    rwa [inv_mul_eq_div, le_div_iff₀' hB.1]

/-- Operator-norm bound on the inverse of `coerciveSesquilinearEquiv`. -/
theorem norm_coerciveSesquilinearEquiv_symm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) (y : H) :
    ‖(coerciveSesquilinearEquiv hB).symm y‖ ≤ α⁻¹ * ‖y‖ := by
  have hy : ∀ v : H, B ((coerciveSesquilinearEquiv hB).symm y) v = toDual ℂ H y v := fun v ↦ by
    rw [← coerciveSesquilinearEquiv_apply hB, ContinuousLinearEquiv.apply_symm_apply,
      toDual_apply_apply]
  simpa only [LinearIsometryEquiv.norm_map] using norm_le_of_isCoerciveSesquilinear hB hy

/-- Complex Lax–Milgram existence, uniqueness, and stability theorem: for any continuous linear
functional `ℓ : StrongDual ℂ H`, there exists a unique `u : H` satisfying `∀ v, B u v = ℓ v`,
and moreover `‖u‖ ≤ α⁻¹ * ‖ℓ‖`. -/
theorem existsUnique_of_isCoerciveSesquilinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L⋆[ℂ] H →L[ℂ] ℂ} {α : ℝ}
    (hB : IsCoerciveSesquilinear B α) (ℓ : StrongDual ℂ H) :
    ∃! u : H, (∀ v : H, B u v = ℓ v) ∧ ‖u‖ ≤ α⁻¹ * ‖ℓ‖ := by
  let y : H := (toDual ℂ H).symm ℓ
  let u : H := (coerciveSesquilinearEquiv hB).symm y
  have hu_eq : ∀ v : H, B u v = ℓ v := fun v ↦ by
    rw [← coerciveSesquilinearEquiv_apply hB, ContinuousLinearEquiv.apply_symm_apply,
      toDual_symm_apply]
  refine ⟨u, ⟨hu_eq, norm_le_of_isCoerciveSesquilinear hB hu_eq⟩, fun u' ⟨hu', _⟩ ↦ ?_⟩
  apply (coerciveSesquilinearEquiv hB).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [coerciveSesquilinearEquiv_apply, hu' v, toDual_symm_apply]

end ComplexLaxMilgram

/-! ### 2. Contraction Semigroup Generation via Dissipativity and `0 ∈ ρ(B)` -/

section LiuZGeneration

/-- Characterization of complex-linearity and complex-generator equality through restriction of
scalars to `ℝ`. -/
theorem complexGenerator_eq_iff_generator_eq_restrictScalars {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (B : X →ₗ.[ℂ] X) :
    (S.IsComplexLinear ∧ ∃ hS : S.IsComplexLinear, S.complexGenerator hS = B) ↔
      S.generator = B.restrictScalars ℝ := by
  constructor
  · rintro ⟨_, hS, rfl⟩
    exact (S.complexGenerator_restrictScalars hS).symm
  · intro hgen
    have hS : S.IsComplexLinear := S.isComplexLinear_of_generator_eq_restrictScalars hgen
    exact ⟨hS, hS, S.complexGenerator_eq_of_generator_eq_restrictScalars hS hgen⟩

/-- A densely defined dissipative complex operator on a complex Hilbert space with `0` in its
resolvent set is the unique infinitesimal generator of a complex-linear contraction `C₀`-semigroup
(expressed via the real generator `B.restrictScalars ℝ`). -/
theorem tLiuZ_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →ₗ.[ℂ] H) (hdense : Dense (B.domain : Set H))
    (hdiss : ∀ U : B.domain, RCLike.re ⟪B U, (U : H)⟫_ℂ ≤ 0)
    (h0 : (0 : ℂ) ∈ B.resolventSet) :
    ∃! S : ContractionSemigroup H,
      S.toStronglyContinuousSemigroup.generator = B.restrictScalars ℝ := by
  have hdissR : @IsDissipative H _ (NormedSpace.restrictScalars ℝ ℂ H) (B.restrictScalars ℝ) := by
    refine (@isDissipative_iff_real_inner_nonpos H _
      InnerProductSpace.complexToReal (B.restrictScalars ℝ)).mpr fun U ↦ ?_
    have hU_mem : (U : H) ∈ B.domain := (B.mem_restrictScalars_domain ℝ).mp U.2
    rw [LinearPMap.restrictScalars_apply, real_inner_eq_re_inner]
    exact hdiss ⟨(U : H), hU_mem⟩
  let lam : ℝ := (2 * (‖B.resolvent 0‖ + 1))⁻¹
  have hlam_pos : 0 < lam := by positivity
  have hnorm_lt : ‖(lam : ℂ) - 0‖ * ‖B.resolvent 0‖ < 1 := by
    rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have hden : (0 : ℝ) < 2 * (‖B.resolvent 0‖ + 1) := by positivity
    calc lam * ‖B.resolvent 0‖
        = ‖B.resolvent 0‖ / (2 * (‖B.resolvent 0‖ + 1)) := by rw [inv_mul_eq_div]
      _ < 1 := (div_lt_one hden).mpr (by linarith [norm_nonneg (B.resolvent 0)])
  have hlam_C : (lam : ℂ) ∈ B.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one h0 hnorm_lt
  have hlam_R : lam ∈ (B.restrictScalars ℝ).resolventSet :=
    LinearPMap.mem_resolventSet_restrictScalars_iff.mpr (by simpa using hlam_C)
  have hm : IsMDissipative (B.restrictScalars ℝ) :=
    hdissR.isMDissipative hlam_pos (LinearPMap.smul_sub_bijective hlam_R).surjective
  have hdenseR : Dense ((B.restrictScalars ℝ).domain : Set H) := by
    simpa only [LinearPMap.restrictScalars_domain, Submodule.coe_restrictScalars] using hdense
  obtain ⟨S, hgen⟩ := hm.exists_contractionSemigroup_generator_eq hdenseR
  refine ⟨S, hgen, fun S' hgen' ↦ ContractionSemigroup.eq_of_generator_eq (hgen'.trans hgen.symm)⟩

/-- A densely defined dissipative complex operator on a complex Hilbert space with `0 ∈ ρ(B)`
generates a unique complex-linear contraction `C₀`-semigroup whose complex generator equals `B`. -/
theorem tLiuZ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →ₗ.[ℂ] H) (hdense : Dense (B.domain : Set H))
    (hdiss : ∀ U : B.domain, RCLike.re ⟪B U, (U : H)⟫_ℂ ≤ 0)
    (h0 : (0 : ℂ) ∈ B.resolventSet) :
    ∃! S : ContractionSemigroup H,
      S.toStronglyContinuousSemigroup.IsComplexLinear ∧
        ∃ hS : S.toStronglyContinuousSemigroup.IsComplexLinear,
          S.toStronglyContinuousSemigroup.complexGenerator hS = B := by
  obtain ⟨S, hgen, huniq⟩ := tLiuZ_real B hdense hdiss h0
  refine ⟨S, (complexGenerator_eq_iff_generator_eq_restrictScalars
    S.toStronglyContinuousSemigroup B).mpr hgen, fun S' hS' ↦ ?_⟩
  exact huniq S' ((complexGenerator_eq_iff_generator_eq_restrictScalars
    S'.toStronglyContinuousSemigroup B).mp hS')

end LiuZGeneration

/-! ### 3. Cauchy Problem Well-Posedness and Higher Regularity -/

section CauchyRegularity

open scoped ContDiff

/-- Existence and uniqueness of mild solutions in `C([0, ∞), X)` for a strongly continuous
semigroup orbit `U t := S.realOperator t U₀`. -/
theorem cauchyProblem_mild_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) (U₀ : X) :
    IsMildSolution S.generator U₀ (fun t : ℝ ↦ S.realOperator t U₀) ∧
      ContinuousOn (fun t : ℝ ↦ S.realOperator t U₀) (Set.Ici 0) ∧
      ∀ V : ℝ → X, IsMildSolution S.generator U₀ V →
        Set.EqOn V (fun t : ℝ ↦ S.realOperator t U₀) (Set.Ici 0) :=
  ⟨S.isMildSolution_realOperator U₀, S.realOperator_continuousOn_Ici U₀,
    fun _ hV ↦ hV.unique (S.isMildSolution_realOperator U₀)⟩

/-- Iterated time smoothness of semigroup orbits starting in `S.generator.domainPow n`: the orbit
`t ↦ S.realOperator t x₀` belongs to `C^n([0, ∞); X)`. -/
theorem contDiffOn_realOperator_Ici {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    ∀ (n : ℕ) (x₀ : X), x₀ ∈ S.generator.domainPow n →
      ContDiffOn ℝ (n : ℕ∞ω) (fun t : ℝ ↦ S.realOperator t x₀) (Set.Ici 0)
  | 0, x₀, _ => contDiffOn_zero.mpr (S.realOperator_continuousOn_Ici x₀)
  | n + 1, x₀, hx₀ => by
    have hx₀_dom : x₀ ∈ S.domain := by
      rw [← S.generator_domain]
      exact LinearPMap.domainPow_succ_le_domain S.generator n hx₀
    let y₀ : X := S.generator ⟨x₀, LinearPMap.domainPow_succ_le_domain S.generator n hx₀⟩
    have hy₀ : y₀ ∈ S.generator.domainPow n := LinearPMap.apply_mem_domainPow hx₀
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦
      (S.realOperator_hasDerivWithinAt_Ici ⟨x₀, hx₀_dom⟩ ht).differentiableWithinAt,
      fun hω ↦ by simp at hω, ?_⟩
    refine (contDiffOn_realOperator_Ici S n y₀ hy₀).congr fun t ht ↦ ?_
    exact S.realOperator_derivWithin_Ici ⟨x₀, hx₀_dom⟩ ht

/-- Higher classical regularity for `U₀ ∈ D(G^k)`: the semigroup orbit `U t := S.realOperator t U₀`
maps `[0, ∞)` into `D(G^j)` for every `j ≤ k`, satisfies `U ∈ C^{k - j}([0, ∞), D(G^j))` in the
graph sense (`t ↦ G^r (U t)` is `C^{k - j}` on `[0, ∞)` for every `r ≤ j`), and is a classical
solution whenever `1 ≤ k`. -/
theorem cauchyProblem_classical_higher_regularity {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {k : ℕ} {U₀ : X} (hU₀ : U₀ ∈ S.generator.domainPow k) :
    (∀ t : ℝ, 0 ≤ t → ∀ j ≤ k, S.realOperator t U₀ ∈ S.generator.domainPow j) ∧
      (∀ j ≤ k, ∀ r ≤ j, ∀ (hmem : ∀ t ∈ Set.Ici (0 : ℝ),
        S.realOperator t U₀ ∈ S.generator.domainPow r),
          ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω)
            (fun t : ℝ ↦ if ht : t ∈ Set.Ici (0 : ℝ) then
              S.generatorPow r (S.realOperator t U₀) (hmem t ht) else 0)
            (Set.Ici 0)) ∧
      (1 ≤ k → IsClassicalSolution S.generator U₀ (fun t : ℝ ↦ S.realOperator t U₀)) := by
  refine ⟨fun t _ j hj ↦ S.realOperator_mem_domainPow (S.generator.domainPow_antitone hj hU₀),
    fun j hj r hr hmem ↦ ?_, fun hk ↦ ?_⟩
  · have hkr : r + (k - r) = k := Nat.add_sub_of_le (hr.trans hj)
    have hU₀' : U₀ ∈ S.generator.domainPow (r + (k - r)) := hkr.symm ▸ hU₀
    have hU₀_r : U₀ ∈ S.generator.domainPow r :=
      S.generator.domainPow_antitone (Nat.le_add_right r (k - r)) hU₀'
    have hGr_dom : S.generatorPow r U₀ hU₀_r ∈ S.generator.domainPow (k - r) :=
      S.generatorPow_mem_domainPow r (k - r) U₀ hU₀'
    have hsmooth : ContDiffOn ℝ ((k - r : ℕ) : ℕ∞ω)
        (fun t : ℝ ↦ S.realOperator t (S.generatorPow r U₀ hU₀_r)) (Set.Ici 0) :=
      contDiffOn_realOperator_Ici S (k - r) _ hGr_dom
    have hle : ((k - j : ℕ) : ℕ∞ω) ≤ ((k - r : ℕ) : ℕ∞ω) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_left hr k)
    refine (hsmooth.of_le hle).congr fun t ht ↦ ?_
    simp only [ht, ↓reduceDIte]
    exact (S.generatorPow_congr_mem (hmem t ht) (S.realOperator_mem_domainPow hU₀_r)).trans
      (S.generatorPow_realOperator_comm t r U₀ hU₀_r).symm
  · have hU₀_dom : U₀ ∈ S.domain := by
      rw [← S.generator_domain, ← LinearPMap.domainPow_one]
      exact S.generator.domainPow_antitone hk hU₀
    exact S.isClassicalSolution_realOperator ⟨U₀, hU₀_dom⟩

/-- Identification of iterated domains between a complex operator `B` and `B.restrictScalars ℝ`. -/
theorem mem_domainPow_restrictScalars_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →ₗ.[ℂ] X) :
    ∀ (k : ℕ) (x : X), x ∈ (B.restrictScalars ℝ).domainPow k ↔ x ∈ B.domainPow k
  | 0, _ => by simp [LinearPMap.domainPow_zero]
  | k + 1, x => by
    simp only [LinearPMap.mem_domainPow_succ, LinearPMap.mem_restrictScalars_domain]
    constructor
    · rintro ⟨hx, hBx⟩
      exact ⟨hx, (mem_domainPow_restrictScalars_iff B k _).mp
        (by simpa only [LinearPMap.restrictScalars_apply] using hBx)⟩
    · rintro ⟨hx, hBx⟩
      exact ⟨hx, by
        rw [LinearPMap.restrictScalars_apply]
        exact (mem_domainPow_restrictScalars_iff B k _).mpr hBx⟩

/-- Identification of `S.generatorPow k` with the complex power `B.pow k` when
`S.generator = B.restrictScalars ℝ`. -/
theorem generatorPow_eq_pow_of_generator_eq_restrictScalars {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (S : StronglyContinuousSemigroup X) {B : X →ₗ.[ℂ] X}
    (hgen : S.generator = B.restrictScalars ℝ) :
    ∀ (k : ℕ) (x : X) (hx : x ∈ S.generator.domainPow k) (hxB : x ∈ B.domainPow k),
      S.generatorPow k x hx = B.pow k ⟨x, by rwa [LinearPMap.pow_domain]⟩
  | 0, x, hx, hxB => by
    rw [S.generatorPow_zero, LinearPMap.pow_zero_apply]
  | k + 1, x, hx, hxB => by
    have hx_dom : x ∈ S.generator.domain := LinearPMap.domainPow_succ_le_domain S.generator k hx
    have hxB_dom : x ∈ B.domain := LinearPMap.domainPow_succ_le_domain B k hxB
    have happly : S.generator ⟨x, hx_dom⟩ = B ⟨x, hxB_dom⟩ :=
      LinearPMap.congr_fun_restrictScalars ℝ hgen hx_dom hxB_dom
    rw [S.generatorPow_succ, LinearPMap.pow_succ_apply]
    have hmem' : B ⟨x, hxB_dom⟩ ∈ B.domainPow k := LinearPMap.apply_mem_domainPow hxB
    calc S.generatorPow k (S.generator ⟨x, hx_dom⟩) (LinearPMap.apply_mem_domainPow hx)
        = S.generatorPow k (B ⟨x, hxB_dom⟩)
            (hgen ▸ (mem_domainPow_restrictScalars_iff B k _).mpr hmem') :=
          S.generatorPow_congr happly
      _ = B.pow k ⟨B ⟨x, hxB_dom⟩, by rwa [LinearPMap.pow_domain]⟩ :=
          generatorPow_eq_pow_of_generator_eq_restrictScalars S hgen k _ _ hmem'

/-- Higher classical regularity stated directly in terms of a complex generator `B` (`B.domainPow`
and `B.pow`) when `S.generator = B.restrictScalars ℝ`. -/
theorem cauchyProblem_classical_higher_regularity_complex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {B : X →ₗ.[ℂ] X} (hgen : S.generator = B.restrictScalars ℝ)
    {k : ℕ} {U₀ : X} (hU₀ : U₀ ∈ B.domainPow k) :
    (∀ t : ℝ, 0 ≤ t → ∀ j ≤ k, S.realOperator t U₀ ∈ B.domainPow j) ∧
      (∀ j ≤ k, ∀ r ≤ j, ∀ (hmem : ∀ t ∈ Set.Ici (0 : ℝ), S.realOperator t U₀ ∈ B.domainPow r),
        ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω)
          (fun t : ℝ ↦ if ht : t ∈ Set.Ici (0 : ℝ) then
            B.pow r ⟨S.realOperator t U₀, by rw [LinearPMap.pow_domain]; exact hmem t ht⟩ else 0)
          (Set.Ici 0)) := by
  have hU₀' : U₀ ∈ S.generator.domainPow k := by
    rw [hgen]; exact (mem_domainPow_restrictScalars_iff B k U₀).mpr hU₀
  obtain ⟨hdom, hsmooth, _⟩ := cauchyProblem_classical_higher_regularity S hU₀'
  refine ⟨fun t ht j hj ↦ ?_, fun j hj r hr hmem ↦ ?_⟩
  · have hmem' := hdom t ht j hj
    rw [hgen] at hmem'
    exact (mem_domainPow_restrictScalars_iff B j _).mp hmem'
  · have hmem' : ∀ t ∈ Set.Ici (0 : ℝ), S.realOperator t U₀ ∈ S.generator.domainPow r :=
      fun t ht ↦ by rw [hgen]; exact (mem_domainPow_restrictScalars_iff B r _).mpr (hmem t ht)
    refine (hsmooth j hj r hr hmem').congr fun t ht ↦ ?_
    simp only [ht, ↓reduceDIte]
    exact (generatorPow_eq_pow_of_generator_eq_restrictScalars S hgen r _ (hmem' t ht)
      (hmem t ht)).symm

end CauchyRegularity

/-! ### 4. Hille–Yosida Contraction Semigroup Theorem -/

section HilleYosidaContraction

private lemma isClosed_restrictScalars_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →ₗ.[ℂ] X) :
    (B.restrictScalars ℝ).IsClosed ↔ B.IsClosed := by
  simp only [LinearPMap.IsClosed, LinearPMap.restrictScalars_coe_graph]

/-- Hille–Yosida characterization of contraction `C₀`-semigroups for a complex operator `B`:
`B.restrictScalars ℝ` is the generator of a contraction semigroup if and only if `B` is closed,
densely defined, `(0, ∞) ⊆ ρ(B)`, and `‖(λ I - B)⁻¹‖ ≤ λ⁻¹` for all `λ > 0`. -/
theorem tHY {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (B : X →ₗ.[ℂ] X) :
    (∃ S : ContractionSemigroup X,
        S.toStronglyContinuousSemigroup.generator = B.restrictScalars ℝ) ↔
      B.IsClosed ∧ Dense (B.domain : Set X) ∧
        ∀ lam : ℝ, 0 < lam →
          (lam : ℂ) ∈ B.resolventSet ∧ ‖B.resolvent (lam : ℂ)‖ ≤ lam⁻¹ := by
  constructor
  · rintro ⟨S, hgen⟩
    have hcl : B.IsClosed := by
      rw [← isClosed_restrictScalars_iff, ← hgen]
      exact S.toStronglyContinuousSemigroup.isClosed_generator
    have hdense : Dense (B.domain : Set X) := by
      have hd := S.toStronglyContinuousSemigroup.dense_domain
      rw [← S.toStronglyContinuousSemigroup.generator_domain, hgen,
        LinearPMap.restrictScalars_domain, Submodule.coe_restrictScalars] at hd
      exact hd
    refine ⟨hcl, hdense, fun lam hlam ↦ ?_⟩
    have hy := (hilleYosida_generation_iff (B.restrictScalars ℝ) 1 0).mp
      ⟨S.toStronglyContinuousSemigroup, hgen, S.hasGrowthBound⟩
    have hresR : lam ∈ (B.restrictScalars ℝ).resolventSet := hy.2.2.1 lam hlam
    have hresC : (lam : ℂ) ∈ B.resolventSet := by
      simpa only [LinearPMap.mem_resolventSet_restrictScalars_iff, Complex.coe_algebraMap] using
        hresR
    have hnorm : ‖B.resolvent (lam : ℂ)‖ ≤ lam⁻¹ := by
      have h1 := hy.2.2.2 1 le_rfl lam hlam
      simp only [pow_one, sub_zero, one_div] at h1
      rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ),
        show (lam : ℂ) = algebraMap ℝ ℂ lam from rfl,
        LinearPMap.restrictScalars_resolvent hresR]
      exact h1
    exact ⟨hresC, hnorm⟩
  · rintro ⟨_, hdense, hres⟩
    have hdenseR : Dense ((B.restrictScalars ℝ).domain : Set X) := by
      simpa only [LinearPMap.restrictScalars_domain, Submodule.coe_restrictScalars] using hdense
    have hresR : ∀ lam : ℝ, 0 < lam → lam ∈ (B.restrictScalars ℝ).resolventSet := fun lam hlam ↦
      LinearPMap.mem_resolventSet_restrictScalars_iff.mpr (by simpa using (hres lam hlam).1)
    have hpowR : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, 0 < lam →
        ‖(B.restrictScalars ℝ).resolvent lam ^ n‖ ≤ 1 / (lam - 0) ^ n := by
      intro n hn lam hlam
      rw [sub_zero, one_div, ← inv_pow]
      have h1 : ‖(B.restrictScalars ℝ).resolvent lam‖ ≤ lam⁻¹ := by
        rw [← LinearPMap.restrictScalars_resolvent (hresR lam hlam),
          Complex.coe_algebraMap, ContinuousLinearMap.norm_restrictScalars]
        exact (hres lam hlam).2
      exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) h1 n)
    obtain ⟨S₀, hgen, hb⟩ := hilleYosida_generation (le_refl 1) hresR hpowR hdenseR
    refine ⟨{
      toStronglyContinuousSemigroup := S₀
      contracting := fun t ↦ by
        have hbt := hb.bound (t : ℝ) t.coe_nonneg
        rw [zero_mul, Real.exp_zero, mul_one, S₀.realOperator_coe] at hbt
        exact hbt }, hgen⟩

/-- Complex-generator version of the Hille–Yosida contraction characterization. -/
theorem tHY_complex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (B : X →ₗ.[ℂ] X) :
    (∃ S : ContractionSemigroup X,
        ∃ hS : S.toStronglyContinuousSemigroup.IsComplexLinear,
          S.toStronglyContinuousSemigroup.complexGenerator hS = B) ↔
      B.IsClosed ∧ Dense (B.domain : Set X) ∧
        ∀ lam : ℝ, 0 < lam →
          (lam : ℂ) ∈ B.resolventSet ∧ ‖B.resolvent (lam : ℂ)‖ ≤ lam⁻¹ := by
  rw [← tHY B]
  refine exists_congr fun S ↦ ?_
  rw [← complexGenerator_eq_iff_generator_eq_restrictScalars]
  exact ⟨fun ⟨hS, h⟩ ↦ ⟨hS, hS, h⟩, fun ⟨_, h⟩ ↦ h⟩

end HilleYosidaContraction

/-! ### 5. Gearhart–Prüss–Huang Exponential Stability -/

section ExponentialStability

/-- Gearhart–Prüss–Huang characterization (`limsup` form) for complex-linear contraction
semigroups on a complex Hilbert space. -/
theorem liuZExponential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      (∀ lam : ℝ, ((lam : ℂ) * Complex.I) ∈
          (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) ∧
        Filter.limsup (fun lam : ℝ ↦
          (‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
            ((lam : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ :=
  S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_resolvent_limsup_imag hS
    S.hasGrowthBound

/-- Gearhart–Prüss–Huang characterization (uniform norm-bound form) for complex-linear
contraction semigroups on a complex Hilbert space. -/
theorem liuZExponential_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      (∀ lam : ℝ, ((lam : ℂ) * Complex.I) ∈
          (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) ∧
        ∃ K : ℝ, ∀ lam : ℝ,
          ‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
            ((lam : ℂ) * Complex.I)‖ ≤ K :=
  S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS

end ExponentialStability

/-! ### 6. Imaginary-Axis Resolvent Extension from A Priori Estimates -/

section ImaginaryAxisExtension

private lemma convex_image_mul_I (I : Set ℝ) (hI : Convex ℝ I) :
    Convex ℝ ((fun ω : ℝ ↦ (ω : ℂ) * Complex.I) '' I) := by
  rintro _ ⟨ω₁, hω₁, rfl⟩ _ ⟨ω₂, hω₂, rfl⟩ a b ha hb hab
  refine ⟨a * ω₁ + b * ω₂, hI hω₁ hω₂ ha hb hab, ?_⟩
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- If `0 ∈ ρ(B)` and solutions of `(i λ I - B) U = F` satisfy `‖U‖ ≤ C_δ ‖F‖` for `|λ| > δ`,
then the entire imaginary axis `i ℝ` lies in `ρ(B)` and `‖(i ω I - B)⁻¹‖` is uniformly bounded
on `ℝ`. -/
theorem imag_subset_resolventSet_of_zero_mem_of_apriori {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (B : X →ₗ.[ℂ] X) (h0 : (0 : ℂ) ∈ B.resolventSet)
    (hapriori : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ U : B.domain, ‖(U : X)‖ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : X) - B U‖) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ B.resolventSet) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ ω : ℝ, ‖B.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K := by
  let δ : ℝ := (2 * (‖B.resolvent 0‖ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hsmall_res : ∀ ω : ℝ, |ω| ≤ δ →
      ((ω : ℂ) * Complex.I) ∈ B.resolventSet ∧
        ‖B.resolvent ((ω : ℂ) * Complex.I)‖ ≤ 2 * ‖B.resolvent 0‖ := by
    intro ω hω
    have hq_le : ‖(ω : ℂ) * Complex.I - 0‖ * ‖B.resolvent 0‖ ≤ 1 / 2 := by
      rw [sub_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hden : (0 : ℝ) < 2 * (‖B.resolvent 0‖ + 1) := by positivity
      calc |ω| * ‖B.resolvent 0‖ ≤ δ * ‖B.resolvent 0‖ :=
            mul_le_mul_of_nonneg_right hω (norm_nonneg _)
        _ = ‖B.resolvent 0‖ / (2 * (‖B.resolvent 0‖ + 1)) := by rw [inv_mul_eq_div]
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
            linarith
    have hq_lt : ‖(ω : ℂ) * Complex.I - 0‖ * ‖B.resolvent 0‖ < 1 :=
      hq_le.trans_lt (by norm_num)
    refine ⟨TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one h0 hq_lt, ?_⟩
    have hneu := LinearPMap.norm_resolvent_sub_sum_le h0 hq_lt 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hneu
    have hden : (1 : ℝ) / 2 ≤ 1 - ‖(ω : ℂ) * Complex.I - 0‖ * ‖B.resolvent 0‖ := by linarith
    rw [sub_zero] at hden
    calc ‖B.resolvent ((ω : ℂ) * Complex.I)‖
        ≤ ‖B.resolvent 0‖ / (1 - ‖(ω : ℂ) * Complex.I‖ * ‖B.resolvent 0‖) := hneu
      _ ≤ ‖B.resolvent 0‖ / (1 / 2) := div_le_div₀ (norm_nonneg _) le_rfl (by norm_num) hden
      _ = 2 * ‖B.resolvent 0‖ := by ring
  obtain ⟨C, hC_pos, hC⟩ := hapriori (δ / 2) (half_pos hδ_pos)
  have hnorm_of_gt : ∀ ω : ℝ, δ / 2 < |ω| → ((ω : ℂ) * Complex.I) ∈ B.resolventSet →
      ‖B.resolvent ((ω : ℂ) * Complex.I)‖ ≤ C := by
    intro ω hω hres
    refine ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun F ↦ ?_
    let U : B.domain := ⟨B.resolvent ((ω : ℂ) * Complex.I) F,
      LinearPMap.resolvent_mem_domain hres F⟩
    have hFU : ((ω : ℂ) * Complex.I) • (U : X) - B U = F :=
      LinearPMap.smul_sub_apply_resolvent hres F
    simpa only [U, hFU] using hC ω hω U
  have hpos_ray : (fun ω : ℝ ↦ (ω : ℂ) * Complex.I) '' Set.Ici δ ⊆ B.resolventSet := by
    refine LinearPMap.subset_resolventSet_of_convex_of_norm_resolvent_le (C := C)
      (convex_image_mul_I (Set.Ici δ) (convex_Ici δ))
      ⟨δ, le_rfl, rfl⟩
      (hsmall_res δ (by rw [abs_of_pos hδ_pos])).1 ?_
    rintro z ⟨ω, hω, rfl⟩ hz_res
    exact hnorm_of_gt ω
      (by rw [abs_of_pos (lt_of_lt_of_le hδ_pos hω)]; linarith [Set.mem_Ici.mp hω]) hz_res
  have hneg_ray : (fun ω : ℝ ↦ (ω : ℂ) * Complex.I) '' Set.Iic (-δ) ⊆ B.resolventSet := by
    refine LinearPMap.subset_resolventSet_of_convex_of_norm_resolvent_le (C := C)
      (convex_image_mul_I (Set.Iic (-δ)) (convex_Iic (-δ)))
      ⟨-δ, le_rfl, rfl⟩
      (hsmall_res (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])).1 ?_
    rintro z ⟨ω, hω, rfl⟩ hz_res
    have hω_neg : ω < 0 := lt_of_le_of_lt (Set.mem_Iic.mp hω) (neg_lt_zero.mpr hδ_pos)
    exact hnorm_of_gt ω (by rw [abs_of_neg hω_neg]; linarith [Set.mem_Iic.mp hω]) hz_res
  have hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ B.resolventSet := by
    intro ω
    rcases le_or_gt |ω| δ with hle | hgt
    · exact (hsmall_res ω hle).1
    · rcases lt_or_ge ω 0 with hneg | hpos
      · rw [abs_of_neg hneg] at hgt
        exact hneg_ray ⟨ω, Set.mem_Iic.mpr (by linarith), rfl⟩
      · rw [abs_of_nonneg hpos] at hgt
        exact hpos_ray ⟨ω, Set.mem_Ici.mpr hgt.le, rfl⟩
  refine ⟨hmem, max (2 * ‖B.resolvent 0‖) C, lt_of_lt_of_le hC_pos (le_max_right _ _), fun ω ↦ ?_⟩
  rcases le_or_gt |ω| δ with hle | hgt
  · exact (hsmall_res ω hle).2.trans (le_max_left _ _)
  · exact (hnorm_of_gt ω (by linarith) (hmem ω)).trans (le_max_right _ _)

/-- Combining `imag_subset_resolventSet_of_zero_mem_of_apriori` with Gearhart–Prüss–Huang gives
uniform exponential stability directly from `0 ∈ ρ(B)` and high-frequency resolvent bounds. -/
theorem eqvExponential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h0 : (0 : ℂ) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet)
    (hapriori : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ U : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖(U : H)‖ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : H) -
          S.toStronglyContinuousSemigroup.complexGenerator hS U‖) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  obtain ⟨hmem, K, _, hK⟩ := imag_subset_resolventSet_of_zero_mem_of_apriori _ h0 hapriori
  exact (liuZExponential_bounded S hS).mpr ⟨hmem, K, hK⟩

end ImaginaryAxisExtension

/-! ### 7. Liu–Zheng Analyticity Criterion and Observability Reduction -/

section AnalyticityCriterion

private lemma bddAbove_one_add_abs_mul_resolvent_of_limsup_lt_top {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (B : X →ₗ.[ℂ] X)
    (hmem : ∀ lam : ℝ, ((lam : ℂ) * Complex.I) ∈ B.resolventSet)
    (hlim : Filter.limsup (fun lam : ℝ ↦
      (‖(lam : ℂ) • B.resolvent ((lam : ℂ) * Complex.I)‖ : EReal))
      (Filter.cocompact ℝ) < ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ lam : ℝ, (1 + |lam|) * ‖B.resolvent ((lam : ℂ) * Complex.I)‖ ≤ C := by
  let f : ℝ → ℝ := fun lam ↦ ‖(lam : ℂ) • B.resolvent ((lam : ℂ) * Complex.I)‖
  have hlt_top : ∃ a : ℝ,
      Filter.limsup (fun lam : ℝ ↦ (f lam : EReal)) (Filter.cocompact ℝ) < (a : EReal) := by
    rcases eq_or_ne (Filter.limsup (fun lam : ℝ ↦ (f lam : EReal)) (Filter.cocompact ℝ)) ⊥
        with hbot | hne_bot
    · exact ⟨0, by rw [hbot]; exact EReal.bot_lt_coe 0⟩
    · set r : ℝ := (Filter.limsup (fun lam : ℝ ↦ (f lam : EReal)) (Filter.cocompact ℝ)).toReal
      refine ⟨r + 1, ?_⟩
      rw [← EReal.coe_toReal hlim.ne hne_bot, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨a, ha⟩ := hlt_top
  have hev : ∀ᶠ lam in Filter.cocompact ℝ, (f lam : EReal) < (a : EReal) :=
    Filter.eventually_lt_of_limsup_lt ha
  rw [Filter.hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨s, hs_comp, hs_out⟩ := hev
  obtain ⟨R, hR⟩ := hs_comp.isBounded.subset_closedBall (0 : ℝ)
  have hcont_res : Continuous (fun lam : ℝ ↦ B.resolvent ((lam : ℂ) * Complex.I)) :=
    (LinearPMap.analyticOnNhd_resolvent B).continuousOn.comp_continuous
      (Complex.continuous_ofReal.mul continuous_const) hmem
  have hcont_g : Continuous (fun lam : ℝ ↦ (1 + |lam|) * ‖B.resolvent ((lam : ℂ) * Complex.I)‖) :=
    (continuous_const.add continuous_abs).mul hcont_res.norm
  let R' : ℝ := max R 1
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
    hcont_g.continuousOn
  refine ⟨max (max C₀ (2 * a)) 1, le_max_right _ _, fun lam ↦ ?_⟩
  by_cases hlam : lam ∈ Set.Icc (-R') R'
  · have hle : (1 + |lam|) * ‖B.resolvent ((lam : ℂ) * Complex.I)‖ ≤ C₀ := by
      have h1 := hC₀ lam hlam
      rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))] at h1
    exact hle.trans ((le_max_left C₀ (2 * a)).trans (le_max_left _ 1))
  · have hnot_mem : lam ∉ s := by
      intro hmem_s
      have hball := hR hmem_s
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hball
      exact hlam ⟨by linarith [le_max_left R 1], by linarith [le_max_left R 1]⟩
    have hlt : f lam < a := EReal.coe_lt_coe_iff.mp (hs_out hnot_mem)
    have hlam_ge : 1 ≤ |lam| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
      rcases hlam with hlt' | hgt'
      · have hR1 : 1 ≤ R' := le_max_right R 1
        rw [abs_of_neg (by linarith)]
        linarith
      · have hR1 : 1 ≤ R' := le_max_right R 1
        rw [abs_of_pos (by linarith)]
        linarith
    have h1_abs : 1 + |lam| ≤ 2 * |lam| := by linarith
    have hf_eq : f lam = |lam| * ‖B.resolvent ((lam : ℂ) * Complex.I)‖ := by
      dsimp only [f]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc (1 + |lam|) * ‖B.resolvent ((lam : ℂ) * Complex.I)‖
        ≤ (2 * |lam|) * ‖B.resolvent ((lam : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_right h1_abs (norm_nonneg _)
      _ = 2 * f lam := by rw [hf_eq]; ring
      _ ≤ 2 * a := by linarith
      _ ≤ max (max C₀ (2 * a)) 1 := (le_max_right C₀ (2 * a)).trans (le_max_left _ 1)

private lemma notMem_closedSector_of_re_nonpos {θ : ℝ} (hθ : θ < Real.pi / 2)
    {μ : ℂ} (hre : μ.re ≤ 0) (hμ0 : μ ≠ 0) :
    μ ∉ Complex.closedSector θ := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨hμ0, ?_⟩
  have hnot : ¬ |μ.arg| < Real.pi / 2 := by
    intro hlt
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp hlt with hpos | h0
    · linarith
    · exact hμ0 h0
  linarith [not_lt.mp hnot]

private lemma notMem_closedSector_of_tan_lt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    {μ : ℂ} (hre : 0 < μ.re) (htan : μ.re * Real.tan θ < |μ.im|) :
    μ ∉ Complex.closedSector θ := by
  have hμ0 : μ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨hμ0, ?_⟩
  have harg_lt : |μ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan_eq : Real.tan |μ.arg| = |μ.im| / μ.re := by
    rcases le_or_gt 0 μ.arg with h | h
    · rw [abs_of_nonneg h, Complex.tan_arg, abs_of_nonneg (Complex.arg_nonneg_iff.mp h)]
    · rw [abs_of_neg h, Real.tan_neg, Complex.tan_arg, abs_of_neg (Complex.arg_neg_iff.mp h),
        neg_div]
  have htan_lt : Real.tan θ < Real.tan |μ.arg| := by
    rw [htan_eq, lt_div_iff₀ hre]
    linarith [htan]
  by_contra hle
  have harg_le : |μ.arg| ≤ θ := not_lt.mp hle
  have htan_le : Real.tan |μ.arg| ≤ Real.tan θ :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg μ.arg, Real.pi_pos], harg_lt⟩
      ⟨by linarith [Real.pi_pos, hθ0], hθ⟩ harg_le
  exact (not_lt.mpr htan_le) htan_lt

/-- **Liu–Zheng analyticity criterion** (`limsup` form): for a complex-linear contraction
semigroup `S` whose complex generator `B` satisfies `i ℝ ⊆ ρ(B)`, `S` is a bounded analytic
semigroup if and only if `limsup_{|λ| → ∞} ‖λ (i λ I - B)⁻¹‖ < ∞`. -/
theorem liuZAnaliticity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hmem : ∀ lam : ℝ, ((lam : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS ↔
      Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ := by
  let B := S.toStronglyContinuousSemigroup.complexGenerator hS
  constructor
  · intro hba
    obtain ⟨ω, hω, hsec⟩ :=
      (S.toStronglyContinuousSemigroup.isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle
        hS).mp hba
    let θ : ℝ := (ω + Real.pi / 2) / 2
    have hωθ : ω < θ := by dsimp only [θ]; linarith [hω.2]
    have hθπ2 : θ < Real.pi / 2 := by dsimp only [θ]; linarith [hω.2]
    have hθπ : θ < Real.pi := hθπ2.trans (by linarith [Real.pi_pos])
    obtain ⟨K, hK_pos, hK⟩ := hsec.exists_resolvent_bound hωθ hθπ
    have hle : Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • B.resolvent ((lam : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) ≤ (K : EReal) := by
      refine Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ (.of_forall fun lam ↦ ?_)
      rw [EReal.coe_le_coe_iff]
      by_cases hlam0 : lam = 0
      · subst hlam0; simp [hK_pos.le]
      · let μ : ℂ := -((lam : ℂ) * Complex.I)
        have hμ_re : μ.re ≤ 0 := by simp [μ]
        have hμ0 : μ ≠ 0 := by
          simp only [μ, ne_eq, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero,
            Complex.I_ne_zero, or_false]
          exact hlam0
        have hμ_not : μ ∉ Complex.closedSector θ :=
          notMem_closedSector_of_re_nonpos hθπ2 hμ_re hμ0
        have hbound := hK μ hμ_not
        have hres_eq : (-B).resolvent μ = -B.resolvent ((lam : ℂ) * Complex.I) := by
          simpa only [μ] using LinearPMap.resolvent_neg (hmem lam)
        rw [hres_eq, smul_neg, norm_neg, neg_smul, norm_neg] at hbound
        simpa only [norm_smul, Complex.norm_mul, Complex.norm_I, mul_one] using hbound
    exact hle.trans_lt (EReal.coe_lt_top K)
  · intro hlim
    obtain ⟨C, hC1, hC⟩ := bddAbove_one_add_abs_mul_resolvent_of_limsup_lt_top B hmem hlim
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    let r₀ : ℝ := -(1 / (4 * C))
    have hr₀ : r₀ < 0 := neg_lt_zero.mpr (by positivity)
    have hstrip : ∀ z : ℂ, r₀ < z.re →
        z ∈ B.resolventSet ∧ ‖z • B.resolvent z‖ ≤ 1 + 2 * C := by
      intro z hz
      have h1z : 0 < 1 + |z.im| := by positivity
      by_cases hcase : z.re ≤ (1 + |z.im|) / (2 * C)
      · let lam : ℂ := (z.im : ℂ) * Complex.I
        have hsub : z - lam = (z.re : ℂ) := by apply Complex.ext <;> simp [lam]
        have hnorm_sub : ‖z - lam‖ = |z.re| := by
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        have hre_abs : |z.re| ≤ (1 + |z.im|) / (2 * C) := by
          refine abs_le.mpr ⟨?_, hcase⟩
          have h1 : -(1 / (4 * C)) < z.re := hz
          have h2 : -((1 + |z.im|) / (2 * C)) ≤ -(1 / (4 * C)) := by
            rw [neg_le_neg_iff]
            have hle1 : (1 : ℝ) ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
            calc 1 / (4 * C) ≤ 1 / (2 * C) :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
              _ ≤ (1 + |z.im|) / (2 * C) :=
                  div_le_div_of_nonneg_right hle1 (by positivity)
          linarith
        have hRlam : ‖B.resolvent lam‖ ≤ C / (1 + |z.im|) := by
          exact (le_div_iff₀' h1z).mpr (hC z.im)
        have hq_le : ‖z - lam‖ * ‖B.resolvent lam‖ ≤ 1 / 2 := by
          rw [hnorm_sub]
          calc |z.re| * ‖B.resolvent lam‖
              ≤ ((1 + |z.im|) / (2 * C)) * (C / (1 + |z.im|)) :=
                mul_le_mul hre_abs hRlam (norm_nonneg _) (by positivity)
            _ = 1 / 2 := by field_simp [hC_pos.ne', h1z.ne']
        have hq_lt : ‖z - lam‖ * ‖B.resolvent lam‖ < 1 := hq_le.trans_lt (by norm_num)
        have hz_res : z ∈ B.resolventSet :=
          TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one (hmem z.im) hq_lt
        have hneu := LinearPMap.norm_resolvent_sub_sum_le (hmem z.im) hq_lt 0
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hneu
        have hres_z : ‖B.resolvent z‖ ≤ 2 * C / (1 + |z.im|) := by
          calc ‖B.resolvent z‖
              ≤ ‖B.resolvent lam‖ / (1 - ‖z - lam‖ * ‖B.resolvent lam‖) := hneu
            _ ≤ (C / (1 + |z.im|)) / (1 / 2) :=
                div_le_div₀ (by positivity) hRlam (by norm_num) (by linarith)
            _ = 2 * C / (1 + |z.im|) := by ring
        have hnorm_z : ‖z‖ ≤ (1 / (2 * C) + 1) * (1 + |z.im|) := by
          calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
            _ ≤ (1 + |z.im|) / (2 * C) + (1 + |z.im|) := by linarith [hre_abs]
            _ = (1 / (2 * C) + 1) * (1 + |z.im|) := by ring
        refine ⟨hz_res, ?_⟩
        rw [norm_smul]
        calc ‖z‖ * ‖B.resolvent z‖
            ≤ ((1 / (2 * C) + 1) * (1 + |z.im|)) * (2 * C / (1 + |z.im|)) :=
              mul_le_mul hnorm_z hres_z (norm_nonneg _) (by positivity)
          _ = 1 + 2 * C := by field_simp [hC_pos.ne', h1z.ne']
      · push Not at hcase
        have hz_re : 0 < z.re := lt_of_le_of_lt (by positivity) hcase
        have hz_res : z ∈ B.resolventSet :=
          S.toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator hS
            S.hasGrowthBound hz_re
        have hres_z : ‖B.resolvent z‖ ≤ 1 / z.re := by
          simpa only [sub_zero] using
            S.toStronglyContinuousSemigroup.norm_resolvent_complexGenerator_le
              hS S.hasGrowthBound hz_re
        have him_lt : |z.im| < 2 * C * z.re := by
          have hmul : 1 + |z.im| < z.re * (2 * C) := (div_lt_iff₀ (by positivity)).mp hcase
          linarith
        have hnorm_z : ‖z‖ ≤ (1 + 2 * C) * z.re := by
          have htri : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_pos hz_re] at htri
          linarith
        refine ⟨hz_res, ?_⟩
        rw [norm_smul]
        calc ‖z‖ * ‖B.resolvent z‖
            ≤ ((1 + 2 * C) * z.re) * (1 / z.re) :=
              mul_le_mul hnorm_z hres_z (norm_nonneg _) (by positivity)
          _ = 1 + 2 * C := by field_simp [hz_re.ne']
    have hdense : Dense (B.domain : Set H) := by
      have hd := S.toStronglyContinuousSemigroup.dense_complexDomain hS
      rwa [← S.toStronglyContinuousSemigroup.complexGenerator_domain hS] at hd
    open StronglyContinuousSemigroup in
    obtain ⟨S₀, hS₀, hba₀, hgen₀⟩ :=
      exists_stronglyContinuousSemigroup_isBoundedAnalyticSemigroup_of_re_gt
        (G := B) hdense hr₀ (fun z hz ↦ (hstrip z hz).1) ⟨1 + 2 * C, fun z hz ↦ (hstrip z hz).2⟩
    have hgen_eq : S₀.generator = S.toStronglyContinuousSemigroup.generator := by
      rw [← S₀.complexGenerator_restrictScalars hS₀, hgen₀,
        S.toStronglyContinuousSemigroup.complexGenerator_restrictScalars hS]
    have hS_eq : S₀ = S.toStronglyContinuousSemigroup :=
      StronglyContinuousSemigroup.eq_of_generator_eq hgen_eq
    subst hS_eq
    exact hba₀

/-- Uniform operator-norm bound version of `liuZAnaliticity`. -/
theorem liuZAnaliticity_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hmem : ∀ lam : ℝ, ((lam : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS ↔
      ∃ K : ℝ, 0 < K ∧ ∀ lam : ℝ,
        ‖(lam : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ ≤ K := by
  rw [liuZAnaliticity S hS hmem]
  constructor
  · intro hlim
    obtain ⟨C, hC1, hC⟩ :=
      bddAbove_one_add_abs_mul_resolvent_of_limsup_lt_top _ hmem hlim
    refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, fun lam ↦ ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |lam| * ‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
            ((lam : ℂ) * Complex.I)‖
        ≤ (1 + |lam|) * ‖(S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
            ((lam : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ C := hC lam
  · rintro ⟨K, _, hK⟩
    have hle : Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) ≤ (K : EReal) :=
      Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
        (.of_forall fun lam ↦ EReal.coe_le_coe_iff.mpr (hK lam))
    exact hle.trans_lt (EReal.coe_lt_top K)

/-- For a contraction semigroup with `i ℝ ⊆ ρ(B)`, `IsAnalyticSemigroup` is equivalent to
`IsBoundedAnalyticSemigroup` and to the Liu–Zheng `limsup` condition. -/
theorem liuZAnaliticity_isAnalyticSemigroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hmem : ∀ lam : ℝ, ((lam : ℂ) * Complex.I) ∈
      (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) :
    S.toStronglyContinuousSemigroup.IsAnalyticSemigroup hS ↔
      Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((lam : ℂ) * Complex.I)‖ : EReal)) (Filter.cocompact ℝ) < ⊤ := by
  let B := S.toStronglyContinuousSemigroup.complexGenerator hS
  constructor
  · intro ha
    obtain ⟨r, ω, hω, hsec⟩ :=
      (S.toStronglyContinuousSemigroup.isAnalyticSemigroup_iff_exists_isSectorialOfAngle hS).mp ha
    let θ : ℝ := (ω + Real.pi / 2) / 2
    have hωθ : ω < θ := by dsimp only [θ]; linarith [hω.2]
    have hθ0 : 0 ≤ θ := le_trans hω.1.le hωθ.le
    have hθπ2 : θ < Real.pi / 2 := by dsimp only [θ]; linarith [hω.2]
    have hθπ : θ < Real.pi := hθπ2.trans (by linarith [Real.pi_pos])
    obtain ⟨K, _, hK⟩ := hsec.exists_resolvent_bound hωθ hθπ
    let R : ℝ := max r 0 * Real.tan θ + 1
    have hbound : ∀ lam : ℝ, R < |lam| →
        ‖(lam : ℂ) • B.resolvent ((lam : ℂ) * Complex.I)‖ ≤ K := by
      intro lam hlam
      let μ : ℂ := (r : ℂ) - (lam : ℂ) * Complex.I
      have hlam_ne : lam ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hlam
        have htan_nn : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 hθπ2.le
        have : 0 < R := by dsimp only [R]; positivity
        linarith
      have hμ0 : μ ≠ 0 := by
        intro h0
        have him : μ.im = 0 := by rw [h0, Complex.zero_im]
        simp only [μ, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_eq_zero] at him
        exact hlam_ne him
      have hμ_not : μ ∉ Complex.closedSector θ := by
        rcases le_or_gt μ.re 0 with hre | hre
        · exact notMem_closedSector_of_re_nonpos hθπ2 hre hμ0
        · have hμ_re : μ.re = r := by simp [μ]
          have hμ_im : |μ.im| = |lam| := by simp [μ]
          have htan_nn : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 hθπ2.le
          have htan_lt : μ.re * Real.tan θ < |μ.im| := by
            rw [hμ_re, hμ_im]
            have hle_mul : r * Real.tan θ ≤ max r 0 * Real.tan θ :=
              mul_le_mul_of_nonneg_right (le_max_left r 0) htan_nn
            have hleR : r * Real.tan θ < R := by dsimp only [R]; linarith
            exact hleR.trans hlam
          exact notMem_closedSector_of_tan_lt hθ0 hθπ2 hre htan_lt
      have hμ_bound := hK μ hμ_not
      have hneg_add : -μ + (r : ℂ) = (lam : ℂ) * Complex.I := by dsimp only [μ]; ring
      have hres_eq : (-LinearPMap.subScalar B (r : ℂ)).resolvent μ =
          -B.resolvent ((lam : ℂ) * Complex.I) := by
        have hsub : -μ ∈ (LinearPMap.subScalar B (r : ℂ)).resolventSet :=
          TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr (by rw [hneg_add]; exact hmem lam)
        rw [show μ = -(-μ) from (neg_neg μ).symm, LinearPMap.resolvent_neg hsub,
          TauCeti.LinearPMap.resolvent_subScalar (by rw [hneg_add]; exact hmem lam), hneg_add]
      rw [hres_eq, smul_neg, norm_neg, norm_smul] at hμ_bound
      have him_le : ‖(lam : ℂ)‖ ≤ ‖μ‖ := by
        have h1 : |μ.im| ≤ ‖μ‖ := Complex.abs_im_le_norm μ
        have h2 : |μ.im| = |lam| := by simp [μ]
        rwa [Complex.norm_real, Real.norm_eq_abs, ← h2]
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right him_le (norm_nonneg _)).trans hμ_bound
    have hev : ∀ᶠ lam : ℝ in Filter.cocompact ℝ,
        (‖(lam : ℂ) • B.resolvent ((lam : ℂ) * Complex.I)‖ : EReal) ≤ (K : EReal) := by
      rw [Filter.hasBasis_cocompact.eventually_iff]
      refine ⟨Metric.closedBall (0 : ℝ) (max R 0), isCompact_closedBall 0 _, fun lam hlam ↦ ?_⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hlam
      exact EReal.coe_le_coe_iff.mpr (hbound lam ((le_max_left R 0).trans_lt hlam))
    have hle : Filter.limsup (fun lam : ℝ ↦
        (‖(lam : ℂ) • B.resolvent ((lam : ℂ) * Complex.I)‖ : EReal))
        (Filter.cocompact ℝ) ≤ (K : EReal) :=
      Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hev
    exact hle.trans_lt (EReal.coe_lt_top K)
  · intro hlim
    exact ((liuZAnaliticity S hS hmem).mpr hlim).isAnalyticSemigroup

/-- Operator-level observability estimate for imaginary-axis resolvent scaling: if `0 ∈ ρ(B)` and
solutions of `(i λ I - B) U = F` satisfy `|λ| ‖U‖² ≤ C_δ ‖F‖ ‖U‖` for `|λ| > δ`, then
`i ℝ ⊆ ρ(B)` and `‖λ (i λ I - B)⁻¹‖` is uniformly bounded on `ℝ`. -/
theorem imag_resolvent_smul_bounded_of_zero_mem_of_apriori {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (B : X →ₗ.[ℂ] X) (h0 : (0 : ℂ) ∈ B.resolventSet)
    (hapriori : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ U : B.domain, |lam| * ‖(U : X)‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : X) - B U‖ * ‖(U : X)‖) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ B.resolventSet) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ ω : ℝ, ‖(ω : ℂ) • B.resolvent ((ω : ℂ) * Complex.I)‖ ≤ M := by
  have hapriori_lin : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ U : B.domain, ‖(U : X)‖ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : X) - B U‖ := by
    intro δ hδ
    obtain ⟨C, hC_pos, hC⟩ := hapriori δ hδ
    refine ⟨C / δ, div_pos hC_pos hδ, fun lam hlam U ↦ ?_⟩
    by_cases hU0 : (U : X) = 0
    · rw [hU0, norm_zero]
      exact mul_nonneg (div_pos hC_pos hδ).le (norm_nonneg _)
    · have hU_pos : 0 < ‖(U : X)‖ := norm_pos_iff.mpr hU0
      have h1 : |lam| * ‖(U : X)‖ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : X) - B U‖ := by
        refine (mul_le_mul_iff_left₀ hU_pos).mp ?_
        calc |lam| * ‖(U : X)‖ * ‖(U : X)‖ = |lam| * ‖(U : X)‖ ^ 2 := by ring
          _ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : X) - B U‖ * ‖(U : X)‖ := hC lam hlam U
      have h2 : δ * ‖(U : X)‖ ≤ C * ‖((lam : ℂ) * Complex.I) • (U : X) - B U‖ :=
        (mul_le_mul_of_nonneg_right hlam.le (norm_nonneg _)).trans h1
      rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
      exact h2
  obtain ⟨hmem, K, hK_pos, hK⟩ := imag_subset_resolventSet_of_zero_mem_of_apriori B h0 hapriori_lin
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hapriori 1 zero_lt_one
  refine ⟨hmem, max K C₁, lt_of_lt_of_le hK_pos (le_max_left K C₁), fun ω ↦ ?_⟩
  by_cases hω : |ω| ≤ 1
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |ω| * ‖B.resolvent ((ω : ℂ) * Complex.I)‖
        ≤ 1 * K := mul_le_mul hω (hK ω) (norm_nonneg _) zero_le_one
      _ = K := one_mul K
      _ ≤ max K C₁ := le_max_left K C₁
  · push Not at hω
    refine le_trans ?_ (le_max_right K C₁)
    refine ContinuousLinearMap.opNorm_le_bound _ hC₁_pos.le fun F ↦ ?_
    let U : B.domain := ⟨B.resolvent ((ω : ℂ) * Complex.I) F,
      LinearPMap.resolvent_mem_domain (hmem ω) F⟩
    have hFU : ((ω : ℂ) * Complex.I) • (U : X) - B U = F :=
      LinearPMap.smul_sub_apply_resolvent (hmem ω) F
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    change |ω| * ‖(U : X)‖ ≤ C₁ * ‖F‖
    by_cases hU0 : (U : X) = 0
    · rw [hU0, norm_zero, mul_zero]; exact mul_nonneg hC₁_pos.le (norm_nonneg _)
    · have hU_pos : 0 < ‖(U : X)‖ := norm_pos_iff.mpr hU0
      refine (mul_le_mul_iff_left₀ hU_pos).mp ?_
      calc |ω| * ‖(U : X)‖ * ‖(U : X)‖ = |ω| * ‖(U : X)‖ ^ 2 := by ring
        _ ≤ C₁ * ‖((ω : ℂ) * Complex.I) • (U : X) - B U‖ * ‖(U : X)‖ := hC₁ ω hω U
        _ = C₁ * ‖F‖ * ‖(U : X)‖ := by rw [hFU]

/-- Remark `ObsEquivAnaly`: for a contraction semigroup with `0 ∈ ρ(B)`, the high-frequency a
priori estimate `|λ| ‖U‖² ≤ C_δ ‖(i λ I - B) U‖ ‖U‖` yields `i ℝ ⊆ ρ(B)`, a uniform bound on
`‖λ (i λ I - B)⁻¹‖`, and hence bounded analyticity of `S`. -/
theorem obsEquivAnaly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h0 : (0 : ℂ) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet)
    (hapriori : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, δ < |lam| →
      ∀ U : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        |lam| * ‖(U : H)‖ ^ 2 ≤
          C * ‖((lam : ℂ) * Complex.I) • (U : H) -
            S.toStronglyContinuousSemigroup.complexGenerator hS U‖ * ‖(U : H)‖) :
    (∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈
        (S.toStronglyContinuousSemigroup.complexGenerator hS).resolventSet) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ ω : ℝ,
        ‖(ω : ℂ) • (S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent
          ((ω : ℂ) * Complex.I)‖ ≤ M) ∧
      S.toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup hS := by
  obtain ⟨hmem, M, hM_pos, hM⟩ :=
    imag_resolvent_smul_bounded_of_zero_mem_of_apriori _ h0 hapriori
  exact ⟨hmem, ⟨M, hM_pos, hM⟩, (liuZAnaliticity_bounded S hS hmem).mpr ⟨M, hM_pos, hM⟩⟩

end AnalyticityCriterion

end Papers.arxiv_2309_04906
