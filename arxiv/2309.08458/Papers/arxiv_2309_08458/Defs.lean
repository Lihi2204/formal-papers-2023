module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzTraceLp
public import Mathlib.Analysis.Convex.Uniform
public import Papers.arxiv_2309_08458.Nemytskii
public import Papers.arxiv_2309_08458.Pseudomonotone

import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Mixed Boundary Value Spaces, Weak Solutions, and Variational Operators

Mixed-Dirichlet Sobolev spaces, inhomogeneous boundary constraint sets, weak solution predicates,
and dual-valued variational operators for `arXiv:2309.08458v1` (*A class of elliptic mixed boundary
value problems with $(p,q)$-Laplacian: existence, comparison and optimal control*, Sections 1–3).

## Main declarations

* **Critical exponent and boundary partitions** (`main.tex:179–185`, `\label{defp1*}`):
  `sobolevCriticalExp`, `ofReal_lt_sobolevCriticalExp_iff`, `IsMixedBoundaryPartition`,
  `isFiniteMeasure_volumeRestrict`, `isFiniteMeasure_euclideanSurfaceMeasure`,
  `isFiniteMeasure_surfaceRestrict`.
* **`(p, q)`-energy, space `V`, and constraint sets `K`, `K₀`** (`main.tex:270–276, 433–457`):
  `pqEnergy`, `mixedSpaceV`, `uniformConvexSpace_mixedSpaceV`,
  `surjective_inclusionInDoubleDual_mixedSpaceV`, `secondCountableTopology_mixedSpaceV`,
  `gradNormV`, `exists_poincare_mixedSpaceV`, `valueOnVL`, `gradientOnVL`, `traceOnVL`,
  `sobolevEmbedThetaL`, `gradientLqOnVL`, `dirichletSetK`, `convex_dirichletSetK`,
  `isClosed_dirichletSetK`, `nonempty_dirichletSetK_of_disjoint_closure`, `dirichletSubmoduleK0`,
  `sub_mem_dirichletSubmoduleK0_of_mem_dirichletSetK`, `add_mem_dirichletSetK_iff`.
* **Weak solutions, operators `A, B, L, f`, equivalences, and `H(0)`** (`\label{DEF1}`,
  `\label{operator_representation}`, `\label{eqnss3.2}`, `\label{eqnss3.021}`, `\label{eqnss3.11}`,
  `\label{eqnss3.12}`, `\label{eqnss3.13}`, `main.tex:586–589`):
  `IsWeakSolutionProblem1`, `IsWeakSolutionProblem2`, `lpPairingPullbackL`,
  `lpInnerPairingPullbackL`, `pqLaplaceOp`, `reactionOp`, `robinBoundaryOp`, `sourceFunctional`,
  `isWeakSolutionProblem2_iff_forall_pairing`, `isWeakSolutionProblem2_iff_operator_eq`,
  `isWeakSolutionProblem1_iff_variational_eq`, `IsComparisonSignCondition`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_08458

open Bornology Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Critical Sobolev Exponent `p*` and Mixed Boundary Partition -/

section CriticalExpAndBoundary

/-- Critical Sobolev exponent `p* = N p / (N - p)` when `p < N`, and `∞` when `N ≤ p`. -/
def sobolevCriticalExp (N : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if p < (N : ℝ) then ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p)) else ∞

/-- Definitional formula for `sobolevCriticalExp`. -/
theorem sobolevCriticalExp_def (N : ℕ) (p : ℝ) :
    sobolevCriticalExp N p =
      if p < (N : ℝ) then ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p)) else ∞ := by rfl

/-- Subdimensional formula `sobolevCriticalExp N p = ENNReal.ofReal (N * p / (N - p))` (`p < N`). -/
theorem sobolevCriticalExp_of_lt {N : ℕ} {p : ℝ} (hp : p < (N : ℝ)) :
    sobolevCriticalExp N p = ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p)) := by
  simp [sobolevCriticalExp_def, hp]

/-- Critical and superdimensional formula `sobolevCriticalExp N p = ∞` (`N ≤ p`). -/
theorem sobolevCriticalExp_of_ge {N : ℕ} {p : ℝ} (hp : (N : ℝ) ≤ p) :
    sobolevCriticalExp N p = ∞ := by
  simp [sobolevCriticalExp_def, not_lt.mpr hp]

/-- Subcriticality `ENNReal.ofReal θ < sobolevCriticalExp N p` for `0 < N`, `1 < p`, and `1 < θ`
is equivalent to `(ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal θ)⁻¹ + (N : ℝ≥0∞)⁻¹`. -/
theorem ofReal_lt_sobolevCriticalExp_iff {N : ℕ} (hN : 0 < N) {p θ : ℝ}
    (hp : 1 < p) (hθ : 1 < θ) :
    ENNReal.ofReal θ < sobolevCriticalExp N p ↔
      (ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal θ)⁻¹ + (N : ℝ≥0∞)⁻¹ := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hrhs_iff : ((ENNReal.ofReal p)⁻¹ < (ENNReal.ofReal θ)⁻¹ + (N : ℝ≥0∞)⁻¹) ↔
      p⁻¹ < θ⁻¹ + (N : ℝ)⁻¹ := by
    have hN_enn : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
    rw [hN_enn, ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hθ_pos,
      ← ENNReal.ofReal_inv_of_pos hN_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hθ_pos.le) (inv_nonneg.mpr hN_pos.le),
      ENNReal.ofReal_lt_ofReal_iff (add_pos (inv_pos.mpr hθ_pos) (inv_pos.mpr hN_pos))]
  rw [hrhs_iff]
  rcases lt_or_ge p (N : ℝ) with hpN | hpN
  · have hsub_pos : 0 < (N : ℝ) - p := sub_pos.mpr hpN
    have hcrit_pos : 0 < (N : ℝ) * p / ((N : ℝ) - p) := div_pos (mul_pos hN_pos hp_pos) hsub_pos
    rw [sobolevCriticalExp_of_lt hpN, ENNReal.ofReal_lt_ofReal_iff hcrit_pos,
      lt_div_iff₀ hsub_pos]
    constructor <;> intro h
    · field_simp [hp_pos.ne', hθ_pos.ne', hN_pos.ne']
      nlinarith
    · have h' := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h hp_pos)
        (mul_pos hN_pos hθ_pos)
      field_simp [hp_pos.ne', hθ_pos.ne', hN_pos.ne'] at h'
      nlinarith
  · rw [sobolevCriticalExp_of_ge hpN]
    exact iff_of_true ENNReal.ofReal_lt_top (by linarith [inv_anti₀ hN_pos hpN, inv_pos.mpr hθ_pos])

/-- Decomposition of `frontier Ω` into three measurable pairwise disjoint subsets `Γ₁, Γ₂, Γ₃`
with `0 < euclideanSurfaceMeasure Ω Γ₁`. -/
def IsMixedBoundaryPartition {N : ℕ} (Ω Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  Γ₁ ⊆ frontier Ω ∧ Γ₂ ⊆ frontier Ω ∧ Γ₃ ⊆ frontier Ω ∧
    MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃ ∧
    Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃ ∧ Disjoint Γ₂ Γ₃ ∧
    Γ₁ ∪ Γ₂ ∪ Γ₃ = frontier Ω ∧ 0 < euclideanSurfaceMeasure Ω Γ₁

/-- Definitional expansion of `IsMixedBoundaryPartition`. -/
theorem isMixedBoundaryPartition_def {N : ℕ} (Ω Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃ =
      (Γ₁ ⊆ frontier Ω ∧ Γ₂ ⊆ frontier Ω ∧ Γ₃ ⊆ frontier Ω ∧
        MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃ ∧
        Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃ ∧ Disjoint Γ₂ Γ₃ ∧
        Γ₁ ∪ Γ₂ ∪ Γ₃ = frontier Ω ∧ 0 < euclideanSurfaceMeasure Ω Γ₁) := by rfl

@[grind =]
theorem isMixedBoundaryPartition_iff {N : ℕ} {Ω Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))} :
    IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃ ↔
      Γ₁ ⊆ frontier Ω ∧ Γ₂ ⊆ frontier Ω ∧ Γ₃ ⊆ frontier Ω ∧
        MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃ ∧
        Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃ ∧ Disjoint Γ₂ Γ₃ ∧
        Γ₁ ∪ Γ₂ ∪ Γ₃ = frontier Ω ∧ 0 < euclideanSurfaceMeasure Ω Γ₁ := by rfl

namespace IsMixedBoundaryPartition

variable {N : ℕ} {Ω Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}

/-- `Γ₁` is contained in `frontier Ω`. -/
theorem subset_frontier₁ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₁ ⊆ frontier Ω := h.1
/-- `Γ₂` is contained in `frontier Ω`. -/
theorem subset_frontier₂ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₂ ⊆ frontier Ω := h.2.1
/-- `Γ₃` is contained in `frontier Ω`. -/
theorem subset_frontier₃ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₃ ⊆ frontier Ω := h.2.2.1
/-- `Γ₁` is Borel measurable. -/
theorem measurableSet₁ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : MeasurableSet Γ₁ := h.2.2.2.1
/-- `Γ₂` is Borel measurable. -/
theorem measurableSet₂ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : MeasurableSet Γ₂ := h.2.2.2.2.1
/-- `Γ₃` is Borel measurable. -/
theorem measurableSet₃ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : MeasurableSet Γ₃ :=
  h.2.2.2.2.2.1
/-- `Γ₁` and `Γ₂` are disjoint. -/
theorem disjoint₁₂ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Disjoint Γ₁ Γ₂ := h.2.2.2.2.2.2.1
/-- `Γ₁` and `Γ₃` are disjoint. -/
theorem disjoint₁₃ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Disjoint Γ₁ Γ₃ := h.2.2.2.2.2.2.2.1
/-- `Γ₂` and `Γ₃` are disjoint. -/
theorem disjoint₂₃ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Disjoint Γ₂ Γ₃ :=
  h.2.2.2.2.2.2.2.2.1
/-- `Γ₁ ∪ Γ₂ ∪ Γ₃` covers `frontier Ω`. -/
theorem union_eq (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) : Γ₁ ∪ Γ₂ ∪ Γ₃ = frontier Ω :=
  h.2.2.2.2.2.2.2.2.2.1
/-- `Γ₁` has strictly positive `(N - 1)`-dimensional Euclidean surface measure. -/
theorem measure_pos₁ (h : IsMixedBoundaryPartition Ω Γ₁ Γ₂ Γ₃) :
    0 < euclideanSurfaceMeasure Ω Γ₁ := h.2.2.2.2.2.2.2.2.2.2

end IsMixedBoundaryPartition

/-- Lebesgue measure restricted to a bounded Lipschitz domain `Ω ⊆ ℝ^N` is finite. -/
theorem isFiniteMeasure_volumeRestrict {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩

/-- Euclidean frontier surface measure on a bounded Lipschitz domain `Ω ⊆ ℝ^N` is finite. -/
theorem isFiniteMeasure_euclideanSurfaceMeasure {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain Ω) : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω),
    ← euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet]
  exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

/-- Restriction of `euclideanSurfaceMeasure Ω` to any boundary subset `Γ` on a bounded Lipschitz
domain `Ω ⊆ ℝ^N` is a finite measure. -/
theorem isFiniteMeasure_surfaceRestrict {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain Ω) (Γ : Set (EuclideanSpace ℝ (Fin N))) :
    IsFiniteMeasure ((euclideanSurfaceMeasure Ω).restrict Γ) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  infer_instance

end CriticalExpAndBoundary

/-! ### 2. `(p, q)`-Energy, Mixed-Dirichlet Space `V`, Embeddings, and Sets `K`, `K₀` -/

section EnergyAndHelpers

/-- The `(p, q)`-Dirichlet gradient energy functional
`I(u) = ∫_Ω (‖∇u(x)‖^p / p + ‖∇u(x)‖^q / q) dx` on `W^{1,p}(Ω)`. -/
def pqEnergy {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p)) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
    (‖W1p.gradient u x‖ ^ p / p + ‖W1p.gradient u x‖ ^ q / q)

/-- Definitional formula for `pqEnergy`. -/
theorem pqEnergy_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} (p q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1p volume Ω (ENNReal.ofReal p)) :
    pqEnergy p q u = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (‖W1p.gradient u x‖ ^ p / p + ‖W1p.gradient u x‖ ^ q / q) := by rfl

/-- For `0 < p` and `0 < q`, `pqEnergy p q u` is nonnegative for every `u ∈ W^{1,p}(Ω)`. -/
theorem pqEnergy_nonneg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p volume Ω (ENNReal.ofReal p)) : 0 ≤ pqEnergy p q u :=
  integral_nonneg fun x ↦ add_nonneg
    (div_nonneg (Real.rpow_nonneg (norm_nonneg (W1p.gradient u x)) _) hp.le)
    (div_nonneg (Real.rpow_nonneg (norm_nonneg (W1p.gradient u x)) _) hq.le)

@[simp]
theorem pqEnergy_zero {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal p)] :
    pqEnergy p q (0 : W1p volume Ω (ENNReal.ofReal p)) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [pqEnergy_def]
  have hgrad0 : W1p.gradient (0 : W1p volume Ω (ENNReal.ofReal p)) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  have hae : (fun x ↦ ‖W1p.gradient (0 : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ p / p +
        ‖W1p.gradient (0 : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ q / q) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 := by
    rw [hgrad0]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))] with x hx
    rw [hx, Pi.zero_apply, Pi.zero_apply, norm_zero, Real.zero_rpow hp0.ne',
      Real.zero_rpow hq0.ne', zero_div, zero_div, add_zero]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

private def lpMonoExponentCLM {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) : Lp E p μ →L[ℝ] Lp E q μ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ ((Lp.memLp F).mono_exponent hqp).toLp F
      map_add' := fun F G ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (F + G)).mono_exponent hqp).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp F).mono_exponent hqp).toLp F)
            (((Lp.memLp G).mono_exponent hqp).toLp G),
          ((Lp.memLp F).mono_exponent hqp).coeFn_toLp,
          ((Lp.memLp G).mono_exponent hqp).coeFn_toLp, Lp.coeFn_add F G] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c F ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • F)).mono_exponent hqp).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp F).mono_exponent hqp).toLp F),
          ((Lp.memLp F).mono_exponent hqp).coeFn_toLp, Lp.coeFn_smul c F] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    ((μ Set.univ ^ (1 / q.toReal - 1 / p.toReal)).toReal)
    fun F ↦ by
      have hq0 : 0 < q := zero_lt_one.trans_le (Fact.out : 1 ≤ q)
      have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
        rw [sub_nonneg]
        rcases eq_or_ne p ∞ with rfl | hp_top
        · simp only [ENNReal.toReal_top, div_zero]; positivity
        · exact one_div_le_one_div_of_le
            (ENNReal.toReal_pos hq0.ne' (ne_top_of_le_ne_top hp_top hqp))
            (ENNReal.toReal_mono hp_top hqp)
      have hfin_c : μ Set.univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ Set.univ)
      have he : eLpNorm (((Lp.memLp F).mono_exponent hqp).toLp F) q μ ≤
          eLpNorm F p μ * μ Set.univ ^ (1 / q.toReal - 1 / p.toReal) := by
        rw [eLpNorm_congr_ae (((Lp.memLp F).mono_exponent hqp).coeFn_toLp)]
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqp hq0
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top F).ne hfin_c) he
      rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using hreal

private theorem coeFn_lpMonoExponentCLM {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) (F : Lp E p μ) :
    lpMonoExponentCLM hqp F =ᵐ[μ] F :=
  ((Lp.memLp F).mono_exponent hqp).coeFn_toLp

end EnergyAndHelpers

section SpacesAndEmbeddings

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Mixed-Dirichlet Sobolev subspace `V = {u ∈ W^{1,p}(Ω) | γ_{Γ₁} u = 0}` on `Ω ⊆ ℝ^N`. -/
def mixedSpaceV (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    Submodule ℝ (W1p volume Ω (ENNReal.ofReal p)) :=
  MeasureTheory.mixedDirichletSubmoduleLp hd hΩ ENNReal.ofReal_ne_top Γ₁

/-- Definitional identification of `mixedSpaceV` with `MeasureTheory.mixedDirichletSubmoduleLp`. -/
theorem mixedSpaceV_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    mixedSpaceV hd hΩ p Γ₁ =
      MeasureTheory.mixedDirichletSubmoduleLp hd hΩ ENNReal.ofReal_ne_top Γ₁ := by rfl

@[simp, grind =]
theorem mem_mixedSpaceV_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (u : W1p volume Ω (ENNReal.ofReal p)) :
    u ∈ mixedSpaceV hd hΩ p Γ₁ ↔
      MeasureTheory.partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ u = 0 := by
  rw [mixedSpaceV_def, MeasureTheory.mem_mixedDirichletSubmoduleLp_iff]

/-- `mixedSpaceV` is norm-closed in `W^{1,p}(Ω)`. -/
theorem isClosed_mixedSpaceV (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    IsClosed (mixedSpaceV hd hΩ p Γ₁ : Set (W1p volume Ω (ENNReal.ofReal p))) :=
  MeasureTheory.isClosed_mixedDirichletSubmoduleLp hd hΩ ENNReal.ofReal_ne_top Γ₁

/-- `mixedSpaceV` is a complete real Banach space. -/
theorem completeSpace_mixedSpaceV (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) : CompleteSpace (mixedSpaceV hd hΩ p Γ₁) :=
  (isClosed_mixedSpaceV hd hΩ p Γ₁).completeSpace_coe

/-- For `1 < p`, `mixedSpaceV` is a uniformly convex Banach space. -/
theorem uniformConvexSpace_mixedSpaceV {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) : UniformConvexSpace (mixedSpaceV hd hΩ p Γ₁) := by
  have : UniformConvexSpace (W1p volume Ω (ENNReal.ofReal p)) :=
    TauCeti.W1p.uniformConvexSpace (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  exact Submodule.uniformConvexSpace _

/-- For `1 < p`, `mixedSpaceV` is reflexive (`NormedSpace.inclusionInDoubleDual` is surjective). -/
theorem surjective_inclusionInDoubleDual_mixedSpaceV {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (mixedSpaceV hd hΩ p Γ₁)) := by
  have := completeSpace_mixedSpaceV hd hΩ p Γ₁
  have := uniformConvexSpace_mixedSpaceV hd hΩ hp Γ₁
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- `mixedSpaceV` has a second-countable topology (hence is separable). -/
theorem secondCountableTopology_mixedSpaceV (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) : SecondCountableTopology (mixedSpaceV hd hΩ p Γ₁) := by
  have : SecondCountableTopology (W1p volume Ω (ENNReal.ofReal p)) :=
    TauCeti.W1p.secondCountableTopology ENNReal.ofReal_ne_top
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Continuous linear `L^p(Ω)` value embedding on `mixedSpaceV`. -/
def valueOnVL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    mixedSpaceV hd hΩ p Γ₁ →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (W1p.valueL (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p)).comp
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Definitional composition formula for `valueOnVL`. -/
theorem valueOnVL_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    valueOnVL hd hΩ p Γ₁ = (W1p.valueL (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p)).comp
      (mixedSpaceV hd hΩ p Γ₁).subtypeL := by rfl

/-- Evaluation of `valueOnVL` as `W1p.value`. -/
theorem valueOnVL_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (v : mixedSpaceV hd hΩ p Γ₁) :
    valueOnVL hd hΩ p Γ₁ v = W1p.value (v : W1p volume Ω (ENNReal.ofReal p)) := by
  rw [valueOnVL_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, W1p.valueL_apply]

/-- Compactness of `valueOnVL : mixedSpaceV →L[ℝ] L^p(Ω)` by Rellich–Kondrachov. -/
theorem isCompactOperator_valueOnVL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) : IsCompactOperator (valueOnVL hd hΩ p Γ₁) :=
  (MeasureTheory.isCompactOperator_w1pValueL_euclid hd hΩ).comp_clm
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Continuous linear weak-gradient operator `∇ : mixedSpaceV →L[ℝ] L^p(Ω; ℝ^N)`. -/
def gradientOnVL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    mixedSpaceV hd hΩ p Γ₁ →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (W1p.gradientL (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p)).comp
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Definitional composition formula for `gradientOnVL`. -/
theorem gradientOnVL_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    gradientOnVL hd hΩ p Γ₁ =
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p)).comp
        (mixedSpaceV hd hΩ p Γ₁).subtypeL := by rfl

/-- Evaluation of `gradientOnVL` as `W1p.gradient`. -/
theorem gradientOnVL_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (v : mixedSpaceV hd hΩ p Γ₁) :
    gradientOnVL hd hΩ p Γ₁ v = W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) := by
  rw [gradientOnVL_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    W1p.gradientL_apply]

/-- Continuous linear partial boundary trace `γ_Γ : mixedSpaceV →L[ℝ] L^p(Γ, σ_∂ ⌞ Γ)`. -/
def traceOnVL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin N))) :
    mixedSpaceV hd hΩ p Γ₁ →L[ℝ] Lp ℝ (ENNReal.ofReal p)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ) :=
  (MeasureTheory.partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ).comp
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Definitional composition formula for `traceOnVL`. -/
theorem traceOnVL_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin N))) :
    traceOnVL hd hΩ p Γ₁ Γ =
      (MeasureTheory.partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ).comp
        (mixedSpaceV hd hΩ p Γ₁).subtypeL := by rfl

/-- Evaluation of `traceOnVL` via `MeasureTheory.partialBoundaryTraceLp`. -/
theorem traceOnVL_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin N))) (v : mixedSpaceV hd hΩ p Γ₁) :
    traceOnVL hd hΩ p Γ₁ Γ v = MeasureTheory.partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ
      (v : W1p volume Ω (ENNReal.ofReal p)) := by
  rw [traceOnVL_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- For `1 < p`, the partial boundary trace `traceOnVL` onto `Γ` is a compact linear operator. -/
theorem isCompactOperator_traceOnVL {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin N))) : IsCompactOperator (traceOnVL hd hΩ p Γ₁ Γ) :=
  (MeasureTheory.isCompactOperator_partialBoundaryTraceLp hd hΩ
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top Γ).comp_clm
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Subcritical compact Sobolev embedding `mixedSpaceV →L[ℝ] L^θ(Ω)` for `1 < p`, `1 < θ`, and
`ENNReal.ofReal θ < sobolevCriticalExp N p`. -/
def sobolevEmbedThetaL {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) :
    mixedSpaceV hd hΩ p Γ₁ →L[ℝ]
      Lp ℝ (ENNReal.ofReal θ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (MeasureTheory.exists_isCompactOperator_lp_euclid hd hΩ ENNReal.ofReal_ne_top
    ((ofReal_lt_sobolevCriticalExp_iff hd hp hθ1).mp hθ_sub)).choose.comp
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Almost-everywhere agreement of `sobolevEmbedThetaL` with `W1p.value` on `Ω`. -/
theorem sobolevEmbedThetaL_ae_eq {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (v : mixedSpaceV hd hΩ p Γ₁) :
    sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub v =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.value (v : W1p volume Ω (ENNReal.ofReal p)) :=
  (MeasureTheory.exists_isCompactOperator_lp_euclid hd hΩ ENNReal.ofReal_ne_top
    ((ofReal_lt_sobolevCriticalExp_iff hd hp hθ1).mp hθ_sub)).choose_spec.2
    (v : W1p volume Ω (ENNReal.ofReal p))

/-- Compactness of the subcritical Sobolev embedding `sobolevEmbedThetaL`. -/
theorem isCompactOperator_sobolevEmbedThetaL {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) :
    IsCompactOperator (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub) :=
  ((MeasureTheory.exists_isCompactOperator_lp_euclid hd hΩ ENNReal.ofReal_ne_top
    ((ofReal_lt_sobolevCriticalExp_iff hd hp hθ1).mp hθ_sub)).choose_spec.1).comp_clm
    (mixedSpaceV hd hΩ p Γ₁).subtypeL

/-- Continuous linear `L^q` gradient embedding `mixedSpaceV →L[ℝ] L^q(Ω; ℝ^N)` (`q ≤ p`). -/
def gradientLqOnVL {p q : ℝ} (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    mixedSpaceV hd hΩ p Γ₁ →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  have := isFiniteMeasure_volumeRestrict hΩ
  (lpMonoExponentCLM (ENNReal.ofReal_le_ofReal hqp)).comp (gradientOnVL hd hΩ p Γ₁)

/-- Almost-everywhere agreement of `gradientLqOnVL` with `W1p.gradient` on `Ω`. -/
theorem gradientLqOnVL_ae_eq {p q : ℝ} (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (v : mixedSpaceV hd hΩ p Γ₁) :
    gradientLqOnVL hd hΩ hqp Γ₁ v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) := by
  have := isFiniteMeasure_volumeRestrict hΩ
  filter_upwards [coeFn_lpMonoExponentCLM (ENNReal.ofReal_le_ofReal hqp)
    (gradientOnVL hd hΩ p Γ₁ v)] with x hx
  exact hx.trans (by rw [gradientOnVL_apply])

/-- Inhomogeneous Dirichlet constraint subset `K = {u ∈ V | γ_{Γ₃} u = b a.e. on Γ₃}`. -/
def dirichletSetK (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (b : ℝ) : Set (mixedSpaceV hd hΩ p Γ₁) :=
  {u | traceOnVL hd hΩ p Γ₁ Γ₃ u =ᵐ[
    (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] fun _ ↦ b}

/-- Definitional formula for `dirichletSetK`. -/
theorem dirichletSetK_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (b : ℝ) :
    dirichletSetK hd hΩ p Γ₁ Γ₃ b = {u | traceOnVL hd hΩ p Γ₁ Γ₃ u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] fun _ ↦ b} := by
  rfl

@[simp, grind =]
theorem mem_dirichletSetK_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (b : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ↔ traceOnVL hd hΩ p Γ₁ Γ₃ u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] fun _ ↦ b := by
  rfl

private lemma exists_constLp_dirichletSetK (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (b : ℝ) :
    ∃ bLp : Lp ℝ (ENNReal.ofReal p)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃),
      (∀ u : mixedSpaceV hd hΩ p Γ₁,
        u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ↔ traceOnVL hd hΩ p Γ₁ Γ₃ u = bLp) ∧
      dirichletSetK hd hΩ p Γ₁ Γ₃ b = (traceOnVL hd hΩ p Γ₁ Γ₃) ⁻¹' {bLp} := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  let hm : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ b) (ENNReal.ofReal p)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) := memLp_const b
  have hmem (u : mixedSpaceV hd hΩ p Γ₁) :
      u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ↔ traceOnVL hd hΩ p Γ₁ Γ₃ u = hm.toLp (fun _ ↦ b) := by
    rw [mem_dirichletSetK_iff, Lp.ext_iff]
    exact ⟨fun h ↦ h.trans hm.coeFn_toLp.symm, fun h ↦ h.trans hm.coeFn_toLp⟩
  exact ⟨hm.toLp (fun _ ↦ b), hmem, Set.ext fun u ↦ (hmem u).trans mem_singleton_iff.symm⟩

/-- `dirichletSetK` is convex in `mixedSpaceV`. -/
theorem convex_dirichletSetK (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (b : ℝ) :
    Convex ℝ (dirichletSetK hd hΩ p Γ₁ Γ₃ b) := by
  obtain ⟨bLp, -, hpre⟩ := exists_constLp_dirichletSetK hd hΩ p Γ₁ Γ₃ b
  rw [hpre]; exact (convex_singleton bLp).linear_preimage (traceOnVL hd hΩ p Γ₁ Γ₃).toLinearMap

/-- `dirichletSetK` is norm-closed in `mixedSpaceV`. -/
theorem isClosed_dirichletSetK (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (b : ℝ) :
    IsClosed (dirichletSetK hd hΩ p Γ₁ Γ₃ b) := by
  obtain ⟨bLp, -, hpre⟩ := exists_constLp_dirichletSetK hd hΩ p Γ₁ Γ₃ b
  rw [hpre]; exact isClosed_singleton.preimage (traceOnVL hd hΩ p Γ₁ Γ₃).continuous

/-- When `closure Γ₁` and `closure Γ₃` are disjoint, `dirichletSetK` is nonempty for any `b : ℝ`. -/
theorem nonempty_dirichletSetK_of_disjoint_closure (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}
    (hdisj : Disjoint (closure Γ₁) (closure Γ₃)) (b : ℝ) :
    (dirichletSetK hd hΩ p Γ₁ Γ₃ b).Nonempty := by
  obtain ⟨u₀, hu₁, hu₃⟩ := MeasureTheory.exists_w1p_boundary_const_of_disjoint_closure hd hΩ
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hdisj b
  refine ⟨⟨u₀, (mem_mixedSpaceV_iff hd hΩ p Γ₁ u₀).mpr
    ((mem_mixedDirichletSubmoduleLp_iff hd hΩ ENNReal.ofReal_ne_top Γ₁ u₀).mp hu₁)⟩, ?_⟩
  rw [mem_dirichletSetK_iff, traceOnVL_apply]; exact hu₃

/-- Homogeneous Dirichlet test subspace `K₀ = ker (traceOnVL hd hΩ p Γ₁ Γ₃)` of `mixedSpaceV`. -/
def dirichletSubmoduleK0 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) : Submodule ℝ (mixedSpaceV hd hΩ p Γ₁) :=
  (traceOnVL hd hΩ p Γ₁ Γ₃).ker

/-- Definitional formula for `dirichletSubmoduleK0`. -/
theorem dirichletSubmoduleK0_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ = (traceOnVL hd hΩ p Γ₁ Γ₃).ker := by rfl

@[simp, grind =]
theorem mem_dirichletSubmoduleK0_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (u : mixedSpaceV hd hΩ p Γ₁) :
    u ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ ↔ traceOnVL hd hΩ p Γ₁ Γ₃ u = 0 := by rfl

/-- `dirichletSubmoduleK0` is norm-closed in `mixedSpaceV`. -/
theorem isClosed_dirichletSubmoduleK0 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    IsClosed (dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ : Set (mixedSpaceV hd hΩ p Γ₁)) :=
  (traceOnVL hd hΩ p Γ₁ Γ₃).isClosed_ker

/-- `dirichletSubmoduleK0` is a complete real Banach space. -/
theorem completeSpace_dirichletSubmoduleK0 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    CompleteSpace (dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃) := by
  have := completeSpace_mixedSpaceV hd hΩ p Γ₁
  exact (isClosed_dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃).completeSpace_coe

/-- For `1 < p`, `dirichletSubmoduleK0` is uniformly convex. -/
theorem uniformConvexSpace_dirichletSubmoduleK0 {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    UniformConvexSpace (dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃) := by
  have := uniformConvexSpace_mixedSpaceV hd hΩ hp Γ₁; exact Submodule.uniformConvexSpace _

/-- For `1 < p`, `dirichletSubmoduleK0` is reflexive (`inclusionInDoubleDual` is surjective). -/
theorem surjective_inclusionInDoubleDual_dirichletSubmoduleK0 {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃)) := by
  have := completeSpace_dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃
  have := uniformConvexSpace_dirichletSubmoduleK0 hd hΩ hp Γ₁ Γ₃
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- `dirichletSubmoduleK0` has a second-countable topology. -/
theorem secondCountableTopology_dirichletSubmoduleK0 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) :
    SecondCountableTopology (dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃) := by
  have := secondCountableTopology_mixedSpaceV hd hΩ p Γ₁
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

end SpacesAndEmbeddings

section GradNormAndAffineK

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))} {p : ℝ}

section
variable {hd : 0 < N} {hp_fact : Fact (1 ≤ ENNReal.ofReal p)}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin N))}

/-- Homogeneous `L^p` gradient seminorm `‖v‖_V = ‖∇v‖_{L^p(Ω; ℝ^N)}` on `mixedSpaceV`. -/
def gradNormV (v : @mixedSpaceV N hd Ω hΩ p hp_fact Γ₁) : ℝ :=
  have := hp_fact; ‖W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p))‖

/-- Definitional formula for `gradNormV`. -/
theorem gradNormV_def (v : @mixedSpaceV N hd Ω hΩ p hp_fact Γ₁) :
    gradNormV v = ‖@W1p.gradient _ _ _ _ _ _ _ hp_fact _ _
      (v : W1p volume Ω (ENNReal.ofReal p))‖ := by rfl

/-- Identification `gradNormV v = ‖gradientOnVL hd hΩ p Γ₁ v‖`. -/
theorem gradNormV_eq_norm_gradientOnVL (v : @mixedSpaceV N hd Ω hΩ p hp_fact Γ₁) :
    gradNormV v = ‖@gradientOnVL N hd Ω hΩ p hp_fact Γ₁ v‖ := by
  have := hp_fact; rw [gradNormV_def, gradientOnVL_apply]

/-- `gradNormV v` is nonnegative. -/
theorem gradNormV_nonneg (v : @mixedSpaceV N hd Ω hΩ p hp_fact Γ₁) : 0 ≤ gradNormV v :=
  norm_nonneg _

/-- For `1 ≤ p`, `gradNormV v ^ p = ∫ x in Ω, ‖∇v(x)‖ ^ p`. -/
theorem gradNormV_rpow_eq_integral (hp : 1 ≤ p) (v : @mixedSpaceV N hd Ω hΩ p hp_fact Γ₁) :
    gradNormV v ^ p = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ‖@W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ (v : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ p := by
  have := hp_fact; have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have h := MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp_ne ENNReal.ofReal_ne_top
    (W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)))
  rw [ENNReal.toReal_ofReal hp0.le] at h; exact h.symm
end

section
variable (hd : 0 < N) [Fact (1 ≤ ENNReal.ofReal p)] {Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}

@[simp]
theorem gradNormV_zero : gradNormV (0 : mixedSpaceV hd hΩ p Γ₁) = 0 := by
  rw [gradNormV_def, Submodule.coe_zero, ← W1p.gradientL_apply, map_zero, norm_zero]

/-- `gradNormV v` is bounded above by the ambient `W^{1,p}(Ω)` norm `‖v‖`. -/
theorem gradNormV_le_norm (v : mixedSpaceV hd hΩ p Γ₁) : gradNormV v ≤ ‖v‖ :=
  (W1p.norm_gradient_le (v : W1p volume Ω (ENNReal.ofReal p))).trans_eq (Submodule.norm_coe v)

/-- The difference of any two elements in `dirichletSetK` belongs to `dirichletSubmoduleK0`. -/
theorem sub_mem_dirichletSubmoduleK0_of_mem_dirichletSetK {b : ℝ}
    {u w : mixedSpaceV hd hΩ p Γ₁}
    (hu : u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) (hw : w ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) :
    u - w ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ := by
  obtain ⟨bLp, hmem, -⟩ := exists_constLp_dirichletSetK hd hΩ p Γ₁ Γ₃ b
  exact ((traceOnVL hd hΩ p Γ₁ Γ₃).map_sub u w).trans
    ((congrArg₂ (· - ·) ((hmem u).mp hu) ((hmem w).mp hw)).trans (sub_self bLp))

/-- Affine translation characterization: for `u₀ ∈ dirichletSetK`, `w + u₀ ∈ dirichletSetK` iff
`w ∈ dirichletSubmoduleK0`. -/
theorem add_mem_dirichletSetK_iff {b : ℝ} {u₀ w : mixedSpaceV hd hΩ p Γ₁}
    (hu₀ : u₀ ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) :
    w + u₀ ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ↔ w ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ := by
  obtain ⟨bLp, hmem, -⟩ := exists_constLp_dirichletSetK hd hΩ p Γ₁ Γ₃ b
  have hadd : traceOnVL hd hΩ p Γ₁ Γ₃ (w + u₀) = traceOnVL hd hΩ p Γ₁ Γ₃ w + bLp :=
    ((traceOnVL hd hΩ p Γ₁ Γ₃).map_add w u₀).trans (congrArg _ ((hmem u₀).mp hu₀))
  refine (hmem (w + u₀)).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact add_right_cancel ((hadd.symm.trans h).trans (zero_add bLp).symm)
  · exact hadd.trans ((congrArg (· + bLp) h).trans (zero_add bLp))

/-- Equivalent difference form of the affine translation characterization of `dirichletSetK`. -/
theorem sub_mem_dirichletSubmoduleK0_iff {b : ℝ} {u u₀ : mixedSpaceV hd hΩ p Γ₁}
    (hu₀ : u₀ ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) :
    u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ↔ u - u₀ ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ := by
  obtain ⟨bLp, hmem, -⟩ := exists_constLp_dirichletSetK hd hΩ p Γ₁ Γ₃ b
  have hsub : traceOnVL hd hΩ p Γ₁ Γ₃ (u - u₀) = traceOnVL hd hΩ p Γ₁ Γ₃ u - bLp :=
    ((traceOnVL hd hΩ p Γ₁ Γ₃).map_sub u u₀).trans (congrArg _ ((hmem u₀).mp hu₀))
  refine (hmem u).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hsub.trans ((congrArg (· - bLp) h).trans (sub_self bLp))
  · exact sub_eq_zero.mp (hsub.symm.trans h)
end

private lemma norm_gradientLqOnVL_rpow_eq_integral {hd : 0 < N} {p q : ℝ} (hq : 1 ≤ q)
    (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))} (v : mixedSpaceV hd hΩ p Γ₁) :
    Integrable (fun x ↦ ‖W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      ‖gradientLqOnVL hd hΩ hqp Γ₁ v‖ ^ q =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hq_ne : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hae : (fun x ↦ ‖gradientLqOnVL hd hΩ hqp Γ₁ v x‖ ^ q) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ ‖W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ q := by
    filter_upwards [gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ v] with x hx; rw [hx]
  have h1 := (Lp.memLp (gradientLqOnVL hd hΩ hqp Γ₁ v)).integrable_norm_rpow
    hq_ne ENNReal.ofReal_ne_top; rw [ENNReal.toReal_ofReal hq0.le] at h1
  have h2 := MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hq_ne ENNReal.ofReal_ne_top
    (gradientLqOnVL hd hΩ hqp Γ₁ v)
  rw [ENNReal.toReal_ofReal hq0.le, integral_congr_ae hae] at h2
  exact ⟨h1.congr hae, h2.symm⟩

end GradNormAndAffineK

/-- Mixed-Dirichlet `p`-Poincaré inequality on `mixedSpaceV`: if `Ω` is preconnected and
`0 < euclideanSurfaceMeasure Ω Γ₁`, there exists `C > 0` such that `C * ‖v‖ ≤ gradNormV v` for all
`v : mixedSpaceV hd hΩ p Γ₁`. -/
theorem exists_poincare_mixedSpaceV {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] {Γ₁ : Set (EuclideanSpace ℝ (Fin N))}
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : mixedSpaceV hd hΩ p Γ₁, C * ‖v‖ ≤ gradNormV v := by
  obtain ⟨C, hCpos, hC⟩ := MeasureTheory.exists_poincare_mixedDirichletSubmoduleLp hd hΩ hconn
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hΓ₁
  refine ⟨C, hCpos, fun v ↦ ?_⟩
  rw [gradNormV_def, ← Submodule.norm_coe]
  exact hC v.1 ((MeasureTheory.mem_mixedDirichletSubmoduleLp_iff hd hΩ ENNReal.ofReal_ne_top Γ₁
    v.1).mpr ((mem_mixedSpaceV_iff hd hΩ p Γ₁ v.1).mp v.2))

/-- Norm-power decomposition of `pqEnergy` on `mixedSpaceV` for `1 ≤ q ≤ p`. -/
theorem pqEnergy_coe_eq {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (v : mixedSpaceV hd hΩ p Γ₁) :
    pqEnergy p q (v : W1p volume Ω (ENNReal.ofReal p)) =
      gradNormV v ^ p / p + ‖gradientLqOnVL hd hΩ hqp Γ₁ v‖ ^ q / q := by
  have hp : 1 ≤ p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hint_p : Integrable (fun x ↦ ‖W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp (W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)))).integrable_norm_rpow
        (by simp [hp0]) ENNReal.ofReal_ne_top
  obtain ⟨hint_q, hnorm_q⟩ := norm_gradientLqOnVL_rpow_eq_integral hq hqp v
  exact (integral_add (hint_p.div_const p) (hint_q.div_const q)).trans (congrArg₂ (· + ·)
    ((integral_div p _).trans (congrArg (· / p) (gradNormV_rpow_eq_integral hp v).symm))
    ((integral_div q _).trans (congrArg (· / q) hnorm_q.symm)))

/-! ### 3. Weak Solutions, Variational Operators `A, B, L, f`, Equivalences, and `H(0)` -/

section DualPairingPullbacks

private lemma abs_integral_mul_le_norm {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {r : ℝ} (hr : 1 < r)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) (z : Lp ℝ (ENNReal.ofReal r) ν) :
    |∫ x, w x * z x ∂ν| ≤ ‖w‖ * ‖z‖ := by
  have := (Real.HolderConjugate.conjExponent hr).ennrealOfReal.symm
  have henorm := TauCeti.enorm_integral_mul_le (𝕜 := ℝ) (μ := ν)
    (p := ENNReal.ofReal (Real.conjExponent r)) (q := ENNReal.ofReal r) (u := w) (v := z)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top w).ne (Lp.eLpNorm_lt_top z).ne) henorm
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

private lemma abs_integral_inner_le_norm {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 1 < r)
    (F : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) (G : Lp E (ENNReal.ofReal r) ν) :
    |∫ x, ⟪F x, G x⟫_ℝ ∂ν| ≤ ‖F‖ * ‖G‖ := by
  have := (Real.HolderConjugate.conjExponent hr).ennrealOfReal.symm
  have henorm := TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (μ := ν)
    (p := ENNReal.ofReal (Real.conjExponent r)) (q := ENNReal.ofReal r) (u := F) (v := G)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top F).ne (Lp.eLpNorm_lt_top G).ne) henorm
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

private lemma integrable_inner_conjugate {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 1 < r)
    (F : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) (G : Lp E (ENNReal.ofReal r) ν) :
    Integrable (fun x ↦ ⟪F x, G x⟫_ℝ) ν := by
  have := (Real.HolderConjugate.conjExponent hr).ennrealOfReal.symm
  exact ((Lp.memLp F).norm.integrable_mul (Lp.memLp G).norm).mono'
    ((Lp.aestronglyMeasurable F).inner (Lp.aestronglyMeasurable G))
    (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _)

private lemma integrable_mul_conjugate {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {r : ℝ} (hr : 1 < r)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) (z : Lp ℝ (ENNReal.ofReal r) ν) :
    Integrable (fun x ↦ w x * z x) ν := by
  have := (Real.HolderConjugate.conjExponent hr).ennrealOfReal.symm
  exact (Lp.memLp w).integrable_mul (Lp.memLp z)

private def lpPairingPullbackSingle {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) : StrongDual ℝ Y :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∫ x, w x * T y x ∂ν
      map_add' := fun y₁ y₂ ↦ by
        rw [← integral_add (integrable_mul_conjugate hr w (T y₁))
          (integrable_mul_conjugate hr w (T y₂)), T.map_add]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add (T y₁) (T y₂)] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul, T.map_smul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c (T y)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    (‖w‖ * ‖T‖) fun y ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_assoc]
      exact (abs_integral_mul_le_norm hr w (T y)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg w))

private lemma norm_lpPairingPullbackSingle_le {Y α : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) :
    ‖lpPairingPullbackSingle hr T w‖ ≤ ‖w‖ * ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg w) (norm_nonneg T)) fun y ↦ by
    change ‖∫ x, w x * T y x ∂ν‖ ≤ ‖w‖ * ‖T‖ * ‖y‖
    rw [Real.norm_eq_abs, mul_assoc]
    exact (abs_integral_mul_le_norm hr w (T y)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg w))

/-- Pullback of the scalar Hölder `L^{r'}`–`L^r` integral pairing along a continuous linear map
`T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν`, producing a continuous linear map into `StrongDual ℝ Y`. -/
def lpPairingPullbackL {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν) :
    Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν →L[ℝ] StrongDual ℝ Y :=
  LinearMap.mkContinuous
    { toFun := lpPairingPullbackSingle hr T
      map_add' := fun w₁ w₂ ↦ by
        ext y; change (∫ x, (w₁ + w₂) x * T y x ∂ν) = (∫ x, w₁ x * T y x ∂ν) + ∫ x, w₂ x * T y x ∂ν
        rw [← integral_add (integrable_mul_conjugate hr w₁ (T y))
          (integrable_mul_conjugate hr w₂ (T y))]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add w₁ w₂] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c w ↦ by
        ext y; change (∫ x, (c • w) x * T y x ∂ν) = c * ∫ x, w x * T y x ∂ν
        rw [← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c w] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ‖T‖ fun w ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm]; exact norm_lpPairingPullbackSingle_le hr T w

/-- Integral evaluation of `lpPairingPullbackL`. -/
theorem lpPairingPullbackL_apply {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) (y : Y) :
    lpPairingPullbackL hr T w y = ∫ x, w x * T y x ∂ν := by rfl

/-- Dual operator-norm bound `‖lpPairingPullbackL hr T w‖ ≤ ‖w‖ * ‖T‖`. -/
theorem norm_lpPairingPullbackL_le {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) :
    ‖lpPairingPullbackL hr T w‖ ≤ ‖w‖ * ‖T‖ := norm_lpPairingPullbackSingle_le hr T w

private def lpInnerPairingPullbackSingle {Y α E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν)
    (F : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) : StrongDual ℝ Y :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∫ x, ⟪F x, T y x⟫_ℝ ∂ν
      map_add' := fun y₁ y₂ ↦ by
        rw [← integral_add (integrable_inner_conjugate hr F (T y₁))
          (integrable_inner_conjugate hr F (T y₂)), map_add]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add (T y₁) (T y₂)] with x hx
        rw [hx, Pi.add_apply, inner_add_right]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul, map_smul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c (T y)] with x hx
        rw [hx, Pi.smul_apply, inner_smul_right] }
    (‖F‖ * ‖T‖) fun y ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_assoc]
      exact (abs_integral_inner_le_norm hr F (T y)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg F))

private lemma norm_lpInnerPairingPullbackSingle_le {Y α E : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν)
    (F : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) :
    ‖lpInnerPairingPullbackSingle hr T F‖ ≤ ‖F‖ * ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg F) (norm_nonneg T)) fun y ↦ by
    change ‖∫ x, ⟪F x, T y x⟫_ℝ ∂ν‖ ≤ ‖F‖ * ‖T‖ * ‖y‖
    rw [Real.norm_eq_abs, mul_assoc]
    exact (abs_integral_inner_le_norm hr F (T y)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg F))

/-- Pullback of the Hilbert-space Hölder `L^{r'}`–`L^r` inner-product pairing along a continuous
linear map `T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν`. -/
def lpInnerPairingPullbackL {Y α E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν) :
    Lp E (ENNReal.ofReal (Real.conjExponent r)) ν →L[ℝ] StrongDual ℝ Y :=
  LinearMap.mkContinuous
    { toFun := lpInnerPairingPullbackSingle hr T
      map_add' := fun F₁ F₂ ↦ by
        ext y; change (∫ x, ⟪(F₁ + F₂) x, T y x⟫_ℝ ∂ν) =
          (∫ x, ⟪F₁ x, T y x⟫_ℝ ∂ν) + ∫ x, ⟪F₂ x, T y x⟫_ℝ ∂ν
        rw [← integral_add (integrable_inner_conjugate hr F₁ (T y))
          (integrable_inner_conjugate hr F₂ (T y))]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add F₁ F₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left]
      map_smul' := fun c F ↦ by
        ext y; change (∫ x, ⟪(c • F) x, T y x⟫_ℝ ∂ν) = c * ∫ x, ⟪F x, T y x⟫_ℝ ∂ν
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c F] with x hx
        rw [hx, Pi.smul_apply, inner_smul_left, conj_trivial] }
    ‖T‖ fun F ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
      exact norm_lpInnerPairingPullbackSingle_le hr T F

/-- Integral evaluation of `lpInnerPairingPullbackL`. -/
theorem lpInnerPairingPullbackL_apply {Y α E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν)
    (F : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) (y : Y) :
    lpInnerPairingPullbackL hr T F y = ∫ x, ⟪F x, T y x⟫_ℝ ∂ν := by rfl

/-- Dual operator-norm bound `‖lpInnerPairingPullbackL hr T F‖ ≤ ‖F‖ * ‖T‖`. -/
theorem norm_lpInnerPairingPullbackL_le {Y α E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν)
    (F : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) :
    ‖lpInnerPairingPullbackL hr T F‖ ≤ ‖F‖ * ‖T‖ := norm_lpInnerPairingPullbackSingle_le hr T F

end DualPairingPullbacks

section WeakSolutionsAndOperators

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Vanishing of `partialBoundaryTraceLp` on a union `Γ₁ ∪ Γ₃` is equivalent to vanishing on both
`Γ₁` and `Γ₃`. -/
theorem partialBoundaryTraceLp_union_eq_zero_iff {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (v : W1p volume Ω (ENNReal.ofReal p)) :
    partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top (Γ₁ ∪ Γ₃) v = 0 ↔
      partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ v = 0 ∧
        partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ v = 0 := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let T := frontierTraceEuclidLp hd hΩ (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hpart (S : Set (EuclideanSpace ℝ (Fin N))) :
      partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top S v = 0 ↔
        (T v : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[σ.restrict S] 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact ⟨fun h ↦ (partialBoundaryTraceLp_ae_eq hd hΩ ENNReal.ofReal_ne_top S v).symm.trans h,
      fun h ↦ (partialBoundaryTraceLp_ae_eq hd hΩ ENNReal.ofReal_ne_top S v).trans h⟩
  rw [hpart (Γ₁ ∪ Γ₃), hpart Γ₁, hpart Γ₃, EventuallyEq, EventuallyEq, EventuallyEq,
    ae_restrict_union_eq]; rfl

/-- Weak solution predicate for the inhomogeneous mixed Dirichlet–Neumann `(p, q)`-Laplace boundary
value problem (`u = 0` on `Γ₁`, `u = b` on `Γ₃`, `-∂_{(p, q)} u / ∂ν = r` on `Γ₂`). -/
def IsWeakSolutionProblem1 (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ_param β θ b : ℝ) (g r : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : W1p volume Ω (ENNReal.ofReal p)) : Prop :=
  partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ u = 0 ∧
    (partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] fun _ ↦ b) ∧
    ∀ v : W1p volume Ω (ENNReal.ofReal p),
      partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ v = 0 →
      partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ v = 0 →
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient u x) +
            μ_param • pLaplaceVec q (W1p.gradient u x), W1p.gradient v x⟫_ℝ) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          β * (|W1p.value u x| ^ (θ - 2) * W1p.value u x) * W1p.value v x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * W1p.value v x) -
          (∫ x, r x * partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₂ v x
            ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)

/-- Definitional expansion of `IsWeakSolutionProblem1`. -/
theorem isWeakSolutionProblem1_def (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ_param β θ b : ℝ) (g r : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : W1p volume Ω (ENNReal.ofReal p)) :
    IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r u =
      (partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ u = 0 ∧
        (partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ u =ᵐ[
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃]
          fun _ ↦ b) ∧
        ∀ v : W1p volume Ω (ENNReal.ofReal p),
          partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ v = 0 →
          partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ v = 0 →
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ⟪pLaplaceVec p (W1p.gradient u x) +
                μ_param • pLaplaceVec q (W1p.gradient u x), W1p.gradient v x⟫_ℝ) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              β * (|W1p.value u x| ^ (θ - 2) * W1p.value u x) * W1p.value v x) =
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * W1p.value v x) -
              (∫ x, r x * partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₂ v x
                ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) := by
  rfl

/-- Weak solution predicate for the nonlinear Robin–Dirichlet–Neumann `(p, q)`-Laplace boundary
value problem (`u = 0` on `Γ₁`, `-∂_{(p, q)} u / ∂ν = r` on `Γ₂`,
`-∂_{(p, q)} u / ∂ν = α l(x, u)` on `Γ₃`). -/
def IsWeakSolutionProblem2 (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (μ_param β θ α : ℝ)
    (l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (g r : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : W1p volume Ω (ENNReal.ofReal p)) : Prop :=
  partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ u = 0 ∧
    ∀ v : W1p volume Ω (ENNReal.ofReal p),
      partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ v = 0 →
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient u x) +
            μ_param • pLaplaceVec q (W1p.gradient u x), W1p.gradient v x⟫_ℝ) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          β * (|W1p.value u x| ^ (θ - 2) * W1p.value u x) * W1p.value v x) +
        α * (∫ x, l x (partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ u x) *
            partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ v x
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * W1p.value v x) -
          (∫ x, r x * partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₂ v x
            ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)

/-- Definitional expansion of `IsWeakSolutionProblem2`. -/
theorem isWeakSolutionProblem2_def (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (μ_param β θ α : ℝ)
    (l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (g r : EuclideanSpace ℝ (Fin N) → ℝ)
    (u : W1p volume Ω (ENNReal.ofReal p)) :
    IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r u =
      (partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ u = 0 ∧
        ∀ v : W1p volume Ω (ENNReal.ofReal p),
          partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁ v = 0 →
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ⟪pLaplaceVec p (W1p.gradient u x) +
                μ_param • pLaplaceVec q (W1p.gradient u x), W1p.gradient v x⟫_ℝ) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              β * (|W1p.value u x| ^ (θ - 2) * W1p.value u x) * W1p.value v x) +
            α * (∫ x, l x (partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ u x) *
                partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₃ v x
              ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) =
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * W1p.value v x) -
              (∫ x, r x * partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₂ v x
                ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) := by
  rfl

/-- Nonlinear `(p, q)`-Laplacian operator `A : V → V*` for `1 < q ≤ p` and `μ_param : ℝ`. -/
def pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) :=
  have := fact_one_le_ofReal hq.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hq).symm.lt.le
  lpInnerPairingPullbackL hp (gradientOnVL hd hΩ p Γ₁)
      (pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u)) +
    μ_param • lpInnerPairingPullbackL hq (gradientLqOnVL hd hΩ hqp Γ₁)
      (pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u))

/-- Explicit Nemytskii–pullback decomposition of `pqLaplaceOp`. -/
theorem pqLaplaceOp_eq_comp_gradient {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent q))]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u =
      lpInnerPairingPullbackL hp (gradientOnVL hd hΩ p Γ₁)
          (pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u)) +
        μ_param • lpInnerPairingPullbackL hq (gradientLqOnVL hd hΩ hqp Γ₁)
          (pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u)) := by rfl

/-- Two-integral decomposition of `pqLaplaceOp u v` into its `p`-Laplace and `q`-Laplace parts. -/
theorem pqLaplaceOp_apply_split {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (μ_param : ℝ) (u v : mixedSpaceV hd hΩ p Γ₁) :
    pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.PDE.pLaplaceVec p (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
            W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ) +
        μ_param * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec q (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
            W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ) := by
  have := fact_one_le_ofReal hq.le
  change (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ⟪pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u) x, gradientOnVL hd hΩ p Γ₁ v x⟫_ℝ) +
    μ_param * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ⟪pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u) x,
        gradientLqOnVL hd hΩ hqp Γ₁ v x⟫_ℝ) = _
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [pLaplaceFluxLp_ae_eq hp (gradientOnVL hd hΩ p Γ₁ u)] with x hx
    exact (congrArg (fun a ↦ ⟪a, gradientOnVL hd hΩ p Γ₁ v x⟫_ℝ) (hx.trans (congrArg (pLaplaceVec p)
      (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (gradientOnVL_apply hd hΩ p Γ₁ u))))).trans
      (congrArg _ (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (gradientOnVL_apply hd hΩ p Γ₁ v)))
  · congr 1; refine integral_congr_ae ?_
    filter_upwards [pLaplaceFluxLp_ae_eq hq (gradientLqOnVL hd hΩ hqp Γ₁ u),
      gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ u, gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ v] with x hx hu hv
    exact (congrArg (fun a ↦ ⟪a, gradientLqOnVL hd hΩ hqp Γ₁ v x⟫_ℝ)
      (hx.trans (congrArg (pLaplaceVec q) hu))).trans (congrArg _ hv)

private lemma integrable_pLaplaceVec_gradient {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (u v : mixedSpaceV hd hΩ p Γ₁) :
    Integrable (fun x ↦ ⟪pLaplaceVec p (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
        W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  refine (integrable_inner_pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u)
    (gradientOnVL hd hΩ p Γ₁ v)).congr ?_
  filter_upwards [pLaplaceFluxLp_ae_eq hp (gradientOnVL hd hΩ p Γ₁ u)] with x hx
  exact (congrArg (fun a ↦ ⟪a, gradientOnVL hd hΩ p Γ₁ v x⟫_ℝ) (hx.trans (congrArg (pLaplaceVec p)
    (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (gradientOnVL_apply hd hΩ p Γ₁ u))))).trans
    (congrArg _ (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (gradientOnVL_apply hd hΩ p Γ₁ v)))

private lemma integrable_qLaplaceVec_gradient {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (u v : mixedSpaceV hd hΩ p Γ₁) :
    Integrable (fun x ↦ ⟪pLaplaceVec q (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
        W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have := fact_one_le_ofReal hq.le
  refine (integrable_inner_pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u)
    (gradientLqOnVL hd hΩ hqp Γ₁ v)).congr ?_
  filter_upwards [pLaplaceFluxLp_ae_eq hq (gradientLqOnVL hd hΩ hqp Γ₁ u),
    gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ u, gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ v] with x hx hu hv
  exact (congrArg (fun a ↦ ⟪a, gradientLqOnVL hd hΩ hqp Γ₁ v x⟫_ℝ)
    (hx.trans (congrArg (pLaplaceVec q) hu))).trans (congrArg _ hv)

@[simp]
theorem pqLaplaceOp_apply {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (μ_param : ℝ) (u v : mixedSpaceV hd hΩ p Γ₁) :
    pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x) +
          μ_param • pLaplaceVec q (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
          W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ := by
  rw [pqLaplaceOp_apply_split, ← integral_const_mul,
    ← integral_add (integrable_pLaplaceVec_gradient hd hΩ hp Γ₁ u v)
      ((integrable_qLaplaceVec_gradient hd hΩ hq hqp Γ₁ u v).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inner_add_left, inner_smul_left, conj_trivial]

/-- Subcritical signed-power reaction operator `B : V → V*` (`⟨B u, v⟩ = ∫_Ω β |u|^{θ-2} u v`). -/
def reactionOp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ)
    (u : mixedSpaceV hd hΩ p Γ₁) : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) :=
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hθ1).symm.lt.le
  β • lpPairingPullbackL hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub)
    (signedPowerLp hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u))

/-- Explicit Nemytskii–compact-embedding factorization of `reactionOp`. -/
theorem reactionOp_eq_comp_sobolevEmbedThetaL {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent θ))]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u =
      β • lpPairingPullbackL hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub)
        (signedPowerLp hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u)) := by rfl

/-- Evaluation of `reactionOp` via `signedPowerLp` and `sobolevEmbedThetaL`. -/
theorem reactionOp_apply_signedPowerLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) (u v : mixedSpaceV hd hΩ p Γ₁) :
    reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u v =
      β * ∫ x, signedPowerLp hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u) x *
          sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

@[simp]
theorem reactionOp_apply {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) (u v : mixedSpaceV hd hΩ p Γ₁) :
    reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        β * (|W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x| ^ (θ - 2) *
          W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x) *
          W1p.value (v : W1p volume Ω (ENNReal.ofReal p)) x := by
  rw [reactionOp_apply_signedPowerLp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [signedPowerLp_ae_eq hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u),
    sobolevEmbedThetaL_ae_eq hd hΩ hp Γ₁ hθ1 hθ_sub u,
    sobolevEmbedThetaL_ae_eq hd hΩ hp Γ₁ hθ1 hθ_sub v] with x hs hu hv
  have hs' := hs.trans (congrArg₂ (fun a b ↦ |a| ^ (θ - 2) * b) hu hu)
  exact (congrArg (β * ·) (congrArg₂ (· * ·) hs' hv)).trans (mul_assoc _ _ _).symm

/-- Nonlinear Robin boundary operator `L : V → V*` (`⟨L u, v⟩ = ∫_{Γ₃} l(x, γ_{Γ₃} u) γ_{Γ₃} v`). -/
def robinBoundaryOp {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (u : mixedSpaceV hd hΩ p Γ₁) : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) :=
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₃)
    (robinNemytskiiLp hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u))

/-- Explicit Nemytskii–trace factorization of `robinBoundaryOp`. -/
theorem robinBoundaryOp_eq_comp_traceOnVL {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃)]
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (u : mixedSpaceV hd hΩ p Γ₁) :
    robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u =
      lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₃)
        (robinNemytskiiLp hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u)) := by rfl

/-- Evaluation of `robinBoundaryOp` via `robinNemytskiiLp` and `traceOnVL`. -/
theorem robinBoundaryOp_apply_robinNemytskiiLp {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃)]
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (u v : mixedSpaceV hd hΩ p Γ₁) :
    robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u v =
      ∫ x, robinNemytskiiLp hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u) x * traceOnVL hd hΩ p Γ₁ Γ₃ v x
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃ := by rfl

@[simp]
theorem robinBoundaryOp_apply {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (u v : mixedSpaceV hd hΩ p Γ₁) :
    robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u v =
      ∫ x, l x (traceOnVL hd hΩ p Γ₁ Γ₃ u x) * traceOnVL hd hΩ p Γ₁ Γ₃ v x
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃ := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  rw [robinBoundaryOp_apply_robinNemytskiiLp]
  refine integral_congr_ae ?_
  filter_upwards [robinNemytskiiLp_ae_eq hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u)] with x hx
  exact congrArg (· * traceOnVL hd hΩ p Γ₁ Γ₃ v x) hx

/-- Linear source functional `f ∈ V*` (`⟨f, v⟩ = ∫_Ω g v dx - ∫_{Γ₂} r (γ_{Γ₂} v) dσ_∂`). -/
def sourceFunctional {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) :=
  lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁) g -
    lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₂) r

/-- Definitional formula for `sourceFunctional`. -/
theorem sourceFunctional_def {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    sourceFunctional hd hΩ hp Γ₁ Γ₂ g r =
      lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁) g -
        lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₂) r := by rfl

@[simp]
theorem sourceFunctional_apply {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    (v : mixedSpaceV hd hΩ p Γ₁) :
    sourceFunctional hd hΩ hp Γ₁ Γ₂ g r v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g x * W1p.value (v : W1p volume Ω (ENNReal.ofReal p)) x) -
        (∫ x, r x * traceOnVL hd hΩ p Γ₁ Γ₂ v x
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂) :=
  congrArg (· - _) (integral_congr_ae (Eventually.of_forall fun x ↦ congrArg (g x * ·)
    (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (valueOnVL_apply hd hΩ p Γ₁ v))))

/-- Dual operator-norm bound `‖sourceFunctional g r‖ ≤ ‖g‖ * ‖valueOnVL‖ + ‖r‖ * ‖traceOnVL Γ₂‖`. -/
theorem norm_sourceFunctional_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ‖sourceFunctional hd hΩ hp Γ₁ Γ₂ g r‖ ≤
      ‖g‖ * ‖valueOnVL hd hΩ p Γ₁‖ + ‖r‖ * ‖traceOnVL hd hΩ p Γ₁ Γ₂‖ :=
  (norm_sub_le _ _).trans (add_le_add
    (norm_lpPairingPullbackL_le hp (valueOnVL hd hΩ p Γ₁) g)
    (norm_lpPairingPullbackL_le hp (traceOnVL hd hΩ p Γ₁ Γ₂) r))

/-- Difference of `sourceFunctional` at two distributed controls `g₁, g₂` with fixed Neumann
datum `r`, cancelling the boundary term. -/
theorem sourceFunctional_sub_apply {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))] (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (g₁ g₂ : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    (v : mixedSpaceV hd hΩ p Γ₁) :
    (sourceFunctional hd hΩ hp Γ₁ Γ₂ g₁ r - sourceFunctional hd hΩ hp Γ₁ Γ₂ g₂ r) v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (g₁ x - g₂ x) * W1p.value (v : W1p volume Ω (ENNReal.ofReal p)) x := by
  have heq : sourceFunctional hd hΩ hp Γ₁ Γ₂ g₁ r - sourceFunctional hd hΩ hp Γ₁ Γ₂ g₂ r =
      lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁) (g₁ - g₂) :=
    (sub_sub_sub_cancel_right (lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁) g₁)
      (lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁) g₂)
      (lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₂) r)).trans
      ((lpPairingPullbackL hp (valueOnVL hd hΩ p Γ₁)).map_sub g₁ g₂).symm
  refine (congrArg (· v) heq).trans ((lpPairingPullbackL_apply hp _ (g₁ - g₂) v).trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
  exact congrArg₂ (· * ·) hx
    (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (valueOnVL_apply hd hΩ p Γ₁ v))

end WeakSolutionsAndOperators

section WeakSolutionIffAndSign

variable {N : ℕ} {hd : 0 < N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))}

@[grind =]
theorem isWeakSolutionProblem1_iff {Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ} {hp_fact : Fact (1 ≤ ENNReal.ofReal p)} {μ_param β θ b : ℝ}
    {g r : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p volume Ω (ENNReal.ofReal p)} :
    @IsWeakSolutionProblem1 N hd Ω hΩ Γ₁ Γ₂ Γ₃ p q hp_fact μ_param β θ b g r u ↔
      @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₁ u = 0 ∧
        (@partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₃ u =ᵐ[
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] fun _ ↦ b) ∧
        ∀ v : W1p volume Ω (ENNReal.ofReal p),
          @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₁ v = 0 →
          @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₃ v = 0 →
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ⟪pLaplaceVec p (@W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ u x) +
                μ_param • pLaplaceVec q (@W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ u x),
                @W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ v x⟫_ℝ) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              β * (|@W1p.value _ _ _ _ _ _ _ hp_fact _ _ u x| ^ (θ - 2) *
                  @W1p.value _ _ _ _ _ _ _ hp_fact _ _ u x) *
                @W1p.value _ _ _ _ _ _ _ hp_fact _ _ v x) =
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
                g x * @W1p.value _ _ _ _ _ _ _ hp_fact _ _ v x) -
              (∫ x, r x * @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₂ v x
                ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂) := by
  have := hp_fact; rfl

@[grind =]
theorem isWeakSolutionProblem2_iff {Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ} {hp_fact : Fact (1 ≤ ENNReal.ofReal p)} {μ_param β θ α : ℝ}
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {g r : EuclideanSpace ℝ (Fin N) → ℝ}
    {u : W1p volume Ω (ENNReal.ofReal p)} :
    @IsWeakSolutionProblem2 N hd Ω hΩ Γ₁ Γ₂ Γ₃ p q hp_fact μ_param β θ α l g r u ↔
      @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₁ u = 0 ∧
        ∀ v : W1p volume Ω (ENNReal.ofReal p),
          @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₁ v = 0 →
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ⟪pLaplaceVec p (@W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ u x) +
                μ_param • pLaplaceVec q (@W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ u x),
                @W1p.gradient _ _ _ _ _ _ _ hp_fact _ _ v x⟫_ℝ) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              β * (|@W1p.value _ _ _ _ _ _ _ hp_fact _ _ u x| ^ (θ - 2) *
                  @W1p.value _ _ _ _ _ _ _ hp_fact _ _ u x) *
                @W1p.value _ _ _ _ _ _ _ hp_fact _ _ v x) +
            α * (∫ x,
              l x (@partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₃ u x) *
                @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₃ v x
              ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) =
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
                g x * @W1p.value _ _ _ _ _ _ _ hp_fact _ _ v x) -
              (∫ x, r x * @partialBoundaryTraceLp _ hd _ hΩ _ hp_fact ENNReal.ofReal_ne_top Γ₂ v x
                ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂) := by
  have := hp_fact; rfl

/-- Variational pairing equivalence `(i)'` for `IsWeakSolutionProblem2` on `mixedSpaceV`. -/
theorem isWeakSolutionProblem2_iff_forall_pairing (hd : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    (μ_param β α : ℝ) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    (u : mixedSpaceV hd hΩ p Γ₁) :
    IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
        (u : W1p volume Ω (ENNReal.ofReal p)) ↔
      ∀ v : mixedSpaceV hd hΩ p Γ₁,
        pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u v +
          reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u v +
          α * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u v =
          sourceFunctional hd hΩ hp Γ₁ Γ₂ g r v := by
  rw [isWeakSolutionProblem2_iff]
  have hu₁ : MeasureTheory.partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁
      (u : W1p volume Ω (ENNReal.ofReal p)) = 0 :=
    (mem_mixedSpaceV_iff hd hΩ p Γ₁ u.1).mp u.2
  simp only [hu₁, true_and, pqLaplaceOp_apply, reactionOp_apply, robinBoundaryOp_apply,
    sourceFunctional_apply, traceOnVL_apply]
  exact ⟨fun h v ↦ h v.1 ((mem_mixedSpaceV_iff hd hΩ p Γ₁ v.1).mp v.2),
    fun h v hv ↦ h ⟨v, (mem_mixedSpaceV_iff hd hΩ p Γ₁ v).mpr hv⟩⟩

/-- Dual operator equation equivalence `(i)'` (`A u + B u + α • L u = f` in `V*`) for
`IsWeakSolutionProblem2` on `mixedSpaceV`. -/
theorem isWeakSolutionProblem2_iff_operator_eq (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    (μ_param β α : ℝ) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    (u : mixedSpaceV hd hΩ p Γ₁) :
    IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
        (u : W1p volume Ω (ENNReal.ofReal p)) ↔
      pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u +
        reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u +
        α • robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u =
        sourceFunctional hd hΩ hp Γ₁ Γ₂ g r :=
  (isWeakSolutionProblem2_iff_forall_pairing hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub μ_param β α hl
    g r u).trans (ContinuousLinearMap.ext_iff (f := pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u +
      reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u + α • robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u)
      (g := sourceFunctional hd hΩ hp Γ₁ Γ₂ g r)).symm

/-- Constrained variational equivalence `(ii)'` (`u ∈ K` and `⟨A u + B u, v⟩ = ⟨f, v⟩` for all
`v ∈ K₀`) for `IsWeakSolutionProblem1` on `mixedSpaceV`. -/
theorem isWeakSolutionProblem1_iff_variational_eq (hd : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    (μ_param β b : ℝ)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    (u : mixedSpaceV hd hΩ p Γ₁) :
    IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
        (u : W1p volume Ω (ENNReal.ofReal p)) ↔
      u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b ∧
        ∀ v ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃,
          pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u v +
            reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u v =
            sourceFunctional hd hΩ hp Γ₁ Γ₂ g r v := by
  rw [isWeakSolutionProblem1_iff]
  have hu₁ : MeasureTheory.partialBoundaryTraceLp hd hΩ ENNReal.ofReal_ne_top Γ₁
      (u : W1p volume Ω (ENNReal.ofReal p)) = 0 :=
    (mem_mixedSpaceV_iff hd hΩ p Γ₁ u.1).mp u.2
  simp only [hu₁, true_and, mem_dirichletSetK_iff, mem_dirichletSubmoduleK0_iff,
    pqLaplaceOp_apply, reactionOp_apply, sourceFunctional_apply, traceOnVL_apply]
  exact and_congr_right' ⟨fun h v hv ↦ h v.1 ((mem_mixedSpaceV_iff hd hΩ p Γ₁ v.1).mp v.2) hv,
    fun h v hv₁ hv₃ ↦ h ⟨v, (mem_mixedSpaceV_iff hd hΩ p Γ₁ v).mpr hv₁⟩ hv₃⟩

/-- Sign hypothesis `H(0)` for comparison principles: `g ≤ 0` a.e. on `Ω`, `0 ≤ r` a.e. on `Γ₂`,
and `0 < b`. -/
def IsComparisonSignCondition (Ω Γ₂ : Set (EuclideanSpace ℝ (Fin N))) {p : ℝ}
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) (volume.restrict Ω))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ((euclideanSurfaceMeasure Ω).restrict Γ₂))
    (b : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict Ω, g x ≤ 0) ∧
    (∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₂, 0 ≤ r x) ∧ 0 < b

/-- Definitional expansion of `IsComparisonSignCondition`. -/
theorem isComparisonSignCondition_def (Ω Γ₂ : Set (EuclideanSpace ℝ (Fin N))) {p : ℝ}
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) (volume.restrict Ω))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ((euclideanSurfaceMeasure Ω).restrict Γ₂))
    (b : ℝ) :
    IsComparisonSignCondition Ω Γ₂ g r b = ((∀ᵐ x ∂volume.restrict Ω, g x ≤ 0) ∧
      (∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₂, 0 ≤ r x) ∧ 0 < b) := by rfl

@[grind =]
theorem isComparisonSignCondition_iff {Ω Γ₂ : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) (volume.restrict Ω)}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ((euclideanSurfaceMeasure Ω).restrict Γ₂)}
    {b : ℝ} :
    IsComparisonSignCondition Ω Γ₂ g r b ↔ (∀ᵐ x ∂volume.restrict Ω, g x ≤ 0) ∧
      (∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₂, 0 ≤ r x) ∧ 0 < b := by rfl

namespace IsComparisonSignCondition

variable {Ω Γ₂ : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ}
  {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) (volume.restrict Ω)}
  {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) ((euclideanSurfaceMeasure Ω).restrict Γ₂)}
  {b : ℝ}

/-- Interior source nonpositivity `g ≤ 0` almost everywhere on `Ω`. -/
theorem g_nonpos (h : IsComparisonSignCondition Ω Γ₂ g r b) :
    ∀ᵐ x ∂volume.restrict Ω, g x ≤ 0 := h.1
/-- Neumann boundary datum nonnegativity `0 ≤ r` almost everywhere on `Γ₂`. -/
theorem r_nonneg (h : IsComparisonSignCondition Ω Γ₂ g r b) :
    ∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₂, 0 ≤ r x := h.2.1
/-- Strict positivity `0 < b` of the Dirichlet boundary threshold. -/
theorem b_pos (h : IsComparisonSignCondition Ω Γ₂ g r b) : 0 < b := h.2.2

end IsComparisonSignCondition

end WeakSolutionIffAndSign

end Papers.arxiv_2309_08458

end
