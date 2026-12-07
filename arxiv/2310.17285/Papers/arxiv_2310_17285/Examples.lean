module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v3), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_17285.ProblemSetup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples and Processing Network Encodings (`arXiv:2310.17285v3`)

This module formalizes the complementarity example and processing-network logical encodings from
Sections 2.2 and 4.2 of Alberto De Marchi, *Mixed-integer linearity in nonlinear optimization: a
trust region approach* (`arXiv:2310.17285v3`):

- **Complementarity example (Section 2.2)**: Lifted mixed-integer linear feasible set `compSet U`,
  polyhedrality (`TauCeti.IsConvexPolyhedron`), closedness, and convexity of `compPbar U`,
  projected complementarity set `compProjectedSet U`, exact characterizations of criticality and
  B-stationarity at the corner points `compXbar0 = (0, 0, 0)` and `compXbar1 = (0, 0, 1)`,
  coincidence when the objective does not depend on the binary variable, and strict separation
  (`IsBStationary` without `IsCritical`) when it does.
- **Processing network logic and disjunction encodings (Section 4.2)**: Exact algebraic
  equivalences for implication-disjunction (`binary_imp_or_iff`), exclusive-or (`binary_xor_iff`),
  linear big-M disjunctions (`linear_disjunction_bigM_iff`), and nonlinear big-M quadratic-penalty
  disjunctions (`nonlinear_disjunction_bigM_penalty_iff`).

## Main declarations

- `Papers.«arxiv-2310.17285».compIntIdx`, `Papers.«arxiv-2310.17285».compPbar`,
  `Papers.«arxiv-2310.17285».compSet`, `Papers.«arxiv-2310.17285».compProjectedSet`,
  `Papers.«arxiv-2310.17285».compXbar0`, `Papers.«arxiv-2310.17285».compXbar1`,
  `Papers.«arxiv-2310.17285».compSet_mem_iff`,
  `Papers.«arxiv-2310.17285».isConvexPolyhedron_compPbar`,
  `Papers.«arxiv-2310.17285».isClosed_compPbar`,
  `Papers.«arxiv-2310.17285».convex_compPbar`,
  `Papers.«arxiv-2310.17285».hasBoundedIntVars_compSet`,
  `Papers.«arxiv-2310.17285».isCritical_compSet_xbar0_iff`,
  `Papers.«arxiv-2310.17285».isCritical_compSet_xbar1_iff`,
  `Papers.«arxiv-2310.17285».isBStationary_compSet_xbar0_iff`,
  `Papers.«arxiv-2310.17285».isBStationary_compSet_xbar1_iff`,
  `Papers.«arxiv-2310.17285».isBStationary_compProjectedSet_zero_iff`,
  `Papers.«arxiv-2310.17285».compSet_critical_iff_of_grad_two_eq_zero`,
  `Papers.«arxiv-2310.17285».compSet_bStationary_not_critical_of_grad_two_lt_zero`,
  `Papers.«arxiv-2310.17285».compSet_bStationary_not_critical_of_grad_two_gt_zero`.
- `Papers.«arxiv-2310.17285».binary_imp_or_iff`, `Papers.«arxiv-2310.17285».binary_xor_iff`,
  `Papers.«arxiv-2310.17285».linear_disjunction_bigM_iff`,
  `Papers.«arxiv-2310.17285».nonlinear_disjunction_bigM_penalty_iff`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v3`):
- Section 2.2 (complementarity example separating B-stationarity and criticality):
  `compIntIdx`, `compPbar`, `compSet`, `compProjectedSet`, `compXbar0`, `compXbar1`, and their
  polyhedrality, criticality, and B-stationarity characterizations.
- Section 4.2 (processing network logical specifications and disjunctions):
  `binary_imp_or_iff`, `binary_xor_iff`, `linear_disjunction_bigM_iff`,
  `nonlinear_disjunction_bigM_penalty_iff`.

## Formalization notes

In Section 2.2 (`manuscript.tex:386`), the paper states that $\bar{x}_0 = (0, 0, 0)$ is critical
if and only if $-\nabla f(\bar{x}_0) \in (-\infty, 0]^3$ (and symmetrically for $\bar{x}_1$); the
exact equivalence proved in `isCritical_compSet_xbar0_iff` shows that when $(\nabla f(\bar{x}_0))_2
> 0$, choosing $\Delta \le (\nabla f(\bar{x}_0))_2 / (|(\nabla f(\bar{x}_0))_0| + 1)$ yields
criticality regardless of the sign of $(\nabla f(\bar{x}_0))_0$, while the stated condition
holds whenever $(\nabla f(\bar{x}_0))_2 = 0$. See `Papers/arxiv-2310.17285/README.md`
(`## Formalization Notes`) for details.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Section 2.2: Complementarity example -/

section ComplementarityExample

/-- The singleton integer index set `{2}` for the lifted complementarity example in `ℝ³`. -/
@[expose] def compIntIdx : Finset (Fin 3) := {2}

/-- Continuous polyhedral relaxation
`{x ∈ ℝ³ | 0 ≤ x₀ ≤ U x₂, 0 ≤ x₁ ≤ U (1 - x₂), 0 ≤ x₂ ≤ 1}` of the lifted complementarity
set. -/
@[expose] def compPbar (U : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ U * x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ U * (1 - x 2) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

/-- Definitional unfolding of `compPbar`. -/
theorem compPbar_def (U : ℝ) :
    compPbar U =
      {x | 0 ≤ x 0 ∧ x 0 ≤ U * x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ U * (1 - x 2) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_compPbar_iff {U : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compPbar U ↔
      0 ≤ x 0 ∧ x 0 ≤ U * x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ U * (1 - x 2) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := Iff.rfl

/-- Lifted mixed-integer linear feasible set `compSet U = mixedIntSet (compPbar U) {2}`. -/
@[expose] def compSet (U : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  mixedIntSet (compPbar U) compIntIdx

/-- Definitional unfolding of `compSet`. -/
theorem compSet_def (U : ℝ) : compSet U = mixedIntSet (compPbar U) compIntIdx := rfl

/-- Projected nonconvex complementarity set `{u ∈ [0, U]² | u₀ u₁ = 0}` in `ℝ²`. -/
@[expose] def compProjectedSet (U : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | 0 ≤ u 0 ∧ u 0 ≤ U ∧ 0 ≤ u 1 ∧ u 1 ≤ U ∧ u 0 * u 1 = 0}

/-- First lifted corner point `x̄₀ = (0, 0, 0)` in `compSet U`. -/
@[expose] noncomputable def compXbar0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]

/-- Second lifted corner point `x̄₁ = (0, 0, 1)` in `compSet U`. -/
@[expose] noncomputable def compXbar1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

@[simp] theorem compXbar0_zero : compXbar0 0 = 0 := rfl
@[simp] theorem compXbar0_one : compXbar0 1 = 0 := rfl
@[simp] theorem compXbar0_two : compXbar0 2 = 0 := rfl

@[simp] theorem compXbar1_zero : compXbar1 0 = 0 := rfl
@[simp] theorem compXbar1_one : compXbar1 1 = 0 := rfl
@[simp] theorem compXbar1_two : compXbar1 2 = 1 := rfl

/-- Exact disjunction characterization of membership in `compSet U`. -/
theorem compSet_mem_iff {U : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compSet U ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧
        ((x 2 = 0 ∧ x 0 = 0 ∧ x 1 ≤ U) ∨ (x 2 = 1 ∧ x 1 = 0 ∧ x 0 ≤ U)) := by
  rw [compSet_def, mem_mixedIntSet_iff, mem_compPbar_iff]
  simp only [compIntIdx, Finset.mem_singleton, forall_eq]
  refine ⟨fun ⟨⟨hx0, hx0U, hx1, hx1U, hx2_0, hx2_1⟩, ⟨z, hz⟩⟩ ↦ ?_,
    fun ⟨hx0, hx1, hdisj⟩ ↦ ?_⟩
  · have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz.trans_ge hx2_0
    have hz1_r : (z : ℝ) ≤ (1 : ℤ) := by simpa [hz] using hx2_1
    have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast hz1_r
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [Int.cast_zero] at hz
      refine ⟨hx0, hx1, Or.inl ⟨hz.symm, ?_, ?_⟩⟩
      · have h0 : x 0 ≤ 0 := by simpa [← hz] using hx0U
        linarith
      · simpa [← hz] using hx1U
    · simp only [Int.cast_one] at hz
      refine ⟨hx0, hx1, Or.inr ⟨hz.symm, ?_, ?_⟩⟩
      · have h1 : x 1 ≤ 0 := by simpa [← hz] using hx1U
        linarith
      · simpa [← hz] using hx0U
  · rcases hdisj with ⟨hz, hx0eq, hx1le⟩ | ⟨hz, hx1eq, hx0le⟩
    · refine ⟨⟨hx0, by simp [hz, hx0eq], hx1, by simpa [hz] using hx1le,
        by simp [hz], by simp [hz]⟩, ⟨0, by simp [hz]⟩⟩
    · refine ⟨⟨hx0, by simpa [hz] using hx0le, hx1, by simp [hz, hx1eq],
        by simp [hz], by simp [hz]⟩, ⟨1, by simp [hz]⟩⟩

private noncomputable def compAffCoord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toContinuousAffineMap

private noncomputable def compAffConst (c : ℝ) : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) c

private lemma isConvexPolyhedron_comp_le {p : EuclideanSpace ℝ (Fin 3) → Prop}
    (f g : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ)
    (hp : ∀ x, p x ↔ f x ≤ g x) :
    TauCeti.IsConvexPolyhedron {x | p x} := by
  have hEq : {x | p x} = {x | (f - g) x ≤ 0} := by
    ext x
    simp [hp]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_le (f - g)

/-- `compPbar U` is a convex polyhedron. -/
theorem isConvexPolyhedron_compPbar (U : ℝ) : TauCeti.IsConvexPolyhedron (compPbar U) := by
  have h1 : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0} :=
    isConvexPolyhedron_comp_le (compAffConst 0) (compAffCoord 0)
      fun _ ↦ by simp [compAffCoord, compAffConst]
  have h2 : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ U * x 2} :=
    isConvexPolyhedron_comp_le (compAffCoord 0) (U • compAffCoord 2)
      fun _ ↦ by simp [compAffCoord]
  have h3 : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 1} :=
    isConvexPolyhedron_comp_le (compAffConst 0) (compAffCoord 1)
      fun _ ↦ by simp [compAffCoord, compAffConst]
  have h4 : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 3) | x 1 ≤ U * (1 - x 2)} :=
    isConvexPolyhedron_comp_le (compAffCoord 1) (U • (compAffConst 1 - compAffCoord 2))
      fun _ ↦ by simp [compAffCoord, compAffConst]
  have h5 : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 2} :=
    isConvexPolyhedron_comp_le (compAffConst 0) (compAffCoord 2)
      fun _ ↦ by simp [compAffCoord, compAffConst]
  have h6 : TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 3) | x 2 ≤ 1} :=
    isConvexPolyhedron_comp_le (compAffCoord 2) (compAffConst 1)
      fun _ ↦ by simp [compAffCoord, compAffConst]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- `compPbar U` is closed. -/
theorem isClosed_compPbar (U : ℝ) : IsClosed (compPbar U) :=
  (isConvexPolyhedron_compPbar U).isClosed

/-- `compPbar U` is convex. -/
theorem convex_compPbar (U : ℝ) : Convex ℝ (compPbar U) :=
  (isConvexPolyhedron_compPbar U).convex

/-- `compSet U` satisfies `(A3)` (`HasBoundedIntVars`). -/
theorem hasBoundedIntVars_compSet (U : ℝ) : HasBoundedIntVars compIntIdx (compSet U) := by
  rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_l1Norm _).trans ?_
  rw [l1Norm_def, Fin.sum_univ_three]
  have hx2 := hx.1
  simp only [mem_compPbar_iff] at hx2
  have h0 : |intPart compIntIdx x 0| = 0 := by simp [compIntIdx]
  have h1 : |intPart compIntIdx x 1| = 0 := by simp [compIntIdx]
  have h2 : |intPart compIntIdx x 2| ≤ 1 := by
    simp only [intPart_apply, compIntIdx, Finset.mem_singleton, ↓reduceIte, abs_le]
    constructor <;> linarith
  linarith

private lemma realInfNorm_compIntIdx_le_iff {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    realInfNorm compIntIdx v ≤ r ↔ |v 0| ≤ r ∧ |v 1| ≤ r := by
  rw [realInfNorm_le_iff hr]
  refine ⟨fun h ↦ ⟨h 0 (by simp [compIntIdx]), h 1 (by simp [compIntIdx])⟩, fun ⟨h0, h1⟩ i hi ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact absurd (by simp [compIntIdx]) hi

private lemma inner_compXbar0_sub (g w : EuclideanSpace ℝ (Fin 3)) :
    ⟪g, compXbar0 - w⟫_ℝ = -(g 0 * w 0 + g 1 * w 1 + g 2 * w 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, compXbar0_zero, compXbar0_one, compXbar0_two,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_compXbar1_sub (g w : EuclideanSpace ℝ (Fin 3)) :
    ⟪g, compXbar1 - w⟫_ℝ = -(g 0 * w 0 + g 1 * w 1 + g 2 * (w 2 - 1)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, compXbar1_zero, compXbar1_one, compXbar1_two,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Exact characterization of criticality at `x̄₀ = (0, 0, 0)` for `compSet U`. -/
theorem isCritical_compSet_xbar0_iff {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCritical (plNormLInf 3 compIntIdx) (compSet U) f compXbar0 ↔
      0 ≤ gradient f compXbar0 1 ∧ 0 ≤ gradient f compXbar0 2 ∧
        (gradient f compXbar0 2 = 0 → 0 ≤ gradient f compXbar0 0) := by
  set p := plNormLInf 3 compIntIdx
  set g := gradient f compXbar0
  have hx0 : compXbar0 ∈ compSet U :=
    compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inl ⟨rfl, rfl, hU.le⟩⟩
  rw [isCritical_def]
  refine ⟨fun ⟨Δ, hΔ, _, _, hcrit⟩ ↦ ?_, fun ⟨hg1, hg2, hg0⟩ ↦ ?_⟩
  · have hle := (critMeasure_eq_zero_iff (isClosed_compPbar U)
      (hasBoundedIntVars_compSet U) p f hx0 hΔ.le).mp hcrit
    have ht : 0 < min U Δ := lt_min hU hΔ
    let w1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, min U Δ, 0]
    have hw1 : w1 ∈ compSet U ∩ plClosedBall p compXbar0 Δ := by
      refine ⟨compSet_mem_iff.mpr ⟨le_rfl, ht.le, Or.inl ⟨rfl, rfl, min_le_left U Δ⟩⟩, ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le]
      simp [w1, abs_of_pos ht, min_le_right U Δ, hΔ.le]
    have hg1_le : 0 ≤ g 1 := by
      have h1 := hle w1 hw1
      rw [inner_compXbar0_sub] at h1
      simp only [w1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, add_zero] at h1
      nlinarith
    let w2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hw2 : w2 ∈ compSet U ∩ plClosedBall p compXbar0 Δ := by
      refine ⟨compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inr ⟨rfl, rfl, hU.le⟩⟩, ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le]
      simp [w2, hΔ.le]
    have hg2_le : 0 ≤ g 2 := by
      have h2 := hle w2 hw2
      rw [inner_compXbar0_sub] at h2
      simp only [w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, mul_one] at h2
      linarith
    refine ⟨hg1_le, hg2_le, fun hg2_eq ↦ ?_⟩
    let w0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![min U Δ, 0, 1]
    have hw0 : w0 ∈ compSet U ∩ plClosedBall p compXbar0 Δ := by
      refine ⟨compSet_mem_iff.mpr ⟨ht.le, le_rfl, Or.inr ⟨rfl, rfl, min_le_left U Δ⟩⟩, ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le]
      simp [w0, abs_of_pos ht, min_le_right U Δ, hΔ.le]
    have hw0_0 : w0 0 = min U Δ := rfl
    have hw0_1 : w0 1 = 0 := rfl
    have hw0_2 : w0 2 = 1 := rfl
    have h0 := hle w0 hw0
    rw [inner_compXbar0_sub, hw0_0, hw0_1, hw0_2, hg2_eq] at h0
    nlinarith
  · by_cases hg2_pos : 0 < g 2
    · let Δ : ℝ := min U (g 2 / (|g 0| + 1))
      have hΔ : 0 < Δ := lt_min hU (div_pos hg2_pos (by positivity))
      refine ⟨Δ, hΔ, hx0, hΔ, (critMeasure_eq_zero_iff (isClosed_compPbar U)
        (hasBoundedIntVars_compSet U) p f hx0 hΔ.le).mpr fun w ⟨hwX, hwB⟩ ↦ ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le] at hwB
      simp only [PiLp.sub_apply, compXbar0_zero, compXbar0_one, sub_zero] at hwB
      rw [inner_compXbar0_sub]
      rcases compSet_mem_iff.mp hwX with ⟨hw0, hw1, ⟨hz, hx0eq, _⟩ | ⟨hz, hx1eq, _⟩⟩
      · simp only [hz, hx0eq, mul_zero, zero_add, add_zero]
        nlinarith
      · simp only [hz, hx1eq, mul_zero, add_zero, mul_one]
        have habs : |g 0 * w 0| ≤ g 2 := by
          rw [abs_mul, abs_of_nonneg hw0]
          calc |g 0| * w 0 ≤ |g 0| * Δ :=
                mul_le_mul_of_nonneg_left ((le_abs_self (w 0)).trans hwB.1) (abs_nonneg _)
            _ ≤ |g 0| * (g 2 / (|g 0| + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
            _ ≤ g 2 := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
        linarith [neg_le_abs (g 0 * w 0)]
    · have hg2_eq : g 2 = 0 := le_antisymm (not_lt.mp hg2_pos) hg2
      have hg0_le : 0 ≤ g 0 := hg0 hg2_eq
      refine ⟨1, zero_lt_one, hx0, zero_lt_one, (critMeasure_eq_zero_iff (isClosed_compPbar U)
        (hasBoundedIntVars_compSet U) p f hx0 zero_le_one).mpr fun w ⟨hwX, _⟩ ↦ ?_⟩
      rw [inner_compXbar0_sub, hg2_eq]
      rcases compSet_mem_iff.mp hwX with ⟨hw0, hw1, _⟩
      nlinarith

/-- Exact characterization of criticality at `x̄₁ = (0, 0, 1)` for `compSet U`. -/
theorem isCritical_compSet_xbar1_iff {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCritical (plNormLInf 3 compIntIdx) (compSet U) f compXbar1 ↔
      0 ≤ gradient f compXbar1 0 ∧ gradient f compXbar1 2 ≤ 0 ∧
        (gradient f compXbar1 2 = 0 → 0 ≤ gradient f compXbar1 1) := by
  set p := plNormLInf 3 compIntIdx
  set g := gradient f compXbar1
  have hx1 : compXbar1 ∈ compSet U :=
    compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inr ⟨rfl, rfl, hU.le⟩⟩
  rw [isCritical_def]
  refine ⟨fun ⟨Δ, hΔ, _, _, hcrit⟩ ↦ ?_, fun ⟨hg0, hg2, hg1⟩ ↦ ?_⟩
  · have hle := (critMeasure_eq_zero_iff (isClosed_compPbar U)
      (hasBoundedIntVars_compSet U) p f hx1 hΔ.le).mp hcrit
    have ht : 0 < min U Δ := lt_min hU hΔ
    let w0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![min U Δ, 0, 1]
    have hw0 : w0 ∈ compSet U ∩ plClosedBall p compXbar1 Δ := by
      refine ⟨compSet_mem_iff.mpr ⟨ht.le, le_rfl, Or.inr ⟨rfl, rfl, min_le_left U Δ⟩⟩, ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le]
      simp [w0, abs_of_pos ht, min_le_right U Δ, hΔ.le]
    have hg0_le : 0 ≤ g 0 := by
      have h0 := hle w0 hw0
      rw [inner_compXbar1_sub] at h0
      simp only [w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, sub_self] at h0
      nlinarith
    let w2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    have hw2 : w2 ∈ compSet U ∩ plClosedBall p compXbar1 Δ := by
      refine ⟨compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inl ⟨rfl, rfl, hU.le⟩⟩, ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le]
      simp [w2, hΔ.le]
    have hg2_ge : g 2 ≤ 0 := by
      have h2 := hle w2 hw2
      rw [inner_compXbar1_sub] at h2
      simp only [w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, zero_sub, mul_neg, mul_one] at h2
      linarith
    refine ⟨hg0_le, hg2_ge, fun hg2_eq ↦ ?_⟩
    let w1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, min U Δ, 0]
    have hw1 : w1 ∈ compSet U ∩ plClosedBall p compXbar1 Δ := by
      refine ⟨compSet_mem_iff.mpr ⟨le_rfl, ht.le, Or.inl ⟨rfl, rfl, min_le_left U Δ⟩⟩, ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le]
      simp [w1, abs_of_pos ht, min_le_right U Δ, hΔ.le]
    have hw1_0 : w1 0 = 0 := rfl
    have hw1_1 : w1 1 = min U Δ := rfl
    have hw1_2 : w1 2 = 0 := rfl
    have h1 := hle w1 hw1
    rw [inner_compXbar1_sub, hw1_0, hw1_1, hw1_2, hg2_eq] at h1
    nlinarith
  · by_cases hg2_neg : g 2 < 0
    · let Δ : ℝ := min U ((-g 2) / (|g 1| + 1))
      have hΔ : 0 < Δ := lt_min hU (div_pos (neg_pos.mpr hg2_neg) (by positivity))
      refine ⟨Δ, hΔ, hx1, hΔ, (critMeasure_eq_zero_iff (isClosed_compPbar U)
        (hasBoundedIntVars_compSet U) p f hx1 hΔ.le).mpr fun w ⟨hwX, hwB⟩ ↦ ?_⟩
      rw [mem_plClosedBall_iff, plNormLInf_apply, realInfNorm_compIntIdx_le_iff hΔ.le] at hwB
      simp only [PiLp.sub_apply, compXbar1_zero, compXbar1_one, sub_zero] at hwB
      rw [inner_compXbar1_sub]
      rcases compSet_mem_iff.mp hwX with ⟨hw0, hw1, ⟨hz, hx0eq, _⟩ | ⟨hz, hx1eq, _⟩⟩
      · simp only [hz, hx0eq, mul_zero, zero_add, zero_sub, mul_neg, mul_one]
        have habs : |g 1 * w 1| ≤ -g 2 := by
          rw [abs_mul, abs_of_nonneg hw1]
          calc |g 1| * w 1 ≤ |g 1| * Δ :=
                mul_le_mul_of_nonneg_left ((le_abs_self (w 1)).trans hwB.2) (abs_nonneg _)
            _ ≤ |g 1| * ((-g 2) / (|g 1| + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
            _ ≤ -g 2 := by
                rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith
        linarith [neg_le_abs (g 1 * w 1)]
      · simp only [hz, hx1eq, mul_zero, add_zero, sub_self]
        nlinarith
    · have hg2_eq : g 2 = 0 := le_antisymm hg2 (not_lt.mp hg2_neg)
      have hg1_le : 0 ≤ g 1 := hg1 hg2_eq
      refine ⟨1, zero_lt_one, hx1, zero_lt_one, (critMeasure_eq_zero_iff (isClosed_compPbar U)
        (hasBoundedIntVars_compSet U) p f hx1 zero_le_one).mpr fun w ⟨hwX, _⟩ ↦ ?_⟩
      rw [inner_compXbar1_sub, hg2_eq]
      rcases compSet_mem_iff.mp hwX with ⟨hw0, hw1, _⟩
      nlinarith

private lemma norm_toLp3_zero_t_zero {t : ℝ} (ht : 0 ≤ t) :
    ‖(WithLp.toLp 2 ![0, t, 0] : EuclideanSpace ℝ (Fin 3))‖ = t := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, add_zero]
  exact Real.sqrt_sq ht

private lemma norm_toLp3_t_zero_zero {t : ℝ} (ht : 0 ≤ t) :
    ‖(WithLp.toLp 2 ![t, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = t := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq ht

/-- Exact characterization of B-stationarity at `x̄₀ = (0, 0, 0)` for `compSet U`:
`-∇f(x̄₀) ∈ N^F_X(x̄₀) ↔ (∇f(x̄₀))₁ ≥ 0`. -/
theorem isBStationary_compSet_xbar0_iff {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBStationary (compSet U) f compXbar0 ↔ 0 ≤ gradient f compXbar0 1 := by
  set g := gradient f compXbar0
  have hx0 : compXbar0 ∈ compSet U :=
    compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inl ⟨rfl, rfl, hU.le⟩⟩
  rw [isBStationary_iff_forall_eps]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hg1 ↦ ⟨hx0, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy hlt ↦ ?_⟩⟩⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ, hstep⟩ := h ((-g 1) / 2) (by linarith)
    set t : ℝ := min U (δ / 2)
    have ht : 0 < t := lt_min hU (by linarith)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, t, 0]
    have hy : y ∈ compSet U :=
      compSet_mem_iff.mpr ⟨le_rfl, ht.le, Or.inl ⟨rfl, rfl, min_le_left U (δ / 2)⟩⟩
    have hyx : y - compXbar0 = WithLp.toLp 2 ![0, t, 0] := by
      ext i; fin_cases i <;> simp [y]
    have hnorm : ‖y - compXbar0‖ = t := by rw [hyx, norm_toLp3_zero_t_zero ht.le]
    have hbound := hstep y hy (by rw [hnorm]; exact (min_le_right U (δ / 2)).trans_lt (by linarith))
    have hinner : ⟪-g, y - compXbar0⟫_ℝ = (-g 1) * t := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, hyx]
      simp [mul_comm]
    rw [hinner, hnorm] at hbound
    nlinarith
  · have hy2 : |y 2| < 1 := by
      simpa using (PiLp.norm_apply_le (y - compXbar0) 2).trans_lt hlt
    rcases compSet_mem_iff.mp hy with ⟨_, hy1, ⟨hz, hy0, _⟩ | ⟨hz, _, _⟩⟩
    · have hinner : ⟪-g, y - compXbar0⟫_ℝ = (-g 1) * y 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [hy0, hz, mul_comm]
      rw [hinner]
      have hle0 : (-g 1) * y 1 ≤ 0 := by nlinarith
      exact hle0.trans (mul_nonneg hε.le (norm_nonneg _))
    · simp [hz] at hy2

/-- Exact characterization of B-stationarity at `x̄₁ = (0, 0, 1)` for `compSet U`:
`-∇f(x̄₁) ∈ N^F_X(x̄₁) ↔ (∇f(x̄₁))₀ ≥ 0`. -/
theorem isBStationary_compSet_xbar1_iff {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBStationary (compSet U) f compXbar1 ↔ 0 ≤ gradient f compXbar1 0 := by
  set g := gradient f compXbar1
  have hx1 : compXbar1 ∈ compSet U :=
    compSet_mem_iff.mpr ⟨le_rfl, le_rfl, Or.inr ⟨rfl, rfl, hU.le⟩⟩
  rw [isBStationary_iff_forall_eps]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hg0 ↦ ⟨hx1, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy hlt ↦ ?_⟩⟩⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ, hstep⟩ := h ((-g 0) / 2) (by linarith)
    set t : ℝ := min U (δ / 2)
    have ht : 0 < t := lt_min hU (by linarith)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![t, 0, 1]
    have hy : y ∈ compSet U :=
      compSet_mem_iff.mpr ⟨ht.le, le_rfl, Or.inr ⟨rfl, rfl, min_le_left U (δ / 2)⟩⟩
    have hyx : y - compXbar1 = WithLp.toLp 2 ![t, 0, 0] := by
      ext i; fin_cases i <;> simp [y]
    have hnorm : ‖y - compXbar1‖ = t := by rw [hyx, norm_toLp3_t_zero_zero ht.le]
    have hbound := hstep y hy (by rw [hnorm]; exact (min_le_right U (δ / 2)).trans_lt (by linarith))
    have hinner : ⟪-g, y - compXbar1⟫_ℝ = (-g 0) * t := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, hyx]
      simp [mul_comm]
    rw [hinner, hnorm] at hbound
    nlinarith
  · have hy2 : |y 2 - 1| < 1 := by
      simpa using (PiLp.norm_apply_le (y - compXbar1) 2).trans_lt hlt
    rcases compSet_mem_iff.mp hy with ⟨hy0, _, ⟨hz, _, _⟩ | ⟨hz, hy1, _⟩⟩
    · simp [hz] at hy2
    · have hinner : ⟪-g, y - compXbar1⟫_ℝ = (-g 0) * y 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [hy1, hz, mul_comm]
      rw [hinner]
      have hle0 : (-g 0) * y 0 ≤ 0 := by nlinarith
      exact hle0.trans (mul_nonneg hε.le (norm_nonneg _))

/-- Exact characterization of B-stationarity of `0` in the projected complementarity set
`compProjectedSet U ⊂ ℝ²`: `-∇f₁(0) ∈ N^F_C(0) ↔ (∇f₁(0))₀ ≥ 0 ∧ (∇f₁(0))₁ ≥ 0`. -/
theorem isBStationary_compProjectedSet_zero_iff {U : ℝ} (hU : 0 < U)
    (f₁ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsBStationary (compProjectedSet U) f₁ 0 ↔
      0 ≤ gradient f₁ 0 0 ∧ 0 ≤ gradient f₁ 0 1 := by
  set g := gradient f₁ 0
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ compProjectedSet U := by
    simp [compProjectedSet, hU.le]
  rw [isBStationary_iff_forall_eps]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨hg0, hg1⟩ ↦
    ⟨h0mem, fun ε hε ↦ ⟨1, zero_lt_one, fun u hu _ ↦ ?_⟩⟩⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ, hstep⟩ := h ((-g 0) / 2) (by linarith)
    set t : ℝ := min U (δ / 2)
    have ht : 0 < t := lt_min hU (by linarith)
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hu : u ∈ compProjectedSet U :=
      ⟨ht.le, min_le_left U (δ / 2), le_rfl, hU.le, by simp [u]⟩
    have hnorm : ‖u - 0‖ = t := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq ht.le
    have hbound := hstep u hu (by rw [hnorm]; exact (min_le_right U (δ / 2)).trans_lt (by linarith))
    have hinner : ⟪-g, u - 0⟫_ℝ = (-g 0) * t := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u, mul_comm]
    rw [hinner, hnorm] at hbound
    nlinarith
  · by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ, hstep⟩ := h ((-g 1) / 2) (by linarith)
    set t : ℝ := min U (δ / 2)
    have ht : 0 < t := lt_min hU (by linarith)
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, t]
    have hu : u ∈ compProjectedSet U :=
      ⟨le_rfl, hU.le, ht.le, min_le_left U (δ / 2), by simp [u]⟩
    have hnorm : ‖u - 0‖ = t := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      exact Real.sqrt_sq ht.le
    have hbound := hstep u hu (by rw [hnorm]; exact (min_le_right U (δ / 2)).trans_lt (by linarith))
    have hinner : ⟪-g, u - 0⟫_ℝ = (-g 1) * t := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u, mul_comm]
    rw [hinner, hnorm] at hbound
    nlinarith
  · obtain ⟨hu0, _, hu1, _, hperp⟩ := hu
    have hinner : ⟪-g, u - 0⟫_ℝ = (-g 0) * u 0 + (-g 1) * u 1 := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.neg_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [hinner]
    have hle0 : (-g 0) * u 0 + (-g 1) * u 1 ≤ 0 := by nlinarith
    exact hle0.trans (mul_nonneg hε.le (norm_nonneg _))

/-- When `gradient f compXbar0 2 = 0` and `gradient f compXbar1 2 = 0`, criticality at `x̄₀` and
`x̄₁` both reduce to `0 ≤ (∇f)₀ ∧ 0 ≤ (∇f)₁`, matching B-stationarity of `0` in
`compProjectedSet U`. -/
theorem compSet_critical_iff_of_grad_two_eq_zero {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h0 : gradient f compXbar0 2 = 0) (h1 : gradient f compXbar1 2 = 0) :
    (IsCritical (plNormLInf 3 compIntIdx) (compSet U) f compXbar0 ↔
      0 ≤ gradient f compXbar0 0 ∧ 0 ≤ gradient f compXbar0 1) ∧
    (IsCritical (plNormLInf 3 compIntIdx) (compSet U) f compXbar1 ↔
      0 ≤ gradient f compXbar1 0 ∧ 0 ≤ gradient f compXbar1 1) := by
  rw [isCritical_compSet_xbar0_iff hU, isCritical_compSet_xbar1_iff hU, h0, h1]
  exact ⟨⟨fun ⟨hg1, _, hg0⟩ ↦ ⟨hg0 rfl, hg1⟩, fun ⟨hg0, hg1⟩ ↦ ⟨hg1, le_rfl, fun _ ↦ hg0⟩⟩,
    ⟨fun ⟨hg0, _, hg1⟩ ↦ ⟨hg0, hg1 rfl⟩, fun ⟨hg0, hg1⟩ ↦ ⟨hg0, le_rfl, fun _ ↦ hg1⟩⟩⟩

/-- Strict separation at `x̄₀`: whenever `(∇f(x̄₀))₁ ≥ 0` and `(∇f(x̄₀))₂ < 0`, `x̄₀` is
B-stationary for `compSet U` yet fails to be critical. -/
theorem compSet_bStationary_not_critical_of_grad_two_lt_zero {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg1 : 0 ≤ gradient f compXbar0 1) (hg2 : gradient f compXbar0 2 < 0) :
    IsBStationary (compSet U) f compXbar0 ∧
      ¬ IsCritical (plNormLInf 3 compIntIdx) (compSet U) f compXbar0 := by
  refine ⟨(isBStationary_compSet_xbar0_iff hU f).mpr hg1, fun hcrit ↦ ?_⟩
  have hge := ((isCritical_compSet_xbar0_iff hU f).mp hcrit).2.1
  linarith

/-- Strict separation at `x̄₁`: whenever `(∇f(x̄₁))₀ ≥ 0` and `(∇f(x̄₁))₂ > 0`, `x̄₁` is
B-stationary for `compSet U` yet fails to be critical. -/
theorem compSet_bStationary_not_critical_of_grad_two_gt_zero {U : ℝ} (hU : 0 < U)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg0 : 0 ≤ gradient f compXbar1 0) (hg2 : 0 < gradient f compXbar1 2) :
    IsBStationary (compSet U) f compXbar1 ∧
      ¬ IsCritical (plNormLInf 3 compIntIdx) (compSet U) f compXbar1 := by
  refine ⟨(isBStationary_compSet_xbar1_iff hU f).mpr hg0, fun hcrit ↦ ?_⟩
  have hle := ((isCritical_compSet_xbar1_iff hU f).mp hcrit).2.1
  linarith

end ComplementarityExample

/-! ### Section 4.2: Processing network logic and disjunction encodings -/

section ProcessingNetworkExample

/-- Algebraic encoding of the logical implication `Z₃ → Z₁ ∨ Z₂` for binary variables
`z₁, z₂, z₃ ∈ {0, 1}`. -/
theorem binary_imp_or_iff {z₁ z₂ z₃ : ℝ}
    (hz₁ : z₁ = 0 ∨ z₁ = 1) (hz₂ : z₂ = 0 ∨ z₂ = 1) (hz₃ : z₃ = 0 ∨ z₃ = 1) :
    (z₃ = 1 → z₁ = 1 ∨ z₂ = 1) ↔ z₃ ≤ z₁ + z₂ := by
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;> rcases hz₃ with rfl | rfl <;>
    constructor <;> intro h <;> simp at h ⊢ ; linarith

/-- Algebraic encoding of exclusive-or `Z₁ ⊻ Z₂` for binary variables `z₁, z₂ ∈ {0, 1}`. -/
theorem binary_xor_iff {z₁ z₂ : ℝ}
    (hz₁ : z₁ = 0 ∨ z₁ = 1) (hz₂ : z₂ = 0 ∨ z₂ = 1) :
    (z₁ = 1 ↔ z₂ = 0) ↔ z₁ + z₂ = 1 := by
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
    constructor <;> intro h <;> simp at h ⊢

/-- Big-M equivalence for the linear disjunction
`(Z₅ → u₁₅ = 2 u₁₆) ∧ (¬Z₅ → u₁₅ = u₁₆ = 0)`. -/
theorem linear_disjunction_bigM_iff {z₅ u₁₅ u₁₆ M : ℝ}
    (hz₅ : z₅ = 0 ∨ z₅ = 1) (hM : 0 < M)
    (hu₁₅ : u₁₅ ∈ Set.Icc (-M) M) (hu₁₆ : u₁₆ ∈ Set.Icc (-M) M) :
    (-M * (1 - z₅) ≤ u₁₅ - 2 * u₁₆ ∧
      u₁₅ - 2 * u₁₆ ≤ M * (1 - z₅) ∧
      -M * z₅ ≤ u₁₅ ∧ u₁₅ ≤ M * z₅ ∧
      -M * z₅ ≤ u₁₆ ∧ u₁₆ ≤ M * z₅) ↔
    (z₅ = 1 → u₁₅ = 2 * u₁₆) ∧ (z₅ = 0 → u₁₅ = 0 ∧ u₁₆ = 0) := by
  rcases hu₁₅ with ⟨hu₁₅_lo, hu₁₅_hi⟩
  rcases hu₁₆ with ⟨hu₁₆_lo, hu₁₆_hi⟩
  rcases hz₅ with rfl | rfl
  · constructor
    · rintro ⟨_, _, h15l, h15u, h16l, h16u⟩
      exact ⟨fun h ↦ by norm_num at h, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · rintro ⟨_, h0⟩
      obtain ⟨rfl, rfl⟩ := h0 rfl
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨h1, h2, _, _, _, _⟩
      exact ⟨fun _ ↦ by linarith, fun h ↦ by norm_num at h⟩
    · rintro ⟨h1, _⟩
      have heq := h1 rfl
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Big-M and quadratic-penalty equivalence for the nonlinear disjunction `Z₁ → φ₁(u) ≤ 0`. -/
theorem nonlinear_disjunction_bigM_penalty_iff {z₁ φu M lam : ℝ}
    (hz₁ : z₁ = 0 ∨ z₁ = 1) (hφ : φu ≤ M) (hlam : 0 < lam) :
    (∃ w₁ : ℝ, w₁ ≤ M * (1 - z₁) ∧ lam * (φu - w₁) ^ 2 = 0) ↔ (z₁ = 1 → φu ≤ 0) := by
  rcases hz₁ with rfl | rfl
  · simp only [sub_zero, mul_one, zero_ne_one, IsEmpty.forall_iff, iff_true]
    exact ⟨φu, hφ, by ring⟩
  · simp only [sub_self, mul_zero, forall_true_left]
    refine ⟨fun ⟨w₁, hw₁, hpen⟩ ↦ ?_, fun hle ↦ ⟨φu, hle, by ring⟩⟩
    have hsq : (φu - w₁) ^ 2 = 0 := (mul_eq_zero.mp hpen).resolve_left hlam.ne'
    have heq : φu = w₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    linarith

end ProcessingNetworkExample

end Papers.arxiv_2310_17285
