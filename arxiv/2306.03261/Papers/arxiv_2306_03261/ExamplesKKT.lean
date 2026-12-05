module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Planar Worked KKT Multiplier and Constraint Qualification Examples

Worked two-dimensional examples illustrating essential Lagrange multipliers, existence and
uniqueness (or non-existence and non-uniqueness) of proper Lagrange multipliers, compatibility and
consistency conditions, and Robinson's constraint qualification on disks and cut/half-disks, along
with concrete counterexamples documenting source set-difference, sign, and boundary `r = 0` slips.

## Main declarations

- `Papers.arxiv_2306_03261.ex1Obj`, `exProj1`, `ex1SetK1`, `ex1SetK2Literal`, `ex1SetK2`:
  planar quadratic objective, first-coordinate projection operator, tangent disk `K₁`, literal
  set-difference `K₂`, and closed convex cut disk `K₂` from the first planar geometry figure.
- `Papers.arxiv_2306_03261.isEssentialLagrangeMultiplier_ex1SetK1`,
  `exists_isProperLagrangeMultiplier_ex1SetK1_iff`, `normalConeAt_zero_ex1SetK1`,
  `not_isCompatibleMultiplier_ex1SetK1`, `not_isConsistentMultiplier_ex1SetK1`: complete multiplier
  and normal-cone analysis on `K₁`.
- `Papers.arxiv_2306_03261.not_isClosed_ex1SetK2Literal`, `normalConeAt_zero_ex1SetK2`,
  `not_isProperLagrangeMultiplier_ex1SetK2_one_zero`,
  `not_exists_isProperLagrangeMultiplier_ex1SetK2`, `isProperLagrangeMultiplier_ex1SetK2_iff`:
  literal set-difference counterexample, exact normal cone, sign-slip counterexample, and sharp
  proper multiplier characterization on `K₂`.
- `Papers.arxiv_2306_03261.ex2SetK3`, `ex2SetK4`, `boundary_counterexample_ex2SetK3_zero`,
  `feasible_minimizer_and_elm_ex2SetK3`, `isProperLagrangeMultiplier_ex2SetK3_iff`,
  `isRobinsonCondition_ex2SetK3`, `multiplier_and_robinson_ex2SetK4`: boundary `r = 0`
  counterexample and sharp `r > 0` proper multiplier and Robinson CQ analysis on `K₃` and `K₄`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Section 3.2: Example 3.9 (`exm:Ex1`) and Figure 1, and
  commented-out Example `exm:Ex2` and Figure 2 (formalized extension from commented-out material;
  see `README.md#formalization-notes` for `ex1SetK2Literal`, the normal-cone sign on `ex1SetK2`,
  and the `r = 0` boundary case of `ex2SetK3 0`).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set
open scoped EuclideanSpace

public section

noncomputable section

section PlanarSharedSetup

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Planar quadratic objective `((x 0 - α)² + (x 1)²) / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def ex1Obj (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - α) ^ 2 + (x 1) ^ 2) / 2

theorem ex1Obj_def (α : ℝ) : ex1Obj α = fun x ↦ ((x 0 - α) ^ 2 + (x 1) ^ 2) / 2 := by rfl

@[simp]
theorem ex1Obj_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Obj α x = ((x 0 - α) ^ 2 + (x 1) ^ 2) / 2 := by rfl

/-- Continuous linear projection `x ↦ (x 0, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def exProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight !₂[(1 : ℝ), 0]

theorem exProj1_def :
    exProj1 = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight !₂[(1 : ℝ), 0] := by rfl

@[simp]
theorem exProj1_apply (x : EuclideanSpace ℝ (Fin 2)) : exProj1 x = !₂[x 0, 0] := by
  apply ext_fin2 <;> simp [exProj1]

private lemma mem_range_exProj1_iff {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ exProj1.range ↔ ζ 1 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩; simp
  · intro h1; exact ⟨ζ, ext_fin2 (by simp) (by simp [h1])⟩

private lemma mem_topologicalClosure_range_exProj1_iff {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ exProj1.range.topologicalClosure ↔ ζ 1 = 0 := by
  have hcl : IsClosed (exProj1.range : Set (EuclideanSpace ℝ (Fin 2))) := by
    have heq : (exProj1.range : Set (EuclideanSpace ℝ (Fin 2))) = {z | z 1 = 0} := by
      ext z; exact mem_range_exProj1_iff
    rw [heq]
    exact isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
  change ζ ∈ closure (exProj1.range : Set (EuclideanSpace ℝ (Fin 2))) ↔ ζ 1 = 0
  rw [hcl.closure_eq]
  exact mem_range_exProj1_iff

/-- Fréchet gradient formula `∇(ex1Obj α)(x) = (x 0 - α, x 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_ex1Obj (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex1Obj α) x = !₂[x 0 - α, x 1] := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[α, 0]
  have heq : ex1Obj α = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2 := by
    ext y
    rw [ex1Obj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [a]; ring
  have hfderiv : HasFDerivAt (ex1Obj α) ((1 / 2 : ℝ) • (2 • innerSL ℝ (x - a))) x := by
    rw [heq]
    exact ((hasFDerivAt_id x).sub_const a).norm_sq.const_mul (1 / 2)
  have hgrad := hfderiv.differentiableAt.hasGradientAt.hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  have hv := DFunLike.congr_fun (hgrad.unique hfderiv) v
  simp only [toDual_apply_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    innerSL_apply_apply] at hv
  have hxa : x - a = !₂[x 0 - α, x 1] := ext_fin2 (by simp [a]) (by simp [a])
  rw [← hxa]; linarith

end PlanarSharedSetup

section ExampleOneDiskAndCutDisk

/-- Closed unit disk `K₁ = {ζ ∈ ℝ² | (ζ 0)² + (ζ 1 - 1)² ≤ 1}` tangent to `range exProj1` at `0`. -/
def ex1SetK1 : Set (EuclideanSpace ℝ (Fin 2)) := {ζ | (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1}

theorem ex1SetK1_def : ex1SetK1 = {ζ | (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1} := by rfl

@[simp]
theorem mem_ex1SetK1_iff {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ ex1SetK1 ↔ (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1 := by rfl

private lemma ex1SetK1_eq_closedBall :
    ex1SetK1 = Metric.closedBall (!₂[(0 : ℝ), 1]) 1 := by
  ext ζ
  rw [mem_ex1SetK1_iff, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Closedness of the tangent disk `ex1SetK1`. -/
theorem isClosed_ex1SetK1 : IsClosed ex1SetK1 :=
  ex1SetK1_eq_closedBall ▸ Metric.isClosed_closedBall

/-- Convexity of the tangent disk `ex1SetK1`. -/
theorem convex_ex1SetK1 : Convex ℝ ex1SetK1 :=
  ex1SetK1_eq_closedBall ▸ convex_closedBall (!₂[(0 : ℝ), 1]) 1

/-- Exact feasible vertical axis `exProj1 ⁻¹' ex1SetK1 = {x | x 0 = 0}`. -/
theorem preimage_exProj1_ex1SetK1 :
    exProj1 ⁻¹' ex1SetK1 = {x | x 0 = 0} := by
  ext x
  simp only [Set.mem_preimage, exProj1_apply, mem_ex1SetK1_iff, Set.mem_ofPred,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun h ↦ by nlinarith [sq_nonneg (x 0)], fun hx ↦ by rw [hx]; norm_num⟩

/-- Global optimality of `(0, 0)` for `min ex1Obj α x` subject to `exProj1 x ∈ ex1SetK1`. -/
theorem isModelGlobalMinimizer_ex1SetK1 (α : ℝ) :
    IsModelGlobalMinimizer (ex1Obj α) exProj1 ex1SetK1 0 := by
  rw [isModelGlobalMinimizer_iff]
  refine ⟨by simp, fun x hx ↦ ?_⟩
  have hx0 : x 0 = 0 := by
    have hmem : x ∈ exProj1 ⁻¹' ex1SetK1 := hx
    rwa [preimage_exProj1_ex1SetK1, Set.mem_ofPred] at hmem
  simp only [ex1Obj_apply, hx0, PiLp.zero_apply]
  nlinarith [sq_nonneg (x 1)]

/-- Verification that `(α, 0)` is the essential Lagrange multiplier on `ex1SetK1` at `0`. -/
theorem isEssentialLagrangeMultiplier_ex1SetK1 (α : ℝ) :
    IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 ex1SetK1 0 !₂[α, 0] := by
  rw [isEssentialLagrangeMultiplier_iff, mem_topologicalClosure_range_exProj1_iff, gradient_ex1Obj]
  have hinter : ex1SetK1 ∩ (exProj1.range : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
    ext ζ
    simp only [Set.mem_inter_iff, mem_ex1SetK1_iff, SetLike.mem_coe, mem_range_exProj1_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : ζ 0 = 0 := by rw [h2] at h1; nlinarith [sq_nonneg (ζ 0)]
      exact ext_fin2 (by simpa using h0) (by simpa using h2)
    · rintro rfl; simp
  rw [hinter, closure_singleton]
  refine ⟨by simp, fun v ↦ by simp [inner_fin2], fun ζ hζ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hζ
  subst hζ
  simp [inner_fin2]

private lemma circle_rat_mem_ex1SetK1 (s : ℝ) :
    !₂[(2 * s) / (1 + s ^ 2), (2 * s ^ 2) / (1 + s ^ 2)] ∈ ex1SetK1 := by
  rw [mem_ex1SetK1_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have heq : ((2 * s) / (1 + s ^ 2)) ^ 2 + ((2 * s ^ 2) / (1 + s ^ 2) - 1) ^ 2 = 1 := by
    field_simp [hpos.ne']; ring
  linarith

/-- Exact normal cone `N(0, ex1SetK1) = {lam | lam 0 = 0 ∧ lam 1 ≤ 0}`. -/
theorem normalConeAt_zero_ex1SetK1 :
    normalConeAt 0 ex1SetK1 = {lam | lam 0 = 0 ∧ lam 1 ≤ 0} := by
  ext lam
  rw [mem_normalConeAt_iff, Set.mem_ofPred]
  constructor
  · intro h
    have htop := h !₂[0, 2] (by norm_num [mem_ex1SetK1_iff])
    simp only [sub_zero, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add] at htop
    have hlam1 : lam 1 ≤ 0 := by linarith
    let s : ℝ := lam 0 / (1 - lam 1)
    have hD_pos : 0 < 1 - lam 1 := by linarith
    have hs := h !₂[(2 * s) / (1 + s ^ 2), (2 * s ^ 2) / (1 + s ^ 2)] (circle_rat_mem_ex1SetK1 s)
    simp only [sub_zero, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hs
    have hdenom : 0 < 1 + s ^ 2 := by positivity
    have hquad : 0 ≤ -lam 0 * s - lam 1 * s ^ 2 := by
      have hmul : 0 ≤ (1 + s ^ 2) / 2 *
          (-(lam 0 * (2 * s / (1 + s ^ 2)) + lam 1 * (2 * s ^ 2 / (1 + s ^ 2)))) :=
        mul_nonneg (by positivity) hs
      have hrew : (1 + s ^ 2) / 2 *
          (-(lam 0 * (2 * s / (1 + s ^ 2)) + lam 1 * (2 * s ^ 2 / (1 + s ^ 2)))) =
          -lam 0 * s - lam 1 * s ^ 2 := by
        field_simp [hdenom.ne']; ring
      linarith
    have hid : -lam 0 * s - lam 1 * s ^ 2 = -(lam 0 / (1 - lam 1)) ^ 2 := by
      dsimp [s]; field_simp [hD_pos.ne']; ring
    rw [hid] at hquad
    have hsq0 : (lam 0 / (1 - lam 1)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact ⟨(div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq0)).resolve_right hD_pos.ne', hlam1⟩
  · rintro ⟨h0, h1⟩ ζ hζ
    rw [mem_ex1SetK1_iff] at hζ
    have hζ1_nonneg : 0 ≤ ζ 1 := by nlinarith [sq_nonneg (ζ 0), sq_nonneg (ζ 1)]
    rw [sub_zero, inner_fin2, h0, zero_mul, zero_add]
    nlinarith

/-- A proper Lagrange multiplier on `ex1SetK1` at `0` exists if and only if `α = 0`. -/
theorem exists_isProperLagrangeMultiplier_ex1SetK1_iff (α : ℝ) :
    (∃ lamBar, IsProperLagrangeMultiplier (ex1Obj α) exProj1 ex1SetK1 0 lamBar) ↔ α = 0 := by
  constructor
  · rintro ⟨lamBar, hkkt⟩
    obtain ⟨hstat, hcomp⟩ := isProperLagrangeMultiplier_iff.mp hkkt
    have h1 := hstat !₂[1, 0]
    rw [gradient_ex1Obj] at h1
    simp only [PiLp.zero_apply, zero_sub, exProj1_apply, inner_fin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h1
    have hnorm : lamBar ∈ normalConeAt 0 ex1SetK1 := by
      rw [mem_normalConeAt_iff]; rw [exProj1.map_zero] at hcomp; exact hcomp
    rw [normalConeAt_zero_ex1SetK1, Set.mem_ofPred] at hnorm
    linarith [hnorm.1]
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [isProperLagrangeMultiplier_iff, gradient_ex1Obj]
    simp [inner_fin2]

/-- For `α ≠ 0`, no normal vector `lamTilde ∈ normalConeAt 0 ex1SetK1` satisfies the compatibility
condition `IsCompatibleMultiplier` with the essential Lagrange multiplier `(α, 0)`. -/
theorem not_isCompatibleMultiplier_ex1SetK1 {α : ℝ} (hα : α ≠ 0)
    {lamTilde : EuclideanSpace ℝ (Fin 2)} (hlam : lamTilde ∈ normalConeAt 0 ex1SetK1) :
    ¬ IsCompatibleMultiplier exProj1 !₂[α, 0] lamTilde := by
  rw [normalConeAt_zero_ex1SetK1, Set.mem_ofPred] at hlam
  rw [isCompatibleMultiplier_iff]
  intro heq
  have hmem_lhs : !₂[(1 : ℝ), 0] ∈ orthKer lamTilde ⊓ exProj1.range.topologicalClosure := by
    rw [Submodule.mem_inf, mem_orthKer_iff, mem_topologicalClosure_range_exProj1_iff, inner_fin2,
      hlam.1]
    simp
  rw [heq, Submodule.mem_inf, mem_orthKer_iff, inner_fin2] at hmem_lhs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    mul_zero, add_zero] at hmem_lhs
  exact hα hmem_lhs.1

/-- No normal vector `lamTilde ∈ normalConeAt 0 ex1SetK1` satisfies the consistency condition
`IsConsistentMultiplier` with `(α, 0)` for any `ζ₀`. -/
theorem not_isConsistentMultiplier_ex1SetK1 (α : ℝ)
    {lamTilde ζ₀ : EuclideanSpace ℝ (Fin 2)} (hlam : lamTilde ∈ normalConeAt 0 ex1SetK1) :
    ¬ IsConsistentMultiplier exProj1 !₂[α, 0] lamTilde ζ₀ := by
  rw [normalConeAt_zero_ex1SetK1, Set.mem_ofPred] at hlam
  rw [isConsistentMultiplier_iff, mem_topologicalClosure_range_exProj1_iff, inner_fin2, hlam.1]
  rintro ⟨hζ1, hpos, _⟩
  rw [hζ1] at hpos; linarith

/-- Literal set-difference `ex1SetK1 \ {ζ | ζ 0 - ζ 1 ≤ 0}` written in the text before Figure 1. -/
def ex1SetK2Literal : Set (EuclideanSpace ℝ (Fin 2)) := ex1SetK1 \ {ζ | ζ 0 - ζ 1 ≤ 0}

theorem ex1SetK2Literal_def : ex1SetK2Literal = ex1SetK1 \ {ζ | ζ 0 - ζ 1 ≤ 0} := by rfl

/-- Counterexample to the literal set-difference formula for `K₂`: `(0, 0) ∉ ex1SetK2Literal`,
`ex1SetK2Literal` is not closed, and the feasible preimage `exProj1 ⁻¹' ex1SetK2Literal` is
empty. -/
theorem not_isClosed_ex1SetK2Literal :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ ex1SetK2Literal ∧
      ¬ IsClosed ex1SetK2Literal ∧
      exProj1 ⁻¹' ex1SetK2Literal = ∅ := by
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ex1SetK2Literal := by simp [ex1SetK2Literal]
  refine ⟨h0_not, ?_, ?_⟩
  · intro hcl
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ t n • !₂[(1 : ℝ), 1 / 2]
    have hz_mem : ∀ n : ℕ, z n ∈ ex1SetK2Literal := fun n ↦ by
      have ht_pos : 0 < t n := by dsimp [t]; positivity
      have ht_le : t n ≤ 1 / 2 := by
        dsimp [t]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp only [ex1SetK2Literal, Set.mem_sdiff, mem_ex1SetK1_iff, Set.mem_ofPred, z,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
      exact ⟨by nlinarith, by linarith⟩
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      exact h1.congr fun n ↦ by push_cast; ring
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      simpa [z] using ht_lim.smul_const !₂[(1 : ℝ), 1 / 2]
    exact h0_not (hcl.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem))
  · ext x
    simp only [Set.mem_preimage, ex1SetK2Literal, Set.mem_sdiff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hx1
    have hx0 : x 0 = 0 := by
      have h : x ∈ exProj1 ⁻¹' ex1SetK1 := hx1
      rwa [preimage_exProj1_ex1SetK1, Set.mem_ofPred] at h
    simp [exProj1_apply, hx0]

/-- Closed convex cut disk `K₂ = {ζ ∈ ℝ² | (ζ 0)² + (ζ 1 - 1)² ≤ 1 ∧ ζ 0 - ζ 1 ≤ 0}` depicted in
Figure 1. -/
def ex1SetK2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ζ | (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1 ∧ ζ 0 - ζ 1 ≤ 0}

theorem ex1SetK2_def :
    ex1SetK2 = {ζ | (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1 ∧ ζ 0 - ζ 1 ≤ 0} := by rfl

@[simp]
theorem mem_ex1SetK2_iff {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ ex1SetK2 ↔ (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1 ∧ ζ 0 - ζ 1 ≤ 0 := by rfl

/-- Closedness and convexity of `ex1SetK2`. -/
theorem isClosed_and_convex_ex1SetK2 : IsClosed ex1SetK2 ∧ Convex ℝ ex1SetK2 := by
  let Ldiff : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have heq : ex1SetK2 = ex1SetK1 ∩ Ldiff ⁻¹' Iic 0 := by
    ext ζ; simp [ex1SetK2, Ldiff]
  rw [heq]
  exact ⟨isClosed_ex1SetK1.inter (isClosed_Iic.preimage Ldiff.continuous),
    convex_ex1SetK1.inter ((convex_Iic 0).linear_preimage Ldiff.toLinearMap)⟩

/-- Exact feasible set `exProj1 ⁻¹' ex1SetK2 = {x | x 0 = 0}`, global optimality of `(0, 0)`, and
essential Lagrange multiplier `(α, 0)` on `ex1SetK2`. -/
theorem feasible_minimizer_and_elm_ex1SetK2 (α : ℝ) :
    exProj1 ⁻¹' ex1SetK2 = {x | x 0 = 0} ∧
      IsModelGlobalMinimizer (ex1Obj α) exProj1 ex1SetK2 0 ∧
      IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 ex1SetK2 0 !₂[α, 0] := by
  have hsub : ex1SetK2 ⊆ ex1SetK1 := fun _ h ↦ h.1
  have hpre : exProj1 ⁻¹' ex1SetK2 = {x | x 0 = 0} := by
    apply Subset.antisymm
    · rw [← preimage_exProj1_ex1SetK1]; exact preimage_mono hsub
    · intro x hx; rw [Set.mem_ofPred] at hx; simp [exProj1_apply, hx]
  have hmin : IsModelGlobalMinimizer (ex1Obj α) exProj1 ex1SetK2 0 := by
    have hm1 := isModelGlobalMinimizer_iff.mp (isModelGlobalMinimizer_ex1SetK1 α)
    rw [isModelGlobalMinimizer_iff]
    exact ⟨by simp, fun x hx ↦ hm1.2 x (hsub hx)⟩
  have helm : IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 ex1SetK2 0 !₂[α, 0] := by
    have he1 := isEssentialLagrangeMultiplier_iff.mp (isEssentialLagrangeMultiplier_ex1SetK1 α)
    rw [isEssentialLagrangeMultiplier_iff]
    refine ⟨he1.1, he1.2.1, fun ζ hζ ↦ he1.2.2 ζ ?_⟩
    exact closure_mono (inter_subset_inter_left _ hsub) hζ
  exact ⟨hpre, hmin, helm⟩

/-- Exact normal cone `N(0, ex1SetK2) = {lam | 0 ≤ lam 0 ∧ lam 0 + lam 1 ≤ 0}` in the KKT sign
convention. -/
theorem normalConeAt_zero_ex1SetK2 :
    normalConeAt 0 ex1SetK2 = {lam | 0 ≤ lam 0 ∧ lam 0 + lam 1 ≤ 0} := by
  ext lam
  rw [mem_normalConeAt_iff, Set.mem_ofPred]
  constructor
  · intro h
    have h11 := h !₂[1, 1] (by simp [mem_ex1SetK2_iff])
    simp only [sub_zero, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one] at h11
    have hsum : lam 0 + lam 1 ≤ 0 := by linarith
    have hlam0 : 0 ≤ lam 0 := by
      by_contra hlt
      push Not at hlt
      let D : ℝ := 1 + |lam 1|
      have hD_pos : 0 < D := by dsimp [D]; positivity
      let s : ℝ := lam 0 / D
      have hs_neg : s < 0 := div_neg_of_neg_of_pos hlt hD_pos
      have hs_mem : !₂[(2 * s) / (1 + s ^ 2), (2 * s ^ 2) / (1 + s ^ 2)] ∈ ex1SetK2 := by
        refine ⟨circle_rat_mem_ex1SetK1 s, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h0_le : (2 * s) / (1 + s ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have h1_ge : 0 ≤ (2 * s ^ 2) / (1 + s ^ 2) := by positivity
        linarith
      have htest := h _ hs_mem
      simp only [sub_zero, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at htest
      have hdenom : 0 < 1 + s ^ 2 := by positivity
      have hquad : 0 ≤ -lam 0 * s - lam 1 * s ^ 2 := by
        have hmul : 0 ≤ (1 + s ^ 2) / 2 *
            (-(lam 0 * (2 * s / (1 + s ^ 2)) + lam 1 * (2 * s ^ 2 / (1 + s ^ 2)))) :=
          mul_nonneg (by positivity) htest
        have hrew : (1 + s ^ 2) / 2 *
            (-(lam 0 * (2 * s / (1 + s ^ 2)) + lam 1 * (2 * s ^ 2 / (1 + s ^ 2)))) =
            -lam 0 * s - lam 1 * s ^ 2 := by
          field_simp [hdenom.ne']; ring
        linarith
      have habs : lam 1 * s ≤ |lam 1| * (-s) := by
        have h1 := le_abs_self (lam 1 * s)
        rw [abs_mul, abs_of_neg hs_neg] at h1
        exact h1
      have hinner_pos : 0 < -lam 0 - lam 1 * s := by
        have heq : -lam 0 - |lam 1| * (-s) = (-lam 0) / D := by
          dsimp [s, D]; field_simp [hD_pos.ne']; ring
        have hpos : 0 < (-lam 0) / D := div_pos (neg_pos.mpr hlt) hD_pos
        linarith
      have hprod_neg : s * (-lam 0 - lam 1 * s) < 0 := mul_neg_of_neg_of_pos hs_neg hinner_pos
      nlinarith
    exact ⟨hlam0, hsum⟩
  · rintro ⟨h0, hsum⟩ ζ ⟨hζ1, hζ2⟩
    have hζ1_nonneg : 0 ≤ ζ 1 := by nlinarith [sq_nonneg (ζ 0), sq_nonneg (ζ 1)]
    rw [sub_zero, inner_fin2]
    have hid : -(lam 0 * ζ 0 + lam 1 * ζ 1) =
        lam 0 * (ζ 1 - ζ 0) + (-(lam 0 + lam 1)) * ζ 1 := by ring
    rw [hid]
    nlinarith

/-- Counterexample to the sign slip in the normal-cone formula on `ex1SetK2`: for `α = 1` and
`lam₂ = 0 ∈ [-1, 0]`, `(1, 0)` is not a proper Lagrange multiplier on `ex1SetK2` because
`(1, 1) ∈ ex1SetK2` violates `-⟪(1, 0), (1, 1)⟫ ≥ 0`. -/
theorem not_isProperLagrangeMultiplier_ex1SetK2_one_zero :
    (0 : ℝ) ∈ Icc (-1 : ℝ) 0 ∧
      !₂[(1 : ℝ), 1] ∈ ex1SetK2 ∧
      ¬ IsProperLagrangeMultiplier (ex1Obj 1) exProj1 ex1SetK2 0 !₂[(1 : ℝ), 0] := by
  refine ⟨⟨by norm_num, le_rfl⟩, by simp [mem_ex1SetK2_iff], ?_⟩
  rw [isProperLagrangeMultiplier_iff]
  rintro ⟨_, hcomp⟩
  have h11 := hcomp !₂[1, 1] (by simp [mem_ex1SetK2_iff])
  simp only [exProj1_apply, PiLp.zero_apply, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, one_mul, zero_mul, add_zero] at h11
  linarith

/-- Non-existence of proper Lagrange multipliers on `ex1SetK2` at `0` when `α < 0`. -/
theorem not_exists_isProperLagrangeMultiplier_ex1SetK2 {α : ℝ} (hα : α < 0) :
    ¬ ∃ lamBar, IsProperLagrangeMultiplier (ex1Obj α) exProj1 ex1SetK2 0 lamBar := by
  rintro ⟨lamBar, hkkt⟩
  obtain ⟨hstat, hcomp⟩ := isProperLagrangeMultiplier_iff.mp hkkt
  have h1 := hstat !₂[1, 0]
  rw [gradient_ex1Obj] at h1
  simp only [PiLp.zero_apply, zero_sub, exProj1_apply, inner_fin2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h1
  have hnorm : lamBar ∈ normalConeAt 0 ex1SetK2 := by
    rw [mem_normalConeAt_iff]; rw [exProj1.map_zero] at hcomp; exact hcomp
  rw [normalConeAt_zero_ex1SetK2, Set.mem_ofPred] at hnorm
  linarith [hnorm.1]

/-- Exact characterization of proper Lagrange multipliers on `ex1SetK2` at `0` when `0 ≤ α`:
`lamBar` is a proper Lagrange multiplier if and only if `lamBar 0 = α` and `lamBar 1 ≤ -α`. -/
theorem isProperLagrangeMultiplier_ex1SetK2_iff {α : ℝ} (hα : 0 ≤ α)
    (lamBar : EuclideanSpace ℝ (Fin 2)) :
    IsProperLagrangeMultiplier (ex1Obj α) exProj1 ex1SetK2 0 lamBar ↔
      lamBar 0 = α ∧ lamBar 1 ≤ -α := by
  rw [isProperLagrangeMultiplier_iff, gradient_ex1Obj]
  have hnorm_iff : (∀ ζ ∈ ex1SetK2, 0 ≤ -⟪lamBar, ζ - exProj1 0⟫_ℝ) ↔
      0 ≤ lamBar 0 ∧ lamBar 0 + lamBar 1 ≤ 0 := by
    have h0 : exProj1 0 = 0 := by simp
    simp_rw [h0, ← mem_normalConeAt_iff, normalConeAt_zero_ex1SetK2, Set.mem_ofPred]
  rw [hnorm_iff]
  constructor
  · rintro ⟨hstat, _, hsum⟩
    have h1 := hstat !₂[1, 0]
    simp only [PiLp.zero_apply, zero_sub, exProj1_apply, inner_fin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun v ↦ by simp [inner_fin2, h0], ⟨by linarith, by linarith⟩⟩

end ExampleOneDiskAndCutDisk

section ExampleTwoDiskAndHalfDisk

/-- Closed disk `K₃(r) = {ζ ∈ ℝ² | (ζ 0 - r)² + (ζ 1)² ≤ r²}` centered at `(r, 0)`. -/
def ex2SetK3 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {ζ | (ζ 0 - r) ^ 2 + (ζ 1) ^ 2 ≤ r ^ 2}

theorem ex2SetK3_def (r : ℝ) : ex2SetK3 r = {ζ | (ζ 0 - r) ^ 2 + (ζ 1) ^ 2 ≤ r ^ 2} := by rfl

@[simp]
theorem mem_ex2SetK3_iff {r : ℝ} {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ ex2SetK3 r ↔ (ζ 0 - r) ^ 2 + (ζ 1) ^ 2 ≤ r ^ 2 := by rfl

/-- Closed upper half-disk `K₄(r) = {ζ ∈ ℝ² | (ζ 0 - r)² + (ζ 1)² ≤ r² ∧ 0 ≤ ζ 1}`. -/
def ex2SetK4 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ζ | (ζ 0 - r) ^ 2 + (ζ 1) ^ 2 ≤ r ^ 2 ∧ 0 ≤ ζ 1}

theorem ex2SetK4_def (r : ℝ) :
    ex2SetK4 r = {ζ | (ζ 0 - r) ^ 2 + (ζ 1) ^ 2 ≤ r ^ 2 ∧ 0 ≤ ζ 1} := by rfl

@[simp]
theorem mem_ex2SetK4_iff {r : ℝ} {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ ex2SetK4 r ↔ (ζ 0 - r) ^ 2 + (ζ 1) ^ 2 ≤ r ^ 2 ∧ 0 ≤ ζ 1 := by rfl

/-- Boundary counterexample at `r = 0`: `ex2SetK3 0 = {0}`, every `(α, lam₂)` is a proper Lagrange
multiplier (refuting uniqueness at `r = 0`), and Robinson's condition fails. -/
theorem boundary_counterexample_ex2SetK3_zero (α : ℝ) :
    ex2SetK3 0 = {0} ∧
      (∀ lam₂ : ℝ, IsProperLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK3 0) 0 !₂[α, lam₂]) ∧
      ¬ IsRobinsonCondition exProj1 0 (ex2SetK3 0) := by
  have hK0 : ex2SetK3 0 = {0} := by
    ext ζ
    rw [mem_ex2SetK3_iff, Set.mem_singleton_iff]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    constructor
    · intro h
      exact ext_fin2 (by simpa using (by nlinarith [sq_nonneg (ζ 0), sq_nonneg (ζ 1)] : ζ 0 = 0))
        (by simpa using (by nlinarith [sq_nonneg (ζ 0), sq_nonneg (ζ 1)] : ζ 1 = 0))
    · rintro rfl; simp
  refine ⟨hK0, fun lam₂ ↦ ?_, ?_⟩
  · rw [hK0, isProperLagrangeMultiplier_iff, gradient_ex1Obj]
    refine ⟨fun v ↦ by simp [inner_fin2], fun ζ hζ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hζ
    subst hζ
    simp [inner_fin2]
  · rw [hK0, isRobinsonCondition_iff]
    intro hrob
    obtain ⟨v, t, ζ, _, hζ, heq⟩ := hrob !₂[0, 1]
    rw [Set.mem_singleton_iff] at hζ
    subst hζ
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    simp at h1

private lemma shifted_circle_rat_mem_ex2SetK3 {r : ℝ} (s : ℝ) :
    !₂[r + r * (1 - s ^ 2) / (1 + s ^ 2), r * (2 * s) / (1 + s ^ 2)] ∈ ex2SetK3 r := by
  rw [mem_ex2SetK3_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_sub_cancel_left]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have heq : (r * (1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + (r * (2 * s) / (1 + s ^ 2)) ^ 2 = r ^ 2 := by
    field_simp [hpos.ne']; ring
  linarith

/-- Feasible strip `{x | 0 ≤ x 0 ∧ x 0 ≤ 2 * r}`, global minimizer `(2r, 0)`, and essential
Lagrange multiplier `(α - 2r, 0)` on `ex2SetK3 r` for `0 ≤ r` and `2 * r < α`. -/
theorem feasible_minimizer_and_elm_ex2SetK3 {r α : ℝ} (hr : 0 ≤ r) (hα : 2 * r < α) :
    exProj1 ⁻¹' ex2SetK3 r = {x | 0 ≤ x 0 ∧ x 0 ≤ 2 * r} ∧
      IsModelGlobalMinimizer (ex1Obj α) exProj1 (ex2SetK3 r) !₂[2 * r, 0] ∧
      IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK3 r) !₂[2 * r, 0]
        !₂[α - 2 * r, 0] := by
  have hpre : exProj1 ⁻¹' ex2SetK3 r = {x | 0 ≤ x 0 ∧ x 0 ≤ 2 * r} := by
    ext x
    simp only [Set.mem_preimage, exProj1_apply, mem_ex2SetK3_iff, Set.mem_ofPred,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    constructor
    · intro h
      have habs : |x 0 - r| ≤ r := by
        rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]; exact h
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    · rintro ⟨h0, h2r⟩; nlinarith
  have hmin : IsModelGlobalMinimizer (ex1Obj α) exProj1 (ex2SetK3 r) !₂[2 * r, 0] := by
    rw [isModelGlobalMinimizer_iff]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp only [exProj1_apply, mem_ex2SetK3_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith
    · have hx_bds : 0 ≤ x 0 ∧ x 0 ≤ 2 * r := by
        have hm : x ∈ exProj1 ⁻¹' ex2SetK3 r := hx
        rwa [hpre, Set.mem_ofPred] at hm
      simp only [ex1Obj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 1), hx_bds.2]
  have helm : IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK3 r) !₂[2 * r, 0]
      !₂[α - 2 * r, 0] := by
    rw [isEssentialLagrangeMultiplier_iff, mem_topologicalClosure_range_exProj1_iff,
      gradient_ex1Obj]
    refine ⟨by simp, fun v ↦ by simp [inner_fin2]; ring, fun ζ hζ ↦ ?_⟩
    have hcl_le : IsClosed {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 2 * r} :=
      isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
    have hsub : ex2SetK3 r ∩ (exProj1.range : Set _) ⊆ {z | z 0 ≤ 2 * r} := by
      rintro z ⟨hz, _⟩
      rw [mem_ex2SetK3_iff] at hz
      have habs : |z 0 - r| ≤ r := by
        rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
        nlinarith [sq_nonneg (z 1)]
      exact Set.mem_ofPred.mpr (by linarith [(abs_le.mp habs).2])
    have hζ0 : ζ 0 ≤ 2 * r := closure_minimal hsub hcl_le hζ
    simp only [exProj1_apply, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    nlinarith
  exact ⟨hpre, hmin, helm⟩

/-- Unique proper Lagrange multiplier `lamBar = (α - 2r, 0)` on `ex2SetK3 r` when `0 < r` and
`2 * r < α`. -/
theorem isProperLagrangeMultiplier_ex2SetK3_iff {r α : ℝ} (hr : 0 < r) (hα : 2 * r < α)
    (lamBar : EuclideanSpace ℝ (Fin 2)) :
    IsProperLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK3 r) !₂[2 * r, 0] lamBar ↔
      lamBar = !₂[α - 2 * r, 0] := by
  rw [isProperLagrangeMultiplier_iff, gradient_ex1Obj]
  constructor
  · rintro ⟨hstat, hcomp⟩
    have h0_eq : lamBar 0 = α - 2 * r := by
      have h1 := hstat !₂[1, 0]
      simp only [exProj1_apply, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h1
      linarith
    let s : ℝ := lamBar 1 / (2 * (α - 2 * r))
    have htest := hcomp _ (shifted_circle_rat_mem_ex2SetK3 (r := r) s)
    simp only [exProj1_apply, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at htest
    have hdenom : 0 < 1 + s ^ 2 := by positivity
    have hquad : 0 ≤ (α - 2 * r) * s ^ 2 - lamBar 1 * s := by
      have hmul : 0 ≤ (1 + s ^ 2) / (2 * r) *
          (-(lamBar 0 * (r + r * (1 - s ^ 2) / (1 + s ^ 2) - 2 * r) +
              lamBar 1 * (r * (2 * s) / (1 + s ^ 2)))) :=
        mul_nonneg (by positivity) htest
      have hrew : (1 + s ^ 2) / (2 * r) *
          (-(lamBar 0 * (r + r * (1 - s ^ 2) / (1 + s ^ 2) - 2 * r) +
              lamBar 1 * (r * (2 * s) / (1 + s ^ 2)))) =
          (α - 2 * r) * s ^ 2 - lamBar 1 * s := by
        rw [h0_eq]; field_simp [hdenom.ne', hr.ne']; ring
      linarith
    have hid : (α - 2 * r) * s ^ 2 - lamBar 1 * s = -((lamBar 1) ^ 2 / (4 * (α - 2 * r))) := by
      dsimp [s]
      have hα_ne : α - 2 * r ≠ 0 := by linarith
      field_simp [hα_ne]; ring
    rw [hid] at hquad
    have hsq_le : (lamBar 1) ^ 2 ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (lamBar 1) ^ 2 / (4 * (α - 2 * r)) := div_pos hlt (by linarith)
      linarith
    have h1_eq : lamBar 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    exact ext_fin2 (by simpa using h0_eq) (by simpa using h1_eq)
  · rintro rfl
    refine ⟨fun v ↦ by simp [inner_fin2]; ring, fun ζ hζ ↦ ?_⟩
    rw [mem_ex2SetK3_iff] at hζ
    have habs : |ζ 0 - r| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs]
      nlinarith [sq_nonneg (ζ 1)]
    have hζ0 : ζ 0 ≤ 2 * r := by linarith [(abs_le.mp habs).2]
    simp only [exProj1_apply, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    nlinarith

/-- Robinson's constraint qualification holds on `ex2SetK3 r` at `(2r, 0)` whenever `0 < r`. -/
theorem isRobinsonCondition_ex2SetK3 {r : ℝ} (hr : 0 < r) :
    IsRobinsonCondition exProj1 (exProj1 !₂[2 * r, 0]) (ex2SetK3 r) := by
  rw [isRobinsonCondition_iff]
  intro w
  rcases le_or_gt (w 1) 0 with hw1 | hw1
  · let t : ℝ := (-w 1) / r
    refine ⟨!₂[w 0 - t * r, 0], t, !₂[r, r], div_nonneg (by linarith) hr.le, ?_, ?_⟩
    · simp [mem_ex2SetK3_iff]
    · exact ext_fin2 (by simp [t]; ring) (by simp [t]; field_simp [hr.ne'])
  · let t : ℝ := w 1 / r
    refine ⟨!₂[w 0 - t * r, 0], t, !₂[r, -r], div_nonneg hw1.le hr.le, ?_, ?_⟩
    · simp [mem_ex2SetK3_iff]
    · exact ext_fin2 (by simp [t]; ring) (by simp [t]; field_simp [hr.ne'])

/-- Global optimality of `(2r, 0)`, essential Lagrange multiplier `(α - 2r, 0)`, non-unique proper
Lagrange multiplier ray `lamBar 0 = α - 2r ∧ lamBar 1 ≤ 0`, and failure of Robinson's condition on
the upper half-disk `ex2SetK4 r` for `0 < r` and `2 * r < α`. -/
theorem multiplier_and_robinson_ex2SetK4 {r α : ℝ} (hr : 0 < r) (hα : 2 * r < α) :
    IsModelGlobalMinimizer (ex1Obj α) exProj1 (ex2SetK4 r) !₂[2 * r, 0] ∧
      IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK4 r) !₂[2 * r, 0]
        !₂[α - 2 * r, 0] ∧
      (∀ lamBar : EuclideanSpace ℝ (Fin 2),
        IsProperLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK4 r) !₂[2 * r, 0] lamBar ↔
          lamBar 0 = α - 2 * r ∧ lamBar 1 ≤ 0) ∧
      ¬ IsRobinsonCondition exProj1 (exProj1 !₂[2 * r, 0]) (ex2SetK4 r) := by
  have hsub : ex2SetK4 r ⊆ ex2SetK3 r := fun _ h ↦ h.1
  obtain ⟨_, hmin3, helm3⟩ := feasible_minimizer_and_elm_ex2SetK3 hr.le hα
  have hmin4 : IsModelGlobalMinimizer (ex1Obj α) exProj1 (ex2SetK4 r) !₂[2 * r, 0] := by
    rw [isModelGlobalMinimizer_iff] at hmin3 ⊢
    exact ⟨⟨hmin3.1, by simp⟩, fun x hx ↦ hmin3.2 x (hsub hx)⟩
  have helm4 : IsEssentialLagrangeMultiplier (ex1Obj α) exProj1 (ex2SetK4 r) !₂[2 * r, 0]
      !₂[α - 2 * r, 0] := by
    rw [isEssentialLagrangeMultiplier_iff] at helm3 ⊢
    refine ⟨helm3.1, helm3.2.1, fun ζ hζ ↦ helm3.2.2 ζ ?_⟩
    exact closure_mono (inter_subset_inter_left _ hsub) hζ
  refine ⟨hmin4, helm4, fun lamBar ↦ ?_, ?_⟩
  · rw [isProperLagrangeMultiplier_iff, gradient_ex1Obj]
    constructor
    · rintro ⟨hstat, hcomp⟩
      have h0_eq : lamBar 0 = α - 2 * r := by
        have h1 := hstat !₂[1, 0]
        simp only [exProj1_apply, inner_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h1
        linarith
      refine ⟨h0_eq, ?_⟩
      by_contra hpos
      push Not at hpos
      let s : ℝ := lamBar 1 / (2 * (α - 2 * r))
      have hs_pos : 0 < s := div_pos hpos (by linarith)
      have hs_mem : !₂[r + r * (1 - s ^ 2) / (1 + s ^ 2), r * (2 * s) / (1 + s ^ 2)] ∈
          ex2SetK4 r :=
        ⟨shifted_circle_rat_mem_ex2SetK3 s, show 0 ≤ r * (2 * s) / (1 + s ^ 2) by positivity⟩
      have htest := hcomp _ hs_mem
      simp only [exProj1_apply, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at htest
      have hdenom : 0 < 1 + s ^ 2 := by positivity
      have hmul : 0 ≤ (1 + s ^ 2) / (2 * r) *
          (-(lamBar 0 * (r + r * (1 - s ^ 2) / (1 + s ^ 2) - 2 * r) +
              lamBar 1 * (r * (2 * s) / (1 + s ^ 2)))) :=
        mul_nonneg (by positivity) htest
      have hrew : (1 + s ^ 2) / (2 * r) *
          (-(lamBar 0 * (r + r * (1 - s ^ 2) / (1 + s ^ 2) - 2 * r) +
              lamBar 1 * (r * (2 * s) / (1 + s ^ 2)))) =
          -((lamBar 1) ^ 2 / (4 * (α - 2 * r))) := by
        rw [h0_eq]; dsimp [s]
        have hα_ne : α - 2 * r ≠ 0 := by linarith
        field_simp [hdenom.ne', hr.ne', hα_ne]; ring
      rw [hrew] at hmul
      have hneg : -((lamBar 1) ^ 2 / (4 * (α - 2 * r))) < 0 :=
        neg_lt_zero.mpr (div_pos (sq_pos_of_pos hpos) (by linarith))
      linarith
    · rintro ⟨h0_eq, h1_le⟩
      refine ⟨fun v ↦ by simp [inner_fin2, h0_eq]; ring, fun ζ ⟨hζ3, hζ1_nn⟩ ↦ ?_⟩
      have habs : |ζ 0 - r| ≤ r := by
        rw [← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs]
        nlinarith [sq_nonneg (ζ 1)]
      have hζ0 : ζ 0 ≤ 2 * r := by linarith [(abs_le.mp habs).2]
      simp only [exProj1_apply, inner_fin2, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, h0_eq]
      nlinarith
  · rw [isRobinsonCondition_iff]
    intro hrob
    obtain ⟨v, t, ζ, ht, ⟨_, hζ1⟩, heq⟩ := hrob !₂[0, 1]
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply, exProj1_apply,
      PiLp.smul_apply, smul_eq_mul, sub_zero] at h1
    nlinarith

end ExampleTwoDiskAndHalfDisk

end

end

end Papers.arxiv_2306_03261
