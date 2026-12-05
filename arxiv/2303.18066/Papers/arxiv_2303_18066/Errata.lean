module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Nurkanović, Jonathan Frey, Anton
   Pozharskiy, Moritz Diehl, "Finite Elements with Switch Detection for Direct Optimal Control
   of Nonsmooth Systems with Set-Valued Step Functions", arXiv:2303.18066,
   https://arxiv.org/abs/2303.18066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2303_18066.FilippovStepDCS

/-!
# Counterexamples and Refined Statements for arXiv:2303.18066v2

This module formalizes counterexamples (satisfying all standing assumptions of the paper) and
sharp amended formulations for three mathematical statements in Armin Nurkanović, Jonathan Frey,
Anton Pozharskiy, and Moritz Diehl, *"Finite Elements with Switch Detection for Direct Optimal
Control of Nonsmooth Systems with Set-Valued Step Functions"* (`arXiv:2303.18066v2`), under
standard Lean axioms. See `README.md` (`## Formalization Notes`) for detailed discussion.

## Main declarations

- **Proposition 2 (codimension-2 canopy vs. full Filippov convex hull)**:
  `quadrantSignMatrix`, `isCompleteSignPartition_quadrantSignMatrix`,
  `pssRegion_quadrantSignMatrix_nonempty`, `pssRegion_quadrantSignMatrix_pairwiseDisjoint`,
  `closure_pssRegion_quadrantSignMatrix`, `quadrantCanopyFields`,
  `prop3_codim2_counterexample`, `prop3_sharp_repair`.
- **Table I (union and set-difference multiplier formulas)**:
  `table1_union_counterexample`, `table1_sdiff_counterexample`.
- **Section IV.A (post-switch trajectory sign in Eq. (23))**:
  `errataOscillatorA2`, `paperOscillatorPrintedPost`, `errataOscillatorRepairedPost`,
  `section4a_printed_post_ne_ode`, `section4a_repaired_post_hasDerivAt`,
  `section4a_repaired_post_at_one`, `section4a_repaired_post_mem_region2`.

## Source correspondence

- `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`):
  - Section II.A, Proposition 2 (lines 337–342): `quadrantSignMatrix`,
    `isCompleteSignPartition_quadrantSignMatrix`, `quadrantCanopyFields`,
    `prop3_codim2_counterexample`, `prop3_sharp_repair`.
  - Section II.B, Table I (`\label{tab:step_summary}`, lines 458 and 461):
    `table1_union_counterexample`, `table1_sdiff_counterexample`.
  - Section IV.A, Eq. (23) (`\label{eq:ode_oscilator}`, line 781):
    `errataOscillatorA2`, `paperOscillatorPrintedPost`, `errataOscillatorRepairedPost`,
    `section4a_printed_post_ne_ode`, `section4a_repaired_post_hasDerivAt`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2303_18066

/-! ### 1. Proposition 2: Codimension-2 canopy vs. full Filippov convex hull -/

section Proposition3Erratum

private lemma signBool_true : signBool true = 1 := rfl

private lemma signBool_false : signBool false = -1 := rfl

private lemma mem_pssRegion_iff {E : Type*} {n_f n_c : ℕ}
    {S : Matrix (Fin n_f) (Fin n_c) ℝ} {c : E → (Fin n_c → ℝ)} {i : Fin n_f} {x : E} :
    x ∈ pssRegion S c i ↔ ∀ j ∈ activeSwitchIndices S i, 0 < S i j * c x j :=
  Iff.rfl

/-- Full four-quadrant sign matrix `S = [[1, 1], [1, -1], [-1, 1], [-1, -1]]` on `ℝ²`
partitioning `ℝ²` along the two coordinate axes `c(x) = (x₁, x₂)`. -/
def quadrantSignMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

/-- `quadrantSignMatrix` is a valid sign matrix defining a complete binary sign-tree partition. -/
theorem isCompleteSignPartition_quadrantSignMatrix :
    IsCompleteSignPartition quadrantSignMatrix := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun σ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [quadrantSignMatrix]
  · fin_cases i <;> exact ⟨0, by simp [quadrantSignMatrix]⟩
  · cases h0 : σ 0 <;> cases h1 : σ 1
    · refine ⟨3, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j <;> simp [quadrantSignMatrix, signBool_false, h0, h1]
      · fin_cases i <;> dsimp only at hi ⊢
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_false, h0] at h; norm_num at h
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_false, h0] at h; norm_num at h
        · have h := hi 1 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_false, h1] at h; norm_num at h
        · rfl
    · refine ⟨2, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j <;> simp [quadrantSignMatrix, signBool_false, signBool_true, h0, h1]
      · fin_cases i <;> dsimp only at hi ⊢
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_false, h0] at h; norm_num at h
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_false, h0] at h; norm_num at h
        · rfl
        · have h := hi 1 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_true, h1] at h; norm_num at h
    · refine ⟨1, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j <;> simp [quadrantSignMatrix, signBool_false, signBool_true, h0, h1]
      · fin_cases i <;> dsimp only at hi ⊢
        · have h := hi 1 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_false, h1] at h; norm_num at h
        · rfl
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_true, h0] at h; norm_num at h
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_true, h0] at h; norm_num at h
    · refine ⟨0, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j <;> simp [quadrantSignMatrix, signBool_true, h0, h1]
      · fin_cases i <;> dsimp only at hi ⊢
        · rfl
        · have h := hi 1 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_true, h1] at h; norm_num at h
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_true, h0] at h; norm_num at h
        · have h := hi 0 (by simp [quadrantSignMatrix])
          simp [quadrantSignMatrix, signBool_true, h0] at h; norm_num at h

/-- Every open quadrant `pssRegion quadrantSignMatrix id i` in `Fin 2 → ℝ` is nonempty. -/
theorem pssRegion_quadrantSignMatrix_nonempty (i : Fin 4) :
    (pssRegion quadrantSignMatrix id i).Nonempty := by
  refine ⟨![quadrantSignMatrix i 0, quadrantSignMatrix i 1], ?_⟩
  fin_cases i <;> simp [mem_pssRegion_iff, quadrantSignMatrix]

/-- The four open quadrants `pssRegion quadrantSignMatrix id i` are pairwise disjoint. -/
theorem pssRegion_quadrantSignMatrix_pairwiseDisjoint :
    Pairwise (Function.onFun Disjoint (pssRegion quadrantSignMatrix id)) := by
  intro i k hik
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro y hyi hyk
  fin_cases i <;> fin_cases k <;>
    simp_all [mem_pssRegion_iff, quadrantSignMatrix, Fin.forall_fin_two] <;>
    linarith

/-- The topological closure of each open quadrant `pssRegion quadrantSignMatrix id i` in `Fin 2 → ℝ`
equals the closed quadrant `{y | ∀ j ∈ activeSwitchIndices quadrantSignMatrix i,
0 ≤ quadrantSignMatrix i j * y j}`. -/
theorem closure_pssRegion_quadrantSignMatrix (i : Fin 4) :
    closure (pssRegion quadrantSignMatrix id i) =
      {y | ∀ j ∈ activeSwitchIndices quadrantSignMatrix i,
        0 ≤ quadrantSignMatrix i j * y j} := by
  have hopen : pssRegion quadrantSignMatrix id i =
      Set.pi Set.univ fun j : Fin 2 ↦
        if quadrantSignMatrix i j = 1 then Set.Ioi (0 : ℝ) else Set.Iio (0 : ℝ) := by
    ext y
    fin_cases i <;>
      simp [mem_pssRegion_iff, quadrantSignMatrix, Fin.forall_fin_two] <;>
      norm_num
  rw [hopen, closure_pi_set]
  ext y
  fin_cases i <;>
    simp [quadrantSignMatrix, Fin.forall_fin_two, closure_Ioi] <;>
    norm_num [closure_Iio]

/-- Four smooth constant vector fields on the four quadrants of `ℝ²` (`(1, 1)`, `(0, -1)`,
`(0, -1)`, and `(-1, 1)`), whose convex hull at the origin contains `(0, 1)` whereas their
rank-one step-multiplier canopy misses `(0, 1)`. -/
def quadrantCanopyFields : Fin 4 → (Fin 2 → ℝ) → Unit → (Fin 2 → ℝ) :=
  fun i _ _ ↦ (![![1, 1], ![0, -1], ![0, -1], ![-1, 1]] : Fin 4 → Fin 2 → ℝ) i

/-- **Counterexample to unconditional equality in Proposition 2 (`cdc2023_fesd_step.tex`,
lines 337–342)**: for the complete sign-matrix partition `quadrantSignMatrix` on `Fin 2 → ℝ` with
`c = id` and smooth quadrant fields `quadrantCanopyFields`, at the codimension-2 origin
`x = 0` (`c₁(0) = c₂(0) = 0`), the vector `![0, 1]` lies in `filippovSet`
(via `θ = ![1/2, 0, 0, 1/2]`) but does not lie in `stepFilippovSet`
(since `4 α₀ (1 - α₀) - 1 = -(2 α₀ - 1)² ≤ 0 < 1` for all `α ∈ [0, 1]²`). -/
theorem prop3_codim2_counterexample :
    (![0, 1] : Fin 2 → ℝ) ∈
        filippovSet quadrantCanopyFields (pssRegion quadrantSignMatrix id) 0 () ∧
      (![0, 1] : Fin 2 → ℝ) ∉
        stepFilippovSet quadrantSignMatrix quadrantCanopyFields id 0 () := by
  refine ⟨?_, ?_⟩
  · refine ⟨![1 / 2, 0, 0, 1 / 2], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]; norm_num
    · intro i hnotcl
      exfalso
      apply hnotcl
      rw [closure_pssRegion_quadrantSignMatrix i]
      intro j _
      simp
    · ext k
      rw [Fin.sum_univ_four]
      fin_cases k <;> norm_num [quadrantCanopyFields]
  · rintro ⟨α, _, hv⟩
    have hv0 := congr_fun hv 0
    have hv1 := congr_fun hv 1
    have hact : ∀ i : Fin 4, activeSwitchIndices quadrantSignMatrix i = Finset.univ := fun i ↦ by
      ext j; fin_cases i <;> fin_cases j <;> simp [quadrantSignMatrix]
    have h00 : quadrantSignMatrix 0 0 = 1 := rfl
    have h01 : quadrantSignMatrix 0 1 = 1 := rfl
    have h10 : quadrantSignMatrix 1 0 = 1 := rfl
    have h11 : quadrantSignMatrix 1 1 = -1 := rfl
    have h20 : quadrantSignMatrix 2 0 = -1 := rfl
    have h21 : quadrantSignMatrix 2 1 = 1 := rfl
    have h30 : quadrantSignMatrix 3 0 = -1 := rfl
    have h31 : quadrantSignMatrix 3 1 = -1 := rfl
    have hm0 : stepMultiplier quadrantSignMatrix α 0 = α 0 * α 1 := by
      rw [stepMultiplier_def, hact 0, Fin.prod_univ_two, h00, h01]; ring
    have hm1 : stepMultiplier quadrantSignMatrix α 1 = α 0 * (1 - α 1) := by
      rw [stepMultiplier_def, hact 1, Fin.prod_univ_two, h10, h11]; ring
    have hm2 : stepMultiplier quadrantSignMatrix α 2 = (1 - α 0) * α 1 := by
      rw [stepMultiplier_def, hact 2, Fin.prod_univ_two, h20, h21]; ring
    have hm3 : stepMultiplier quadrantSignMatrix α 3 = (1 - α 0) * (1 - α 1) := by
      rw [stepMultiplier_def, hact 3, Fin.prod_univ_two, h30, h31]; ring
    have hf0 : quadrantCanopyFields 0 0 () = ![1, 1] := rfl
    have hf1 : quadrantCanopyFields 1 0 () = ![0, -1] := rfl
    have hf2 : quadrantCanopyFields 2 0 () = ![0, -1] := rfl
    have hf3 : quadrantCanopyFields 3 0 () = ![-1, 1] := rfl
    rw [Fin.sum_univ_four, hm0, hm1, hm2, hm3, hf0, hf1, hf2, hf3] at hv0 hv1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
    have hα1 : α 1 = 1 - α 0 := by linarith
    rw [hα1] at hv1
    have hsq : 0 ≤ (2 * α 0 - 1) ^ 2 := sq_nonneg (2 * α 0 - 1)
    nlinarith

/-- **Sharp repair of Proposition 2**: for any complete binary sign-tree partition `S` whose
region closures are given by `{y | ∀ j ∈ 𝒞ᵢ, 0 ≤ S_{i,j} c_j(y)}`, the inclusion
`stepFilippovSet S f c x u ⊆ filippovSet f (pssRegion S c) x u` holds unconditionally, and
equality `filippovSet f (pssRegion S c) x u = stepFilippovSet S f c x u` holds at every point `x`
where at most one switching function vanishes (`Set.Subsingleton {j | c x j = 0}`). -/
theorem prop3_sharp_repair {E U V : Type*} [TopologicalSpace E]
    [AddCommMonoid V] [Module ℝ V] {n_f n_c : ℕ}
    {S : Matrix (Fin n_f) (Fin n_c) ℝ} (hS : IsCompleteSignPartition S)
    (f : Fin n_f → E → U → V) (c : E → (Fin n_c → ℝ)) (x : E) (u : U)
    (hcl : ∀ i, closure (pssRegion S c i) =
      {y | ∀ j ∈ activeSwitchIndices S i, 0 ≤ S i j * c y j}) :
    stepFilippovSet S f c x u ⊆ filippovSet f (pssRegion S c) x u ∧
      (Set.Subsingleton {j : Fin n_c | c x j = 0} →
        filippovSet f (pssRegion S c) x u = stepFilippovSet S f c x u) := by
  refine ⟨stepFilippovSet_subset_filippovSet hS f c x u fun i hnotcl ↦ ?_,
    fun hzero ↦ filippovSet_eq_stepFilippovSet_of_atMostOneZero hS f c x u hcl hzero⟩
  rw [hcl i] at hnotcl
  change ¬ ∀ j ∈ activeSwitchIndices S i, 0 ≤ S i j * c x j at hnotcl
  push Not at hnotcl
  exact hnotcl

end Proposition3Erratum

/-! ### 2. Table I: Union and set-difference multiplier formulas -/

section Table1Errata

/-- **Counterexample and sharp repair for Table I union (`cdc2023_fesd_step.tex`, line 458)**:
on `Fin 2 → ℝ` with `c = id`, at `x = ![1, 1]` in the nonempty open overlap
`{y | 0 < y 0} ∩ {y | 0 < y 1}`, the unique selector `α = ![1, 1] ∈ vecStepFun (id x)` gives
`α 0 + α 1 = 2 ∉ stepFun (max (id x 0) (id x 1)) = {1}`, whereas the inclusion-exclusion
expression `α 0 + α 1 - α 0 * α 1` lies in `stepFun (max (id x 0) (id x 1))`. -/
theorem table1_union_counterexample :
    let x : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1, 1]
    x ∈ ({y : Fin 2 → ℝ | 0 < y 0} ∩ {y : Fin 2 → ℝ | 0 < y 1}) ∧
      α ∈ vecStepFun (id x) ∧
      α 0 + α 1 = 2 ∧
      α 0 + α 1 ∉ stepFun (max (id x 0) (id x 1)) ∧
      α 0 + α 1 - α 0 * α 1 ∈ stepFun (max (id x 0) (id x 1)) := by
  dsimp only
  have hx0 : (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) 0 := by simp
  have hx1 : (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) 1 := by simp
  have hα : (![1, 1] : Fin 2 → ℝ) ∈ vecStepFun (id (![1, 1] : Fin 2 → ℝ)) := by
    intro j
    fin_cases j
    · exact (mem_stepFun_of_pos hx0).mpr rfl
    · exact (mem_stepFun_of_pos hx1).mpr rfl
  refine ⟨⟨hx0, hx1⟩, hα, by norm_num, ?_, table1_union_general (c := id) hα⟩
  have hmax : (0 : ℝ) < max (id (![1, 1] : Fin 2 → ℝ) 0) (id (![1, 1] : Fin 2 → ℝ) 1) := by
    simp
  rw [mem_stepFun_of_pos hmax]
  norm_num

/-- **Counterexample and sharp repair for Table I set difference (`cdc2023_fesd_step.tex`,
line 461)**: on `Fin 2 → ℝ` with `c = id`, at `x = ![-1, 1]` (where `c₁(x) < 0` and `c₂(x) > 0`,
witnessing `B ⊈ A`), the unique selector `α = ![0, 1] ∈ vecStepFun (id x)` gives
`α 0 - α 1 = -1 ∉ stepFun (min (id x 0) (-id x 1)) = {0}`, whereas
`α 0 - α 0 * α 1` lies in `stepFun (min (id x 0) (-id x 1))`. -/
theorem table1_sdiff_counterexample :
    let x : Fin 2 → ℝ := ![-1, 1]
    let α : Fin 2 → ℝ := ![0, 1]
    α ∈ vecStepFun (id x) ∧
      α 0 - α 1 = -1 ∧
      α 0 - α 1 ∉ stepFun (min (id x 0) (-id x 1)) ∧
      α 0 - α 0 * α 1 ∈ stepFun (min (id x 0) (-id x 1)) := by
  dsimp only
  have hx0 : (![-1, 1] : Fin 2 → ℝ) 0 < 0 := by simp
  have hx1 : (0 : ℝ) < (![-1, 1] : Fin 2 → ℝ) 1 := by simp
  have hα : (![0, 1] : Fin 2 → ℝ) ∈ vecStepFun (id (![-1, 1] : Fin 2 → ℝ)) := by
    intro j
    fin_cases j
    · exact (mem_stepFun_of_neg hx0).mpr rfl
    · exact (mem_stepFun_of_pos hx1).mpr rfl
  refine ⟨hα, by norm_num, ?_, (table1_sdiff_general (c := id) hα).2⟩
  have hmin : min (id (![-1, 1] : Fin 2 → ℝ) 0) (-id (![-1, 1] : Fin 2 → ℝ) 1) < 0 := by
    simp
  rw [mem_stepFun_of_neg hmin]
  norm_num

end Table1Errata

/-! ### 3. Section IV.A: Post-switch trajectory sign in Eq. (23) -/

section Section4AErratum

/-- Post-switch system matrix `A₂ = [[1, -2π], [2π, 1]]` in region `R₂ = {x | ‖x‖₂² > 1}`
of the spiral oscillator (`\label{eq:ode_oscilator}`, Section IV.A). -/
noncomputable def errataOscillatorA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -(2 * Real.pi)], ![2 * Real.pi, 1]]

/-- Post-switch trajectory printed in Section IV.A, Eq. (23) (`cdc2023_fesd_step.tex`, line 781)
with switching time `t_s = 1` and frequency `ω = 2π`, carrying a minus sign on the second
component. -/
noncomputable def paperOscillatorPrintedPost (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (t - 1) * Real.cos (2 * Real.pi * (t - 1)),
    -Real.exp (t - 1) * Real.sin (2 * Real.pi * (t - 1))]

/-- Repaired post-switch trajectory for `t ≥ t_s = 1` solving `\dot{x} = A₂ x` from
`x(1) = (1, 0)`, with a positive second component `+exp(t - 1) sin(2π(t - 1))`. -/
noncomputable def errataOscillatorRepairedPost (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (t - 1) * Real.cos (2 * Real.pi * (t - 1)),
    Real.exp (t - 1) * Real.sin (2 * Real.pi * (t - 1))]

/-- **Sharp repair for Section IV.A, Eq. (23) (line 781)**: for every `t : ℝ`,
`errataOscillatorRepairedPost` satisfies the post-switch linear ODE `\dot{x}(t) = A₂ x(t)`. -/
theorem section4a_repaired_post_hasDerivAt (t : ℝ) :
    HasDerivAt errataOscillatorRepairedPost
      (errataOscillatorA2 *ᵥ errataOscillatorRepairedPost t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 1)) (Real.exp (t - 1)) t := by
    simpa using hsub.exp
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - 1)) (2 * Real.pi) t := by
    simpa using hsub.const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * (s - 1)))
      (-Real.sin (2 * Real.pi * (t - 1)) * (2 * Real.pi)) t := harg.cos
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (s - 1)))
      (Real.cos (2 * Real.pi * (t - 1)) * (2 * Real.pi)) t := harg.sin
  fin_cases i
  · refine (hexp.mul hcos).congr_deriv ?_
    simp [errataOscillatorA2, errataOscillatorRepairedPost, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · refine (hexp.mul hsin).congr_deriv ?_
    simp [errataOscillatorA2, errataOscillatorRepairedPost, mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- **Discrepancy witness for Section IV.A, Eq. (23) (`cdc2023_fesd_step.tex`, line 781)**:
at `t = 5 / 4 > 1`, the first component of `paperOscillatorPrintedPost` fails the ODE
`\dot{x}(t) = A₂ x(t)` (its derivative equals `-2π exp(1/4)` whereas
`(A₂ x(5/4))₀ = +2π exp(1/4)`). -/
theorem section4a_printed_post_ne_ode :
    deriv (fun s ↦ paperOscillatorPrintedPost s 0) (5 / 4) ≠
      (errataOscillatorA2 *ᵥ paperOscillatorPrintedPost (5 / 4)) 0 := by
  have hd0 : HasDerivAt (fun s ↦ paperOscillatorPrintedPost s 0)
      ((errataOscillatorA2 *ᵥ errataOscillatorRepairedPost (5 / 4)) 0) (5 / 4) :=
    (hasDerivAt_pi.mp (section4a_repaired_post_hasDerivAt (5 / 4))) 0
  rw [hd0.deriv]
  have hang : 2 * Real.pi * ((5 : ℝ) / 4 - 1) = Real.pi / 2 := by ring
  have hval_rep : (errataOscillatorA2 *ᵥ errataOscillatorRepairedPost (5 / 4)) 0 =
      -(2 * Real.pi * Real.exp (1 / 4)) := by
    simp only [errataOscillatorA2, errataOscillatorRepairedPost, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hang,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hval_prt : (errataOscillatorA2 *ᵥ paperOscillatorPrintedPost (5 / 4)) 0 =
      2 * Real.pi * Real.exp (1 / 4) := by
    simp only [errataOscillatorA2, paperOscillatorPrintedPost, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hang,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  rw [hval_rep, hval_prt]
  intro heq
  have hzero : 4 * Real.pi * Real.exp (1 / 4) = 0 := by linarith
  have hne : 4 * Real.pi * Real.exp (1 / 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (Real.exp_ne_zero _)
  exact hne hzero

/-- `errataOscillatorRepairedPost` matches the switching point `x(1) = (1, 0)` at `t_s = 1`. -/
theorem section4a_repaired_post_at_one :
    errataOscillatorRepairedPost 1 = ![1, 0] := by
  ext i
  fin_cases i <;> simp [errataOscillatorRepairedPost]

/-- For every `t > 1`, `errataOscillatorRepairedPost t` lies strictly in the outer switching
region `R₂ = {x | ‖x‖₂² - 1 > 0}`. -/
theorem section4a_repaired_post_mem_region2 {t : ℝ} (ht : 1 < t) :
    0 < (∑ i : Fin 2, errataOscillatorRepairedPost t i ^ 2) - 1 := by
  rw [Fin.sum_univ_two]
  simp only [errataOscillatorRepairedPost, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htrig :
      (Real.exp (t - 1) * Real.cos (2 * Real.pi * (t - 1))) ^ 2 +
        (Real.exp (t - 1) * Real.sin (2 * Real.pi * (t - 1))) ^ 2 =
      Real.exp (t - 1) ^ 2 := by
    calc
      (Real.exp (t - 1) * Real.cos (2 * Real.pi * (t - 1))) ^ 2 +
          (Real.exp (t - 1) * Real.sin (2 * Real.pi * (t - 1))) ^ 2 =
        Real.exp (t - 1) ^ 2 *
          (Real.sin (2 * Real.pi * (t - 1)) ^ 2 + Real.cos (2 * Real.pi * (t - 1)) ^ 2) := by ring
      _ = Real.exp (t - 1) ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = Real.exp (t - 1) ^ 2 := mul_one _
  rw [htrig]
  have hexp_gt : 1 < Real.exp (t - 1) := Real.one_lt_exp_iff.mpr (sub_pos.mpr ht)
  nlinarith

end Section4AErratum

end Papers.arxiv_2303_18066
