module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08803.TreeAndPruning

/-!
# Bilinear Semi-Implicit Control, Sum-Based Pruning, and Cardinality Bounds

This module formalizes bilinear semi-implicit rollouts, the sum-based pruning property, repaired
tree-cardinality bounds for equispaced and two-control discrete systems, and counterexamples to the
unamended source bounds from Sections 5.4 and 7.1 of Gerhard Kirsten and Luca Saluzzi,
*A multilinear HJB-POD method for the optimal control of PDEs* (`arXiv:2305.08803v1`).

## Main declarations

- `bilinearSemiImplicitStep`, `bilinearSemiImplicitStep_eq_semiImplicitFullStep`,
  `stateRollout_bilinearSemiImplicitStep`, `isSemiImplicitFullSeq_bilinearRollout`,
  `norm_bilinearSemiImplicitStep_sub_le`: semi-implicit discretization `\eqref{bilinear_discrete}`
  and pairwise distance estimate `\eqref{dist_bilinear}`.
- `HasSumBasedPruning`, `bilinearEuclideanStep`, `bilinearTwoControls_exact_sumPruning`:
  sum-based pruning property (Definition 1, `\eqref{sum_prop}`) and exact coincidence for two
  discrete controls.
- `equispacedControlGrid`, `equispacedControlSet`, `controlSumSet`,
  `card_controlSumSet_equispaced_le`, `card_equispacedSumClasses_le`,
  `card_sumPrunedTree_le_of_equispaced`, `exists_equispaced_sumPrunedTree_card_le`: repaired
  Proposition 2 for equispaced `M`-control grids under `HasSumBasedPruning`.
- `bilinearTwoControls_hasSumBasedPruning`, `card_treeLevel_bilinearTwoControls_le`,
  `bilinearTwoControls_card_formula`, `card_fullTree_bilinearTwoControls_le`,
  `bilinearTwoControls_numerical_N80`: repaired Proposition 3 (`(N + 1)(N + 2) / 2`) and the
  `N = 80` tree cardinality check (`3321`).
- `bilinear_prop2_prop3_counterexample`, `nonEquispaced_sumClasses_counterexample`: genuine-carrier
  counterexamples refuting the unamended Propositions 2 and 3 and demonstrating necessity of
  equispaced control spacing for `M ≥ 3`.

## Source correspondence

- `KS_JSC.tex` lines 933–996 (Section 5.4: `\eqref{bilinear}`,
  `\eqref{bilinear_discrete}`, `\eqref{dist_bilinear}`, Definition 1 `\eqref{sum_prop}`,
  Propositions 2 & 3).
- `KS_JSC.tex` lines 1304–1306 (Section 7.1: numerical tree
  cardinality `3321` for `M = 2` controls).

## Formalization notes

- In `KS_JSC.tex` lines 970 and 983 (Propositions 2 & 3), the stated tree cardinality upper bounds
  `N(N - 1)/2 (M - 1) + N + 1` and `N(N + 1)/2 + 1` evaluate to `2` at `M = 2, N = 1`, whereas a 1D
  bilinear semi-implicit tree with `U = {-3, -1}` has `3` distinct nodes
  (`bilinear_prop2_prop3_counterexample`); for `M ≥ 3`, non-equispaced controls `{0, 1, 3}` at
  `N = 2` also yield `10 > 9` sum classes (`nonEquispaced_sumClasses_counterexample`). The sharp
  bounds `N(N + 1)/2 (M - 1) + N + 1` (equispaced `M` controls) and `(N + 1)(N + 2)/2` (`M = 2`,
  evaluating to `3321` at `N = 80` as reported in `KS_JSC.tex` line 1305) are proved.
-/

public section

namespace Papers.arxiv_2305_08803

open Finset Filter MeasureTheory PaperLib Set
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### 1. Bilinear Semi-Implicit Rollout and Sum-Based Pruning (Section 5.4) -/

section BilinearPruning

/-- Semi-implicit one-step update `(I - Δt L)⁻¹ ((1 + Δt u) z)` for the bilinear system
`ẏ = L y + u y` (`\eqref{bilinear_discrete}`, `KS_JSC.tex` line 942). -/
noncomputable def bilinearSemiImplicitStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (z : ι → ℝ) (u : ℝ) : ι → ℝ :=
  (1 - dt • L_mat)⁻¹ *ᵥ ((1 + dt * u) • z)

/-- Definitional expansion of `bilinearSemiImplicitStep`. -/
theorem bilinearSemiImplicitStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (z : ι → ℝ) (u : ℝ) :
    bilinearSemiImplicitStep dt L_mat z u =
      (1 - dt • L_mat)⁻¹ *ᵥ ((1 + dt * u) • z) := by rfl

@[simp, grind =]
theorem bilinearSemiImplicitStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (z : ι → ℝ) (u : ℝ) :
    bilinearSemiImplicitStep dt L_mat z u =
      (1 - dt • L_mat)⁻¹ *ᵥ ((1 + dt * u) • z) := by rfl

/-- `bilinearSemiImplicitStep` is the specialization of `semiImplicitFullStep` to the bilinear
reaction term `f_nl(y, u, s) = u • y`. -/
theorem bilinearSemiImplicitStep_eq_semiImplicitFullStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (s : ℝ) (z : ι → ℝ) (u : ℝ) :
    bilinearSemiImplicitStep dt L_mat z u =
      semiImplicitFullStep dt L_mat (fun y (v : ℝ) _ ↦ v • y) s z u := by
  rw [bilinearSemiImplicitStep_def, semiImplicitFullStep_def]
  congr 1; ext i; simp [add_mul, mul_assoc]

/-- Closed-form product rollout of `\eqref{bilinear_discrete}` (`KS_JSC.tex` line 942):
`y^n = (∏_{i=0}^{n-1} (1 + Δt u^i)) • ((I - Δt L)⁻¹ ^ n *ᵥ y₀)`. -/
theorem stateRollout_bilinearSemiImplicitStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : ι → ℝ) (u : ℕ → ℝ) (n : ℕ) :
    Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u n =
      (∏ i ∈ Finset.range n, (1 + dt * u i)) • (((1 - dt • L_mat)⁻¹ ^ n) *ᵥ y₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.stateRollout_succ, ih, bilinearSemiImplicitStep_apply, smul_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', Finset.prod_range_succ, mul_comm]

/-- When `1 - dt • L_mat` is invertible (`IsUnit`), the bilinear rollout solves the implicit
scheme `IsSemiImplicitFullSeq` (`\eqref{bilinear_discrete}`, `KS_JSC.tex` line 942). -/
theorem isSemiImplicitFullSeq_bilinearRollout {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} {L_mat : Matrix ι ι ℝ} (hUnit : IsUnit (1 - dt • L_mat))
    (y₀ : ι → ℝ) (u : ℕ → ℝ) (t_grid : ℕ → ℝ) (N_t : ℕ) :
    IsSemiImplicitFullSeq dt L_mat (fun y (v : ℝ) _ ↦ v • y) u t_grid N_t
      (Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u) := by
  rw [isSemiImplicitFullSeq_iff]
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set yk := Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u k
  set yk1 := Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u (k + 1)
  have hstep : (1 - dt • L_mat) *ᵥ yk1 = (1 + dt * u k) • yk := by
    simp only [yk, yk1, Dynamics.stateRollout_succ, bilinearSemiImplicitStep_apply,
      Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mulVec]
  ext i
  have hi := congr_fun hstep i
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hi ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Euclidean distance bound between two bilinear semi-implicit rollouts (`\eqref{dist_bilinear}`,
`KS_JSC.tex` line 947). -/
theorem norm_bilinearSemiImplicitStep_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : ι → ℝ) (u u_tilde : ℕ → ℝ) (n : ℕ) :
    ‖WithLp.toLp 2
        (Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u n -
          Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u_tilde n)‖ ≤
      ‖WithLp.toLp 2 (((1 - dt • L_mat)⁻¹ ^ n) *ᵥ y₀)‖ *
        |(∏ i ∈ Finset.range n, (1 + dt * u i)) -
          (∏ i ∈ Finset.range n, (1 + dt * u_tilde i))| := by
  rw [stateRollout_bilinearSemiImplicitStep, stateRollout_bilinearSemiImplicitStep, ← sub_smul]
  have hlin :
      WithLp.toLp 2
          (((∏ i ∈ Finset.range n, (1 + dt * u i)) -
              (∏ i ∈ Finset.range n, (1 + dt * u_tilde i))) •
            (((1 - dt • L_mat)⁻¹ ^ n) *ᵥ y₀)) =
        ((∏ i ∈ Finset.range n, (1 + dt * u i)) -
            (∏ i ∈ Finset.range n, (1 + dt * u_tilde i))) •
          WithLp.toLp 2 (((1 - dt • L_mat)⁻¹ ^ n) *ᵥ y₀) := rfl
  rw [hlin, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Sum-based pruning property (`\eqref{sum_prop}`, Definition 1, `KS_JSC.tex` lines 954–961):
whenever two length-`n` discrete control sequences in `U_fin` (`n ≤ N`) have equal sums, their
states at step `n` satisfy the first-order geometric pruning rule `‖y^n - ỹ^n‖ ≤ C * Δt^2`. -/
def HasSumBasedPruning {E : Type*} [SeminormedAddCommGroup E]
    (step : ℕ → E → ℝ → E) (x₀ : E) (U_fin : Finset ℝ) (N : ℕ) (dt C : ℝ) : Prop :=
  ∀ n ≤ N, ∀ u u_tilde : ℕ → ℝ,
    (∀ i < n, u i ∈ U_fin) → (∀ i < n, u_tilde i ∈ U_fin) →
    (∑ i ∈ Finset.range n, u i) = (∑ i ∈ Finset.range n, u_tilde i) →
    IsGeometricallyClose (geomPruningThreshold C dt)
      (Dynamics.stateRollout step x₀ u n) (Dynamics.stateRollout step x₀ u_tilde n)

/-- Definitional expansion of `HasSumBasedPruning`. -/
theorem hasSumBasedPruning_def {E : Type*} [SeminormedAddCommGroup E]
    (step : ℕ → E → ℝ → E) (x₀ : E) (U_fin : Finset ℝ) (N : ℕ) (dt C : ℝ) :
    HasSumBasedPruning step x₀ U_fin N dt C =
      (∀ n ≤ N, ∀ u u_tilde : ℕ → ℝ,
        (∀ i < n, u i ∈ U_fin) → (∀ i < n, u_tilde i ∈ U_fin) →
        (∑ i ∈ Finset.range n, u i) = (∑ i ∈ Finset.range n, u_tilde i) →
        IsGeometricallyClose (geomPruningThreshold C dt)
          (Dynamics.stateRollout step x₀ u n) (Dynamics.stateRollout step x₀ u_tilde n)) := by
  rfl

@[simp, grind =]
theorem hasSumBasedPruning_iff {E : Type*} [SeminormedAddCommGroup E]
    {step : ℕ → E → ℝ → E} {x₀ : E} {U_fin : Finset ℝ} {N : ℕ} {dt C : ℝ} :
    HasSumBasedPruning step x₀ U_fin N dt C ↔
      ∀ n ≤ N, ∀ u u_tilde : ℕ → ℝ,
        (∀ i < n, u i ∈ U_fin) → (∀ i < n, u_tilde i ∈ U_fin) →
        (∑ i ∈ Finset.range n, u i) = (∑ i ∈ Finset.range n, u_tilde i) →
        IsGeometricallyClose (geomPruningThreshold C dt)
          (Dynamics.stateRollout step x₀ u n) (Dynamics.stateRollout step x₀ u_tilde n) := by
  rfl

/-- Bilinear semi-implicit one-step map on `EuclideanSpace ℝ ι`. -/
noncomputable def bilinearEuclideanStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (bilinearSemiImplicitStep dt L_mat z.ofLp u)

/-- Definitional expansion of `bilinearEuclideanStep`. -/
theorem bilinearEuclideanStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) :
    bilinearEuclideanStep dt L_mat z u =
      WithLp.toLp 2 (bilinearSemiImplicitStep dt L_mat z.ofLp u) := by rfl

@[simp, grind =]
theorem bilinearEuclideanStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) :
    bilinearEuclideanStep dt L_mat z u =
      WithLp.toLp 2 (bilinearSemiImplicitStep dt L_mat z.ofLp u) := by rfl

private lemma ofLp_stateRollout_bilinearEuclideanStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : ι → ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ bilinearEuclideanStep dt L_mat)
        (WithLp.toLp 2 y₀) u n).ofLp =
      Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_succ, bilinearEuclideanStep_apply,
      WithLp.ofLp_toLp, ih]

/-- Exact sum-based coincidence for the bilinear semi-implicit scheme with two discrete controls
`{u₁, u₂}` (`KS_JSC.tex` lines 988–994): equal control sums force `k₁ = k₂ ∨ u₁ = u₂` and hence
identical discrete states `y^n = ỹ^n`. -/
theorem bilinearTwoControls_exact_sumPruning {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : ι → ℝ) (u₁ u₂ : ℝ) (n : ℕ)
    {u u_tilde : ℕ → ℝ}
    (hu : ∀ i < n, u i ∈ ({u₁, u₂} : Finset ℝ))
    (hu_tilde : ∀ i < n, u_tilde i ∈ ({u₁, u₂} : Finset ℝ))
    (hsum : (∑ i ∈ Finset.range n, u i) = ∑ i ∈ Finset.range n, u_tilde i) :
    Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u n =
      Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ u_tilde n := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · refine Dynamics.stateRollout_congr_control fun i hi ↦ ?_
    have h1 : u i = u₁ := by simpa using hu i hi
    have h2 : u_tilde i = u₁ := by simpa using hu_tilde i hi
    rw [h1, h2]
  · rw [stateRollout_bilinearSemiImplicitStep, stateRollout_bilinearSemiImplicitStep]
    congr 1
    have hsplit : ∀ (w : ℕ → ℝ), (∀ i < n, w i ∈ ({u₁, u₂} : Finset ℝ)) →
        let S := (Finset.range n).filter fun i ↦ w i = u₁
        (∑ i ∈ Finset.range n, w i) =
            (S.card : ℝ) * u₁ + ((n - S.card : ℕ) : ℝ) * u₂ ∧
          (∏ i ∈ Finset.range n, (1 + dt * w i)) =
            (1 + dt * u₁) ^ S.card * (1 + dt * u₂) ^ (n - S.card) := by
      intro w hw
      classical
      set S := (Finset.range n).filter fun i ↦ w i = u₁
      set Sc := (Finset.range n).filter fun i ↦ w i ≠ u₁
      have hunion : S ∪ Sc = Finset.range n := Finset.filter_union_filter_not_eq _ _
      have hdisj : Disjoint S Sc := Finset.disjoint_filter_filter_not _ _ _
      have hcard : Sc.card = n - S.card := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_range] at this
        omega
      have hw_Sc : ∀ i ∈ Sc, w i = u₂ := by
        intro i hi
        have hir : i < n := Finset.mem_range.mp (Finset.mem_of_mem_filter i hi)
        have hne_i : w i ≠ u₁ := (Finset.mem_filter.mp hi).2
        rcases Finset.mem_insert.mp (hw i hir) with h | h
        · exact absurd h hne_i
        · exact Finset.mem_singleton.mp h
      refine ⟨?_, ?_⟩
      · rw [← hunion, Finset.sum_union hdisj]
        have hs₁ : ∑ i ∈ S, w i = (S.card : ℝ) * u₁ := by
          rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
            nsmul_eq_mul]
        have hs₂ : ∑ i ∈ Sc, w i = ((n - S.card : ℕ) : ℝ) * u₂ := by
          rw [Finset.sum_congr rfl hw_Sc, Finset.sum_const, nsmul_eq_mul, hcard]
        rw [hs₁, hs₂]
      · rw [← hunion, Finset.prod_union hdisj]
        have hp₁ : ∏ i ∈ S, (1 + dt * w i) = (1 + dt * u₁) ^ S.card := by
          rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
            Finset.prod_const]
        have hp₂ : ∏ i ∈ Sc, (1 + dt * w i) = (1 + dt * u₂) ^ (n - S.card) := by
          rw [Finset.prod_congr rfl fun i hi ↦ by rw [hw_Sc i hi], Finset.prod_const, hcard]
        rw [hp₁, hp₂]
    obtain ⟨hsu, hpu⟩ := hsplit u hu
    obtain ⟨hsut, hput⟩ := hsplit u_tilde hu_tilde
    set S := (Finset.range n).filter fun i ↦ u i = u₁
    set St := (Finset.range n).filter fun i ↦ u_tilde i = u₁
    have hS_le : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    have hSt_le : St.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    have heq_sum : (S.card : ℝ) * u₁ + ((n - S.card : ℕ) : ℝ) * u₂ =
        (St.card : ℝ) * u₁ + ((n - St.card : ℕ) : ℝ) * u₂ := by
      linarith
    rw [Nat.cast_sub hS_le, Nat.cast_sub hSt_le] at heq_sum
    have hmul : ((S.card : ℝ) - (St.card : ℝ)) * (u₁ - u₂) = 0 := by linarith
    have hcard_eq : S.card = St.card := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact Nat.cast_injective (sub_eq_zero.mp h)
      · exact absurd (sub_eq_zero.mp h) hne
    rw [hpu, hput, hcard_eq]

end BilinearPruning

/-! ### 2. Equispaced Control Grids and Repaired Proposition 2 (Section 5.4) -/

section EquispacedSumPruning

/-- Uniform `M`-point discrete control grid `j ↦ u₀ + j * du` (`KS_JSC.tex` line 970). -/
def equispacedControlGrid (u₀ du : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  u₀ + (j : ℝ) * du

/-- Definitional expansion of `equispacedControlGrid`. -/
theorem equispacedControlGrid_def (u₀ du : ℝ) (M : ℕ) (j : Fin M) :
    equispacedControlGrid u₀ du M j = u₀ + (j : ℝ) * du := by rfl

@[simp, grind =]
theorem equispacedControlGrid_apply (u₀ du : ℝ) (M : ℕ) (j : Fin M) :
    equispacedControlGrid u₀ du M j = u₀ + (j : ℝ) * du := by rfl

/-- Finite set of equispaced controls `{u₀ + j * du | j ∈ Fin M}`. -/
noncomputable def equispacedControlSet (u₀ du : ℝ) (M : ℕ) : Finset ℝ :=
  Finset.univ.image (equispacedControlGrid u₀ du M)

/-- Definitional expansion of `equispacedControlSet`. -/
theorem equispacedControlSet_def (u₀ du : ℝ) (M : ℕ) :
    equispacedControlSet u₀ du M = Finset.univ.image (equispacedControlGrid u₀ du M) := by rfl

@[simp, grind =]
theorem mem_equispacedControlSet_iff {u₀ du v : ℝ} {M : ℕ} :
    v ∈ equispacedControlSet u₀ du M ↔ ∃ j : Fin M, u₀ + (j : ℝ) * du = v := by
  simp [equispacedControlSet]

/-- Distinct control sums `∑_{i < n} u i` realized by length-`n` control sequences in `U_fin`. -/
noncomputable def controlSumSet (U_fin : Finset ℝ) (n : ℕ) : Finset ℝ :=
  (Fintype.piFinset fun _ : Fin n ↦ U_fin).image fun u ↦ ∑ i : Fin n, u i

/-- Definitional expansion of `controlSumSet`. -/
theorem controlSumSet_def (U_fin : Finset ℝ) (n : ℕ) :
    controlSumSet U_fin n =
      (Fintype.piFinset fun _ : Fin n ↦ U_fin).image fun u ↦ ∑ i : Fin n, u i := by rfl

/-- Membership in `controlSumSet U_fin n` characterizes sums `∑_{i < n} u i` of `U_fin`-valued
sequences. -/
theorem mem_controlSumSet_iff {U_fin : Finset ℝ} {n : ℕ} {s : ℝ} :
    s ∈ controlSumSet U_fin n ↔
      ∃ u : ℕ → ℝ, (∀ i < n, u i ∈ U_fin) ∧ (∑ i ∈ Finset.range n, u i) = s := by
  classical
  simp only [controlSumSet, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun i ↦ if hi : i < n then v ⟨i, hi⟩ else 0, fun i hi ↦ ?_, ?_⟩
    · simpa [hi] using hv ⟨i, hi⟩
    · rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i ↦ u i.1, fun i ↦ hu i.1 i.2, Fin.sum_univ_eq_sum_range u n⟩

/-- Monotonicity of `controlSumSet` with respect to inclusion of control alphabets. -/
theorem controlSumSet_mono {U₁ U₂ : Finset ℝ} (hU : U₁ ⊆ U₂) (n : ℕ) :
    controlSumSet U₁ n ⊆ controlSumSet U₂ n := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := mem_controlSumSet_iff.mp hs
  exact mem_controlSumSet_iff.mpr ⟨u, fun i hi ↦ hU (hu i hi), rfl⟩

/-- Every length-`n` sequence in `equispacedControlSet u₀ du M` has sum `n * u₀ + k * du` with
`0 ≤ k ≤ n * (M - 1)` (`KS_JSC.tex` line 970). -/
theorem sum_mem_equispacedControlSet {u₀ du : ℝ} {M n : ℕ} {u : ℕ → ℝ}
    (hu : ∀ i < n, u i ∈ equispacedControlSet u₀ du M) :
    ∃ k < n * (M - 1) + 1, (∑ i ∈ Finset.range n, u i) = (n : ℝ) * u₀ + (k : ℝ) * du := by
  classical
  cases n with
  | zero => exact ⟨0, by omega, by simp⟩
  | succ m =>
    obtain ⟨j₀, _⟩ := mem_equispacedControlSet_iff.mp (hu 0 (Nat.zero_lt_succ m))
    have hj : ∀ i < m + 1, ∃ j : Fin M, u₀ + (j : ℝ) * du = u i :=
      fun i hi ↦ mem_equispacedControlSet_iff.mp (hu i hi)
    let j : ℕ → Fin M := fun i ↦ if hi : i < m + 1 then (hj i hi).choose else j₀
    have hj_eq : ∀ i ∈ Finset.range (m + 1), u i = u₀ + ((j i : ℕ) : ℝ) * du := fun i hi ↦ by
      have hir : i < m + 1 := Finset.mem_range.mp hi
      simp only [j, hir, dite_true]
      exact (hj i hir).choose_spec.symm
    refine ⟨∑ i ∈ Finset.range (m + 1), (j i).1, ?_, ?_⟩
    · have hsum_le : ∑ i ∈ Finset.range (m + 1), (j i).1 ≤
          ∑ _i ∈ Finset.range (m + 1), (M - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (j i).2
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
      omega
    · rw [Finset.sum_congr rfl hj_eq, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]

/-- Level-`n` sum-class cardinality bound for an equispaced `M`-control grid:
`|(controlSumSet (equispacedControlSet u₀ du M) n)| ≤ n * (M - 1) + 1`. -/
theorem card_controlSumSet_equispaced_le (u₀ du : ℝ) (M n : ℕ) :
    (controlSumSet (equispacedControlSet u₀ du M) n).card ≤ n * (M - 1) + 1 := by
  have hsub : controlSumSet (equispacedControlSet u₀ du M) n ⊆
      (Finset.range (n * (M - 1) + 1)).image fun k : ℕ ↦ (n : ℝ) * u₀ + (k : ℝ) * du := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_controlSumSet_iff.mp hs
    obtain ⟨k, hk, hsum⟩ := sum_mem_equispacedControlSet hu
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hsum.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Repaired Proposition 2 (`KS_JSC.tex` line 970): across time levels `0 ≤ n ≤ N` on an equispaced
`M`-control grid, the number of distinct `(n, ∑_{i < n} u i)` sum classes is at most
`N * (N + 1) / 2 * (M - 1) + N + 1`. -/
theorem card_equispacedSumClasses_le (u₀ du : ℝ) (M N : ℕ) :
    ((Finset.range (N + 1)).sigma fun n ↦
        controlSumSet (equispacedControlSet u₀ du M) n).card ≤
      N * (N + 1) / 2 * (M - 1) + N + 1 := by
  rw [Finset.card_sigma]
  calc ∑ n ∈ Finset.range (N + 1), (controlSumSet (equispacedControlSet u₀ du M) n).card
      ≤ ∑ n ∈ Finset.range (N + 1), (n * (M - 1) + 1) :=
        Finset.sum_le_sum fun n _ ↦ card_controlSumSet_equispaced_le u₀ du M n
    _ = (∑ n ∈ Finset.range (N + 1), n) * (M - 1) + (N + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, Finset.sum_mul]
    _ = N * (N + 1) / 2 * (M - 1) + N + 1 := by
        rw [Finset.sum_range_id (N + 1), Nat.add_sub_cancel, Nat.mul_comm (N + 1) N, add_assoc]

/-- Sum-pruned tree cardinality bound (Repaired Proposition 2, `KS_JSC.tex` line 970): any pruned
level family `T_pruned` keeping at most one representative node per distinct sum class at each
level `n ≤ N` on an equispaced `M`-control grid has total level-sum and union cardinality at most
`N * (N + 1) / 2 * (M - 1) + N + 1`. -/
theorem card_sumPrunedTree_le_of_equispaced {E : Type*} [DecidableEq E]
    (u₀ du : ℝ) (M N : ℕ) (T_pruned : ℕ → Finset E)
    (hrep : ∀ n ≤ N, ∃ cls : E → ℝ,
      (∀ z ∈ T_pruned n, cls z ∈ controlSumSet (equispacedControlSet u₀ du M) n) ∧
        Set.InjOn cls (T_pruned n)) :
    (∑ n ∈ Finset.range (N + 1), (T_pruned n).card) ≤
        N * (N + 1) / 2 * (M - 1) + N + 1 ∧
      ((Finset.range (N + 1)).biUnion T_pruned).card ≤
        N * (N + 1) / 2 * (M - 1) + N + 1 := by
  have hsum : (∑ n ∈ Finset.range (N + 1), (T_pruned n).card) ≤
      N * (N + 1) / 2 * (M - 1) + N + 1 := by
    have hle : ∑ n ∈ Finset.range (N + 1), (T_pruned n).card ≤
        ∑ n ∈ Finset.range (N + 1), (controlSumSet (equispacedControlSet u₀ du M) n).card := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨cls, hmem, hinj⟩ := hrep n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      exact Finset.card_le_card_of_injOn cls hmem hinj
    have hsigma := card_equispacedSumClasses_le u₀ du M N
    rw [Finset.card_sigma] at hsigma
    exact hle.trans hsigma
  exact ⟨hsum, Finset.card_biUnion_le.trans hsum⟩

/-- Constructive Repaired Proposition 2 under `HasSumBasedPruning` (`KS_JSC.tex` line 970):
if `step` satisfies `HasSumBasedPruning` on `U_fin = equispacedControlSet u₀ du M` up to step `N`,
there exists a pruned tree `T_pruned n ⊆ treeLevel step x₀ U_fin n` retaining a geometrically
close representative within `geomPruningThreshold C dt` for every node of
`treeLevel step x₀ U_fin n` whose level-sum and union cardinalities are both at most
`N * (N + 1) / 2 * (M - 1) + N + 1`. -/
theorem exists_equispaced_sumPrunedTree_card_le {E : Type*} [SeminormedAddCommGroup E]
    [DecidableEq E] (step : ℕ → E → ℝ → E) (x₀ : E) (u₀ du : ℝ) (M N : ℕ) (dt C : ℝ)
    (hsum : HasSumBasedPruning step x₀ (equispacedControlSet u₀ du M) N dt C) :
    ∃ T_pruned : ℕ → Finset E,
      (∀ n ≤ N, T_pruned n ⊆ treeLevel step x₀ (equispacedControlSet u₀ du M) n) ∧
      (∀ n ≤ N, ∀ z ∈ treeLevel step x₀ (equispacedControlSet u₀ du M) n,
        ∃ z_tilde ∈ T_pruned n, IsGeometricallyClose (geomPruningThreshold C dt) z z_tilde) ∧
      (∀ n ≤ N, (T_pruned n).card ≤ n * (M - 1) + 1) ∧
      (∑ n ∈ Finset.range (N + 1), (T_pruned n).card) ≤ N * (N + 1) / 2 * (M - 1) + N + 1 ∧
      ((Finset.range (N + 1)).biUnion T_pruned).card ≤
        N * (N + 1) / 2 * (M - 1) + N + 1 := by
  classical
  let U_fin := equispacedControlSet u₀ du M
  let u_rep : ∀ n (s : ℝ), s ∈ controlSumSet U_fin n → ℕ → ℝ := fun n s hs ↦
    (mem_controlSumSet_iff.mp hs).choose
  have hu_rep_mem : ∀ n s (hs : s ∈ controlSumSet U_fin n) i, i < n → u_rep n s hs i ∈ U_fin :=
    fun n s hs ↦ (mem_controlSumSet_iff.mp hs).choose_spec.1
  have hu_rep_sum : ∀ n s (hs : s ∈ controlSumSet U_fin n),
      (∑ i ∈ Finset.range n, u_rep n s hs i) = s :=
    fun n s hs ↦ (mem_controlSumSet_iff.mp hs).choose_spec.2
  let T_pruned : ℕ → Finset E := fun n ↦
    (controlSumSet U_fin n).attach.image fun s ↦
      Dynamics.stateRollout step x₀ (u_rep n s.1 s.2) n
  have hsub : ∀ n ≤ N, T_pruned n ⊆ treeLevel step x₀ U_fin n := by
    intro n _ z hz
    simp only [T_pruned, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact (mem_treeLevel_iff_exists_rollout step x₀ U_fin n _).mpr
      ⟨u_rep n s hs, hu_rep_mem n s hs, rfl⟩
  have hclose : ∀ n ≤ N, ∀ z ∈ treeLevel step x₀ U_fin n,
      ∃ z_tilde ∈ T_pruned n, IsGeometricallyClose (geomPruningThreshold C dt) z z_tilde := by
    intro n hn z hz
    obtain ⟨u, hu, rfl⟩ := (mem_treeLevel_iff_exists_rollout step x₀ U_fin n z).mp hz
    have hs : (∑ i ∈ Finset.range n, u i) ∈ controlSumSet U_fin n :=
      mem_controlSumSet_iff.mpr ⟨u, hu, rfl⟩
    refine ⟨Dynamics.stateRollout step x₀ (u_rep n _ hs) n, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨_, hs⟩, Finset.mem_attach _ _, rfl⟩
    · exact (hasSumBasedPruning_iff.mp hsum) n hn u (u_rep n _ hs) hu (hu_rep_mem n _ hs)
        (hu_rep_sum n _ hs).symm
  have hcard_lvl : ∀ n ≤ N, (T_pruned n).card ≤ n * (M - 1) + 1 := fun n _ ↦ by
    refine Finset.card_image_le.trans ?_
    simpa [Finset.card_attach] using card_controlSumSet_equispaced_le u₀ du M n
  have hsum_lvl : (∑ n ∈ Finset.range (N + 1), (T_pruned n).card) ≤
      N * (N + 1) / 2 * (M - 1) + N + 1 := by
    have hle : ∑ n ∈ Finset.range (N + 1), (T_pruned n).card ≤
        ∑ n ∈ Finset.range (N + 1), (controlSumSet U_fin n).card :=
      Finset.sum_le_sum fun n _ ↦ Finset.card_image_le.trans (by simp)
    have hsigma := card_equispacedSumClasses_le u₀ du M N
    rw [Finset.card_sigma] at hsigma
    exact hle.trans hsigma
  exact ⟨T_pruned, hsub, hclose, hcard_lvl, hsum_lvl, Finset.card_biUnion_le.trans hsum_lvl⟩

end EquispacedSumPruning

/-! ### 3. Repaired Proposition 3 and Two-Control Bilinear Tree Cardinality -/

section TwoControlsCardinality

/-- Repaired Proposition 3, Part 1 (`KS_JSC.tex` line 983): the bilinear semi-implicit scheme on
`EuclideanSpace ℝ ι` with two controls `{u₁, u₂}` satisfies `HasSumBasedPruning` for every `C ≥ 0`
(since equal control sums yield identically equal states). -/
theorem bilinearTwoControls_hasSumBasedPruning {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : EuclideanSpace ℝ ι) (u₁ u₂ : ℝ) (N : ℕ)
    {C : ℝ} (hC : 0 ≤ C) :
    HasSumBasedPruning (fun _ ↦ bilinearEuclideanStep dt L_mat) y₀ {u₁, u₂} N dt C := by
  rw [hasSumBasedPruning_iff]
  intro n _ u u_tilde hu hu_tilde hsum
  have heq_ofLp := bilinearTwoControls_exact_sumPruning dt L_mat y₀.ofLp u₁ u₂ n hu hu_tilde hsum
  have hy : Dynamics.stateRollout (fun _ ↦ bilinearEuclideanStep dt L_mat) y₀ u n =
      Dynamics.stateRollout (fun _ ↦ bilinearEuclideanStep dt L_mat) y₀ u_tilde n := by
    apply (WithLp.ofLp_injective 2)
    have h1 := ofLp_stateRollout_bilinearEuclideanStep dt L_mat y₀.ofLp u n
    have h2 := ofLp_stateRollout_bilinearEuclideanStep dt L_mat y₀.ofLp u_tilde n
    rw [WithLp.toLp_ofLp] at h1 h2
    rw [h1, h2, heq_ofLp]
  rw [isGeometricallyClose_iff, hy, sub_self, norm_zero, geomPruningThreshold_apply]
  exact mul_nonneg hC (sq_nonneg dt)

/-- Level-`n` cardinality bound for the two-control bilinear semi-implicit tree (`KS_JSC.tex`
lines 983, 988–994):
`|(treeLevel (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ {u₁, u₂} n)| ≤ n + 1`. -/
theorem card_treeLevel_bilinearTwoControls_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : ι → ℝ) (u₁ u₂ : ℝ) (n : ℕ) :
    (treeLevel (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ {u₁, u₂} n).card ≤ n + 1 := by
  classical
  let ctrl : Fin (n + 1) → ℕ → ℝ := fun k i ↦ if i < k.1 then u₁ else u₂
  let φ : Fin (n + 1) → (ι → ℝ) := fun k ↦
    Dynamics.stateRollout (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ (ctrl k) n
  have hsub : treeLevel (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ {u₁, u₂} n ⊆
      Finset.univ.image φ := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := (mem_treeLevel_iff_exists_rollout _ y₀ {u₁, u₂} n z).mp hz
    let S := (Finset.range n).filter fun i ↦ u i = u₁
    let Sc := (Finset.range n).filter fun i ↦ u i ≠ u₁
    have hS_le : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    let k : Fin (n + 1) := ⟨S.card, Nat.lt_succ_of_le hS_le⟩
    have hunion : S ∪ Sc = Finset.range n := Finset.filter_union_filter_not_eq _ _
    have hdisj : Disjoint S Sc := Finset.disjoint_filter_filter_not _ _ _
    have hSc_card : Sc.card = n - S.card := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_range] at this
      omega
    have hu_Sc : ∀ i ∈ Sc, u i = u₂ := fun i hi ↦ by
      have hir : i < n := Finset.mem_range.mp (Finset.mem_of_mem_filter i hi)
      have hne : u i ≠ u₁ := (Finset.mem_filter.mp hi).2
      rcases Finset.mem_insert.mp (hu i hir) with h | h
      · exact absurd h hne
      · exact Finset.mem_singleton.mp h
    have hsum_u : ∑ i ∈ Finset.range n, u i =
        (S.card : ℝ) * u₁ + ((n - S.card : ℕ) : ℝ) * u₂ := by
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2),
        Finset.sum_congr rfl hu_Sc, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul, hSc_card]
    let A := (Finset.range n).filter fun i ↦ i < k.1
    let B := (Finset.range n).filter fun i ↦ ¬ i < k.1
    have hAB_union : A ∪ B = Finset.range n := Finset.filter_union_filter_not_eq _ _
    have hAB_disj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    have hA_eq : A = Finset.range S.card := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_range, k]; omega
    have hA_card : A.card = S.card := by rw [hA_eq, Finset.card_range]
    have hB_card : B.card = n - S.card := by
      have := Finset.card_union_of_disjoint hAB_disj
      rw [hAB_union, Finset.card_range, hA_card] at this
      omega
    have hsum_ctrl : ∑ i ∈ Finset.range n, ctrl k i =
        (S.card : ℝ) * u₁ + ((n - S.card : ℕ) : ℝ) * u₂ := by
      rw [← hAB_union, Finset.sum_union hAB_disj,
        Finset.sum_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_filter.mp hi).2 h),
        Finset.sum_congr rfl (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_filter.mp hi).2),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hA_card, hB_card]
    have hctrl_mem : ∀ i < n, ctrl k i ∈ ({u₁, u₂} : Finset ℝ) := fun i _ ↦ by
      dsimp only [ctrl]; split_ifs <;> simp
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
    exact (bilinearTwoControls_exact_sumPruning dt L_mat y₀ u₁ u₂ n hu hctrl_mem
      (hsum_u.trans hsum_ctrl.symm)).symm
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Exact combinatorial identity `N * (N + 1) / 2 + N + 1 = (N + 1) * (N + 2) / 2` reconciling
Repaired Proposition 2 (at `M = 2`) with Repaired Proposition 3. -/
theorem bilinearTwoControls_card_formula (N : ℕ) :
    N * (N + 1) / 2 + N + 1 = (N + 1) * (N + 2) / 2 := by
  have hmul : (N + 1) * (N + 2) = N * (N + 1) + 2 * (N + 1) := by ring
  rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2), add_assoc]

/-- Repaired Proposition 3, Part 2 (`KS_JSC.tex` line 983): the full two-control bilinear
semi-implicit tree across levels `0 ≤ n ≤ N` has cardinality at most `(N + 1) * (N + 2) / 2`. -/
theorem card_fullTree_bilinearTwoControls_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (L_mat : Matrix ι ι ℝ) (y₀ : ι → ℝ) (u₁ u₂ : ℝ) (N : ℕ) :
    (fullTree (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ {u₁, u₂} N).card ≤
      (N + 1) * (N + 2) / 2 := by
  rw [fullTree_def, ← bilinearTwoControls_card_formula]
  calc ((Finset.range (N + 1)).biUnion
          (treeLevel (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ {u₁, u₂})).card
      ≤ ∑ n ∈ Finset.range (N + 1),
          (treeLevel (fun _ ↦ bilinearSemiImplicitStep dt L_mat) y₀ {u₁, u₂} n).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.range (N + 1), (n + 1) :=
        Finset.sum_le_sum fun n _ ↦ card_treeLevel_bilinearTwoControls_le dt L_mat y₀ u₁ u₂ n
    _ = (∑ n ∈ Finset.range (N + 1), n) + (N + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ = N * (N + 1) / 2 + N + 1 := by
        rw [Finset.sum_range_id (N + 1), Nat.add_sub_cancel, Nat.mul_comm (N + 1) N, add_assoc]

/-- Verification of the numerical tree cardinality `3321` reported in `KS_JSC.tex` line 1305 at
`N = 80` for `M = 2` controls, matching the repaired bound `(80 + 1) * (80 + 2) / 2 = 3321`
(whereas source Proposition 3 gives `80 * 81 / 2 + 1 = 3241`). -/
theorem bilinearTwoControls_numerical_N80 :
    (80 + 1) * (80 + 2) / 2 = 3321 ∧ 80 * (80 + 1) / 2 + 1 = 3241 := by
  norm_num

end TwoControlsCardinality

/-! ### 4. Counterexamples to Source Propositions 2 and 3 -/

section Prop2Prop3Counterexamples

private lemma norm_toLp_fin1_sub (a b : ℝ) :
    ‖WithLp.toLp 2 ((fun _ : Fin 1 ↦ a) - (fun _ : Fin 1 ↦ b))‖ = |a - b| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Genuine-carrier counterexample to the unamended bounds of Propositions 2 & 3 (`KS_JSC.tex`
lines 970, 983): on `Fin 1 → ℝ` with `L_mat = 0`, `dt = 0.05`, `y₀ = fun _ ↦ 1`,
`U_fin = {-3, -1} = equispacedControlSet (-3) 2 2` (`M = 2`), and `N = 1`, `IsUnit (1 - dt • L_mat)`
and `HasSumBasedPruning` hold with strictly positive geometric pruning parameter `C = 1 > 0`
(`geomPruningThreshold 1 0.05 = 0.0025 > 0`), the full tree `{1, 0.85, 0.95}` has pairwise Euclidean
distances strictly exceeding `geomPruningThreshold 1 0.05` (so no two nodes can be merged), and its
cardinality `3` strictly exceeds both source bounds `N(N - 1)/2 * (M - 1) + N + 1 = 2` and
`N(N + 1)/2 + 1 = 2` (in both `ℕ` and `ℝ`). -/
theorem bilinear_prop2_prop3_counterexample :
    let L_mat : Matrix (Fin 1) (Fin 1) ℝ := 0
    let y₀ : Fin 1 → ℝ := fun _ ↦ 1
    let U_fin : Finset ℝ := {-3, -1}
    let z₁ := bilinearSemiImplicitStep 0.05 L_mat y₀ (-3)
    let z₂ := bilinearSemiImplicitStep 0.05 L_mat y₀ (-1)
    (0 : ℝ) < 1 ∧
      0 < geomPruningThreshold 1 0.05 ∧
      U_fin = equispacedControlSet (-3) 2 2 ∧
      IsUnit (1 - (0.05 : ℝ) • L_mat) ∧
      HasSumBasedPruning (fun _ ↦ bilinearEuclideanStep 0.05 L_mat)
        (WithLp.toLp 2 y₀) U_fin 1 0.05 0 ∧
      HasSumBasedPruning (fun _ ↦ bilinearEuclideanStep 0.05 L_mat)
        (WithLp.toLp 2 y₀) U_fin 1 0.05 1 ∧
      U_fin.card = 2 ∧
      (fullTree (fun _ ↦ bilinearSemiImplicitStep 0.05 L_mat) y₀ U_fin 1).card = 3 ∧
      geomPruningThreshold 1 0.05 < ‖WithLp.toLp 2 (y₀ - z₁)‖ ∧
      geomPruningThreshold 1 0.05 < ‖WithLp.toLp 2 (y₀ - z₂)‖ ∧
      geomPruningThreshold 1 0.05 < ‖WithLp.toLp 2 (z₁ - z₂)‖ ∧
      1 * (1 - 1) / 2 * (2 - 1) + 1 + 1 = 2 ∧
      1 * (1 + 1) / 2 + 1 = 2 ∧
      2 < 3 ∧
      ((1 : ℝ) * ((1 : ℝ) - 1) / 2 * ((2 : ℝ) - 1) + 1 + 1 = 2) ∧
      ((1 : ℝ) * ((1 : ℝ) + 1) / 2 + 1 = 2) ∧
      (2 : ℝ) < ((fullTree (fun _ ↦ bilinearSemiImplicitStep 0.05 L_mat) y₀ U_fin 1).card : ℝ) := by
  intro L_mat y₀ U_fin z₁ z₂
  have hC_pos : (0 : ℝ) < 1 := by norm_num
  have hthresh_val : geomPruningThreshold 1 0.05 = 0.0025 := by
    rw [geomPruningThreshold_apply]; norm_num
  have hthresh_pos : 0 < geomPruningThreshold 1 0.05 := by
    rw [hthresh_val]; norm_num
  have hU_eq : U_fin = equispacedControlSet (-3) 2 2 := by
    ext v
    rw [mem_equispacedControlSet_iff]
    simp only [U_fin, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; norm_num
      · right; norm_num
  have hmat_eq : (1 - (0.05 : ℝ) • L_mat) = 1 := by simp [L_mat]
  have hUnit : IsUnit (1 - (0.05 : ℝ) • L_mat) := by
    rw [hmat_eq]; exact isUnit_one
  have hU_card : U_fin.card = 2 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hstep : ∀ (z : Fin 1 → ℝ) (u : ℝ),
      bilinearSemiImplicitStep 0.05 L_mat z u = (1 + 0.05 * u) • z := fun z u ↦ by
    rw [bilinearSemiImplicitStep_apply, hmat_eq, inv_one, Matrix.one_mulVec]
  have hz₁_val : z₁ = fun _ ↦ 0.85 := by
    dsimp only [z₁]; rw [hstep]; ext _; simp [y₀]; norm_num
  have hz₂_val : z₂ = fun _ ↦ 0.95 := by
    dsimp only [z₂]; rw [hstep]; ext _; simp [y₀]; norm_num
  have hfull : fullTree (fun _ ↦ bilinearSemiImplicitStep 0.05 L_mat) y₀ U_fin 1 =
      {y₀, z₁, z₂} := by
    rw [fullTree_def]
    have hr : Finset.range (1 + 1) = {0, 1} := by decide
    rw [hr, Finset.biUnion_insert, Finset.singleton_biUnion, treeLevel_zero, treeLevel_succ,
      treeLevel_zero, Finset.singleton_biUnion]
    simp only [U_fin, Finset.image_insert, Finset.image_singleton]
    ext w
    simp [z₁, z₂]; tauto
  have hy0_ne1 : y₀ ≠ z₁ := fun h ↦ by
    have := congr_fun h 0; simp [y₀, hz₁_val] at this; norm_num at this
  have hy0_ne2 : y₀ ≠ z₂ := fun h ↦ by
    have := congr_fun h 0; simp [y₀, hz₂_val] at this; norm_num at this
  have hz1_ne2 : z₁ ≠ z₂ := fun h ↦ by
    have := congr_fun h 0; simp [hz₁_val, hz₂_val] at this; norm_num at this
  have hcard3 : ({y₀, z₁, z₂} : Finset (Fin 1 → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hz1_ne2
    · simp [hy0_ne1, hy0_ne2]
  have hcard_full :
      (fullTree (fun _ ↦ bilinearSemiImplicitStep 0.05 L_mat) y₀ U_fin 1).card = 3 :=
    hfull ▸ hcard3
  have hdist01 : geomPruningThreshold 1 0.05 < ‖WithLp.toLp 2 (y₀ - z₁)‖ := by
    rw [hthresh_val, hz₁_val]
    have hnorm : ‖WithLp.toLp 2 (y₀ - fun _ : Fin 1 ↦ (0.85 : ℝ))‖ = |(1 : ℝ) - 0.85| :=
      norm_toLp_fin1_sub 1 0.85
    rw [hnorm]; norm_num
  have hdist02 : geomPruningThreshold 1 0.05 < ‖WithLp.toLp 2 (y₀ - z₂)‖ := by
    rw [hthresh_val, hz₂_val]
    have hnorm : ‖WithLp.toLp 2 (y₀ - fun _ : Fin 1 ↦ (0.95 : ℝ))‖ = |(1 : ℝ) - 0.95| :=
      norm_toLp_fin1_sub 1 0.95
    rw [hnorm]; norm_num
  have hdist12 : geomPruningThreshold 1 0.05 < ‖WithLp.toLp 2 (z₁ - z₂)‖ := by
    rw [hthresh_val, hz₁_val, hz₂_val, norm_toLp_fin1_sub 0.85 0.95]
    norm_num
  have hcard_real :
      (2 : ℝ) <
        ((fullTree (fun _ ↦ bilinearSemiImplicitStep 0.05 L_mat) y₀ U_fin 1).card : ℝ) := by
    rw [hcard_full]; norm_num
  exact ⟨hC_pos, hthresh_pos, hU_eq, hUnit,
    bilinearTwoControls_hasSumBasedPruning 0.05 L_mat (WithLp.toLp 2 y₀) (-3) (-1) 1 le_rfl,
    bilinearTwoControls_hasSumBasedPruning 0.05 L_mat (WithLp.toLp 2 y₀) (-3) (-1) 1
      (by norm_num),
    hU_card, hcard_full, hdist01, hdist02, hdist12,
    by norm_num, by norm_num, by omega, by norm_num, by norm_num, hcard_real⟩

/-- Counterexample showing equispaced control spacing is necessary in Repaired Proposition 2 for
`M ≥ 3`: for `M = 3`, `N = 2`, and the non-equispaced set `U_fin = {0, 1, 3}`, there are
`1 + 3 + 6 = 10` distinct `(n, ∑_{i < n} u i)` sum classes across levels `n ≤ 2`, strictly
exceeding the equispaced bound `2 * (2 + 1) / 2 * (3 - 1) + 2 + 1 = 9` (in both `ℕ` and `ℝ`). -/
theorem nonEquispaced_sumClasses_counterexample :
    let U_fin : Finset ℝ := {0, 1, 3}
    U_fin.card = 3 ∧
      ((Finset.range (2 + 1)).sigma fun n ↦ controlSumSet U_fin n).card = 10 ∧
      2 * (2 + 1) / 2 * (3 - 1) + 2 + 1 = 9 ∧
      9 < 10 ∧
      ((2 : ℝ) * ((2 : ℝ) + 1) / 2 * ((3 : ℝ) - 1) + 2 + 1 = 9) ∧
      (9 : ℝ) < (((Finset.range (2 + 1)).sigma fun n ↦ controlSumSet U_fin n).card : ℝ) := by
  intro U_fin
  have hU_card : U_fin.card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have hs0 : controlSumSet U_fin 0 = {0} := by
    ext s; simp [mem_controlSumSet_iff, eq_comm]
  have hs1 : controlSumSet U_fin 1 = U_fin := by
    ext s
    rw [mem_controlSumSet_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu 0 (by omega)
    · intro hs; exact ⟨fun _ ↦ s, fun _ _ ↦ hs, by simp⟩
  have hs2 : controlSumSet U_fin 2 = {0, 1, 2, 3, 4, 6} := by
    ext s
    constructor
    · intro hs
      obtain ⟨u, hu, rfl⟩ := mem_controlSumSet_iff.mp hs
      have h0 : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 3 := by simpa [U_fin] using hu 0 (by omega)
      have h1 : u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 3 := by simpa [U_fin] using hu 1 (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        simp [h0, h1] <;> norm_num
    · intro hs
      have hpair : ∀ (a b s : ℝ), a ∈ U_fin → b ∈ U_fin → a + b = s →
          s ∈ controlSumSet U_fin 2 := by
        rintro a b s ha hb rfl
        refine mem_controlSumSet_iff.mpr ⟨fun i ↦ if i = 0 then a else b, fun i hi ↦ ?_, ?_⟩
        · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa using ha
          · simpa using hb
        · simp [Finset.sum_range_succ]
      have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6 := by simpa using hs
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpair 0 0 0 (by simp [U_fin]) (by simp [U_fin]) (by norm_num)
      · exact hpair 0 1 1 (by simp [U_fin]) (by simp [U_fin]) (by norm_num)
      · exact hpair 1 1 2 (by simp [U_fin]) (by simp [U_fin]) (by norm_num)
      · exact hpair 0 3 3 (by simp [U_fin]) (by simp [U_fin]) (by norm_num)
      · exact hpair 1 3 4 (by simp [U_fin]) (by simp [U_fin]) (by norm_num)
      · exact hpair 3 3 6 (by simp [U_fin]) (by simp [U_fin]) (by norm_num)
  have hc0 : (controlSumSet U_fin 0).card = 1 := by rw [hs0, Finset.card_singleton]
  have hc1 : (controlSumSet U_fin 1).card = 3 := by rw [hs1, hU_card]
  have hc2 : (controlSumSet U_fin 2).card = 6 := by
    rw [hs2, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have hsigma : ((Finset.range (2 + 1)).sigma fun n ↦ controlSumSet U_fin n).card = 10 := by
    rw [Finset.card_sigma, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2]
  have hsigma_real :
      (9 : ℝ) <
        (((Finset.range (2 + 1)).sigma fun n ↦ controlSumSet U_fin n).card : ℝ) := by
    rw [hsigma]; norm_num
  exact ⟨hU_card, hsigma, by norm_num, by omega, by norm_num, hsigma_real⟩

end Prop2Prop3Counterexamples

end Papers.arxiv_2305_08803
