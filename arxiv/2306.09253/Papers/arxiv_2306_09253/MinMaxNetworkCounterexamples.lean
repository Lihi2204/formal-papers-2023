module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09253.MinMaxConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Active-Constraint Counterexamples and Tangent-Subspace Witness for MinMax Networks

This module formalizes non-degenerate `N = 1` (`EuclideanSpace ℝ (Fin 2)` with homogeneous bias
coordinate `xMeas m 0 = 1`) concrete counterexamples and witnesses illustrating active edge
constraints in Section 3 (`\label{jndis}`, Theorem 2 `\label{th:1Dv2dis}`) of Lohmiller,
Gassert, and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2306_09253.minmax_constrained_equilibrium_nonzero_fderiv_counterexample`:
  shows in `N = 1` (`M = 4`, target `-|x'|`) that under active edge constraints ($\lambda_l < 0$),
  a unique constrained equilibrium with `‖paramContractionOp‖ ≤ 7 / 8 < 1` can have nonzero
  unconstrained gradient `fderiv`.
- `Papers.arxiv_2306_09253.minmax_constrained_lower_bound_fails_under_active_constraint`:
  shows in `N = 1` (`M = 4`) that under active edge constraints, distinct feasible configurations
  can collapse in one step despite full Theorem 2 two-sided singular-value bounds
  `σMin = 1 / 5 > 0` and `σMax = 99 / 100 < 1`.
- `Papers.arxiv_2306_09253.minmax_tangent_equilibrium_beyond_global_opNorm_witness`:
  non-degenerate `N = 1` (`M = 3`, 4-parameter) witness where
  `1 ≤ ‖paramContractionOp K xMeas α kStar‖` so global operator-norm convergence does not apply,
  yet tangent-subspace contraction holds with `σMax = 4 / 5 < 1` and drives active-constraint
  trajectories (`A = {l₁, l₂}`, `lam = -(1 / 16) * (5 / 8) ^ i < 0`) exponentially to the
  unique constrained equilibrium via `minmax_constrained_learning_convergence_of_tangent`.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section ActiveConstraintCounterexamples

private lemma sum_paramIdx_two_fin2_eq {K : Fin 1 → ℕ} (hK : K = ![2])
    (f : ParamIdx K 1 → ℝ) :
    let k₀ : Fin (K 0) := ⟨0, by rw [hK]; decide⟩
    let k₁ : Fin (K 0) := ⟨1, by rw [hK]; decide⟩
    (∑ p : ParamIdx K 1, f p) =
      f ⟨0, (k₀, 0)⟩ + f ⟨0, (k₀, 1)⟩ + f ⟨0, (k₁, 0)⟩ + f ⟨0, (k₁, 1)⟩ := by
  subst hK
  intro k₀ k₁
  have hk₁_ne : k₁ ≠ k₀ := Fin.ne_of_val_ne (by decide)
  have hk_univ : (Finset.univ : Finset (Fin (![2] 0))) = {k₀, k₁} := by
    ext k
    change (k : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) ↔
      (k : Fin 2) ∈ ({k₀, k₁} : Finset (Fin 2))
    fin_cases k <;> simp [k₀, k₁]
  rw [Fintype.sum_sigma, Fin.sum_univ_one]
  simp only [Fintype.sum_prod_type]
  rw [hk_univ, Finset.sum_pair hk₁_ne.symm, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private lemma inner_paramPack_fin2 {K : Fin 1 → ℕ} (hK : K = ![2])
    (k₀ k₁ : Fin (K 0)) (hk₀ : k₀.val = 0) (hk₁ : k₁.val = 1)
    (v : EuclideanSpace ℝ (ParamIdx K 1))
    (W : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2)) :
    ⟪v, paramPack W⟫ =
      paramUnpack v 0 k₀ 0 * W 0 k₀ 0 + paramUnpack v 0 k₀ 1 * W 0 k₀ 1 +
      paramUnpack v 0 k₁ 0 * W 0 k₁ 0 + paramUnpack v 0 k₁ 1 * W 0 k₁ 1 := by
  subst hK
  obtain rfl : k₀ = ⟨0, by decide⟩ := Fin.ext hk₀
  obtain rfl : k₁ = ⟨1, by decide⟩ := Fin.ext hk₁
  rw [PiLp.inner_apply, sum_paramIdx_two_fin2_eq rfl]
  simp only [RCLike.inner_apply, conj_trivial, paramPack_apply, paramUnpack_apply]
  ring

private lemma inner_fixedPieceUnconstrainedStep_eq {J M N : ℕ} (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (v u : EuclideanSpace ℝ (ParamIdx K N)) :
    ⟪v, fixedPieceUnconstrainedStep K xMeas yMeas α kStar u⟫ =
      ⟪v, u⟫ - ∑ m : Fin M,
        α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), u⟫ - yMeas m) *
          ⟪activationParamVec K (kStar m) (xMeas m), v⟫ := by
  rw [fixedPieceUnconstrainedStep_apply, inner_sub_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (activationParamVec K (kStar m) (xMeas m)) v]

private lemma lp_sum_apply_fin {M : ℕ} {ι : Type*}
    (f : Fin M → EuclideanSpace ℝ ι) (p : ι) :
    (∑ m : Fin M, f m) p = ∑ m : Fin M, f m p := by
  change WithLp.ofLp (∑ m : Fin M, f m) p = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma paramContractionOp_coord_one {M N : ℕ} (K : Fin 1 → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin 1) → Fin (K j))
    (v : EuclideanSpace ℝ (ParamIdx K N)) (p : ParamIdx K N) :
    (paramContractionOp K xMeas α kStar v) p =
      v p - ∑ m : Fin M, α m ^ 2 *
        ⟪xMeas m, paramUnpack v 0 (kStar m 0)⟫ *
          (if p.2.1 = kStar m p.1 then xMeas m p.2.2 else 0) := by
  rw [paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply_fin]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum, Fin.sum_univ_one,
    activationParamVec_apply]

private lemma fixedPieceUnconstrainedStep_coord {J M N : ℕ} (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j))
    (v : EuclideanSpace ℝ (ParamIdx K N)) (p : ParamIdx K N) :
    (fixedPieceUnconstrainedStep K xMeas yMeas α kStar v) p =
      v p - ∑ m : Fin M, α m ^ 2 *
        (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m) *
          (if p.2.1 = kStar m p.1 then xMeas m p.2.2 else 0) := by
  rw [fixedPieceUnconstrainedStep_apply, PiLp.sub_apply, lp_sum_apply_fin]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, activationParamVec_apply]

private lemma block2_quad_bounds (a b : ℝ) :
    (1 / 5 : ℝ) ^ 2 * (a ^ 2 + b ^ 2) ≤
      ((7 / 9 : ℝ) * a - (1 / 3 : ℝ) * b) ^ 2 + (-(1 / 3 : ℝ) * a + (4 / 9 : ℝ) * b) ^ 2 ∧
    ((7 / 9 : ℝ) * a - (1 / 3 : ℝ) * b) ^ 2 + (-(1 / 3 : ℝ) * a + (4 / 9 : ℝ) * b) ^ 2 ≤
      (99 / 100 : ℝ) ^ 2 * (a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_⟩
  · have h : 0 ≤ ((37 : ℝ) * a - (825 / 37 : ℝ) * b) ^ 2 + (64111 / 1369 : ℝ) * b ^ 2 := by
      positivity
    have hid :
        ((7 / 9 : ℝ) * a - (1 / 3 : ℝ) * b) ^ 2 + (-(1 / 3 : ℝ) * a + (4 / 9 : ℝ) * b) ^ 2 -
          (1 / 5 : ℝ) ^ 2 * (a ^ 2 + b ^ 2) =
        (1 / 2025 : ℝ) *
          (((37 : ℝ) * a - (825 / 37 : ℝ) * b) ^ 2 + (64111 / 1369 : ℝ) * b ^ 2) := by
      ring
    linarith
  · have h : 0 ≤ ((1 / 2 : ℝ) * a + (22 / 27 : ℝ) * b) ^ 2 +
        (11381 / 810000 : ℝ) * a ^ 2 + (54929 / 7290000 : ℝ) * b ^ 2 := by
      positivity
    have hid :
        (99 / 100 : ℝ) ^ 2 * (a ^ 2 + b ^ 2) -
          (((7 / 9 : ℝ) * a - (1 / 3 : ℝ) * b) ^ 2 +
            (-(1 / 3 : ℝ) * a + (4 / 9 : ℝ) * b) ^ 2) =
        ((1 / 2 : ℝ) * a + (22 / 27 : ℝ) * b) ^ 2 +
          (11381 / 810000 : ℝ) * a ^ 2 + (54929 / 7290000 : ℝ) * b ^ 2 := by
      ring
    linarith

private lemma neZero_fin1_two {K : Fin 1 → ℕ} (hK : K = ![2]) (j : Fin 1) : NeZero (K j) := by
  subst hK; fin_cases j; exact ⟨by decide⟩

private lemma kStar_lt2_split {K : Fin 1 → ℕ} (hK : K = ![2])
    (k₀ k₁ : Fin (K 0)) (hk₀ : k₀.val = 0) (hk₁ : k₁.val = 1)
    (kStar : Fin 4 → (j : Fin 1) → Fin (K j))
    (hkS : kStar = fun m j ↦ ⟨if m.val < 2 then 0 else 1, by
      fin_cases j; rw [hK]; dsimp; split_ifs <;> omega⟩) :
    kStar 0 0 = k₀ ∧ kStar 1 0 = k₀ ∧ kStar 2 0 = k₁ ∧ kStar 3 0 = k₁ := by
  subst hkS
  exact ⟨Fin.ext hk₀.symm, Fin.ext hk₀.symm, Fin.ext hk₁.symm, Fin.ext hk₁.symm⟩

/-- Non-degenerate `N = 1` (`xMeas m 0 = 1`, `M = 4`, target `-|x'|`) counterexample showing that
when edge constraints activate at the equilibrium, a constrained MinMax network can satisfy
`‖paramContractionOp K xMeas α kStar‖ ≤ 7 / 8 < 1` and have a unique constrained equilibrium
`WStar = fun _ _ ↦ !₂[-3 / 2, 0]` (`IsConstrainedMinMaxStep` with `A = Finset.univ`,
`lam = -1 / 64` on `m ∈ {0, 1}`, and `lam = -3 / 64` on `m ∈ {2, 3}`, all `< 0`), yet have
nonzero unconstrained fixed-piece gradient
`fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStar) ≠ 0` (`MinMaxNetworks.tex:472,
483`). -/
theorem minmax_constrained_equilibrium_nonzero_fderiv_counterexample :
    let K : Fin 1 → ℕ := ![2]
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), -2], WithLp.toLp 2 ![(1 : ℝ), 2],
        WithLp.toLp 2 ![(1 : ℝ), -1], WithLp.toLp 2 ![(1 : ℝ), 1]]
    let yMeas : Fin 4 → ℝ := ![-2, -2, -1, -1]
    let α : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let kStar : Fin 4 → (j : Fin 1) → Fin (K j) :=
      fun m j ↦ ⟨if m.val < 2 then 0 else 1, by fin_cases j; dsimp [K]; split_ifs <;> omega⟩
    let WStar : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(-3 / 2 : ℝ), 0]
    (∀ m : Fin 4, xMeas m 0 = 1) ∧
    (∀ m : Fin 4, yMeas m = -|xMeas m 1|) ∧
    ‖paramContractionOp K xMeas α kStar‖ ≤ 7 / 8 ∧
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar ∧
    (∃ (A : Finset (EdgeConstraintIdx K 4 kStar)) (lam : EdgeConstraintIdx K 4 kStar → ℝ),
      A = Finset.univ ∧ A.Nonempty ∧
      (∀ l : EdgeConstraintIdx K 4 kStar,
        lam l = if l.1.1.val < 2 then -1 / 64 else -3 / 64) ∧
      (∀ l ∈ A, lam l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
        (paramPack WStar) (paramPack WStar) A lam) ∧
    (∀ W' : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 W' W' →
      (∀ m : Fin 4, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      W' = WStar) ∧
    fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStar) ≠ 0 := by
  intro K kind xMeas yMeas α kStar WStar
  have : ∀ j, NeZero (K j) := neZero_fin1_two rfl
  let k₀ : Fin (K 0) := ⟨0, by decide⟩; let k₁ : Fin (K 0) := ⟨1, by decide⟩
  have hk₀_ne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by decide)
  obtain ⟨hkS0, hkS1, hkS2, hkS3⟩ := kStar_lt2_split rfl k₀ k₁ rfl rfl kStar rfl
  have hx0 : ∀ m : Fin 4, xMeas m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hy_abs : ∀ m : Fin 4, yMeas m = -|xMeas m 1| := fun m ↦ by
    fin_cases m <;> simp [xMeas, yMeas]
  have hop : ‖paramContractionOp K xMeas α kStar‖ ≤ 7 / 8 := by
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
    intro v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      sum_paramIdx_two_fin2_eq rfl, sum_paramIdx_two_fin2_eq rfl]
    simp only [Real.norm_eq_abs, sq_abs]
    have hv00 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₀, 0)⟩ =
        (7 / 8 : ℝ) * v ⟨0, (k₀, 0)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hv01 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₀, 1)⟩ =
        (1 / 2 : ℝ) * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hv10 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₁, 0)⟩ =
        (7 / 8 : ℝ) * v ⟨0, (k₁, 0)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne.symm, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hv11 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₁, 1)⟩ =
        (7 / 8 : ℝ) * v ⟨0, (k₁, 1)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne.symm, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hv00, hv01, hv10, hv11]
    have hsq_le :
        ((7 / 8 : ℝ) * v ⟨0, (k₀, 0)⟩) ^ 2 + ((1 / 2 : ℝ) * v ⟨0, (k₀, 1)⟩) ^ 2 +
          ((7 / 8 : ℝ) * v ⟨0, (k₁, 0)⟩) ^ 2 + ((7 / 8 : ℝ) * v ⟨0, (k₁, 1)⟩) ^ 2 ≤
        ((7 / 8 : ℝ) * Real.sqrt (v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
          v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) ^ 2 := by
      have hnn : 0 ≤ v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
          v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2 := by positivity
      conv_rhs => rw [mul_pow, Real.sq_sqrt hnn]
      nlinarith [sq_nonneg (v ⟨0, (k₀, 1)⟩)]
    calc Real.sqrt (((7 / 8 : ℝ) * v ⟨0, (k₀, 0)⟩) ^ 2 + ((1 / 2 : ℝ) * v ⟨0, (k₀, 1)⟩) ^ 2 +
            ((7 / 8 : ℝ) * v ⟨0, (k₁, 0)⟩) ^ 2 + ((7 / 8 : ℝ) * v ⟨0, (k₁, 1)⟩) ^ 2)
        ≤ Real.sqrt (((7 / 8 : ℝ) * Real.sqrt (v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
            v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (7 / 8 : ℝ) * Real.sqrt (v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
            v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2) :=
          Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  let l₀ : EdgeConstraintIdx K 4 kStar := ⟨(0, ⟨0, k₁⟩), by rw [hkS0]; exact hk₀_ne.symm⟩
  let l₁ : EdgeConstraintIdx K 4 kStar := ⟨(1, ⟨0, k₁⟩), by rw [hkS1]; exact hk₀_ne.symm⟩
  let l₂ : EdgeConstraintIdx K 4 kStar := ⟨(2, ⟨0, k₀⟩), by rw [hkS2]; exact hk₀_ne⟩
  let l₃ : EdgeConstraintIdx K 4 kStar := ⟨(3, ⟨0, k₀⟩), by rw [hkS3]; exact hk₀_ne⟩
  have hl_eq : ∀ l : EdgeConstraintIdx K 4 kStar,
      l = l₀ ∨ l = l₁ ∨ l = l₂ ∨ l = l₃ := fun ⟨⟨m, j, k⟩, hk⟩ ↦ by
    fin_cases m <;> fin_cases j <;> fin_cases k
    · exact absurd (Fin.ext rfl) hk
    · left; exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · exact absurd (Fin.ext rfl) hk
    · right; left; exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · right; right; left
      exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · exact absurd (Fin.ext rfl) hk
    · right; right; right
      exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · exact absurd (Fin.ext rfl) hk
  have hl_univ : (Finset.univ : Finset (EdgeConstraintIdx K 4 kStar)) = {l₀, l₁, l₂, l₃} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hl_eq l
  have hl0_not : l₀ ∉ ({l₁, l₂, l₃} : Finset _) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> have := congr_arg (fun l ↦ l.1.1) h <;> simp [l₀, l₁, l₂, l₃] at this
  have hl1_not : l₁ ∉ ({l₂, l₃} : Finset _) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have := congr_arg (fun l ↦ l.1.1) h <;> simp [l₁, l₂, l₃] at this
  have hl2_ne : l₂ ≠ l₃ := by
    intro h; have := congr_arg (fun l ↦ l.1.1) h; simp [l₂, l₃] at this
  let lam : EdgeConstraintIdx K 4 kStar → ℝ :=
    fun l ↦ if l.1.1.val < 2 then -1 / 64 else -3 / 64
  have hcs : IsConstrainedStep
      (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
        ((fun _ ↦ α) t) kStar v)
      (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
      (paramPack WStar) (paramPack WStar) Finset.univ lam := by
    refine (isConstrainedStep_iff ..).mpr
      ⟨?_, ?_, ?_, fun l _ ↦ by dsimp [lam]; split_ifs <;> norm_num,
        fun l hl ↦ absurd (Finset.mem_univ l) hl⟩
    · rw [hl_univ, Finset.sum_insert hl0_not, Finset.sum_insert hl1_not, Finset.sum_pair hl2_ne]
      let g := edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar
      let diff := paramPack WStar -
        (fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack WStar) +
          (lam l₀ • g 1 l₀ + (lam l₁ • g 1 l₁ + (lam l₂ • g 1 l₂ + lam l₃ • g 1 l₃))))
      suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx K 1), ⟪v, diff⟫ = 0 from
        sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
      intro v
      dsimp only [diff, g]
      rw [inner_sub_right, inner_add_right, inner_fixedPieceUnconstrainedStep_eq,
        inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₀) v,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁) v,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₂) v,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₃) v,
        inner_edgeConstraintNormal, inner_edgeConstraintNormal,
        inner_edgeConstraintNormal, inner_edgeConstraintNormal,
        Fin.sum_univ_four, inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v WStar]
      simp_rw [inner_activationParamVec_paramPack, inner_activationParamVec_eq_sum,
        Fin.sum_univ_one]
      simp [kind, xMeas, yMeas, α, hkS0, hkS1, hkS2, hkS3, lam, WStar, l₀, l₁, l₂, l₃, k₀, k₁,
        PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [isFeasibleState_iff]; intro l
      rw [add_zero, inner_edgeConstraintNormal_paramPack]
      rcases hl_eq l with rfl | rfl | rfl | rfl <;>
        (dsimp only [kind, l₀, l₁, l₂, l₃, Matrix.cons_val_zero, Matrix.cons_val_fin_one, WStar];
         simp)
    · intro l _
      rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      rcases hl_eq l with rfl | rfl | rfl | rfl <;>
        (dsimp only [kind, l₀, l₁, l₂, l₃, Matrix.cons_val_zero, Matrix.cons_val_fin_one, WStar];
         simp)
  have hstep : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar :=
    (isConstrainedMinMaxStep_iff ..).mpr ⟨Finset.univ, lam, hcs⟩
  have huniq : ∀ W' : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 W' W' →
      (∀ m : Fin 4, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      W' = WStar :=
    fun W' hstep' hfeas' ↦
      (exists_unique_constrained_minmax_equilibrium K kind xMeas yMeas α kStar
        (by norm_num) (by norm_num) hop).unique (y₁ := W') (y₂ := WStar)
        ⟨hstep', hfeas'⟩ ⟨hstep, isConstrainedMinMaxStep_implies_edgeStayFeasible hstep⟩
  have hfderiv_ne : fderiv ℝ (fixedPieceCost K xMeas yMeas α kStar) (paramPack WStar) ≠ 0 := by
    intro hzero
    have hfix := (fixedPieceUnconstrainedStep_eq_self_iff_fderiv_eq_zero K xMeas yMeas α kStar
      (paramPack WStar)).mpr hzero
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (ParamIdx K 1) ↦ v ⟨0, (k₀, 0)⟩) hfix
    rw [fixedPieceUnconstrainedStep_coord, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3] at hcoord
    simp_rw [inner_activationParamVec_paramPack] at hcoord
    simp [hk₀_ne, xMeas, yMeas, α, WStar, PiLp.inner_apply, Fin.sum_univ_two] at hcoord
    norm_num at hcoord
  exact ⟨hx0, hy_abs, hop, hstep, ⟨Finset.univ, lam, rfl, ⟨l₀, Finset.mem_univ l₀⟩,
    fun _ ↦ rfl, fun _ _ ↦ by dsimp [lam]; split_ifs <;> norm_num, hcs⟩, huniq, hfderiv_ne⟩

/-- Non-degenerate `N = 1` (`xMeas m 0 = 1`, `M = 4`) counterexample showing that when active
edge constraints engage (`IsConstrainedMinMaxStep` with `A = {l₁, l₃}`, `lam₁ = -5 / 6 < 0`,
`lam₂ = -11 / 36 < 0`), even when `paramContractionOp` satisfies full Theorem 2 two-sided bounds
`(1 / 5 : ℝ) * ‖v‖ ≤ ‖paramContractionOp K xMeas α kStar v‖` (`σMin = 1 / 5 > 0`) and
`‖paramContractionOp K xMeas α kStar‖ ≤ 99 / 100` (`σMax = 99 / 100 < 1`), two distinct
edge-feasible weight configurations `W₁₀ ≠ W₂₀` can collapse to the exact same `WNext` in one
step (`MinMaxNetworks.tex:432, 472`). -/
theorem minmax_constrained_lower_bound_fails_under_active_constraint :
    let K : Fin 1 → ℕ := ![2]
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), 2],
        WithLp.toLp 2 ![(1 : ℝ), -1], WithLp.toLp 2 ![(1 : ℝ), -2]]
    let yMeas : Fin 4 → ℝ := ![10, 10, 10, 10]
    let α : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 1 / 3]
    let kStar : Fin 4 → (j : Fin 1) → Fin (K j) :=
      fun m j ↦ ⟨if m.val < 2 then 0 else 1, by fin_cases j; dsimp [K]; split_ifs <;> omega⟩
    let W₁₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let W₂₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ k ↦ if k.val = 0 then WithLp.toLp 2 ![(-3 : ℝ), -7]
        else WithLp.toLp 2 ![(-3 : ℝ), 7]
    let WNext : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(20 / 9 : ℝ), 0]
    let l₁ : EdgeConstraintIdx K 4 kStar :=
      ⟨(1, ⟨0, ⟨1, by dsimp [K]; omega⟩⟩), by
        intro h; have := congr_arg Fin.val h; dsimp [kStar] at this; omega⟩
    let l₃ : EdgeConstraintIdx K 4 kStar :=
      ⟨(3, ⟨0, ⟨0, by dsimp [K]; omega⟩⟩), by
        intro h; have := congr_arg Fin.val h; dsimp [kStar] at this; omega⟩
    (∀ m : Fin 4, xMeas m 0 = 1) ∧
    ((∀ v : EuclideanSpace ℝ (ParamIdx K 1),
      (1 / 5 : ℝ) * ‖v‖ ≤ ‖paramContractionOp K xMeas α kStar v‖) ∧
      ‖paramContractionOp K xMeas α kStar‖ ≤ 99 / 100) ∧
    W₁₀ ≠ W₂₀ ∧
    ((∀ m : Fin 4, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W₁₀ j) (xMeas m) (kStar m j)) ∧
      (∀ m : Fin 4, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W₂₀ j) (xMeas m) (kStar m j))) ∧
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 W₁₀ WNext ∧
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 W₂₀ WNext ∧
    (∃ (A : Finset (EdgeConstraintIdx K 4 kStar))
        (lam₁ lam₂ : EdgeConstraintIdx K 4 kStar → ℝ),
      A = {l₁, l₃} ∧ A.Nonempty ∧
      (∀ l ∈ A, lam₁ l = -5 / 6 ∧ lam₁ l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
        (paramPack W₁₀) (paramPack WNext) A lam₁ ∧
      (∀ l ∈ A, lam₂ l = -11 / 36 ∧ lam₂ l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
        (paramPack W₂₀) (paramPack WNext) A lam₂) ∧
    ‖paramPack WNext - paramPack WNext‖ <
      (1 / 5 : ℝ) ^ 1 * ‖paramPack W₁₀ - paramPack W₂₀‖ := by
  intro K kind xMeas yMeas α kStar W₁₀ W₂₀ WNext l₁ l₃
  have : ∀ j, NeZero (K j) := neZero_fin1_two rfl
  let k₀ : Fin (K 0) := ⟨0, by decide⟩; let k₁ : Fin (K 0) := ⟨1, by decide⟩
  have hk₀_ne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by decide)
  obtain ⟨hkS0, hkS1, hkS2, hkS3⟩ := kStar_lt2_split rfl k₀ k₁ rfl rfl kStar rfl
  have hk_univ : (Finset.univ : Finset (Fin (K 0))) = {k₀, k₁} := by
    ext k; fin_cases k <;> simp [k₀, k₁]
  have hx0 : ∀ m : Fin 4, xMeas m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hnorm_bounds : ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
      (1 / 5 : ℝ) * ‖v‖ ≤ ‖paramContractionOp K xMeas α kStar v‖ ∧
      ‖paramContractionOp K xMeas α kStar v‖ ≤ (99 / 100 : ℝ) * ‖v‖ := by
    intro v
    have hv00 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₀, 0)⟩ =
        (7 / 9 : ℝ) * v ⟨0, (k₀, 0)⟩ - (1 / 3 : ℝ) * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hv01 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₀, 1)⟩ =
        -(1 / 3 : ℝ) * v ⟨0, (k₀, 0)⟩ + (4 / 9 : ℝ) * v ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hv10 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₁, 0)⟩ =
        (7 / 9 : ℝ) * v ⟨0, (k₁, 0)⟩ - (1 / 3 : ℝ) * (-v ⟨0, (k₁, 1)⟩) := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne.symm, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hv11 : (paramContractionOp K xMeas α kStar v) ⟨0, (k₁, 1)⟩ =
        -(-(1 / 3 : ℝ) * v ⟨0, (k₁, 0)⟩ + (4 / 9 : ℝ) * (-v ⟨0, (k₁, 1)⟩)) := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_four, hkS0, hkS1, hkS2, hkS3]
      simp [α, xMeas, hk₀_ne.symm, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hb0 := block2_quad_bounds (v ⟨0, (k₀, 0)⟩) (v ⟨0, (k₀, 1)⟩)
    have hb1 := block2_quad_bounds (v ⟨0, (k₁, 0)⟩) (-v ⟨0, (k₁, 1)⟩)
    simp only [neg_sq] at hb1
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      sum_paramIdx_two_fin2_eq rfl, sum_paramIdx_two_fin2_eq rfl]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hv00, hv01, hv10, hv11, neg_sq]
    have hnn : 0 ≤ v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
        v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2 := by positivity
    have hsq_lo :
        ((1 / 5 : ℝ) * Real.sqrt (v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
          v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) ^ 2 ≤
        ((7 / 9 : ℝ) * v ⟨0, (k₀, 0)⟩ - (1 / 3 : ℝ) * v ⟨0, (k₀, 1)⟩) ^ 2 +
          (-(1 / 3 : ℝ) * v ⟨0, (k₀, 0)⟩ + (4 / 9 : ℝ) * v ⟨0, (k₀, 1)⟩) ^ 2 +
          ((7 / 9 : ℝ) * v ⟨0, (k₁, 0)⟩ - (1 / 3 : ℝ) * (-v ⟨0, (k₁, 1)⟩)) ^ 2 +
          (-(1 / 3 : ℝ) * v ⟨0, (k₁, 0)⟩ + (4 / 9 : ℝ) * (-v ⟨0, (k₁, 1)⟩)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]; linarith [hb0.1, hb1.1]
    have hsq_hi :
        ((7 / 9 : ℝ) * v ⟨0, (k₀, 0)⟩ - (1 / 3 : ℝ) * v ⟨0, (k₀, 1)⟩) ^ 2 +
          (-(1 / 3 : ℝ) * v ⟨0, (k₀, 0)⟩ + (4 / 9 : ℝ) * v ⟨0, (k₀, 1)⟩) ^ 2 +
          ((7 / 9 : ℝ) * v ⟨0, (k₁, 0)⟩ - (1 / 3 : ℝ) * (-v ⟨0, (k₁, 1)⟩)) ^ 2 +
          (-(1 / 3 : ℝ) * v ⟨0, (k₁, 0)⟩ + (4 / 9 : ℝ) * (-v ⟨0, (k₁, 1)⟩)) ^ 2 ≤
        ((99 / 100 : ℝ) * Real.sqrt (v ⟨0, (k₀, 0)⟩ ^ 2 + v ⟨0, (k₀, 1)⟩ ^ 2 +
          v ⟨0, (k₁, 0)⟩ ^ 2 + v ⟨0, (k₁, 1)⟩ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]; linarith [hb0.2, hb1.2]
    refine ⟨?_, ?_⟩
    · calc (1 / 5 : ℝ) * Real.sqrt _
          = Real.sqrt (((1 / 5 : ℝ) * Real.sqrt _) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq_lo
    · calc Real.sqrt _
          ≤ Real.sqrt (((99 / 100 : ℝ) * Real.sqrt _) ^ 2) := Real.sqrt_le_sqrt hsq_hi
        _ = (99 / 100 : ℝ) * Real.sqrt _ :=
            Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hlower : ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
      (1 / 5 : ℝ) * ‖v‖ ≤ ‖paramContractionOp K xMeas α kStar v‖ :=
    fun v ↦ (hnorm_bounds v).1
  have hupper : ‖paramContractionOp K xMeas α kStar‖ ≤ 99 / 100 :=
    (ContinuousLinearMap.opNorm_le_iff (by norm_num)).mpr fun v ↦ (hnorm_bounds v).2
  have hne : W₁₀ ≠ W₂₀ := by
    intro h
    have h0 := congr_arg (fun W ↦ (W 0 k₀) 0) h
    simp [W₁₀, W₂₀, k₀] at h0
  have hfeas₁ : ∀ m : Fin 4, ∀ j : Fin 1,
      EdgeStayFeasible (kind j) (W₁₀ j) (xMeas m) (kStar m j) := fun m j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change EdgeStayFeasible .minNeuron (W₁₀ 0) (xMeas m) (kStar m 0)
    rw [edgeStayFeasible_min_iff]; intro k; simp [W₁₀]
  have hfeas₂ : ∀ m : Fin 4, ∀ j : Fin 1,
      EdgeStayFeasible (kind j) (W₂₀ j) (xMeas m) (kStar m j) := fun m j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change EdgeStayFeasible .minNeuron (W₂₀ 0) (xMeas m) (kStar m 0)
    rw [edgeStayFeasible_min_iff]; intro k
    have hk : k = k₀ ∨ k = k₁ := by simpa [hk_univ] using Finset.mem_univ k
    fin_cases m <;> rcases hk with rfl | rfl <;>
      simp [W₂₀, xMeas, hkS0, hkS1, hkS2, hkS3, k₀, k₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hl_ne : l₁ ≠ l₃ := by
    intro h; have := congr_arg (fun l ↦ l.1.1) h; simp [l₁, l₃] at this
  have hx0_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 0, w⟫ = w 0 + w 1 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hx1_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 1, w⟫ = w 0 + 2 * w 1 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hx2_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 2, w⟫ = w 0 - w 1 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hx3_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 3, w⟫ = w 0 - 2 * w 1 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hα_val : ∀ m : Fin 4, α m = 1 / 3 := fun m ↦ by fin_cases m <;> rfl
  have hy_val : ∀ m : Fin 4, yMeas m = 10 := fun m ↦ by fin_cases m <;> rfl
  have hgn1 : ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
      ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁, v⟫ =
        (paramUnpack v 0 k₀ 0 + 2 * paramUnpack v 0 k₀ 1) -
          (paramUnpack v 0 k₁ 0 + 2 * paramUnpack v 0 k₁ 1) := by
    intro v
    rw [inner_edgeConstraintNormal]
    change ⟪xMeas 1, paramUnpack v 0 (kStar 1 0)⟫ - ⟪xMeas 1, paramUnpack v 0 k₁⟫ = _
    rw [hkS1, hx1_eval, hx1_eval]
  have hgn3 : ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
      ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₃, v⟫ =
        (paramUnpack v 0 k₁ 0 - 2 * paramUnpack v 0 k₁ 1) -
          (paramUnpack v 0 k₀ 0 - 2 * paramUnpack v 0 k₀ 1) := by
    intro v
    rw [inner_edgeConstraintNormal]
    change ⟪xMeas 3, paramUnpack v 0 (kStar 3 0)⟫ - ⟪xMeas 3, paramUnpack v 0 k₀⟫ = _
    rw [hkS3, hx3_eval, hx3_eval]
  let lam₁ : EdgeConstraintIdx K 4 kStar → ℝ :=
    fun l ↦ if l ∈ ({l₁, l₃} : Finset _) then -5 / 6 else 0
  let lam₂ : EdgeConstraintIdx K 4 kStar → ℝ :=
    fun l ↦ if l ∈ ({l₁, l₃} : Finset _) then -11 / 36 else 0
  have hmk_step : ∀ (W₀ : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2)) (μ : ℝ),
      μ ≤ 0 →
      (∀ v : EuclideanSpace ℝ (ParamIdx K 1),
        ⟪v, paramPack WNext -
          (fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack W₀) +
            (μ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁ +
             μ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₃))⟫ = 0) →
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) 0
        (paramPack W₀) (paramPack WNext) {l₁, l₃}
        (fun l ↦ if l ∈ ({l₁, l₃} : Finset _) then μ else 0) := by
    intro W₀ μ hμ hinner
    refine (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hl1_eq : (if l₁ ∈ ({l₁, l₃} : Finset _) then μ else 0) = μ :=
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self l₁ {l₃}) h
      have hl3_eq : (if l₃ ∈ ({l₁, l₃} : Finset _) then μ else 0) = μ :=
        ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self l₃)) h
      rw [Finset.sum_pair hl_ne, hl1_eq, hl3_eq]
      set diff := paramPack WNext -
        (fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack W₀) +
          (μ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁ +
           μ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₃))
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
    · rw [isFeasibleState_iff]; intro l
      rw [add_zero, inner_edgeConstraintNormal_paramPack]
      rcases l with ⟨⟨m, j, k⟩, _⟩
      fin_cases m <;> fin_cases j <;> fin_cases k <;>
        (dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_fin_one, WNext]; simp)
    · intro l hl
      rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · dsimp only [kind, l₁, Matrix.cons_val_zero, Matrix.cons_val_fin_one, WNext]; simp
      · obtain rfl := Finset.mem_singleton.mp hl'
        dsimp only [kind, l₃, Matrix.cons_val_zero, Matrix.cons_val_fin_one, WNext]; simp
    · intro l hl; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; exact hμ
    · intro l hl; exact ite_eq_right_iff.mpr fun h ↦ absurd h hl
  have hWNext_0 : ∀ k : Fin (K 0), WNext 0 k 0 = 20 / 9 := fun _ ↦ rfl
  have hWNext_1 : ∀ k : Fin (K 0), WNext 0 k 1 = 0 := fun _ ↦ rfl
  have hW10_0 : ∀ k : Fin (K 0), W₁₀ 0 k 0 = 0 := fun _ ↦ rfl
  have hW10_1 : ∀ k : Fin (K 0), W₁₀ 0 k 1 = 0 := fun _ ↦ rfl
  have hW20_0 : W₂₀ 0 k₀ = WithLp.toLp 2 ![(-3 : ℝ), -7] := by
    dsimp only [W₂₀]
    exact ite_eq_left_iff.mpr (by dsimp only [k₀]; omega)
  have hW20_1 : W₂₀ 0 k₁ = WithLp.toLp 2 ![(-3 : ℝ), 7] := by
    dsimp only [W₂₀]
    exact ite_eq_right_iff.mpr (by dsimp only [k₁]; omega)
  have hW20_00 : W₂₀ 0 k₀ 0 = -3 := by rw [hW20_0]; rfl
  have hW20_01 : W₂₀ 0 k₀ 1 = -7 := by rw [hW20_0]; rfl
  have hW20_10 : W₂₀ 0 k₁ 0 = -3 := by rw [hW20_1]; rfl
  have hW20_11 : W₂₀ 0 k₁ 1 = 7 := by rw [hW20_1]; rfl
  have hcs₁ := hmk_step W₁₀ (-5 / 6) (by norm_num) fun v ↦ by
    rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁) v,
      real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₃) v,
      hgn1 v, hgn3 v, inner_fixedPieceUnconstrainedStep_eq, Fin.sum_univ_four,
      inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v WNext,
      inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v W₁₀]
    simp_rw [inner_activationParamVec_paramPack, inner_activationParamVec_eq_sum,
      Fin.sum_univ_one]
    rw [hkS0, hkS1, hkS2, hkS3, hx0_eval, hx1_eval, hx2_eval, hx3_eval,
      hx0_eval, hx1_eval, hx2_eval, hx3_eval, hα_val, hα_val, hα_val, hα_val,
      hy_val, hy_val, hy_val, hy_val,
      hWNext_0 k₀, hWNext_1 k₀, hW10_0 k₀, hW10_1 k₀]
    ring
  have hcs₂ := hmk_step W₂₀ (-11 / 36) (by norm_num) fun v ↦ by
    rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₁) v,
      real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 1 l₃) v,
      hgn1 v, hgn3 v, inner_fixedPieceUnconstrainedStep_eq, Fin.sum_univ_four,
      inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v WNext,
      inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v W₂₀]
    simp_rw [inner_activationParamVec_paramPack, inner_activationParamVec_eq_sum,
      Fin.sum_univ_one]
    rw [hkS0, hkS1, hkS2, hkS3, hx0_eval, hx1_eval, hx2_eval, hx3_eval,
      hx0_eval, hx1_eval, hx2_eval, hx3_eval, hα_val, hα_val, hα_val, hα_val,
      hy_val, hy_val, hy_val, hy_val,
      hWNext_0 k₀, hWNext_1 k₀, hW20_00, hW20_01, hW20_10, hW20_11]
    ring
  have hnorm_diff : 0 < ‖paramPack W₁₀ - paramPack W₂₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (by simpa using congr_arg paramUnpack h))
  refine ⟨hx0, ⟨hlower, hupper⟩, hne, ⟨hfeas₁, hfeas₂⟩,
    (isConstrainedMinMaxStep_iff ..).mpr ⟨{l₁, l₃}, lam₁, hcs₁⟩,
    (isConstrainedMinMaxStep_iff ..).mpr ⟨{l₁, l₃}, lam₂, hcs₂⟩,
    ⟨{l₁, l₃}, lam₁, lam₂, rfl, ⟨l₁, Finset.mem_insert_self l₁ {l₃}⟩,
      fun l hl ↦ ⟨ite_eq_left_iff.mpr fun h ↦ absurd hl h,
        by dsimp only [lam₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; norm_num⟩, hcs₁,
      fun l hl ↦ ⟨ite_eq_left_iff.mpr fun h ↦ absurd hl h,
        by dsimp only [lam₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; norm_num⟩, hcs₂⟩,
    ?_⟩
  rw [sub_self, norm_zero, pow_one]
  exact mul_pos (by norm_num) hnorm_diff

/-- Non-degenerate `N = 1` (`xMeas m 0 = 1`, `M = 3`, 4 parameters) witness demonstrating that
tangent-subspace contraction (`minmax_constrained_learning_convergence_of_tangent`) strictly
extends global operator-norm contraction (`minmax_constrained_learning_convergence`): since
`3 = Fintype.card (Fin 3) < Fintype.card (ParamIdx K 1) = 4`,
`paramContractionOp_exists_eigenvalue_one_of_card_lt` gives
`1 ≤ ‖paramContractionOp K xMeas α kStar‖`, yet every edge-feasible configuration enforces
`w₀ = w₁` and activates all three edge constraints, reducing `paramContractionOp` on
`activeTangentSubspace` to contraction factor at most `4 / 5 < 1` and driving active-constraint
trajectories (`A = {l₁, l₂}`, `lam = -(1 / 16) * (5 / 8) ^ i < 0`) exponentially to the unique
constrained equilibrium `WStar`. -/
theorem minmax_tangent_equilibrium_beyond_global_opNorm_witness :
    let K : Fin 1 → ℕ := ![2]
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), -1],
        WithLp.toLp 2 ![(1 : ℝ), 1]]
    let yMeas : Fin 3 → ℝ := ![1, 1, 1]
    let α : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let kStar : Fin 3 → (j : Fin 1) → Fin (K j) :=
      fun m j ↦ ⟨if m.val = 0 then 0 else 1, by fin_cases j; dsimp [K]; split_ifs <;> omega⟩
    let W : ℕ → (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ _ ↦ WithLp.toLp 2 ![(1 - (5 / 8 : ℝ) ^ i), 0]
    let WStar : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let l₁ : EdgeConstraintIdx K 3 kStar :=
      ⟨(1, ⟨0, ⟨0, by dsimp [K]; omega⟩⟩), by
        intro h; have := congr_arg Fin.val h; dsimp [kStar] at this; omega⟩
    let l₂ : EdgeConstraintIdx K 3 kStar :=
      ⟨(2, ⟨0, ⟨0, by dsimp [K]; omega⟩⟩), by
        intro h; have := congr_arg Fin.val h; dsimp [kStar] at this; omega⟩
    (∀ m : Fin 3, xMeas m 0 = 1) ∧
    1 ≤ ‖paramContractionOp K xMeas α kStar‖ ∧
    (∀ W' : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      (∀ m : Fin 3, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K 1) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K 1))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W')) (4 / 5 : ℝ)) ∧
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar ∧
    (∀ W' : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 W' W' →
      (∀ m : Fin 3, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      W' = WStar) ∧
    (∀ i : ℕ, ∃ (A : Finset (EdgeConstraintIdx K 3 kStar))
        (lam : EdgeConstraintIdx K 3 kStar → ℝ),
      A = {l₁, l₂} ∧ A.Nonempty ∧
      (∀ l ∈ A, lam l = -(1 / 16 : ℝ) * (5 / 8 : ℝ) ^ i ∧ lam l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) i
        (paramPack (W i)) (paramPack (W (i + 1))) A lam) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar i (W i) (W (i + 1))) ∧
    (∀ k : ℕ, ‖paramPack (W k) - paramPack WStar‖ ≤
      (4 / 5 : ℝ) ^ k * ‖paramPack (W 0) - paramPack WStar‖) := by
  intro K kind xMeas yMeas α kStar W WStar l₁ l₂
  have : ∀ j, NeZero (K j) := neZero_fin1_two rfl
  let k₀ : Fin (K 0) := ⟨0, by decide⟩; let k₁ : Fin (K 0) := ⟨1, by decide⟩
  have hk₀_ne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by decide)
  have hkS0 : kStar 0 0 = k₀ := Fin.ext rfl
  have hkS1 : kStar 1 0 = k₁ := Fin.ext rfl
  have hkS2 : kStar 2 0 = k₁ := Fin.ext rfl
  have hx0 : ∀ m : Fin 3, xMeas m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hx0_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 0, w⟫ = w 0 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hx1_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 1, w⟫ = w 0 - w 1 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hx2_eval : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪xMeas 2, w⟫ = w 0 + w 1 := fun w ↦ by
    simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hcard : Fintype.card (Fin 3) < Fintype.card (ParamIdx K 1) := by
    rw [Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    dsimp [K]
    decide
  obtain ⟨_, _, _, hop_ge⟩ := paramContractionOp_exists_eigenvalue_one_of_card_lt
    K xMeas α kStar hcard
  let l₀ : EdgeConstraintIdx K 3 kStar := ⟨(0, ⟨0, k₁⟩), by rw [hkS0]; exact hk₀_ne.symm⟩
  have hl_eq : ∀ l : EdgeConstraintIdx K 3 kStar, l = l₀ ∨ l = l₁ ∨ l = l₂ := by
    intro ⟨⟨m, j, k⟩, hk⟩
    fin_cases m <;> fin_cases j <;> fin_cases k
    · exact absurd (Fin.ext rfl) hk
    · left; exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · right; left; exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · exact absurd (Fin.ext rfl) hk
    · right; right; exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))))
    · exact absurd (Fin.ext rfl) hk
  have hl_ne : l₁ ≠ l₂ := by
    intro h; have := congr_arg (fun l ↦ l.1.1) h; simp [l₁, l₂] at this
  have htang : ∀ W' : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      (∀ m : Fin 3, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ ↦ 1)
        (paramContractionOp K xMeas α kStar :
          EuclideanSpace ℝ (ParamIdx K 1) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K 1))
        0 (activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
          (fun _ _ ↦ 0) 0 (paramPack W')) (4 / 5 : ℝ) := by
    intro W' hfeas'
    rw [isTangentMetricUpperContracting_iff]
    intro dx hdx
    have hf0 := hfeas' 0 0
    have hf1 := hfeas' 1 0
    have hf2 := hfeas' 2 0
    change EdgeStayFeasible .minNeuron (W' 0) (xMeas 0) (kStar 0 0) at hf0
    change EdgeStayFeasible .minNeuron (W' 0) (xMeas 1) (kStar 1 0) at hf1
    change EdgeStayFeasible .minNeuron (W' 0) (xMeas 2) (kStar 2 0) at hf2
    rw [edgeStayFeasible_min_iff] at hf0 hf1 hf2
    have h0_le : W' 0 k₀ 0 - W' 0 k₁ 0 ≤ 0 := by
      simpa only [hkS0, hx0_eval] using hf0 k₁
    have h1_le : (W' 0 k₁ 0 - W' 0 k₁ 1) - (W' 0 k₀ 0 - W' 0 k₀ 1) ≤ 0 := by
      simpa only [hkS1, hx1_eval] using hf1 k₀
    have h2_le : (W' 0 k₁ 0 + W' 0 k₁ 1) - (W' 0 k₀ 0 + W' 0 k₀ 1) ≤ 0 := by
      simpa only [hkS2, hx2_eval] using hf2 k₀
    have hact0 : l₀ ∈ activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ _ ↦ 0) 0 (paramPack W') := by
      rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      change ⟪xMeas 0, W' 0 k₀⟫ - ⟪xMeas 0, W' 0 k₁⟫ = 0
      rw [hx0_eval, hx0_eval]
      linarith
    have hact1 : l₁ ∈ activeConstraints (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar)
        (fun _ _ ↦ 0) 0 (paramPack W') := by
      rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      change ⟪xMeas 1, W' 0 k₁⟫ - ⟪xMeas 1, W' 0 k₀⟫ = 0
      rw [hx1_eval, hx1_eval]
      linarith
    have hdx0 : ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 l₀, dx⟫ = 0 :=
      (mem_activeTangentSubspace_iff ..).mp hdx l₀ hact0
    have hdx1 : ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar 0 l₁, dx⟫ = 0 :=
      (mem_activeTangentSubspace_iff ..).mp hdx l₁ hact1
    rw [inner_edgeConstraintNormal] at hdx0 hdx1
    have hdx0' : dx ⟨0, (k₀, 0)⟩ - dx ⟨0, (k₁, 0)⟩ = 0 := by
      simpa only [kind, Matrix.cons_val_zero, l₀, hkS0, hx0_eval, paramUnpack_apply] using hdx0
    have hdx1' : (dx ⟨0, (k₁, 0)⟩ - dx ⟨0, (k₁, 1)⟩) -
        (dx ⟨0, (k₀, 0)⟩ - dx ⟨0, (k₀, 1)⟩) = 0 := by
      simpa only [kind, Matrix.cons_val_zero, l₁, hkS1, hx1_eval, paramUnpack_apply] using hdx1
    have hdx_eq0 : dx ⟨0, (k₁, 0)⟩ = dx ⟨0, (k₀, 0)⟩ := by linarith
    have hdx_eq1 : dx ⟨0, (k₁, 1)⟩ = dx ⟨0, (k₀, 1)⟩ := by linarith
    have hone : ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
        ⟪v, Matrix.toEuclideanLin (1 : Matrix (ParamIdx K 1) (ParamIdx K 1) ℝ) v⟫ = ‖v‖ ^ 2 :=
      fun v ↦ by rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    rw [hone, hone, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_paramIdx_two_fin2_eq rfl, sum_paramIdx_two_fin2_eq rfl]
    simp only [Real.norm_eq_abs, sq_abs]
    have hp00 : (paramContractionOp K xMeas α kStar dx) ⟨0, (k₀, 0)⟩ =
        (3 / 4 : ℝ) * dx ⟨0, (k₀, 0)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_three, hkS0, hkS1, hkS2]
      simp [α, xMeas, hk₀_ne, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hp01 : (paramContractionOp K xMeas α kStar dx) ⟨0, (k₀, 1)⟩ = dx ⟨0, (k₀, 1)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_three, hkS0, hkS1, hkS2]
      simp [α, xMeas, hk₀_ne, PiLp.inner_apply, Fin.sum_univ_two]
    have hp10 : (paramContractionOp K xMeas α kStar dx) ⟨0, (k₁, 0)⟩ =
        (1 / 2 : ℝ) * dx ⟨0, (k₁, 0)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_three, hkS0, hkS1, hkS2]
      simp [α, xMeas, hk₀_ne.symm, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hp11 : (paramContractionOp K xMeas α kStar dx) ⟨0, (k₁, 1)⟩ =
        (1 / 2 : ℝ) * dx ⟨0, (k₁, 1)⟩ := by
      rw [paramContractionOp_coord_one, Fin.sum_univ_three, hkS0, hkS1, hkS2]
      simp [α, xMeas, hk₀_ne.symm, PiLp.inner_apply, Fin.sum_univ_two]; ring
    change (paramContractionOp K xMeas α kStar dx) ⟨0, (k₀, 0)⟩ ^ 2 +
        (paramContractionOp K xMeas α kStar dx) ⟨0, (k₀, 1)⟩ ^ 2 +
        (paramContractionOp K xMeas α kStar dx) ⟨0, (k₁, 0)⟩ ^ 2 +
        (paramContractionOp K xMeas α kStar dx) ⟨0, (k₁, 1)⟩ ^ 2 ≤
      (4 / 5 : ℝ) ^ 2 * (dx ⟨0, (k₀, 0)⟩ ^ 2 + dx ⟨0, (k₀, 1)⟩ ^ 2 +
        dx ⟨0, (k₁, 0)⟩ ^ 2 + dx ⟨0, (k₁, 1)⟩ ^ 2)
    rw [hp00, hp01, hp10, hp11, hdx_eq0, hdx_eq1]
    nlinarith [sq_nonneg (dx ⟨0, (k₀, 0)⟩), sq_nonneg (dx ⟨0, (k₀, 1)⟩)]
  obtain ⟨WEquil, ⟨hstepEquil, hfeasEquil, hconvEquil, _, _⟩, _⟩ :=
    minmax_constrained_learning_convergence_of_tangent K kind xMeas yMeas α kStar
      (by norm_num) (by norm_num) htang
  have huniq : ∀ W' : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2),
      IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
        kStar 0 W' W' →
      (∀ m : Fin 3, ∀ j : Fin 1,
        EdgeStayFeasible (kind j) (W' j) (xMeas m) (kStar m j)) →
      W' = WEquil :=
    fun W' h1 h2 ↦
      (exists_unique_constrained_minmax_equilibrium_of_tangent K kind xMeas yMeas α kStar
        (by norm_num) (by norm_num) htang).unique (y₁ := W') (y₂ := WEquil)
        ⟨h1, h2⟩ ⟨hstepEquil, hfeasEquil⟩
  have hWStar_step : IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar 0 WStar WStar := by
    refine (isConstrainedMinMaxStep_iff ..).mpr ⟨∅, fun _ ↦ 0,
      (isConstrainedStep_iff ..).mpr ⟨?_, ?_, fun _ hl ↦ absurd hl (Finset.notMem_empty _),
        fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩
    · simp only [Finset.sum_empty, add_zero]
      suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
          ⟪v, paramPack WStar -
            fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack WStar)⟫ = 0 from
        sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))
      intro v
      rw [inner_sub_right, inner_fixedPieceUnconstrainedStep_eq, Fin.sum_univ_three]
      simp_rw [inner_activationParamVec_paramPack, inner_activationParamVec_eq_sum,
        Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_two]
      rw [hkS0, hkS1, hkS2]
      simp [WStar, α, xMeas, yMeas]
    · rw [isFeasibleState_iff]; intro l
      rw [add_zero, inner_edgeConstraintNormal_paramPack]
      rcases hl_eq l with rfl | rfl | rfl <;>
        (dsimp only [kind, l₀, l₁, l₂, Matrix.cons_val_zero, Matrix.cons_val_fin_one, WStar]; simp)
  have hWStar_feas : ∀ m : Fin 3, ∀ j : Fin 1,
      EdgeStayFeasible (kind j) (WStar j) (xMeas m) (kStar m j) :=
    isConstrainedMinMaxStep_implies_edgeStayFeasible hWStar_step
  have hEq : WStar = WEquil := huniq WStar hWStar_step hWStar_feas
  subst hEq
  have hW₀_feas : ∀ m : Fin 3, ∀ j : Fin 1,
      EdgeStayFeasible (kind j) (W 0 j) (xMeas m) (kStar m j) := by
    rw [← isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar 0 (W 0),
      isFeasibleState_iff]
    intro l
    rw [add_zero, inner_edgeConstraintNormal_paramPack]
    rcases hl_eq l with rfl | rfl | rfl <;>
      (dsimp only [kind, l₀, l₁, l₂, Matrix.cons_val_zero, Matrix.cons_val_fin_one, W]; simp)
  have hgn1 : ∀ (i : ℕ) (v : EuclideanSpace ℝ (ParamIdx K 1)),
      ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₁, v⟫ =
        (paramUnpack v 0 k₁ 0 - paramUnpack v 0 k₁ 1) -
          (paramUnpack v 0 k₀ 0 - paramUnpack v 0 k₀ 1) := by
    intro i v
    rw [inner_edgeConstraintNormal]
    change ⟪xMeas 1, paramUnpack v 0 (kStar 1 0)⟫ - ⟪xMeas 1, paramUnpack v 0 k₀⟫ = _
    rw [hkS1, hx1_eval, hx1_eval]
  have hgn2 : ∀ (i : ℕ) (v : EuclideanSpace ℝ (ParamIdx K 1)),
      ⟪edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₂, v⟫ =
        (paramUnpack v 0 k₁ 0 + paramUnpack v 0 k₁ 1) -
          (paramUnpack v 0 k₀ 0 + paramUnpack v 0 k₀ 1) := by
    intro i v
    rw [inner_edgeConstraintNormal]
    change ⟪xMeas 2, paramUnpack v 0 (kStar 2 0)⟫ - ⟪xMeas 2, paramUnpack v 0 k₀⟫ = _
    rw [hkS2, hx2_eval, hx2_eval]
  have hα_val : ∀ m : Fin 3, α m = 1 / 2 := fun m ↦ by fin_cases m <;> rfl
  have hy_val : ∀ m : Fin 3, yMeas m = 1 := fun m ↦ by fin_cases m <;> rfl
  have hW_0 : ∀ (i : ℕ) (k : Fin (K 0)), W i 0 k 0 = 1 - (5 / 8 : ℝ) ^ i := fun _ _ ↦ rfl
  have hW_1 : ∀ (i : ℕ) (k : Fin (K 0)), W i 0 k 1 = 0 := fun _ _ ↦ rfl
  have hW_traj_ext : ∀ i : ℕ, ∃ (A : Finset (EdgeConstraintIdx K 3 kStar))
      (lam : EdgeConstraintIdx K 3 kStar → ℝ),
      A = {l₁, l₂} ∧ A.Nonempty ∧
      (∀ l ∈ A, lam l = -(1 / 16 : ℝ) * (5 / 8 : ℝ) ^ i ∧ lam l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) i
        (paramPack (W i)) (paramPack (W (i + 1))) A lam := by
    intro i
    let μ : ℝ := -(1 / 16 : ℝ) * (5 / 8 : ℝ) ^ i
    let lam : EdgeConstraintIdx K 3 kStar → ℝ :=
      fun l ↦ if l ∈ ({l₁, l₂} : Finset _) then μ else 0
    have hμ_neg : μ < 0 := by
      have hpow : 0 < (5 / 8 : ℝ) ^ i := by positivity
      dsimp only [μ]; linarith
    refine ⟨{l₁, l₂}, lam, rfl, ⟨l₁, Finset.mem_insert_self l₁ {l₂}⟩,
      fun l hl ↦ ⟨ite_eq_left_iff.mpr fun h ↦ absurd hl h,
        by dsimp only [lam]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; exact hμ_neg⟩,
      (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_,
        fun l hl ↦ by
          dsimp only [lam]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
          exact hμ_neg.le,
        fun l hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hl⟩⟩
    · have hl1_eq : lam l₁ = μ :=
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self l₁ {l₂}) h
      have hl2_eq : lam l₂ = μ :=
        ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self l₂)) h
      rw [Finset.sum_pair hl_ne, hl1_eq, hl2_eq]
      let g := edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar
      let diff := paramPack (W (i + 1)) -
        (fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack (W i)) +
          (μ • g (i + 1) l₁ + μ • g (i + 1) l₂))
      suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx K 1), ⟪v, diff⟫ = 0 from
        sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
      intro v
      dsimp only [diff, g]
      rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₁) v,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₂) v,
        hgn1 i v, hgn2 i v, inner_fixedPieceUnconstrainedStep_eq, Fin.sum_univ_three,
        inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v (W (i + 1)),
        inner_paramPack_fin2 rfl k₀ k₁ rfl rfl v (W i)]
      simp_rw [inner_activationParamVec_paramPack, inner_activationParamVec_eq_sum,
        Fin.sum_univ_one]
      rw [hkS0, hkS1, hkS2, hx0_eval, hx1_eval, hx2_eval, hx0_eval, hx1_eval, hx2_eval,
        hα_val, hα_val, hα_val, hy_val, hy_val, hy_val,
        hW_0 (i + 1) k₀, hW_1 (i + 1) k₀, hW_0 i k₀, hW_1 i k₀, pow_succ]
      dsimp only [μ]
      ring
    · rw [isFeasibleState_iff]; intro l
      rw [add_zero, inner_edgeConstraintNormal_paramPack]
      rcases hl_eq l with rfl | rfl | rfl <;>
        (dsimp only [kind, l₀, l₁, l₂, Matrix.cons_val_zero, Matrix.cons_val_fin_one, W]; simp)
    · intro l hl
      rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · dsimp only [kind, l₁, Matrix.cons_val_zero, Matrix.cons_val_fin_one, W]; simp
      · obtain rfl := Finset.mem_singleton.mp hl'
        dsimp only [kind, l₂, Matrix.cons_val_zero, Matrix.cons_val_fin_one, W]; simp
  have hW_traj : ∀ i : ℕ, IsConstrainedMinMaxStep K kind
      (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kStar i (W i) (W (i + 1)) := fun i ↦ by
    obtain ⟨A, lam, _, _, _, hcs⟩ := hW_traj_ext i
    exact (isConstrainedMinMaxStep_iff ..).mpr ⟨A, lam, hcs⟩
  exact ⟨hx0, hop_ge, htang, hstepEquil, huniq, hW_traj_ext, hW_traj,
    (hconvEquil W hW₀_feas hW_traj).1⟩

end ActiveConstraintCounterexamples

end Papers.arxiv_2306_09253
