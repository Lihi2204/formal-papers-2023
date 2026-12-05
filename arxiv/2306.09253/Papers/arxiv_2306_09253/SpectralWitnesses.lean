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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_09253.Defs
public import Papers.arxiv_2306_09253.ConstrainedStep
public import Papers.arxiv_2306_09253.ConstrainedContraction
public import Papers.arxiv_2306_09253.MinMaxSpectral
public import Papers.arxiv_2306_09253.MinMaxSpectralConvergence
public import Papers.arxiv_2306_09253.SpectralCounterexamples
public import Papers.arxiv_2306_09253.MinMaxNetwork
public import Papers.arxiv_2306_09253.MinMaxConvergence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Spectral, Tangent, Switching, and Two-Sided Rate Witnesses

This module formalizes non-vacuity witnesses on augmented `N = 1` (`Fin 2` with unit bias
coordinate) multi-measurement (`M ≥ 2`) systems for the spectral, tangent-subspace, switching, and
two-sided convergence theorems of Section 3 (`\label{jndis}`, Theorem 2 `\label{th:1Dv2dis}`) in
Lohmiller, Gassert, and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2306_09253.minmax_tangent_and_stepsize_witness`: joint `N = 1` witness for
  tangent-space contraction (`starProjection_paramContractionOp_strict_contraction_of_gram_lower`,
  `paramContractionOp_inactive_eigenvalue_one`, `IsTangentMetricUpperContracting`) on `M = 2` and
  active-constraint (`lam < 0`) step-size learning (`minmax_constrained_learning_of_stepSize`,
  `minmax_constrained_learning_contraction_of_tangent`) on `M = 4`.
- `Papers.arxiv_2306_09253.minmax_measurement_error_convergence_concave_witness`: `M = 2, N = 1`
  witness with non-scalar Gram contraction `diag(1 / 2, 7 / 8)` for
  `minmax_measurement_error_convergence` on the concave side.
- `Papers.arxiv_2306_09253.minmax_switching_and_twosided_witness`: joint `N = 1` witness for
  non-coalescing switching contraction
  (`minmax_constrained_learning_contraction_switching`, `M = 4`), strict two-sided parameter and
  measurement-error rates (`minmax_unconstrained_learning_two_sided_rate`,
  `minmax_measurement_error_two_sided_rate`), and constrained/unconstrained agreement
  (`minmax_measurement_error_convergence_of_constrained_unconstrained`, `M = 2`).
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section SpectralWitnesses

private theorem sum_fin_two_k2 {α : Type*} [AddCommMonoid α] {K : Fin 1 → ℕ} [NeZero (K 0)]
    (hK : K 0 = 2) (f : Fin (K 0) → α) :
    (∑ k : Fin (K 0), f k) = f 0 + f ⟨1, by omega⟩ := by
  have hpair : (Finset.univ : Finset (Fin (K 0))) = {0, ⟨1, by omega⟩} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hk : k.val < 2 := hK ▸ k.isLt
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext h1
  rw [hpair, Finset.sum_pair (Fin.ne_of_val_ne (by simp))]

private theorem norm_sq_paramIdx_two {K : Fin 1 → ℕ} [NeZero (K 0)] (hK : K 0 = 2)
    (v : EuclideanSpace ℝ (ParamIdx K 1)) :
    ‖v‖ ^ 2 = v ⟨0, (0, 0)⟩ ^ 2 + v ⟨0, (0, 1)⟩ ^ 2 +
      v ⟨0, (⟨1, by omega⟩, 0)⟩ ^ 2 + v ⟨0, (⟨1, by omega⟩, 1)⟩ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_one]
  simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  rw [sum_fin_two_k2 hK, Fin.sum_univ_two, Fin.sum_univ_two]; ring

private theorem toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) : Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) u = u := by
  ext p; change ((1 : Matrix ι ι ℝ) *ᵥ u.ofLp) p = u.ofLp p; simp

private theorem edgeStayFeasible_of_const_k {N : ℕ} (K : Fin 1 → ℕ)
    (w x : EuclideanSpace ℝ (Fin (N + 1))) (kS : Fin (K 0)) :
    EdgeStayFeasible .minNeuron (fun _ : Fin (K 0) ↦ w) x kS := by
  simp [edgeStayFeasible_min_iff]

private theorem isConstrainedMinMaxStep_of_unconstrained {N M : ℕ} {K : Fin 1 → ℕ}
    [∀ j, NeZero (K j)] (kind : Fin 1 → NeuronKind)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kS : Fin M → (j : Fin 1) → Fin (K j)) (i : ℕ)
    (W WNext : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact : ∀ m j, IsActiveBasicIndex (kind j) (W j) (xMeas m) (kS m j))
    (hstep : WNext = unconstrainedGradStep K kind xMeas yMeas α kS W)
    (hactNext : ∀ m j, IsActiveBasicIndex (kind j) (WNext j) (xMeas m) (kS m j)) :
    IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α) kS i W WNext :=
  (isConstrainedMinMaxStep_iff ..).mpr ⟨∅, fun _ ↦ 0, (isConstrainedStep_iff ..).mpr ⟨by
    simp only [Finset.sum_empty, add_zero, hstep]
    exact paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kS W hact,
    (isFeasibleState_edgeConstraintNormal_iff_isActive K kind
      (fun _ ↦ xMeas) kS (i + 1) WNext).mpr hactNext,
    fun _ hl ↦ absurd hl (Finset.notMem_empty _),
    fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩

private theorem networkEval_of_const_k {N : ℕ} (K : Fin 1 → ℕ) [∀ j, NeZero (K j)]
    (w x : EuclideanSpace ℝ (Fin (N + 1))) (kS : Fin (K 0)) :
    networkEval K ![.minNeuron] (fun _ _ ↦ w) x = ⟪x, w⟫ := by
  have hact : ∀ j : Fin 1, IsActiveBasicIndex ((![.minNeuron] : Fin 1 → NeuronKind) j)
      (fun _ : Fin (K j) ↦ w) x (match j with | ⟨0, _⟩ => kS) := by
    intro j; fin_cases j
    exact (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (edgeStayFeasible_of_const_k K w x kS)
  rw [← sum_inner_activationVec_eq_networkEval hact, Fin.sum_univ_one,
    Finset.sum_eq_single_of_mem kS (Finset.mem_univ _)
      (fun k _ hk ↦ by simp [activationVec_of_ne hk]), activationVec_self]

/-- Joint `N = 1` non-vacuity witness for:
(a) `starProjection_paramContractionOp_strict_contraction_of_gram_lower`,
    `paramContractionOp_inactive_eigenvalue_one`, and `IsTangentMetricUpperContracting` on an
    underdetermined `J = 1, K = ![2], M = 2, N = 1` edge tangent subspace `E₀` (`1 ≤ ‖P‖` globally,
    yet projected contraction rate on `E₀` is `3 / 4 < 1` and tangent metric contraction rate is
    `4 / 5 < 1`); and
(b) `minmax_constrained_learning_of_stepSize` and
    `minmax_constrained_learning_contraction_of_tangent` on a 4-measurement `M = 4, N = 1` setup
    with active constraints (`lam < 0`), `EdgeStayFeasible` at `0`, and `μMin = 9 / 128`. -/
theorem minmax_tangent_and_stepsize_witness :
    let Ka : Fin 1 → ℕ := ![2]
    let kinda : Fin 1 → NeuronKind := ![.minNeuron]
    let xMa : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    let αa : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let kSa : Fin 2 → (j : Fin 1) → Fin (Ka j) :=
      fun _ j ↦ ⟨0, by fin_cases j; dsimp [Ka]; omega⟩
    let E₀ : Submodule ℝ (EuclideanSpace ℝ (ParamIdx Ka 1)) :=
      activeTangentSubspace (edgeConstraintNormal Ka kinda (fun _ ↦ xMa) kSa) 0 Finset.univ
    let Kb : Fin 1 → ℕ := ![2]
    let kindb : Fin 1 → NeuronKind := ![.minNeuron]
    let xMb : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1],
        WithLp.toLp 2 ![(1 : ℝ), 1 / 2], WithLp.toLp 2 ![(1 : ℝ), -1 / 2]]
    let yMb : Fin 4 → ℝ := ![1, 1, 1, 1]
    let αb : Fin 4 → ℝ := ![1 / 4, 1 / 4, 3 / 8, 3 / 8]
    let kSb : Fin 4 → (j : Fin 1) → Fin (Kb j) :=
      fun m j ↦ ⟨if m.val < 2 then 0 else 1, by fin_cases j; dsimp [Kb]; split_ifs <;> omega⟩
    let μMin : ℝ := 9 / 128
    let W₁ : ℕ → (j : Fin 1) → Fin (Kb j) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ _ ↦ WithLp.toLp 2 ![(1 - (51 / 64 : ℝ) ^ i), 0]
    let W₂ : ℕ → (j : Fin 1) → Fin (Kb j) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ _ ↦ WithLp.toLp 2 ![(1 + (51 / 64 : ℝ) ^ i), 0]
    let WStar : (j : Fin 1) → Fin (Kb j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    (∀ m : Fin 2, xMa m 0 = 1) ∧
    1 ≤ ‖paramContractionOp Ka xMa αa kSa‖ ∧
    (∃ v ∈ E₀, v ≠ 0) ∧
    (∀ v ∈ E₀,
      ‖E₀.starProjection (paramContractionOp Ka xMa αa kSa v)‖ ≤ (3 / 4 : ℝ) * ‖v‖) ∧
    (3 / 4 : ℝ) < 1 ∧
    IsTangentMetricUpperContracting (edgeConstraintNormal Ka kinda (fun _ ↦ xMa) kSa)
      (fun _ ↦ 1) (paramContractionOp Ka xMa αa kSa :
        EuclideanSpace ℝ (ParamIdx Ka 1) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx Ka 1))
      0 Finset.univ (4 / 5) ∧
    (4 / 5 : ℝ) < 1 ∧
    (∀ m : Fin 4, xMb m 0 = 1) ∧
    (∀ m : Fin 4, 0 ≤ αb m ∧ αb m * ‖xMb m‖ ≤ 1 / Real.sqrt ((4 : ℕ) * (1 : ℕ))) ∧
    (∀ v : EuclideanSpace ℝ (ParamIdx Kb 1),
      μMin * ‖v‖ ^ 2 ≤ ‖featureMap Kb xMb αb kSb v‖ ^ 2) ∧
    (∀ m : Fin 4, ∀ j : Fin 1, EdgeStayFeasible (kindb j) (W₁ 0 j) (xMb m) (kSb m j)) ∧
    (∀ m : Fin 4, ∀ j : Fin 1, EdgeStayFeasible (kindb j) (W₂ 0 j) (xMb m) (kSb m j)) ∧
    W₁ 0 ≠ W₂ 0 ∧
    (∀ i : ℕ, ∃ (A : Finset (EdgeConstraintIdx Kb 4 kSb)) (lam : EdgeConstraintIdx Kb 4 kSb → ℝ),
      A.Nonempty ∧ (∀ l ∈ A, lam l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep Kb ((fun _ ↦ xMb) t) ((fun _ ↦ yMb) t)
          ((fun _ ↦ αb) t) kSb v)
        (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb) (fun _ _ ↦ 0) i
        (paramPack (W₁ i)) (paramPack (W₁ (i + 1))) A lam) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep Kb kindb (fun _ ↦ xMb) (fun _ ↦ yMb) (fun _ ↦ αb)
      kSb i (W₁ i) (W₁ (i + 1))) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep Kb kindb (fun _ ↦ xMb) (fun _ ↦ yMb) (fun _ ↦ αb)
      kSb i (W₂ i) (W₂ (i + 1))) ∧
    (∀ k : ℕ, ‖paramPack (W₁ k) - paramPack WStar‖ ≤
      (1 - μMin) ^ k * ‖paramPack (W₁ 0) - paramPack WStar‖) ∧
    (∀ k : ℕ, @quadraticCost 1 1 4 Kb
      (fun j ↦ by fin_cases j; dsimp [Kb]; infer_instance) kindb (W₁ k) xMb yMb αb ≤
      ‖paramPack (W₁ 0) - paramPack WStar‖ ^ 2 * (1 - μMin) ^ (2 * k)) ∧
    (∀ k : ℕ, ‖paramPack (W₁ k) - paramPack (W₂ k)‖ ≤
      (1 - μMin) ^ k * ‖paramPack (W₁ 0) - paramPack (W₂ 0)‖) := by
  intro Ka kinda xMa αa kSa E₀ Kb kindb xMb yMb αb kSb μMin W₁ W₂ WStar
  have _instb : ∀ j, NeZero (Kb j) := fun j ↦ by fin_cases j; dsimp [Kb]; infer_instance
  let k1 : Fin (Ka 0) := ⟨1, by decide⟩
  have hxMa0 : ∀ m : Fin 2, xMa m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hunused : ∀ m : Fin 2, kSa m 0 ≠ k1 := fun m h ↦ by
    have hv := congr_arg Fin.val h; simp [kSa, k1] at hv
  have hop_ge : 1 ≤ ‖paramContractionOp Ka xMa αa kSa‖ :=
    (paramContractionOp_inactive_eigenvalue_one Ka xMa αa kSa 0 k1 hunused).2.2
  let l0a : EdgeConstraintIdx Ka 2 kSa := ⟨(0, ⟨0, k1⟩), by decide⟩
  let l1a : EdgeConstraintIdx Ka 2 kSa := ⟨(1, ⟨0, k1⟩), by decide⟩
  let va : EuclideanSpace ℝ (ParamIdx Ka 1) := paramPack (fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0])
  have hva_mem : va ∈ E₀ := by
    rw [mem_activeTangentSubspace_iff]; intro l _
    rw [inner_edgeConstraintNormal_paramPack]; rcases l with ⟨⟨m, j, k⟩, _⟩
    fin_cases j; simp [kinda]
  have hva_ne : va ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (ParamIdx Ka 1) ↦ u ⟨0, (0, 0)⟩) h
    simp [va] at h0
  have hmem_E0 : ∀ v ∈ E₀,
      v ⟨0, (0, 0)⟩ = v ⟨0, (k1, 0)⟩ ∧ v ⟨0, (0, 1)⟩ = v ⟨0, (k1, 1)⟩ := by
    intro v hv; rw [mem_activeTangentSubspace_iff] at hv
    have h0 := hv l0a (Finset.mem_univ l0a); have h1 := hv l1a (Finset.mem_univ l1a)
    rw [inner_edgeConstraintNormal] at h0 h1
    simp [kinda, xMa, kSa, l0a, l1a, PiLp.inner_apply, Fin.sum_univ_two] at h0 h1
    constructor <;> linarith
  have hfeat_a : ∀ w : EuclideanSpace ℝ (ParamIdx Ka 1),
      ‖featureMap Ka xMa αa kSa w‖ ^ 2 = (1 / 2 : ℝ) * (w ⟨0, (0, 0)⟩ ^ 2 + w ⟨0, (0, 1)⟩ ^ 2) := by
    intro w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, featureMap_apply, inner_activationParamVec_eq_sum]
    simp [xMa, αa, kSa, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hglobal_a : ∀ w : EuclideanSpace ℝ (ParamIdx Ka 1), ‖featureMap Ka xMa αa kSa w‖ ^ 2 ≤
      ‖w‖ ^ 2 := fun w ↦ by
    rw [hfeat_a w, norm_sq_paramIdx_two rfl w]
    nlinarith [sq_nonneg (w ⟨0, (0, 0)⟩), sq_nonneg (w ⟨0, (0, 1)⟩),
      sq_nonneg (w ⟨0, (k1, 0)⟩), sq_nonneg (w ⟨0, (k1, 1)⟩)]
  have hlower_a : ∀ v ∈ E₀, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ‖featureMap Ka xMa αa kSa v‖ ^ 2 := by
    intro v hv; obtain ⟨heq0, heq1⟩ := hmem_E0 v hv
    rw [hfeat_a v, norm_sq_paramIdx_two rfl v, ← heq0, ← heq1]; linarith
  have hproj_a : ∀ v ∈ E₀,
      ‖E₀.starProjection (paramContractionOp Ka xMa αa kSa v)‖ ≤ (3 / 4 : ℝ) * ‖v‖ := by
    have hsc := starProjection_paramContractionOp_strict_contraction_of_gram_lower
      Ka xMa αa kSa E₀ (by norm_num : (1 / 4 : ℝ) ≤ 1) hglobal_a hlower_a
    simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using hsc
  have htang_a : IsTangentMetricUpperContracting
      (edgeConstraintNormal Ka kinda (fun _ ↦ xMa) kSa) (fun _ ↦ 1)
      (paramContractionOp Ka xMa αa kSa :
        EuclideanSpace ℝ (ParamIdx Ka 1) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx Ka 1))
      0 Finset.univ (4 / 5) := by
    rw [isTangentMetricUpperContracting_iff]; intro dx hdx
    obtain ⟨heq0, heq1⟩ := hmem_E0 dx hdx
    simp only [ContinuousLinearMap.coe_coe, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    have hPa : ∀ p : ParamIdx Ka 1, (paramContractionOp Ka xMa αa kSa dx) p =
        if p.2.1.val = 0 then (1 / 2 : ℝ) * dx p else dx p := by
      intro ⟨j, k, r⟩; rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum]
      fin_cases j; fin_cases k <;> fin_cases r <;>
        simp [xMa, αa, kSa, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff] <;> ring
    rw [norm_sq_paramIdx_two rfl (paramContractionOp Ka xMa αa kSa dx), norm_sq_paramIdx_two rfl dx]
    simp only [hPa]; norm_num; rw [← heq0, ← heq1]
    nlinarith [sq_nonneg (dx ⟨0, (0, 0)⟩), sq_nonneg (dx ⟨0, (0, 1)⟩)]
  have hxMb0 : ∀ m : Fin 4, xMb m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hαb : ∀ m : Fin 4, 0 ≤ αb m ∧ αb m * ‖xMb m‖ ≤ 1 / Real.sqrt ((4 : ℕ) * (1 : ℕ)) := by
    intro m
    have hsqrt : Real.sqrt ((4 : ℕ) * (1 : ℕ)) = 2 := by
      rw [show ((4 : ℕ) * (1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; refine ⟨by fin_cases m <;> norm_num [αb], ?_⟩
    have hsq : (αb m * ‖xMb m‖) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases m <;> (simp [αb, xMb]; norm_num)
    nlinarith [norm_nonneg (xMb m), show 0 ≤ αb m by fin_cases m <;> norm_num [αb]]
  have hlowerb : ∀ v : EuclideanSpace ℝ (ParamIdx Kb 1),
      μMin * ‖v‖ ^ 2 ≤ ‖featureMap Kb xMb αb kSb v‖ ^ 2 := by
    intro v
    have hfeat_b : ‖featureMap Kb xMb αb kSb v‖ ^ 2 =
        (1 / 8 : ℝ) * v ⟨0, (0, 0)⟩ ^ 2 + (1 / 8 : ℝ) * v ⟨0, (0, 1)⟩ ^ 2 +
        (9 / 32 : ℝ) * v ⟨0, (k1, 0)⟩ ^ 2 + (9 / 128 : ℝ) * v ⟨0, (k1, 1)⟩ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, featureMap_apply, inner_activationParamVec_eq_sum]
      simp [xMb, αb, kSb, k1, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hfeat_b, norm_sq_paramIdx_two rfl v]; dsimp only [μMin]
    nlinarith [sq_nonneg (v ⟨0, (0, 0)⟩), sq_nonneg (v ⟨0, (0, 1)⟩),
      sq_nonneg (v ⟨0, (k1, 0)⟩), sq_nonneg (v ⟨0, (k1, 1)⟩)]
  have hfeas₁ : ∀ i m j, EdgeStayFeasible (kindb j) (W₁ i j) (xMb m) (kSb m j) := fun _ _ j ↦ by
    fin_cases j; exact edgeStayFeasible_of_const_k Kb _ _ _
  have hfeas₂ : ∀ i m j, EdgeStayFeasible (kindb j) (W₂ i j) (xMb m) (kSb m j) := fun _ _ j ↦ by
    fin_cases j; exact edgeStayFeasible_of_const_k Kb _ _ _
  have hfeasStar : ∀ m j, EdgeStayFeasible (kindb j) (WStar j) (xMb m) (kSb m j) := fun _ j ↦ by
    fin_cases j; exact edgeStayFeasible_of_const_k Kb _ _ _
  have hnet_const : ∀ (c : ℝ) (m : Fin 4),
      networkEval Kb kindb (fun _ _ ↦ WithLp.toLp 2 ![c, 0]) (xMb m) = c := fun c m ↦ by
    rw [show networkEval Kb kindb (fun _ _ ↦ WithLp.toLp 2 ![c, 0]) (xMb m) =
        ⟪xMb m, WithLp.toLp 2 ![c, 0]⟫ from networkEval_of_const_k Kb _ (xMb m) (kSb m 0)]
    simp [PiLp.inner_apply, Fin.sum_univ_two, hxMb0 m]
  let l0b : EdgeConstraintIdx Kb 4 kSb := ⟨(0, ⟨0, k1⟩), by decide⟩
  let l1b : EdgeConstraintIdx Kb 4 kSb := ⟨(1, ⟨0, k1⟩), by decide⟩
  let l2b : EdgeConstraintIdx Kb 4 kSb := ⟨(2, ⟨0, 0⟩), Fin.ne_of_val_ne (by simp [kSb])⟩
  let l3b : EdgeConstraintIdx Kb 4 kSb := ⟨(3, ⟨0, 0⟩), Fin.ne_of_val_ne (by simp [kSb])⟩
  have hunc_const : ∀ (c : ℝ) (j : Fin 1) (k : Fin (Kb j)),
      unconstrainedGradStep Kb kindb xMb yMb αb kSb (fun _ _ ↦ WithLp.toLp 2 ![c, 0]) j k =
        WithLp.toLp 2 ![if k.val = 0 then (7 / 8 : ℝ) * c + 1 / 8 else
          (23 / 32 : ℝ) * c + 9 / 32, 0] := by
    intro c j k; ext r; fin_cases j; fin_cases k <;> fin_cases r <;>
      rw [unconstrainedGradStep_apply, Fin.sum_univ_four, hnet_const c 0, hnet_const c 1,
        hnet_const c 2, hnet_const c 3] <;>
      simp [xMb, αb, yMb, kSb, Fin.ext_iff] <;> ring
  have hactive₁ : ∀ i : ℕ,
      ∃ (A : Finset (EdgeConstraintIdx Kb 4 kSb)) (lam : EdgeConstraintIdx Kb 4 kSb → ℝ),
        A.Nonempty ∧ (∀ l ∈ A, lam l < 0) ∧
        IsConstrainedStep
          (fun v t ↦ fixedPieceUnconstrainedStep Kb ((fun _ ↦ xMb) t) ((fun _ ↦ yMb) t)
            ((fun _ ↦ αb) t) kSb v)
          (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb) (fun _ _ ↦ 0) i
          (paramPack (W₁ i)) (paramPack (W₁ (i + 1))) A lam := by
    intro i
    let A : Finset (EdgeConstraintIdx Kb 4 kSb) := {l2b, l3b}
    let lam : EdgeConstraintIdx Kb 4 kSb → ℝ :=
      fun l ↦ if l ∈ A then -(5 / 128 : ℝ) * (51 / 64 : ℝ) ^ i else 0
    have hl23 : l2b ≠ l3b := fun h ↦ by
      have := congr_arg (fun x ↦ x.1.1) h; simp [l2b, l3b] at this
    have hlam_neg : ∀ l ∈ A, lam l < 0 := fun l hl ↦ by
      simp only [lam, hl, ↓reduceIte]; exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
    refine ⟨A, lam, ⟨l2b, by simp [A]⟩, hlam_neg, (isConstrainedStep_iff ..).mpr ⟨?_,
      (isFeasibleState_edgeConstraintNormal_iff Kb kindb (fun _ ↦ xMb) kSb (i + 1)
        (W₁ (i + 1))).mpr (hfeas₁ (i + 1)),
      fun l _ ↦ by
        rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
          inner_edgeConstraintNormal_paramPack]
        rcases l with ⟨⟨m, j, k⟩, _⟩; fin_cases j; simp [kindb, W₁],
      fun l hl ↦ le_of_lt (hlam_neg l hl), fun l hl ↦ by simp [lam, hl]⟩⟩
    have hact : ∀ m j, IsActiveBasicIndex (kindb j) (W₁ i j) (xMb m) (kSb m j) :=
      fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (hfeas₁ i m j)
    rw [show fixedPieceUnconstrainedStep Kb xMb yMb αb kSb (paramPack (W₁ i)) =
        paramPack (unconstrainedGradStep Kb kindb xMb yMb αb kSb (W₁ i)) from
      (paramPack_unconstrainedGradStep_eq_fixedPiece Kb kindb xMb yMb αb kSb (W₁ i) hact).symm,
      Finset.sum_pair hl23]
    let diff := paramPack (W₁ (i + 1)) -
      (paramPack (unconstrainedGradStep Kb kindb xMb yMb αb kSb (W₁ i)) +
        (lam l2b • edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l2b +
         lam l3b • edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l3b))
    suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx Kb 1), ⟪v, diff⟫ = 0 from
      sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
    intro v
    have hl2_val : lam l2b = -(5 / 128 : ℝ) * (51 / 64 : ℝ) ^ i := by simp [lam, A]
    have hl3_val : lam l3b = -(5 / 128 : ℝ) * (51 / 64 : ℝ) ^ i := by simp [lam, A]
    rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hl2_val, hl3_val,
      real_inner_comm (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l2b) v,
      real_inner_comm (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l3b) v,
      inner_edgeConstraintNormal, inner_edgeConstraintNormal, inner_paramUnpack_eq_sum,
      inner_paramUnpack_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, sum_fin_two_k2 rfl,
      sum_fin_two_k2 rfl]
    dsimp only [W₁]
    simp only [paramUnpack_paramPack]
    rw [hunc_const _ 0 0, hunc_const _ 0 ⟨1, by decide⟩]
    simp [kindb, l2b, l3b, kSb, xMb, paramUnpack_apply, PiLp.inner_apply, Fin.sum_univ_two,
      pow_succ']; ring
  have hstep₁ : ∀ i : ℕ, IsConstrainedMinMaxStep Kb kindb (fun _ ↦ xMb) (fun _ ↦ yMb)
      (fun _ ↦ αb) kSb i (W₁ i) (W₁ (i + 1)) := fun i ↦ by
    obtain ⟨A, lam, _, _, hcs⟩ := hactive₁ i
    exact (isConstrainedMinMaxStep_iff ..).mpr ⟨A, lam, hcs⟩
  have hstep₂ : ∀ i : ℕ, IsConstrainedMinMaxStep Kb kindb (fun _ ↦ xMb) (fun _ ↦ yMb)
      (fun _ ↦ αb) kSb i (W₂ i) (W₂ (i + 1)) := by
    intro i
    let A : Finset (EdgeConstraintIdx Kb 4 kSb) := {l0b, l1b}
    let lam : EdgeConstraintIdx Kb 4 kSb → ℝ :=
      fun l ↦ if l ∈ A then -(5 / 128 : ℝ) * (51 / 64 : ℝ) ^ i else 0
    have hl01 : l0b ≠ l1b := fun h ↦ by
      have := congr_arg (fun x ↦ x.1.1) h; simp [l0b, l1b] at this
    refine (isConstrainedMinMaxStep_iff ..).mpr ⟨A, lam, (isConstrainedStep_iff ..).mpr ⟨?_,
      (isFeasibleState_edgeConstraintNormal_iff Kb kindb (fun _ ↦ xMb) kSb (i + 1)
        (W₂ (i + 1))).mpr (hfeas₂ (i + 1)),
      fun l _ ↦ by
        rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
          inner_edgeConstraintNormal_paramPack]
        rcases l with ⟨⟨m, j, k⟩, _⟩; fin_cases j; simp [kindb, W₂],
      fun l hl ↦ by
        simp only [lam, hl, ↓reduceIte]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (by positivity),
      fun l hl ↦ by simp [lam, hl]⟩⟩
    have hact : ∀ m j, IsActiveBasicIndex (kindb j) (W₂ i j) (xMb m) (kSb m j) :=
      fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (hfeas₂ i m j)
    rw [show fixedPieceUnconstrainedStep Kb xMb yMb αb kSb (paramPack (W₂ i)) =
        paramPack (unconstrainedGradStep Kb kindb xMb yMb αb kSb (W₂ i)) from
      (paramPack_unconstrainedGradStep_eq_fixedPiece Kb kindb xMb yMb αb kSb (W₂ i) hact).symm,
      Finset.sum_pair hl01]
    let diff := paramPack (W₂ (i + 1)) -
      (paramPack (unconstrainedGradStep Kb kindb xMb yMb αb kSb (W₂ i)) +
        (lam l0b • edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l0b +
         lam l1b • edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l1b))
    suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx Kb 1), ⟪v, diff⟫ = 0 from
      sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
    intro v
    have hl0_val : lam l0b = -(5 / 128 : ℝ) * (51 / 64 : ℝ) ^ i := by simp [lam, A]
    have hl1_val : lam l1b = -(5 / 128 : ℝ) * (51 / 64 : ℝ) ^ i := by simp [lam, A]
    rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hl0_val, hl1_val,
      real_inner_comm (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l0b) v,
      real_inner_comm (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb (i + 1) l1b) v,
      inner_edgeConstraintNormal, inner_edgeConstraintNormal, inner_paramUnpack_eq_sum,
      inner_paramUnpack_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one, sum_fin_two_k2 rfl,
      sum_fin_two_k2 rfl]
    dsimp only [W₂]
    simp only [paramUnpack_paramPack]
    rw [hunc_const _ 0 0, hunc_const _ 0 ⟨1, by decide⟩]
    simp [kindb, l0b, l1b, kSb, k1, xMb, paramUnpack_apply, PiLp.inner_apply, Fin.sum_univ_two,
      pow_succ']; ring
  obtain ⟨WStar', ⟨_, _, hconv, _, hstat⟩, _⟩ :=
    minmax_constrained_learning_of_stepSize Kb kindb xMb yMb αb kSb
      (by norm_num : (0 : ℝ) < μMin) (by norm_num : μMin ≤ 1) hαb hlowerb
  have hfderivStar : fderiv ℝ (fixedPieceCost Kb xMb yMb αb kSb) (paramPack WStar) = 0 := by
    rw [← fixedPieceUnconstrainedStep_eq_self_iff_fderiv_eq_zero]
    have hactS : ∀ m j, IsActiveBasicIndex (kindb j) (WStar j) (xMb m) (kSb m j) :=
      fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (hfeasStar m j)
    rw [← paramPack_unconstrainedGradStep_eq_fixedPiece Kb kindb xMb yMb αb kSb WStar hactS]
    apply congr_arg paramPack; funext j k; rw [hunc_const 1 j k]; ext r
    fin_cases r
    · simp only [WStar]; split_ifs <;> norm_num
    · rfl
  have hWStar_eq : WStar = WStar' := hstat WStar hfderivStar hfeasStar
  obtain ⟨hparam₁, hcost₁⟩ := hconv W₁ (hfeas₁ 0) hstep₁
  rw [← hWStar_eq] at hparam₁ hcost₁
  have htang_b : ∀ i : ℕ, ∀ W : (j : Fin 1) → Fin (Kb j) → EuclideanSpace ℝ (Fin 2),
      (∀ m : Fin 4, ∀ j : Fin 1, EdgeStayFeasible (kindb j) (W j) (xMb m) (kSb m j)) →
      IsTangentMetricUpperContracting (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb)
        (fun _ ↦ 1) (paramContractionOp Kb xMb αb kSb :
          EuclideanSpace ℝ (ParamIdx Kb 1) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx Kb 1))
        i (activeConstraints (edgeConstraintNormal Kb kindb (fun _ ↦ xMb) kSb)
          (fun _ _ ↦ 0) i (paramPack W)) (1 - μMin) := by
    intro i W _; rw [isTangentMetricUpperContracting_iff]; intro dx _
    simp only [ContinuousLinearMap.coe_coe, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    have hPb : ∀ p : ParamIdx Kb 1, (paramContractionOp Kb xMb αb kSb dx) p =
        (if p.2.1.val = 0 then (7 / 8 : ℝ)
         else if p.2.2 = 0 then (23 / 32 : ℝ) else (119 / 128 : ℝ)) * dx p := by
      intro ⟨j, k, r⟩; rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_four]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum]
      fin_cases j; fin_cases k <;> fin_cases r <;>
        (simp [xMb, αb, kSb, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff]; ring)
    rw [norm_sq_paramIdx_two rfl (paramContractionOp Kb xMb αb kSb dx), norm_sq_paramIdx_two rfl dx]
    simp only [hPb]; norm_num [μMin]
    nlinarith [sq_nonneg (dx ⟨0, (0, 0)⟩), sq_nonneg (dx ⟨0, (0, 1)⟩),
      sq_nonneg (dx ⟨0, (k1, 0)⟩), sq_nonneg (dx ⟨0, (k1, 1)⟩)]
  have hcontr_tan := minmax_constrained_learning_contraction_of_tangent Kb kindb
    (fun _ ↦ xMb) (fun _ ↦ yMb) (fun _ ↦ αb) kSb (by norm_num : 0 ≤ 1 - μMin)
    htang_b (hfeas₁ 0) (hfeas₂ 0) hstep₁ hstep₂
  have hne : W₁ 0 ≠ W₂ 0 := fun h ↦ by
    have h0 := congr_arg (fun W ↦ (W 0 0) 0) h; simp [W₁, W₂] at h0; norm_num at h0
  refine ⟨hxMa0, hop_ge, ⟨va, hva_mem, hva_ne⟩, hproj_a, by norm_num, htang_a, by norm_num,
    hxMb0, hαb, hlowerb, hfeas₁ 0, hfeas₂ 0, hne, hactive₁, hstep₁, hstep₂, hparam₁,
    hcost₁ (by
      rw [quadraticCost_apply, Fin.sum_univ_four, hnet_const 1 0, hnet_const 1 1,
        hnet_const 1 2, hnet_const 1 3]; simp [yMb]), hcontr_tan⟩

/-- Concrete `M = 2, N = 1` non-vacuous witness invoking `minmax_measurement_error_convergence` on
the concave side (`yMeas = ![-1, -1]`, `K = ![2]`, `kind = ![.minNeuron]`,
`xMeas = ![!₂[1, 1], !₂[1, -1]]`, `α = ![1 / 2, 1 / 4]`, `kStar _ _ = 0`), with non-scalar
measurement contraction `1 - G = diag(1 / 2, 7 / 8)` and initial cost `5 / 32`. -/
theorem minmax_measurement_error_convergence_concave_witness :
    let K : Fin 1 → ℕ := ![2]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ ⟨by fin_cases j; decide⟩
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    let yMeas : Fin 2 → ℝ := ![-1, -1]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let kStar : Fin 2 → (j : Fin 1) → Fin (K j) := fun _ _ ↦ 0
    let W : ℕ → (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun k _ r ↦ if r.val = 0 then
        WithLp.toLp 2 ![(-2 + (1 / 2 : ℝ) ^ k + (7 / 8 : ℝ) ^ k) / 2,
          ((1 / 2 : ℝ) ^ k - (7 / 8 : ℝ) ^ k) / 2] else 0
    (∀ m : Fin 2, xMeas m 0 = 1) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - measurementGramMatrix xMeas α kStar) =
      Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] ∧
    (∀ i : ℕ, ∀ m : Fin 2, ∀ j : Fin 1,
      IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j)) ∧
    (∀ i : ℕ, W (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W i)) ∧
    ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ 7 / 8 ∧
    quadraticCost K kind (W 0) xMeas yMeas α = 5 / 32 ∧
    (∀ k : ℕ,
      quadraticCost K kind (W k) xMeas yMeas α ≤
        (7 / 8 : ℝ) ^ (2 * k) * quadraticCost K kind (W 0) xMeas yMeas α) := by
  intro K _inst kind xMeas yMeas α kStar W
  have hx0 : ∀ m : Fin 2, xMeas m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hdiag : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - measurementGramMatrix xMeas α kStar) =
      Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] := by
    ext n m
    rw [Matrix.sub_apply, measurementGramMatrix_apply, Fin.sum_univ_one, sum_fin_two_k2 rfl]
    fin_cases n <;> fin_cases m
    · simp [xMeas, α, kStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.ext_iff]; norm_num
    · simp [xMeas, α, kStar, PiLp.inner_apply, Fin.sum_univ_two, Matrix.diagonal, Fin.ext_iff]
    · simp [xMeas, α, kStar, PiLp.inner_apply, Fin.sum_univ_two, Matrix.diagonal, Fin.ext_iff]
    · simp [xMeas, α, kStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.ext_iff]; norm_num
  have hact : ∀ i : ℕ, ∀ m : Fin 2, ∀ j : Fin 1,
      IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j) := by
    intro i m j; fin_cases j; rw [isActiveBasicIndex_iff]
    change ⟪xMeas m, W i 0 0⟫ = neuronEval .minNeuron (W i 0) (xMeas m)
    rw [neuronEval_minNeuron]
    refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_)
      (Finset.inf'_le (fun k : Fin (K 0) ↦ ⟪xMeas m, W i 0 k⟫) (Finset.mem_univ 0))
    have h12 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h78 : (7 / 8 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    fin_cases k
    · exact le_rfl
    · fin_cases m <;>
        (simp only [W, xMeas, PiLp.inner_apply, Fin.sum_univ_two]; norm_num; linarith)
  have hnet : ∀ i : ℕ, ∀ m : Fin 2,
      networkEval K kind (W i) (xMeas m) =
        if m = 0 then -1 + (1 / 2 : ℝ) ^ i else -1 + (7 / 8 : ℝ) ^ i := by
    intro i m
    rw [← sum_inner_activationVec_eq_networkEval (hact i m), Fin.sum_univ_one,
      Finset.sum_eq_single_of_mem (kStar m 0) (Finset.mem_univ _)
        (fun k _ hk ↦ by simp [activationVec_of_ne hk]), activationVec_self]
    fin_cases m <;> (simp [W, xMeas, kStar, PiLp.inner_apply, Fin.sum_univ_two]; ring)
  have hstep : ∀ i : ℕ, W (i + 1) = unconstrainedGradStep K kind xMeas yMeas α kStar (W i) := by
    intro i; funext j k; ext r; fin_cases j; fin_cases k
    · fin_cases r <;>
        (rw [unconstrainedGradStep_apply, Fin.sum_univ_two, hnet i 0, hnet i 1];
         simp [W, xMeas, yMeas, α, kStar, activationVec_self, pow_succ']; ring)
    · rw [unconstrainedGradStep_apply, Fin.sum_univ_two]
      have hk_ne0 : (⟨1, by decide⟩ : Fin (K 0)) ≠ kStar 0 0 := Fin.ne_of_val_ne (by simp [kStar])
      have hk_ne1 : (⟨1, by decide⟩ : Fin (K 0)) ≠ kStar 1 0 := Fin.ne_of_val_ne (by simp [kStar])
      have h10 : (⟨1, by decide⟩ : Fin (K 0)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      simp [W, activationVec_of_ne hk_ne0, activationVec_of_ne hk_ne1, h10]
  have hmat : ‖(Matrix.toEuclideanLin
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        measurementGramMatrix xMeas α kStar)).toContinuousLinearMap‖ ≤ 7 / 8 := by
    rw [hdiag, ContinuousLinearMap.opNorm_le_iff (by norm_num)]; intro u
    have hsq : ‖(Matrix.toEuclideanLin
        (Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8])).toContinuousLinearMap u‖ ^ 2 ≤
        ((7 / 8 : ℝ) * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change ((Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] *ᵥ u.ofLp) 0) ^ 2 +
          ((Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] *ᵥ u.ofLp) 1) ^ 2 ≤
        (7 / 8 : ℝ) ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
      simp [Matrix.mulVec_diagonal]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    nlinarith [norm_nonneg u, norm_nonneg ((Matrix.toEuclideanLin
      (Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8])).toContinuousLinearMap u)]
  have hcost0 : quadraticCost K kind (W 0) xMeas yMeas α = 5 / 32 := by
    rw [quadraticCost_apply, Fin.sum_univ_two, hnet 0 0, hnet 0 1]; simp [yMeas, α]; norm_num
  exact ⟨hx0, hdiag, hact, hstep, hmat, hcost0,
    minmax_measurement_error_convergence K kind xMeas yMeas α kStar (by norm_num) hmat W hact hstep⟩

/-- Non-vacuous `N = 1` joint witness invoking:
- `minmax_constrained_learning_contraction_switching` on `M = 4, N = 1` with a strictly switching
  schedule (`kSs 0 ≠ kSs 1`), never-coalescing trajectories (`∀ k, Ws₁ k ≠ Ws₂ k`), and strict
  operator contraction `7 / 8 < 1`;
- `minmax_unconstrained_learning_two_sided_rate` on the static schedule `kSc = kSs 0` with strict
  two-sided parameter bounds `0 < 1 / 2 < 7 / 8 < 1`; and
- `minmax_measurement_error_two_sided_rate` and
  `minmax_measurement_error_convergence_of_constrained_unconstrained` on the `M = 2, N = 1`
  concave-side system with non-scalar Gram contraction `diag(1 / 2, 7 / 8)`. -/
theorem minmax_switching_and_twosided_witness :
    let K : Fin 1 → ℕ := ![2]
    let _inst : ∀ j, NeZero (K j) := fun j ↦ ⟨by fin_cases j; decide⟩
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas4 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1],
        WithLp.toLp 2 ![(1 : ℝ), 1 / 2], WithLp.toLp 2 ![(1 : ℝ), -1 / 2]]
    let α4 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let kSs : ℕ → Fin 4 → (j : Fin 1) → Fin (K j) :=
      fun i m j ↦ ⟨if m.val < 2 then i % 2 else (i + 1) % 2,
        by fin_cases j; dsimp [K]; split_ifs <;> omega⟩
    let Ws₁ : ℕ → (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
    let Ws₂ : ℕ → (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ i, 0]
    let xMeas2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    let yMeas2 : Fin 2 → ℝ := ![-1, -1]
    let α2 : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let kStar2 : Fin 2 → (j : Fin 1) → Fin (K j) := fun _ _ ↦ 0
    let W2 : ℕ → (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun k _ r ↦ if r.val = 0 then
        WithLp.toLp 2 ![(-2 + (1 / 2 : ℝ) ^ k + (7 / 8 : ℝ) ^ k) / 2,
          ((1 / 2 : ℝ) ^ k - (7 / 8 : ℝ) ^ k) / 2] else 0
    (∀ m : Fin 4, xMeas4 m 0 = 1) ∧
    kSs 0 ≠ kSs 1 ∧
    (∀ k : ℕ, Ws₁ k ≠ Ws₂ k) ∧
    (∀ i : ℕ, ‖paramContractionOp K xMeas4 α4 (kSs i)‖ ≤ 7 / 8) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas4) (fun _ _ ↦ 0) (fun _ ↦ α4)
      (kSs i) i (Ws₁ i) (Ws₁ (i + 1))) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas4) (fun _ _ ↦ 0) (fun _ ↦ α4)
      (kSs i) i (Ws₂ i) (Ws₂ (i + 1))) ∧
    (∀ k : ℕ, ‖paramPack (Ws₁ k) - paramPack (Ws₂ k)‖ ≤
      (7 / 8 : ℝ) ^ k * ‖paramPack (Ws₁ 0) - paramPack (Ws₂ 0)‖) ∧
    (∀ k : ℕ,
      (1 / 2 : ℝ) ^ k * ‖paramPack (Ws₂ 0) - paramPack (Ws₁ 0)‖ ≤
        ‖paramPack (Ws₂ k) - paramPack (Ws₁ k)‖ ∧
      ‖paramPack (Ws₂ k) - paramPack (Ws₁ k)‖ ≤
        (7 / 8 : ℝ) ^ k * ‖paramPack (Ws₂ 0) - paramPack (Ws₁ 0)‖) ∧
    (∀ m : Fin 2, xMeas2 m 0 = 1) ∧
    quadraticCost K kind (W2 0) xMeas2 yMeas2 α2 = 5 / 32 ∧
    (∀ k : ℕ,
      (1 / 2 : ℝ) ^ (2 * k) * quadraticCost K kind (W2 0) xMeas2 yMeas2 α2 ≤
        quadraticCost K kind (W2 k) xMeas2 yMeas2 α2 ∧
      quadraticCost K kind (W2 k) xMeas2 yMeas2 α2 ≤
        (7 / 8 : ℝ) ^ (2 * k) * quadraticCost K kind (W2 0) xMeas2 yMeas2 α2) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas2) (fun _ ↦ yMeas2) (fun _ ↦ α2)
      kStar2 i (W2 i) (W2 (i + 1))) ∧
    (∀ k : ℕ, quadraticCost K kind (W2 k) xMeas2 yMeas2 α2 ≤
      (7 / 8 : ℝ) ^ (2 * k) * quadraticCost K kind (W2 0) xMeas2 yMeas2 α2) := by
  intro K _inst kind xMeas4 α4 kSs Ws₁ Ws₂ xMeas2 yMeas2 α2 kStar2 W2
  let k1 : Fin (K 0) := ⟨1, by decide⟩
  have hx4 : ∀ m : Fin 4, xMeas4 m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hkSs_ne : kSs 0 ≠ kSs 1 := fun h ↦ by
    have := congr_arg (fun f ↦ (f 0 0).val) h; simp [kSs] at this
  have hWs_ne : ∀ k : ℕ, Ws₁ k ≠ Ws₂ k := fun k h ↦ by
    have h0 := congr_arg (fun W ↦ (W 0 0) 0) h
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    simp [Ws₁, Ws₂] at h0; linarith
  have hkSs_parity : ∀ i : ℕ, kSs i = kSs 0 ∨ kSs i = kSs 1 := fun i ↦ by
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · left; funext m j; fin_cases j; ext; simp only [kSs, h0]; split_ifs <;> omega
    · right; funext m j; fin_cases j; ext; simp only [kSs, h1]; split_ifs <;> omega
  have hp_bounds_all : ∀ i : ℕ, ∀ v : EuclideanSpace ℝ (ParamIdx K 1),
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖paramContractionOp K xMeas4 α4 (kSs i) v‖ ∧
      ‖paramContractionOp K xMeas4 α4 (kSs i) v‖ ≤ (7 / 8 : ℝ) * ‖v‖ := by
    intro i v
    have hdiag_p :
        (∀ p : ParamIdx K 1, (paramContractionOp K xMeas4 α4 (kSs 0) v) p =
          (if p.2.1.val = 1 ∧ p.2.2 = 1 then (7 / 8 : ℝ) else 1 / 2) * v p) ∧
        (∀ p : ParamIdx K 1, (paramContractionOp K xMeas4 α4 (kSs 1) v) p =
          (if p.2.1.val = 0 ∧ p.2.2 = 1 then (7 / 8 : ℝ) else 1 / 2) * v p) := by
      constructor <;> intro ⟨j, k, r⟩ <;>
        (rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_four];
         simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_sum];
         fin_cases j; fin_cases k <;> fin_cases r <;>
           (simp [xMeas4, α4, kSs, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff]; ring))
    have hsq_bounds : ((1 / 2 : ℝ) * ‖v‖) ^ 2 ≤ ‖paramContractionOp K xMeas4 α4 (kSs i) v‖ ^ 2 ∧
        ‖paramContractionOp K xMeas4 α4 (kSs i) v‖ ^ 2 ≤ ((7 / 8 : ℝ) * ‖v‖) ^ 2 := by
      rcases hkSs_parity i with heq | heq
      · rw [heq, mul_pow, mul_pow,
          norm_sq_paramIdx_two rfl (paramContractionOp K xMeas4 α4 (kSs 0) v),
          norm_sq_paramIdx_two rfl v]
        simp only [hdiag_p.1]; norm_num
        constructor <;>
          nlinarith [sq_nonneg (v ⟨0, (0, 0)⟩), sq_nonneg (v ⟨0, (0, 1)⟩),
            sq_nonneg (v ⟨0, (k1, 0)⟩), sq_nonneg (v ⟨0, (k1, 1)⟩)]
      · rw [heq, mul_pow, mul_pow,
          norm_sq_paramIdx_two rfl (paramContractionOp K xMeas4 α4 (kSs 1) v),
          norm_sq_paramIdx_two rfl v]
        simp only [hdiag_p.2]; norm_num
        constructor <;>
          nlinarith [sq_nonneg (v ⟨0, (0, 0)⟩), sq_nonneg (v ⟨0, (0, 1)⟩),
            sq_nonneg (v ⟨0, (k1, 0)⟩), sq_nonneg (v ⟨0, (k1, 1)⟩)]
    exact ⟨by nlinarith [norm_nonneg v, norm_nonneg (paramContractionOp K xMeas4 α4 (kSs i) v)],
      by nlinarith [norm_nonneg v, norm_nonneg (paramContractionOp K xMeas4 α4 (kSs i) v)]⟩
  have hops : ∀ i : ℕ, ‖paramContractionOp K xMeas4 α4 (kSs i)‖ ≤ 7 / 8 := fun i ↦
    (ContinuousLinearMap.opNorm_le_iff (by norm_num)).mpr fun v ↦ (hp_bounds_all i v).2
  have hact_s₁ : ∀ (kS : Fin 4 → (j : Fin 1) → Fin (K j)) (i : ℕ) m j,
      IsActiveBasicIndex (kind j) (Ws₁ i j) (xMeas4 m) (kS m j) := fun _ _ _ j ↦ by
    fin_cases j
    exact (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (edgeStayFeasible_of_const_k K 0 _ _)
  have hact_s₂ : ∀ (kS : Fin 4 → (j : Fin 1) → Fin (K j)) (i : ℕ) m j,
      IsActiveBasicIndex (kind j) (Ws₂ i j) (xMeas4 m) (kS m j) := fun _ _ _ j ↦ by
    fin_cases j
    exact (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (edgeStayFeasible_of_const_k K _ _ _)
  have hstep_s₁ : ∀ (kS : Fin 4 → (j : Fin 1) → Fin (K j)) (i : ℕ),
      Ws₁ (i + 1) = unconstrainedGradStep K kind xMeas4 (fun _ ↦ 0) α4 kS (Ws₁ i) := by
    intro kS i; funext j k; ext r; fin_cases j
    have hnet0 : ∀ m : Fin 4, networkEval K kind (Ws₁ i) (xMeas4 m) = 0 := fun m ↦ by
      rw [show networkEval K kind (Ws₁ i) (xMeas4 m) = ⟪xMeas4 m, 0⟫ from
        networkEval_of_const_k K 0 (xMeas4 m) (kS m 0)]; simp
    rw [unconstrainedGradStep_apply, Fin.sum_univ_four, hnet0 0, hnet0 1, hnet0 2, hnet0 3]
    simp [Ws₁]
  have hstep_s₂ : ∀ (s : ℕ) (i : ℕ),
      Ws₂ (i + 1) = unconstrainedGradStep K kind xMeas4 (fun _ ↦ 0) α4 (kSs s) (Ws₂ i) := by
    intro s i
    have hnet2 : ∀ m : Fin 4, networkEval K kind (Ws₂ i) (xMeas4 m) = (1 / 2 : ℝ) ^ i := fun m ↦ by
      rw [show networkEval K kind (Ws₂ i) (xMeas4 m) =
          ⟪xMeas4 m, WithLp.toLp 2 ![(1 / 2 : ℝ) ^ i, 0]⟫ from
        networkEval_of_const_k K _ (xMeas4 m) (kSs s m 0)]
      simp [PiLp.inner_apply, Fin.sum_univ_two, hx4 m]
    funext j k; ext r; fin_cases j
    rw [unconstrainedGradStep_apply, Fin.sum_univ_four, hnet2 0, hnet2 1, hnet2 2, hnet2 3]
    rcases hkSs_parity s with heq | heq <;>
      rw [heq] <;> fin_cases k <;> fin_cases r <;>
        simp [Ws₂, xMeas4, α4, kSs, Fin.ext_iff, pow_succ'] <;> ring
  have htraj_s₁ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas4) (fun _ _ ↦ 0)
      (fun _ ↦ α4) (kSs i) i (Ws₁ i) (Ws₁ (i + 1)) := fun i ↦
    isConstrainedMinMaxStep_of_unconstrained kind xMeas4 (fun _ ↦ 0) α4 (kSs i) i
      (Ws₁ i) (Ws₁ (i + 1)) (hact_s₁ (kSs i) i) (hstep_s₁ (kSs i) i) (hact_s₁ (kSs i) (i + 1))
  have htraj_s₂ : ∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas4) (fun _ _ ↦ 0)
      (fun _ ↦ α4) (kSs i) i (Ws₂ i) (Ws₂ (i + 1)) := fun i ↦
    isConstrainedMinMaxStep_of_unconstrained kind xMeas4 (fun _ ↦ 0) α4 (kSs i) i
      (Ws₂ i) (Ws₂ (i + 1)) (hact_s₂ (kSs i) i) (hstep_s₂ i i) (hact_s₂ (kSs i) (i + 1))
  obtain ⟨hx2, hdiag2, hc_act, hc_step, hc_mat, hc_cost0, _⟩ :=
    minmax_measurement_error_convergence_concave_witness
  have hm_two : ∀ u : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖u‖ ≤ ‖(Matrix.toEuclideanLin ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        measurementGramMatrix xMeas2 α2 kStar2)).toContinuousLinearMap u‖ ∧
      ‖(Matrix.toEuclideanLin ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        measurementGramMatrix xMeas2 α2 kStar2)).toContinuousLinearMap u‖ ≤ (7 / 8 : ℝ) * ‖u‖ := by
    intro u; rw [hdiag2]
    set T := (Matrix.toEuclideanLin (Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8])).toContinuousLinearMap
    have hsq : ((1 / 2 : ℝ) * ‖u‖) ^ 2 ≤ ‖T u‖ ^ 2 ∧ ‖T u‖ ^ 2 ≤ ((7 / 8 : ℝ) * ‖u‖) ^ 2 := by
      rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (1 / 2 : ℝ) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) ≤
          ((Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] *ᵥ u.ofLp) 0) ^ 2 +
          ((Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] *ᵥ u.ofLp) 1) ^ 2 ∧
        ((Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] *ᵥ u.ofLp) 0) ^ 2 +
          ((Matrix.diagonal ![(1 / 2 : ℝ), 7 / 8] *ᵥ u.ofLp) 1) ^ 2 ≤
          (7 / 8 : ℝ) ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
      simp [Matrix.mulVec_diagonal]
      constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact ⟨by nlinarith [norm_nonneg u, norm_nonneg (T u)],
      by nlinarith [norm_nonneg u, norm_nonneg (T u)]⟩
  have htraj2 : ∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas2) (fun _ ↦ yMeas2)
      (fun _ ↦ α2) kStar2 i (W2 i) (W2 (i + 1)) := fun i ↦
    isConstrainedMinMaxStep_of_unconstrained kind xMeas2 yMeas2 α2 kStar2 i
      (W2 i) (W2 (i + 1)) (hc_act i) (hc_step i) (hc_act (i + 1))
  refine ⟨hx4, hkSs_ne, hWs_ne, hops, htraj_s₁, htraj_s₂,
    minmax_constrained_learning_contraction_switching K kind (fun _ ↦ xMeas4)
      (fun _ _ ↦ 0) (fun _ ↦ α4) kSs (by norm_num) hops htraj_s₁ htraj_s₂,
    minmax_unconstrained_learning_two_sided_rate K kind xMeas4 (fun _ ↦ 0) α4 (kSs 0)
      (by norm_num) (by norm_num) (hp_bounds_all 0) (hact_s₂ (kSs 0)) (hact_s₁ (kSs 0))
      (hstep_s₂ 0) (hstep_s₁ (kSs 0)),
    hx2, hc_cost0,
    minmax_measurement_error_two_sided_rate K kind xMeas2 yMeas2 α2 kStar2
      (by norm_num) (by norm_num) hm_two W2 hc_act hc_step,
    htraj2,
    minmax_measurement_error_convergence_of_constrained_unconstrained K kind xMeas2 yMeas2 α2
      kStar2 (by norm_num) hc_mat W2 (hc_act 0) (fun i m j ↦
        (edgeStayFeasible_iff_isActiveBasicIndex ..).mpr
          (by rw [← hc_step i]; exact hc_act (i + 1) m j)) htraj2⟩

end SpectralWitnesses

end Papers.arxiv_2306_09253
