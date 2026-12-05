module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Wynne, "Bayes Hilbert Spaces for
   Posterior Approximation", arXiv:2304.09053, https://arxiv.org/abs/2304.09053. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09053.MMDBridge
public import PaperLib.Optimization.FrankWolfe.LineSearch

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Hilbert Bayesian Coresets: Frank–Wolfe and Iterative Hard Thresholding

Formalization of Section 6 of George Wynne's *"Bayes Hilbert Spaces for Posterior Approximation"*
(`arXiv:2304.09053`, `Hilbert_Coresets.tex`), verified under standard Lean axioms.

## Main declarations

* `fwWeightPolytope`, `fwVertexWeight`, `fwDictSet`: Frank–Wolfe coreset polytope $\mathcal{W}$,
  scaled one-hot vertices, and dictionary image (`eq:FW_opt`).
* `isLinearMinOracle_fwDictSet_vertex_iff`, `isLinearMinOracle_fwDictSet_of_argmax`,
  `isLinearMinOracle_fwDictSet_zero_iff`: vertex LMO equivalence (`eq:inner_opt`).
* `counterexample_fw_argmin_not_lmo`: `Bool` uniform `BayesHilbertSpace` counterexample for
  `Hilbert_Coresets.tex:25, 36–37` (`argmin` violates `IsLinearMinOracle`; `argmax` satisfies it).
* `bhsRKHSIsometry`, `clrToLp`, `linearIsometrySpanEquiv`,
  `isExactLineSearchFW_fwDictSet_linearIsometry_iff`, `fw_coreset_mmd_objective_eq`,
  `fw_coreset_isMinOn_iff`, `fw_coreset_kernel_herding_equiv`: isometric trajectory and objective
  equivalence across `BayesHilbertSpace μ`, `Lp ℝ 2 μ`, `bhsRKHS μ l hlL2`, `RKHS.mmd`, and
  `Optimization.IsShortStepFW` (`eq:FW_min`–`eq:FW_kernel_con`).
* `ihtSparseSet`, `ihtSparse_objective_eq`, `ihtSparse_isMinOn_iff`: iterative hard thresholding
  set $\mathcal{W}_M$, objective equality, and `IsMinOn` equivalence (`eq:IHT_prob`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09053

open MeasureTheory ProbabilityTheory Set Filter Optimization
open scoped ENNReal NNReal InnerProductSpace BigOperators

/-! ### 1. Frank–Wolfe Polytope, Dictionary Image, and Vertex LMO (`eq:FW_opt`, `eq:inner_opt`) -/

section FrankWolfePolytope

/-- Frank–Wolfe coreset weight polytope
$\mathcal{W} = \{w \in \mathbb{R}^N : w \ge 0,\;
\sum_{n=1}^N w_n \sigma_n \le \sum_{n=1}^N \sigma_n\}$ (`Hilbert_Coresets.tex:8`). -/
@[expose] def fwWeightPolytope {N : ℕ} (σ : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {w : Fin N → ℝ | (∀ n, 0 ≤ w n) ∧ ∑ n : Fin N, w n * σ n ≤ ∑ n : Fin N, σ n}

/-- Definitional formula for `fwWeightPolytope`. -/
theorem fwWeightPolytope_def {N : ℕ} (σ : Fin N → ℝ) :
    fwWeightPolytope σ =
      {w : Fin N → ℝ | (∀ n, 0 ≤ w n) ∧ ∑ n : Fin N, w n * σ n ≤ ∑ n : Fin N, σ n} := rfl

/-- Membership characterization for `fwWeightPolytope`. -/
@[simp] theorem mem_fwWeightPolytope {N : ℕ} {σ w : Fin N → ℝ} :
    w ∈ fwWeightPolytope σ ↔ (∀ n, 0 ≤ w n) ∧ ∑ n : Fin N, w n * σ n ≤ ∑ n : Fin N, σ n :=
  Iff.rfl

/-- Convexity of `fwWeightPolytope σ`. -/
theorem convex_fwWeightPolytope {N : ℕ} (σ : Fin N → ℝ) : Convex ℝ (fwWeightPolytope σ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hw₁.1 n)) (mul_nonneg hb (hw₂.1 n)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  calc a * ∑ n : Fin N, w₁ n * σ n + b * ∑ n : Fin N, w₂ n * σ n
      ≤ a * ∑ n : Fin N, σ n + b * ∑ n : Fin N, σ n :=
        add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha) (mul_le_mul_of_nonneg_left hw₂.2 hb)
    _ = ∑ n : Fin N, σ n := by rw [← add_mul, hab, one_mul]

/-- The all-ones weight vector lies in `fwWeightPolytope σ`. -/
theorem ones_mem_fwWeightPolytope {N : ℕ} (σ : Fin N → ℝ) :
    (fun _ : Fin N ↦ (1 : ℝ)) ∈ fwWeightPolytope σ := by simp

/-- The zero weight vector lies in `fwWeightPolytope σ` whenever `0 ≤ σ n` for all `n`. -/
theorem zero_mem_fwWeightPolytope {N : ℕ} {σ : Fin N → ℝ} (hσ : ∀ n, 0 ≤ σ n) :
    (0 : Fin N → ℝ) ∈ fwWeightPolytope σ :=
  ⟨fun _ ↦ le_rfl, by simpa using Finset.sum_nonneg fun n _ ↦ hσ n⟩

/-- Compactness of `fwWeightPolytope σ` when `0 < σ n` for all `n`. -/
theorem isCompact_fwWeightPolytope {N : ℕ} {σ : Fin N → ℝ} (hσ : ∀ n, 0 < σ n) :
    IsCompact (fwWeightPolytope σ) := by
  have hK : IsCompact (Set.pi univ fun n ↦ Set.Icc 0 ((∑ k : Fin N, σ k) / σ n)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : fwWeightPolytope σ ⊆ Set.pi univ fun n ↦ Set.Icc 0 ((∑ k : Fin N, σ k) / σ n) :=
    fun w hw n _ ↦ ⟨hw.1 n, (le_div_iff₀ (hσ n)).2 ((Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (hw.1 m) (hσ m).le) (Finset.mem_univ n)).trans hw.2)⟩
  have hcl1 : IsClosed {w : Fin N → ℝ | ∀ n, 0 ≤ w n} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_Ici.preimage (continuous_apply n)
  have hcl2 : IsClosed {w : Fin N → ℝ | ∑ n : Fin N, w n * σ n ≤ ∑ k : Fin N, σ k} :=
    isClosed_le (by fun_prop) continuous_const
  exact hK.of_isClosed_subset (hcl1.inter hcl2) hsub

/-- Scaled one-hot vertex weight $v_n = (\sigma / \sigma_n) \mathbf{1}_n$ of
`fwWeightPolytope σ` (`Hilbert_Coresets.tex:8`). -/
@[expose] def fwVertexWeight {N : ℕ} (σ : Fin N → ℝ) (n : Fin N) : Fin N → ℝ :=
  fun m ↦ if m = n then (∑ k : Fin N, σ k) / σ n else 0

/-- Definitional formula for `fwVertexWeight`. -/
theorem fwVertexWeight_def {N : ℕ} (σ : Fin N → ℝ) (n : Fin N) :
    fwVertexWeight σ n = fun m ↦ if m = n then (∑ k : Fin N, σ k) / σ n else 0 := rfl

/-- Pointwise evaluation formula for `fwVertexWeight`. -/
@[simp] theorem fwVertexWeight_apply {N : ℕ} (σ : Fin N → ℝ) (n m : Fin N) :
    fwVertexWeight σ n m = if m = n then (∑ k : Fin N, σ k) / σ n else 0 := rfl

/-- Membership of each `fwVertexWeight σ n` in `fwWeightPolytope σ` when `0 < σ k` for all `k`. -/
theorem fwVertexWeight_mem {N : ℕ} {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) (n : Fin N) :
    fwVertexWeight σ n ∈ fwWeightPolytope σ := by
  refine ⟨fun m ↦ ?_, by simp [div_mul_cancel₀ _ (hσ n).ne']⟩
  rw [fwVertexWeight_apply]; split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun k _ ↦ (hσ k).le) (hσ _).le
  · exact le_rfl

/-- Evaluating the weighted dictionary sum at `fwVertexWeight σ n`. -/
theorem sum_fwVertexWeight_smul {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) {σ : Fin N → ℝ} (n : Fin N) :
    ∑ m : Fin N, fwVertexWeight σ n m • g m = ((∑ k : Fin N, σ k) / σ n) • g n := by
  simp [fwVertexWeight_apply]

/-- Dictionary image of `fwWeightPolytope σ` under $w \mapsto \sum_{n=1}^N w_n g_n$. -/
@[expose] def fwDictSet {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) (σ : Fin N → ℝ) : Set E :=
  (fun w : Fin N → ℝ ↦ ∑ n : Fin N, w n • g n) '' fwWeightPolytope σ

/-- Definitional formula for `fwDictSet`. -/
theorem fwDictSet_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) (σ : Fin N → ℝ) :
    fwDictSet g σ = (fun w : Fin N → ℝ ↦ ∑ n : Fin N, w n • g n) '' fwWeightPolytope σ := rfl

/-- Membership characterization for `fwDictSet`. -/
@[simp] theorem mem_fwDictSet {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : Fin N → E} {σ : Fin N → ℝ} {z : E} :
    z ∈ fwDictSet g σ ↔ ∃ w ∈ fwWeightPolytope σ, ∑ n : Fin N, w n • g n = z := Iff.rfl

/-- Convexity of `fwDictSet g σ`. -/
theorem convex_fwDictSet {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin N → E) (σ : Fin N → ℝ) : Convex ℝ (fwDictSet g σ) :=
  (convex_fwWeightPolytope σ).linear_image
    { toFun := fun w ↦ ∑ n : Fin N, w n • g n
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }

/-- Compactness of `fwDictSet g σ` when `0 < σ n` for all `n`. -/
theorem isCompact_fwDictSet {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ n, 0 < σ n) : IsCompact (fwDictSet g σ) :=
  (isCompact_fwWeightPolytope hσ).image (by fun_prop)

/-- Image of `fwDictSet g σ` under a linear map `T`. -/
theorem fwDictSet_map {N : ℕ} {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (T : E₁ →ₗ[ℝ] E₂) (g : Fin N → E₁) (σ : Fin N → ℝ) :
    fwDictSet (T ∘ g) σ = T '' fwDictSet g σ := by
  ext z; simp only [mem_fwDictSet, mem_image, Function.comp_apply]
  exact ⟨fun ⟨w, hw, hz⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, by simp [← hz, map_sum, map_smul]⟩,
    fun ⟨_, ⟨w, hw, rfl⟩, hz⟩ ↦ ⟨w, hw, by simp [← hz, map_sum, map_smul]⟩⟩

/-- Every point of `fwDictSet g σ` lies in the linear span of `g`. -/
theorem fwDictSet_subset_span {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin N → E) (σ : Fin N → ℝ) :
    fwDictSet g σ ⊆ (Submodule.span ℝ (Set.range g) : Set E) := by
  rintro z ⟨w, _, rfl⟩
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The full unweighted sum `∑ n, g n` lies in `fwDictSet g σ`. -/
theorem sum_mem_fwDictSet {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) (σ : Fin N → ℝ) : ∑ n : Fin N, g n ∈ fwDictSet g σ :=
  ⟨fun _ ↦ 1, ones_mem_fwWeightPolytope σ, by simp⟩

/-- Each scaled dictionary vertex `((∑ k, σ k) / σ n) • g n` lies in `fwDictSet g σ` when
`0 < σ k` for all `k`. -/
theorem fwVertex_mem_fwDictSet {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) (n : Fin N) :
    ((∑ k : Fin N, σ k) / σ n) • g n ∈ fwDictSet g σ :=
  ⟨fwVertexWeight σ n, fwVertexWeight_mem hσ n, sum_fwVertexWeight_smul g n⟩

/-- `0 ∈ fwDictSet g σ` whenever `0 ≤ σ n` for all `n`. -/
theorem zero_mem_fwDictSet {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ n, 0 ≤ σ n) : (0 : E) ∈ fwDictSet g σ :=
  ⟨0, zero_mem_fwWeightPolytope hσ, by simp⟩

private lemma inner_two_smul_sub_le_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f u a b : E) :
    ⟪(2 : ℝ) • (u - f), a⟫_ℝ ≤ ⟪(2 : ℝ) • (u - f), b⟫_ℝ ↔ ⟪f - u, b⟫_ℝ ≤ ⟪f - u, a⟫_ℝ := by
  have hrw : ∀ z : E, ⟪(2 : ℝ) • (u - f), z⟫_ℝ = -2 * ⟪f - u, z⟫_ℝ := fun z ↦ by
    rw [real_inner_smul_left, show u - f = -(f - u) by abel, inner_neg_left]; ring
  rw [hrw a, hrw b]; constructor <;> intro h <;> linarith

private lemma sum_smul_eq_sum_vertex {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) {S : ℝ} (hS : S ≠ 0) (w : Fin N → ℝ) :
    ∑ m : Fin N, w m • g m = ∑ m : Fin N, (w m * σ m / S) • ((S / σ m) • g m) :=
  Finset.sum_congr rfl fun m _ ↦ by
    rw [smul_smul, show (w m * σ m / S) * (S / σ m) = w m by field_simp [hS, (hσ m).ne']]

/-- **Vertex LMO characterization (`eq:inner_opt`)**: for `σ > 0`, a scaled vertex
`((∑ k, σ k) / σ n) • g n` is a linear-minimization oracle for `2 • (u - f)` over `fwDictSet g σ`
iff `n` maximizes `⟪f - u, ((∑ k, σ k) / σ m) • g m⟫_ℝ` and that maximum is nonnegative. -/
theorem isLinearMinOracle_fwDictSet_vertex_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) (f u : E)
    (n : Fin N) :
    IsLinearMinOracle (fwDictSet g σ) ((2 : ℝ) • (u - f))
        (((∑ k : Fin N, σ k) / σ n) • g n) ↔
      0 ≤ ⟪f - u, ((∑ k : Fin N, σ k) / σ n) • g n⟫_ℝ ∧
        ∀ m : Fin N,
          ⟪f - u, ((∑ k : Fin N, σ k) / σ m) • g m⟫_ℝ ≤
            ⟪f - u, ((∑ k : Fin N, σ k) / σ n) • g n⟫_ℝ := by
  let S : ℝ := ∑ k : Fin N, σ k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hσ k) ⟨n, Finset.mem_univ n⟩
  rw [isLinearMinOracle_iff]; constructor
  · rintro ⟨_, hle⟩; refine ⟨?_, fun m ↦ ?_⟩
    · have h0 := hle 0 (zero_mem_fwDictSet g fun k ↦ (hσ k).le)
      rwa [inner_two_smul_sub_le_iff, inner_zero_right] at h0
    · have hm := hle ((S / σ m) • g m) (fwVertex_mem_fwDictSet g hσ m)
      rwa [inner_two_smul_sub_le_iff] at hm
  · rintro ⟨hnn, hmax⟩
    refine ⟨fwVertex_mem_fwDictSet g hσ n, fun z hz ↦ ?_⟩
    rw [inner_two_smul_sub_le_iff]; rcases hz with ⟨w, hw, rfl⟩; dsimp only
    rw [sum_smul_eq_sum_vertex g hσ hS_pos.ne' w, inner_sum]
    have hstep : ∑ m : Fin N, ⟪f - u, (w m * σ m / S) • ((S / σ m) • g m)⟫_ℝ ≤
        (∑ m : Fin N, w m * σ m / S) * ⟪f - u, (S / σ n) • g n⟫_ℝ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_; rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hmax m)
        (div_nonneg (mul_nonneg (hw.1 m) (hσ m).le) hS_pos.le)
    have hcoeff : ∑ m : Fin N, w m * σ m / S ≤ 1 := by
      rw [← Finset.sum_div]; exact (div_le_one hS_pos).2 hw.2
    exact hstep.trans ((mul_le_mul_of_nonneg_right hcoeff hnn).trans_eq (one_mul _))

/-- Direct forward form of `isLinearMinOracle_fwDictSet_vertex_iff`. -/
theorem isLinearMinOracle_fwDictSet_of_argmax {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) (f u : E)
    {n : Fin N}
    (hmax : ∀ m : Fin N, ⟪f - u, ((∑ k : Fin N, σ k) / σ m) • g m⟫_ℝ ≤
      ⟪f - u, ((∑ k : Fin N, σ k) / σ n) • g n⟫_ℝ)
    (hnn : 0 ≤ ⟪f - u, ((∑ k : Fin N, σ k) / σ n) • g n⟫_ℝ) :
    IsLinearMinOracle (fwDictSet g σ) ((2 : ℝ) • (u - f))
      (((∑ k : Fin N, σ k) / σ n) • g n) :=
  (isLinearMinOracle_fwDictSet_vertex_iff g hσ f u n).2 ⟨hnn, hmax⟩

/-- Characterization of when `0` is a linear-minimization oracle over `fwDictSet g σ`. -/
theorem isLinearMinOracle_fwDictSet_zero_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) (f u : E) :
    IsLinearMinOracle (fwDictSet g σ) ((2 : ℝ) • (u - f)) 0 ↔
      ∀ m : Fin N, ⟪f - u, ((∑ k : Fin N, σ k) / σ m) • g m⟫_ℝ ≤ 0 := by
  by_cases hN : N = 0
  · subst hN; simp [fwDictSet_def, isLinearMinOracle_iff]
  · obtain ⟨n₀⟩ : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hN)
    let S : ℝ := ∑ k : Fin N, σ k
    have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hσ k) ⟨n₀, Finset.mem_univ n₀⟩
    rw [isLinearMinOracle_iff]; constructor
    · rintro ⟨_, hle⟩ m
      have hm := hle ((S / σ m) • g m) (fwVertex_mem_fwDictSet g hσ m)
      rwa [inner_two_smul_sub_le_iff, inner_zero_right] at hm
    · intro hle; refine ⟨zero_mem_fwDictSet g fun k ↦ (hσ k).le, fun z hz ↦ ?_⟩
      rw [inner_two_smul_sub_le_iff, inner_zero_right]; rcases hz with ⟨w, hw, rfl⟩; dsimp only
      rw [sum_smul_eq_sum_vertex g hσ hS_pos.ne' w, inner_sum]
      exact Finset.sum_nonpos fun m _ ↦ by
        rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (mul_nonneg (hw.1 m) (hσ m).le) hS_pos.le) (hle m)

/-- At `u = 0` and `f = ∑ m, g m`, any maximizer `n` of `⟪f - 0, (S / σ m) • g m⟫` satisfies
`0 ≤ ⟪f - 0, (S / σ n) • g n⟫` automatically. -/
theorem nonneg_inner_sum_argmax_at_zero {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : Fin N → E) {σ : Fin N → ℝ} (hσ : ∀ k, 0 < σ k) {n : Fin N}
    (hmax : ∀ m : Fin N, ⟪(∑ k : Fin N, g k) - 0, ((∑ k : Fin N, σ k) / σ m) • g m⟫_ℝ ≤
      ⟪(∑ k : Fin N, g k) - 0, ((∑ k : Fin N, σ k) / σ n) • g n⟫_ℝ) :
    0 ≤ ⟪(∑ k : Fin N, g k) - 0, ((∑ k : Fin N, σ k) / σ n) • g n⟫_ℝ := by
  let S : ℝ := ∑ k : Fin N, σ k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hσ k) ⟨n, Finset.mem_univ n⟩
  have hf_eq : ∑ m : Fin N, g m = ∑ m : Fin N, (σ m / S) • ((S / σ m) • g m) := by
    simpa using sum_smul_eq_sum_vertex g hσ hS_pos.ne' (fun _ ↦ 1)
  have h2 : ⟪(∑ k : Fin N, g k) - 0, ∑ m : Fin N, g m⟫_ℝ =
      ∑ m : Fin N, (σ m / S) * ⟪(∑ k : Fin N, g k) - 0, (S / σ m) • g m⟫_ℝ := by
    refine (congrArg (⟪(∑ k : Fin N, g k) - 0, ·⟫_ℝ) hf_eq).trans ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun m _ ↦ real_inner_smul_right _ _ _
  have hle : ‖∑ k : Fin N, g k‖ ^ 2 ≤ ⟪(∑ k : Fin N, g k) - 0, (S / σ n) • g n⟫_ℝ := calc
    ‖∑ k : Fin N, g k‖ ^ 2 = ⟪(∑ k : Fin N, g k) - 0, ∑ m : Fin N, g m⟫_ℝ := by
      rw [sub_zero, real_inner_self_eq_norm_sq]
    _ = ∑ m : Fin N, (σ m / S) * ⟪(∑ k : Fin N, g k) - 0, (S / σ m) • g m⟫_ℝ := h2
    _ ≤ (∑ m : Fin N, σ m / S) * ⟪(∑ k : Fin N, g k) - 0, (S / σ n) • g n⟫_ℝ := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hmax m) (div_nonneg (hσ m).le hS_pos.le)
    _ = ⟪(∑ k : Fin N, g k) - 0, (S / σ n) • g n⟫_ℝ := by
      rw [← Finset.sum_div, div_self hS_pos.ne', one_mul]
  exact (sq_nonneg _).trans hle

end FrankWolfePolytope

/-! ### 2. Counterexample to Printed `argmin` Sign (`Hilbert_Coresets.tex:25, 36–37`) -/

section ArgminErratumCounterexample

private def boolUniform : Measure Bool :=
  (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) +
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false)

private lemma boolUniform_isProbabilityMeasure : IsProbabilityMeasure boolUniform := ⟨by
  simp only [boolUniform, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.coe_add]; norm_num⟩

private lemma boolUniform_integral (h : Bool → ℝ) :
    ∫ b, h b ∂boolUniform = (1 / 2 : ℝ) * h true + (1 / 2 : ℝ) * h false := by
  have h1 : IsFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have h2 : IsFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [boolUniform, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · norm_num [ENNReal.toReal_ofReal]
  all_goals exact Integrable.of_finite

private lemma boolUniform_average (h : Bool → ℝ) :
    ⨍ b, h b ∂boolUniform = (1 / 2 : ℝ) * h true + (1 / 2 : ℝ) * h false := by
  have := boolUniform_isProbabilityMeasure; rw [average_eq_integral, boolUniform_integral]

/-- **Counterexample to printed `argmin` sign (`Hilbert_Coresets.tex:25, 36–37`)**: on the
uniform `Bool` Bayes
Hilbert space with `N = 2` nontrivial likelihoods (`σ = (1, 2)`), `eq:FW_update`,
`eq:FW_kernel_update`, and `eq:FW_kernel_con` write `argmin` instead of `argmax`. At `u = 0`,
`n = 0` strictly minimizes the inner product (`-3 < 3`) and violates `IsLinearMinOracle` in
`Lp ℝ 2 μ`, `bhsRKHS μ l hlL2`, and `BayesHilbertSpace μ`, whereas `n = 1` satisfies it. -/
theorem counterexample_fw_argmin_not_lmo :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (l : Bool → Fin 2 → ℝ)
      (hlm : ∀ n : Fin 2, AEMeasurable (fun θ ↦ l θ n) μ)
      (hlpos : ∀ n : Fin 2, ∀ᵐ θ ∂μ, 0 < l θ n)
      (hlL2 : ∀ n : Fin 2, MemLp (fun θ ↦ Real.log (l θ n)) 2 μ),
      let σ : Fin 2 → ℝ := fun n ↦ ‖phiMuLp μ l n (hlL2 n)‖
      let gL2 : Fin 2 → Lp ℝ 2 μ := fun n ↦ phiMuLp μ l n (hlL2 n)
      let fL2 : Lp ℝ 2 μ := ∑ n : Fin 2, gL2 n
      let gK : Fin 2 → bhsRKHS μ l hlL2 := fun n ↦ bhsRKHSFeature μ l hlL2 n
      let fK : bhsRKHS μ l hlL2 := ∑ n : Fin 2, gK n
      let gBHS : Fin 2 → BayesHilbertSpace μ :=
        fun n ↦ likelihoodBHS l n (hlm n) (hlpos n) (hlL2 n)
      let fBHS : BayesHilbertSpace μ := ∑ n : Fin 2, gBHS n
      (∀ n : Fin 2, 0 < σ n) ∧
      (⟪fL2 - 0, ((∑ k, σ k) / σ 0) • gL2 0⟫_ℝ < ⟪fL2 - 0, ((∑ k, σ k) / σ 1) • gL2 1⟫_ℝ) ∧
      (⟪fK - 0, ((∑ k, σ k) / σ 0) • gK 0⟫_ℝ < ⟪fK - 0, ((∑ k, σ k) / σ 1) • gK 1⟫_ℝ) ∧
      (⟪fBHS - 0, ((∑ k, σ k) / σ 0) • gBHS 0⟫_ℝ <
        ⟪fBHS - 0, ((∑ k, σ k) / σ 1) • gBHS 1⟫_ℝ) ∧
      ¬ IsLinearMinOracle (fwDictSet gL2 σ) ((2 : ℝ) • (0 - fL2))
          (((∑ k, σ k) / σ 0) • gL2 0) ∧
      ¬ IsLinearMinOracle (fwDictSet gK σ) ((2 : ℝ) • (0 - fK))
          (((∑ k, σ k) / σ 0) • gK 0) ∧
      ¬ IsLinearMinOracle (fwDictSet gBHS σ) ((2 : ℝ) • (0 - fBHS))
          (((∑ k, σ k) / σ 0) • gBHS 0) ∧
      IsLinearMinOracle (fwDictSet gL2 σ) ((2 : ℝ) • (0 - fL2))
          (((∑ k, σ k) / σ 1) • gL2 1) ∧
      IsLinearMinOracle (fwDictSet gK σ) ((2 : ℝ) • (0 - fK))
          (((∑ k, σ k) / σ 1) • gK 1) ∧
      IsLinearMinOracle (fwDictSet gBHS σ) ((2 : ℝ) • (0 - fBHS))
          (((∑ k, σ k) / σ 1) • gBHS 1) := by
  let μ : Measure Bool := boolUniform
  have hprob : IsProbabilityMeasure μ := boolUniform_isProbabilityMeasure
  let l : Bool → Fin 2 → ℝ := fun b n ↦
    if n = 0 then (if b then Real.exp 1 else Real.exp (-1))
    else (if b then Real.exp (-2) else Real.exp 2)
  have hlm : ∀ n : Fin 2, AEMeasurable (fun θ ↦ l θ n) μ :=
    fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hlpos : ∀ n : Fin 2, ∀ᵐ θ ∂μ, 0 < l θ n := fun n ↦
    Filter.Eventually.of_forall fun θ ↦ by fin_cases n <;> cases θ <;> simp [l, Real.exp_pos]
  have hlL2 : ∀ n : Fin 2, MemLp (fun θ ↦ Real.log (l θ n)) 2 μ := fun n ↦
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun θ ↦ by fin_cases n <;> cases θ <;> norm_num [l])
  refine ⟨μ, hprob, l, hlm, hlpos, hlL2, ?_⟩
  intro σ gL2 fL2 gK fK gBHS fBHS
  have hphi : ∀ n : Fin 2, ∀ b : Bool,
      phiMu μ l n b = if n = 0 then (if b then 1 else -1) else (if b then -2 else 2) := by
    intro n b; rw [phiMu_def, boolUniform_average]; fin_cases n <;> cases b <;> norm_num [l]
  have hL2_inner : ∀ a b : Fin 2, ⟪gL2 a, gL2 b⟫_ℝ =
      (1 / 2 : ℝ) * phiMu μ l a true * phiMu μ l b true +
        (1 / 2 : ℝ) * phiMu μ l a false * phiMu μ l b false := fun a b ↦ by
    dsimp only [gL2]; rw [L2.inner_def]
    have hint : ∫ θ, ⟪(phiMuLp μ l a (hlL2 a) : Bool → ℝ) θ,
        (phiMuLp μ l b (hlL2 b) : Bool → ℝ) θ⟫_ℝ ∂μ =
        ∫ θ, phiMu μ l a θ * phiMu μ l b θ ∂μ := integral_congr_ae (by
      filter_upwards [phiMuLp_coeFn μ l a (hlL2 a), phiMuLp_coeFn μ l b (hlL2 b)] with θ ha hb
      rw [ha, hb]; simp [mul_comm])
    rw [hint, boolUniform_integral]; ring
  have h00 : ⟪gL2 0, gL2 0⟫_ℝ = 1 := by rw [hL2_inner, hphi 0 true, hphi 0 false]; norm_num
  have h11 : ⟪gL2 1, gL2 1⟫_ℝ = 4 := by rw [hL2_inner, hphi 1 true, hphi 1 false]; norm_num
  have h01 : ⟪gL2 0, gL2 1⟫_ℝ = -2 := by
    rw [hL2_inner, hphi 0 true, hphi 1 true, hphi 0 false, hphi 1 false]; norm_num
  have h10 : ⟪gL2 1, gL2 0⟫_ℝ = -2 := by rw [real_inner_comm, h01]
  have hσ0 : σ 0 = 1 := by
    nlinarith [real_inner_self_eq_norm_sq (gL2 0), norm_nonneg (gL2 0)]
  have hσ1 : σ 1 = 2 := by
    nlinarith [real_inner_self_eq_norm_sq (gL2 1), norm_nonneg (gL2 1)]
  have hσ_pos : ∀ n : Fin 2, 0 < σ n := fun n ↦ by fin_cases n <;> simp [hσ0, hσ1]
  have hS : ∑ k : Fin 2, σ k = 3 := by rw [Fin.sum_univ_two, hσ0, hσ1]; norm_num
  have hL2_0 : ⟪fL2 - 0, ((∑ k, σ k) / σ 0) • gL2 0⟫_ℝ = -3 := by
    simp only [fL2, sub_zero, Fin.sum_univ_two, hS, hσ0, div_one, real_inner_smul_right,
      inner_add_left, h00, h10]; norm_num
  have hL2_1 : ⟪fL2 - 0, ((∑ k, σ k) / σ 1) • gL2 1⟫_ℝ = 3 := by
    simp only [fL2, sub_zero, Fin.sum_univ_two, hS, hσ1, real_inner_smul_right,
      inner_add_left, h01, h11]; norm_num
  have hK_eq : ∀ n : Fin 2, ⟪fK - 0, ((∑ k, σ k) / σ n) • gK n⟫_ℝ =
      ⟪fL2 - 0, ((∑ k, σ k) / σ n) • gL2 n⟫_ℝ := fun n ↦ by
    simp only [fK, fL2, sub_zero, Fin.sum_univ_two, real_inner_smul_right, inner_add_left, gK,
      inner_bhsRKHSFeature, bhsKernel_apply]; rfl
  have hBHS_eq : ∀ n : Fin 2, ⟪fBHS - 0, ((∑ k, σ k) / σ n) • gBHS n⟫_ℝ =
      ⟪fL2 - 0, ((∑ k, σ k) / σ n) • gL2 n⟫_ℝ := fun n ↦ by
    have hclr : ∀ a b : Fin 2, ⟪gBHS a, gBHS b⟫_ℝ = ⟪gL2 a, gL2 b⟫_ℝ := fun a b ↦ by
      rw [← (clrEquiv μ).inner_map_map]
      change ⟪((clrEquiv μ (gBHS a) : meanZeroLp ℝ μ) : Lp ℝ 2 μ),
        ((clrEquiv μ (gBHS b) : meanZeroLp ℝ μ) : Lp ℝ 2 μ)⟫_ℝ = _
      simp only [gBHS, gL2, clrEquiv_likelihoodBHS]
    simp only [fBHS, fL2, sub_zero, Fin.sum_univ_two, real_inner_smul_right, inner_add_left, hclr]
  have hK0 := (hK_eq 0).trans hL2_0; have hK1 := (hK_eq 1).trans hL2_1
  have hBHS0 := (hBHS_eq 0).trans hL2_0; have hBHS1 := (hBHS_eq 1).trans hL2_1
  refine ⟨hσ_pos, by linarith, by linarith, by linarith,
    fun h ↦ by linarith [((isLinearMinOracle_fwDictSet_vertex_iff gL2 hσ_pos fL2 0 0).1 h).1],
    fun h ↦ by linarith [((isLinearMinOracle_fwDictSet_vertex_iff gK hσ_pos fK 0 0).1 h).1],
    fun h ↦ by linarith [((isLinearMinOracle_fwDictSet_vertex_iff gBHS hσ_pos fBHS 0 0).1 h).1],
    isLinearMinOracle_fwDictSet_of_argmax gL2 hσ_pos fL2 0
      (fun m ↦ by fin_cases m <;> dsimp <;> linarith) (by linarith),
    isLinearMinOracle_fwDictSet_of_argmax gK hσ_pos fK 0
      (fun m ↦ by fin_cases m <;> dsimp <;> linarith) (by linarith),
    isLinearMinOracle_fwDictSet_of_argmax gBHS hσ_pos fBHS 0
      (fun m ↦ by fin_cases m <;> dsimp <;> linarith) (by linarith)⟩

end ArgminErratumCounterexample

/-! ### 3. Isometric Trajectory Equivalence (`eq:FW_min`–`eq:FW_kernel_con`) -/

section IsometricTrajectoryEquivalence

section SpanIsometry

/-- Linear isometry from `bhsRKHS μ l hlL2` into `Lp ℝ 2 μ` sending
`bhsRKHSFeature μ l hlL2 a` to `phiMuLp μ l a (hlL2 a)`. -/
@[expose] def bhsRKHSIsometry {Θ 𝒳 : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) :
    bhsRKHS μ l hlL2 →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Matrix.PosSemidef.kolmogorovIsometry (bhsKernel_posSemidef μ l hlL2)
    (fun a ↦ phiMuLp μ l a (hlL2 a)) (fun a b ↦ (bhsKernel_apply μ l hlL2 a b).symm)

/-- Definitional formula for `bhsRKHSIsometry`. -/
theorem bhsRKHSIsometry_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) :
    bhsRKHSIsometry μ l hlL2 =
      Matrix.PosSemidef.kolmogorovIsometry (bhsKernel_posSemidef μ l hlL2)
        (fun a ↦ phiMuLp μ l a (hlL2 a)) (fun a b ↦ (bhsKernel_apply μ l hlL2 a b).symm) := rfl

/-- Evaluation of `bhsRKHSIsometry` on a canonical feature vector `bhsRKHSFeature`. -/
@[simp] theorem bhsRKHSIsometry_apply {Θ 𝒳 : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) (a : 𝒳) :
    bhsRKHSIsometry μ l hlL2 (bhsRKHSFeature μ l hlL2 a) = phiMuLp μ l a (hlL2 a) := by
  rw [bhsRKHSIsometry_def, bhsRKHSFeature_def, Matrix.PosSemidef.kolmogorovIsometry_apply]

/-- Linear isometry from `BayesHilbertSpace μ` into `Lp ℝ 2 μ` induced by `clrLp μ`. -/
@[expose] def clrToLp {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ] :
    BayesHilbertSpace μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (meanZeroLp ℝ μ).subtypeₗᵢ.comp (clrLp μ)

/-- Definitional formula for `clrToLp`. -/
theorem clrToLp_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ] :
    clrToLp μ = (meanZeroLp ℝ μ).subtypeₗᵢ.comp (clrLp μ) := rfl

/-- Evaluation of `clrToLp μ` on `likelihoodBHS`. -/
@[simp] theorem clrToLp_likelihoodBHS {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (z : 𝒳)
    (hlm : AEMeasurable (fun θ ↦ l θ z) μ) (hlpos : ∀ᵐ θ ∂μ, 0 < l θ z)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ z)) 2 μ) :
    clrToLp μ (likelihoodBHS l z hlm hlpos hlL2) = phiMuLp μ l z hlL2 := by
  rw [clrToLp_def, LinearIsometry.coe_comp, Function.comp_apply, Submodule.coe_subtypeₗᵢ,
    Submodule.subtype_apply, ← coe_clrEquiv, clrEquiv_likelihoodBHS]

/-- Evaluation of `clrToLp μ` on `coresetBHS π₀ l w z ... - π₀`. -/
theorem clrToLp_coresetBHS_sub_prior {M : ℕ} {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ)
    (z : Fin M → 𝒳) (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hzL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    clrToLp μ (coresetBHS π₀ l w z hzm hzpos hzL2 - π₀) =
      ∑ m : Fin M, w m • phiMuLp μ l (z m) (hzL2 m) := by
  rw [clrToLp_def, LinearIsometry.coe_comp, Function.comp_apply, Submodule.coe_subtypeₗᵢ,
    Submodule.subtype_apply, ← coe_clrEquiv, clrEquiv_coresetBHS_sub_prior]

/-- Linear isometric equivalence between the finite-dimensional dictionary spans of `g` and
`T ∘ g` induced by any linear isometry `T : E₁ →ₗᵢ[ℝ] E₂`. -/
def linearIsometrySpanEquiv {N : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) :
    Submodule.span ℝ (Set.range g) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range (T ∘ g)) := by
  have hmem : ∀ z ∈ Submodule.span ℝ (Set.range g),
      T z ∈ Submodule.span ℝ (Set.range (T ∘ g)) := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem _ hy => obtain ⟨n, rfl⟩ := hy; exact Submodule.subset_span ⟨n, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa [map_add] using Submodule.add_mem _ hx hy
    | smul a _ _ hx => simpa [map_smul] using Submodule.smul_mem _ a hx
  have hsurj : ∀ y ∈ Submodule.span ℝ (Set.range (T ∘ g)),
      ∃ z ∈ Submodule.span ℝ (Set.range g), T z = y := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hy => obtain ⟨n, rfl⟩ := hy; exact ⟨g n, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero T⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨zx, hzx, rfl⟩ := hx; obtain ⟨zy, hzy, rfl⟩ := hy
      exact ⟨zx + zy, Submodule.add_mem _ hzx hzy, map_add T zx zy⟩
    | smul a _ _ hx =>
      obtain ⟨zx, hzx, rfl⟩ := hx; exact ⟨a • zx, Submodule.smul_mem _ a hzx, map_smul T a zx⟩
  exact LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun z ↦ ⟨T z.1, hmem z.1 z.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add T x.1 y.1)
          map_smul' := fun a x ↦ Subtype.ext (map_smul T a x.1) }
      norm_map' := fun z ↦ T.norm_map z.1 }
    fun y ↦ by obtain ⟨z, hz, hy⟩ := hsurj y.1 y.2; exact ⟨⟨z, hz⟩, Subtype.ext hy⟩

/-- Underlying action of `linearIsometrySpanEquiv T g` agrees with `T`. -/
@[simp] theorem linearIsometrySpanEquiv_apply {N : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) (z : Submodule.span ℝ (Set.range g)) :
    ((linearIsometrySpanEquiv T g z : Submodule.span ℝ (Set.range (T ∘ g))) : E₂) = T z.1 := by
  rfl

private lemma isLinearMinOracle_submodule_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) {X : Set E} (hXS : X ⊆ (S : Set E))
    {f u v : S} :
    IsLinearMinOracle (S.subtype ⁻¹' X) ((2 : ℝ) • (u - f)) v ↔
      IsLinearMinOracle X ((2 : ℝ) • (u.1 - f.1)) v.1 := by
  simp only [isLinearMinOracle_iff, mem_preimage, Submodule.coe_subtype]
  exact ⟨fun ⟨hv, hle⟩ ↦ ⟨hv, fun z hz ↦ by simpa [Submodule.coe_inner] using hle ⟨z, hXS hz⟩ hz⟩,
    fun ⟨hv, hle⟩ ↦ ⟨hv, fun z hz ↦ by simpa [Submodule.coe_inner] using hle z.1 hz⟩⟩

private lemma isExactLineSearchFW_submodule_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) {X : Set E} (hXS : X ⊆ (S : Set E))
    {f : S} {u : ℕ → S} :
    IsExactLineSearchFW (S.subtype ⁻¹' X) (fun z ↦ ‖z - f‖ ^ 2) (fun z ↦ (2 : ℝ) • (z - f)) u ↔
      IsExactLineSearchFW X (fun z ↦ ‖z - f.1‖ ^ 2) (fun z ↦ (2 : ℝ) • (z - f.1))
        (fun t ↦ (u t).1) := by
  have hseq_iff : ∀ v : ℕ → S, ∀ γ : ℕ → ℝ,
      IsFrankWolfeSeq (S.subtype ⁻¹' X) (fun z ↦ (2 : ℝ) • (z - f)) u v γ ↔
        IsFrankWolfeSeq X (fun z ↦ (2 : ℝ) • (z - f.1)) (fun t ↦ (u t).1) (fun t ↦ (v t).1)
          γ := fun v γ ↦ by
    simp only [isFrankWolfeSeq_iff, mem_preimage, Submodule.coe_subtype]
    refine and_congr_right fun _ ↦ forall_congr' fun t ↦
      and_congr (isLinearMinOracle_submodule_iff S hXS) (and_congr_right fun _ ↦ ?_)
    rw [Subtype.ext_iff, S.coe_add, S.coe_smul, S.coe_smul]
  refine ⟨fun ⟨v, γ, hseq, hmin⟩ ↦ ⟨fun t ↦ (v t).1, γ, (hseq_iff v γ).1 hseq, fun t ↦ ?_⟩,
      fun ⟨v, γ, hseq, hmin⟩ ↦
        ⟨fun t ↦ ⟨v t, hXS (hseq.oracle t).mem⟩, γ, (hseq_iff _ γ).2 hseq, fun t ↦ ?_⟩⟩ <;>
    · convert hmin t using 1; ext η; simp

private lemma isExactLineSearchFW_half_norm_sub_sq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (q : E) (u : ℕ → E) :
    IsExactLineSearchFW X (fun z ↦ 1 / 2 * ‖z - q‖ ^ 2) (fun z ↦ z - q) u ↔
      IsExactLineSearchFW X (fun z ↦ ‖z - q‖ ^ 2) (fun z ↦ (2 : ℝ) • (z - q)) u := by
  rw [show (fun z : E ↦ 1 / 2 * ‖z - q‖ ^ 2) = fun z ↦ (2 : ℝ)⁻¹ * ‖z - q‖ ^ 2 by
      ext z; rw [one_div],
    show (fun z : E ↦ z - q) = fun z ↦ (2 : ℝ)⁻¹ • ((2 : ℝ) • (z - q)) by
      ext z; rw [smul_smul]; norm_num]
  exact isExactLineSearchFW_const_mul_iff (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)

private lemma isExactLineSearchFW_half_iff_isShortStepFW_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hX : Convex ℝ X) (q : E) (u : ℕ → E) :
    IsExactLineSearchFW X (fun z ↦ 1 / 2 * ‖z - q‖ ^ 2) (fun z ↦ z - q) u ↔
      IsShortStepFW X 1 (fun z ↦ z - q) u := by
  rw [isExactLineSearchFW_half_norm_sub_sq_iff,
    isExactLineSearchFW_iff_isShortStepFW_norm_sub_sq hX q u]
  conv_rhs =>
    rw [show (fun z : E ↦ z - q) = fun z ↦ (2 : ℝ)⁻¹ • ((2 : ℝ) • (z - q)) by
        ext z; rw [smul_smul]; norm_num, show (1 : ℝ) = (2 : ℝ)⁻¹ * 2 by norm_num]
  exact (isShortStepFW_const_mul_iff (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).symm

/-- Exact line-search Frank–Wolfe on `fwDictSet g σ` for `1 / 2 * ‖z - f‖ ^ 2` with gradient
`z - f` coincides with `IsShortStepFW` with parameter `L = 1`. -/
theorem isExactLineSearchFW_iff_isShortStepFW_fwDictSet {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Fin N → E) (σ : Fin N → ℝ) (f : E)
    (u : ℕ → E) :
    IsExactLineSearchFW (fwDictSet g σ) (fun z ↦ 1 / 2 * ‖z - f‖ ^ 2) (fun z ↦ z - f) u ↔
      IsShortStepFW (fwDictSet g σ) 1 (fun z ↦ z - f) u :=
  isExactLineSearchFW_half_iff_isShortStepFW_one (convex_fwDictSet g σ) f u

private lemma linearIsometrySpanEquiv_adj {N : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) (a : Submodule.span ℝ (Set.range g))
    (b : Submodule.span ℝ (Set.range (T ∘ g))) :
    ⟪(linearIsometrySpanEquiv T g).toLinearEquiv a, b⟫_ℝ =
      ⟪a, (linearIsometrySpanEquiv T g).symm.toLinearMap b⟫_ℝ := by
  change ⟪linearIsometrySpanEquiv T g a, b⟫_ℝ = ⟪a, (linearIsometrySpanEquiv T g).symm b⟫_ℝ
  rw [← (linearIsometrySpanEquiv T g).inner_map_map a _,
    (linearIsometrySpanEquiv T g).apply_symm_apply]

private lemma linearIsometrySpanEquiv_preimage_fwDictSet {N : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) (σ : Fin N → ℝ) :
    (linearIsometrySpanEquiv T g).toLinearEquiv ⁻¹'
        ((Submodule.span ℝ (Set.range (T ∘ g))).subtype ⁻¹' fwDictSet (T ∘ g) σ) =
      (Submodule.span ℝ (Set.range g)).subtype ⁻¹' fwDictSet g σ := by
  ext a; simp only [mem_preimage, LinearIsometryEquiv.coe_toLinearEquiv, Submodule.coe_subtype]
  rw [linearIsometrySpanEquiv_apply, ← LinearIsometry.coe_toLinearMap, fwDictSet_map]
  exact T.injective.mem_set_image

/-- Preimage invariance of `IsLinearMinOracle` on `fwDictSet g σ` under any linear isometry
`T : E₁ →ₗᵢ[ℝ] E₂`, proved via `linearIsometrySpanEquiv` and
`Optimization.isLinearMinOracle_preimage_iff`. -/
theorem isLinearMinOracle_fwDictSet_linearIsometry_iff {N : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) (σ : Fin N → ℝ)
    {f u v : E₁} (hf : f ∈ Submodule.span ℝ (Set.range g))
    (hu : u ∈ Submodule.span ℝ (Set.range g)) (hv : v ∈ Submodule.span ℝ (Set.range g)) :
    IsLinearMinOracle (fwDictSet g σ) ((2 : ℝ) • (u - f)) v ↔
      IsLinearMinOracle (fwDictSet (T ∘ g) σ) ((2 : ℝ) • (T u - T f)) (T v) := by
  let S₁ := Submodule.span ℝ (Set.range g); let Φ := linearIsometrySpanEquiv T g
  let f₁ : S₁ := ⟨f, hf⟩; let u₁ : S₁ := ⟨u, hu⟩; let v₁ : S₁ := ⟨v, hv⟩
  have hg₁ : Φ.symm.toLinearMap ((2 : ℝ) • (Φ u₁ - Φ f₁)) = (2 : ℝ) • (u₁ - f₁) := by
    change Φ.symm ((2 : ℝ) • (Φ u₁ - Φ f₁)) = (2 : ℝ) • (u₁ - f₁)
    rw [map_smul, map_sub, Φ.symm_apply_apply, Φ.symm_apply_apply]
  rw [← isLinearMinOracle_submodule_iff S₁ (fwDictSet_subset_span g σ) (f := f₁) (u := u₁)
      (v := v₁), ← linearIsometrySpanEquiv_preimage_fwDictSet T g σ, ← hg₁,
    isLinearMinOracle_preimage_iff (linearIsometrySpanEquiv_adj T g),
    isLinearMinOracle_submodule_iff (Submodule.span ℝ (Set.range (T ∘ g)))
      (fwDictSet_subset_span (T ∘ g) σ)]
  rfl

/-- Isometric equivalence of exact line-search Frank–Wolfe trajectories on `fwDictSet g σ`
under any linear isometry `T : E₁ →ₗᵢ[ℝ] E₂`, proved via `linearIsometrySpanEquiv`,
`Optimization.isExactLineSearchFW_preimage_iff`, and
`Optimization.isExactLineSearchFW_const_mul_iff`. -/
theorem isExactLineSearchFW_fwDictSet_linearIsometry_iff {N : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) (σ : Fin N → ℝ)
    {f : E₁} (hf : f ∈ Submodule.span ℝ (Set.range g)) (u : ℕ → E₁) :
    IsExactLineSearchFW (fwDictSet g σ) (fun z ↦ 1 / 2 * ‖z - f‖ ^ 2) (fun z ↦ z - f) u ↔
      IsExactLineSearchFW (fwDictSet (T ∘ g) σ) (fun z ↦ 1 / 2 * ‖z - T f‖ ^ 2)
        (fun z ↦ z - T f) (fun t ↦ T (u t)) := by
  let S₁ := Submodule.span ℝ (Set.range g); let S₂ := Submodule.span ℝ (Set.range (T ∘ g))
  let Φ := linearIsometrySpanEquiv T g
  have hX₁ := fwDictSet_subset_span g σ; have hX₂ := fwDictSet_subset_span (T ∘ g) σ
  rw [isExactLineSearchFW_half_norm_sub_sq_iff, isExactLineSearchFW_half_norm_sub_sq_iff]
  have transfer : ∀ (hu : ∀ t, u t ∈ S₁),
      IsExactLineSearchFW (fwDictSet g σ) (fun z ↦ ‖z - f‖ ^ 2) (fun z ↦ (2 : ℝ) • (z - f)) u ↔
        IsExactLineSearchFW (fwDictSet (T ∘ g) σ) (fun z ↦ ‖z - T f‖ ^ 2)
          (fun z ↦ (2 : ℝ) • (z - T f)) (fun t ↦ T (u t)) := fun hu ↦ by
    let f₁ : S₁ := ⟨f, hf⟩; let u₁ : ℕ → S₁ := fun t ↦ ⟨u t, hu t⟩
    have hpreFW := isExactLineSearchFW_preimage_iff (Φ := Φ.toLinearEquiv)
      (Φ_adj := Φ.symm.toLinearMap) (linearIsometrySpanEquiv_adj T g)
      (X₂ := S₂.subtype ⁻¹' fwDictSet (T ∘ g) σ)
      (f₂ := fun z ↦ ‖z - Φ f₁‖ ^ 2) (g₂ := fun z ↦ (2 : ℝ) • (z - Φ f₁)) (x := u₁)
    have hnorm : (fun z : S₁ ↦ ‖Φ.toLinearEquiv z - Φ f₁‖ ^ 2) = fun z : S₁ ↦ ‖z - f₁‖ ^ 2 :=
      funext fun z ↦ by change ‖Φ z - Φ f₁‖ ^ 2 = ‖z - f₁‖ ^ 2; rw [← map_sub, Φ.norm_map]
    have hgrad_pre : (fun z : S₁ ↦ Φ.symm.toLinearMap ((2 : ℝ) • (Φ.toLinearEquiv z - Φ f₁))) =
        fun z : S₁ ↦ (2 : ℝ) • (z - f₁) := funext fun z ↦ by
      change Φ.symm ((2 : ℝ) • (Φ z - Φ f₁)) = (2 : ℝ) • (z - f₁)
      rw [map_smul, map_sub, Φ.symm_apply_apply, Φ.symm_apply_apply]
    rw [linearIsometrySpanEquiv_preimage_fwDictSet T g σ, hnorm, hgrad_pre] at hpreFW
    have hsub2 := isExactLineSearchFW_submodule_iff S₂ hX₂ (f := Φ f₁) (u := fun t ↦ Φ (u₁ t))
    rw [show (Φ f₁ : E₂) = T f from linearIsometrySpanEquiv_apply T g f₁,
      show (fun t ↦ (Φ (u₁ t) : E₂)) = fun t ↦ T (u t) from
        funext fun t ↦ linearIsometrySpanEquiv_apply T g (u₁ t)] at hsub2
    exact (isExactLineSearchFW_submodule_iff S₁ hX₁ (f := f₁) (u := u₁)).symm.trans
      (hpreFW.trans hsub2)
  refine ⟨fun h ↦ (transfer fun t ↦ hX₁ (h.mem (convex_fwDictSet g σ) t)).1 h, fun h ↦ ?_⟩
  refine (transfer fun t ↦ ?_).2 h
  have ht := h.mem (convex_fwDictSet (T ∘ g) σ) t
  rw [← LinearIsometry.coe_toLinearMap, fwDictSet_map] at ht
  obtain ⟨y, hy, hyT⟩ := ht; rw [← T.injective hyT]; exact hX₁ hy

/-- Isometric equivalence of short-step Frank–Wolfe trajectories on `fwDictSet g σ` under any
linear isometry `T : E₁ →ₗᵢ[ℝ] E₂`. -/
theorem isShortStepFW_fwDictSet_linearIsometry_iff {N : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (T : E₁ →ₗᵢ[ℝ] E₂) (g : Fin N → E₁) (σ : Fin N → ℝ)
    {f : E₁} (hf : f ∈ Submodule.span ℝ (Set.range g)) (u : ℕ → E₁) :
    IsShortStepFW (fwDictSet g σ) 1 (fun z ↦ z - f) u ↔
      IsShortStepFW (fwDictSet (T ∘ g) σ) 1 (fun z ↦ z - T f) (fun t ↦ T (u t)) := by
  rw [← isExactLineSearchFW_iff_isShortStepFW_fwDictSet,
    ← isExactLineSearchFW_iff_isShortStepFW_fwDictSet]
  exact isExactLineSearchFW_fwDictSet_linearIsometry_iff T g σ hf u

end SpanIsometry

section PaperTrajectoryEquivalence

private lemma isExactLineSearchFW_vadd_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (π₀ : E) (X : Set E) (f : E) (u : ℕ → E) :
    IsExactLineSearchFW ((fun z ↦ π₀ + z) '' X)
        (fun z ↦ 1 / 2 * ‖z - (π₀ + f)‖ ^ 2) (fun z ↦ z - (π₀ + f)) u ↔
      IsExactLineSearchFW X (fun z ↦ 1 / 2 * ‖z - f‖ ^ 2) (fun z ↦ z - f) (fun t ↦ u t - π₀) := by
  have hmem : ∀ a : E, a ∈ (fun z ↦ π₀ + z) '' X ↔ a - π₀ ∈ X := fun a ↦
    ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun h ↦ ⟨a - π₀, h, by abel⟩⟩
  have horacle : ∀ g v : E, IsLinearMinOracle ((fun z ↦ π₀ + z) '' X) g v ↔
      IsLinearMinOracle X g (v - π₀) := fun g v ↦ by
    have hsub : ∀ a b : E, ⟪g, a⟫_ℝ ≤ ⟪g, b⟫_ℝ ↔ ⟪g, a - π₀⟫_ℝ ≤ ⟪g, b - π₀⟫_ℝ := fun a b ↦ by
      rw [inner_sub_right, inner_sub_right]; simp
    simp only [isLinearMinOracle_iff, hmem]
    exact and_congr_right fun _ ↦
      ⟨fun h z hz ↦ by
        have h' := h (π₀ + z) (by simpa using hz)
        rwa [hsub, add_sub_cancel_left] at h',
       fun h z hz ↦ (hsub v z).2 (h (z - π₀) hz)⟩
  constructor
  · rintro ⟨v, γ, ⟨hinit, hstep⟩, hmin⟩
    refine ⟨fun t ↦ v t - π₀, γ, ⟨(hmem (u 0)).1 hinit, fun t ↦ ?_⟩, fun t ↦ ?_⟩
    · obtain ⟨hor, hγ, heq⟩ := hstep t
      exact ⟨by simpa [show u t - π₀ - f = u t - (π₀ + f) by abel] using (horacle _ _).1 hor,
        hγ, by dsimp only; rw [heq]; module⟩
    · convert hmin t using 1; ext η; dsimp only; congr 3; module
  · rintro ⟨v, γ, ⟨hinit, hstep⟩, hmin⟩
    refine ⟨fun t ↦ π₀ + v t, γ, ⟨(hmem (u 0)).2 hinit, fun t ↦ ?_⟩, fun t ↦ ?_⟩
    · obtain ⟨hor, hγ, heq⟩ := hstep t
      refine ⟨(horacle _ _).2 (by simpa [show u t - (π₀ + f) = u t - π₀ - f by abel] using hor),
        hγ, ?_⟩
      dsimp only at heq ⊢
      calc u (t + 1) = π₀ + (u (t + 1) - π₀) := by abel
        _ = π₀ + ((1 - γ t) • (u t - π₀) + γ t • v t) := by rw [heq]
        _ = (1 - γ t) • u t + γ t • (π₀ + v t) := by module
    · convert hmin t using 1; ext η; dsimp only; congr 3; module

private lemma isShortStepFW_vadd_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (π₀ : E) (X : Set E) (hX : Convex ℝ X) (f : E) (u : ℕ → E) :
    IsShortStepFW ((fun z ↦ π₀ + z) '' X) 1 (fun z ↦ z - (π₀ + f)) u ↔
      IsShortStepFW X 1 (fun z ↦ z - f) (fun t ↦ u t - π₀) := by
  have hconv : Convex ℝ ((fun z ↦ π₀ + z) '' X) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hX hx₁ hx₂ ha hb hab, ?_⟩
    calc π₀ + (a • x₁ + b • x₂) = (a + b) • π₀ + (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (π₀ + x₁) + b • (π₀ + x₂) := by module
  rw [← isExactLineSearchFW_half_iff_isShortStepFW_one hconv (π₀ + f) u,
    ← isExactLineSearchFW_half_iff_isShortStepFW_one hX f (fun t ↦ u t - π₀)]
  exact isExactLineSearchFW_vadd_iff π₀ X f u

/-- **Kernel-herding ↔ $L^2(\mu)$ trajectory equivalence (`eq:FW_min`, `eq:FW_kernel_goal`,
`eq:FW_kernel_update`)**: exact line-search Frank–Wolfe in `bhsRKHS μ l hlL2` is equivalent to
exact line-search Frank–Wolfe in `Lp ℝ 2 μ` along `t ↦ bhsRKHSIsometry μ l hlL2 (uK t)`. -/
theorem fw_bhsRKHS_l2_trajectory_equiv {Θ 𝒳 : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N : ℕ} (x : Fin N → 𝒳)
    (σ : Fin N → ℝ) (uK : ℕ → bhsRKHS μ l hlL2) :
    let gK : Fin N → bhsRKHS μ l hlL2 := fun n ↦ bhsRKHSFeature μ l hlL2 (x n)
    let fK : bhsRKHS μ l hlL2 := ∑ n : Fin N, gK n
    let gL2 : Fin N → Lp ℝ 2 μ := fun n ↦ phiMuLp μ l (x n) (hlL2 (x n))
    let fL2 : Lp ℝ 2 μ := ∑ n : Fin N, gL2 n
    IsExactLineSearchFW (fwDictSet gK σ) (fun z ↦ 1 / 2 * ‖z - fK‖ ^ 2) (fun z ↦ z - fK) uK ↔
      IsExactLineSearchFW (fwDictSet gL2 σ) (fun z ↦ 1 / 2 * ‖z - fL2‖ ^ 2) (fun z ↦ z - fL2)
        (fun t ↦ bhsRKHSIsometry μ l hlL2 (uK t)) := by
  intro gK fK gL2 fL2
  have hfK : fK ∈ Submodule.span ℝ (Set.range gK) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span ⟨n, rfl⟩
  have hcomp : bhsRKHSIsometry μ l hlL2 ∘ gK = gL2 := funext fun n ↦ bhsRKHSIsometry_apply _ _ _ _
  have hTfK : bhsRKHSIsometry μ l hlL2 fK = fL2 := by
    simp only [fK, fL2, map_sum, gK, gL2, bhsRKHSIsometry_apply]
  simpa only [hcomp, hTfK] using
    isExactLineSearchFW_fwDictSet_linearIsometry_iff (bhsRKHSIsometry μ l hlL2) gK σ hfK uK

/-- **Bayes Hilbert space ↔ $L^2(\mu)$ trajectory equivalence**: exact line-search Frank–Wolfe on
`{coresetBHS π₀ l w x ... | w ∈ fwWeightPolytope σ}` toward `postBHS π₀ l x ...` is equivalent
to exact line-search Frank–Wolfe in `Lp ℝ 2 μ` along `t ↦ clrToLp μ (uBHS t - π₀)`. -/
theorem fw_bayesHilbertSpace_l2_trajectory_equiv {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) (σ : Fin N → ℝ)
    (uBHS : ℕ → BayesHilbertSpace μ) :
    let gBHS : Fin N → BayesHilbertSpace μ :=
      fun n ↦ likelihoodBHS l (x n) (hxm n) (hxpos n) (hlL2 (x n))
    let post := postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))
    let gL2 : Fin N → Lp ℝ 2 μ := fun n ↦ phiMuLp μ l (x n) (hlL2 (x n))
    let fL2 : Lp ℝ 2 μ := ∑ n : Fin N, gL2 n
    IsExactLineSearchFW ((fun z ↦ π₀ + z) '' fwDictSet gBHS σ)
        (fun z ↦ 1 / 2 * ‖z - post‖ ^ 2) (fun z ↦ z - post) uBHS ↔
      IsExactLineSearchFW (fwDictSet gL2 σ) (fun z ↦ 1 / 2 * ‖z - fL2‖ ^ 2) (fun z ↦ z - fL2)
        (fun t ↦ clrToLp μ (uBHS t - π₀)) := by
  intro gBHS post gL2 fL2
  let fBHS : BayesHilbertSpace μ := ∑ n : Fin N, gBHS n
  have hfBHS : fBHS ∈ Submodule.span ℝ (Set.range gBHS) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span ⟨n, rfl⟩
  have hcomp : clrToLp μ ∘ gBHS = gL2 := funext fun n ↦ clrToLp_likelihoodBHS _ _ _ _ _
  have hTf : clrToLp μ fBHS = fL2 := by
    simp only [fBHS, fL2, map_sum, gBHS, gL2, clrToLp_likelihoodBHS]
  have hpost : post = π₀ + fBHS := postBHS_def π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))
  rw [hpost, isExactLineSearchFW_vadd_iff]
  simpa only [hcomp, hTf] using
    isExactLineSearchFW_fwDictSet_linearIsometry_iff (clrToLp μ) gBHS σ hfBHS
      (fun t ↦ uBHS t - π₀)

/-- **Objective equality across Bayes Hilbert space, $L^2(\mu)$, `bhsRKHS`, and `RKHS.mmd`** for
any nonnegative weight vector `w : Fin N → ℝ` (`w ∈ fwWeightPolytope σ` or `ihtSparseSet N M`). -/
theorem fw_coreset_mmd_objective_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) (w : Fin N → ℝ) (hw : ∀ n, 0 ≤ w n) :
    let wNN : Fin N → ℝ≥0 := fun n ↦ Real.toNNReal (w n)
    (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2) (weightedEmpiricalMeasure wNN x)
        (dataEmpiricalMeasure x) ^ 2 =
      (1 / 2 : ℝ) * ‖coresetBHS π₀ l w x hxm hxpos (fun n ↦ hlL2 (x n)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖coresetBHS π₀ l w x hxm hxpos (fun n ↦ hlL2 (x n)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(∑ n : Fin N, w n • phiMuLp μ l (x n) (hlL2 (x n))) -
          (∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n)))‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖(∑ n : Fin N, w n • phiMuLp μ l (x n) (hlL2 (x n))) -
        (∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n)))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(∑ n : Fin N, w n • bhsRKHSFeature μ l hlL2 (x n)) -
          (∑ n : Fin N, bhsRKHSFeature μ l hlL2 (x n))‖ ^ 2 := by
  intro wNN
  have hw_coe : ∀ n : Fin N, (wNN n : ℝ) = w n := fun n ↦ Real.coe_toNNReal (w n) (hw n)
  have hmmd : RKHS.mmd (bhsRKHS μ l hlL2) (weightedEmpiricalMeasure wNN x)
      (dataEmpiricalMeasure x) = ‖coresetBHS π₀ l w x hxm hxpos (fun n ↦ hlL2 (x n)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ := by
    rw [mmd_weightedEmpiricalMeasure_dataEmpiricalMeasure]; simp_rw [hw_coe]
    exact norm_weightedFeatureSub_eq_norm_coresetBHS_sub_postBHS π₀ l hlL2
      (bhsRKHS_kernel_apply μ l hlL2) w x x hxm hxpos hxm hxpos
  have hBHS_K := norm_bhsRKHSFeature_sub_eq_norm_coresetBHS_sub_postBHS
    π₀ l hlL2 w x x hxm hxpos hxm hxpos
  have hBHS_L2 := norm_coresetBHS_sub_postBHS_eq π₀ l w x x hxm hxpos
    (fun n ↦ hlL2 (x n)) hxm hxpos (fun n ↦ hlL2 (x n))
  exact ⟨by rw [hmmd], by rw [hBHS_L2], by rw [← hBHS_L2, ← hBHS_K]⟩

private lemma isMinOn_iff_of_eq {α : Type*} {S : Set α} {f₁ f₂ : α → ℝ}
    (heq : ∀ w ∈ S, f₁ w = f₂ w) {w : α} (hw : w ∈ S) : IsMinOn f₁ S w ↔ IsMinOn f₂ S w := by
  simp only [isMinOn_iff]
  exact ⟨fun h v hv ↦ by rw [← heq w hw, ← heq v hv]; exact h v hv,
    fun h v hv ↦ by rw [heq w hw, heq v hv]; exact h v hv⟩

private lemma isMinOn_half_sq_iff {α : Type*} (S : Set α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) {a : α} (ha : a ∈ S) :
    IsMinOn (fun x ↦ (1 / 2 : ℝ) * f x ^ 2) S a ↔ IsMinOn f S a := by
  simp only [isMinOn_iff]; refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · have := h b hb; have := hf a ha; have := hf b hb; nlinarith [sq_nonneg (f a - f b)]
  · have := h b hb; have := hf a ha; nlinarith

private lemma coreset_isMinOn_iff_of_nonneg {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) (S : Set (Fin N → ℝ))
    (hS : ∀ w ∈ S, ∀ n, 0 ≤ w n) {w : Fin N → ℝ} (hw : w ∈ S) :
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖(∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n))) -
        ∑ n : Fin N, v n • phiMuLp μ l (x n) (hlL2 (x n))‖ ^ 2) S w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) S w) ∧
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) S w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x) ^ 2) S w) ∧
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x) ^ 2) S w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x)) S w) := by
  have heq : ∀ v ∈ S,
      ((1 / 2 : ℝ) * ‖(∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n))) -
          ∑ n : Fin N, v n • phiMuLp μ l (x n) (hlL2 (x n))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
          coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) ∧
      ((1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
          coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2 =
        (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
          (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
          (dataEmpiricalMeasure x) ^ 2) := fun v hv ↦ by
    have h := fw_coreset_mmd_objective_eq π₀ l hlL2 x hxm hxpos v (hS v hv)
    simp only [norm_sub_rev (postBHS _ _ _ _ _ _), norm_sub_rev (∑ n, phiMuLp _ _ _ _)]
    exact ⟨h.2.1.symm, h.1.symm⟩
  exact ⟨isMinOn_iff_of_eq (fun v hv ↦ (heq v hv).1) hw,
    isMinOn_iff_of_eq (fun v hv ↦ (heq v hv).2) hw,
    isMinOn_half_sq_iff _ _ (fun _ _ ↦ RKHS.mmd_nonneg _ _) hw⟩

/-- **Frank–Wolfe `IsMinOn` equivalence on `fwWeightPolytope σ` (`eq:FW_opt`, `eq:FW_min`,
`eq:FW_kernel_goal`)**: minimization over `fwWeightPolytope σ` is equivalent across $L^2(\mu)$,
`BayesHilbertSpace μ`, and `RKHS.mmd` (quadratic and unsquared forms). -/
theorem fw_coreset_isMinOn_iff {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) (σ : Fin N → ℝ)
    {w : Fin N → ℝ} (hw : w ∈ fwWeightPolytope σ) :
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖(∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n))) -
        ∑ n : Fin N, v n • phiMuLp μ l (x n) (hlL2 (x n))‖ ^ 2) (fwWeightPolytope σ) w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) (fwWeightPolytope σ) w) ∧
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) (fwWeightPolytope σ) w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x) ^ 2) (fwWeightPolytope σ) w) ∧
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x) ^ 2) (fwWeightPolytope σ) w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x)) (fwWeightPolytope σ) w) :=
  coreset_isMinOn_iff_of_nonneg π₀ l hlL2 x hxm hxpos (fwWeightPolytope σ)
    (fun _ hv ↦ hv.1) hw

/-- **Full Frank–Wolfe coreset / kernel-herding trajectory equivalence
(`eq:FW_min`–`eq:FW_kernel_con`)**: exact line-search and short-step Frank–Wolfe (`L = 1`) are
equivalent across `BayesHilbertSpace μ`, `Lp ℝ 2 μ`, and `bhsRKHS μ l hlL2`. -/
theorem fw_coreset_kernel_herding_equiv {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) (σ : Fin N → ℝ) (w : ℕ → Fin N → ℝ) :
    let gBHS : Fin N → BayesHilbertSpace μ :=
      fun n ↦ likelihoodBHS l (x n) (hxm n) (hxpos n) (hlL2 (x n))
    let post := postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))
    let uBHS : ℕ → BayesHilbertSpace μ :=
      fun t ↦ coresetBHS π₀ l (w t) x hxm hxpos (fun n ↦ hlL2 (x n))
    let gL2 : Fin N → Lp ℝ 2 μ := fun n ↦ phiMuLp μ l (x n) (hlL2 (x n))
    let fL2 : Lp ℝ 2 μ := ∑ n : Fin N, gL2 n
    let uL2 : ℕ → Lp ℝ 2 μ := fun t ↦ ∑ n : Fin N, w t n • gL2 n
    let gK : Fin N → bhsRKHS μ l hlL2 := fun n ↦ bhsRKHSFeature μ l hlL2 (x n)
    let fK : bhsRKHS μ l hlL2 := ∑ n : Fin N, gK n
    let uK : ℕ → bhsRKHS μ l hlL2 := fun t ↦ ∑ n : Fin N, w t n • gK n
    (IsExactLineSearchFW ((fun z ↦ π₀ + z) '' fwDictSet gBHS σ)
        (fun z ↦ 1 / 2 * ‖z - post‖ ^ 2) (fun z ↦ z - post) uBHS ↔
      IsExactLineSearchFW (fwDictSet gL2 σ) (fun z ↦ 1 / 2 * ‖z - fL2‖ ^ 2) (fun z ↦ z - fL2)
        uL2) ∧
    (IsExactLineSearchFW (fwDictSet gL2 σ) (fun z ↦ 1 / 2 * ‖z - fL2‖ ^ 2) (fun z ↦ z - fL2)
        uL2 ↔
      IsExactLineSearchFW (fwDictSet gK σ) (fun z ↦ 1 / 2 * ‖z - fK‖ ^ 2) (fun z ↦ z - fK) uK) ∧
    (IsExactLineSearchFW (fwDictSet gK σ) (fun z ↦ 1 / 2 * ‖z - fK‖ ^ 2) (fun z ↦ z - fK) uK ↔
      IsShortStepFW (fwDictSet gK σ) 1 (fun z ↦ z - fK) uK) ∧
    (IsShortStepFW (fwDictSet gK σ) 1 (fun z ↦ z - fK) uK ↔
      IsShortStepFW (fwDictSet gL2 σ) 1 (fun z ↦ z - fL2) uL2) ∧
    (IsShortStepFW (fwDictSet gL2 σ) 1 (fun z ↦ z - fL2) uL2 ↔
      IsShortStepFW ((fun z ↦ π₀ + z) '' fwDictSet gBHS σ) 1 (fun z ↦ z - post) uBHS) := by
  intro gBHS post uBHS gL2 fL2 uL2 gK fK uK
  have hBHS_eq : (fun t ↦ clrToLp μ (uBHS t - π₀)) = uL2 := funext fun t ↦
    clrToLp_coresetBHS_sub_prior π₀ l (w t) x hxm hxpos (fun n ↦ hlL2 (x n))
  have hK_eq : (fun t ↦ bhsRKHSIsometry μ l hlL2 (uK t)) = uL2 := funext fun t ↦ by
    simp only [uK, uL2, map_sum, map_smul, gK, gL2, bhsRKHSIsometry_apply]
  have h1 : IsExactLineSearchFW ((fun z ↦ π₀ + z) '' fwDictSet gBHS σ)
        (fun z ↦ 1 / 2 * ‖z - post‖ ^ 2) (fun z ↦ z - post) uBHS ↔
      IsExactLineSearchFW (fwDictSet gL2 σ) (fun z ↦ 1 / 2 * ‖z - fL2‖ ^ 2) (fun z ↦ z - fL2)
        uL2 := by
    rw [← hBHS_eq]; exact fw_bayesHilbertSpace_l2_trajectory_equiv π₀ l hlL2 x hxm hxpos σ uBHS
  have h2 : IsExactLineSearchFW (fwDictSet gL2 σ) (fun z ↦ 1 / 2 * ‖z - fL2‖ ^ 2)
        (fun z ↦ z - fL2) uL2 ↔
      IsExactLineSearchFW (fwDictSet gK σ) (fun z ↦ 1 / 2 * ‖z - fK‖ ^ 2) (fun z ↦ z - fK)
        uK := by
    rw [← hK_eq]; exact (fw_bhsRKHS_l2_trajectory_equiv μ l hlL2 x σ uK).symm
  have h3 := isExactLineSearchFW_iff_isShortStepFW_fwDictSet gK σ fK uK
  have h4 : IsShortStepFW (fwDictSet gK σ) 1 (fun z ↦ z - fK) uK ↔
      IsShortStepFW (fwDictSet gL2 σ) 1 (fun z ↦ z - fL2) uL2 := by
    rw [← isExactLineSearchFW_iff_isShortStepFW_fwDictSet,
      ← isExactLineSearchFW_iff_isShortStepFW_fwDictSet]; exact h2.symm
  have h5 : IsShortStepFW (fwDictSet gL2 σ) 1 (fun z ↦ z - fL2) uL2 ↔
      IsShortStepFW ((fun z ↦ π₀ + z) '' fwDictSet gBHS σ) 1 (fun z ↦ z - post) uBHS := by
    have hpost : post = π₀ + ∑ n, gBHS n := postBHS_def π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))
    rw [← isExactLineSearchFW_iff_isShortStepFW_fwDictSet, ← h1, hpost,
      isExactLineSearchFW_vadd_iff, isShortStepFW_vadd_iff π₀ _ (convex_fwDictSet gBHS σ)]
    exact isExactLineSearchFW_iff_isShortStepFW_fwDictSet
      gBHS σ (∑ n, gBHS n) (fun t ↦ uBHS t - π₀)
  exact ⟨h1, h2, h3, h4, h5⟩

end PaperTrajectoryEquivalence

end IsometricTrajectoryEquivalence

/-! ### 4. Iterative Hard Thresholding Equivalence (`eq:IHT_prob`) -/

section IterativeHardThresholding

/-- Sparse nonnegative weight set
$\mathcal{W}_M = \{w \in \mathbb{R}^N : w \ge 0,\; \|w\|_0 \le M\}$
for iterative hard thresholding Bayesian coresets (`eq:IHT_prob`). -/
@[expose] def ihtSparseSet (N M : ℕ) : Set (Fin N → ℝ) :=
  {w : Fin N → ℝ | (∀ n, 0 ≤ w n) ∧
    (@Finset.filter (Fin N) (fun n ↦ w n ≠ 0) (Classical.decPred _) Finset.univ).card ≤ M}

/-- Definitional formula for `ihtSparseSet`. -/
theorem ihtSparseSet_def (N M : ℕ) :
    ihtSparseSet N M =
      {w : Fin N → ℝ | (∀ n, 0 ≤ w n) ∧
        (@Finset.filter (Fin N) (fun n ↦ w n ≠ 0) (Classical.decPred _) Finset.univ).card ≤ M} :=
  rfl

/-- Membership characterization for `ihtSparseSet`. -/
@[simp] theorem mem_ihtSparseSet {N M : ℕ} {w : Fin N → ℝ} :
    w ∈ ihtSparseSet N M ↔ (∀ n, 0 ≤ w n) ∧
      (@Finset.filter (Fin N) (fun n ↦ w n ≠ 0) (Classical.decPred _) Finset.univ).card ≤ M :=
  Iff.rfl

/-- The zero weight vector lies in `ihtSparseSet N M` for all `N, M`. -/
theorem zero_mem_ihtSparseSet (N M : ℕ) : (0 : Fin N → ℝ) ∈ ihtSparseSet N M := by simp

/-- Monotonicity of `ihtSparseSet N M` in the sparsity budget `M`. -/
theorem ihtSparseSet_mono {N M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    ihtSparseSet N M₁ ⊆ ihtSparseSet N M₂ :=
  fun _ hw ↦ ⟨hw.1, hw.2.trans h⟩

/-- Objective equality on `ihtSparseSet N M` (`eq:IHT_prob`): for every `w ∈ ihtSparseSet N M`,
the quadratic $L^2(\mu)$, `BayesHilbertSpace μ`, `bhsRKHS` feature-norm, and `RKHS.mmd` objectives
agree identically. -/
theorem ihtSparse_objective_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N M : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) {w : Fin N → ℝ} (hw : w ∈ ihtSparseSet N M) :
    let wNN : Fin N → ℝ≥0 := fun n ↦ Real.toNNReal (w n)
    (1 / 2 : ℝ) * ‖(∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n))) -
        ∑ n : Fin N, w n • phiMuLp μ l (x n) (hlL2 (x n))‖ ^ 2 =
      (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l w x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l w x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(∑ n : Fin N, bhsRKHSFeature μ l hlL2 (x n)) -
          ∑ n : Fin N, w n • bhsRKHSFeature μ l hlL2 (x n)‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖(∑ n : Fin N, bhsRKHSFeature μ l hlL2 (x n)) -
        ∑ n : Fin N, w n • bhsRKHSFeature μ l hlL2 (x n)‖ ^ 2 =
        (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2) (weightedEmpiricalMeasure wNN x)
          (dataEmpiricalMeasure x) ^ 2 := by
  have heq := fw_coreset_mmd_objective_eq π₀ l hlL2 x hxm hxpos w hw.1
  rw [norm_sub_rev (postBHS _ _ _ _ _ _), norm_sub_rev (∑ n : Fin N, phiMuLp _ _ _ _),
    norm_sub_rev (∑ n : Fin N, bhsRKHSFeature _ _ _ _)]
  exact ⟨heq.2.1.symm, heq.2.1.trans heq.2.2, (heq.1.trans (heq.2.1.trans heq.2.2)).symm⟩

/-- **Iterative hard thresholding `IsMinOn` equivalence (`eq:IHT_prob`)**: for any feasible sparse
weight vector `w ∈ ihtSparseSet N M`, global minimization on `ihtSparseSet N M` is equivalent
across the $L^2(\mu)$ objective, `BayesHilbertSpace μ` posterior distance, and `RKHS.mmd`
(in both quadratic `1 / 2 * (·) ^ 2` and unsquared norm forms). -/
theorem ihtSparse_isMinOn_iff {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) {N M : ℕ} (x : Fin N → 𝒳)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) {w : Fin N → ℝ} (hw : w ∈ ihtSparseSet N M) :
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖(∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n))) -
        ∑ n : Fin N, v n • phiMuLp μ l (x n) (hlL2 (x n))‖ ^ 2) (ihtSparseSet N M) w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) (ihtSparseSet N M) w) ∧
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * ‖postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l v x hxm hxpos (fun n ↦ hlL2 (x n))‖ ^ 2) (ihtSparseSet N M) w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x) ^ 2) (ihtSparseSet N M) w) ∧
    (IsMinOn (fun v : Fin N → ℝ ↦ (1 / 2 : ℝ) * RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x) ^ 2) (ihtSparseSet N M) w ↔
      IsMinOn (fun v : Fin N → ℝ ↦ RKHS.mmd (bhsRKHS μ l hlL2)
        (weightedEmpiricalMeasure (fun n ↦ Real.toNNReal (v n)) x)
        (dataEmpiricalMeasure x)) (ihtSparseSet N M) w) :=
  coreset_isMinOn_iff_of_nonneg π₀ l hlL2 x hxm hxpos (ihtSparseSet N M) (fun _ hv ↦ hv.1) hw

end IterativeHardThresholding

end Papers.arxiv_2304_09053

end

end
