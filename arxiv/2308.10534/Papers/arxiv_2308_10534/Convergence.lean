module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunglip Bae, Jang Ho Kim, Woo Chang Kim,
   "Universal Approximation of Parametric Optimization via Neural Networks with Piecewise Linear
   Policy Approximation", arXiv:2308.10534v1, https://arxiv.org/abs/2308.10534v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10534.Defs
public import Papers.arxiv_2308_10534.PiecewiseLinear
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Section 3 (Second Half): Convergence of Piecewise Linear Policy Approximation & Stable Sampling

This module formalizes the second half of Section 3 (`\label{main}`, lines 377–584) of
`arXiv:2308.10534v1`, including:
- Example 3.2: a parametric optimization problem with non-convex discrete optimal
  policy correspondence `C^\ast(\theta) = \{1, 3\}` where arbitrary sampling yields constant
  suboptimality `1` at the midpoint.
- Lemma 3.2: compactness of the convex hull `\mathrm{Conv}(A)` of a compact
  subset `A \subseteq \mathbb{R}^n` via Carathéodory's theorem and the standard simplex.
- Theorem 3.2: convergence of the piecewise linear policy approximation
  `\hat{x}(\theta)` to an `\varepsilon`-infeasible and `\varepsilon`-suboptimal solution as the
  simplex diameter `d(S_{j_\theta}) < \delta`.
- Convergence analysis of the piecewise linear approximation on Example 3.1 (lines 501–516).
- Section 3.1: stable sampling functions, Example 3.3 having no upper hemicontinuous
  convex-valued sub-correspondence, Theorem 3.3, and the stable-sampling convergence corollary
  (line 583).

## Main declarations

- `Papers.arxiv_2308_10534.ex2Obj`, `Papers.arxiv_2308_10534.ex2Feasible`,
  `Papers.arxiv_2308_10534.ex2_optimalValue`, `Papers.arxiv_2308_10534.ex2_optimalPolicy`,
  `Papers.arxiv_2308_10534.ex2_midpoint_suboptimality`: Example 3.2.
- `Papers.arxiv_2308_10534.lem_main`: compactness of `\mathrm{Conv}(A)` for compact
  `A \subseteq \mathbb{R}^n`.
- `Papers.arxiv_2308_10534.thm_main_infeasible`,
  `Papers.arxiv_2308_10534.thm_main_suboptimal`,
  `Papers.arxiv_2308_10534.thm_main`: Theorem 3.2.
- `Papers.arxiv_2308_10534.ex1PiecewiseLinearObj`,
  `Papers.arxiv_2308_10534.ex1OptimalVal`,
  `Papers.arxiv_2308_10534.ex1PiecewiseLinear`,
  `Papers.arxiv_2308_10534.ex1PiecewiseLinear_mem_feasible`,
  `Papers.arxiv_2308_10534.ex1PiecewiseLinear_eps_suboptimal`: Example 3.1 convergence analysis
  (lines 501–516).
- `Papers.arxiv_2308_10534.ex3Obj`, `Papers.arxiv_2308_10534.ex3Feasible`,
  `Papers.arxiv_2308_10534.ex3_optimalPolicy_of_lt_zero`,
  `Papers.arxiv_2308_10534.ex3_optimalPolicy_of_eq_zero`,
  `Papers.arxiv_2308_10534.ex3_optimalPolicy_of_gt_zero`,
  `Papers.arxiv_2308_10534.ex3SubCorr1`, `Papers.arxiv_2308_10534.ex3SubCorr2`,
  `Papers.arxiv_2308_10534.ex3SubCorr_properties`,
  `Papers.arxiv_2308_10534.not_isUpperHemicontinuousAt_ex3SubCorr1`,
  `Papers.arxiv_2308_10534.not_isUpperHemicontinuousAt_ex3SubCorr2`,
  `Papers.arxiv_2308_10534.not_exists_isStableSamplingFun_ex3`: Example 3.3.
- `Papers.arxiv_2308_10534.thm_sta`: Theorem 3.3.
- `Papers.arxiv_2308_10534.thm_main_of_isStableSamplingFun`: convergence of piecewise linear
  policy approximation under a stable sampling function (Section 3.1, line 583).

## Source correspondence

- `\label{ex2}` (`UAPO.tex`, lines 378–390):
  `ex2Obj`, `ex2Feasible`, `ex2_optimalValue`, `ex2_optimalPolicy`, `ex2_midpoint_suboptimality`.
- `\label{thm_main}` (`UAPO.tex`, lines 404–500):
  `thm_main_infeasible`, `thm_main_suboptimal`, `thm_main`.
- `\label{lem_main}` (`UAPO.tex`, lines 440–447):
  `lem_main`.
- Example 3.1 convergence analysis (`UAPO.tex`, lines 501–516):
  `ex1PiecewiseLinearObj`, `ex1OptimalVal`, `ex1PiecewiseLinear`,
  `ex1PiecewiseLinear_mem_feasible`, `ex1PiecewiseLinear_eps_suboptimal`.
- `\label{ex3}` (`UAPO.tex`, lines 536–562):
  `ex3Obj`, `ex3Feasible`, `ex3_optimalPolicy_of_lt_zero`, `ex3_optimalPolicy_of_eq_zero`,
  `ex3_optimalPolicy_of_gt_zero`, `ex3SubCorr1`, `ex3SubCorr2`,
  `not_isUpperHemicontinuousAt_ex3SubCorr1`, `not_isUpperHemicontinuousAt_ex3SubCorr2`,
  `not_exists_isStableSamplingFun_ex3`.
- `\label{thm_sta}` (`UAPO.tex`, lines 565–581):
  `thm_sta`.
- Section 3.1 stable sampling convergence (`UAPO.tex`, line 583):
  `thm_main_of_isStableSamplingFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10534

open Set Metric Filter Topology

/-! ## Section 3: Example 3.2 (`\label{ex2}`, lines 378–390) -/

/-- Objective function `f(x, \theta) = (x_0 - 1)^2 (x_0 - 3)^2` of Example 3.2. -/
def ex2Obj (x : EuclideanSpace ℝ (Fin 1)) (_θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (x 0 - 1) ^ 2 * (x 0 - 3) ^ 2

theorem ex2Obj_def (x : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex2Obj x θ = (x 0 - 1) ^ 2 * (x 0 - 3) ^ 2 := by
  rfl

@[simp]
theorem ex2Obj_apply (x : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex2Obj x θ = (x 0 - 1) ^ 2 * (x 0 - 3) ^ 2 := by
  rfl

/-- Constant discrete feasible correspondence `C(\theta) = \{1, 3\}` of Example 3.2. -/
def ex2Feasible (_θ : EuclideanSpace ℝ (Fin 1)) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]}

theorem ex2Feasible_def (θ : EuclideanSpace ℝ (Fin 1)) :
    ex2Feasible θ = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
  rfl

@[simp]
theorem ex2Feasible_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    ex2Feasible θ = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
  rfl

/-- In Example 3.2, the optimal value is `f^\ast(\theta) = 0` for every `\theta`. -/
theorem ex2_optimalValue (θ : EuclideanSpace ℝ (Fin 1)) :
    optimalValue ex2Obj ex2Feasible θ = 0 := by
  rw [optimalValue_def, ex2Feasible_apply, image_pair]
  have h1 : ex2Obj (WithLp.toLp 2 ![1]) θ = 0 := by
    simp [ex2Obj_apply]
  have h3 : ex2Obj (WithLp.toLp 2 ![3]) θ = 0 := by
    simp [ex2Obj_apply]
  rw [h1, h3, pair_eq_singleton, csInf_singleton]

/-- In Example 3.2 (`\label{ex2}`, line 387), the optimal policy correspondence is
`C^\ast(\theta) = \{1, 3\}` for every `\theta`. -/
theorem ex2_optimalPolicy (θ : EuclideanSpace ℝ (Fin 1)) :
    optimalPolicy ex2Obj ex2Feasible θ = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
  ext x
  rw [mem_optimalPolicy_iff, ex2_optimalValue, ex2Feasible_apply]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  rcases hx with rfl | rfl <;> simp [ex2Obj_apply]

/-- In Example 3.2 (`\label{ex2}`, line 389), if `x_1 = 1` and `x_2 = 3` are sampled at parameters
`\theta_1` and `\theta_2`, their midpoint linear interpolation evaluates to `2` and incurs a
constant suboptimality of `|f^\ast((\theta_1 + \theta_2)/2) - f(2, (\theta_1 + \theta_2)/2)| = 1`.
-/
theorem ex2_midpoint_suboptimality (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let θ_mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (θ₁ + θ₂)
    (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = WithLp.toLp 2 ![2] ∧
      |optimalValue ex2Obj ex2Feasible θ_mid -
        ex2Obj ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) θ_mid| = 1 := by
  dsimp only
  have h_mid :
      (1 / 2 : ℝ) • (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) +
        (1 / 2 : ℝ) • (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 ![2] := by
    ext i
    fin_cases i
    simp
    norm_num
  refine ⟨h_mid, ?_⟩
  rw [h_mid, ex2_optimalValue, ex2Obj_apply]
  simp
  norm_num

/-! ## Section 3: Lemma 3.2 (`\label{lem_main}`, lines 440–447) -/

/-- The standard `n`-simplex
`\mathrm{Simp}(n) = \{(w_0, \dots, w_n) \in \mathbb{R}^{n+1} : w_j \ge 0, \sum_{j=0}^n w_j = 1\}`
used in the proof of Lemma 3.2 (`\label{lem_main}`, line 446). -/
def simpSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {w | (∀ i : Fin (n + 1), 0 ≤ w i) ∧ ∑ i : Fin (n + 1), w i = 1}

theorem simpSet_def (n : ℕ) :
    simpSet n = {w | (∀ i : Fin (n + 1), 0 ≤ w i) ∧ ∑ i : Fin (n + 1), w i = 1} := by
  rfl

@[simp]
theorem mem_simpSet_iff {n : ℕ} {w : Fin (n + 1) → ℝ} :
    w ∈ simpSet n ↔ (∀ i : Fin (n + 1), 0 ≤ w i) ∧ ∑ i : Fin (n + 1), w i = 1 := by
  rfl

private lemma isCompact_simpSet (n : ℕ) : IsCompact (simpSet n) := by
  have h_box : IsCompact (Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have h_sub : simpSet n ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have h_closed : IsClosed (simpSet n) := by
    have h_eq : simpSet n =
        (⋂ i : Fin (n + 1), {w : Fin (n + 1) → ℝ | 0 ≤ w i}) ∩
          {w : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), w i = 1} := by
      ext w
      simp [simpSet]
    rw [h_eq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter (fun i ↦ isClosed_le continuous_const (continuous_apply i))
    · exact isClosed_eq (by fun_prop) continuous_const
  exact h_box.of_isClosed_subset h_closed h_sub

/-- **Lemma 3.2** (`\label{lem_main}`, lines 440–447):
If `A \subseteq \mathbb{R}^n` is a compact set, then its convex hull `\mathrm{Conv}(A)` is also a
compact set. -/
theorem lem_main {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    IsCompact (convexHull ℝ A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  let F : (Fin (n + 1) → EuclideanSpace ℝ (Fin n)) × (Fin (n + 1) → ℝ) →
      EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ∑ i : Fin (n + 1), p.2 i • p.1 i
  have hF_cont : Continuous F := by fun_prop
  have h_dom_comp :
      IsCompact ((Set.pi Set.univ (fun _ : Fin (n + 1) ↦ A)) ×ˢ simpSet n) :=
    (isCompact_univ_pi (fun _ ↦ hA)).prod (isCompact_simpSet n)
  have h_img_eq :
      convexHull ℝ A =
        F '' ((Set.pi Set.univ (fun _ : Fin (n + 1) ↦ A)) ×ˢ simpSet n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hι_fin, z, w, hz_sub, hz_ind, hw_pos, hw_sum, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let : Fintype ι := hι_fin
      have hz_aff : AffineIndependent ℝ z := hz_ind
      have h_card : Fintype.card ι ≤ n + 1 := by
        calc
          Fintype.card ι ≤
              Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
            hz_aff.card_le_finrank_succ
          _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 :=
            Nat.add_le_add_right (Submodule.finrank_le _) 1
          _ = n + 1 := by rw [finrank_euclideanSpace_fin]
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let g : ι → Fin (n + 1) := fun i ↦ ⟨(e i).1, lt_of_lt_of_le (e i).2 h_card⟩
      have hg_inj : Function.Injective g := by
        intro i₁ i₂ h_eq
        apply e.injective
        ext
        simpa [g] using congrArg Fin.val h_eq
      let z' : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
        fun j ↦ if h : j.1 < Fintype.card ι then z (e.symm ⟨j.1, h⟩) else a₀
      let w' : Fin (n + 1) → ℝ :=
        fun j ↦ if h : j.1 < Fintype.card ι then w (e.symm ⟨j.1, h⟩) else 0
      have h_outside : ∀ j : Fin (n + 1), j ∉ Finset.image g Finset.univ →
          ¬ j.1 < Fintype.card ι := by
        intro j hj h_lt
        apply hj
        rw [Finset.mem_image]
        refine ⟨e.symm ⟨j.1, h_lt⟩, Finset.mem_univ _, ?_⟩
        ext
        simp [g]
      have hw'_g : ∀ i : ι, w' (g i) = w i := by
        intro i
        have h_lt : (g i).1 < Fintype.card ι := (e i).2
        simp [w', g, h_lt]
      have hz'_g : ∀ i : ι, z' (g i) = z i := by
        intro i
        have h_lt : (g i).1 < Fintype.card ι := (e i).2
        simp [z', g, h_lt]
      have hw'_sum : ∑ j : Fin (n + 1), w' j = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))]
        · rw [Finset.sum_image (fun i₁ _ i₂ _ h_eq ↦ hg_inj h_eq)]
          simp only [hw'_g, hw_sum]
        · intro j _ hj
          have h_not_lt := h_outside j hj
          simp [w', h_not_lt]
      refine ⟨(z', w'), ⟨?_, ?_⟩, ?_⟩
      · intro j _
        dsimp [z']
        split_ifs with h_lt
        · exact hz_sub ⟨e.symm ⟨j.1, h_lt⟩, rfl⟩
        · exact ha₀
      · refine ⟨fun j ↦ ?_, hw'_sum⟩
        dsimp [w']
        split_ifs with h_lt
        · exact le_of_lt (hw_pos _)
        · exact le_refl 0
      · dsimp [F]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))]
        · rw [Finset.sum_image (fun i₁ _ i₂ _ h_eq ↦ hg_inj h_eq)]
          simp only [hw'_g, hz'_g]
        · intro j _ hj
          have h_not_lt := h_outside j hj
          simp [w', h_not_lt]
    · rintro ⟨⟨z', w'⟩, ⟨hz', hw'_nn, hw'_sum⟩, rfl⟩
      exact (convex_convexHull ℝ A).sum_mem (fun i _ ↦ hw'_nn i) hw'_sum
        (fun i _ ↦ subset_convexHull ℝ A (hz' i (mem_univ i)))
  rw [h_img_eq]
  exact h_dom_comp.image hF_cont

/-! ## Section 3: Theorem 3.2 (`\label{thm_main}`, lines 404–500) -/

private lemma convex_thickening {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) (ε : ℝ) :
    Convex ℝ (Metric.thickening ε S) := by
  rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_thickening_iff_exists_norm_sub_lt] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨x₁, hx₁, hxy₁⟩
  rcases hy₂ with ⟨x₂, hx₂, hxy₂⟩
  refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, ?_⟩
  have h_sub : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
    ext i
    simp
    ring
  rw [h_sub]
  calc
    ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
    _ = a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * ε + b * ε := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp [hxy₂]
      · have h1 : a * ‖x₁ - y₁‖ < a * ε := mul_lt_mul_of_pos_left hxy₁ ha_pos
        have h2 : b * ‖x₂ - y₂‖ ≤ b * ε := mul_le_mul_of_nonneg_left (le_of_lt hxy₂) hb
        linarith
    _ = ε := by rw [← add_mul, hab, one_mul]

private lemma exists_delta_simplexPolicyApprox_mem_thickening_convexHull {n k : ℕ}
    {C_sub : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θ : EuclideanSpace ℝ (Fin k)}
    (h_uhc : IsUpperHemicontinuousAt C_sub Θ θ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
      (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_star (v l) ∈ C_sub (v l)) →
      simplexDiam v < δ →
      simplexPolicyApprox v x_star θ ∈ Metric.thickening η (convexHull ℝ (C_sub θ)) := by
  rcases (isUpperHemicontinuousAt_iff C_sub Θ θ).mp h_uhc η hη with ⟨δ, hδ, h_ball⟩
  refine ⟨δ, hδ, fun v x_star hθ_conv hv h_diam ↦ ?_⟩
  have h_vert_mem : ∀ l : Fin (k + 1),
      x_star (v l) ∈ Metric.thickening η (convexHull ℝ (C_sub θ)) := by
    intro l
    have h_dist : ‖v l - θ‖ < δ :=
      lt_of_le_of_lt (norm_sub_le_simplexDiam v (vertex_mem_convexHull_range v l) hθ_conv) h_diam
    have hx_th : x_star (v l) ∈ Metric.thickening η (C_sub θ) :=
      h_ball (v l) (hv l).1 h_dist (hv l).2
    exact Metric.thickening_subset_of_subset η (subset_convexHull ℝ (C_sub θ)) hx_th
  have hw : IsBarycentricWeights v θ (barycentricWeights v θ) :=
    barycentricWeights_spec hθ_conv
  rw [ isBarycentricWeights_iff] at hw
  rw [simplexPolicyApprox_def]
  exact (convex_thickening (convex_convexHull ℝ (C_sub θ)) η).sum_mem
    (fun l _ ↦ hw.1 l) hw.2.1 (fun l _ ↦ h_vert_mem l)

private lemma exists_thickening_suboptimal_of_isCompact {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin k)} {val : ℝ}
    (hK : IsCompact K)
    (hf_cont : ∀ x₀ ∈ K, ContinuousAt (fun x ↦ f x θ) x₀)
    (hf_eq : ∀ x₀ ∈ K, f x₀ θ = val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ' > 0, ∀ x' ∈ Metric.thickening δ' K, |f x' θ - val| < ε := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨1, zero_lt_one, fun x' hx' ↦ ?_⟩
    simp at hx'
  have h_pt : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, x₀ ∈ K →
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ < 2 * r → |f x θ - val| < ε := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · rcases Metric.continuousAt_iff.mp (hf_cont x₀ hx₀) ε hε with ⟨d, hd, h_ball⟩
      refine ⟨d / 2, half_pos hd, fun _ x hx ↦ ?_⟩
      have hdist : dist x x₀ < d := by
        rw [dist_eq_norm]
        linarith
      have h_lt := h_ball hdist
      rwa [Real.dist_eq, hf_eq x₀ hx₀] at h_lt
    · exact ⟨1, zero_lt_one, fun h_in ↦ False.elim (hx₀ h_in)⟩
  choose r hr_pos hr_spec using h_pt
  have h_cover : K ⊆ ⋃ x₀ ∈ K, Metric.ball x₀ (r x₀) := by
    intro x₀ hx₀
    exact mem_iUnion₂.mpr ⟨x₀, hx₀, Metric.mem_ball_self (hr_pos x₀)⟩
  rcases hK.elim_finite_subcover_image (fun x₀ _ ↦ Metric.isOpen_ball) h_cover with
    ⟨F, hFK, hF_fin, hF_cov⟩
  lift F to Finset (EuclideanSpace ℝ (Fin n)) using hF_fin
  have hF_ne : F.Nonempty := by
    rcases hK_ne with ⟨x₀, hx₀⟩
    rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, _⟩
    exact ⟨y, hyF⟩
  let δ' : ℝ := F.inf' hF_ne r
  have hδ'_pos : 0 < δ' := by
    rw [Finset.lt_inf'_iff]
    intro y _
    exact hr_pos y
  refine ⟨δ', hδ'_pos, fun x' hx' ↦ ?_⟩
  rcases mem_thickening_iff_exists_norm_sub_lt.mp hx' with ⟨x₀, hx₀, hx₀x'⟩
  rcases mem_iUnion₂.mp (hF_cov hx₀) with ⟨y, hyF, hx₀_ball⟩
  have hyK : y ∈ K := hFK hyF
  have hδ'_le : δ' ≤ r y := Finset.inf'_le r hyF
  have hx₀y : ‖x₀ - y‖ < r y := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_ball
  have hx'y : ‖x' - y‖ < 2 * r y := by
    calc
      ‖x' - y‖ = ‖(x' - x₀) + (x₀ - y)‖ := by congr 1; abel
      _ ≤ ‖x' - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
      _ < δ' + r y := add_lt_add (by rwa [norm_sub_rev]) hx₀y
      _ ≤ 2 * r y := by linarith
  exact hr_spec y hyK x' hx'y

/-- **Theorem 3.2(a)** (simplex-level `\varepsilon`-infeasibility,
lines 409, 415–438):
Suppose `f, C` satisfy all conditions for Theorem 2.2 (`SatisfiesStandingAssumptions f X Θ C`).
If `\theta \in \Theta` satisfies `\mathrm{Conv}(C^\ast(\theta)) \subseteq C(\theta)`, then for any
`\varepsilon > 0` there exists `\delta > 0` such that on any simplex `v` containing `\theta` in its
convex hull with vertices in `\Theta`, optimal vertex samples `x^\ast(v_l) \in C^\ast(v_l)`, and
diameter `d(v) < \delta`, the local linear policy approximation `\hat{x}(\theta)` is
`\varepsilon`-infeasible. -/
theorem thm_main_infeasible {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ)
    (h_conv : convexHull ℝ (optimalPolicy f C θ) ⊆ C θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
      (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_star (v l) ∈ optimalPolicy f C (v l)) →
      simplexDiam v < δ →
      IsEpsInfeasible C ε θ (simplexPolicyApprox v x_star θ) := by
  have h_uhc : IsUpperHemicontinuousAt (optimalPolicy f C) Θ θ := by
    have h_on := h.isUpperHemicontinuousOn_optimalPolicy
    rw [isUpperHemicontinuousOn_def] at h_on
    exact h_on θ hθ
  rcases exists_delta_simplexPolicyApprox_mem_thickening_convexHull h_uhc hε with
    ⟨δ, hδ, h_spec⟩
  refine ⟨δ, hδ, fun v x_star hθ_conv hv h_diam ↦ ?_⟩
  rw [isEpsInfeasible_iff]
  exact Metric.thickening_subset_of_subset ε h_conv (h_spec v x_star hθ_conv hv h_diam)

/-- **Theorem 3.2(b)** (simplex-level `\varepsilon`-suboptimality,
lines 410, 448–500):
Suppose `f, C` satisfy all conditions for Theorem 2.2 (`SatisfiesStandingAssumptions f X Θ C`).
If `\theta \in \Theta` satisfies `f(x, \theta) = f^\ast(\theta)` for all
`x \in \mathrm{Conv}(C^\ast(\theta))` (with `f(\cdot, \theta)` continuous at every point of
`\mathrm{Conv}(C^\ast(\theta))`), then for any `\varepsilon > 0` there exists `\delta > 0` such
that on any simplex `v` containing `\theta` in its convex hull with vertices in `\Theta`, optimal
vertex samples `x^\ast(v_l) \in C^\ast(v_l)`, and diameter `d(v) < \delta`, the local linear policy
approximation `\hat{x}(\theta)` is `\varepsilon`-suboptimal. -/
theorem thm_main_suboptimal {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ)
    (hf_conv : ∀ x ∈ convexHull ℝ (optimalPolicy f C θ), f x θ = optimalValue f C θ)
    (hf_cont : ∀ x₀ ∈ convexHull ℝ (optimalPolicy f C θ), ContinuousAt (fun x ↦ f x θ) x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k))
      (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ ∧ x_star (v l) ∈ optimalPolicy f C (v l)) →
      simplexDiam v < δ →
      IsEpsSuboptimal f C ε θ (simplexPolicyApprox v x_star θ) := by
  have hK_comp : IsCompact (convexHull ℝ (optimalPolicy f C θ)) :=
    lem_main (h.isCompact_optimalPolicy hθ)
  rcases exists_thickening_suboptimal_of_isCompact hK_comp hf_cont hf_conv hε with
    ⟨δ', hδ', h_subopt⟩
  have h_uhc : IsUpperHemicontinuousAt (optimalPolicy f C) Θ θ := by
    have h_on := h.isUpperHemicontinuousOn_optimalPolicy
    rw [isUpperHemicontinuousOn_def] at h_on
    exact h_on θ hθ
  rcases exists_delta_simplexPolicyApprox_mem_thickening_convexHull h_uhc hδ' with
    ⟨δ, hδ, h_th⟩
  refine ⟨δ, hδ, fun v x_star hθ_conv hv h_diam ↦ ?_⟩
  rw [isEpsSuboptimal_iff]
  exact h_subopt _ (h_th v x_star hθ_conv hv h_diam)

private lemma continuousAt_slice_of_satisfiesStandingAssumptions_univ {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f Set.univ Θ C)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun x ↦ f x θ) x₀ := by
  have hf_joint := ((satisfiesStandingAssumptions_iff f Set.univ Θ C).mp h).1
  have h_on : ContinuousOn (fun x ↦ f x θ) Set.univ := by
    have h_emb : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, θ)) Set.univ :=
      Continuous.continuousOn (continuous_id.prodMk continuous_const)
    exact hf_joint.comp h_emb (fun x _ ↦ ⟨trivial, hθ⟩)
  exact (continuousOn_univ.mp h_on).continuousAt

/-- **Theorem 3.2** (Convergence Property of Piecewise Linear Policy Approximation, lines 404–413):
Suppose `f : \mathbb{R}^n \times \Theta \to \mathbb{R}` and `C` satisfy the standing assumptions
for Theorem 2.2 (`SatisfiesStandingAssumptions f Set.univ Θ C`), and `\theta \in \Theta`. Then for
any `\varepsilon > 0`:
- (a) If `\mathrm{Conv}(C^\ast(\theta)) \subseteq C(\theta)`, there exists `\delta > 0` such that
  for any optimal training dataset `T = \{(\theta_i, x^\ast(\theta_i))\}_{i=1}^m`
  (`IsOptimalTrainingData f C Θ θ_sample x_star`) and any simplicial triangulation
  `\mathcal{S} = (S_1, \dots, S_d)` of `\theta_sample` (`IsSimplicialTriangulation θ_sample S`)
  with `\theta \in \mathrm{Conv}(\{\theta_1, \dots, \theta_m\})`, if every simplex `S_j` containing
  `\theta` has diameter `d(S_j) < \delta`, then
  `\hat{x}(\theta) = \mathrm{piecewiseLinearPolicyApprox}\ S\ x^\ast\ \theta` is an
  `\varepsilon`-infeasible solution.
- (b) If `f(x, \theta) = f^\ast(\theta)` for all `x \in \mathrm{Conv}(C^\ast(\theta))`, there
  exists `\delta > 0` such that for any optimal training dataset and simplicial triangulation with
  `\theta \in \mathrm{Conv}(\{\theta_1, \dots, \theta_m\})`, if every simplex `S_j` containing
  `\theta` has diameter `d(S_j) < \delta`, then `\hat{x}(\theta)` is an `\varepsilon`-suboptimal
  solution. -/
theorem thm_main {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f Set.univ Θ C)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ)
    {ε : ℝ} (hε : 0 < ε) :
    ((convexHull ℝ (optimalPolicy f C θ) ⊆ C θ →
      ∃ δ > 0, ∀ (m d : ℕ)
        (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
        (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
        (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)),
        IsOptimalTrainingData f C Θ θ_sample x_star →
        IsSimplicialTriangulation θ_sample S →
        θ ∈ convexHull ℝ (Set.range θ_sample) →
        (∀ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) → simplexDiam (S j) < δ) →
        IsEpsInfeasible C ε θ (piecewiseLinearPolicyApprox S x_star θ)) ∧
    ((∀ x ∈ convexHull ℝ (optimalPolicy f C θ), f x θ = optimalValue f C θ) →
      ∃ δ > 0, ∀ (m d : ℕ)
        (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
        (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
        (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)),
        IsOptimalTrainingData f C Θ θ_sample x_star →
        IsSimplicialTriangulation θ_sample S →
        θ ∈ convexHull ℝ (Set.range θ_sample) →
        (∀ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) → simplexDiam (S j) < δ) →
        IsEpsSuboptimal f C ε θ (piecewiseLinearPolicyApprox S x_star θ))) := by
  classical
  have h_extract : ∀ {m d : ℕ}
      (θ_sample : Fin m → EuclideanSpace ℝ (Fin k))
      (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
      (S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)),
      IsOptimalTrainingData f C Θ θ_sample x_star →
      IsSimplicialTriangulation θ_sample S →
      θ ∈ convexHull ℝ (Set.range θ_sample) →
      ∃ j₀ : Fin d,
        θ ∈ convexHull ℝ (Set.range (S j₀)) ∧
        piecewiseLinearPolicyApprox S x_star θ = simplexPolicyApprox (S j₀) x_star θ ∧
        ∀ l : Fin (k + 1), S j₀ l ∈ Θ ∧ x_star (S j₀ l) ∈ optimalPolicy f C (S j₀ l) := by
    intro m d θ_sample x_star S hT hS hθ_hull
    have hS' := (isSimplicialTriangulation_iff θ_sample S).mp hS
    have hT' := (isOptimalTrainingData_iff f C Θ θ_sample x_star).mp hT
    have h_ex : ∃ j : Fin d, θ ∈ convexHull ℝ (Set.range (S j)) := by
      rw [hS'.2.1, mem_iUnion] at hθ_hull
      exact hθ_hull
    let j₀ : Fin d := Classical.choose h_ex
    refine ⟨j₀, Classical.choose_spec h_ex, ?_, fun l ↦ ?_⟩
    · rw [piecewiseLinearPolicyApprox_def, dite_eq_left_of_eq_true (eq_true h_ex)]
    · rcases (hS'.1 j₀).1 ⟨l, rfl⟩ with ⟨i, hi⟩
      rw [← hi]
      exact hT' i
  constructor
  · intro h_conv
    rcases thm_main_infeasible h hθ h_conv hε with ⟨δ, hδ, h_inf⟩
    refine ⟨δ, hδ, fun m d θ_sample x_star S hT hS hθ_hull h_diam ↦ ?_⟩
    rcases h_extract θ_sample x_star S hT hS hθ_hull with ⟨j₀, hj₀_mem, h_pw_eq, hv_opt⟩
    rw [h_pw_eq]
    exact h_inf (S j₀) x_star hj₀_mem hv_opt (h_diam j₀ hj₀_mem)
  · intro hf_conv
    have hf_cont :
        ∀ x₀ ∈ convexHull ℝ (optimalPolicy f C θ), ContinuousAt (fun x ↦ f x θ) x₀ :=
      fun x₀ _ ↦ continuousAt_slice_of_satisfiesStandingAssumptions_univ h hθ x₀
    rcases thm_main_suboptimal h hθ hf_conv hf_cont hε with ⟨δ, hδ, h_sub⟩
    refine ⟨δ, hδ, fun m d θ_sample x_star S hT hS hθ_hull h_diam ↦ ?_⟩
    rcases h_extract θ_sample x_star S hT hS hθ_hull with ⟨j₀, hj₀_mem, h_pw_eq, hv_opt⟩
    rw [h_pw_eq]
    exact h_sub (S j₀) x_star hj₀_mem hv_opt (h_diam j₀ hj₀_mem)

/-! ## Section 3: Example 3.1 Convergence Analysis (lines 501–516) -/

/-- The scalar-parameterized objective function `f(x, \theta) = -\theta x_1 - x_2` of Example 3.1
used in the convergence analysis on lines 501–516. -/
def ex1PiecewiseLinearObj (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -θ * x 0 - x 1

theorem ex1PiecewiseLinearObj_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1PiecewiseLinearObj θ x = -θ * x 0 - x 1 := by
  rfl

@[simp]
theorem ex1PiecewiseLinearObj_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1PiecewiseLinearObj θ x = -θ * x 0 - x 1 := by
  rfl

/-- The optimal value `f^\ast(\theta)` of Example 3.1 for `\theta \in [0, 2]`:
`f^\ast(\theta) = -1` for `\theta \le 1` and `f^\ast(\theta) = -\theta` for `\theta > 1`
(lines 511–515). -/
noncomputable def ex1OptimalVal (θ : ℝ) : ℝ :=
  if θ ≤ 1 then -1 else -θ

theorem ex1OptimalVal_def (θ : ℝ) :
    ex1OptimalVal θ = if θ ≤ 1 then -1 else -θ := by
  rfl

@[simp]
theorem ex1OptimalVal_apply (θ : ℝ) :
    ex1OptimalVal θ = if θ ≤ 1 then -1 else -θ := by
  rfl

/-- The 1D piecewise linear policy approximation `\hat{x}(\theta)` for Example 3.1 with bracketing
sample points `\theta_l \le 1 \le \theta_u` (`\theta_l < \theta_u`, lines 502–507):
- `(0, 1)` for `\theta \le \theta_l`,
- `((\theta - \theta_l)/(\theta_u - \theta_l), (\theta_u - \theta)/(\theta_u - \theta_l))` for
  `\theta_l < \theta < \theta_u`,
- `(1, 0)` for `\theta_u \le \theta`. -/
noncomputable def ex1PiecewiseLinear (θ_l θ_u θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if θ ≤ θ_l then
    WithLp.toLp 2 ![0, 1]
  else if θ < θ_u then
    WithLp.toLp 2 ![(θ - θ_l) / (θ_u - θ_l), (θ_u - θ) / (θ_u - θ_l)]
  else
    WithLp.toLp 2 ![1, 0]

theorem ex1PiecewiseLinear_def (θ_l θ_u θ : ℝ) :
    ex1PiecewiseLinear θ_l θ_u θ =
      if θ ≤ θ_l then
        WithLp.toLp 2 ![0, 1]
      else if θ < θ_u then
        WithLp.toLp 2 ![(θ - θ_l) / (θ_u - θ_l), (θ_u - θ) / (θ_u - θ_l)]
      else
        WithLp.toLp 2 ![1, 0] := by
  rfl

/-- For any `\theta_l < \theta_u` and any `\theta \in \mathbb{R}`, the piecewise linear policy
approximation `\hat{x}(\theta)` of Example 3.1 lies in the feasible region
`C(\theta) = \{(x_1, x_2) \mid x_1 + x_2 \le 1, x_1 \ge 0, x_2 \ge 0\}`, and is therefore
`\varepsilon`-infeasible for every `\varepsilon > 0` (line 509). -/
theorem ex1PiecewiseLinear_mem_feasible {θ_l θ_u : ℝ} (h_lt : θ_l < θ_u) (θ : ℝ) :
    ex1PiecewiseLinear θ_l θ_u θ ∈
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1} ∧
    ∀ ε > 0,
      IsEpsInfeasible
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦
          {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1})
        ε (WithLp.toLp 2 ![θ]) (ex1PiecewiseLinear θ_l θ_u θ) := by
  have h_mem :
      ex1PiecewiseLinear θ_l θ_u θ ∈
        {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1} := by
    rw [ex1PiecewiseLinear_def]
    split_ifs with h1 h2
    · simp
    · simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h_pos : 0 < θ_u - θ_l := sub_pos.mpr h_lt
      have h_gt : θ_l < θ := not_le.mp h1
      refine ⟨?_, div_nonneg (by linarith) (le_of_lt h_pos),
        div_nonneg (by linarith) (le_of_lt h_pos)⟩
      have h_eq : (θ - θ_l) / (θ_u - θ_l) + (θ_u - θ) / (θ_u - θ_l) = 1 := by
        field_simp [ne_of_gt h_pos]
        ring
      linarith
    · simp
  refine ⟨h_mem, fun ε hε ↦ ?_⟩
  rw [isEpsInfeasible_iff]
  exact Metric.self_subset_thickening hε _ h_mem

/-- **Example 3.1 `\varepsilon`-suboptimality bound** (lines 510–516):
If `\theta_l \le 1 \le \theta_u` with `\theta_l < \theta_u` and
`\theta_u - \theta_l < \delta` where `\delta \le 4 \varepsilon` and `\varepsilon > 0`, then for
every `\theta \in \mathbb{R}`, the piecewise linear approximation `ex1PiecewiseLinear θ_l θ_u θ`
satisfies `|f(\hat{x}(\theta), \theta) - f^\ast(\theta)| < \varepsilon`. -/
theorem ex1PiecewiseLinear_eps_suboptimal {θ_l θ_u δ ε : ℝ}
    (hl1 : θ_l ≤ 1) (h1u : 1 ≤ θ_u)
    (h_lt : θ_l < θ_u) (h_diam : θ_u - θ_l < δ) (hδ : δ ≤ 4 * ε) (hε : 0 < ε)
    (θ : ℝ) :
    |ex1PiecewiseLinearObj θ (ex1PiecewiseLinear θ_l θ_u θ) - ex1OptimalVal θ| < ε := by
  rw [ex1PiecewiseLinear_def, ex1OptimalVal_def, ex1PiecewiseLinearObj_def]
  have h_pos : 0 < θ_u - θ_l := sub_pos.mpr h_lt
  have h_ne : θ_u - θ_l ≠ 0 := ne_of_gt h_pos
  split_ifs with h_le_l h_le_1 h_lt_u h_le_1' h_le_1''
  · simp [hε]
  · exfalso
    linarith
  · have h_gt_l : θ_l < θ := not_le.mp h_le_l
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h_diff_eq :
        -θ * ((θ - θ_l) / (θ_u - θ_l)) - (θ_u - θ) / (θ_u - θ_l) - -1 =
          (θ - θ_l) * (1 - θ) / (θ_u - θ_l) := by
      field_simp [h_ne]
      ring
    rw [h_diff_eq]
    have h_nonneg : 0 ≤ (θ - θ_l) * (1 - θ) / (θ_u - θ_l) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt h_pos)
    rw [abs_of_nonneg h_nonneg]
    have h_amgm : (θ - θ_l) * (1 - θ) ≤ (1 - θ_l) ^ 2 / 4 := by
      have h_sq : 0 ≤ ((θ - θ_l) - (1 - θ)) ^ 2 := sq_nonneg _
      linarith
    have h_quad : (1 - θ_l) ^ 2 ≤ (1 - θ_l) * (θ_u - θ_l) := by
      nlinarith
    have h_bound : (θ - θ_l) * (1 - θ) / (θ_u - θ_l) ≤ (1 - θ_l) / 4 := by
      rw [div_le_iff₀ h_pos]
      linarith
    have h_lt_δ : (1 - θ_l) / 4 < δ / 4 := by linarith
    linarith
  · have h_gt_1 : 1 < θ := not_le.mp h_le_1'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h_diff_eq :
        -θ * ((θ - θ_l) / (θ_u - θ_l)) - (θ_u - θ) / (θ_u - θ_l) - -θ =
          (θ - 1) * (θ_u - θ) / (θ_u - θ_l) := by
      field_simp [h_ne]
      ring
    rw [h_diff_eq]
    have h_nonneg : 0 ≤ (θ - 1) * (θ_u - θ) / (θ_u - θ_l) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt h_pos)
    rw [abs_of_nonneg h_nonneg]
    have h_amgm : (θ - 1) * (θ_u - θ) ≤ (θ_u - 1) ^ 2 / 4 := by
      have h_sq : 0 ≤ ((θ - 1) - (θ_u - θ)) ^ 2 := sq_nonneg _
      linarith
    have h_quad : (θ_u - 1) ^ 2 ≤ (θ_u - 1) * (θ_u - θ_l) := by
      nlinarith
    have h_bound : (θ - 1) * (θ_u - θ) / (θ_u - θ_l) ≤ (θ_u - 1) / 4 := by
      rw [div_le_iff₀ h_pos]
      linarith
    have h_lt_δ : (θ_u - 1) / 4 < δ / 4 := by linarith
    linarith
  · have h_ge_u : θ_u ≤ θ := not_lt.mp h_lt_u
    have h_eq_1 : θ = 1 := by linarith
    subst h_eq_1
    simp [hε]
  · simp [hε]

/-- Bridge between `ex1PiecewiseLinearObj` and `ex1Obj` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem ex1PiecewiseLinearObj_eq_ex1Obj (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1PiecewiseLinearObj θ x = ex1Obj x (WithLp.toLp 2 ![θ]) := by
  rw [ex1PiecewiseLinearObj_apply, ex1Obj_apply]
  rfl

/-- Bridge between `ex1OptimalVal θ` and `optimalValue ex1Obj ex1Feasible (WithLp.toLp 2 ![θ])`
for every `\theta \in \mathbb{R}` (lines 511–515). -/
theorem ex1OptimalVal_eq_optimalValue (θ : ℝ) :
    ex1OptimalVal θ = optimalValue ex1Obj ex1Feasible (WithLp.toLp 2 ![θ]) := by
  let θv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![θ]
  have hθ0 : θv 0 = θ := rfl
  rw [ex1OptimalVal_apply]
  split_ifs with h1
  · rcases lt_or_eq_of_le h1 with hlt | heq
    · have hmem : WithLp.toLp 2 ![0, 1] ∈ optimalPolicy ex1Obj ex1Feasible θv := by
        rw [ex1_optimalPolicy_of_lt_one (by simpa [hθ0] using hlt)]
        exact mem_singleton _
      have hval := (mem_optimalPolicy_iff.mp hmem).2
      rw [← hval, ex1Obj_apply]
      norm_num
    · have hmem : WithLp.toLp 2 ![0, 1] ∈ optimalPolicy ex1Obj ex1Feasible θv := by
        rw [ex1_optimalPolicy_of_eq_one (by simpa [hθ0] using heq)]
        simp
      have hval := (mem_optimalPolicy_iff.mp hmem).2
      rw [← hval, ex1Obj_apply]
      norm_num
  · have hgt : 1 < θ := not_le.mp h1
    have hmem : WithLp.toLp 2 ![1, 0] ∈ optimalPolicy ex1Obj ex1Feasible θv := by
      rw [ex1_optimalPolicy_of_gt_one (by simpa [hθ0] using hgt)]
      exact mem_singleton _
    have hval := (mem_optimalPolicy_iff.mp hmem).2
    rw [← hval, ex1Obj_apply]
    simp [hθ0]

/-- Direct `IsEpsSuboptimal` conclusion for `ex1PiecewiseLinear` on `ex1Obj` and `ex1Feasible`
for any `\theta \in \mathbb{R}` (lines 510–516). -/
theorem ex1PiecewiseLinear_isEpsSuboptimal {θ_l θ_u δ ε : ℝ}
    (hl1 : θ_l ≤ 1) (h1u : 1 ≤ θ_u)
    (h_lt : θ_l < θ_u) (h_diam : θ_u - θ_l < δ) (hδ : δ ≤ 4 * ε) (hε : 0 < ε)
    (θ : ℝ) :
    IsEpsSuboptimal ex1Obj ex1Feasible ε (WithLp.toLp 2 ![θ])
      (ex1PiecewiseLinear θ_l θ_u θ) := by
  rw [isEpsSuboptimal_iff, ← ex1PiecewiseLinearObj_eq_ex1Obj, ← ex1OptimalVal_eq_optimalValue θ]
  exact ex1PiecewiseLinear_eps_suboptimal hl1 h1u h_lt h_diam hδ hε θ

/-! ## Section 3.1: General Case with a Stable Sampling Function -/

/-- Objective function `f(x, \theta) = (x_0 - 1)^2 (x_0 - 3)^2 - \theta_0 (x_0 - 3)` of
Example 3.3 (`\label{ex3}`, lines 536–540). -/
def ex3Obj (x : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (x 0 - 1) ^ 2 * (x 0 - 3) ^ 2 - θ 0 * (x 0 - 3)

theorem ex3Obj_def (x : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3Obj x θ = (x 0 - 1) ^ 2 * (x 0 - 3) ^ 2 - θ 0 * (x 0 - 3) := by
  rfl

@[simp]
theorem ex3Obj_apply (x : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3Obj x θ = (x 0 - 1) ^ 2 * (x 0 - 3) ^ 2 - θ 0 * (x 0 - 3) := by
  rfl

/-- Constant discrete feasible correspondence `C(\theta) = \{1, 3\}` of Example 3.3
(`\label{ex3}`, line 538). -/
def ex3Feasible (_θ : EuclideanSpace ℝ (Fin 1)) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]}

theorem ex3Feasible_def (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3Feasible θ = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
  rfl

@[simp]
theorem ex3Feasible_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3Feasible θ = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
  rfl

private lemma ex3Obj_at_one (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3Obj (WithLp.toLp 2 ![1]) θ = 2 * θ 0 := by
  rw [ex3Obj_apply]
  simp
  ring

private lemma ex3Obj_at_three (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3Obj (WithLp.toLp 2 ![3]) θ = 0 := by
  rw [ex3Obj_apply]
  simp

private lemma isCompact_ex3Feasible (θ : EuclideanSpace ℝ (Fin 1)) :
    IsCompact (ex3Feasible θ) := by
  rw [ex3Feasible_apply]
  exact (Set.finite_singleton _).insert _ |>.isCompact

private lemma continuousOn_ex3Obj (θ : EuclideanSpace ℝ (Fin 1)) :
    ContinuousOn (fun x ↦ ex3Obj x θ) (ex3Feasible θ) := by
  rw [ex3Feasible_apply]
  exact ((Set.finite_singleton _).insert _).continuousOn _

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- In Example 3.3 (`\label{ex3}`, line 545), when `\theta_0 < 0`, the optimal policy
correspondence is `C^\ast(\theta) = \{1\}`. -/
theorem ex3_optimalPolicy_of_lt_zero {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 < 0) :
    optimalPolicy ex3Obj ex3Feasible θ = {WithLp.toLp 2 ![1]} := by
  ext x
  rw [mem_optimalPolicy_iff_forall_le (isCompact_ex3Feasible θ) (continuousOn_ex3Obj θ)]
  rw [ex3Feasible_apply, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h_le⟩
    · rfl
    · have h1 := h_le (WithLp.toLp 2 ![1]) (Or.inl rfl)
      rw [ex3Obj_at_three, ex3Obj_at_one] at h1
      linarith
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro y (rfl | rfl)
    · exact le_rfl
    · rw [ex3Obj_at_one, ex3Obj_at_three]
      linarith

/-- In Example 3.3 (`\label{ex3}`, line 546), when `\theta_0 = 0`, the optimal policy
correspondence is `C^\ast(\theta) = \{1, 3\}`. -/
theorem ex3_optimalPolicy_of_eq_zero {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 = 0) :
    optimalPolicy ex3Obj ex3Feasible θ = {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
  ext x
  rw [mem_optimalPolicy_iff_forall_le (isCompact_ex3Feasible θ) (continuousOn_ex3Obj θ)]
  rw [ex3Feasible_apply]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  rintro y (rfl | rfl) <;> rcases hx with rfl | rfl <;>
    simp [ex3Obj_apply, hθ]

/-- In Example 3.3 (`\label{ex3}`, line 547), when `\theta_0 > 0`, the optimal policy
correspondence is `C^\ast(\theta) = \{3\}`. -/
theorem ex3_optimalPolicy_of_gt_zero {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 < θ 0) :
    optimalPolicy ex3Obj ex3Feasible θ = {WithLp.toLp 2 ![3]} := by
  ext x
  rw [mem_optimalPolicy_iff_forall_le (isCompact_ex3Feasible θ) (continuousOn_ex3Obj θ)]
  rw [ex3Feasible_apply, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h_le⟩
    · have h3 := h_le (WithLp.toLp 2 ![3]) (Or.inr rfl)
      rw [ex3Obj_at_one, ex3Obj_at_three] at h3
      linarith
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro y (rfl | rfl)
    · rw [ex3Obj_at_three, ex3Obj_at_one]
      linarith
    · exact le_rfl

/-- First convex-valued sub-correspondence `C^1(\theta)` of `C^\ast(\theta)` in Example 3.3
(`\label{ex3}`, lines 552–556): `\{1\}` for `\theta_0 \le 0` and `\{3\}` for `\theta_0 > 0`. -/
noncomputable def ex3SubCorr1 (θ : EuclideanSpace ℝ (Fin 1)) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if θ 0 ≤ 0 then {WithLp.toLp 2 ![1]} else {WithLp.toLp 2 ![3]}

theorem ex3SubCorr1_def (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3SubCorr1 θ = if θ 0 ≤ 0 then {WithLp.toLp 2 ![1]} else {WithLp.toLp 2 ![3]} := by
  rfl

/-- Second convex-valued sub-correspondence `C^2(\theta)` of `C^\ast(\theta)` in Example 3.3
(`\label{ex3}`, lines 557–561): `\{1\}` for `\theta_0 < 0` and `\{3\}` for `\theta_0 \ge 0`. -/
noncomputable def ex3SubCorr2 (θ : EuclideanSpace ℝ (Fin 1)) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if θ 0 < 0 then {WithLp.toLp 2 ![1]} else {WithLp.toLp 2 ![3]}

theorem ex3SubCorr2_def (θ : EuclideanSpace ℝ (Fin 1)) :
    ex3SubCorr2 θ = if θ 0 < 0 then {WithLp.toLp 2 ![1]} else {WithLp.toLp 2 ![3]} := by
  rfl

/-- Both `ex3SubCorr1` (`C^1`) and `ex3SubCorr2` (`C^2`) are nonempty, convex-valued
sub-correspondences of `optimalPolicy ex3Obj ex3Feasible` (line 550). -/
theorem ex3SubCorr_properties (θ : EuclideanSpace ℝ (Fin 1)) :
    (ex3SubCorr1 θ).Nonempty ∧ Convex ℝ (ex3SubCorr1 θ) ∧
      ex3SubCorr1 θ ⊆ optimalPolicy ex3Obj ex3Feasible θ ∧
    (ex3SubCorr2 θ).Nonempty ∧ Convex ℝ (ex3SubCorr2 θ) ∧
      ex3SubCorr2 θ ⊆ optimalPolicy ex3Obj ex3Feasible θ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex3SubCorr1_def]
    split_ifs <;> exact singleton_nonempty _
  · rw [ex3SubCorr1_def]
    split_ifs <;> exact convex_singleton _
  · rw [ex3SubCorr1_def]
    rcases lt_trichotomy (θ 0) 0 with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (le_of_lt hlt))),
        ex3_optimalPolicy_of_lt_zero hlt]
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (le_of_eq heq))),
        ex3_optimalPolicy_of_eq_zero heq]
      intro x hx
      rw [mem_singleton_iff.mp hx]
      exact Or.inl rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hgt h)),
        ex3_optimalPolicy_of_gt_zero hgt]
  · rw [ex3SubCorr2_def]
    split_ifs <;> exact singleton_nonempty _
  · rw [ex3SubCorr2_def]
    split_ifs <;> exact convex_singleton _
  · rw [ex3SubCorr2_def]
    rcases lt_trichotomy (θ 0) 0 with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
        ex3_optimalPolicy_of_lt_zero hlt]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr (le_of_eq heq.symm) h)),
        ex3_optimalPolicy_of_eq_zero heq]
      intro x hx
      rw [mem_singleton_iff.mp hx]
      exact Or.inr rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr (le_of_lt hgt) h)),
        ex3_optimalPolicy_of_gt_zero hgt]

private lemma norm_one_sub_three_lp :
    ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![3]‖ = 2 := by
  rw [norm_fin_one]
  simp
  norm_num

/-- The convex-valued sub-correspondence `C^1` (`ex3SubCorr1`) is not upper hemicontinuous at
`\theta = 0` (`\label{ex3}`, line 550). -/
theorem not_isUpperHemicontinuousAt_ex3SubCorr1 :
    ¬ IsUpperHemicontinuousAt ex3SubCorr1 Set.univ 0 := by
  rw [isUpperHemicontinuousAt_iff]
  intro h_uhc
  rcases h_uhc 1 zero_lt_one with ⟨δ, hδ, h_ball⟩
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![δ / 2]
  have hθ_pos : 0 < θ 0 := by
    simp [θ]
    linarith
  have hθ_norm : ‖θ - 0‖ < δ := by
    rw [sub_zero, norm_fin_one]
    simp only [θ, Matrix.cons_val_zero, abs_of_pos (half_pos hδ)]
    linarith
  have h_sub := h_ball θ trivial hθ_norm
  have h_θ_eq : ex3SubCorr1 θ = {WithLp.toLp 2 ![3]} := by
    rw [ex3SubCorr1_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hθ_pos h))]
  have h_0_eq : ex3SubCorr1 0 = {WithLp.toLp 2 ![1]} := by
    rw [ex3SubCorr1_def]
    simp
  rw [h_θ_eq, h_0_eq] at h_sub
  have h_mem : (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.thickening 1 ({WithLp.toLp 2 ![1]} : Set (EuclideanSpace ℝ (Fin 1))) :=
    h_sub (mem_singleton _)
  rcases mem_thickening_iff_exists_norm_sub_lt.mp h_mem with ⟨x, hx, h_lt⟩
  rw [mem_singleton_iff.mp hx, norm_one_sub_three_lp] at h_lt
  linarith

/-- The convex-valued sub-correspondence `C^2` (`ex3SubCorr2`) is not upper hemicontinuous at
`\theta = 0` (`\label{ex3}`, line 550). -/
theorem not_isUpperHemicontinuousAt_ex3SubCorr2 :
    ¬ IsUpperHemicontinuousAt ex3SubCorr2 Set.univ 0 := by
  rw [isUpperHemicontinuousAt_iff]
  intro h_uhc
  rcases h_uhc 1 zero_lt_one with ⟨δ, hδ, h_ball⟩
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-δ / 2]
  have hθ_neg : θ 0 < 0 := by
    simp [θ]
    linarith
  have hθ_norm : ‖θ - 0‖ < δ := by
    rw [sub_zero, norm_fin_one]
    have h_abs : |-δ / 2| = δ / 2 := by
      rw [neg_div, abs_neg, abs_of_pos (half_pos hδ)]
    simp only [θ, Matrix.cons_val_zero, h_abs]
    linarith
  have h_sub := h_ball θ trivial hθ_norm
  have h_θ_eq : ex3SubCorr2 θ = {WithLp.toLp 2 ![1]} := by
    rw [ex3SubCorr2_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hθ_neg))]
  have h_0_eq : ex3SubCorr2 0 = {WithLp.toLp 2 ![3]} := by
    rw [ex3SubCorr2_def]
    simp
  rw [h_θ_eq, h_0_eq] at h_sub
  have h_mem : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.thickening 1 ({WithLp.toLp 2 ![3]} : Set (EuclideanSpace ℝ (Fin 1))) :=
    h_sub (mem_singleton _)
  rcases mem_thickening_iff_exists_norm_sub_lt.mp h_mem with ⟨x, hx, h_lt⟩
  rw [mem_singleton_iff.mp hx, norm_sub_rev, norm_one_sub_three_lp] at h_lt
  linarith

/-- In Example 3.3 (`\label{ex3}`, lines 531–562), no stable sampling function exists on
`\Theta = \mathbb{R}`. -/
theorem not_exists_isStableSamplingFun_ex3 :
    ¬ ∃ s : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      IsStableSamplingFun ex3Obj ex3Feasible Set.univ s := by
  rintro ⟨s, hs⟩
  rw [isStableSamplingFun_def] at hs
  rcases hs with ⟨C_bar, h_ne, _h_comp, h_conv, h_uhc, h_sub⟩
  rw [isUpperHemicontinuousOn_def] at h_uhc
  have h_uhc0 : IsUpperHemicontinuousAt C_bar Set.univ 0 := h_uhc 0 trivial
  rw [isUpperHemicontinuousAt_iff] at h_uhc0
  rcases h_uhc0 1 zero_lt_one with ⟨δ, hδ, h_ball⟩
  have h_sub0 : C_bar 0 ⊆ {WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]} := by
    rw [← ex3_optimalPolicy_of_eq_zero (θ := 0) rfl]
    exact (h_sub 0 trivial).2
  have h_not_both :
      ¬ ((WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ C_bar 0 ∧
        (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) ∈ C_bar 0) := by
    rintro ⟨h1, h3⟩
    have h_mid_in :
        (1 / 2 : ℝ) • (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) +
          (1 / 2 : ℝ) • (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) ∈ C_bar 0 :=
      (h_conv 0 trivial) h1 h3 (by norm_num) (by norm_num) (by norm_num)
    have h_mid_pair := h_sub0 h_mid_in
    rcases h_mid_pair with h_eq1 | h_eq3
    · have h0 := congrFun (congrArg WithLp.ofLp h_eq1) 0
      simp at h0
      norm_num at h0
    · have h0 := congrFun (congrArg WithLp.ofLp h_eq3) 0
      simp at h0
      norm_num at h0
  rcases h_ne 0 trivial with ⟨x₀, hx₀⟩
  rcases h_sub0 hx₀ with rfl | rfl
  · have h_C0_eq : C_bar 0 = {WithLp.toLp 2 ![1]} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ by rwa [mem_singleton_iff.mp hy]⟩
      rcases h_sub0 hy with rfl | rfl
      · rfl
      · exact False.elim (h_not_both ⟨hx₀, hy⟩)
    let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![δ / 2]
    have hθ_pos : 0 < θ 0 := by simp [θ]; linarith
    have hθ_norm : ‖θ - 0‖ < δ := by
      rw [sub_zero, norm_fin_one]
      simp only [θ, Matrix.cons_val_zero, abs_of_pos (half_pos hδ)]
      linarith
    have h_s_in : s θ ∈ C_bar θ := (h_sub θ trivial).1
    have h_s_opt : s θ ∈ optimalPolicy ex3Obj ex3Feasible θ := (h_sub θ trivial).2 h_s_in
    rw [ex3_optimalPolicy_of_gt_zero hθ_pos, mem_singleton_iff] at h_s_opt
    have h3_in : (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) ∈ C_bar θ := by
      rwa [← h_s_opt]
    have h3_th := h_ball θ trivial hθ_norm h3_in
    rw [h_C0_eq] at h3_th
    rcases mem_thickening_iff_exists_norm_sub_lt.mp h3_th with ⟨x, hx, h_lt⟩
    rw [mem_singleton_iff.mp hx, norm_one_sub_three_lp] at h_lt
    linarith
  · have h_C0_eq : C_bar 0 = {WithLp.toLp 2 ![3]} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ by rwa [mem_singleton_iff.mp hy]⟩
      rcases h_sub0 hy with rfl | rfl
      · exact False.elim (h_not_both ⟨hy, hx₀⟩)
      · rfl
    let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-δ / 2]
    have hθ_neg : θ 0 < 0 := by simp [θ]; linarith
    have hθ_norm : ‖θ - 0‖ < δ := by
      rw [sub_zero, norm_fin_one]
      have h_abs : |-δ / 2| = δ / 2 := by
        rw [neg_div, abs_neg, abs_of_pos (half_pos hδ)]
      simp only [θ, Matrix.cons_val_zero, h_abs]
      linarith
    have h_s_in : s θ ∈ C_bar θ := (h_sub θ trivial).1
    have h_s_opt : s θ ∈ optimalPolicy ex3Obj ex3Feasible θ := (h_sub θ trivial).2 h_s_in
    rw [ex3_optimalPolicy_of_lt_zero hθ_neg, mem_singleton_iff] at h_s_opt
    have h1_in : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ C_bar θ := by
      rwa [← h_s_opt]
    have h1_th := h_ball θ trivial hθ_norm h1_in
    rw [h_C0_eq] at h1_th
    rcases mem_thickening_iff_exists_norm_sub_lt.mp h1_th with ⟨x, hx, h_lt⟩
    rw [mem_singleton_iff.mp hx, norm_sub_rev, norm_one_sub_three_lp] at h_lt
    linarith

/-- **Theorem 3.3** (`\label{thm_sta}`, lines 565–581):
If `C^\ast(\theta)` is convex (`Convex ℝ (optimalPolicy f C θ)`), then:
- (a) `\mathrm{Conv}(C^\ast(\theta)) \subseteq C(\theta)`, and
- (b) `f(x, \theta) = f^\ast(\theta)` for all `x \in \mathrm{Conv}(C^\ast(\theta))`. -/
theorem thm_sta {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)}
    (h_conv : Convex ℝ (optimalPolicy f C θ)) :
    convexHull ℝ (optimalPolicy f C θ) ⊆ C θ ∧
      ∀ x ∈ convexHull ℝ (optimalPolicy f C θ), f x θ = optimalValue f C θ := by
  rw [h_conv.convexHull_eq]
  exact ⟨optimalPolicy_subset f C θ, fun _ hx ↦ (mem_optimalPolicy_iff.mp hx).2⟩

/-- **Stable Sampling Convergence Corollary** (Section 3.1, line 583):
Under the standing assumptions `SatisfiesStandingAssumptions f Set.univ Θ C`, if `s` is a stable
sampling function with respect to `C^\ast` on `\Theta` (`IsStableSamplingFun f C Θ s`), then for
any `\theta \in \Theta` and `\varepsilon > 0`, there exists `\delta > 0` such that on any simplex
`v` containing `\theta` in its convex hull with vertices in `\Theta` and diameter `d(v) < \delta`,
the local linear policy approximation `\mathrm{simplexPolicyApprox}\ v\ s\ \theta` is both
`\varepsilon`-infeasible and `\varepsilon`-suboptimal (even when `C^\ast(\theta)` itself is not
convex). -/
theorem thm_main_of_isStableSamplingFun {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f Set.univ Θ C)
    {s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hs : IsStableSamplingFun f C Θ s)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ Θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin k),
      θ ∈ convexHull ℝ (Set.range v) →
      (∀ l : Fin (k + 1), v l ∈ Θ) →
      simplexDiam v < δ →
      IsEpsInfeasible C ε θ (simplexPolicyApprox v s θ) ∧
        IsEpsSuboptimal f C ε θ (simplexPolicyApprox v s θ) := by
  rw [isStableSamplingFun_def] at hs
  rcases hs with ⟨C_bar, _h_ne, h_comp, h_conv, h_uhc_on, h_sub⟩
  rw [isUpperHemicontinuousOn_def] at h_uhc_on
  have h_uhc : IsUpperHemicontinuousAt C_bar Θ θ := h_uhc_on θ hθ
  have h_hull_eq : convexHull ℝ (C_bar θ) = C_bar θ := (h_conv θ hθ).convexHull_eq
  have h_hull_sub_opt : convexHull ℝ (C_bar θ) ⊆ optimalPolicy f C θ := by
    rw [h_hull_eq]
    exact (h_sub θ hθ).2
  have h_hull_sub_C : convexHull ℝ (C_bar θ) ⊆ C θ :=
    h_hull_sub_opt.trans (optimalPolicy_subset f C θ)
  have hf_eq : ∀ x₀ ∈ convexHull ℝ (C_bar θ), f x₀ θ = optimalValue f C θ :=
    fun x₀ hx₀ ↦ (mem_optimalPolicy_iff.mp (h_hull_sub_opt hx₀)).2
  have hf_cont : ∀ x₀ ∈ convexHull ℝ (C_bar θ), ContinuousAt (fun x ↦ f x θ) x₀ :=
    fun x₀ _ ↦ continuousAt_slice_of_satisfiesStandingAssumptions_univ h hθ x₀
  have hK_comp : IsCompact (convexHull ℝ (C_bar θ)) := by
    rw [h_hull_eq]
    exact h_comp θ hθ
  rcases exists_delta_simplexPolicyApprox_mem_thickening_convexHull h_uhc hε with
    ⟨δ₁, hδ₁, h_inf⟩
  rcases exists_thickening_suboptimal_of_isCompact hK_comp hf_cont hf_eq hε with
    ⟨δ', hδ', h_subopt⟩
  rcases exists_delta_simplexPolicyApprox_mem_thickening_convexHull h_uhc hδ' with
    ⟨δ₂, hδ₂, h_th⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hθ_conv hv h_diam ↦ ?_⟩
  have hv_bar : ∀ l : Fin (k + 1), v l ∈ Θ ∧ s (v l) ∈ C_bar (v l) :=
    fun l ↦ ⟨hv l, (h_sub (v l) (hv l)).1⟩
  have h_diam₁ : simplexDiam v < δ₁ := lt_of_lt_of_le h_diam (min_le_left _ _)
  have h_diam₂ : simplexDiam v < δ₂ := lt_of_lt_of_le h_diam (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · rw [isEpsInfeasible_iff]
    exact Metric.thickening_subset_of_subset ε h_hull_sub_C (h_inf v s hθ_conv hv_bar h_diam₁)
  · rw [isEpsSuboptimal_iff]
    exact h_subopt _ (h_th v s hθ_conv hv_bar h_diam₂)

end Papers.arxiv_2308_10534
