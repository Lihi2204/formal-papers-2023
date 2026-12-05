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

/-!
# Section 3: Piecewise Linear Policy Approximation

This module formalizes Section 3 of `arXiv:2308.10534v1`, including:
- Corollary 3.1: continuity and Universal Approximation of `C^\ast` when
  `C^\ast(\theta)` is a singleton for every `\theta \in \Theta`.
- Proposition 3.1: existence of a continuous selection for any convex-valued,
  lower hemicontinuous optimal policy correspondence `C^\ast`.
- Example 3.1: a parametric linear program on `\theta \in [0, 2]` whose optimal
  policy correspondence fails lower hemicontinuity at `\theta = 1` and admits no continuous
  selection.
- Lemma 3.1: the finite closed pasting lemma on `\mathbb{R}^k`.
- Theorem 3.1: continuity of the piecewise linear policy approximation
  `\hat{x}` across any simplicial triangulation `\mathcal{S}` of `\mathrm{Conv}(\{\theta_1, \dots,
  \theta_m\})`.

Everything in this module is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_10534.cor_sing_continuous`,
  `Papers.arxiv_2308_10534.cor_sing_continuous_optimalPolicy`,
  `Papers.arxiv_2308_10534.cor_sing`: continuity and neural network universal approximation when
  `C^\ast(\theta)` is a singleton.
- `Papers.arxiv_2308_10534.exists_continuous_selection_of_convex_continuousCorrespondenceOn`,
  `Papers.arxiv_2308_10534.pro_sel`: existence of a continuous selection for convex-valued, lower
  hemicontinuous optimal policy correspondences.
- `Papers.arxiv_2308_10534.ex1Obj`, `Papers.arxiv_2308_10534.ex1Feasible`,
  `Papers.arxiv_2308_10534.ex1ParamSet`, `Papers.arxiv_2308_10534.ex1_optimalPolicy_of_lt_one`,
  `Papers.arxiv_2308_10534.ex1_optimalPolicy_of_eq_one`,
  `Papers.arxiv_2308_10534.ex1_optimalPolicy_of_gt_one`,
  `Papers.arxiv_2308_10534.ex1_not_isLowerHemicontinuousAt_one`,
  `Papers.arxiv_2308_10534.ex1_not_exists_continuous_selection`: Example 3.1 and its failure of
  lower hemicontinuity and continuous selection.
- `Papers.arxiv_2308_10534.lem_con`: finite closed pasting lemma.
- `Papers.arxiv_2308_10534.isCompact_convexHull_range`,
  `Papers.arxiv_2308_10534.isClosed_convexHull_range`,
  `Papers.arxiv_2308_10534.continuousOn_barycentricWeights`,
  `Papers.arxiv_2308_10534.continuousOn_simplexPolicyApprox`,
  `Papers.arxiv_2308_10534.simplexPolicyApprox_eq_on_inter`,
  `Papers.arxiv_2308_10534.piecewiseLinearPolicyApprox_eq_simplexPolicyApprox`,
  `Papers.arxiv_2308_10534.thm_con`: continuity of the piecewise linear policy approximation.

## Source correspondence

- `\label{cor_sing}` (`UAPO.tex`, lines 251–258):
  `cor_sing_continuous`, `cor_sing_continuous_optimalPolicy`, `cor_sing`.
- `\label{pro_sel}` (`UAPO.tex`, lines 267–274):
  `exists_continuous_selection_of_convex_continuousCorrespondenceOn`, `pro_sel`.
- `\label{ex1}` (`UAPO.tex`, lines 278–294):
  `ex1Obj`, `ex1Feasible`, `ex1ParamSet`, `ex1_optimalPolicy_of_lt_one`,
  `ex1_optimalPolicy_of_eq_one`, `ex1_optimalPolicy_of_gt_one`,
  `ex1_not_isLowerHemicontinuousAt_one`, `ex1_not_exists_continuous_selection`.
- `\label{lem_con}` (`UAPO.tex`, lines 334–358):
  `lem_con`.
- `\label{thm_con}` (`UAPO.tex`, lines 318–331 and 359–375):
  `isCompact_convexHull_range`, `isClosed_convexHull_range`, `continuousOn_barycentricWeights`,
  `continuousOn_simplexPolicyApprox`, `simplexPolicyApprox_eq_on_inter`,
  `piecewiseLinearPolicyApprox_eq_simplexPolicyApprox`, `thm_con`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10534

open Set Metric Filter Topology NeuralNetwork

/-! ## Section 3.1: Singleton Optimal Policy and Corollary 3.1 -/

/-- If a correspondence `C : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` is upper hemicontinuous on
`\Theta` and singleton-valued on `\Theta` (`C(\theta) = \{x^\ast(\theta)\}` for all
`\theta \in \Theta`), then the single-valued map `x^\ast` is continuous on `\Theta`
(`\label{cor_sing}`, lines 251–258). -/
theorem cor_sing_continuous {n k : ℕ}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (h_uhc : IsUpperHemicontinuousOn C Θ)
    (h_sing : ∀ θ ∈ Θ, C θ = {x_star θ}) :
    ContinuousOn x_star Θ := by
  intro θ₀ hθ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rw [isUpperHemicontinuousOn_def] at h_uhc
  have h_at := (isUpperHemicontinuousAt_iff C Θ θ₀).mp (h_uhc θ₀ hθ₀)
  rcases h_at ε hε with ⟨δ, hδ, h_sub⟩
  refine ⟨δ, hδ, fun θ hθ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hx_mem : x_star θ ∈ C θ := by
    rw [h_sing θ hθ]
    exact mem_singleton _
  have hx_th : x_star θ ∈ Metric.thickening ε (C θ₀) := h_sub θ hθ hdist hx_mem
  rcases mem_thickening_iff_exists_norm_sub_lt.mp hx_th with ⟨y, hy, hy_lt⟩
  rw [h_sing θ₀ hθ₀, mem_singleton_iff] at hy
  subst hy
  rwa [norm_sub_rev]

/-- Under the standing assumptions, if the optimal policy correspondence
`C^\ast(\theta) = \{x^\ast(\theta)\}` is a singleton for every `\theta \in \Theta`, then `x^\ast`
is continuous on `\Theta` (`\label{cor_sing}`, lines 256–257). -/
theorem cor_sing_continuous_optimalPolicy {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (h : SatisfiesStandingAssumptions f X Θ C)
    (h_sing : ∀ θ ∈ Θ, optimalPolicy f C θ = {x_star θ}) :
    ContinuousOn x_star Θ :=
  cor_sing_continuous h.isUpperHemicontinuousOn_optimalPolicy h_sing

/-- **Corollary 3.1**:
Under the standing assumptions, if `C^\ast(\theta) = \{x^\ast(\theta)\}` is a
singleton for every `\theta \in \Theta`, then on any compact parameter subset `K \subseteq \Theta`
and for any `\varepsilon > 0`, there exists a single-hidden-layer ReLU neural network uniformly
approximating `x^\ast` within `\varepsilon` on `K`. -/
theorem cor_sing {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ K : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (h : SatisfiesStandingAssumptions f X Θ C)
    (hK_sub : K ⊆ Θ) (hK : IsCompact K)
    (h_sing : ∀ θ ∈ Θ, optimalPolicy f C θ = {x_star θ})
    (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin k) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin n) (Fin N) ℝ),
      ∀ θ ∈ K,
        ‖(WithLp.toLp 2 fun j : Fin n ↦
            (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize NeuralNetwork.relu θ.ofLp j) -
          x_star θ‖ < ε :=
  thm_uni hK ((cor_sing_continuous_optimalPolicy h h_sing).mono hK_sub) hε

/-! ## Section 3.2: Continuous Selections and Proposition 3.1 -/

/-- Auxiliary minimum-norm objective `g(x, \theta) = \|x\|^2` used to extract a canonical continuous
selection from a nonempty, compact, convex, continuous correspondence on `\mathbb{R}^n`. -/
private noncomputable def minNormObj {n k : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (_θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖x‖ ^ 2

private lemma continuous_minNormObj {n k : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      minNormObj p.1 p.2) :=
  (continuous_norm.comp continuous_fst).pow 2

private lemma continuous_minNormObj_slice {n k : ℕ} (θ : EuclideanSpace ℝ (Fin k)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ minNormObj x θ) :=
  continuous_norm.pow 2

/-- Uniqueness of the minimum-norm element in a convex set: any two optimal solutions of
`\min_{x \in F(\theta)} \|x\|^2` on a compact convex set `F(\theta)` coincide, by the parallelogram
identity. -/
private lemma optimalPolicy_minNormObj_subsingleton {n k : ℕ}
    {F : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hF_comp : IsCompact (F θ)) (hF_conv : Convex ℝ (F θ))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ optimalPolicy minNormObj F θ) (hy : y ∈ optimalPolicy minNormObj F θ) :
    x = y := by
  rw [mem_optimalPolicy_iff] at hx hy
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_mem : m ∈ F θ :=
    hF_conv hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hm_le : optimalValue minNormObj F θ ≤ minNormObj m θ :=
    optimalValue_le_of_mem hF_comp (continuous_minNormObj_slice θ).continuousOn hm_mem
  have hm_eq : m = (1 / 2 : ℝ) • (x + y) := by
    rw [smul_add]
  have hm_norm : ‖m‖ = (1 / 2 : ℝ) * ‖x + y‖ := by
    rw [hm_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h_para := parallelogram_law_with_norm ℝ x y
  have hx_val : ‖x‖ ^ 2 = optimalValue minNormObj F θ := hx.2
  have hy_val : ‖y‖ ^ 2 = optimalValue minNormObj F θ := hy.2
  have hm_val : optimalValue minNormObj F θ ≤ ((1 / 2 : ℝ) * ‖x + y‖) ^ 2 := by
    simpa [minNormObj, hm_norm] using hm_le
  have h_sub_nonpos : ‖x - y‖ * ‖x - y‖ ≤ 0 := by
    nlinarith [h_para, hx_val, hy_val, hm_val]
  have h_sub_nonneg : 0 ≤ ‖x - y‖ * ‖x - y‖ := mul_self_nonneg ‖x - y‖
  have h_sub_zero : ‖x - y‖ = 0 :=
    mul_self_eq_zero.mp (le_antisymm h_sub_nonpos h_sub_nonneg)
  exact sub_eq_zero.mp (norm_eq_zero.mp h_sub_zero)

/-- Any correspondence `F : \mathbb{R}^k \rightrightarrows \mathbb{R}^n` on `\Theta` with nonempty,
compact, convex values that is both upper and lower hemicontinuous on `\Theta` admits a continuous
selection on `\Theta`. -/
theorem exists_continuous_selection_of_convex_continuousCorrespondenceOn {n k : ℕ}
    {F : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    (hF_ne : ∀ θ ∈ Θ, (F θ).Nonempty)
    (hF_comp : ∀ θ ∈ Θ, IsCompact (F θ))
    (hF_conv : ∀ θ ∈ Θ, Convex ℝ (F θ))
    (hF_uhc : IsUpperHemicontinuousOn F Θ)
    (hF_lhc : IsLowerHemicontinuousOn F Θ) :
    ∃ s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n),
      ContinuousOn s Θ ∧ IsSelectionOn F Θ s := by
  classical
  have hF_cont : IsContinuousCorrespondenceOn F Θ :=
    (isContinuousCorrespondenceOn_iff F Θ).mpr ⟨hF_uhc, hF_lhc⟩
  have h_max :=
    thm_max (f := minNormObj) (X := Set.univ) (Θ := Θ) (C := F)
      continuous_minNormObj.continuousOn (fun θ _ ↦ subset_univ _) hF_comp hF_ne hF_cont
  let s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) :=
    fun θ ↦ if h : (optimalPolicy minNormObj F θ).Nonempty then h.some else 0
  have hs_opt : ∀ θ ∈ Θ, s θ ∈ optimalPolicy minNormObj F θ := by
    intro θ hθ
    have hne : (optimalPolicy minNormObj F θ).Nonempty := (h_max.2.2 θ hθ).1
    dsimp [s]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact hne.some_mem
  have hs_sing : ∀ θ ∈ Θ, optimalPolicy minNormObj F θ = {s θ} := by
    intro θ hθ
    ext x
    rw [mem_singleton_iff]
    constructor
    · intro hx
      exact optimalPolicy_minNormObj_subsingleton (hF_comp θ hθ) (hF_conv θ hθ) hx (hs_opt θ hθ)
    · rintro rfl
      exact hs_opt θ hθ
  refine ⟨s, cor_sing_continuous h_max.2.1 hs_sing, ?_⟩
  rw [isSelectionOn_iff]
  intro θ hθ
  exact ((mem_optimalPolicy_iff.mp (hs_opt θ hθ))).1

/-- **Proposition 3.1** (Existence of a continuous selection):
Under the standing assumptions, if the optimal policy correspondence `C^\ast` is
convex-valued and lower hemicontinuous on `\Theta`, then `C^\ast` admits a continuous selection on
`\Theta`. -/
theorem pro_sel {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin k))}
    {C : EuclideanSpace ℝ (Fin k) → Set (EuclideanSpace ℝ (Fin n))}
    (h : SatisfiesStandingAssumptions f X Θ C)
    (h_conv : ∀ θ ∈ Θ, Convex ℝ (optimalPolicy f C θ))
    (h_lhc : IsLowerHemicontinuousOn (optimalPolicy f C) Θ) :
    ∃ s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n),
      ContinuousOn s Θ ∧ IsSelectionOn (optimalPolicy f C) Θ s :=
  exists_continuous_selection_of_convex_continuousCorrespondenceOn
    (fun _ hθ ↦ h.optimalPolicy_nonempty hθ)
    (fun _ hθ ↦ h.isCompact_optimalPolicy hθ)
    h_conv
    h.isUpperHemicontinuousOn_optimalPolicy
    h_lhc

/-! ## Section 3.3: Example 3.1 -/

/-- Objective function `f(x, \theta) = -\theta x_1 - x_2` of the parametric linear program in
Example 3.1 (`\label{ex1}`, lines 278–283). -/
def ex1Obj (x : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -θ 0 * x 0 - x 1

theorem ex1Obj_def (x : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex1Obj x θ = -θ 0 * x 0 - x 1 := by
  rfl

@[simp]
theorem ex1Obj_apply (x : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex1Obj x θ = -θ 0 * x 0 - x 1 := by
  rfl

/-- Feasible correspondence `C(\theta) = \{(x_1, x_2) \mid x_1 + x_2 \le 1,\; x_1 \ge 0,\;
x_2 \ge 0\}` of Example 3.1 (`\label{ex1}`, lines 278–283). -/
def ex1Feasible (_θ : EuclideanSpace ℝ (Fin 1)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1}

theorem ex1Feasible_def (θ : EuclideanSpace ℝ (Fin 1)) :
    ex1Feasible θ = {x | x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  rfl

@[simp]
theorem mem_ex1Feasible_iff {θ : EuclideanSpace ℝ (Fin 1)} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1Feasible θ ↔ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 :=
  Iff.rfl

/-- Parameter interval `\Theta = [0, 2]` of Example 3.1 (`\label{ex1}`, line 277). -/
def ex1ParamSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ | θ 0 ∈ Set.Icc (0 : ℝ) 2}

theorem ex1ParamSet_def :
    ex1ParamSet = {θ | θ 0 ∈ Set.Icc (0 : ℝ) 2} := by
  rfl

@[simp]
theorem mem_ex1ParamSet_iff {θ : EuclideanSpace ℝ (Fin 1)} :
    θ ∈ ex1ParamSet ↔ 0 ≤ θ 0 ∧ θ 0 ≤ 2 :=
  Iff.rfl

/-- The standard probability simplex of non-negative weight vectors in `\mathbb{R}^m` summing to `1`
is compact. -/
private lemma isCompact_simplexWeights (m : ℕ) :
    IsCompact {w : Fin m → ℝ | (∀ l : Fin m, 0 ≤ w l) ∧ ∑ l : Fin m, w l = 1} := by
  have h_box : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h_closed : IsClosed {w : Fin m → ℝ | (∀ l : Fin m, 0 ≤ w l) ∧ ∑ l : Fin m, w l = 1} := by
    have h1 : IsClosed {w : Fin m → ℝ | ∀ l : Fin m, 0 ≤ w l} := by
      have h_eq : {w : Fin m → ℝ | ∀ l : Fin m, 0 ≤ w l} = ⋂ l : Fin m, {w | 0 ≤ w l} := by
        ext w
        simp
      rw [h_eq]
      exact isClosed_iInter fun l ↦ isClosed_le continuous_const (continuous_apply l)
    have h2 : IsClosed {w : Fin m → ℝ | ∑ l : Fin m, w l = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have h_sub :
      {w : Fin m → ℝ | (∀ l : Fin m, 0 ≤ w l) ∧ ∑ l : Fin m, w l = 1} ⊆
        Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    rintro w ⟨hw_nn, hw_sum⟩ l -
    refine ⟨hw_nn l, ?_⟩
    rw [← hw_sum]
    exact Finset.single_le_sum (fun i _ ↦ hw_nn i) (Finset.mem_univ l)
  exact h_box.of_isClosed_subset h_closed h_sub

private lemma continuous_ex1Obj_slice (θ : EuclideanSpace ℝ (Fin 1)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex1Obj x θ) := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (continuous_const.mul h0).sub h1

private lemma isCompact_ex1Feasible (θ : EuclideanSpace ℝ (Fin 1)) :
    IsCompact (ex1Feasible θ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let Φ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ w 0 • e₀ + w 1 • e₁
  have hΦ_cont : Continuous Φ :=
    ((continuous_apply 0).smul continuous_const).add ((continuous_apply 1).smul continuous_const)
  have h_eq :
      ex1Feasible θ =
        Φ '' {w : Fin 3 → ℝ | (∀ l : Fin 3, 0 ≤ w l) ∧ ∑ l : Fin 3, w l = 1} := by
    ext x
    rw [mem_ex1Feasible_iff, mem_image]
    constructor
    · rintro ⟨hsum, hx0, hx1⟩
      refine ⟨![x 0, x 1, 1 - x 0 - x 1], ?_, ?_⟩
      · refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [hx0, hx1]
          linarith
        · simp [Fin.sum_univ_three]
      · ext i
        fin_cases i <;> simp [Φ, e₀, e₁]
    · rintro ⟨w, ⟨hw_nn, hw_sum⟩, rfl⟩
      have hw0 : 0 ≤ w 0 := hw_nn 0
      have hw1 : 0 ≤ w 1 := hw_nn 1
      have hw2 : 0 ≤ w 2 := hw_nn 2
      have hsum3 : w 0 + w 1 + w 2 = 1 := by
        simpa [Fin.sum_univ_three] using hw_sum
      have hΦ0 : (Φ w) 0 = w 0 := by simp [Φ, e₀, e₁]
      have hΦ1 : (Φ w) 1 = w 1 := by simp [Φ, e₀, e₁]
      rw [hΦ0, hΦ1]
      exact ⟨by linarith, hw0, hw1⟩
  rw [h_eq]
  exact (isCompact_simplexWeights 3).image hΦ_cont

/-- For `\theta < 1` (in particular `\theta \in [0, 1)`), the optimal policy correspondence of
Example 3.1 is the singleton `\{(0, 1)\}` (`\label{ex1}`, line 287). -/
theorem ex1_optimalPolicy_of_lt_one {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 < 1) :
    optimalPolicy ex1Obj ex1Feasible θ = {WithLp.toLp 2 ![0, 1]} := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 1 := rfl
  have hp_mem : p ∈ ex1Feasible θ := by
    rw [mem_ex1Feasible_iff, hp0, hp1]
    norm_num
  ext x
  rw [mem_optimalPolicy_iff_forall_le (isCompact_ex1Feasible θ)
    (continuous_ex1Obj_slice θ).continuousOn, mem_singleton_iff]
  constructor
  · rintro ⟨hx_mem, hx_le⟩
    rw [mem_ex1Feasible_iff] at hx_mem
    have h_cmp := hx_le p hp_mem
    simp only [ex1Obj_apply, hp0, hp1] at h_cmp
    have hx0_eq : x 0 = 0 := by nlinarith [hx_mem.1, hx_mem.2.1, hx_mem.2.2, h_cmp]
    have hx1_eq : x 1 = 1 := by nlinarith [hx_mem.1, hx0_eq, h_cmp]
    ext i
    fin_cases i
    · exact hx0_eq
    · exact hx1_eq
  · rintro rfl
    refine ⟨hp_mem, fun y hy ↦ ?_⟩
    rw [mem_ex1Feasible_iff] at hy
    rw [ex1Obj_apply, ex1Obj_apply, hp0, hp1]
    nlinarith [hy.1, hy.2.1, hy.2.2]

/-- At `\theta = 1`, the optimal policy correspondence of Example 3.1 is the entire segment
`\{(x_1, x_2) \mid x_1 + x_2 = 1,\; x_1 \ge 0,\; x_2 \ge 0\}` (`\label{ex1}`, line 288). -/
theorem ex1_optimalPolicy_of_eq_one {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 = 1) :
    optimalPolicy ex1Obj ex1Feasible θ = {x | x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 1 := rfl
  have hp_mem : p ∈ ex1Feasible θ := by
    rw [mem_ex1Feasible_iff, hp0, hp1]
    norm_num
  ext x
  rw [mem_optimalPolicy_iff_forall_le (isCompact_ex1Feasible θ)
    (continuous_ex1Obj_slice θ).continuousOn]
  change (x ∈ ex1Feasible θ ∧ ∀ y ∈ ex1Feasible θ, ex1Obj x θ ≤ ex1Obj y θ) ↔
    (x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1)
  constructor
  · rintro ⟨hx_mem, hx_le⟩
    rw [mem_ex1Feasible_iff] at hx_mem
    have h_cmp := hx_le p hp_mem
    rw [ex1Obj_apply, ex1Obj_apply, hθ, hp0, hp1] at h_cmp
    exact ⟨by linarith [hx_mem.1, h_cmp], hx_mem.2.1, hx_mem.2.2⟩
  · rintro ⟨hx_sum, hx0, hx1⟩
    refine ⟨(mem_ex1Feasible_iff).mpr ⟨by linarith, hx0, hx1⟩, fun y hy ↦ ?_⟩
    rw [mem_ex1Feasible_iff] at hy
    rw [ex1Obj_apply, ex1Obj_apply, hθ]
    linarith [hy.1]

/-- For `\theta > 1` (in particular `\theta \in (1, 2]`), the optimal policy correspondence of
Example 3.1 is the singleton `\{(1, 0)\}` (`\label{ex1}`, line 289). -/
theorem ex1_optimalPolicy_of_gt_one {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 1 < θ 0) :
    optimalPolicy ex1Obj ex1Feasible θ = {WithLp.toLp 2 ![1, 0]} := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = 0 := rfl
  have hq_mem : q ∈ ex1Feasible θ := by
    rw [mem_ex1Feasible_iff, hq0, hq1]
    norm_num
  ext x
  rw [mem_optimalPolicy_iff_forall_le (isCompact_ex1Feasible θ)
    (continuous_ex1Obj_slice θ).continuousOn, mem_singleton_iff]
  constructor
  · rintro ⟨hx_mem, hx_le⟩
    rw [mem_ex1Feasible_iff] at hx_mem
    have h_cmp := hx_le q hq_mem
    simp only [ex1Obj_apply, hq0, hq1] at h_cmp
    have hx1_eq : x 1 = 0 := by nlinarith [hx_mem.1, hx_mem.2.1, hx_mem.2.2, h_cmp]
    have hx0_eq : x 0 = 1 := by nlinarith [hx_mem.1, hx1_eq, h_cmp]
    ext i
    fin_cases i
    · exact hx0_eq
    · exact hx1_eq
  · rintro rfl
    refine ⟨hq_mem, fun y hy ↦ ?_⟩
    rw [mem_ex1Feasible_iff] at hy
    rw [ex1Obj_apply, ex1Obj_apply, hq0, hq1]
    nlinarith [hy.1, hy.2.1, hy.2.2]

private lemma norm_fin1_eq_abs (θ : EuclideanSpace ℝ (Fin 1)) : ‖θ‖ = |θ 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

/-- The optimal policy correspondence `C^\ast` of Example 3.1 is not lower hemicontinuous at
`\theta_0 = 1` within `\Theta = [0, 2]` (`\label{ex1}`, lines 276–294). -/
theorem ex1_not_isLowerHemicontinuousAt_one :
    ¬ IsLowerHemicontinuousAt (optimalPolicy ex1Obj ex1Feasible) ex1ParamSet
        (WithLp.toLp 2 ![1]) := by
  rw [isLowerHemicontinuousAt_iff]
  intro h_lhc
  rcases h_lhc (1 / 2) (by norm_num) with ⟨δ, hδ, h_sub⟩
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 + η]
  have hθ₀_val : θ₀ 0 = 1 := rfl
  have hθ_val : θ 0 = 1 + η := rfl
  have hθ_mem : θ ∈ ex1ParamSet := by
    rw [mem_ex1ParamSet_iff, hθ_val]
    exact ⟨by linarith, by linarith⟩
  have h_dist : ‖θ - θ₀‖ < δ := by
    rw [norm_fin1_eq_abs]
    have h_sub_val : (θ - θ₀) 0 = η := by
      change (1 + η) - 1 = η
      ring
    rw [h_sub_val, abs_of_pos hη_pos]
    exact hη_lt_δ
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp_mem : p ∈ optimalPolicy ex1Obj ex1Feasible θ₀ := by
    rw [ex1_optimalPolicy_of_eq_one hθ₀_val]
    change (0 : ℝ) + 1 = 1 ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ)
    norm_num
  have hp_th : p ∈ Metric.thickening (1 / 2) (optimalPolicy ex1Obj ex1Feasible θ) :=
    h_sub θ hθ_mem h_dist hp_mem
  rcases mem_thickening_iff_exists_norm_sub_lt.mp hp_th with ⟨q, hq_mem, hqp_lt⟩
  have hθ_gt : 1 < θ 0 := by linarith [hθ_val, hη_pos]
  have h_opt_q₀ : optimalPolicy ex1Obj ex1Feasible θ = {q₀} :=
    ex1_optimalPolicy_of_gt_one hθ_gt
  rw [h_opt_q₀, mem_singleton_iff] at hq_mem
  subst hq_mem
  have h_coord : ‖(q₀ - p) 0‖ ≤ ‖q₀ - p‖ :=
    PiLp.norm_apply_le (q₀ - p) 0
  have h_coord_eq : ‖(q₀ - p) 0‖ = 1 := by
    change |(1 : ℝ) - 0| = 1
    norm_num
  linarith

/-- The optimal policy correspondence `C^\ast` of Example 3.1 admits no continuous selection on
`\Theta = [0, 2]` (`\label{ex1}`, line 293). -/
theorem ex1_not_exists_continuous_selection :
    ¬ ∃ s : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
        ContinuousOn s ex1ParamSet ∧
          IsSelectionOn (optimalPolicy ex1Obj ex1Feasible) ex1ParamSet s := by
  rintro ⟨s, hs_cont, hs_sel⟩
  rw [isSelectionOn_iff] at hs_sel
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hθ₀_val : θ₀ 0 = 1 := rfl
  have hθ₀_mem : θ₀ ∈ ex1ParamSet := by
    rw [mem_ex1ParamSet_iff, hθ₀_val]
    norm_num
  rcases Metric.continuousWithinAt_iff.mp (hs_cont θ₀ hθ₀_mem) (1 / 2) (by norm_num) with
    ⟨δ, hδ, h_ball⟩
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  let θ_l : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 - η]
  let θ_r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 + η]
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hθ_l_val : θ_l 0 = 1 - η := rfl
  have hθ_r_val : θ_r 0 = 1 + η := rfl
  have hθ_l_mem : θ_l ∈ ex1ParamSet := by
    rw [mem_ex1ParamSet_iff, hθ_l_val]
    exact ⟨by linarith, by linarith⟩
  have hθ_r_mem : θ_r ∈ ex1ParamSet := by
    rw [mem_ex1ParamSet_iff, hθ_r_val]
    exact ⟨by linarith, by linarith⟩
  have h_dist_l : dist θ_l θ₀ < δ := by
    rw [dist_eq_norm, norm_fin1_eq_abs]
    have h_sub : (θ_l - θ₀) 0 = -η := by
      change (1 - η) - 1 = -η
      ring
    rw [h_sub, abs_neg, abs_of_pos hη_pos]
    exact hη_lt_δ
  have h_dist_r : dist θ_r θ₀ < δ := by
    rw [dist_eq_norm, norm_fin1_eq_abs]
    have h_sub : (θ_r - θ₀) 0 = η := by
      change (1 + η) - 1 = η
      ring
    rw [h_sub, abs_of_pos hη_pos]
    exact hη_lt_δ
  have hs_l : s θ_l = p := by
    have h_in := hs_sel θ_l hθ_l_mem
    have h_opt : optimalPolicy ex1Obj ex1Feasible θ_l = {p} :=
      ex1_optimalPolicy_of_lt_one (by linarith [hθ_l_val, hη_pos])
    rw [h_opt, mem_singleton_iff] at h_in
    exact h_in
  have hs_r : s θ_r = q₀ := by
    have h_in := hs_sel θ_r hθ_r_mem
    have h_opt : optimalPolicy ex1Obj ex1Feasible θ_r = {q₀} :=
      ex1_optimalPolicy_of_gt_one (by linarith [hθ_r_val, hη_pos])
    rw [h_opt, mem_singleton_iff] at h_in
    exact h_in
  have h_lt_l : dist (s θ_l) (s θ₀) < 1 / 2 := h_ball hθ_l_mem h_dist_l
  have h_lt_r : dist (s θ_r) (s θ₀) < 1 / 2 := h_ball hθ_r_mem h_dist_r
  have h_tri : dist (s θ_r) (s θ_l) < 1 := by
    calc
      dist (s θ_r) (s θ_l) ≤ dist (s θ_r) (s θ₀) + dist (s θ₀) (s θ_l) :=
        dist_triangle _ _ _
      _ = dist (s θ_r) (s θ₀) + dist (s θ_l) (s θ₀) := by rw [dist_comm (s θ₀)]
      _ < 1 / 2 + 1 / 2 := add_lt_add h_lt_r h_lt_l
      _ = 1 := by norm_num
  rw [dist_eq_norm, hs_r, hs_l] at h_tri
  have h_coord : ‖(q₀ - p) 0‖ ≤ ‖q₀ - p‖ :=
    PiLp.norm_apply_le (q₀ - p) 0
  have h_coord_eq : ‖(q₀ - p) 0‖ = 1 := by
    change |(1 : ℝ) - 0| = 1
    norm_num
  linarith

/-! ## Section 3.4: Finite Closed Pasting Lemma -/

/-- **Lemma 3.1** (`\label{lem_con}`, lines 334–358):
Let `X_1, \dots, X_d` be closed subsets of `\mathbb{R}^k`, and let `f_j : X_j \to \mathbb{R}^n`
(`j = 1, \dots, d`) be continuous functions on `X_j` that agree on all non-empty intersections
`\bigcap_{j \in J} X_j`. If `f : \mathbb{R}^k \to \mathbb{R}^n` satisfies `f(x) = f_j(x)` for all
`j` and `x \in X_j`, then `f` is continuous on `\bigcup_{j=1}^d X_j`. -/
theorem lem_con {n k d : ℕ}
    {X : Fin d → Set (EuclideanSpace ℝ (Fin k))}
    {f_piece : Fin d → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ j : Fin d, IsClosed (X j))
    (hf_piece : ∀ j : Fin d, ContinuousOn (f_piece j) (X j))
    (h_compat : ∀ (J : Finset (Fin d)), J.Nonempty → ∀ j₁ ∈ J, ∀ j₂ ∈ J,
      Set.EqOn (f_piece j₁) (f_piece j₂) (⋂ j ∈ J, X j))
    (hf_eq : ∀ j : Fin d, ∀ x ∈ X j, f x = f_piece j x) :
    ContinuousOn f (⋃ j : Fin d, X j) := by
  classical
  intro x hx_union
  rcases mem_iUnion.mp hx_union with ⟨j₀, hj₀⟩
  rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
  intro j
  by_cases hxj : x ∈ X j
  · have h_on : ContinuousWithinAt (f_piece j) (X j) x := hf_piece j x hxj
    have h_congr : f =ᶠ[𝓝[X j] x] f_piece j :=
      eventually_nhdsWithin_of_forall fun y hy ↦ hf_eq j y hy
    have h_compat_pt : f_piece j₀ x = f_piece j x := by
      apply h_compat {j₀, j} (Finset.insert_nonempty j₀ {j})
        j₀ (Finset.mem_insert_self j₀ {j})
        j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      rw [mem_iInter₂]
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi_sing
      · exact hj₀
      · rw [Finset.mem_singleton.mp hi_sing]
        exact hxj
    have h_fx : f x = f_piece j x := by
      rw [hf_eq j₀ x hj₀, h_compat_pt]
    exact h_on.congr_of_eventuallyEq h_congr h_fx
  · have h_compl : (X j)ᶜ ∈ 𝓝 x := (hX j).isOpen_compl.mem_nhds hxj
    have h_empty : (∅ : Set (EuclideanSpace ℝ (Fin k))) ∈ 𝓝[X j] x := by
      rw [← inter_compl_self (X j)]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h_compl)
    rw [empty_mem_iff_bot.mp h_empty]
    exact tendsto_bot

/-! ## Section 3.5: Continuity of Piecewise Linear Policy Approximation -/

/-- The convex hull `\mathrm{Conv}(\{\theta_1, \dots, \theta_{k+1}\})` of `k + 1` vertices in
`\mathbb{R}^k` is compact. -/
theorem isCompact_convexHull_range {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)) :
    IsCompact (convexHull ℝ (Set.range v)) := by
  let Φ : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun w ↦ ∑ l : Fin (k + 1), w l • v l
  have hΦ_cont : Continuous Φ := by fun_prop
  have h_eq :
      convexHull ℝ (Set.range v) =
        Φ '' {w : Fin (k + 1) → ℝ |
          (∀ l : Fin (k + 1), 0 ≤ w l) ∧ ∑ l : Fin (k + 1), w l = 1} := by
    ext θ
    rw [mem_convexHull_range_iff_exists_barycentricWeights, mem_image]
    constructor
    · rintro ⟨w, hw⟩
      rw [isBarycentricWeights_iff] at hw
      exact ⟨w, ⟨hw.1, hw.2.1⟩, hw.2.2⟩
    · rintro ⟨w, ⟨hw_nn, hw_sum⟩, hΦw⟩
      exact ⟨w, (isBarycentricWeights_iff v θ w).mpr ⟨hw_nn, hw_sum, hΦw⟩⟩
  rw [h_eq]
  exact (isCompact_simplexWeights (k + 1)).image hΦ_cont

/-- The convex hull `\mathrm{Conv}(\{\theta_1, \dots, \theta_{k+1}\})` of `k + 1` vertices in
`\mathbb{R}^k` is closed. -/
theorem isClosed_convexHull_range {k : ℕ}
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)) :
    IsClosed (convexHull ℝ (Set.range v)) :=
  (isCompact_convexHull_range v).isClosed

/-- If `v` is an affinely independent `(k + 1)`-tuple of vertices in `\mathbb{R}^k`, the canonical
barycentric coordinate map `y(\theta) = (\lambda_1(\theta), \dots, \lambda_{k+1}(\theta))` is
continuous on `\mathrm{Conv}(\mathrm{range}(v))` (`\label{thm_con}`, line 359). -/
theorem continuousOn_barycentricWeights {k : ℕ}
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)} (hv : AffineIndependent ℝ v) :
    ContinuousOn (barycentricWeights v) (convexHull ℝ (Set.range v)) := by
  let Δ : Set (Fin (k + 1) → ℝ) :=
    {w : Fin (k + 1) → ℝ | (∀ l : Fin (k + 1), 0 ≤ w l) ∧ ∑ l : Fin (k + 1), w l = 1}
  have hΔ_comp : IsCompact Δ := isCompact_simplexWeights (k + 1)
  let Φ : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun w ↦ ∑ l : Fin (k + 1), w l • v l
  have hΦ_cont : Continuous Φ := by fun_prop
  have h_left_inv : ∀ w ∈ Δ, barycentricWeights v (Φ w) = w := by
    rintro w ⟨hw_nn, hw_sum⟩
    apply barycentricWeights_eq_of_isBarycentricWeights hv
    exact (isBarycentricWeights_iff v (Φ w) w).mpr ⟨hw_nn, hw_sum, rfl⟩
  have h_right_inv : ∀ θ ∈ convexHull ℝ (Set.range v),
      barycentricWeights v θ ∈ Δ ∧ Φ (barycentricWeights v θ) = θ := by
    intro θ hθ
    have h_spec := (isBarycentricWeights_iff v θ (barycentricWeights v θ)).mp
      (barycentricWeights_spec hθ)
    exact ⟨⟨h_spec.1, h_spec.2.1⟩, h_spec.2.2⟩
  intro θ₀ hθ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let w₀ : Fin (k + 1) → ℝ := barycentricWeights v θ₀
  let K₁ : Set (Fin (k + 1) → ℝ) := Δ \ Metric.ball w₀ ε
  have hK₁_comp : IsCompact K₁ := hΔ_comp.diff Metric.isOpen_ball
  rcases K₁.eq_empty_or_nonempty with h_emp | hK₁_ne
  · refine ⟨1, zero_lt_one, fun θ hθ _ ↦ ?_⟩
    have hw_Δ : barycentricWeights v θ ∈ Δ := (h_right_inv θ hθ).1
    have hw_ball : barycentricWeights v θ ∈ Metric.ball w₀ ε := by
      by_contra h_not
      have h_in : barycentricWeights v θ ∈ K₁ := ⟨hw_Δ, h_not⟩
      rw [h_emp] at h_in
      exact notMem_empty _ h_in
    simpa [Metric.mem_ball, w₀] using hw_ball
  · have hg_cont : ContinuousOn (fun w : Fin (k + 1) → ℝ ↦ dist (Φ w) θ₀) K₁ :=
      (hΦ_cont.dist continuous_const).continuousOn
    rcases hK₁_comp.exists_isMinOn hK₁_ne hg_cont with ⟨w_min, hw_min, h_min⟩
    have hδ_pos : 0 < dist (Φ w_min) θ₀ := by
      rw [dist_pos]
      intro h_eq
      have hw_eq : w_min = w₀ := by
        calc
          w_min = barycentricWeights v (Φ w_min) := (h_left_inv w_min hw_min.1).symm
          _ = barycentricWeights v θ₀ := by rw [h_eq]
          _ = w₀ := rfl
      have hw₀_ball : w_min ∈ Metric.ball w₀ ε := by
        rw [hw_eq]
        exact Metric.mem_ball_self hε
      exact hw_min.2 hw₀_ball
    refine ⟨dist (Φ w_min) θ₀, hδ_pos, fun θ hθ hdist ↦ ?_⟩
    have hw_Δ : barycentricWeights v θ ∈ Δ := (h_right_inv θ hθ).1
    have hΦw : Φ (barycentricWeights v θ) = θ := (h_right_inv θ hθ).2
    by_contra h_not_lt
    have hw_K₁ : barycentricWeights v θ ∈ K₁ := by
      refine ⟨hw_Δ, ?_⟩
      simpa [Metric.mem_ball, w₀] using h_not_lt
    have h_le : dist (Φ w_min) θ₀ ≤ dist (Φ (barycentricWeights v θ)) θ₀ :=
      isMinOn_iff.mp h_min (barycentricWeights v θ) hw_K₁
    rw [hΦw] at h_le
    linarith

/-- On each simplex `\mathrm{Conv}(S_j)` with affinely independent vertices `v = S_j`, the local
linear policy approximation `\hat{x}_j(\theta) = \sum_{l=1}^{k+1} \lambda^j_l(\theta)
x^\ast(\theta^j_l)` is continuous (`\label{thm_con}`, line 359). -/
theorem continuousOn_simplexPolicyApprox {n k : ℕ}
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin k)} (hv : AffineIndependent ℝ v)
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (simplexPolicyApprox v x_star) (convexHull ℝ (Set.range v)) := by
  let Ψ : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ ∑ l : Fin (k + 1), w l • x_star (v l)
  have hΨ_cont : Continuous Ψ := by fun_prop
  have h_comp : ContinuousOn (Ψ ∘ barycentricWeights v) (convexHull ℝ (Set.range v)) :=
    hΨ_cont.comp_continuousOn (continuousOn_barycentricWeights hv)
  exact h_comp.congr fun θ _ ↦ simplexPolicyApprox_def v x_star θ

/-- Under a simplicial triangulation `\mathcal{S}` (`IsSimplicialTriangulation`), any two local
simplex policy approximations `\hat{x}_{j_1}` and `\hat{x}_{j_2}` agree on the intersection
`\mathrm{Conv}(S_{j_1}) \cap \mathrm{Conv}(S_{j_2})` (`\label{thm_con}`, lines 360–364). -/
theorem simplexPolicyApprox_eq_on_inter {n k m d : ℕ}
    {θ_sample : Fin m → EuclideanSpace ℝ (Fin k)}
    {S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)}
    (hS : IsSimplicialTriangulation θ_sample S)
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (j₁ j₂ : Fin d) {θ : EuclideanSpace ℝ (Fin k)}
    (hθ₁ : θ ∈ convexHull ℝ (Set.range (S j₁)))
    (hθ₂ : θ ∈ convexHull ℝ (Set.range (S j₂))) :
    simplexPolicyApprox (S j₁) x_star θ = simplexPolicyApprox (S j₂) x_star θ := by
  classical
  rw [isSimplicialTriangulation_iff] at hS
  rcases hS with ⟨h_aff, _, h_inter⟩
  have hv₁ : AffineIndependent ℝ (S j₁) := (h_aff j₁).2
  have hv₂ : AffineIndependent ℝ (S j₂) := (h_aff j₂).2
  let J : Finset (Fin d) := {j₁, j₂}
  have hJ_ne : J.Nonempty := Finset.insert_nonempty j₁ {j₂}
  have hθ_in_inter : θ ∈ ⋂ j ∈ J, convexHull ℝ (Set.range (S j)) := by
    rw [mem_iInter₂]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj_sing
    · exact hθ₁
    · rw [Finset.mem_singleton.mp hj_sing]
      exact hθ₂
  rw [h_inter J hJ_ne] at hθ_in_inter
  have h_sub_inter :
      (⋂ j ∈ J, Set.range (S j)) ⊆ Set.range (S j₁) ∩ Set.range (S j₂) := by
    intro p hp
    rw [mem_iInter₂] at hp
    exact ⟨hp j₁ (Finset.mem_insert_self j₁ {j₂}),
      hp j₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))⟩
  have hθ_conv_pair : θ ∈ convexHull ℝ (Set.range (S j₁) ∩ Set.range (S j₂)) :=
    convexHull_mono h_sub_inter hθ_in_inter
  let W : Set (EuclideanSpace ℝ (Fin k)) :=
    {p | ∃ (w₁ w₂ : Fin (k + 1) → ℝ),
      IsBarycentricWeights (S j₁) p w₁ ∧
      IsBarycentricWeights (S j₂) p w₂ ∧
      ∑ l : Fin (k + 1), w₁ l • x_star (S j₁ l) =
        ∑ l : Fin (k + 1), w₂ l • x_star (S j₂ l)}
  have hW_sub : Set.range (S j₁) ∩ Set.range (S j₂) ⊆ W := by
    rintro p ⟨⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
    refine ⟨Pi.single l₁ 1, Pi.single l₂ 1, ?_, ?_, ?_⟩
    · rw [isBarycentricWeights_iff]
      refine ⟨fun l ↦ ?_, by simp, ?_⟩
      · by_cases h : l = l₁ <;> simp [h]
      · simp [Pi.single_apply, hl₁]
    · rw [isBarycentricWeights_iff]
      refine ⟨fun l ↦ ?_, by simp, ?_⟩
      · by_cases h : l = l₂ <;> simp [h]
      · simp [Pi.single_apply, hl₂]
    · simp [Pi.single_apply, hl₁, hl₂]
  have hW_conv : Convex ℝ W := by
    rintro p ⟨w₁, w₂, hw₁, hw₂, h_eq_p⟩ q ⟨u₁, u₂, hu₁, hu₂, h_eq_q⟩ a b ha hb hab
    rw [isBarycentricWeights_iff] at hw₁ hw₂ hu₁ hu₂
    refine ⟨fun l ↦ a * w₁ l + b * u₁ l, fun l ↦ a * w₂ l + b * u₂ l, ?_, ?_, ?_⟩
    · rw [isBarycentricWeights_iff]
      refine ⟨fun l ↦ add_nonneg (mul_nonneg ha (hw₁.1 l)) (mul_nonneg hb (hu₁.1 l)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2.1, hu₁.2.1, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
          hw₁.2.2, hu₁.2.2]
    · rw [isBarycentricWeights_iff]
      refine ⟨fun l ↦ add_nonneg (mul_nonneg ha (hw₂.1 l)) (mul_nonneg hb (hu₂.1 l)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₂.2.1, hu₂.2.1, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
          hw₂.2.2, hu₂.2.2]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h_eq_p, h_eq_q]
  rcases convexHull_min hW_sub hW_conv hθ_conv_pair with ⟨w₁, w₂, hw₁, hw₂, h_sum_eq⟩
  rw [simplexPolicyApprox_eq_of_isBarycentricWeights hv₁ x_star hw₁,
    simplexPolicyApprox_eq_of_isBarycentricWeights hv₂ x_star hw₂, h_sum_eq]

/-- Under a simplicial triangulation `\mathcal{S}`, the piecewise linear policy approximation
`\hat{x}` agrees with `\hat{x}_j` on every simplex `\mathrm{Conv}(S_j)` (`\label{thm_con}`,
lines 366–373). -/
theorem piecewiseLinearPolicyApprox_eq_simplexPolicyApprox {n k m d : ℕ}
    {θ_sample : Fin m → EuclideanSpace ℝ (Fin k)}
    {S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)}
    (hS : IsSimplicialTriangulation θ_sample S)
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (j : Fin d) {θ : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ convexHull ℝ (Set.range (S j))) :
    piecewiseLinearPolicyApprox S x_star θ = simplexPolicyApprox (S j) x_star θ := by
  classical
  have hex : ∃ i : Fin d, θ ∈ convexHull ℝ (Set.range (S i)) := ⟨j, hθ⟩
  rw [piecewiseLinearPolicyApprox_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact simplexPolicyApprox_eq_on_inter hS x_star (Classical.choose hex) j
    (Classical.choose_spec hex) hθ

/-- **Theorem 3.1** (Continuity of Policy Approximation, lines 318–331):
For any simplicial triangulation `\mathcal{S} = \{S_1, \dots, S_d\}` of
`\mathrm{Conv}(\{\theta_1, \dots, \theta_m\})`, the piecewise linear policy approximation
`\hat{x} : \mathrm{Conv}(\{\theta_1, \dots, \theta_m\}) \to \mathbb{R}^n` is continuous on
`\mathrm{Conv}(\{\theta_1, \dots, \theta_m\})`. -/
theorem thm_con {n k m d : ℕ}
    {θ_sample : Fin m → EuclideanSpace ℝ (Fin k)}
    {S : Fin d → Fin (k + 1) → EuclideanSpace ℝ (Fin k)}
    (hS : IsSimplicialTriangulation θ_sample S)
    (x_star : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (piecewiseLinearPolicyApprox S x_star)
      (convexHull ℝ (Set.range θ_sample)) := by
  have hS_iff := (isSimplicialTriangulation_iff θ_sample S).mp hS
  rw [hS_iff.2.1]
  refine lem_con
    (fun j ↦ isClosed_convexHull_range (S j))
    (fun j ↦ continuousOn_simplexPolicyApprox (hS_iff.1 j).2 x_star)
    (fun J _ j₁ hj₁ j₂ hj₂ θ hθ ↦ ?_)
    (fun j θ hθ ↦ piecewiseLinearPolicyApprox_eq_simplexPolicyApprox hS x_star j hθ)
  rw [mem_iInter₂] at hθ
  exact simplexPolicyApprox_eq_on_inter hS x_star j₁ j₂ (hθ j₁ hj₁) (hθ j₂ hj₂)

end Papers.arxiv_2308_10534
