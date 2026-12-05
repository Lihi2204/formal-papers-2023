module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11646.RoughPathGeometric

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Rough-Path Interpolation Inequality, Errata Disproofs, and Repaired Interpolation

Formalization of the quantitative rough-path interpolation inequality, formal counterexamples to
the literal statement of Theorem 2.8, and the sharp repaired interpolation theorems on
$\mathscr{C}^\beta$ and $\mathscr{C}_g^\beta$ from Section 2 (lines 170–178) and Section 3
(lines 407–410) of `arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Quantitative interpolation inequalities**:
  `nnTwoParamHolderNorm_le_rpow_mul_sup`, `roughPathNorm_le_rpow_mul_sup`.
- **Counterexamples to the literal source statement**:
  `not_interpolation_closureSmoothRoughPath_of_holderRoughPath`,
  `not_interpolation_holderRoughPath_without_chen_limit`.
- **Repaired rough-path interpolation theorems**:
  `interpolation_holderRoughPath`, `interpolation_closureSmoothRoughPath`.

## Source correspondence

- Sec. 3 quantitative interpolation inequality (lines 407–410):
  `nnTwoParamHolderNorm_le_rpow_mul_sup`, `roughPathNorm_le_rpow_mul_sup`.
- Thm. 2.8 (`\label{theorem:interpolation}`, lines 170–178):
  `not_interpolation_closureSmoothRoughPath_of_holderRoughPath`,
  `not_interpolation_holderRoughPath_without_chen_limit`,
  `interpolation_holderRoughPath`, `interpolation_closureSmoothRoughPath`.

## Formalization Notes

- **Theorem 2.8 (`\label{theorem:interpolation}`, lines 170–178)**: As literally stated in
  `arXiv:2304.11646` (alongside the typographical interval `(1/3,1,2]` for `(1/3,1/2]` at line 171),
  assuming $(X_N, \mathbb{X}_N) \in \mathscr{C}^\beta$ with uniformly bounded $\beta$- and
  $2\beta$-seminorms and pointwise convergence $X_N(t) \to X(t)$, $\mathbb{X}_N(0, t) \to
  \mathbb{X}(0, t)$ neither forces $(X, \mathbb{X}) \in \mathscr{C}_g^\alpha$
  (`not_interpolation_closureSmoothRoughPath_of_holderRoughPath`, witnessed by non-geometric drift
  $(0, (t - s) E_{0,0})$) nor constrains $\mathbb{X}(s, t)$ for $s > 0$ without Chen's relation on
  the limit (`not_interpolation_holderRoughPath_without_chen_limit`). Imposing Chen's relation on
  $(X, \mathbb{X})$ yields convergence in $\mathscr{C}^\alpha$ (`interpolation_holderRoughPath`),
  and additionally assuming $(X_N, \mathbb{X}_N) \in \mathscr{C}_g^\beta$ yields convergence in
  $\mathscr{C}_g^\alpha$ (`interpolation_closureSmoothRoughPath`).
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

private lemma dist_le_on_Icc {T : ℝ} (s t : Set.Icc (0 : ℝ) T) : dist s t ≤ T := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [s.2.1, s.2.2, t.2.1, t.2.2], by linarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩

/-! ### 1. Quantitative rough-path interpolation inequality -/

section QuantitativeInterpolation

/-- Quantitative two-parameter Hölder interpolation: if $A \in \mathcal{C}_2^\beta$ is bounded by
$M \ge 0$, then for $0 < \gamma < \beta$ and $\kappa = 1 - \gamma / \beta$,
$A \in \mathcal{C}_2^\gamma$ and $\|A\|_\gamma \le \|A\|_\beta^{1 - \kappa} M^\kappa$. -/
theorem nnTwoParamHolderNorm_le_rpow_mul_sup {S E : Type*} [PseudoMetricSpace S]
    [SeminormedAddCommGroup E] {γ β : ℝ≥0} (hγ : 0 < γ) (hγβ : γ < β)
    {A : S × S → E} (hA : MemTwoParamHolder β A) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s t : S, ‖A (s, t)‖ ≤ M) :
    let κ : ℝ := 1 - (γ : ℝ) / (β : ℝ)
    MemTwoParamHolder γ A ∧
      (nnTwoParamHolderNorm γ A : ℝ) ≤ (nnTwoParamHolderNorm β A : ℝ) ^ (1 - κ) * M ^ κ := by
  intro κ
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hγβ_real : (γ : ℝ) < (β : ℝ) := NNReal.coe_lt_coe.mpr hγβ
  have hβ_pos : 0 < (β : ℝ) := hγ_pos.trans hγβ_real
  have h1mκ : 1 - κ = (γ : ℝ) / (β : ℝ) := by dsimp [κ]; ring
  have h1mκ_pos : 0 < 1 - κ := by rw [h1mκ]; positivity
  have hκ_pos : 0 < κ := sub_pos.mpr ((div_lt_one hβ_pos).mpr hγβ_real)
  let C : ℝ≥0 := ⟨(nnTwoParamHolderNorm β A : ℝ) ^ (1 - κ) * M ^ κ,
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (Real.rpow_nonneg hM0 _)⟩
  have hC_holder : TwoParamHolderWith C γ A := twoParamHolderWith_iff.mpr fun s t ↦ by
    have h1 : ‖A (s, t)‖ ^ (1 - κ) ≤
        (nnTwoParamHolderNorm β A : ℝ) ^ (1 - κ) * dist s t ^ (γ : ℝ) :=
      (Real.rpow_le_rpow (norm_nonneg _) (hA.twoParamHolderWith_nnTwoParamHolderNorm s t)
        h1mκ_pos.le).trans_eq (by
          rw [Real.mul_rpow (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _),
            ← Real.rpow_mul dist_nonneg, h1mκ, mul_div_cancel₀ _ hβ_pos.ne'])
    have hsplit : ‖A (s, t)‖ = ‖A (s, t)‖ ^ (1 - κ) * ‖A (s, t)‖ ^ κ := by
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith), sub_add_cancel, Real.rpow_one]
    rw [hsplit]
    exact (mul_le_mul h1 (Real.rpow_le_rpow (norm_nonneg _) (hM s t) hκ_pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by
        change _ = ((nnTwoParamHolderNorm β A : ℝ) ^ (1 - κ) * M ^ κ) * dist s t ^ (γ : ℝ); ring)
  exact ⟨hC_holder.memTwoParamHolder, NNReal.coe_le_coe.mpr hC_holder.nnTwoParamHolderNorm_le⟩

private lemma two_point_holder_rpow_le {p q a₁ a₂ b₁ b₂ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    a₁ ^ p * b₁ ^ q + a₂ ^ p * b₂ ^ q ≤ (a₁ + a₂) ^ p * (b₁ + b₂) ^ q := by
  rcases eq_or_lt_of_le (add_nonneg ha₁ ha₂) with hA0 | hA_pos
  · simp [show a₁ = 0 by linarith, show a₂ = 0 by linarith, Real.zero_rpow hp.ne']
  · rcases eq_or_lt_of_le (add_nonneg hb₁ hb₂) with hB0 | hB_pos
    · simp [show b₁ = 0 by linarith, show b₂ = 0 by linarith, Real.zero_rpow hq.ne']
    · set A := a₁ + a₂; set B := b₁ + b₂
      have hw1 := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
        (div_nonneg ha₁ hA_pos.le) (div_nonneg hb₁ hB_pos.le) hpq
      have hw2 := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
        (div_nonneg ha₂ hA_pos.le) (div_nonneg hb₂ hB_pos.le) hpq
      rw [Real.div_rpow ha₁ hA_pos.le, Real.div_rpow hb₁ hB_pos.le, div_mul_div_comm] at hw1
      rw [Real.div_rpow ha₂ hA_pos.le, Real.div_rpow hb₂ hB_pos.le, div_mul_div_comm] at hw2
      refine (div_le_one (mul_pos (Real.rpow_pos_of_pos hA_pos p)
        (Real.rpow_pos_of_pos hB_pos q))).mp ?_
      rw [add_div]
      exact (add_le_add hw1 hw2).trans_eq (by
        rw [show (p * (a₁ / A) + q * (b₁ / B)) + (p * (a₂ / A) + q * (b₂ / B)) =
          p * ((a₁ + a₂) / A) + q * ((b₁ + b₂) / B) by ring,
          div_self hA_pos.ne', div_self hB_pos.ne']; linarith)

/-- Quantitative rough-path interpolation inequality: for $0 < \gamma < \beta$ and
$\kappa = 1 - \gamma / \beta$, $\|(A_1, A_2)\|_{\gamma, 2\gamma} \le
\|(A_1, A_2)\|_{\beta, 2\beta}^{1 - \kappa} (M_1 + M_2)^\kappa$. -/
theorem roughPathNorm_le_rpow_mul_sup {T : ℝ} {V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    {γ β : ℝ≥0} (hγ : 0 < γ) (hγβ : γ < β)
    {A₁ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → V}
    {A₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → W}
    (hA₁ : MemTwoParamHolder β A₁) (hA₂ : MemTwoParamHolder (2 * β) A₂)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ s t : Set.Icc (0 : ℝ) T, ‖A₁ (s, t)‖ ≤ M₁)
    (hM₂ : ∀ s t : Set.Icc (0 : ℝ) T, ‖A₂ (s, t)‖ ≤ M₂) :
    let κ : ℝ := 1 - (γ : ℝ) / (β : ℝ)
    roughPathNorm γ A₁ A₂ ≤ roughPathNorm β A₁ A₂ ^ (1 - κ) * (M₁ + M₂) ^ κ := by
  intro κ
  have hb₁ := (nnTwoParamHolderNorm_le_rpow_mul_sup hγ hγβ hA₁ hM₁0 hM₁).2
  have hb₂_raw := (nnTwoParamHolderNorm_le_rpow_mul_sup (mul_pos zero_lt_two hγ)
    (mul_lt_mul_of_pos_left hγβ zero_lt_two) hA₂ hM₂0 hM₂).2
  have hκ2 : 1 - ((2 * γ : ℝ≥0) : ℝ) / ((2 * β : ℝ≥0) : ℝ) = κ := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, mul_div_mul_left _ _ (two_ne_zero' ℝ), κ]
  have hb₂ : (nnTwoParamHolderNorm (2 * γ) A₂ : ℝ) ≤
      (nnTwoParamHolderNorm (2 * β) A₂ : ℝ) ^ (1 - κ) * M₂ ^ κ := by simpa only [hκ2] using hb₂_raw
  have hγ_pos : 0 < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hγβ_real : (γ : ℝ) < (β : ℝ) := NNReal.coe_lt_coe.mpr hγβ
  have h1mκ_pos : 0 < 1 - κ := by
    rw [show 1 - κ = (γ : ℝ) / (β : ℝ) by dsimp [κ]; ring]
    exact div_pos hγ_pos (hγ_pos.trans hγβ_real)
  have hκ_pos : 0 < κ := sub_pos.mpr ((div_lt_one (hγ_pos.trans hγβ_real)).mpr hγβ_real)
  rw [roughPathNorm_def, roughPathNorm_def]
  exact (add_le_add hb₁ hb₂).trans (two_point_holder_rpow_le h1mκ_pos hκ_pos (by ring)
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hM₁0 hM₂0)

end QuantitativeInterpolation

/-! ### 2. Rough-path interpolation theorems and errata disproofs -/

section InterpolationAndErrata

/-- Disproof of the literal geometric-closure claim in the source interpolation statement: for all
$T > 0$, $d \ge 1$, and $1/3 < \alpha < \beta \le 1/2$, $X_N = 0$ and
$\mathbb{X}_N(s, t) = (t - s) E_{0, 0}$ lie in $\mathscr{C}^\beta$ with uniformly bounded
$\beta$-seminorms and converge pointwise to $(0, \mathbb{X}) \in \mathscr{C}^\beta$, yet the lift
at exponent $\alpha$ is not in $\mathscr{C}_g^\alpha$. -/
theorem not_interpolation_closureSmoothRoughPath_of_holderRoughPath {T : ℝ} (hT : 0 < T)
    (d : ℕ) [NeZero d] {α β : ℝ≥0} (hα : 1 / 3 < (α : ℝ)) (hαβ : (α : ℝ) < (β : ℝ))
    (hβ : (β : ℝ) ≤ 1 / 2) :
    ∃ (X_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d))
      (𝕏_N : ℕ → Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
      (X : ℝ → EuclideanSpace ℝ (Fin d))
      (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
      (M₁ M₂ : ℝ) (hRP_α : IsRoughPathAbove d α T X 𝕏),
      (∀ N, IsRoughPathAbove d β T (X_N N) (𝕏_N N)) ∧
      (∀ N, (nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (X_N N)) : ℝ) ≤ M₁) ∧
      (∀ N, (nnTwoParamHolderNorm (2 * β) (𝕏_N N) : ℝ) ≤ M₂) ∧
      (∀ t : Set.Icc (0 : ℝ) T, Filter.Tendsto (fun N ↦ X_N N t) Filter.atTop (𝓝 (X t))) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        Filter.Tendsto (fun N ↦ 𝕏_N N (⟨0, ⟨le_rfl, hT.le⟩⟩, t)) Filter.atTop
          (𝓝 (𝕏 (⟨0, ⟨le_rfl, hT.le⟩⟩, t)))) ∧
      IsRoughPathAbove d β T X 𝕏 ∧
      hRP_α.toRoughPathPair ∉ closureSmoothRoughPathSet d α T := by
  classical
  let E₀₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.single (0 : Fin d) (0 : Fin d) (1 : ℝ)
  let X₀ : ℝ → EuclideanSpace ℝ (Fin d) := 0
  let 𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ :=
    fun st ↦ ((st.2 : ℝ) - (st.1 : ℝ)) • E₀₀
  have hlip : TwoParamHolderWith ‖E₀₀‖₊ 1 𝕏 := twoParamHolderWith_iff.mpr fun s t ↦ by
    rw [NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
  have h𝕏_2β : MemTwoParamHolder (2 * β) 𝕏 := (twoParamHolderWith_of_le_Icc hT.le
    (NNReal.coe_le_coe.mp (by push_cast; linarith) : 2 * β ≤ 1) hlip).memTwoParamHolder
  have h𝕏_sup : ∀ s t : Set.Icc (0 : ℝ) T, ‖𝕏 (s, t)‖ ≤ T * ‖E₀₀‖ := fun s t ↦ by
    have hd := dist_le_on_Icc s t
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hd
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg E₀₀)
  have h𝕏_2α : MemTwoParamHolder (2 * α) 𝕏 :=
    (nnTwoParamHolderNorm_le_rpow_mul_sup (NNReal.coe_pos.mp (by push_cast; linarith))
      (NNReal.coe_lt_coe.mp (by push_cast; linarith)) h𝕏_2β
      (mul_nonneg hT.le (norm_nonneg E₀₀)) h𝕏_sup).1
  have hchen : ∀ s u t : Set.Icc (0 : ℝ) T,
      𝕏 (s, t) - 𝕏 (s, u) - 𝕏 (u, t) =
        euclidOuterProdCLM d (X₀ u - X₀ s) (X₀ t - X₀ u) := fun s u t ↦ by
    have hscalar : ((t : ℝ) - (s : ℝ)) - ((u : ℝ) - (s : ℝ)) - ((t : ℝ) - (u : ℝ)) = 0 := by ring
    dsimp only [𝕏, X₀]; rw [← sub_smul, ← sub_smul, hscalar, zero_smul]; simp
  have hX₀_dom : (Set.Icc (0 : ℝ) T).domRestrict X₀ = 0 := rfl
  have hRP_β : IsRoughPathAbove d β T X₀ 𝕏 := ⟨hX₀_dom ▸ memHolder_zero, hchen, h𝕏_2β⟩
  have hRP_α : IsRoughPathAbove d α T X₀ 𝕏 := ⟨hX₀_dom ▸ memHolder_zero, hchen, h𝕏_2α⟩
  refine ⟨fun _ ↦ X₀, fun _ ↦ 𝕏, X₀, 𝕏, 0, (nnTwoParamHolderNorm (2 * β) 𝕏 : ℝ), hRP_α,
    fun _ ↦ hRP_β, fun _ ↦ by rw [hX₀_dom, nnHolderNorm_zero, NNReal.coe_zero], fun _ ↦ le_rfl,
    fun _ ↦ tendsto_const_nhds, fun _ ↦ tendsto_const_nhds, hRP_β, fun hmem ↦ ?_⟩
  have hgeom := mem_geometricHolderRoughPathSet_iff.mp
    (closureSmoothRoughPathSet_subset_geometricHolderRoughPathSet d α T hmem)
  let s₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let t₀ : Set.Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  have hshuf : 𝕏 (s₀, t₀) + euclidTransposeCLM d (𝕏 (s₀, t₀)) =
      euclidOuterProdCLM d (X₀ t₀ - X₀ s₀) (X₀ t₀ - X₀ s₀) :=
    isGeometricStepTwo_iff.mp (hgeom.2 s₀ t₀)
  have h00 := congrFun (congrFun hshuf 0) 0
  have hE₀₀ : E₀₀ 0 0 = 1 := Matrix.single_apply_same 0 0 1
  simp only [X₀, Pi.zero_apply, sub_self, map_zero, Matrix.zero_apply, euclidTransposeCLM_apply,
    𝕏, s₀, t₀, sub_zero, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, hE₀₀,
    smul_eq_mul, mul_one] at h00
  linarith

/-- Disproof of the source interpolation statement without Chen's relation on the limit
$(X, \mathbb{X})$: even for smooth rough paths $(X_N, \mathbb{X}_N) = (0, 0) \in
\mathring{\mathscr{C}}_g^\beta$, pointwise convergence at basepoint $0$ leaves $\mathbb{X}(s, t)$
unconstrained for $s > 0$, violating `IsRoughPathAbove` at both $\beta$ and $\alpha$. -/
theorem not_interpolation_holderRoughPath_without_chen_limit {T : ℝ} (hT : 0 < T)
    (d : ℕ) [NeZero d] {α β : ℝ≥0} (hα : 1 / 3 < (α : ℝ)) (hαβ : (α : ℝ) < (β : ℝ))
    (hβ : (β : ℝ) ≤ 1 / 2) :
    ∃ (X_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d))
      (𝕏_N : ℕ → Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
      (X : ℝ → EuclideanSpace ℝ (Fin d))
      (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
      (M₁ M₂ : ℝ) (hRP : ∀ N, IsRoughPathAbove d β T (X_N N) (𝕏_N N)),
      (∀ N, (hRP N).toRoughPathPair ∈ smoothRoughPathSet d β T) ∧
      (∀ N, (nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (X_N N)) : ℝ) ≤ M₁) ∧
      (∀ N, (nnTwoParamHolderNorm (2 * β) (𝕏_N N) : ℝ) ≤ M₂) ∧
      (∀ t : Set.Icc (0 : ℝ) T, Filter.Tendsto (fun N ↦ X_N N t) Filter.atTop (𝓝 (X t))) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        Filter.Tendsto (fun N ↦ 𝕏_N N (⟨0, ⟨le_rfl, hT.le⟩⟩, t)) Filter.atTop
          (𝓝 (𝕏 (⟨0, ⟨le_rfl, hT.le⟩⟩, t)))) ∧
      ¬ IsRoughPathAbove d β T X 𝕏 ∧ ¬ IsRoughPathAbove d α T X 𝕏 := by
  classical
  let E₀₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.single (0 : Fin d) (0 : Fin d) (1 : ℝ)
  let X₀ : ℝ → EuclideanSpace ℝ (Fin d) := 0
  let 𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ :=
    fun st ↦ if (st.1 : ℝ) = 0 then 0 else E₀₀
  have hX₀_dom : (Set.Icc (0 : ℝ) T).domRestrict X₀ = 0 := rfl
  have hRP₀ : IsRoughPathAbove d β T X₀ 0 :=
    ⟨hX₀_dom ▸ memHolder_zero, fun _ _ _ ↦ by simp [X₀], memTwoParamHolder_zero (2 * β)⟩
  have hsmooth₀ : hRP₀.toRoughPathPair ∈ smoothRoughPathSet d β T :=
    ⟨0, contDiff_const, fun _ _ ↦ by simp [X₀], fun _ _ ↦ by ext i j; simp⟩
  have hnot_holder : ∀ {γ : ℝ≥0}, 0 < (γ : ℝ) → ¬ MemTwoParamHolder γ 𝕏 := by
    rintro γ hγ ⟨C, hC⟩
    let t₀ : Set.Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
    have hdiag := hC t₀ t₀
    rw [dist_self, Real.zero_rpow hγ.ne', mul_zero] at hdiag
    have h𝕏_eq : 𝕏 (t₀, t₀) = E₀₀ := by simp [𝕏, t₀, hT.ne']
    rw [h𝕏_eq, norm_le_zero_iff] at hdiag
    have h00 := congrFun (congrFun hdiag 0) 0
    simp [E₀₀] at h00
  have h2β_pos : 0 < ((2 * β : ℝ≥0) : ℝ) := by push_cast; linarith
  have h2α_pos : 0 < ((2 * α : ℝ≥0) : ℝ) := by push_cast; linarith
  have hM₁_nonneg : 0 ≤ 1 - (β : ℝ) := by linarith
  refine ⟨fun _ ↦ X₀, fun _ ↦ 0, X₀, 𝕏, 1 - (β : ℝ), 0, fun _ ↦ hRP₀, fun _ ↦ hsmooth₀,
    fun _ ↦ by rw [hX₀_dom, nnHolderNorm_zero, NNReal.coe_zero]; exact hM₁_nonneg,
    fun _ ↦ by simp, fun _ ↦ tendsto_const_nhds, fun _ ↦ by simp [𝕏],
    fun h ↦ hnot_holder h2β_pos h.2.2, fun h ↦ hnot_holder h2α_pos h.2.2⟩

private lemma eventually_uniform_norm_le_of_tendsto_zero_of_holder {K E : Type*}
    [PseudoMetricSpace K] [CompactSpace K] [SeminormedAddCommGroup E]
    {u : ℕ → K → E} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hpt : ∀ x : K, Filter.Tendsto (fun N ↦ u N x) Filter.atTop (𝓝 0))
    (hholder : ∀ N (x y : K), ‖u N x - u N y‖ ≤ C * dist x y ^ γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop, ∀ x : K, ‖u N x‖ ≤ ε := by
  let δ : ℝ := (ε / (3 * (C + 1))) ^ (γ⁻¹)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun y : K ↦ Metric.ball y δ)
    (fun y _ ↦ Metric.ball_mem_nhds y hδ)
  have hev : ∀ᶠ N in Filter.atTop, ∀ y ∈ s, ‖u N y‖ < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro y _
    have hnorm0 : Filter.Tendsto (fun N ↦ ‖u N y‖) Filter.atTop (𝓝 0) := by
      simpa using (hpt y).norm
    exact hnorm0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with N hN x
  obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  rw [Metric.mem_ball] at hxy
  have hC1 : C + 1 ≠ 0 := by positivity
  have hstep : C * dist x y ^ γ ≤ ε / 3 := by
    calc
      C * dist x y ^ γ ≤ (C + 1) * δ ^ γ :=
        mul_le_mul (by linarith) (Real.rpow_le_rpow dist_nonneg hxy.le hγ.le)
          (Real.rpow_nonneg dist_nonneg _) (by positivity)
      _ = (C + 1) * (ε / (3 * (C + 1))) := by
        dsimp [δ]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one]
      _ = ε / 3 := by field_simp [hC1]
  calc
    ‖u N x‖ = ‖(u N x - u N y) + u N y‖ := by congr 1; abel
    _ ≤ ‖u N x - u N y‖ + ‖u N y‖ := norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add ((hholder N x y).trans hstep) (hN y hys).le
    _ ≤ ε := by linarith

/-- Sharp repaired rough-path interpolation theorem on $\mathscr{C}^\beta$: if
$(X_N, \mathbb{X}_N)$ are $\beta$-Hölder rough paths on $[0, T]$ with uniformly bounded
$\beta$- and $2\beta$-seminorms, $X_N(t) \to X(t)$ and $\mathbb{X}_N(0, t) \to \mathbb{X}(0, t)$
pointwise on $[0, T]$, and $(X, \mathbb{X})$ satisfies Chen's relation, then $(X, \mathbb{X})$ is
a $\beta$-Hölder rough path and $(X_N, \mathbb{X}_N) \to (X, \mathbb{X})$ in
$\|\cdot\|_{\alpha, 2\alpha}$ for every $0 < \alpha < \beta$. -/
theorem interpolation_holderRoughPath {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {α β : ℝ≥0} (hα : 0 < (α : ℝ)) (hαβ : (α : ℝ) < (β : ℝ)) {M₁ M₂ : ℝ}
    {X_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d)}
    {𝕏_N : ℕ → Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin d)}
    {𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ}
    (hRP : ∀ N, IsRoughPathAbove d β T (X_N N) (𝕏_N N))
    (hM₁ : ∀ N, (nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (X_N N)) : ℝ) ≤ M₁)
    (hM₂ : ∀ N, (nnTwoParamHolderNorm (2 * β) (𝕏_N N) : ℝ) ≤ M₂)
    (hlim₁ : ∀ t : Set.Icc (0 : ℝ) T, Filter.Tendsto (fun N ↦ X_N N t) Filter.atTop (𝓝 (X t)))
    (hlim₂ : ∀ t : Set.Icc (0 : ℝ) T,
      Filter.Tendsto (fun N ↦ 𝕏_N N (⟨0, ⟨le_rfl, hT⟩⟩, t)) Filter.atTop
        (𝓝 (𝕏 (⟨0, ⟨le_rfl, hT⟩⟩, t))))
    (hchen : ∀ s u t : Set.Icc (0 : ℝ) T,
      𝕏 (s, t) - 𝕏 (s, u) - 𝕏 (u, t) = euclidOuterProdCLM d (X u - X s) (X t - X u)) :
    IsRoughPathAbove d β T X 𝕏 ∧
      Filter.Tendsto (fun N ↦ roughPathNorm α
        (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
          (X_N N st.2 - X_N N st.1) - (X st.2 - X st.1))
        (𝕏_N N - 𝕏)) Filter.atTop (𝓝 0) := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT⟩⟩
  have hM₁0 : 0 ≤ M₁ := (NNReal.coe_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (NNReal.coe_nonneg _).trans (hM₂ 0)
  let M₁_nn : ℝ≥0 := ⟨M₁, hM₁0⟩
  let M₂_nn : ℝ≥0 := ⟨M₂, hM₂0⟩
  have hβ_pos : 0 < (β : ℝ) := hα.trans hαβ
  have hXN_holder : ∀ N (s t : Set.Icc (0 : ℝ) T),
      ‖X_N N t - X_N N s‖ ≤ M₁ * dist s t ^ (β : ℝ) := fun N s t ↦
    ((holderWith_restrict_iff_twoParamHolderWith.mp (hRP N).1.holderWith) s t).trans
      (mul_le_mul_of_nonneg_right (hM₁ N) (Real.rpow_nonneg dist_nonneg _))
  have h𝕏N_holder : ∀ N (s t : Set.Icc (0 : ℝ) T),
      ‖𝕏_N N (s, t)‖ ≤ M₂ * dist s t ^ ((2 * β : ℝ≥0) : ℝ) := fun N s t ↦
    ((hRP N).2.2.twoParamHolderWith_nnTwoParamHolderNorm s t).trans
      (mul_le_mul_of_nonneg_right (hM₂ N) (Real.rpow_nonneg dist_nonneg _))
  have h𝕏_pt : ∀ s t : Set.Icc (0 : ℝ) T,
      Filter.Tendsto (fun N ↦ 𝕏_N N (s, t)) Filter.atTop (𝓝 (𝕏 (s, t))) := fun s t ↦ by
    have h_eq : 𝕏 (s, t) = 𝕏 (t₀, t) - 𝕏 (t₀, s) -
        euclidOuterProdCLM d (X s - X t₀) (X t - X s) :=
      eq_sub_of_add_eq (by rw [← hchen t₀ s t]; abel)
    have hN_eq : ∀ N, 𝕏_N N (s, t) = 𝕏_N N (t₀, t) - 𝕏_N N (t₀, s) -
        euclidOuterProdCLM d (X_N N s - X_N N t₀) (X_N N t - X_N N s) := fun N ↦
      eq_sub_of_add_eq (by rw [← (hRP N).2.1 t₀ s t]; abel)
    simp_rw [hN_eq, h_eq]
    exact ((hlim₂ t).sub (hlim₂ s)).sub
      (((euclidOuterProdCLM d).isBoundedBilinearMap.continuous.tendsto _).comp
        (((hlim₁ s).sub (hlim₁ t₀)).prodMk_nhds ((hlim₁ t).sub (hlim₁ s))))
  have hX_holder : TwoParamHolderWith M₁_nn β
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ X st.2 - X st.1) :=
    twoParamHolderWith_iff.mpr fun s t ↦ le_of_tendsto ((hlim₁ t).sub (hlim₁ s)).norm
      (Filter.Eventually.of_forall fun N ↦ hXN_holder N s t)
  have h𝕏_holder : TwoParamHolderWith M₂_nn (2 * β) 𝕏 :=
    twoParamHolderWith_iff.mpr fun s t ↦ le_of_tendsto (h𝕏_pt s t).norm
      (Filter.Eventually.of_forall fun N ↦ h𝕏N_holder N s t)
  refine ⟨⟨(holderWith_restrict_iff_twoParamHolderWith.mpr hX_holder).memHolder,
    hchen, h𝕏_holder.memTwoParamHolder⟩, ?_⟩
  let ΔX : ℕ → Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
    fun N st ↦ (X_N N st.2 - X_N N st.1) - (X st.2 - X st.1)
  have hΔ𝕏_β : ∀ N, TwoParamHolderWith (2 * M₂_nn) (2 * β) (𝕏_N N - 𝕏) := fun N ↦ by
    rw [two_mul]; exact (twoParamHolderWith_iff.mpr fun s t ↦ h𝕏N_holder N s t).sub h𝕏_holder
  have hg_unif : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ N in Filter.atTop,
      ∀ t : Set.Icc (0 : ℝ) T, ‖X_N N t - X t‖ ≤ δ := fun {δ} hδ ↦
    eventually_uniform_norm_le_of_tendsto_zero_of_holder (C := 2 * M₁) (by positivity) hβ_pos
      (fun t ↦ by have h := (hlim₁ t).sub_const (X t); rwa [sub_self] at h) (fun N t s ↦ by
        refine (show ‖(X_N N t - X t) - (X_N N s - X s)‖ =
          ‖(X_N N t - X_N N s) - (X t - X s)‖ by congr 1; abel) ▸ (norm_sub_le _ _).trans ?_
        exact (add_le_add (hXN_holder N s t) (hX_holder s t)).trans_eq
          (by change M₁ * _ + M₁ * _ = _; rw [dist_comm s t]; ring)) hδ
  have h2β_to_β : ∀ s t : Set.Icc (0 : ℝ) T,
      dist s t ^ ((2 * β : ℝ≥0) : ℝ) ≤ T ^ (β : ℝ) * dist s t ^ (β : ℝ) := fun s t ↦ by
    by_cases hd : dist s t = 0
    · rw [hd, Real.zero_rpow (by push_cast; linarith), Real.zero_rpow hβ_pos.ne', mul_zero]
    · rw [show ((2 * β : ℝ≥0) : ℝ) = (β : ℝ) + (β : ℝ) by push_cast; ring,
        Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hd))]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow dist_nonneg (dist_le_on_Icc s t) hβ_pos.le)
        (Real.rpow_nonneg dist_nonneg _)
  let C_pin : ℝ := M₂ * T ^ (β : ℝ) + M₁ ^ 2 * T ^ (β : ℝ)
  have hpin_holder_N : ∀ N (s t : Set.Icc (0 : ℝ) T),
      ‖𝕏_N N (t₀, t) - 𝕏_N N (t₀, s)‖ ≤ C_pin * dist t s ^ (β : ℝ) := fun N s t ↦ by
    have hc : 𝕏_N N (t₀, t) - 𝕏_N N (t₀, s) =
        𝕏_N N (s, t) + euclidOuterProdCLM d (X_N N s - X_N N t₀) (X_N N t - X_N N s) :=
      eq_add_of_sub_eq (by rw [← (hRP N).2.1 t₀ s t]; abel)
    rw [hc, dist_comm t s]
    have hb1 : ‖𝕏_N N (s, t)‖ ≤ M₂ * T ^ (β : ℝ) * dist s t ^ (β : ℝ) :=
      (h𝕏N_holder N s t).trans ((mul_le_mul_of_nonneg_left (h2β_to_β s t) hM₂0).trans_eq (by ring))
    have hb_s := (hXN_holder N t₀ s).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_le_on_Icc t₀ s) hβ_pos.le) hM₁0)
    have hb2 : ‖euclidOuterProdCLM d (X_N N s - X_N N t₀) (X_N N t - X_N N s)‖ ≤
        M₁ ^ 2 * T ^ (β : ℝ) * dist s t ^ (β : ℝ) := (norm_euclidOuterProdCLM_apply_le d _ _).trans
      ((mul_le_mul hb_s (hXN_holder N s t) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by dsimp [C_pin]; ring))
  have hpin_holder_lim : ∀ s t : Set.Icc (0 : ℝ) T,
      ‖𝕏 (t₀, t) - 𝕏 (t₀, s)‖ ≤ C_pin * dist t s ^ (β : ℝ) := fun s t ↦
    le_of_tendsto ((hlim₂ t).sub (hlim₂ s)).norm
      (Filter.Eventually.of_forall fun N ↦ hpin_holder_N N s t)
  have hh_unif : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ N in Filter.atTop,
      ∀ t : Set.Icc (0 : ℝ) T, ‖𝕏_N N (t₀, t) - 𝕏 (t₀, t)‖ ≤ δ := fun {δ} hδ ↦
    eventually_uniform_norm_le_of_tendsto_zero_of_holder (C := 2 * C_pin)
      (by dsimp [C_pin]; positivity) hβ_pos
      (fun t ↦ Metric.tendsto_nhds.mpr fun η hη ↦ by
        filter_upwards [(Metric.tendsto_nhds.mp (hlim₂ t)) η hη] with N hN
        simpa [dist_eq_norm, t₀] using hN)
      (fun N t s ↦ by
        refine (show ‖(𝕏_N N (t₀, t) - 𝕏 (t₀, t)) - (𝕏_N N (t₀, s) - 𝕏 (t₀, s))‖ =
          ‖(𝕏_N N (t₀, t) - 𝕏_N N (t₀, s)) - (𝕏 (t₀, t) - 𝕏 (t₀, s))‖ by congr 1; abel) ▸
            (norm_sub_le _ _).trans ?_
        exact (add_le_add (hpin_holder_N N s t) (hpin_holder_lim s t)).trans_eq (by ring)) hδ
  have hΔ_sup : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ N in Filter.atTop,
      (∀ s t : Set.Icc (0 : ℝ) T, ‖ΔX N (s, t)‖ ≤ δ) ∧
        (∀ s t : Set.Icc (0 : ℝ) T, ‖(𝕏_N N - 𝕏) (s, t)‖ ≤ δ) := by
    intro δ hδ
    let R : ℝ := M₁ * T ^ (β : ℝ) + 1
    have hR : 0 < R := by positivity
    let η : ℝ := min (δ / 2) (δ / (8 * R))
    filter_upwards [hg_unif (lt_min (half_pos hδ) (by positivity) : 0 < η),
      hh_unif (by positivity : 0 < δ / 4)] with N hgN hhN
    have hΔ1 : ∀ u v : Set.Icc (0 : ℝ) T, ‖ΔX N (u, v)‖ ≤ 2 * η := fun u v ↦ by
      refine (show ‖ΔX N (u, v)‖ = ‖(X_N N v - X v) - (X_N N u - X u)‖ by
        dsimp [ΔX]; congr 1; abel) ▸ (norm_sub_le _ _).trans ?_
      exact (add_le_add (hgN v) (hgN u)).trans_eq (two_mul η).symm
    refine ⟨fun s t ↦ (hΔ1 s t).trans (by linarith [min_le_left (δ / 2) (δ / (8 * R))]),
      fun s t ↦ ?_⟩
    have hdiff : (𝕏_N N - 𝕏) (s, t) =
        (𝕏_N N (t₀, t) - 𝕏 (t₀, t)) - (𝕏_N N (t₀, s) - 𝕏 (t₀, s)) -
          (euclidOuterProdCLM d (X_N N s - X_N N t₀) (ΔX N (s, t)) +
            euclidOuterProdCLM d (ΔX N (t₀, s)) (X t - X s)) := by
      have hbilin : euclidOuterProdCLM d (X_N N s - X_N N t₀) (X_N N t - X_N N s) -
          euclidOuterProdCLM d (X s - X t₀) (X t - X s) =
          euclidOuterProdCLM d (X_N N s - X_N N t₀) (ΔX N (s, t)) +
            euclidOuterProdCLM d (ΔX N (t₀, s)) (X t - X s) := by
        dsimp [ΔX]; simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
      have h1 : 𝕏_N N (s, t) = 𝕏_N N (t₀, t) - 𝕏_N N (t₀, s) -
          euclidOuterProdCLM d (X_N N s - X_N N t₀) (X_N N t - X_N N s) :=
        eq_sub_of_add_eq (by rw [← (hRP N).2.1 t₀ s t]; abel)
      have h2 : 𝕏 (s, t) = 𝕏 (t₀, t) - 𝕏 (t₀, s) -
          euclidOuterProdCLM d (X s - X t₀) (X t - X s) :=
        eq_sub_of_add_eq (by rw [← hchen t₀ s t]; abel)
      rw [Pi.sub_apply, h1, h2, ← hbilin]; abel
    have hb_XNs : ‖X_N N s - X_N N t₀‖ ≤ R := (hXN_holder N t₀ s).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (dist_le_on_Icc t₀ s) hβ_pos.le)
        hM₁0).trans (by dsimp [R]; linarith))
    have hb_Xts : ‖X t - X s‖ ≤ R := (hX_holder s t).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (dist_le_on_Icc s t) hβ_pos.le)
        hM₁0).trans (by dsimp [R]; linarith))
    have hprod_sum : ‖euclidOuterProdCLM d (X_N N s - X_N N t₀) (ΔX N (s, t))‖ +
        ‖euclidOuterProdCLM d (ΔX N (t₀, s)) (X t - X s)‖ ≤ δ / 2 :=
      (add_le_add ((norm_euclidOuterProdCLM_apply_le d _ _).trans
        (mul_le_mul hb_XNs (hΔ1 s t) (norm_nonneg _) hR.le))
        ((norm_euclidOuterProdCLM_apply_le d _ _).trans
          (mul_le_mul (hΔ1 t₀ s) hb_Xts (norm_nonneg _) (by positivity)))).trans
        (by calc R * (2 * η) + (2 * η) * R = 4 * R * η := by ring
            _ ≤ 4 * R * (δ / (8 * R)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = δ / 2 := by field_simp [hR.ne']; ring)
    rw [hdiff]
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hhN t) (hhN s))) ((norm_add_le _ _).trans hprod_sum)).trans_eq (by ring))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let κ : ℝ := 1 - (α : ℝ) / (β : ℝ)
  have hκ_pos : 0 < κ := sub_pos.mpr ((div_lt_one hβ_pos).mpr hαβ)
  have h1mκ_pos : 0 < 1 - κ := by
    rw [show 1 - κ = (α : ℝ) / (β : ℝ) by dsimp [κ]; ring]; positivity
  let B : ℝ := (2 * M₁ + 2 * M₂) ^ (1 - κ) + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := ((ε / (2 * B)) ^ (κ⁻¹)) / 2
  have hδ : 0 < δ := half_pos (Real.rpow_pos_of_pos (by positivity) _)
  filter_upwards [hΔ_sup hδ] with N ⟨hsup1, hsup2⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (roughPathNorm_nonneg _ _ _)]
  have hΔX_2M₁ : TwoParamHolderWith (2 * M₁_nn) β (ΔX N) := by
    rw [two_mul]; exact (twoParamHolderWith_iff.mpr fun s t ↦ hXN_holder N s t).sub hX_holder
  have hRP_β_le : roughPathNorm β (ΔX N) (𝕏_N N - 𝕏) ≤ 2 * M₁ + 2 * M₂ := by
    rw [roughPathNorm_def]
    exact add_le_add (by exact_mod_cast hΔX_2M₁.nnTwoParamHolderNorm_le)
      (by exact_mod_cast (hΔ𝕏_β N).nnTwoParamHolderNorm_le)
  calc
    roughPathNorm α (ΔX N) (𝕏_N N - 𝕏)
        ≤ roughPathNorm β (ΔX N) (𝕏_N N - 𝕏) ^ (1 - κ) * (δ + δ) ^ κ :=
      roughPathNorm_le_rpow_mul_sup (NNReal.coe_pos.mp hα) (NNReal.coe_lt_coe.mp hαβ)
        hΔX_2M₁.memTwoParamHolder (hΔ𝕏_β N).memTwoParamHolder hδ.le hδ.le hsup1 hsup2
    _ ≤ B * (2 * δ) ^ κ := mul_le_mul
        ((Real.rpow_le_rpow (roughPathNorm_nonneg _ _ _) hRP_β_le h1mκ_pos.le).trans
          (by dsimp [B]; linarith))
        (by rw [two_mul]) (Real.rpow_nonneg (by positivity) _) hB.le
    _ = B * (ε / (2 * B)) := by
      dsimp [δ]; rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hκ_pos.ne', Real.rpow_one]
    _ = ε / 2 := by field_simp [hB.ne']
    _ < ε := half_lt_self hε

/-- Sharp repaired geometric rough-path interpolation theorem on $\mathscr{C}_g^\beta$: if in
addition each $(X_N, \mathbb{X}_N)$ belongs to $\mathscr{C}_g^\beta$, then $(X, \mathbb{X})$
belongs to $\mathscr{C}_g^\alpha$ for every $0 < \alpha < \beta$ and $(X_N, \mathbb{X}_N) \to
(X, \mathbb{X})$ in $\mathscr{C}_g^\alpha$. -/
theorem interpolation_closureSmoothRoughPath {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {α β : ℝ≥0} (hα : 0 < (α : ℝ)) (hαβ : (α : ℝ) < (β : ℝ)) {M₁ M₂ : ℝ}
    {X_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d)}
    {𝕏_N : ℕ → Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin d)}
    {𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ}
    (hRP : ∀ N, IsRoughPathAbove d β T (X_N N) (𝕏_N N))
    (hgeom : ∀ N, (hRP N).toRoughPathPair ∈ closureSmoothRoughPathSet d β T)
    (hM₁ : ∀ N, (nnHolderNorm β ((Set.Icc (0 : ℝ) T).domRestrict (X_N N)) : ℝ) ≤ M₁)
    (hM₂ : ∀ N, (nnTwoParamHolderNorm (2 * β) (𝕏_N N) : ℝ) ≤ M₂)
    (hlim₁ : ∀ t : Set.Icc (0 : ℝ) T, Filter.Tendsto (fun N ↦ X_N N t) Filter.atTop (𝓝 (X t)))
    (hlim₂ : ∀ t : Set.Icc (0 : ℝ) T,
      Filter.Tendsto (fun N ↦ 𝕏_N N (⟨0, ⟨le_rfl, hT⟩⟩, t)) Filter.atTop
        (𝓝 (𝕏 (⟨0, ⟨le_rfl, hT⟩⟩, t))))
    (hchen : ∀ s u t : Set.Icc (0 : ℝ) T,
      𝕏 (s, t) - 𝕏 (s, u) - 𝕏 (u, t) = euclidOuterProdCLM d (X u - X s) (X t - X u)) :
    ∃ (hRP_α : IsRoughPathAbove d α T X 𝕏)
      (hmem : hRP_α.toRoughPathPair ∈ closureSmoothRoughPathSet d α T),
      IsRoughPathAbove d β T X 𝕏 ∧
      Filter.Tendsto
        (fun N ↦ recastRoughPathCLM d hT (NNReal.coe_le_coe.mp hαβ.le) (hRP N).toRoughPathPair)
        Filter.atTop (𝓝 hRP_α.toRoughPathPair) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ (⟨recastRoughPathCLM d hT (NNReal.coe_le_coe.mp hαβ.le)
            (hRP N).toRoughPathPair,
          recastRoughPathCLM_mem_closureSmoothRoughPathSet d hT (NNReal.coe_le_coe.mp hαβ.le)
            (hgeom N)⟩ : ↥(closureSmoothRoughPathSet d α T)))
        Filter.atTop (𝓝 ⟨hRP_α.toRoughPathPair, hmem⟩) := by
  have ⟨hRP_β, hconv_norm⟩ :=
    interpolation_holderRoughPath hT hα hαβ hRP hM₁ hM₂ hlim₁ hlim₂ hchen
  have hαβ_nn : α ≤ β := NNReal.coe_le_coe.mp hαβ.le
  have hX_α : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X) :=
    memHolder_restrict_iff_memTwoParamHolder.mpr (twoParamHolderWith_of_le_Icc hT hαβ_nn
      (memHolder_restrict_iff_memTwoParamHolder.mp hRP_β.1).twoParamHolderWith_nnTwoParamHolderNorm
      |>.memTwoParamHolder)
  have h𝕏_2α : MemTwoParamHolder (2 * α) 𝕏 :=
    (twoParamHolderWith_of_le_Icc hT (mul_le_mul_of_nonneg_left hαβ_nn zero_le_two)
      hRP_β.2.2.twoParamHolderWith_nnTwoParamHolderNorm).memTwoParamHolder
  have hRP_α : IsRoughPathAbove d α T X 𝕏 := ⟨hX_α, hchen, h𝕏_2α⟩
  have hconv : Filter.Tendsto
      (fun N ↦ recastRoughPathCLM d hT hαβ_nn (hRP N).toRoughPathPair)
      Filter.atTop (𝓝 hRP_α.toRoughPathPair) := by
    rw [tendsto_iff_tendsto_roughPathNorm_sub]
    convert hconv_norm using 2; rfl
  have hmem : hRP_α.toRoughPathPair ∈ closureSmoothRoughPathSet d α T :=
    mem_closureSmoothRoughPathSet_iff.mpr (isClosed_closure.mem_of_tendsto hconv
      (Filter.Eventually.of_forall fun N ↦ mem_closureSmoothRoughPathSet_iff.mp
        (recastRoughPathCLM_mem_closureSmoothRoughPathSet d hT hαβ_nn (hgeom N))))
  exact ⟨hRP_α, hmem, hRP_β, hconv, tendsto_subtype_rng.mpr hconv⟩

end InterpolationAndErrata

end Papers.arxiv_2304_11646
