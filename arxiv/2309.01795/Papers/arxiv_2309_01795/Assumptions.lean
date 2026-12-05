module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Zhang, Jiang Hu, Mikael Johansson,
   "Composite federated learning with heterogeneous data", arXiv:2309.01795 (v1),
   https://arxiv.org/abs/2309.01795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Papers.arxiv_2309_01795.Algorithm

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Analytical and Stochastic Assumptions for Composite Federated Learning

Assumptions 3.1, 3.2, 3.3, and
3.4, together with average strong convexity and smoothness, proximal subgradient
displacement bounds, progressive measurability of Algorithm 1 iterates, and the multi-worker
mini-batch variance reduction bound from
Jiaojiao Zhang, Jiang Hu, and Mikael Johansson,
*Composite federated learning with heterogeneous data*, `arXiv:2309.01795v1`.

## Main declarations

* `Papers.arxiv_2309_01795.LocalSmoothStrongConvex`: Assumption 3.1,
  requiring each local loss $f_i$ to be $\mu$-strongly convex and $L$-smooth ($\mu, L > 0$), with
  inherited properties for `avgObj f` and `avgGrad grad`.
* `Papers.arxiv_2309_01795.BoundedSubgradRegularizer`,
  `Papers.arxiv_2309_01795.IndicatorConvexRegularizer`: the two regularizer regimes in
  Assumption 3.2, yielding proximal step displacement bounds
  `norm_proximalOp_sub_le` and indicator projection nonexpansiveness
  `norm_proximalOp_sub_proximalOp_le_of_indicator`.
* `Papers.arxiv_2309_01795.FilteredStochasticGradients`,
  `Papers.arxiv_2309_01795.stochGradAt`: Assumption 3.3, modeling adapted
  mini-batch stochastic gradients over a filtration $\mathcal{F}_t^r$ on a probability space
  $(\Omega, \mathbb{P})$, progressive measurability of all iterates, and the multi-worker variance
  bound `integral_norm_sum_noise_sq_le`.
* `Papers.arxiv_2309_01795.InteriorOptimalGradZero`: Assumption 3.4,
  $\nabla f(x^\star) = 0$ in the constrained indicator case.

## Source correspondence

* Section 3: `LocalSmoothStrongConvex`, `avgObj_strongConvexOn`,
  `avgObj_hasLipschitzGrad`, `mu_le_L`.
* Section 3: `BoundedSubgradRegularizer`, `IndicatorConvexRegularizer`,
  `norm_proximalOp_sub_le`, `norm_avgGrad_le_of_isMin`,
  `norm_proximalOp_sub_proximalOp_le_of_indicator`.
* Section 3, Appendix: `stochGradAt`,
  `FilteredStochasticGradients`, `stronglyMeasurable_iterates`, `memLp_iterates`,
  `integral_norm_sum_noise_sq_le`, `integral_norm_avg_noise_sq_le`.
* Section 3: `InteriorOptimalGradZero`.

## Formalization Notes

See `README.md#formalization-notes` regarding the second branch of Assumption 3.2 and the
constant $B_g$ in Theorem 3.7.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2309_01795

section SmoothStrongAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- **Assumption 3.1**: each local loss $f_i : H \to \mathbb{R}$ is
$\mu$-strongly convex on `Set.univ` and $L$-smooth with gradient field $\nabla f_i$, where
$\mu > 0$ and $L > 0$. -/
def LocalSmoothStrongConvex (μ L : ℝ) (f : Fin n → H → ℝ) (grad : Fin n → H → H) : Prop :=
  0 < μ ∧ 0 < L ∧
    ∀ i : Fin n, StrongConvexOn univ μ (f i) ∧ TauCeti.HasLipschitzGrad L (f i) (grad i)

/-- Defining formula for `LocalSmoothStrongConvex`. -/
theorem localSmoothStrongConvex_def (μ L : ℝ) (f : Fin n → H → ℝ) (grad : Fin n → H → H) :
    LocalSmoothStrongConvex μ L f grad =
      (0 < μ ∧ 0 < L ∧
        ∀ i : Fin n, StrongConvexOn univ μ (f i) ∧ TauCeti.HasLipschitzGrad L (f i) (grad i)) :=
  rfl

/-- Logical equivalence characterizing `LocalSmoothStrongConvex`. -/
@[simp]
theorem localSmoothStrongConvex_iff {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} :
    LocalSmoothStrongConvex μ L f grad ↔
      0 < μ ∧ 0 < L ∧
        ∀ i : Fin n, StrongConvexOn univ μ (f i) ∧ TauCeti.HasLipschitzGrad L (f i) (grad i) :=
  Iff.rfl

/-- Under Assumption 3.1, the average objective $f(x) = \frac{1}{n}\sum_{i=1}^n f_i(x)$ is
$\mu$-strongly convex on `Set.univ`. -/
theorem avgObj_strongConvexOn [NeZero n] {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hf : LocalSmoothStrongConvex μ L f grad) :
    StrongConvexOn univ μ (avgObj f) := by
  obtain ⟨_, _, hloc⟩ := hf
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [avgObj_def, smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      ∑ i : Fin n, (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [smul_eq_mul] using (hloc i).1.2 (mem_univ x) (mem_univ y) ha hb hab
  have hrhs : ∑ i : Fin n, (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) =
      a * (∑ i : Fin n, f i x) + b * (∑ i : Fin n, f i y) -
        (n : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmul : (n : ℝ)⁻¹ * ∑ i : Fin n, f i (a • x + b • y) ≤
      (n : ℝ)⁻¹ * (a * (∑ i : Fin n, f i x) + b * (∑ i : Fin n, f i y) -
        (n : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left (hsum.trans_eq hrhs) (inv_nonneg.2 hn.le)
  have hclean : (n : ℝ)⁻¹ * (a * (∑ i : Fin n, f i x) + b * (∑ i : Fin n, f i y) -
      (n : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) =
      a * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x) + b * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i y) -
        a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    field_simp [hn.ne']
  exact hmul.trans_eq hclean

/-- Under Assumption 3.1, the average objective $f$ is $L$-smooth with gradient field
`avgGrad grad`. -/
theorem avgObj_hasLipschitzGrad [NeZero n] {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hf : LocalSmoothStrongConvex μ L f grad) :
    TauCeti.HasLipschitzGrad L (avgObj f) (avgGrad grad) := by
  obtain ⟨_, hL, hloc⟩ := hf
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, f i z)
        (∑ i : Fin n, innerSL ℝ (grad i x)) x := by
      convert HasFDerivAt.sum fun i _ ↦ (hloc i).2.hasFDerivAt x using 1
      ext z
      simp
    have hsmul := hsum.const_smul ((n : ℝ)⁻¹)
    refine hsmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
      avgGrad_def, avgVec_def, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    rw [sum_inner]
  · rw [avgGrad_def, avgGrad_def, ← avgVec_sub, avgVec_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
    have htri : ‖∑ i : Fin n, (grad i x - grad i y)‖ ≤ ∑ i : Fin n, ‖grad i x - grad i y‖ :=
      norm_sum_le _ _
    have hlip : ∑ i : Fin n, ‖grad i x - grad i y‖ ≤ (n : ℝ) * (L * ‖x - y‖) := by
      calc ∑ i : Fin n, ‖grad i x - grad i y‖
          ≤ ∑ _ : Fin n, (L * ‖x - y‖) :=
            Finset.sum_le_sum fun i _ ↦ (hloc i).2.lipschitz x y
        _ = (n : ℝ) * (L * ‖x - y‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (grad i x - grad i y)‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (htri.trans hlip) (inv_nonneg.2 hn.le)
      _ = L * ‖x - y‖ := by field_simp [hn.ne']

/-- On a nontrivial Hilbert space, Assumption 3.1 implies $\mu \le L$. -/
theorem mu_le_L [Nontrivial H] [NeZero n] {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hf : LocalSmoothStrongConvex μ L f grad) : μ ≤ L :=
  (avgObj_strongConvexOn hf).le_of_hasLipschitzGrad (avgObj_hasLipschitzGrad hf)

end SmoothStrongAssumptions

section RegularizerAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Assumption 3.2 (`\label{assm:g}`, bounded-subgradient regime)**:
$g : H \to \overline{\mathbb{R}}$ is proper, lower semicontinuous, and convex, and every
subgradient $s \in \partial g(x)$ satisfies $\|s\| \le B_g$. -/
def BoundedSubgradRegularizer (B_g : ℝ) (g : H → EReal) : Prop :=
  0 ≤ B_g ∧
    VariationalAnalysis.IsProperPotential g ∧
    Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} ∧
    LowerSemicontinuous g ∧
    ∀ (x s : H), s ∈ TauCeti.subdifferential (innerₗ H) g x → ‖s‖ ≤ B_g

/-- Defining formula for `BoundedSubgradRegularizer`. -/
theorem boundedSubgradRegularizer_def (B_g : ℝ) (g : H → EReal) :
    BoundedSubgradRegularizer B_g g =
      (0 ≤ B_g ∧
        VariationalAnalysis.IsProperPotential g ∧
        Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} ∧
        LowerSemicontinuous g ∧
        ∀ (x s : H), s ∈ TauCeti.subdifferential (innerₗ H) g x → ‖s‖ ≤ B_g) := rfl

/-- Logical equivalence characterizing `BoundedSubgradRegularizer`. -/
@[simp]
theorem boundedSubgradRegularizer_iff {B_g : ℝ} {g : H → EReal} :
    BoundedSubgradRegularizer B_g g ↔
      0 ≤ B_g ∧
        VariationalAnalysis.IsProperPotential g ∧
        Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} ∧
        LowerSemicontinuous g ∧
        ∀ (x s : H), s ∈ TauCeti.subdifferential (innerₗ H) g x → ‖s‖ ≤ B_g := Iff.rfl

/-- Proximal step displacement bound: under `BoundedSubgradRegularizer B_g g` and
$\beta > 0$, $\|P_{\beta g}(\omega) - \omega\| \le \beta B_g$. -/
theorem norm_proximalOp_sub_le [CompleteSpace H] {B_g : ℝ} {g : H → EReal}
    (hg : BoundedSubgradRegularizer B_g g) {β : ℝ≥0} (hβ : 0 < β) (ω : H) :
    ‖VariationalAnalysis.proximalOp g β ω - ω‖ ≤ (β : ℝ) * B_g := by
  obtain ⟨_, hψ, hconv, hlsc, hsub_bound⟩ := hg
  have hβ_pos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.2 hβ
  have hmem := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hψ hconv hlsc hβ ω
  have hnorm := hsub_bound (VariationalAnalysis.proximalOp g β ω)
    ((β : ℝ)⁻¹ • (ω - VariationalAnalysis.proximalOp g β ω)) hmem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hβ_pos.le), norm_sub_rev] at hnorm
  exact (inv_mul_le_iff₀ hβ_pos).1 hnorm

/-- At a global minimizer $x^\star$ of `avgObj f + g`, $\|\nabla f(x^\star)\| \le B_g$
(line 879). -/
theorem norm_avgGrad_le_of_isMin {n : ℕ} [NeZero n] {μ L B_g : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : BoundedSubgradRegularizer B_g g)
    {xStar : H}
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z) :
    ‖avgGrad grad xStar‖ ≤ B_g := by
  obtain ⟨_, hψ, hconv, _, hsub_bound⟩ := hg
  have hf_conv : ConvexOn ℝ univ (avgObj f) :=
    strongConvexOn_zero.1 ((avgObj_strongConvexOn hf).mono hf.1.le)
  have hf_deriv := (avgObj_hasLipschitzGrad hf).hasFDerivAt
  have hsub : -avgGrad grad xStar ∈ TauCeti.subdifferential (innerₗ H) g xStar :=
    (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      (TauCeti.isProper_iff.2 ⟨hψ.ne_bot, hψ.exists_ne_top⟩)
      hconv hf_conv hf_deriv xStar).2 hmin
  simpa only [norm_neg] using hsub_bound xStar (-avgGrad grad xStar) hsub

/-- **Assumption 3.2 (`\label{assm:g}`, indicator regime)**: $g = I_{\mathcal{C}}$ is the
characteristic indicator function of a nonempty closed convex set $\mathcal{C} \subseteq H$. -/
def IndicatorConvexRegularizer (C : Set H) (g : H → EReal) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ g = VariationalAnalysis.charIndicator C

/-- Defining formula for `IndicatorConvexRegularizer`. -/
theorem indicatorConvexRegularizer_def (C : Set H) (g : H → EReal) :
    IndicatorConvexRegularizer C g =
      (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ g = VariationalAnalysis.charIndicator C) := rfl

/-- Logical equivalence characterizing `IndicatorConvexRegularizer`. -/
@[simp]
theorem indicatorConvexRegularizer_iff {C : Set H} {g : H → EReal} :
    IndicatorConvexRegularizer C g ↔
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ g = VariationalAnalysis.charIndicator C := Iff.rfl

theorem IndicatorConvexRegularizer.isProperPotential {C : Set H} {g : H → EReal}
    (hg : IndicatorConvexRegularizer C g) : VariationalAnalysis.IsProperPotential g := by
  obtain ⟨⟨x₀, hx₀⟩, _, _, rfl⟩ := hg
  exact ⟨VariationalAnalysis.charIndicator_ne_bot C, x₀, by simp [hx₀]⟩

theorem IndicatorConvexRegularizer.convex_epigraph {C : Set H} {g : H → EReal}
    (hg : IndicatorConvexRegularizer C g) : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2} := by
  obtain ⟨_, _, hconv, rfl⟩ := hg
  rw [convex_iff_forall_pos]
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hxr hys ⊢
  have hxC : x ∈ C := by
    by_contra hx
    rw [VariationalAnalysis.charIndicator_of_notMem hx] at hxr
    exact not_le_of_gt (EReal.coe_lt_top r) hxr
  have hyC : y ∈ C := by
    by_contra hy
    rw [VariationalAnalysis.charIndicator_of_notMem hy] at hys
    exact not_le_of_gt (EReal.coe_lt_top s) hys
  have hxyC : a • x + b • y ∈ C := hconv hxC hyC ha.le hb.le hab
  rw [VariationalAnalysis.charIndicator_of_mem hxC, EReal.coe_nonneg] at hxr
  rw [VariationalAnalysis.charIndicator_of_mem hyC, EReal.coe_nonneg] at hys
  rw [VariationalAnalysis.charIndicator_of_mem hxyC, EReal.coe_nonneg]
  nlinarith

theorem IndicatorConvexRegularizer.lowerSemicontinuous {C : Set H} {g : H → EReal}
    (hg : IndicatorConvexRegularizer C g) : LowerSemicontinuous g := by
  obtain ⟨_, hclosed, _, rfl⟩ := hg
  intro x y hy
  by_cases hx : x ∈ C
  · rw [VariationalAnalysis.charIndicator_of_mem hx] at hy
    have hy_bot : y < 0 := by exact_mod_cast hy
    refine Filter.Eventually.of_forall fun z ↦ ?_
    exact lt_of_lt_of_le (by exact_mod_cast hy_bot) (VariationalAnalysis.charIndicator_nonneg C z)
  · refine Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hx) fun z hz ↦ ?_
    change y < VariationalAnalysis.charIndicator C z
    rw [VariationalAnalysis.charIndicator_of_notMem hz]
    exact lt_top_iff_ne_top.2 hy.ne_top

theorem IndicatorConvexRegularizer.proximalOp_mem [CompleteSpace H] {C : Set H} {g : H → EReal}
    (hg : IndicatorConvexRegularizer C g) {β : ℝ≥0} (hβ : 0 < β) (ω : H) :
    VariationalAnalysis.proximalOp g β ω ∈ C := by
  have htop := VariationalAnalysis.apply_proximalOp_ne_top hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous hβ ω
  obtain ⟨_, _, _, rfl⟩ := hg
  by_contra hnot
  exact htop (VariationalAnalysis.charIndicator_of_notMem hnot)

theorem IndicatorConvexRegularizer.proximalOp_eq_self_of_mem [CompleteSpace H] {C : Set H}
    {g : H → EReal} (hg : IndicatorConvexRegularizer C g) {β : ℝ≥0} (hβ : 0 < β)
    {y : H} (hy : y ∈ C) :
    VariationalAnalysis.proximalOp g β y = y := by
  have hmin : IsMinOn g Set.univ y := by
    obtain ⟨_, _, _, rfl⟩ := hg
    intro z _
    rw [VariationalAnalysis.charIndicator_of_mem hy]
    exact VariationalAnalysis.charIndicator_nonneg C z
  exact (VariationalAnalysis.proximalOp_eq_self_iff_isMinOn hg.isProperPotential
    hg.convex_epigraph hg.lowerSemicontinuous hβ).2 hmin

/-- Nonexpansiveness of $P_{\beta_1 I_{\mathcal{C}}}(\omega_1)$ relative to
$P_{\beta_2 I_{\mathcal{C}}}(\omega_2)$ (Corollary 3.8, lines 900–922):
$\|P_{\beta_1 g}(\omega_1) - P_{\beta_2 g}(\omega_2)\| \le
\|\omega_1 - P_{\beta_2 g}(\omega_2)\|$. -/
theorem norm_proximalOp_sub_proximalOp_le_of_indicator [CompleteSpace H] {C : Set H} {g : H → EReal}
    (hg : IndicatorConvexRegularizer C g) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (ω₁ ω₂ : H) :
    ‖VariationalAnalysis.proximalOp g β₁ ω₁ - VariationalAnalysis.proximalOp g β₂ ω₂‖ ≤
      ‖ω₁ - VariationalAnalysis.proximalOp g β₂ ω₂‖ := by
  set u := VariationalAnalysis.proximalOp g β₂ ω₂
  have huC : u ∈ C := hg.proximalOp_mem hβ₂ ω₂
  have hfix : VariationalAnalysis.proximalOp g β₁ u = u := hg.proximalOp_eq_self_of_mem hβ₁ huC
  have hlip := (VariationalAnalysis.lipschitzWith_one_proximalOp hg.isProperPotential
    hg.convex_epigraph hg.lowerSemicontinuous hβ₁).dist_le_mul ω₁ u
  rw [hfix, dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
  exact hlip

/-- **Assumption 3.4**: when $g = I_{\mathcal{C}}$, the unconstrained
gradient of $f$ vanishes at the optimal solution $x^\star$: $\nabla f(x^\star) = 0$. -/
def InteriorOptimalGradZero {n : ℕ} (grad : Fin n → H → H) (xStar : H) : Prop :=
  avgGrad grad xStar = 0

/-- Defining formula for `InteriorOptimalGradZero`. -/
theorem interiorOptimalGradZero_def {n : ℕ} (grad : Fin n → H → H) (xStar : H) :
    InteriorOptimalGradZero grad xStar = (avgGrad grad xStar = 0) := rfl

/-- Logical equivalence characterizing `InteriorOptimalGradZero`. -/
@[simp]
theorem interiorOptimalGradZero_iff {n : ℕ} {grad : Fin n → H → H} {xStar : H} :
    InteriorOptimalGradZero grad xStar ↔ avgGrad grad xStar = 0 := Iff.rfl

end RegularizerAssumptions

section StochasticAssumptions

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- Evaluated stochastic mini-batch gradient
$G_{i,t}^r(\omega) := \nabla f_i(z_{i,t}^{r+1}(\omega); \mathcal{B}_{i,t}^{r+1}(\omega))$
at sample $\omega \in \Omega$. -/
def stochGradAt (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H)
    (G : Ω → ℕ → ℕ → Fin n → H → H) (r t : ℕ) (i : Fin n) (ω : Ω) : H :=
  G ω r t i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)

/-- Defining formula for `stochGradAt`. -/
theorem stochGradAt_def (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H)
    (G : Ω → ℕ → ℕ → Fin n → H → H) (r t : ℕ) (i : Fin n) (ω : Ω) :
    stochGradAt g η η_g τ x₀ G r t i ω =
      G ω r t i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) := rfl

/-- **Assumption 3.3**: adapted mini-batch stochastic gradients over a
filtration $\mathcal{F}_t^r$ on $(\Omega, P)$, with conditional unbiasedness,
bounded per-worker mini-batch variance $\sigma^2 / b$, and conditional uncorrelatedness across
distinct workers $i \ne j$ at each local step $(r, t)$. -/
def FilteredStochasticGradients (P : Measure Ω) (ℱ : ℕ → ℕ → MeasurableSpace Ω)
    (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H)
    (G : Ω → ℕ → ℕ → Fin n → H → H) (σ : ℝ) (b : ℕ) : Prop :=
  (∀ r t, ℱ r t ≤ mΩ) ∧
  (∀ r t, ℱ r t ≤ ℱ r (t + 1)) ∧
  (∀ r, ℱ r τ ≤ ℱ (r + 1) 0) ∧
  StronglyMeasurable[ℱ 0 0] x₀ ∧
  (∀ r t i, StronglyMeasurable[ℱ r (t + 1)] (stochGradAt g η η_g τ x₀ G r t i)) ∧
  (∀ r t i, MemLp (stochGradAt g η η_g τ x₀ G r t i) 2 P) ∧
  (∀ r t i,
    P[stochGradAt g η η_g τ x₀ G r t i | ℱ r t] =ᵐ[P]
      fun ω ↦ grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)) ∧
  (∀ r t i,
    ∫ ω, ‖stochGradAt g η η_g τ x₀ G r t i ω -
      grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)‖ ^ 2 ∂P ≤ σ ^ 2 / (b : ℝ)) ∧
  (∀ r t (i j : Fin n), i ≠ j →
    P[fun ω ↦
      ⟪stochGradAt g η η_g τ x₀ G r t i ω - grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i),
       stochGradAt g η η_g τ x₀ G r t j ω - grad j (zSeq g η η_g τ (x₀ ω) (G ω) r t j)⟫_ℝ |
      ℱ r t] =ᵐ[P] 0)

/-- Defining formula for `FilteredStochasticGradients`. -/
theorem filteredStochasticGradients_def (P : Measure Ω) (ℱ : ℕ → ℕ → MeasurableSpace Ω)
    (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H)
    (G : Ω → ℕ → ℕ → Fin n → H → H) (σ : ℝ) (b : ℕ) :
    FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b =
      ((∀ r t, ℱ r t ≤ mΩ) ∧
      (∀ r t, ℱ r t ≤ ℱ r (t + 1)) ∧
      (∀ r, ℱ r τ ≤ ℱ (r + 1) 0) ∧
      StronglyMeasurable[ℱ 0 0] x₀ ∧
      (∀ r t i, StronglyMeasurable[ℱ r (t + 1)] (stochGradAt g η η_g τ x₀ G r t i)) ∧
      (∀ r t i, MemLp (stochGradAt g η η_g τ x₀ G r t i) 2 P) ∧
      (∀ r t i,
        P[stochGradAt g η η_g τ x₀ G r t i | ℱ r t] =ᵐ[P]
          fun ω ↦ grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)) ∧
      (∀ r t i,
        ∫ ω, ‖stochGradAt g η η_g τ x₀ G r t i ω -
          grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)‖ ^ 2 ∂P ≤ σ ^ 2 / (b : ℝ)) ∧
      (∀ r t (i j : Fin n), i ≠ j →
        P[fun ω ↦
          ⟪stochGradAt g η η_g τ x₀ G r t i ω - grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i),
           stochGradAt g η η_g τ x₀ G r t j ω - grad j (zSeq g η η_g τ (x₀ ω) (G ω) r t j)⟫_ℝ |
          ℱ r t] =ᵐ[P] 0)) := rfl

theorem FilteredStochasticGradients.le_ambient {P : Measure Ω} {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    {grad : Fin n → H → H} {g : H → EReal} {η η_g : ℝ≥0} {τ : ℕ} {x₀ : Ω → H}
    {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b) (r t : ℕ) :
    ℱ r t ≤ mΩ := hsg.1 r t

theorem FilteredStochasticGradients.step_mono {P : Measure Ω} {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    {grad : Fin n → H → H} {g : H → EReal} {η η_g : ℝ≥0} {τ : ℕ} {x₀ : Ω → H}
    {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b) (r : ℕ) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : ℱ r t₁ ≤ ℱ r t₂ := by
  induction ht with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hsg.2.1 r m)

theorem FilteredStochasticGradients.round_mono {P : Measure Ω} {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    {grad : Fin n → H → H} {g : H → EReal} {η η_g : ℝ≥0} {τ : ℕ} {x₀ : Ω → H}
    {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : ℱ r₁ 0 ≤ ℱ r₂ 0 := by
  induction hr with
  | refl => exact le_rfl
  | @step m _ ih =>
      exact ih.trans ((hsg.step_mono m (Nat.zero_le τ)).trans (hsg.2.2.1 m))

private lemma continuous_proximalOp_of_regular [CompleteSpace H] {g : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {β : ℝ≥0} (hβ : 0 < β) :
    Continuous (VariationalAnalysis.proximalOp g β) :=
  (VariationalAnalysis.lipschitzWith_one_proximalOp hψ hconv hlsc hβ).continuous

/-- Progressive $\mathcal{F}_t^r$-measurability of all iterates generated by Algorithm 1. -/
theorem stronglyMeasurable_iterates [CompleteSpace H] {P : Measure Ω}
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {grad : Fin n → H → H} {g : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b) (r : ℕ) :
    StronglyMeasurable[ℱ r 0] (fun ω ↦ xBarSeq g η η_g τ (x₀ ω) (G ω) r) ∧
    (∀ i : Fin n, StronglyMeasurable[ℱ r 0] (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) r i)) ∧
    StronglyMeasurable[ℱ r 0] (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) r) ∧
    (∀ t i, StronglyMeasurable[ℱ r t] (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) r t i)) ∧
    (∀ t i, StronglyMeasurable[ℱ r t] (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) r t i)) := by
  have hteta_pos : 0 < tEtaNNReal η η_g τ := tEtaNNReal_pos hη hηg τ
  have hprox_teta : Continuous (VariationalAnalysis.proximalOp g (tEtaNNReal η η_g τ)) :=
    continuous_proximalOp_of_regular hψ hconv hlsc hteta_pos
  have hlocal : ∀ (k : ℕ),
      StronglyMeasurable[ℱ k 0] (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) k) →
      (∀ i : Fin n, StronglyMeasurable[ℱ k 0] (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) k i)) →
      (∀ t i, StronglyMeasurable[ℱ k t] (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) k t i)) ∧
      (∀ t i, StronglyMeasurable[ℱ k t] (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) k t i)) := by
    intro k hu hc
    have hind : ∀ t : ℕ,
        (∀ i : Fin n, StronglyMeasurable[ℱ k t] (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) k t i)) ∧
        (∀ i : Fin n, StronglyMeasurable[ℱ k t] (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) k t i)) := by
      intro t
      induction t with
      | zero => exact ⟨fun _ ↦ hu, fun _ ↦ hu⟩
      | succ t iht =>
          have hzHat : ∀ i : Fin n, StronglyMeasurable[ℱ k (t + 1)]
              (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) k (t + 1) i) := by
            intro i
            simp only [zHatSeq_succ]
            refine ((iht.1 i).mono (hsg.2.1 k t)).sub (StronglyMeasurable.const_smul ?_ _)
            exact (hsg.2.2.2.2.1 k t i).add ((hc i).mono (hsg.step_mono k (Nat.zero_le (t + 1))))
          have hz : ∀ i : Fin n, StronglyMeasurable[ℱ k (t + 1)]
              (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) k (t + 1) i) := by
            intro i
            simp only [zSeq_succ]
            exact (continuous_proximalOp_of_regular hψ hconv hlsc
              (localStepNNReal_pos hη t)).comp_stronglyMeasurable (hzHat i)
          exact ⟨hzHat, hz⟩
    exact ⟨fun t i ↦ (hind t).1 i, fun t i ↦ (hind t).2 i⟩
  induction r with
  | zero =>
      have hx0 : StronglyMeasurable[ℱ 0 0] (fun ω ↦ xBarSeq g η η_g τ (x₀ ω) (G ω) 0) := hsg.2.2.2.1
      have hc0 : ∀ i : Fin n,
          StronglyMeasurable[ℱ 0 0] (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) 0 i) :=
        fun _ ↦ stronglyMeasurable_const
      have hu0 : StronglyMeasurable[ℱ 0 0] (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) 0) :=
        hprox_teta.comp_stronglyMeasurable hx0
      obtain ⟨hzHat0, hz0⟩ := hlocal 0 hu0 hc0
      exact ⟨hx0, hc0, hu0, hzHat0, hz0⟩
  | succ r ihr =>
      obtain ⟨_, hc_r, hu_r, hzHat_r, _⟩ := ihr
      have hx_succ : StronglyMeasurable[ℱ (r + 1) 0]
          (fun ω ↦ xBarSeq g η η_g τ (x₀ ω) (G ω) (r + 1)) := by
        simp only [xBarSeq_succ, avgVec_def]
        refine (hu_r.mono (hsg.round_mono (Nat.le_succ r))).add
          (StronglyMeasurable.const_smul (StronglyMeasurable.sub ?_
            (hu_r.mono (hsg.round_mono (Nat.le_succ r)))) _)
        refine StronglyMeasurable.const_smul (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_) _
        exact (hzHat_r τ i).mono (hsg.2.2.1 r)
      have hc_succ : ∀ i : Fin n, StronglyMeasurable[ℱ (r + 1) 0]
          (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) (r + 1) i) := by
        intro i
        simp only [corrSeq_succ]
        refine (StronglyMeasurable.const_smul
          ((hu_r.mono (hsg.round_mono (Nat.le_succ r))).sub hx_succ) _).sub
          (StronglyMeasurable.const_smul
            (Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ ?_) _)
        have ht_le : t + 1 ≤ τ := Nat.succ_le_of_lt (Finset.mem_range.1 ht)
        exact (hsg.2.2.2.2.1 r t i).mono ((hsg.step_mono r ht_le).trans (hsg.2.2.1 r))
      have hu_succ : StronglyMeasurable[ℱ (r + 1) 0]
          (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) (r + 1)) :=
        hprox_teta.comp_stronglyMeasurable hx_succ
      obtain ⟨hzHat_succ, hz_succ⟩ := hlocal (r + 1) hu_succ hc_succ
      exact ⟨hx_succ, hc_succ, hu_succ, hzHat_succ, hz_succ⟩

omit [InnerProductSpace ℝ H] in
private lemma memLp_finset_sum_fun {ι : Type*} {P : Measure Ω} (s : Finset ι) (u : ι → Ω → H)
    (hu : ∀ i ∈ s, MemLp (u i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, u i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, u i ω) = u a + fun ω ↦ ∑ i ∈ s, u i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hu a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma integrable_inner_of_memLp {P : Measure Ω} {f g : Ω → H}
    (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hmul : MemLp (fun ω ↦ ‖f ω‖ * ‖g ω‖) 1 P := hf2.norm.mul hg2.norm
  refine (memLp_one_iff_integrable.1 hmul).mono'
    (hf2.aestronglyMeasurable.inner (𝕜 := ℝ) hg2.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [abs_real_inner_le_norm]

omit [InnerProductSpace ℝ H] in
private lemma integrable_norm_sq_of_memLp {P : Measure Ω} {f : Ω → H} (hf2 : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa [Real.rpow_two] using hf2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

omit [InnerProductSpace ℝ H] in
private lemma integrable_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → ℝ) (hu : ∀ i ∈ s, Integrable (u i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, u i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, u i ω) = fun ω ↦ u a ω + ∑ i ∈ s, u i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hu a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

omit [InnerProductSpace ℝ H] in
private lemma integral_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → ℝ) (hu : ∀ i ∈ s, Integrable (u i) P) :
    ∫ ω, ∑ i ∈ s, u i ω ∂P = ∑ i ∈ s, ∫ ω, u i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hu a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
      congr 1
      exact ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)

/-- If `f` is `m`-strongly measurable and `g` has zero conditional expectation given `m` (with
both in `L²`), then `∫ ω, ⟪f ω, g ω⟫_ℝ ∂P = 0`. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → H}
    (hf : StronglyMeasurable[m] f) (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P)
    (hg0 : P[g | m] =ᵐ[P] 0) :
    ∫ ω, ⟪f ω, g ω⟫_ℝ ∂P = 0 := by
  have hint : Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := integrable_inner_of_memLp hf2 hg2
  have hpull := MeasureTheory.condExp_bilin_of_stronglyMeasurable_left
    (innerSL ℝ) hf hint (hg2.integrable one_le_two)
  rw [← MeasureTheory.integral_condExp hm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hg0] with ω hω1 hω2
  simp only [Pi.zero_apply] at hω2 ⊢
  change P[fun ω' ↦ (innerSL ℝ) (f ω') (g ω') | m] ω = 0
  rw [hω1, hω2, map_zero]

/-- Pythagorean identity in `L²(P; H)` for pairwise `L²`-orthogonal random vectors. -/
theorem integral_norm_sum_sq_of_inner_eq_zero {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → H) (hu2 : ∀ i ∈ s, MemLp (u i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪u i ω, u j ω⟫_ℝ ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, u i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖u i ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha2 : MemLp (u a) 2 P := hu2 a (Finset.mem_insert_self a s)
      have hs2 : ∀ i ∈ s, MemLp (u i) 2 P :=
        fun i hi ↦ hu2 i (Finset.mem_insert_of_mem hi)
      have hsum2 : MemLp (fun ω ↦ ∑ i ∈ s, u i ω) 2 P := memLp_finset_sum_fun s u hs2
      have h_inner_int : ∀ i ∈ s, Integrable (fun ω ↦ ⟪u a ω, u i ω⟫_ℝ) P :=
        fun i hi ↦ integrable_inner_of_memLp ha2 (hs2 i hi)
      have h_cross_int : Integrable (fun ω ↦ ⟪u a ω, ∑ i ∈ s, u i ω⟫_ℝ) P :=
        integrable_inner_of_memLp ha2 hsum2
      have h_cross_zero : ∫ ω, ⟪u a ω, ∑ i ∈ s, u i ω⟫_ℝ ∂P = 0 := by
        simp_rw [inner_sum]
        rw [integral_finset_sum_real s _ h_inner_int]
        refine Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
          (Finset.mem_insert_of_mem hi) (fun h_eq ↦ ha (h_eq ▸ hi))
      have hab : Integrable (fun ω ↦ ‖u a ω‖ ^ 2 + 2 * ⟪u a ω, ∑ i ∈ s, u i ω⟫_ℝ) P :=
        (integrable_norm_sq_of_memLp ha2).add (h_cross_int.const_mul 2)
      have hexp : (fun ω ↦ ‖∑ i ∈ insert a s, u i ω‖ ^ 2) =
          fun ω ↦ (‖u a ω‖ ^ 2 + 2 * ⟪u a ω, ∑ i ∈ s, u i ω⟫_ℝ) +
            ‖∑ i ∈ s, u i ω‖ ^ 2 := by
        ext ω
        simp only [Finset.sum_insert ha, norm_add_sq_real]
      rw [hexp, integral_add hab (integrable_norm_sq_of_memLp hsum2),
        integral_add (integrable_norm_sq_of_memLp ha2) (h_cross_int.const_mul 2),
        integral_const_mul, h_cross_zero, mul_zero, add_zero, Finset.sum_insert ha]
      congr 1
      exact ih hs2 (fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)

private lemma memLp_proximalOp_comp [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : H → EReal} (hψ : VariationalAnalysis.IsProperPotential g)
    (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hlsc : LowerSemicontinuous g)
    {β : ℝ≥0} (hβ : 0 < β) {u : Ω → H} (hu_meas : AEStronglyMeasurable u P)
    (hu2 : MemLp u 2 P) :
    MemLp (fun ω ↦ VariationalAnalysis.proximalOp g β (u ω)) 2 P := by
  have hcont := continuous_proximalOp_of_regular hψ hconv hlsc hβ
  have hlip := VariationalAnalysis.lipschitzWith_one_proximalOp hψ hconv hlsc hβ
  refine MemLp.mono' (hu2.norm.add (memLp_const ‖VariationalAnalysis.proximalOp g β 0‖))
    (hcont.comp_aestronglyMeasurable hu_meas) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hd := hlip.dist_le_mul (u ω) 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero, NNReal.coe_one, one_mul] at hd
  have htri : ‖VariationalAnalysis.proximalOp g β (u ω)‖ ≤
      ‖VariationalAnalysis.proximalOp g β (u ω) - VariationalAnalysis.proximalOp g β 0‖ +
        ‖VariationalAnalysis.proximalOp g β 0‖ := by
    rw [add_comm]
    exact norm_le_insert' _ _
  exact htri.trans (add_le_add_left hd _)

private lemma memLp_grad_comp {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ}
    {fi : H → ℝ} {gradi : H → H} (hfi : TauCeti.HasLipschitzGrad L fi gradi) {u : Ω → H}
    (hu_meas : AEStronglyMeasurable u P) (hu2 : MemLp u 2 P) :
    MemLp (fun ω ↦ gradi (u ω)) 2 P := by
  refine MemLp.mono' ((hu2.norm.const_mul L).add (memLp_const ‖gradi 0‖))
    (hfi.continuous_grad.comp_aestronglyMeasurable hu_meas) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip := hfi.lipschitz (u ω) 0
  rw [sub_zero] at hlip
  have htri : ‖gradi (u ω)‖ ≤ ‖gradi (u ω) - gradi 0‖ + ‖gradi 0‖ := by
    rw [add_comm]
    exact norm_le_insert' _ _
  exact htri.trans (add_le_add_left hlip _)

/-- Every iterate generated by Algorithm 1 is square-integrable (`MemLp · 2 P`) whenever the
initial point `x₀` and the stochastic gradients lie in `L²(P; H)`. -/
theorem memLp_iterates [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {μ L : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (r : ℕ) :
    MemLp (fun ω ↦ xBarSeq g η η_g τ (x₀ ω) (G ω) r) 2 P ∧
    (∀ i : Fin n, MemLp (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) r i) 2 P) ∧
    MemLp (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) r) 2 P ∧
    (∀ t i, MemLp (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) r t i) 2 P) ∧
    (∀ t i, MemLp (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) r t i) 2 P) ∧
    (∀ i : Fin n, MemLp (fun ω ↦ lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i) 2 P) := by
  have hteta_pos : 0 < tEtaNNReal η η_g τ := tEtaNNReal_pos hη hηg τ
  have hmeas := stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg
  have hlocal : ∀ (k : ℕ),
      MemLp (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) k) 2 P →
      (∀ i : Fin n, MemLp (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) k i) 2 P) →
      (∀ t i, MemLp (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) k t i) 2 P) ∧
      (∀ t i, MemLp (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) k t i) 2 P) := by
    intro k hu hc
    have hind : ∀ t : ℕ,
        (∀ i : Fin n, MemLp (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) k t i) 2 P) ∧
        (∀ i : Fin n, MemLp (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) k t i) 2 P) := by
      intro t
      induction t with
      | zero => exact ⟨fun _ ↦ hu, fun _ ↦ hu⟩
      | succ t iht =>
          have hzHat : ∀ i : Fin n,
              MemLp (fun ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) k (t + 1) i) 2 P := by
            intro i
            simp only [zHatSeq_succ]
            exact (iht.1 i).sub (((hsg.2.2.2.2.2.1 k t i).add (hc i)).const_smul _)
          have hz : ∀ i : Fin n,
              MemLp (fun ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) k (t + 1) i) 2 P := by
            intro i
            simp only [zSeq_succ]
            exact memLp_proximalOp_comp hψ hconv hlsc (localStepNNReal_pos hη t)
              (((hmeas k).2.2.2.1 (t + 1) i).mono (hsg.le_ambient k (t + 1))).aestronglyMeasurable
              (hzHat i)
          exact ⟨hzHat, hz⟩
    exact ⟨fun t i ↦ (hind t).1 i, fun t i ↦ (hind t).2 i⟩
  have hlam : ∀ (k : ℕ),
      MemLp (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) k) 2 P →
      (∀ i : Fin n, MemLp (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) k i) 2 P) →
      ∀ i : Fin n,
        MemLp (fun ω ↦ lambdaVec grad g η η_g τ (x₀ ω) (G ω) k i) 2 P := by
    intro k hu hc i
    simp only [lambdaVec_def]
    have hgi := memLp_grad_comp (hf.2.2 i).2
      (((hmeas k).2.2.1).mono (hsg.le_ambient k 0)).aestronglyMeasurable hu
    exact ((hgi.const_smul _).add ((hc i).const_smul _)).const_smul _
  induction r with
  | zero =>
      have hc0 : ∀ i : Fin n,
          MemLp (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) 0 i) 2 P :=
        fun _ ↦ memLp_const 0
      have hu0 : MemLp (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) 0) 2 P :=
        memLp_proximalOp_comp hψ hconv hlsc hteta_pos
          (((hmeas 0).1).mono (hsg.le_ambient 0 0)).aestronglyMeasurable hmem_x₀
      obtain ⟨hzHat0, hz0⟩ := hlocal 0 hu0 hc0
      exact ⟨hmem_x₀, hc0, hu0, hzHat0, hz0, hlam 0 hu0 hc0⟩
  | succ r ihr =>
      obtain ⟨_, hc_r, hu_r, hzHat_r, _, _⟩ := ihr
      have hx_succ : MemLp (fun ω ↦ xBarSeq g η η_g τ (x₀ ω) (G ω) (r + 1)) 2 P := by
        simp only [xBarSeq_succ, avgVec_def]
        refine hu_r.add
          ((((memLp_finset_sum_fun Finset.univ _ fun i _ ↦ hzHat_r τ i).const_smul _).sub
            hu_r).const_smul _)
      have hc_succ : ∀ i : Fin n,
          MemLp (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) (r + 1) i) 2 P := by
        intro i
        simp only [corrSeq_succ]
        exact ((hu_r.sub hx_succ).const_smul _).sub
          ((memLp_finset_sum_fun (Finset.range τ) _ fun t _ ↦
            hsg.2.2.2.2.2.1 r t i).const_smul _)
      have hu_succ : MemLp (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) (r + 1)) 2 P :=
        memLp_proximalOp_comp hψ hconv hlsc hteta_pos
          (((hmeas (r + 1)).1).mono (hsg.le_ambient (r + 1) 0)).aestronglyMeasurable hx_succ
      obtain ⟨hzHat_succ, hz_succ⟩ := hlocal (r + 1) hu_succ hc_succ
      exact ⟨hx_succ, hc_succ, hu_succ, hzHat_succ, hz_succ, hlam (r + 1) hu_succ hc_succ⟩

/-- Zero conditional mean of the stochastic gradient noise
$s_{i,t}^r = \nabla f_i(z_{i,t}^r; \mathcal{B}_{i,t}^r) - \nabla f_i(z_{i,t}^r)$ given
$\mathcal{F}_t^r$. -/
theorem condExp_stochNoise_eq_zero [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (r t : ℕ) (i : Fin n) :
    P[fun ω ↦ stochGradAt g η η_g τ x₀ G r t i ω -
      grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) | ℱ r t] =ᵐ[P] 0 := by
  have hz_meas := (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i
  have hgrad_meas : StronglyMeasurable[ℱ r t]
      (fun ω ↦ grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)) :=
    (hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable hz_meas
  have hgrad_memLp := memLp_grad_comp (hf.2.2 i).2
    (hz_meas.mono (hsg.le_ambient r t)).aestronglyMeasurable
    ((memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r).2.2.2.2.1 t i)
  have hsub := MeasureTheory.condExp_sub ((hsg.2.2.2.2.2.1 r t i).integrable one_le_two)
    (hgrad_memLp.integrable one_le_two) (ℱ r t)
  have hcond_self : P[fun ω ↦ grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) | ℱ r t] =
      fun ω ↦ grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) :=
    MeasureTheory.condExp_of_stronglyMeasurable (hsg.le_ambient r t) hgrad_meas
      (hgrad_memLp.integrable one_le_two)
  filter_upwards [hsub, hsg.2.2.2.2.2.2.1 r t i] with ω hω1 hω2
  change (P[(fun ω' ↦ stochGradAt g η η_g τ x₀ G r t i ω') -
    (fun ω' ↦ grad i (zSeq g η η_g τ (x₀ ω') (G ω') r t i)) | ℱ r t]) ω = 0
  rw [hω1, Pi.sub_apply, hω2, hcond_self, sub_self]

/-- Per-worker multi-step variance bound:
$\mathbb{E}\left\|\sum_{t=0}^{\tau-1} s_{i,t}^r\right\|^2 \le \tau \frac{\sigma^2}{b}$. -/
theorem integral_norm_worker_noise_sum_sq_le [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    {g : H → EReal} (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (r : ℕ) (i : Fin n) :
    ∫ ω, ‖∑ t ∈ Finset.range τ,
      (stochGradAt g η η_g τ x₀ G r t i ω -
        grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))‖ ^ 2 ∂P ≤
      (τ : ℝ) * (σ ^ 2 / (b : ℝ)) := by
  let s : ℕ → Ω → H := fun t ω ↦
    stochGradAt g η η_g τ x₀ G r t i ω - grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)
  have hs_meas : ∀ t, StronglyMeasurable[ℱ r (t + 1)] (s t) := fun t ↦
    (hsg.2.2.2.2.1 r t i).sub
      (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
        ((stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i)).mono
        (hsg.2.1 r t))
  have hs2 : ∀ t, MemLp (s t) 2 P := fun t ↦
    (hsg.2.2.2.2.2.1 r t i).sub (memLp_grad_comp (hf.2.2 i).2
      ((((stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i).mono
        (hsg.le_ambient r t)).aestronglyMeasurable)
      ((memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r).2.2.2.2.1 t i))
  have horth : ∀ t₁ ∈ Finset.range τ, ∀ t₂ ∈ Finset.range τ, t₁ ≠ t₂ →
      ∫ ω, ⟪s t₁ ω, s t₂ ω⟫_ℝ ∂P = 0 := by
    intro t₁ _ t₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact integral_inner_eq_zero_of_condExp_eq_zero (hsg.le_ambient r t₂)
        ((hs_meas t₁).mono (hsg.step_mono r (Nat.succ_le_of_lt hlt))) (hs2 t₁) (hs2 t₂)
        (condExp_stochNoise_eq_zero hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r t₂ i)
    · have hcomm : (fun ω ↦ ⟪s t₁ ω, s t₂ ω⟫_ℝ) = fun ω ↦ ⟪s t₂ ω, s t₁ ω⟫_ℝ :=
        funext fun ω ↦ real_inner_comm _ _
      rw [hcomm]
      exact integral_inner_eq_zero_of_condExp_eq_zero (hsg.le_ambient r t₁)
        ((hs_meas t₂).mono (hsg.step_mono r (Nat.succ_le_of_lt hgt))) (hs2 t₂) (hs2 t₁)
        (condExp_stochNoise_eq_zero hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r t₁ i)
  rw [integral_norm_sum_sq_of_inner_eq_zero (Finset.range τ) s (fun t _ ↦ hs2 t) horth]
  calc ∑ t ∈ Finset.range τ, ∫ ω, ‖s t ω‖ ^ 2 ∂P
      ≤ ∑ _ ∈ Finset.range τ, (σ ^ 2 / (b : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ hsg.2.2.2.2.2.2.2.1 r t i
    _ = (τ : ℝ) * (σ ^ 2 / (b : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Multi-worker, multi-step mini-batch variance bound (`\label{eq:sigma}`, lines 629–635):
$\mathbb{E}\left\|\sum_{t=0}^{\tau-1} \sum_{i=1}^n s_{i,t}^r\right\|^2 \le
\tau n \frac{\sigma^2}{b}$. -/
theorem integral_norm_sum_noise_sq_le [CompleteSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (r : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range τ, ∑ i : Fin n,
      (stochGradAt g η η_g τ x₀ G r t i ω -
        grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))‖ ^ 2 ∂P ≤
      (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
  let S : ℕ → Ω → H := fun t ω ↦ ∑ i : Fin n,
    (stochGradAt g η η_g τ x₀ G r t i ω - grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))
  have hs_meas : ∀ t (i : Fin n), StronglyMeasurable[ℱ r (t + 1)]
      (fun ω ↦ stochGradAt g η η_g τ x₀ G r t i ω -
        grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)) := fun t i ↦
    (hsg.2.2.2.2.1 r t i).sub
      (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
        ((stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i)).mono
        (hsg.2.1 r t))
  have hs2 : ∀ t (i : Fin n), MemLp
      (fun ω ↦ stochGradAt g η η_g τ x₀ G r t i ω -
        grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)) 2 P := fun t i ↦
    (hsg.2.2.2.2.2.1 r t i).sub (memLp_grad_comp (hf.2.2 i).2
      ((((stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.2.2 t i).mono
        (hsg.le_ambient r t)).aestronglyMeasurable)
      ((memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r).2.2.2.2.1 t i))
  have hS_meas : ∀ t, StronglyMeasurable[ℱ r (t + 1)] (S t) := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hs_meas t i
  have hS2 : ∀ t, MemLp (S t) 2 P := fun t ↦
    memLp_finset_sum_fun Finset.univ _ fun i _ ↦ hs2 t i
  have hS_cond0 : ∀ t, P[S t | ℱ r t] =ᵐ[P] 0 := by
    intro t
    have hS_eq : S t = ∑ i ∈ Finset.univ, fun ω' ↦
        stochGradAt g η η_g τ x₀ G r t i ω' -
          grad i (zSeq g η η_g τ (x₀ ω') (G ω') r t i) := by
      ext ω'; simp [S]
    have hsum_ce := MeasureTheory.condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ (hs2 t i).integrable one_le_two) (ℱ r t)
    filter_upwards [hsum_ce,
      (Finset.eventually_all Finset.univ).2 fun i _ ↦
        condExp_stochNoise_eq_zero hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r t i] with ω h1 h2
    simp only [Pi.zero_apply]
    rw [hS_eq, h1, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ h2 i (Finset.mem_univ i)
  have horth_step : ∀ t₁ ∈ Finset.range τ, ∀ t₂ ∈ Finset.range τ, t₁ ≠ t₂ →
      ∫ ω, ⟪S t₁ ω, S t₂ ω⟫_ℝ ∂P = 0 := by
    intro t₁ _ t₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact integral_inner_eq_zero_of_condExp_eq_zero (hsg.le_ambient r t₂)
        ((hS_meas t₁).mono (hsg.step_mono r (Nat.succ_le_of_lt hlt))) (hS2 t₁) (hS2 t₂)
        (hS_cond0 t₂)
    · have hcomm : (fun ω ↦ ⟪S t₁ ω, S t₂ ω⟫_ℝ) = fun ω ↦ ⟪S t₂ ω, S t₁ ω⟫_ℝ :=
        funext fun ω ↦ real_inner_comm _ _
      rw [hcomm]
      exact integral_inner_eq_zero_of_condExp_eq_zero (hsg.le_ambient r t₁)
        ((hS_meas t₂).mono (hsg.step_mono r (Nat.succ_le_of_lt hgt))) (hS2 t₂) (hS2 t₁)
        (hS_cond0 t₁)
  have horth_worker : ∀ t (i j : Fin n), i ≠ j →
      ∫ ω, ⟪stochGradAt g η η_g τ x₀ G r t i ω - grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i),
        stochGradAt g η η_g τ x₀ G r t j ω - grad j (zSeq g η η_g τ (x₀ ω) (G ω) r t j)⟫_ℝ
        ∂P = 0 := by
    intro t i j hij
    rw [← MeasureTheory.integral_condExp (hsg.le_ambient r t)]
    exact integral_eq_zero_of_ae (hsg.2.2.2.2.2.2.2.2 r t i j hij)
  rw [integral_norm_sum_sq_of_inner_eq_zero (Finset.range τ) S (fun t _ ↦ hS2 t) horth_step]
  calc ∑ t ∈ Finset.range τ, ∫ ω, ‖S t ω‖ ^ 2 ∂P
      = ∑ t ∈ Finset.range τ, ∑ i : Fin n,
          ∫ ω, ‖stochGradAt g η η_g τ x₀ G r t i ω -
            grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i)‖ ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact integral_norm_sum_sq_of_inner_eq_zero Finset.univ _ (fun i _ ↦ hs2 t i)
          (fun i _ j _ hij ↦ horth_worker t i j hij)
    _ ≤ ∑ _ ∈ Finset.range τ, ∑ _ : Fin n, (σ ^ 2 / (b : ℝ)) :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hsg.2.2.2.2.2.2.2.1 r t i
    _ = (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul, mul_assoc]

/-- Normalized multi-worker, multi-step mini-batch variance bound (`\label{eq:sigma}`, line 631):
$\mathbb{E}\left\|\frac{1}{\tau n} \sum_{t=0}^{\tau-1} \sum_{i=1}^n s_{i,t}^r\right\|^2 \le
\frac{1}{\tau n} \frac{\sigma^2}{b}$. -/
theorem integral_norm_avg_noise_sq_le [CompleteSpace H] [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    {g : H → EReal} (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (r : ℕ) :
    ∫ ω, ‖(((τ : ℝ) * (n : ℝ))⁻¹) • ∑ t ∈ Finset.range τ, ∑ i : Fin n,
      (stochGradAt g η η_g τ x₀ G r t i ω -
        grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))‖ ^ 2 ∂P ≤
      ((τ : ℝ) * (n : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) := by
  have hτ : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have htn : 0 < (τ : ℝ) * (n : ℝ) := mul_pos hτ hn
  have hnorm : (fun ω ↦ ‖(((τ : ℝ) * (n : ℝ))⁻¹) • ∑ t ∈ Finset.range τ, ∑ i : Fin n,
      (stochGradAt g η η_g τ x₀ G r t i ω -
        grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))‖ ^ 2) =
      fun ω ↦ (((τ : ℝ) * (n : ℝ))⁻¹) ^ 2 * ‖∑ t ∈ Finset.range τ, ∑ i : Fin n,
        (stochGradAt g η η_g τ x₀ G r t i ω -
          grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htn.le), mul_pow]
  rw [hnorm, integral_const_mul]
  have hbound := integral_norm_sum_noise_sq_le hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r
  calc (((τ : ℝ) * (n : ℝ))⁻¹) ^ 2 *
        ∫ ω, ‖∑ t ∈ Finset.range τ, ∑ i : Fin n,
          (stochGradAt g η η_g τ x₀ G r t i ω -
            grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i))‖ ^ 2 ∂P
      ≤ (((τ : ℝ) * (n : ℝ))⁻¹) ^ 2 * ((τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = ((τ : ℝ) * (n : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) := by
        field_simp [htn.ne']

end StochasticAssumptions

end Papers.arxiv_2309_01795

end
