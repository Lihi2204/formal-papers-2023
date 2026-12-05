module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.Algorithm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Analysis.Convex.Differentiability

/-!
# Convergence Assumptions, Minimizer Existence, and Appendix B Lemmas 1–5

Formalizes Section 5's standing assumptions, Euclidean gradient bound `\eqref{gradient bound}`,
Carathéodory
measurability of loss evaluations and gradients, existence and uniqueness of the population
regularized minimizer $\mathbf{u}^\lambda \in \mathcal{H}$, and Appendix B Lemmas 1–5
from Dimitris Bertsimas and Kimberly Villalobos Carballo, *"Multistage Stochastic Optimization via
Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.Assumption1`, `Papers.arxiv_2303_06515.Assumption2`,
  `Papers.arxiv_2303_06515.Assumption3`: standing convergence assumptions of Section 5.
* `Papers.arxiv_2303_06515.norm_gradient_le_of_assumption2`,
  `Papers.arxiv_2303_06515.continuous_gradient_of_convexOn_differentiable`,
  `Papers.arxiv_2303_06515.measurable_uncurry_gradient_of_assumptions`: Euclidean gradient norm
  bound `\eqref{gradient bound}`, automatic $C^1$ continuity of convex differentiable losses, and
  Carathéodory joint measurability.
* `Papers.arxiv_2303_06515.norm_evalDecision_le_of_kernel_sq_le`,
  `Papers.arxiv_2303_06515.lemma1_twoNorm_bound`,
  `Papers.arxiv_2303_06515.norm_evalDecision_le_sqrt_of_kernel_le`: Lemma 1 in
  both the $\kappa^2$ form used throughout Appendix B and the literal $\sqrt{\kappa}$ form.
* `Papers.arxiv_2303_06515.existsUnique_isMinOn_regExpectedLoss`,
  `Papers.arxiv_2303_06515.norm_le_of_isMinOn_regEmpiricalLoss`,
  `Papers.arxiv_2303_06515.lemma2a_minimizer_norm_le`,
  `Papers.arxiv_2303_06515.lemma2b_iterate_norm_le`,
  `Papers.arxiv_2303_06515.norm_smokIterate_succ_sub_le`: existence/uniqueness of
  $\mathbf{u}^\lambda$, Lemma 2a, Lemma 2b, and one-step
  iterate drift bound.
* `Papers.arxiv_2303_06515.norm_regStochasticGrad_sq_le`,
  `Papers.arxiv_2303_06515.integrable_norm_regStochasticGrad_sq`,
  `Papers.arxiv_2303_06515.lemma3_expected_grad_sq_le`: Lemma 3.
* `Papers.arxiv_2303_06515.lemma4_projected_grad_error_le`: Lemma 4.
* `Papers.arxiv_2303_06515.lemma5_stochastic_regret_step`: Lemma 5 (`\label{lemma3}`,
  `\eqref{eq_lemma5}`).

## Source correspondence

* Section 5 (`\label{assumption_kernel}`,
  `\eqref{gradient bound}`, lines 382–404): `Assumption1`, `Assumption2`, `Assumption3`,
  `norm_gradient_le_of_assumption2`.
* Appendix B, Lemmas 1–5 (lines 839–972): `lemma1_twoNorm_bound`, `lemma2a_minimizer_norm_le`,
  `lemma2b_iterate_norm_le`, `lemma3_expected_grad_sq_le`, `lemma4_projected_grad_error_le`,
  `lemma5_stochastic_regret_step`.

## Formalization Notes

* **Section 5, Assumption 1 (`\label{assumption_kernel}`, line 386) vs. Appendix B, Lemma 1
  (`\label{2norm}`, lines 842 & 849)**: Assumption 1 writes $K_t(\mathbf{z}, \mathbf{z}) \le \kappa$
  while Lemma 1's proof bounds $\|K_t(\mathbf{z}, \cdot)\|_{\mathcal{H}_t}^2 = K_t(\mathbf{z},
  \mathbf{z}) \le \kappa^2$ to deduce $\|\mathbf{u}(\mathbf{z})\|_2 \le \kappa
  \|\mathbf{u}\|_{\mathcal{H}}$. Both forms are proved here (`Assumption1` uses $\le \kappa^2$
  consistently with Lemmas 1–3; `norm_evalDecision_le_sqrt_of_kernel_le` gives $\sqrt{\kappa}$).
* **Appendix B, Lemma 2b (`\label{lemma2b}`, lines 862–887)**: the triangle-inequality step
  $\|(1 - \eta_n \lambda)\mathbf{u}^n\| = (1 - \eta_n \lambda)\|\mathbf{u}^n\|$ requires
  $0 \le \eta_n$ and $\eta_n \lambda \le 1$ (explicitly assumed in Corollary 1, line 417).
* **Appendix B, Lemmas 2–3 for $\psi > 0$**:
  Lemmas 2–6 hold with Lipschitz constant $C$ for any loss $L$ satisfying `Assumption2 L C` and
  `Assumption3 L` (in particular $L = c$ for $\psi = 0$, or any $C_\psi$-Lipschitz penalized loss).
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

section StandingAssumptions

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}

/-- **Assumption 1 (`\label{assumption_kernel}`, lines 382–388)**: on compact covariate and
disturbance spaces (`[CompactSpace X] [∀ t, CompactSpace (W t)]`), every stage kernel $K_t$ is
jointly continuous, universal (`TauCeti.IsUniversalKernel`), and uniformly bounded on the diagonal
by $\kappa^2$ ($\kappa \ge 0$). -/
def Assumption1 [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)]
    [∀ t, InnerProductSpace ℝ (H t)] [∀ t, CompleteSpace (H t)]
    [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] (κ : ℝ) : Prop :=
  0 ≤ κ ∧
  (∀ t : Fin T, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
    stageKernel H t p.1 p.2)) ∧
  (∀ t : Fin T, TauCeti.IsUniversalKernel (stageKernel (X := X) (W := W) H t)) ∧
  (∀ (t : Fin T) (z : FullData X W),
    stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)

@[simp, grind =]
theorem assumption1_iff [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)]
    [∀ t, InnerProductSpace ℝ (H t)] [∀ t, CompleteSpace (H t)]
    [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] (κ : ℝ) :
    Assumption1 (X := X) (W := W) H κ ↔
      0 ≤ κ ∧
      (∀ t : Fin T, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
        stageKernel H t p.1 p.2)) ∧
      (∀ t : Fin T, TauCeti.IsUniversalKernel (stageKernel (X := X) (W := W) H t)) ∧
      (∀ (t : Fin T) (z : FullData X W),
        stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2) := Iff.rfl

/-- **Assumption 2 (`\label{assumption_lip}`, lines 389–394)**: global $C$-Lipschitz continuity of
$v \mapsto L(v, z)$ in the Euclidean norm across all realizations $z \in \mathcal{Z}$. -/
def Assumption2 {r : Fin T → ℕ} (L : DecisionVec T r → FullData X W → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (z : FullData X W) (v₁ v₂ : DecisionVec T r), |L v₁ z - L v₂ z| ≤ C * ‖v₁ - v₂‖

@[simp, grind =]
theorem assumption2_iff {r : Fin T → ℕ} (L : DecisionVec T r → FullData X W → ℝ) (C : ℝ) :
    Assumption2 L C ↔
      0 ≤ C ∧ ∀ (z : FullData X W) (v₁ v₂ : DecisionVec T r),
        |L v₁ z - L v₂ z| ≤ C * ‖v₁ - v₂‖ := Iff.rfl

/-- **Assumption 3 (`\label{assumption_convex}`, lines 395–398)**: convexity and differentiability
of $v \mapsto L(v, z)$ on $\mathbb{R}^{r_1 + \dots + r_T}$ for every $z \in \mathcal{Z}$. -/
def Assumption3 {r : Fin T → ℕ} (L : DecisionVec T r → FullData X W → ℝ) : Prop :=
  ∀ z : FullData X W,
    ConvexOn ℝ Set.univ (fun v ↦ L v z) ∧ Differentiable ℝ (fun v ↦ L v z)

@[simp, grind =]
theorem assumption3_iff {r : Fin T → ℕ} (L : DecisionVec T r → FullData X W → ℝ) :
    Assumption3 L ↔ ∀ z : FullData X W,
      ConvexOn ℝ Set.univ (fun v ↦ L v z) ∧ Differentiable ℝ (fun v ↦ L v z) := Iff.rfl

/-- **Euclidean gradient bound `\eqref{gradient bound}` (line 403)**: under `Assumption2 L C`,
$\|\nabla_{\mathbf{v}} L(\mathbf{v}, \mathbf{z})\|_2 \le C$ for all $\mathbf{z} \in \mathcal{Z}$
and $\mathbf{v} \in \mathrm{DecisionVec}\;T\;r$. -/
theorem norm_gradient_le_of_assumption2 {r : Fin T → ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {C : ℝ} (hL : Assumption2 L C)
    (z : FullData X W) (v : DecisionVec T r) :
    ‖gradient (fun w ↦ L w z) v‖ ≤ C := by
  rcases hL with ⟨hC0, hlip⟩
  rw [gradient, LinearIsometryEquiv.norm_map]
  refine norm_fderiv_le_of_lip' ℝ hC0 (Filter.Eventually.of_forall fun w ↦ ?_)
  simpa only [Real.norm_eq_abs] using hlip z w v

/-- Automatic $C^1$ continuity of the Euclidean gradient $v \mapsto \nabla_v f(v)$ for any convex
differentiable function $f : E \to \mathbb{R}$ on a complete real inner product space. -/
theorem continuous_gradient_of_convexOn_differentiable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) :
    Continuous (gradient f) := by
  let fE : E → EReal := fun z ↦ (f z : EReal)
  have hfE_conv : Convex ℝ {p : E × ℝ | fE p.1 ≤ p.2} := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, fE, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    exact (hconv.2 trivial trivial ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  have hfE_bot : ∀ z, fE z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfE_top : ∀ z, fE z ≠ ⊤ := fun _ ↦ EReal.coe_ne_top _
  have hfE_toReal : (fun z ↦ (fE z).toReal) = f := rfl
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hsub := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
    (f := fE) (x := x) (y := gradient f x)
    (Filter.Eventually.of_forall hfE_top)
    (hfE_toReal ▸ (hdiff x).hasGradientAt) (half_pos hε)
  filter_upwards [hsub] with x' hx'
  have hmem := TauCeti.gradient_toReal_mem_subdifferential hfE_conv hfE_bot (hfE_top x')
    (hfE_toReal ▸ hdiff x')
  rw [dist_eq_norm]
  exact (hx' _ hmem).trans_lt (half_lt_self hε)

private lemma measurable_gradient_in_z {r : Fin T → ℕ} [MeasurableSpace (FullData X W)]
    {L : DecisionVec T r → FullData X W → ℝ} (hdiff : ∀ z, Differentiable ℝ (fun v ↦ L v z))
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (v : DecisionVec T r) :
    Measurable (fun z ↦ gradient (fun w ↦ L w z) v) := by
  rw [show (fun z ↦ gradient (fun w ↦ L w z) v) =
      fun z ↦ WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦
        (gradient (fun w ↦ L w z) v) t i from
    funext fun z ↦ by ext t i; rfl]
  refine (PiLp.continuous_toLp 2 (fun t ↦ EuclideanSpace ℝ (Fin (r t)))).measurable.comp
    (measurable_pi_iff.mpr fun t ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin (r t) ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ ?_))
  let e_ti : DecisionVec T r :=
    WithLp.toLp 2 (Pi.single (M := fun s ↦ EuclideanSpace ℝ (Fin (r s))) t
      (WithLp.toLp 2 (Pi.single i (1 : ℝ))))
  have hlim : ∀ z : FullData X W,
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (L (v + ((k : ℝ) + 1)⁻¹ • e_ti) z - L v z))
        atTop (𝓝 ((gradient (fun w ↦ L w z) v) t i)) := by
    intro z
    have hg := (hdiff z v).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    have hline : HasDerivAt (fun s : ℝ ↦ L (v + s • e_ti) z)
        ((toDual ℝ (DecisionVec T r) (gradient (fun w ↦ L w z) v)) e_ti) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ v + s • e_ti) e_ti 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_ti).const_add v
      have hg0 : HasFDerivAt (fun w ↦ L w z)
          (toDual ℝ (DecisionVec T r) (gradient (fun w ↦ L w z) v)) (v + (0 : ℝ) • e_ti) := by
        simpa only [zero_smul, add_zero] using hg
      exact hg0.comp_hasDerivAt 0 h1
    have hinner : (toDual ℝ (DecisionVec T r) (gradient (fun w ↦ L w z) v)) e_ti =
        (gradient (fun w ↦ L w z) v) t i := by
      rw [toDual_apply_apply, PiLp.inner_apply, Finset.sum_eq_single t]
      · rw [PiLp.inner_apply, Finset.sum_eq_single i]
        · have he1 : e_ti t i = 1 := by
            change (Pi.single (M := fun s ↦ EuclideanSpace ℝ (Fin (r s))) t
              (WithLp.toLp 2 (Pi.single i (1 : ℝ))) t).ofLp i = 1
            rw [Pi.single_eq_same]; simp
          rw [he1]; simp
        · intro j _ hji
          have he0 : e_ti t j = 0 := by
            change (Pi.single (M := fun s ↦ EuclideanSpace ℝ (Fin (r s))) t
              (WithLp.toLp 2 (Pi.single i (1 : ℝ))) t).ofLp j = 0
            rw [Pi.single_eq_same]; simp [hji]
          rw [he0]; simp
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro s _ hst
        have hs0 : e_ti s = 0 := by
          change Pi.single (M := fun s ↦ EuclideanSpace ℝ (Fin (r s))) t
            (WithLp.toLp 2 (Pi.single i (1 : ℝ))) s = 0
          exact Pi.single_eq_of_ne hst _
        rw [hs0, inner_zero_right]
      · intro ht; exact (ht (Finset.mem_univ t)).elim
    rw [hinner] at hline
    have hsl := hline.tendsto_slope_zero_right
    have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, Filter.Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity)⟩
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine (hsl.comp hseq).congr fun k ↦ ?_
    simp [inv_inv]
  exact measurable_of_tendsto_metrizable
    (fun k ↦ measurable_const.mul ((hmeas _).sub (hmeas v)))
    (tendsto_pi_nhds.mpr hlim)

/-- Carathéodory joint measurability of `(v, z) ↦ gradient (fun w ↦ L w z) v` under
`Assumption3 L` and measurability of $z \mapsto L(v, z)$. -/
theorem measurable_uncurry_gradient_of_assumptions {r : Fin T → ℕ}
    [MeasurableSpace (FullData X W)] {L : DecisionVec T r → FullData X W → ℝ}
    (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z)) :
    Measurable (fun p : DecisionVec T r × FullData X W ↦ gradient (fun w ↦ L w p.2) p.1) :=
  MeasureTheory.measurable_uncurry_of_continuous_of_measurable
    (fun z ↦ continuous_gradient_of_convexOn_differentiable (hL3 z).1 (hL3 z).2)
    (measurable_gradient_in_z (fun z ↦ (hL3 z).2) hmeas)

/-- Carathéodory joint measurability of `(v, z) ↦ L v z` under `Assumption2 L C` and
measurability of $z \mapsto L(v, z)$. -/
theorem measurable_uncurry_loss_of_assumption2 {r : Fin T → ℕ}
    [MeasurableSpace (FullData X W)] {L : DecisionVec T r → FullData X W → ℝ} {C : ℝ}
    (hL2 : Assumption2 L C) (hmeas : ∀ v, Measurable (fun z ↦ L v z)) :
    Measurable (Function.uncurry L) := by
  refine MeasureTheory.measurable_uncurry_of_continuous_of_measurable (fun z ↦ ?_) hmeas
  refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C)
    fun v₁ v₂ ↦ ?_)
  rw [Real.dist_eq, Real.coe_toNNReal C hL2.1, dist_eq_norm]
  exact hL2.2 z v₁ v₂

end StandingAssumptions

section Lemma1AndKernelContinuity

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Continuity of the canonical feature map `zPref ↦ RKHS.scalarKer (H t) zPref` into
$\mathcal{H}_t$ when `stageKernel H t` is jointly continuous. -/
theorem continuous_scalarKer_of_continuous_stageKernel [TopologicalSpace X]
    [∀ s, TopologicalSpace (W s)] (t : Fin T)
    (hk : Continuous (fun p : PrefixData X W t × PrefixData X W t ↦ stageKernel H t p.1 p.2)) :
    Continuous (RKHS.scalarKer (H t)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont_fn : Continuous (fun y : PrefixData X W t ↦
      stageKernel H t x x - 2 * stageKernel H t x y + stageKernel H t y y) := by
    have hxy : Continuous (fun y ↦ stageKernel H t x y) :=
      hk.comp (continuous_const.prodMk continuous_id)
    have hyy : Continuous (fun y ↦ stageKernel H t y y) :=
      hk.comp (continuous_id.prodMk continuous_id)
    exact (continuous_const.sub (continuous_const.mul hxy)).add hyy
  have hval0 : stageKernel H t x x - 2 * stageKernel H t x x + stageKernel H t x x = 0 := by ring
  have hnhds : (fun y : PrefixData X W t ↦
      stageKernel H t x x - 2 * stageKernel H t x y + stageKernel H t y y) ⁻¹'
        Metric.ball 0 (ε ^ 2) ∈ 𝓝 x :=
    hcont_fn.continuousAt.preimage_mem_nhds
      (hval0.symm ▸ Metric.ball_mem_nhds 0 (sq_pos_of_pos hε))
  filter_upwards [hnhds] with y hy
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [dist_eq_norm]
  have hnorm_sq : ‖RKHS.scalarKer (H t) y - RKHS.scalarKer (H t) x‖ ^ 2 =
      stageKernel H t x x - 2 * stageKernel H t x y + stageKernel H t y y := by
    rw [norm_sub_sq_real, norm_scalarKer_sq, norm_scalarKer_sq, inner_scalarKer_scalarKer_eq,
      stageKernel_symm H t y x]
    ring
  have hlt_sq : ‖RKHS.scalarKer (H t) y - RKHS.scalarKer (H t) x‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq]
    exact (le_abs_self _).trans_lt hy
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq

/-- Continuity of `z ↦ evalDecision H u z` when every stage kernel is jointly continuous. -/
theorem continuous_evalDecision_of_continuous_stageKernel [TopologicalSpace X]
    [∀ s, TopologicalSpace (W s)]
    (hk : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (u : ProductRKHS H r) :
    Continuous (evalDecision H u) := by
  have heq : evalDecision H u = evalAugmentedRule (toAugmentedRule H hk u) :=
    funext fun z ↦ (evalAugmentedRule_toAugmentedRule H hk u z).symm
  rw [heq]
  exact continuous_evalAugmentedRule _

/-- Pointwise evaluation bound under $K_t(\mathbf{z}_{0:t-1}, \mathbf{z}_{0:t-1}) \le \kappa^2$
(`Appendix B, Lemma 1`, lines 846–851). -/
theorem norm_evalDecision_le_of_kernel_sq_le {κ : ℝ} (hκ : 0 ≤ κ) {z : FullData X W}
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (u : ProductRKHS H r) :
    ‖evalDecision H u z‖ ≤ κ * ‖u‖ := by
  have hsq : ‖evalDecision H u z‖ ^ 2 ≤ (κ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hstage : ∀ t : Fin T,
        ‖evalDecision H u z t‖ ^ 2 ≤ κ ^ 2 * ∑ i : Fin (r t), ‖u t i‖ ^ 2 := fun t ↦ by
      rw [evalDecision_apply, EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin (r t), (evalStage H u t (prefixDataProj t z) i) ^ 2
          = ∑ i : Fin (r t), ⟪RKHS.scalarKer (H t) (prefixDataProj t z), u t i⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [evalStage_apply, RKHS.inner_scalarKer_left]
        _ ≤ ∑ i : Fin (r t),
              ‖RKHS.scalarKer (H t) (prefixDataProj t z)‖ ^ 2 * ‖u t i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcs := abs_real_inner_le_norm (RKHS.scalarKer (H t) (prefixDataProj t z)) (u t i)
            calc ⟪RKHS.scalarKer (H t) (prefixDataProj t z), u t i⟫_ℝ ^ 2
                ≤ (‖RKHS.scalarKer (H t) (prefixDataProj t z)‖ * ‖u t i‖) ^ 2 := by
                  simpa [Real.norm_eq_abs, sq_abs] using
                    pow_le_pow_left₀ (abs_nonneg _) hcs 2
              _ = ‖RKHS.scalarKer (H t) (prefixDataProj t z)‖ ^ 2 * ‖u t i‖ ^ 2 := mul_pow _ _ 2
        _ = stageKernel H t (prefixDataProj t z) (prefixDataProj t z) *
              ∑ i : Fin (r t), ‖u t i‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_scalarKer_sq]
        _ ≤ κ ^ 2 * ∑ i : Fin (r t), ‖u t i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hk t) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ t : Fin T, ‖evalDecision H u z t‖ ^ 2
        ≤ ∑ t : Fin T, κ ^ 2 * ∑ i : Fin (r t), ‖u t i‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ hstage t
      _ = κ ^ 2 * ∑ t : Fin T, ∑ i : Fin (r t), ‖u t i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (κ * ‖u‖) ^ 2 := by rw [← productRKHS_norm_sq, mul_pow]
  exact le_of_sq_le_sq hsq (mul_nonneg hκ (norm_nonneg u))

/-- **Lemma 1 (`\label{2norm}`, lines 839–852)**: under `Assumption1 H κ`,
$\|\mathbf{u}(\mathbf{z})\|_2 \le \kappa \|\mathbf{u}\|_{\mathcal{H}}$ for all
$\mathbf{z} \in \mathcal{Z}$ and $\mathbf{u} \in \mathcal{H}$. -/
theorem lemma1_twoNorm_bound [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    {κ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (z : FullData X W)
    (u : ProductRKHS H r) :
    ‖evalDecision H u z‖ ≤ κ * ‖u‖ :=
  norm_evalDecision_le_of_kernel_sq_le H hA1.1 (fun t ↦ hA1.2.2.2 t z) u

/-- Difference bound $\|\mathbf{u}(\mathbf{z}) - \mathbf{v}(\mathbf{z})\|_2 \le
\kappa \|\mathbf{u} - \mathbf{v}\|_{\mathcal{H}}$. -/
theorem norm_evalDecision_sub_le {κ : ℝ} (hκ : 0 ≤ κ) {z : FullData X W}
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (u v : ProductRKHS H r) :
    ‖evalDecision H u z - evalDecision H v z‖ ≤ κ * ‖u - v‖ := by
  rw [← evalDecision_sub]
  exact norm_evalDecision_le_of_kernel_sq_le H hκ hk (u - v)

/-- Literal-bound companion to Lemma 1: if $K_t(\mathbf{z}_{0:t-1}, \mathbf{z}_{0:t-1}) \le \kappa$
without squaring $\kappa$, then $\|\mathbf{u}(\mathbf{z})\|_2 \le \sqrt{\kappa}
\|\mathbf{u}\|_{\mathcal{H}}$. -/
theorem norm_evalDecision_le_sqrt_of_kernel_le {κ : ℝ} {z : FullData X W}
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ)
    (u : ProductRKHS H r) :
    ‖evalDecision H u z‖ ≤ √κ * ‖u‖ := by
  by_cases hκ : 0 ≤ κ
  · refine norm_evalDecision_le_of_kernel_sq_le H (Real.sqrt_nonneg κ) (fun t ↦ ?_) u
    rw [Real.sq_sqrt hκ]
    exact hk t
  · push Not at hκ
    rcases eq_or_ne T 0 with rfl | hT
    · have hu0 : evalDecision H u z = 0 := by ext t; exact Fin.elim0 t
      rw [hu0, norm_zero, Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
    · have ht0 : Fin T := ⟨0, Nat.pos_of_ne_zero hT⟩
      linarith [stageKernel_nonneg_diag H ht0 (prefixDataProj ht0 z), hk ht0]

end Lemma1AndKernelContinuity

section IntegrabilityAndLemma2

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Integrability of $z \mapsto L(\mathbf{u}(\mathbf{z}), \mathbf{z})$ under a probability measure
$\mu$ whenever $L(\cdot, z)$ is $C$-Lipschitz, stage kernels are continuous and $\kappa^2$-bounded,
$z \mapsto L(v, z)$ is measurable, and $z \mapsto L(0, z)$ is integrable. -/
theorem integrable_loss_evalDecision {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hκ : 0 ≤ κ)
    (hk_cont : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (hk_bdd : ∀ (t : Fin T) (z : FullData X W),
      stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (u : ProductRKHS H r) :
    Integrable (fun z ↦ L (evalDecision H u z) z) μ := by
  have hm : Measurable (fun z ↦ L (evalDecision H u z) z) :=
    (measurable_uncurry_loss_of_assumption2 hL2 hmeas).comp
      ((continuous_evalDecision_of_continuous_stageKernel H hk_cont u).measurable.prodMk
        measurable_id)
  have hdom : Integrable (fun z ↦ |L 0 z| + C * (κ * ‖u‖)) μ :=
    hL0.abs.add (integrable_const _)
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |L (evalDecision H u z) z| ≤ |L 0 z| + |L (evalDecision H u z) z - L 0 z| := by
    simpa [add_comm] using abs_add_le (L 0 z) (L (evalDecision H u z) z - L 0 z)
  have h2 : |L (evalDecision H u z) z - L 0 z| ≤ C * (κ * ‖u‖) := by
    have hl := hL2.2 z (evalDecision H u z) 0
    rw [sub_zero] at hl
    exact hl.trans
      (mul_le_mul_of_nonneg_left (norm_evalDecision_le_of_kernel_sq_le H hκ (fun t ↦ hk_bdd t z) u)
        hL2.1)
  exact h1.trans (add_le_add_right h2 _)

/-- Global $\kappa C$-Lipschitz continuity of `expectedLoss H L μ` on `ProductRKHS H r`. -/
theorem abs_expectedLoss_sub_le {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hκ : 0 ≤ κ)
    (hk_cont : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (hk_bdd : ∀ (t : Fin T) (z : FullData X W),
      stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (u v : ProductRKHS H r) :
    |expectedLoss H L μ u - expectedLoss H L μ v| ≤ κ * C * ‖u - v‖ := by
  have hint_u := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u
  have hint_v := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 v
  rw [expectedLoss_def, expectedLoss_def, ← integral_sub hint_u hint_v]
  calc |∫ z, (L (evalDecision H u z) z - L (evalDecision H v z) z) ∂μ|
      ≤ ∫ z, |L (evalDecision H u z) z - L (evalDecision H v z) z| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _z, (κ * C * ‖u - v‖) ∂μ := by
        refine integral_mono (hint_u.sub hint_v).abs (integrable_const _) fun z ↦ ?_
        calc |L (evalDecision H u z) z - L (evalDecision H v z) z|
            ≤ C * ‖evalDecision H u z - evalDecision H v z‖ := hL2.2 z _ _
          _ ≤ C * (κ * ‖u - v‖) :=
              mul_le_mul_of_nonneg_left
                (norm_evalDecision_sub_le H hκ (fun t ↦ hk_bdd t z) u v) hL2.1
          _ = κ * C * ‖u - v‖ := by ring
    _ = κ * C * ‖u - v‖ := by simp [Measure.real_def]

/-- Convexity of `expectedLoss H L μ` on `ProductRKHS H r`. -/
theorem convexOn_expectedLoss {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hκ : 0 ≤ κ)
    (hk_cont : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (hk_bdd : ∀ (t : Fin T) (z : FullData X W),
      stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ) :
    ConvexOn ℝ Set.univ (expectedLoss H L μ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hint_u := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u
  have hint_v := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 v
  have hint_av := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 (a • u + b • v)
  simp only [expectedLoss_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_u.const_mul a) (hint_v.const_mul b)]
  refine integral_mono hint_av ((hint_u.const_mul a).add (hint_v.const_mul b)) fun z ↦ ?_
  rw [evalDecision_add, evalDecision_smul, evalDecision_smul]
  have hc := (hL3 z).1.2 (x := evalDecision H u z) trivial (y := evalDecision H v z) trivial
    ha hb hab
  simpa only [smul_eq_mul] using hc

/-- Convexity of `regExpectedLoss H L μ lam` for `0 ≤ lam`. -/
theorem convexOn_regExpectedLoss {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hκ : 0 ≤ κ)
    (hk_cont : ∀ t, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2))
    (hk_bdd : ∀ (t : Fin T) (z : FullData X W),
      stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (regExpectedLoss H L μ lam) := by
  have hE := convexOn_expectedLoss H hκ hk_cont hk_bdd hL2 hL3 hmeas hL0
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [regExpectedLoss_def, smul_eq_mul]
  have hE_uv := hE.2 (x := u) trivial (y := v) trivial ha hb hab
  simp only [smul_eq_mul] at hE_uv
  have hnorm_uv : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hsq1 : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
          a * b * (‖u‖ - ‖v‖) ^ 2 := by
        linear_combination -(a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * hab
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha hb]
    exact hsq1.trans hsq2
  linarith [mul_le_mul_of_nonneg_left hnorm_uv (div_nonneg hlam zero_le_two)]

/-- **Existence and uniqueness of the population regularized minimizer $\mathbf{u}^\lambda \in
\mathcal{H}$**: under `Assumption1 H κ`, `Assumption2 L C`, `Assumption3 L`, and $\lambda > 0$,
`regExpectedLoss H L μ lam` admits a unique global minimizer on `ProductRKHS H r`. -/
theorem existsUnique_isMinOn_regExpectedLoss {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! u_lam : ProductRKHS H r, IsMinOn (regExpectedLoss H L μ lam) Set.univ u_lam := by
  let F := expectedLoss H L μ
  let J := regExpectedLoss H L μ lam
  have hJ_eq (w : ProductRKHS H r) : J w = F w + (lam / 2) * ‖w‖ ^ 2 :=
    regExpectedLoss_def H L μ lam w
  have hF_conv := convexOn_expectedLoss H hA1.1 hA1.2.1 hA1.2.2.2 hL2 hL3 hmeas hL0
  have hJ_bdd : BddBelow (Set.range J) := by
    refine ⟨F 0 - (κ * C) ^ 2 / (2 * lam), ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [hJ_eq u]
    have hlip := abs_expectedLoss_sub_le H hA1.1 hA1.2.1 hA1.2.2.2 hL2 hmeas hL0 u 0
    rw [sub_zero] at hlip
    have hFu : F 0 - κ * C * ‖u‖ ≤ F u := by linarith [(abs_le.mp hlip).1]
    have hquad : 0 ≤ (lam * ‖u‖ - κ * C) ^ 2 / (2 * lam) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have halg : F 0 - κ * C * ‖u‖ + (lam / 2) * ‖u‖ ^ 2 - (F 0 - (κ * C) ^ 2 / (2 * lam)) =
        (lam * ‖u‖ - κ * C) ^ 2 / (2 * lam) := by
      field_simp [hlam.ne']
      ring
    linarith
  let m : ℝ := ⨅ u : ProductRKHS H r, J u
  have hm_le (u : ProductRKHS H r) : m ≤ J u := ciInf_le hJ_bdd u
  have hstrong (u v : ProductRKHS H r) :
      (lam / 8) * ‖u - v‖ ^ 2 ≤ (J u - m) / 2 + (J v - m) / 2 := by
    have hmid_le : m ≤ J ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := hm_le _
    have hF_mid : F ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ≤ (1 / 2) * F u + (1 / 2) * F v := by
      simpa only [smul_eq_mul] using
        hF_conv.2 (x := u) trivial (y := v) trivial (by positivity) (by positivity) (by norm_num)
    have hpar := parallelogram_law_with_norm ℝ u v
    have hnorm_mid : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 = ‖u + v‖ ^ 2 / 4 := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hJ_eq ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v), hnorm_mid] at hmid_le
    have hJu := hJ_eq u
    have hJv := hJ_eq v
    nlinarith
  have hseq : ∀ k : ℕ, ∃ u : ProductRKHS H r, J u < m + 1 / ((k : ℝ) + 1) := fun k ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right m (by positivity))
  choose u_seq hu_seq using hseq
  have hcauchy : CauchySeq u_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < lam * ε ^ 2 / 8 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (lam * ε ^ 2 / 8))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_lt : J (u_seq j) - m < 1 / ((N : ℝ) + 1) := by
      have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
      linarith [hu_seq j]
    have hk_lt : J (u_seq k) - m < 1 / ((N : ℝ) + 1) := by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith [hu_seq k]
    have hN_inv : 1 / ((N : ℝ) + 1) < lam * ε ^ 2 / 8 := by
      have h1 : 1 / (lam * ε ^ 2 / 8) < (N : ℝ) + 1 := hN.trans (lt_add_one _)
      exact (div_lt_iff₀ (by positivity)).mpr
        (by simpa [div_eq_inv_mul, mul_comm] using (div_lt_iff₀ hpos).mp h1)
    have hst := hstrong (u_seq j) (u_seq k)
    have hsq_lt : (lam / 8) * ‖u_seq j - u_seq k‖ ^ 2 < (lam / 8) * ε ^ 2 := by linarith
    have hnorm_lt : ‖u_seq j - u_seq k‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (by positivity)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_lt
  obtain ⟨u_lam, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hJ_cont : Continuous J := by
    have hF_lip : LipschitzWith (Real.toNNReal (κ * C)) F := by
      refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hA1.1 hL2.1), dist_eq_norm]
      exact abs_expectedLoss_sub_le H hA1.1 hA1.2.1 hA1.2.2.2 hL2 hmeas hL0 u₁ u₂
    rw [show J = fun w ↦ F w + (lam / 2) * ‖w‖ ^ 2 from funext hJ_eq]
    exact hF_lip.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  have hJu_tend : Tendsto (fun k ↦ J (u_seq k)) atTop (𝓝 (J u_lam)) :=
    hJ_cont.continuousAt.tendsto.comp hu_tend
  have hm_tend : Tendsto (fun k ↦ J (u_seq k)) atTop (𝓝 m) := by
    have hupper : Tendsto (fun k : ℕ ↦ m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ hm_le (u_seq k)) (fun k ↦ (hu_seq k).le)
  have hJu_eq_m : J u_lam = m := tendsto_nhds_unique hJu_tend hm_tend
  refine ⟨u_lam, fun v _ ↦ by change J u_lam ≤ J v; rw [hJu_eq_m]; exact hm_le v, fun w hw ↦ ?_⟩
  have hJw_le : J w ≤ J u_lam := hw trivial
  have hJw_eq_m : J w = m := le_antisymm (hJw_le.trans_eq hJu_eq_m) (hm_le w)
  have h0 := hstrong w u_lam
  rw [hJw_eq_m, hJu_eq_m, sub_self, zero_div, add_zero] at h0
  have hsq_le : ‖w - u_lam‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right h0 (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (w - u_lam)])
    (norm_nonneg _)))

end IntegrabilityAndLemma2

section AppendixBLemmas2To5

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Scalar $(1 - \varepsilon)$-perturbation algebra underlying Lemma 2a (lines 870–877): if
$0 \le \kappa C \varepsilon a + \frac{\lambda}{2}((1 - \varepsilon)^2 - 1) a^2$ for all
$\varepsilon \in (0, 1)$, $0 \le a$, $0 \le \kappa C$, and $0 < \lambda$, then
$a \le \frac{\kappa C}{\lambda}$. -/
private lemma le_div_of_perturbation_ineq {a B lam : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hlam : 0 < lam)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 ≤ B * (ε * a) + (lam / 2) * (((1 - ε) ^ 2 - 1) * a ^ 2)) :
    a ≤ B / lam := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact div_nonneg hB hlam.le
  · by_contra hgt
    push Not at hgt
    have hdiff_pos : 0 < lam * a - B := by
      have := (div_lt_iff₀ hlam).mp hgt
      linarith
    let ε : ℝ := min (1 / 2) ((lam * a - B) / (lam * a))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hdiff_pos (by positivity))
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hε_le : ε ≤ (lam * a - B) / (lam * a) := min_le_right _ _
    have hmul : ε * (lam * a) ≤ lam * a - B := (le_div_iff₀ (by positivity)).mp hε_le
    have hineq := h ε hε_pos hε_lt1
    have hsimp : B * (ε * a) + (lam / 2) * (((1 - ε) ^ 2 - 1) * a ^ 2) =
        ε * a * (B - lam * a + (lam / 2) * ε * a) := by ring
    rw [hsimp] at hineq
    have hneg : B - lam * a + (lam / 2) * ε * a < 0 := by
      have : (lam / 2) * ε * a < ε * (lam * a) := by nlinarith
      linarith
    have hprod_neg : ε * a * (B - lam * a + (lam / 2) * ε * a) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hε_pos ha_pos) hneg
    linarith

/-- **Lemma 2a (Empirical minimizer bound, lines 869–877)**: any global minimizer
$\mathbf{u}^\lambda_{\mathcal{S}}$ of `regEmpiricalLoss H L S lam` satisfies
$\|\mathbf{u}^\lambda_{\mathcal{S}}\|_{\mathcal{H}} \le \frac{\kappa C}{\lambda}$. -/
theorem norm_le_of_isMinOn_regEmpiricalLoss {N : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {S : Fin N → FullData X W} {κ C lam : ℝ}
    (hκ : 0 ≤ κ)
    (hk : ∀ (t : Fin T) (n : Fin N),
      stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {u_S : ProductRKHS H r}
    (hmin : IsMinOn (regEmpiricalLoss H L S lam) Set.univ u_S) :
    ‖u_S‖ ≤ κ * C / lam := by
  refine le_div_of_perturbation_ineq (norm_nonneg u_S) (mul_nonneg hκ hL2.1) hlam
    fun ε hε0 hε1 ↦ ?_
  let u_hat : ProductRKHS H r := (1 - ε) • u_S
  have hopt : 0 ≤ regEmpiricalLoss H L S lam u_hat - regEmpiricalLoss H L S lam u_S :=
    sub_nonneg.mpr (hmin trivial)
  have hnorm_hat : ‖u_hat‖ ^ 2 = (1 - ε) ^ 2 * ‖u_S‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsub_norm : ‖u_hat - u_S‖ = ε * ‖u_S‖ := by
    have h1 : u_hat - u_S = (-ε) • u_S := by
      dsimp [u_hat]; rw [sub_smul, one_smul, sub_sub_cancel_left, ← neg_smul]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε0]
  have hloss_diff : (1 / (N : ℝ)) * ∑ n : Fin N, L (evalDecision H u_hat (S n)) (S n) -
      (1 / (N : ℝ)) * ∑ n : Fin N, L (evalDecision H u_S (S n)) (S n) ≤
      κ * C * (ε * ‖u_S‖) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_self]
      exact mul_nonneg (mul_nonneg hκ hL2.1) (mul_nonneg hε0.le (norm_nonneg u_S))
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsum : ∑ n : Fin N,
            (L (evalDecision H u_hat (S n)) (S n) - L (evalDecision H u_S (S n)) (S n)) ≤
          ∑ _n : Fin N, (κ * C * (ε * ‖u_S‖)) := by
        refine Finset.sum_le_sum fun n _ ↦ (le_abs_self _).trans ?_
        calc |L (evalDecision H u_hat (S n)) (S n) - L (evalDecision H u_S (S n)) (S n)|
            ≤ C * ‖evalDecision H u_hat (S n) - evalDecision H u_S (S n)‖ := hL2.2 _ _ _
          _ ≤ C * (κ * ‖u_hat - u_S‖) :=
              mul_le_mul_of_nonneg_left
                (norm_evalDecision_sub_le H hκ (fun t ↦ hk t n) u_hat u_S) hL2.1
          _ = κ * C * (ε * ‖u_S‖) := by rw [hsub_norm]; ring
      calc (1 / (N : ℝ)) * ∑ n : Fin N,
              (L (evalDecision H u_hat (S n)) (S n) - L (evalDecision H u_S (S n)) (S n))
          ≤ (1 / (N : ℝ)) * ∑ _n : Fin N, (κ * C * (ε * ‖u_S‖)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = κ * C * (ε * ‖u_S‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
  rw [regEmpiricalLoss_def, regEmpiricalLoss_def, hnorm_hat] at hopt
  linarith

/-- **Lemma 2a (`\label{lemma2a}`, lines 858–861)**: the population regularized minimizer
$\mathbf{u}^\lambda$ of `regExpectedLoss H L μ lam` satisfies
$\|\mathbf{u}^\lambda\|_{\mathcal{H}} \le \frac{\kappa C}{\lambda}$. -/
theorem lemma2a_minimizer_norm_le [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) {u_lam : ProductRKHS H r}
    (hmin : IsMinOn (regExpectedLoss H L μ lam) Set.univ u_lam) :
    ‖u_lam‖ ≤ κ * C / lam := by
  refine le_div_of_perturbation_ineq (norm_nonneg u_lam) (mul_nonneg hA1.1 hL2.1) hlam
    fun ε hε0 _hε1 ↦ ?_
  let u_hat : ProductRKHS H r := (1 - ε) • u_lam
  have hopt : 0 ≤ regExpectedLoss H L μ lam u_hat - regExpectedLoss H L μ lam u_lam :=
    sub_nonneg.mpr (hmin trivial)
  have hnorm_hat : ‖u_hat‖ ^ 2 = (1 - ε) ^ 2 * ‖u_lam‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hsub_norm : ‖u_hat - u_lam‖ = ε * ‖u_lam‖ := by
    have h1 : u_hat - u_lam = (-ε) • u_lam := by
      dsimp [u_hat]; rw [sub_smul, one_smul, sub_sub_cancel_left, ← neg_smul]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε0]
  have hlip := abs_expectedLoss_sub_le H hA1.1 hA1.2.1 hA1.2.2.2 hL2 hmeas hL0 u_hat u_lam
  rw [hsub_norm] at hlip
  have hE_diff : expectedLoss H L μ u_hat - expectedLoss H L μ u_lam ≤ κ * C * (ε * ‖u_lam‖) :=
    (le_abs_self _).trans hlip
  rw [regExpectedLoss_def, regExpectedLoss_def, hnorm_hat] at hopt
  linarith

/-- Hilbert norm bound $\|\nabla_{\mathbf{u}} L(\mathbf{u}(\mathbf{z}), \mathbf{z})\|_{\mathcal{H}}
\le \kappa C$ under $K_t \le \kappa^2$ and `Assumption2 L C` (`\eqref{grad_computation}`,
line 884). -/
theorem norm_lossFuncGrad_le {L : DecisionVec T r → FullData X W → ℝ} {κ C : ℝ}
    (hκ : 0 ≤ κ) {z : FullData X W}
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (u : ProductRKHS H r) :
    ‖lossFuncGrad H L z u‖ ≤ κ * C := by
  rw [lossFuncGrad_def]
  have h1 := norm_fullGradAtom_le_of_kernel_le H
    (gradient (fun v ↦ L v z) (evalDecision H u z)) z (sq_nonneg κ) hk
  rw [Real.sqrt_sq hκ] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (norm_gradient_le_of_assumption2 hL2 z (evalDecision H u z)) hκ)

/-- One-step norm preservation of `smokStep` when $0 \le \eta \le 1 / \lambda$ (lines 881–887). -/
theorem norm_smokStep_u_le {L : DecisionVec T r → FullData X W → ℝ} {κ C lam η ε : ℝ}
    (hκ : 0 ≤ κ) {z : FullData X W}
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) (hη0 : 0 ≤ η) (hη1 : η * lam ≤ 1)
    {it : SMOKIterate X W H r} (hit : ‖it.u‖ ≤ κ * C / lam) :
    ‖(smokStep H L lam η ε it z).u‖ ≤ κ * C / lam := by
  rw [smokStep_u_eq_komp]
  calc ‖komp H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z])‖
      ≤ ‖fsgdStep H L lam η it.u z‖ := norm_komp_le H _ _ _
    _ = ‖(1 - η * lam) • it.u - η • lossFuncGrad H L z it.u‖ := by rw [fsgdStep_def]
    _ ≤ ‖(1 - η * lam) • it.u‖ + ‖η • lossFuncGrad H L z it.u‖ := norm_sub_le _ _
    _ = (1 - η * lam) * ‖it.u‖ + η * ‖lossFuncGrad H L z it.u‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1),
          Real.norm_of_nonneg hη0]
    _ ≤ (1 - η * lam) * (κ * C / lam) + η * (κ * C) :=
        add_le_add (mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr hη1))
          (mul_le_mul_of_nonneg_left (norm_lossFuncGrad_le H hκ hk hL2 it.u) hη0)
    _ = κ * C / lam := by
        field_simp [hlam.ne']
        ring

/-- **Lemma 2b (`\label{lemma2b}`, lines 862–866 & 879–889)**: if $\|\mathbf{u}^0\|_{\mathcal{H}}
\le \frac{\kappa C}{\lambda}$ and $0 \le \eta_n \le \frac{1}{\lambda}$ for all $n$, then
$\|\mathbf{u}^k\|_{\mathcal{H}} \le \frac{\kappa C}{\lambda}$ for all $k \in \mathrm{Fin}\;(N + 1)$.
-/
theorem lemma2b_iterate_norm_le {N : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {κ C lam : ℝ} (hκ : 0 ≤ κ) {S : Fin N → FullData X W}
    (hk : ∀ (t : Fin T) (n : Fin N),
      stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {η ε : Fin N → ℝ}
    (hη0 : ∀ n, 0 ≤ η n) (hη1 : ∀ n, η n * lam ≤ 1)
    {it₀ : SMOKIterate X W H r} (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) (k : Fin (N + 1)) :
    ‖smokIterate H L lam η ε it₀ S k‖ ≤ κ * C / lam := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
      simpa using hit₀
  | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_lt_succ hm
      change ‖smokIterate H L lam η ε it₀ S (⟨m, hm'⟩ : Fin N).succ‖ ≤ κ * C / lam
      rw [smokIterate_succ]
      refine norm_smokStep_u_le H hκ (fun t ↦ hk t ⟨m, hm'⟩) hL2 hlam (hη0 _) (hη1 _) ?_
      rw [← smokIterate_def]
      exact ih (Nat.lt_succ_of_lt hm')

/-- **Lemma 3 (Pointwise bound, lines 899–905)**: for any $\mathbf{u} \in \mathcal{H}$ with
$\|\mathbf{u}\|_{\mathcal{H}} \le \frac{\kappa C}{\lambda}$,
$\|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u})\|_{\mathcal{H}}^2 \le 4 \kappa^2 C^2$. -/
theorem norm_regStochasticGrad_sq_le {L : DecisionVec T r → FullData X W → ℝ}
    {κ C lam : ℝ} (hκ : 0 ≤ κ) {z : FullData X W}
    (hk : ∀ t : Fin T, stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {u : ProductRKHS H r}
    (hu : ‖u‖ ≤ κ * C / lam) :
    ‖regStochasticGrad H L z lam u‖ ^ 2 ≤ 4 * κ ^ 2 * C ^ 2 := by
  rw [regStochasticGrad_def]
  have hpar := parallelogram_law_with_norm ℝ (lossFuncGrad H L z u) (lam • u)
  have h2le : ‖lossFuncGrad H L z u + lam • u‖ ^ 2 ≤
      2 * (‖lossFuncGrad H L z u‖ ^ 2 + ‖lam • u‖ ^ 2) := by
    linarith [sq_nonneg ‖lossFuncGrad H L z u - lam • u‖]
  have hg_sq : ‖lossFuncGrad H L z u‖ ^ 2 ≤ κ ^ 2 * C ^ 2 := by
    calc ‖lossFuncGrad H L z u‖ ^ 2
        ≤ (κ * C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_lossFuncGrad_le H hκ hk hL2 u) 2
      _ = κ ^ 2 * C ^ 2 := mul_pow κ C 2
  have hu_sq : ‖lam • u‖ ^ 2 ≤ κ ^ 2 * C ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have hlu : lam * ‖u‖ ≤ κ * C := by
      have := mul_le_mul_of_nonneg_left hu hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    calc (lam * ‖u‖) ^ 2
        ≤ (κ * C) ^ 2 := pow_le_pow_left₀ (by positivity) hlu 2
      _ = κ ^ 2 * C ^ 2 := mul_pow κ C 2
  linarith

/-- Scalar measurability of
$z \mapsto \|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u})\|_{\mathcal{H}}^2$ under `Assumption1 H κ`,
`Assumption3 L`, and measurable $z \mapsto L(v, z)$. -/
theorem measurable_norm_regStochasticGrad_sq [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    {L : DecisionVec T r → FullData X W → ℝ} {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (lam : ℝ) (u : ProductRKHS H r) :
    Measurable (fun z ↦ ‖regStochasticGrad H L z lam u‖ ^ 2) := by
  let g_fn : FullData X W → DecisionVec T r :=
    fun z ↦ gradient (fun v ↦ L v z) (evalDecision H u z)
  have hg_meas : Measurable g_fn :=
    (measurable_uncurry_gradient_of_assumptions hL3 hmeas).comp
      ((continuous_evalDecision_of_continuous_stageKernel H hA1.2.1 u).measurable.prodMk
        measurable_id)
  have hexp : (fun z ↦ ‖regStochasticGrad H L z lam u‖ ^ 2) =
      fun z ↦ (∑ t : Fin T,
          stageKernel H t (prefixDataProj t z) (prefixDataProj t z) * ‖g_fn z t‖ ^ 2) +
        2 * (lam * ⟪g_fn z, evalDecision H u z⟫_ℝ) + ‖lam • u‖ ^ 2 := by
    funext z
    rw [regStochasticGrad_def, norm_add_sq_real, lossFuncGrad_def, norm_fullGradAtom_sq,
      inner_smul_right, inner_fullGradAtom_left]
  rw [hexp]
  have hsum_meas : Measurable (fun z : FullData X W ↦ ∑ t : Fin T,
      stageKernel H t (prefixDataProj t z) (prefixDataProj t z) * ‖g_fn z t‖ ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hk_m : Measurable (fun z : FullData X W ↦
        stageKernel H t (prefixDataProj t z) (prefixDataProj t z)) :=
      ((hA1.2.1 t).comp
        ((continuous_prefixDataProj t).prodMk (continuous_prefixDataProj t))).measurable
    have hgt_m : Measurable (fun z : FullData X W ↦ ‖g_fn z t‖ ^ 2) :=
      ((continuous_norm.pow 2).comp
        (PiLp.continuous_apply 2 (fun s ↦ EuclideanSpace ℝ (Fin (r s))) t)).measurable.comp hg_meas
    exact hk_m.mul hgt_m
  have hinner_meas : Measurable (fun z : FullData X W ↦ ⟪g_fn z, evalDecision H u z⟫_ℝ) := by
    rw [show (fun z ↦ ⟪g_fn z, evalDecision H u z⟫_ℝ) =
        fun z ↦ ∑ t : Fin T, ∑ i : Fin (r t), g_fn z t i * evalDecision H u z t i from
      funext fun z ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]]
    refine Finset.measurable_sum Finset.univ fun t _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hproj : Continuous (fun v : DecisionVec T r ↦ v t i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (r t) ↦ ℝ) i).comp
        (PiLp.continuous_apply 2 (fun s ↦ EuclideanSpace ℝ (Fin (r s))) t)
    exact (hproj.measurable.comp hg_meas).mul
      ((hproj.comp (continuous_evalDecision_of_continuous_stageKernel H hA1.2.1 u)).measurable)
  exact (hsum_meas.add (measurable_const.mul (measurable_const.mul hinner_meas))).add
    measurable_const

/-- Integrability of $z \mapsto \|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u})\|_{\mathcal{H}}^2$
under a probability measure $\mu$ (preventing junk-integral vacuity in Lemma 3). -/
theorem integrable_norm_regStochasticGrad_sq [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hlam : 0 < lam) {u : ProductRKHS H r} (hu : ‖u‖ ≤ κ * C / lam) :
    Integrable (fun z ↦ ‖regStochasticGrad H L z lam u‖ ^ 2) μ := by
  have hm := measurable_norm_regStochasticGrad_sq H hA1 hL3 hmeas lam u
  refine (integrable_const (4 * κ ^ 2 * C ^ 2)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_regStochasticGrad_sq_le H hA1.1 (fun t ↦ hA1.2.2.2 t z) hL2 hlam hu

/-- **Lemma 3 (`\label{lemma_grad_bound}`, lines 890–907)**: under `Assumption1 H κ`,
`Assumption2 L C`, `Assumption3 L`, and $\|\mathbf{u}\|_{\mathcal{H}} \le \frac{\kappa C}{\lambda}$,
$\mathbb{E}_{\mathbf{z} \sim \mu}[\|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u})\|_{\mathcal{H}}^2]
\le 4 \kappa^2 C^2$. -/
theorem lemma3_expected_grad_sq_le [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hlam : 0 < lam) {u : ProductRKHS H r} (hu : ‖u‖ ≤ κ * C / lam) :
    (∫ z, ‖regStochasticGrad H L z lam u‖ ^ 2 ∂μ) ≤ 4 * κ ^ 2 * C ^ 2 := by
  have hint := integrable_norm_regStochasticGrad_sq (μ := μ) H hA1 hL2 hL3 hmeas hlam hu
  calc (∫ z, ‖regStochasticGrad H L z lam u‖ ^ 2 ∂μ)
      ≤ ∫ _z, (4 * κ ^ 2 * C ^ 2) ∂μ :=
        integral_mono hint (integrable_const _) fun z ↦
          norm_regStochasticGrad_sq_le H hA1.1 (fun t ↦ hA1.2.2.2 t z) hL2 hlam hu
    _ = 4 * κ ^ 2 * C ^ 2 := by simp [Measure.real_def]

/-- **Lemma 4 (Single-step form, lines 908–926)**: when `it.MemSpan H`,
$0 < \eta$, and $0 \le \varepsilon$, the projected gradient discrepancy is bounded by
$\|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n) -
\tilde{\nabla}_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n)\|_{\mathcal{H}} \le \frac{\varepsilon}{\eta}$.
-/
theorem norm_regStochasticGrad_sub_projectedGrad_le
    (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    {it : SMOKIterate X W H r} (hit : it.MemSpan H) (z : FullData X W) :
    ‖regStochasticGrad H L z lam it.u - projectedGrad H L lam η ε it z‖ ≤ ε / η := by
  let u_tilde := fsgdStep H L lam η it.u z
  have hu_mem : u_tilde ∈ dictListSpan (r := r) H (it.dict ++ [z]) :=
    fsgdStep_mem_dictListSpan_append H L lam η ((SMOKIterate.memSpan_iff H it).mp hit) z
  have hkomp : ‖u_tilde - (smokStep H L lam η ε it z).u‖ ≤ ε := by
    rw [smokStep_u_eq_komp]
    exact norm_sub_komp_le H hε hu_mem
  have hdiff : regStochasticGrad H L z lam it.u - projectedGrad H L lam η ε it z =
      (1 / η) • ((smokStep H L lam η ε it z).u - u_tilde) := by
    rw [projectedGrad_def]
    have hft : u_tilde = it.u - η • regStochasticGrad H L z lam it.u :=
      (sub_smul_regStochasticGrad_eq_fsgdStep H L lam η it.u z).symm
    simp only [hft, smul_sub, smul_smul, one_div_mul_cancel hη.ne', one_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hkomp (inv_nonneg.mpr hη.le)

/-- **Lemma 4 (`\label{lemma4}`, lines 908–926)** along a SMOK trajectory initialized with
`hit₀ : it₀.MemSpan H`. -/
theorem lemma4_projected_grad_error_le {N : ℕ}
    (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ) {η ε : Fin N → ℝ}
    {it₀ : SMOKIterate X W H r} (hit₀ : it₀.MemSpan H) (S : Fin N → FullData X W)
    (n : Fin N) (hη : 0 < η n) (hε : 0 ≤ ε n) :
    ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) -
      projectedGrad H L lam (η n) (ε n) (smokIterateSeq H L lam η ε it₀ S n.castSucc) (S n)‖ ≤
      ε n / η n := by
  rw [smokIterate_def]
  exact norm_regStochasticGrad_sub_projectedGrad_le H L lam hη hε
    (smokIterateSeq_memSpan H L lam η ε hit₀ S n.castSucc) (S n)

/-- One-step iterate drift bound $\|\mathbf{u}^{n+1} - \mathbf{u}^n\|_{\mathcal{H}} \le
2 \kappa C \eta_n + \varepsilon_n$ under
$\|\mathbf{u}^n\|_{\mathcal{H}} \le \frac{\kappa C}{\lambda}$. -/
theorem norm_smokIterate_succ_sub_le {N : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {κ C lam : ℝ} (hκ : 0 ≤ κ)
    {S : Fin N → FullData X W}
    (hk : ∀ (t : Fin T) (n : Fin N),
      stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {η ε : Fin N → ℝ}
    {it₀ : SMOKIterate X W H r} (hit₀ : it₀.MemSpan H) (n : Fin N)
    (hη : 0 < η n) (hε : 0 ≤ ε n)
    (hun : ‖smokIterate H L lam η ε it₀ S n.castSucc‖ ≤ κ * C / lam) :
    ‖smokIterate H L lam η ε it₀ S n.succ - smokIterate H L lam η ε it₀ S n.castSucc‖ ≤
      2 * κ * C * η n + ε n := by
  set u_n := smokIterate H L lam η ε it₀ S n.castSucc
  set it_n := smokIterateSeq H L lam η ε it₀ S n.castSucc
  set g_n := regStochasticGrad H L (S n) lam u_n
  set pg_n := projectedGrad H L lam (η n) (ε n) it_n (S n)
  have hstep : smokIterate H L lam η ε it₀ S n.succ - u_n = -(η n • pg_n) := by
    rw [smokIterate_succ, smokStep_u_eq_sub_projectedGrad H L lam hη.ne', ← smokIterate_def]
    abel
  have hpg_le : ‖pg_n‖ ≤ 2 * κ * C + ε n / η n := by
    have htri : ‖pg_n‖ ≤ ‖g_n‖ + ‖g_n - pg_n‖ := by
      have := norm_sub_le g_n (g_n - pg_n)
      simpa only [sub_sub_cancel] using this
    have hg_le : ‖g_n‖ ≤ 2 * κ * C := by
      have hsq := norm_regStochasticGrad_sq_le H hκ (fun t ↦ hk t n) hL2 hlam hun
      have hsq' : ‖g_n‖ ^ 2 ≤ (2 * κ * C) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq' (mul_nonneg (mul_nonneg zero_le_two hκ) hL2.1)
    have herr := lemma4_projected_grad_error_le H L lam hit₀ S n hη hε
    linarith
  rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
  calc η n * ‖pg_n‖
      ≤ η n * (2 * κ * C + ε n / η n) := mul_le_mul_of_nonneg_left hpg_le hη.le
    _ = 2 * κ * C * η n + ε n := by field_simp [hη.ne']

/-- First-order convexity inequality on `regStochasticLoss` (`Appendix B`, line 960): under
`Assumption3 L` and $\lambda \ge 0$,
$E^\lambda_n(\mathbf{u}) - E^\lambda_n(\mathbf{v}) \le
\langle \mathbf{u} - \mathbf{v},\; \nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}) \rangle$. -/
theorem regStochasticLoss_sub_le_inner_grad {L : DecisionVec T r → FullData X W → ℝ}
    (hL3 : Assumption3 L) {lam : ℝ} (hlam : 0 ≤ lam) (z : FullData X W)
    (u v : ProductRKHS H r) :
    regStochasticLoss H L z lam u - regStochasticLoss H L z lam v ≤
      ⟪u - v, regStochasticGrad H L z lam u⟫_ℝ := by
  have hconv_L := ConvexOn.inner_gradient_sub_le (hL3 z).1 ((hL3 z).2 (evalDecision H u z))
    (evalDecision H v z)
  have hinner_L : ⟪u - v, lossFuncGrad H L z u⟫_ℝ =
      -⟪gradient (fun w ↦ L w z) (evalDecision H u z),
        evalDecision H v z - evalDecision H u z⟫_ℝ := by
    rw [real_inner_comm, lossFuncGrad_def, inner_fullGradAtom_left, evalDecision_sub,
      ← inner_neg_right, neg_sub]
  have hinner_reg : (lam / 2) * ‖u‖ ^ 2 - (lam / 2) * ‖v‖ ^ 2 ≤ ⟪u - v, lam • u⟫_ℝ := by
    have hsub_sq := norm_sub_sq_real u v
    have hexp : ⟪u - v, lam • u⟫_ℝ = lam * ‖u‖ ^ 2 - lam * ⟪u, v⟫_ℝ := by
      rw [inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    rw [hexp]
    have hnn : 0 ≤ (lam / 2) * ‖u - v‖ ^ 2 :=
      mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg _)
    nlinarith
  rw [regStochasticLoss_def, regStochasticLoss_def, regStochasticGrad_def, inner_add_right]
  linarith

/-- **Lemma 5 (`\label{lemma3}`, `\eqref{eq_lemma5}`, lines 927–972)**: under `Assumption3 L`,
$\lambda \ge 0$, `hit₀ : it₀.MemSpan H`, $\eta_n > 0$, and $\varepsilon_n \ge 0$, for every
$\mathbf{u} \in \mathcal{H}$,
$$E^\lambda_n(\mathbf{u}^n) - E^\lambda_n(\mathbf{u}) \le
\frac{1}{2\eta_n}\big(\|\mathbf{u}^n - \mathbf{u}\|_{\mathcal{H}}^2 -
\|\mathbf{u}^{n+1} - \mathbf{u}\|_{\mathcal{H}}^2\big) +
\eta_n \|\nabla_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n)\|_{\mathcal{H}}^2 +
\frac{\varepsilon_n}{\eta_n} \|\mathbf{u}^n - \mathbf{u}\|_{\mathcal{H}} +
\frac{\varepsilon_n^2}{\eta_n}.$$ -/
theorem lemma5_stochastic_regret_step {N : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} (hL3 : Assumption3 L) {lam : ℝ} (hlam : 0 ≤ lam)
    {η ε : Fin N → ℝ} {it₀ : SMOKIterate X W H r} (hit₀ : it₀.MemSpan H)
    (S : Fin N → FullData X W) (n : Fin N) (hη : 0 < η n) (hε : 0 ≤ ε n)
    (u : ProductRKHS H r) :
    regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) -
        regStochasticLoss H L (S n) lam u ≤
      (1 / (2 * η n)) *
        (‖smokIterate H L lam η ε it₀ S n.castSucc - u‖ ^ 2 -
          ‖smokIterate H L lam η ε it₀ S n.succ - u‖ ^ 2) +
      η n * ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
      (ε n / η n) * ‖smokIterate H L lam η ε it₀ S n.castSucc - u‖ +
      (ε n) ^ 2 / η n := by
  set u_n := smokIterate H L lam η ε it₀ S n.castSucc
  set u_next := smokIterate H L lam η ε it₀ S n.succ
  set g_n := regStochasticGrad H L (S n) lam u_n
  set pg_n := projectedGrad H L lam (η n) (ε n)
    (smokIterateSeq H L lam η ε it₀ S n.castSucc) (S n)
  have hstep : u_next - u = (u_n - u) - η n • pg_n := by
    change smokIterate H L lam η ε it₀ S n.succ - u = _
    rw [smokIterate_succ, smokStep_u_eq_sub_projectedGrad H L lam hη.ne', ← smokIterate_def]
    abel
  have hnorm_exp : ‖u_next - u‖ ^ 2 =
      ‖u_n - u‖ ^ 2 - 2 * η n * ⟪u_n - u, g_n⟫_ℝ -
        2 * η n * ⟪u_n - u, pg_n - g_n⟫_ℝ + (η n) ^ 2 * ‖pg_n‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    have hsplit_inner : ⟪u_n - u, pg_n⟫_ℝ = ⟪u_n - u, g_n⟫_ℝ + ⟪u_n - u, pg_n - g_n⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit_inner]
    ring
  have herr := lemma4_projected_grad_error_le H L lam hit₀ S n hη hε
  have hcs : |⟪u_n - u, pg_n - g_n⟫_ℝ| ≤ (ε n / η n) * ‖u_n - u‖ := by
    calc |⟪u_n - u, pg_n - g_n⟫_ℝ|
        ≤ ‖u_n - u‖ * ‖pg_n - g_n‖ := abs_real_inner_le_norm _ _
      _ = ‖g_n - pg_n‖ * ‖u_n - u‖ := by rw [norm_sub_rev pg_n g_n, mul_comm]
      _ ≤ (ε n / η n) * ‖u_n - u‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
  have hpg_sq : ‖pg_n‖ ^ 2 ≤ 2 * (ε n / η n) ^ 2 + 2 * ‖g_n‖ ^ 2 := by
    have hpar := parallelogram_law_with_norm ℝ (pg_n - g_n) g_n
    have hsum : pg_n - g_n + g_n = pg_n := sub_add_cancel pg_n g_n
    rw [hsum] at hpar
    have h2le : ‖pg_n‖ ^ 2 ≤ 2 * (‖pg_n - g_n‖ ^ 2 + ‖g_n‖ ^ 2) := by
      linarith [sq_nonneg ‖pg_n - g_n - g_n‖]
    have herr_sq : ‖pg_n - g_n‖ ^ 2 ≤ (ε n / η n) ^ 2 := by
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) herr 2
    linarith
  have hconv := regStochasticLoss_sub_le_inner_grad H hL3 hlam (S n) u_n u
  have hneg_cs : -(ε n / η n * ‖u_n - u‖) ≤ ⟪u_n - u, pg_n - g_n⟫_ℝ :=
    (abs_le.mp hcs).1
  have hmul_2η : 2 * η n * (regStochasticLoss H L (S n) lam u_n -
      regStochasticLoss H L (S n) lam u) ≤
      (‖u_n - u‖ ^ 2 - ‖u_next - u‖ ^ 2) +
        2 * (η n) ^ 2 * ‖g_n‖ ^ 2 + 2 * ε n * ‖u_n - u‖ + 2 * (ε n) ^ 2 := by
    have h1 : 2 * η n * ⟪u_n - u, g_n⟫_ℝ ≤
        (‖u_n - u‖ ^ 2 - ‖u_next - u‖ ^ 2) +
          2 * η n * ((ε n / η n) * ‖u_n - u‖) + (η n) ^ 2 * ‖pg_n‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hneg_cs (show 0 ≤ 2 * η n by positivity)
      linarith
    have h2 : 2 * η n * ((ε n / η n) * ‖u_n - u‖) = 2 * ε n * ‖u_n - u‖ := by
      field_simp [hη.ne']
    have h3 : (η n) ^ 2 * ‖pg_n‖ ^ 2 ≤ 2 * (ε n) ^ 2 + 2 * (η n) ^ 2 * ‖g_n‖ ^ 2 := by
      calc (η n) ^ 2 * ‖pg_n‖ ^ 2
          ≤ (η n) ^ 2 * (2 * (ε n / η n) ^ 2 + 2 * ‖g_n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpg_sq (sq_nonneg _)
        _ = 2 * (ε n) ^ 2 + 2 * (η n) ^ 2 * ‖g_n‖ ^ 2 := by
            rw [div_pow]
            field_simp [hη.ne']
    have h4 := mul_le_mul_of_nonneg_left hconv (show 0 ≤ 2 * η n by positivity)
    linarith
  have hdiv := (le_div_iff₀ (show 0 < 2 * η n by positivity)).mpr
    (by simpa [mul_comm (2 * η n)] using hmul_2η)
  refine hdiv.trans_eq ?_
  field_simp [hη.ne']

end AppendixBLemmas2To5

end Papers.arxiv_2303_06515
