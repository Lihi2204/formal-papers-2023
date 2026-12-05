module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Chen, Liliaokeawawa Cothren, Jorge
   Cortes, Emiliano Dall'Anese, "Online Regulation of Dynamical Systems to Solutions of
   Constrained Optimization Problems", arXiv:2311.18020 (v2), https://arxiv.org/abs/2311.18020.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18020.Defs

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Optimization.NonlinearProgramming.CRCQ

/-!
# Regularity, Forward Invariance, and Equilibrium–KKT Equivalence (`arXiv:2311.18020v2`)

Core structural properties of the approximate projected gradient controller $F_\beta(x, u)$ and
the interconnected closed-loop system $\dot{z} = F(z, w)$ from Section III-A, Section III-B,
and Section IV of Chen, Cothren, Cortés, and Dall'Anese (`arXiv:2311.18020v2`):

1. **Local and uniform Lipschitz continuity (`Proposition 3.2`)**: under controller feasibility
   (`HasControllerFeasibility`), local Lipschitz continuity of $J_\gamma$, and the polyhedral QP
   constraint qualification (`HasControllerCQ`, combining MFCQ and CRCQ on active barrier
   constraints), $F_\beta(x, u)$ is locally Lipschitz near every
   $(x_0, u_0) \in \mathcal{X} \times \mathcal{U}_c$
   (`safeGradientController_locallyLipschitzOn_prod`), yielding:
   - `(i)` uniform Lipschitz continuity of $u \mapsto F_\beta(h(u, w), u)$ on compact
     $\mathcal{U}_c$ (`safeGradientController_steadyState_lipschitzOn_Uc`);
   - `(ii)` local Lipschitz continuity of $x \mapsto F_\beta(x, u)$ on $\mathcal{X}$ for each
     $u \in \mathcal{U}_c$ (`safeGradientController_locallyLipschitzOn_left`);
   - `(iii)` local Lipschitz continuity of $u \mapsto F_\beta(x, u)$ on $\mathcal{U}_c$ for each
     $x \in \tilde{\mathcal{X}} \subseteq \mathcal{X}$
     (`safeGradientController_locallyLipschitzOn_right`) and a uniform Lipschitz bound in $x$
     across any compact $\tilde{\mathcal{X}} \subseteq \mathcal{X}$
     (`safeGradientController_uniform_lipschitz_x`).
2. **Forward invariance of $\mathcal{U}_c$ (`Proposition 3.1`)**: via Nagumo's viability theorem
   (`ODE.nagumo_viability`) and locally Lipschitz ODE uniqueness
   (`ODE.eqOn_Icc_of_locallyLipschitzOn`), the interconnected closed-loop trajectories keep
   $u(t) \in \mathcal{U}_c$ for all $t \ge t_0$ (`forwardInvariant_Uc`).
3. **Equilibrium–KKT equivalence (`Proposition 3.4`)**: via Hilbert projection characterization
   (`GameTheory.eq_hilbertProjection_iff`) and Farkas's lemma
   (`Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg`), $u^* \in \mathcal{U}_c$ admits KKT
   multipliers for the target steady-state optimization problem if and only if $(h(u^*, w), u^*)$
   is an equilibrium of the interconnected system (`exists_kkt_iff_isEquilibrium`).

## Main declarations

* `Papers.«arxiv-2311.18020».HasControllerCQ`,
  `Papers.«arxiv-2311.18020».safeGradientController_locallyLipschitzOn_prod`.
* `Papers.«arxiv-2311.18020».safeGradientController_steadyState_lipschitzOn_Uc`,
  `Papers.«arxiv-2311.18020».safeGradientController_locallyLipschitzOn_left`,
  `Papers.«arxiv-2311.18020».safeGradientController_locallyLipschitzOn_right`,
  `Papers.«arxiv-2311.18020».safeGradientController_uniform_lipschitz_x`.
* `Papers.«arxiv-2311.18020».forwardInvariant_Uc`.
* `Papers.«arxiv-2311.18020».exists_kkt_iff_isEquilibrium`.

## Source correspondence

* `main_final.tex`:
  - Proposition 3.2 (`\label{LipschitzofF}`, proof item `(b)`):
    `HasControllerCQ`, `safeGradientController_locallyLipschitzOn_prod`,
    `safeGradientController_steadyState_lipschitzOn_Uc`,
    `safeGradientController_locallyLipschitzOn_left`,
    `safeGradientController_locallyLipschitzOn_right`,
    `safeGradientController_uniform_lipschitz_x`.
  - Proposition 3.1 (`\label{forward-invariant-Uc-proposition}`, proof item `(a)`):
    `forwardInvariant_Uc`.
  - Proposition 3.4 (`\label{prop:equivalence}`):
    `exists_kkt_iff_isEquilibrium`.
  - Assumption 5 (`\label{as:feasibility}`): in `v2`, feasibility (`HasControllerFeasibility`) is
    stated together with MFCQ and the constant-rank condition (`HasControllerCQ` and `hmfcq`).
    See `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2311_18020

/-! ### 1. Proposition 3.2: Local and Uniform Lipschitz Regularity of $F_\beta$ -/

private noncomputable def ctrlMap {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) :=
  safeGradientController ss prob β z.1 z.2

private noncomputable def cbfConstraintNormal {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u))
    (k : Fin p ⊕ Fin m) : EuclideanSpace ℝ (Fin n_u) :=
  Sum.elim
    (fun j : Fin p ↦
      ContinuousLinearMap.adjoint (jacobianH ss z.2) (gradient (fun y ↦ prob.ℓ y j) z.1))
    (fun i : Fin m ↦ gradient (fun v ↦ prob.γ v i) z.2) k

private noncomputable def cbfConstraintRhs {n n_u p m : ℕ}
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u))
    (k : Fin p ⊕ Fin m) : ℝ :=
  Sum.elim (fun j : Fin p ↦ -β * prob.ℓ z.1 j) (fun i : Fin m ↦ -β * prob.γ z.2 i) k

private lemma fderiv_coord_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {g : E → EuclideanSpace ℝ (Fin q)} (hg : ContDiff ℝ 1 g)
    (x v : E) (j : Fin q) :
    fderiv ℝ (fun y ↦ g y j) x v = fderiv ℝ g x v j := by
  have hd : HasFDerivAt ((EuclideanSpace.proj j) ∘ g)
      ((EuclideanSpace.proj j).comp (fderiv ℝ g x)) x :=
    (EuclideanSpace.proj j).hasFDerivAt.comp x
      ((hg.differentiable one_ne_zero x).hasFDerivAt)
  exact congrArg (fun f : E →L[ℝ] ℝ ↦ f v) hd.fderiv

private lemma mem_cbfConstraintSet_iff {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u θ : EuclideanSpace ℝ (Fin n_u)) :
    θ ∈ cbfConstraintSet ss prob β x u ↔
      ∀ k : Fin p ⊕ Fin m,
        ⟪cbfConstraintNormal ss prob (x, u) k, θ⟫_ℝ ≤ cbfConstraintRhs prob β (x, u) k := by
  have hmem : θ ∈ cbfConstraintSet ss prob β x u ↔
      (∀ j : Fin p, fderiv ℝ prob.ℓ x (jacobianH ss u θ) j ≤ -β * prob.ℓ x j) ∧
      (∀ i : Fin m, fderiv ℝ prob.γ u θ i ≤ -β * prob.γ u i) := Iff.rfl
  rw [hmem]
  simp only [Sum.forall, cbfConstraintNormal, cbfConstraintRhs, Sum.elim_inl, Sum.elim_inr]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun i ↦ ?_)
  · rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
      fderiv_coord_apply prob.contDiff_ℓ]
  · rw [inner_gradient_left, fderiv_coord_apply prob.contDiff_γ]

/-- Polyhedral QP constraint qualification (MFCQ + CRCQ) at `(x, u)` around
$\xi_0 = F_\beta(x, u)$ for the linear barrier system of `cbfConstraintSet`. -/
def HasControllerCQ {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) : Prop :=
  let ξ₀ := safeGradientController ss prob β x u
  (∃ dir : EuclideanSpace ℝ (Fin n_u),
    ∀ k : Fin p ⊕ Fin m,
      ⟪cbfConstraintNormal ss prob (x, u) k, ξ₀⟫_ℝ = cbfConstraintRhs prob β (x, u) k →
      ⟪cbfConstraintNormal ss prob (x, u) k, dir⟫_ℝ < 0) ∧
  (∀ I : Finset (Fin p ⊕ Fin m),
    (∀ k ∈ I, ⟪cbfConstraintNormal ss prob (x, u) k, ξ₀⟫_ℝ = cbfConstraintRhs prob β (x, u) k) →
    ∀ᶠ z in 𝓝 (x, u),
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun k : I ↦ cbfConstraintNormal ss prob z k.1))) =
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun k : I ↦ cbfConstraintNormal ss prob (x, u) k.1))))

private lemma locallyLipschitzOn_mul_clm_apply {E A B : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Set E} (hS : IsOpen S) {T : E → A →L[ℝ] B} {v : E → A}
    (hT : LocallyLipschitzOn S T) (hv : LocallyLipschitzOn S v) :
    LocallyLipschitzOn S (fun z ↦ T z (v z)) := by
  intro z₀ hz₀
  obtain ⟨L₁, t₁, ht₁, hL₁⟩ := hT hz₀
  obtain ⟨L₂, t₂, ht₂, hL₂⟩ := hv hz₀
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp ht₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp ht₂
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hz₀)
  let r : ℝ := min (min r₁ r₂) (r₃ / 2)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (half_pos hr₃)
  have hsub₃ : Metric.closedBall z₀ r ⊆ S :=
    (Metric.closedBall_subset_ball (by linarith [min_le_right (min r₁ r₂) (r₃ / 2)])).trans hball₃
  have hsub₁ : Metric.ball z₀ r ⊆ t₁ := fun z hz ↦ hball₁
    ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz,
     hsub₃ (Metric.ball_subset_closedBall hz)⟩
  have hsub₂ : Metric.ball z₀ r ⊆ t₂ := fun z hz ↦ hball₂
    ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz,
     hsub₃ (Metric.ball_subset_closedBall hz)⟩
  have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn ((hT.mono hsub₃).continuousOn)
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn ((hv.mono hsub₃).continuousOn)
  let L : ℝ≥0 := ⟨max M₁ 0 * L₂ + L₁ * max M₂ 0, by positivity⟩
  have hL_coe : (L : ℝ) = max M₁ 0 * L₂ + L₁ * max M₂ 0 := rfl
  refine ⟨L, Metric.ball z₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hx_cb : x ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hx
  have hy_cb : y ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hy
  have hsplit : T x (v x) - T y (v y) = T x (v x - v y) + (T x - T y) (v y) := by
    simp [map_sub, sub_apply]
  calc ‖T x (v x) - T y (v y)‖
      ≤ ‖T x (v x - v y)‖ + ‖(T x - T y) (v y)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖T x‖ * ‖v x - v y‖ + ‖T x - T y‖ * ‖v y‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ max M₁ 0 * (L₂ * ‖x - y‖) + (L₁ * ‖x - y‖) * max M₂ 0 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul ((hM₁ x hx_cb).trans (le_max_left _ _))
            (by simpa [dist_eq_norm] using hL₂.dist_le_mul x (hsub₂ hx) y (hsub₂ hy))
            (norm_nonneg _) (le_max_right _ _)
        · exact mul_le_mul
            (by simpa [dist_eq_norm] using hL₁.dist_le_mul x (hsub₁ hx) y (hsub₁ hy))
            ((hM₂ y hy_cb).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    _ = (L : ℝ) * ‖x - y‖ := by rw [hL_coe]; ring

private lemma locallyLipschitzOn_gradient_vec_coord {q₁ q₂ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin q₁))}
    {g : EuclideanSpace ℝ (Fin q₁) → EuclideanSpace ℝ (Fin q₂)}
    (hg : ContDiff ℝ 1 g) (hgLip : LocallyLipschitzOn S (fun x ↦ fderiv ℝ g x)) (j : Fin q₂) :
    LocallyLipschitzOn S (fun x ↦ gradient (fun y ↦ g y j) x) := by
  intro x₀ hx₀
  obtain ⟨L, t, ht, hL⟩ := hgLip hx₀
  refine ⟨L, t, ht, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hgrad : gradient (fun y ↦ g y j) x - gradient (fun y ↦ g y j) y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q₁))).symm
        ((EuclideanSpace.proj j).comp (fderiv ℝ g x - fderiv ℝ g y)) := by
    simp only [gradient, ← map_sub]
    congr 1
    ext v
    simp only [sub_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, fderiv_coord_apply hg]
    rfl
  rw [hgrad, LinearIsometryEquiv.norm_map]
  have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa [one_mul] using PiLp.norm_apply_le w j
  calc ‖(EuclideanSpace.proj j).comp (fderiv ℝ g x - fderiv ℝ g y)‖
      ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ *
          ‖fderiv ℝ g x - fderiv ℝ g y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul hproj (by simpa [dist_eq_norm] using hL.dist_le_mul x hx y hy)
          (norm_nonneg _) zero_le_one
    _ = (L : ℝ) * ‖x - y‖ := one_mul _

private lemma locallyLipschitzOn_comp {α β γ : Type*} [MetricSpace α]
    [MetricSpace β] [MetricSpace γ] {s : Set α} {t : Set β}
    {g : β → γ} {f : α → β} (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f)
    (hst : Set.MapsTo f s t) : LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨Lg, ug, hug, hLg⟩ := hg (hst hx)
  obtain ⟨Lf, uf, huf, hLf⟩ := hf hx
  obtain ⟨vg, hvg_open, hfx_vg, hvg_sub⟩ := mem_nhdsWithin.mp hug
  have hpre : f ⁻¹' vg ∈ 𝓝[s] x :=
    (hf.continuousOn x hx).preimage_mem_nhdsWithin (hvg_open.mem_nhds hfx_vg)
  refine ⟨Lg * Lf, s ∩ (uf ∩ f ⁻¹' vg), inter_mem self_mem_nhdsWithin (inter_mem huf hpre),
    hLg.comp (hLf.mono (Set.inter_subset_right.trans Set.inter_subset_left))
      fun _ hy ↦ hvg_sub ⟨hy.2.2, hst hy.1⟩⟩

private lemma locallyLipschitzOn_univ_of {α β : Type*} [MetricSpace α]
    [MetricSpace β] {f : α → β} (hf : LocallyLipschitz f) :
    LocallyLipschitzOn Set.univ f := fun x _ ↦ by
  obtain ⟨K, t, ht, hK⟩ := hf x
  exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

private lemma locallyLipschitzOn_const_mul {α : Type*} [MetricSpace α]
    {s : Set α} (c : ℝ) {f : α → ℝ} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun x ↦ c * f x) := fun x hx ↦ by
  obtain ⟨K, t, ht, hK⟩ := hf hx
  let Lc : ℝ≥0 := ⟨|c|, abs_nonneg c⟩ * K
  have hLc : (Lc : ℝ) = |c| * K := rfl
  refine ⟨Lc, t, ht, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul, hLc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hK.dist_le_mul a ha b hb)
    (abs_nonneg c)

private lemma locallyLipschitzOn_cbf_data {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (hγLip : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ prob.γ u))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ plant.X)
    {u₀ : EuclideanSpace ℝ (Fin n_u)} (hu₀ : u₀ ∈ plant.U) :
    ∃ r₀ > 0, ∃ L₀ : ℝ, 0 ≤ L₀ ∧
      Metric.ball (x₀, u₀) r₀ ⊆ plant.X ×ˢ plant.U ∧
      (∀ z₁ ∈ Metric.ball (x₀, u₀) r₀, ∀ z₂ ∈ Metric.ball (x₀, u₀) r₀,
        ‖nominalDescentDir ss prob z₁.1 z₁.2 - nominalDescentDir ss prob z₂.1 z₂.2‖ ≤
          L₀ * ‖z₁ - z₂‖) ∧
      (∀ k, ∀ z₁ ∈ Metric.ball (x₀, u₀) r₀, ∀ z₂ ∈ Metric.ball (x₀, u₀) r₀,
        ‖cbfConstraintNormal ss prob z₁ k - cbfConstraintNormal ss prob z₂ k‖ ≤
          L₀ * ‖z₁ - z₂‖) ∧
      (∀ k, ∀ z₁ ∈ Metric.ball (x₀, u₀) r₀, ∀ z₂ ∈ Metric.ball (x₀, u₀) r₀,
        |cbfConstraintRhs prob β z₁ k - cbfConstraintRhs prob β z₂ k| ≤
          L₀ * ‖z₁ - z₂‖) := by
  let S := plant.X ×ˢ plant.U
  have hS : IsOpen S := plant.isOpen_X.prod plant.isOpen_U
  have hz₀ : (x₀, u₀) ∈ S := ⟨hx₀, hu₀⟩
  have hfst : LocallyLipschitzOn S
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦ z.1) :=
    fun _ _ ↦ ⟨1, S, self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]
      exact le_max_left _ _⟩
  have hsnd : LocallyLipschitzOn S
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦ z.2) :=
    fun _ _ ↦ ⟨1, S, self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]
      exact le_max_right _ _⟩
  have hadj : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n_u) ↦ ContinuousLinearMap.adjoint (jacobianH ss z.2)) := by
    have h1 : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n_u) ↦ jacobianH ss z.2) :=
      locallyLipschitzOn_comp ss.locallyLipschitzOn_jac hsnd (fun _ hz ↦ hz.2)
    intro z hz
    obtain ⟨L, t, ht, hL⟩ := h1 hz
    refine ⟨L, t, ht, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa [dist_eq_norm] using hL.dist_le_mul a ha b hb
  have hvLip : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n_u) ↦ nominalDescentDir ss prob z.1 z.2) := by
    have hφ : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n_u) ↦ gradient prob.φ z.2) :=
      locallyLipschitzOn_comp (g := gradient prob.φ)
        (locallyLipschitzOn_univ_of prob.locallyLipschitz_grad_φ) hsnd
        (fun _ _ ↦ Set.mem_univ _)
    have hψ : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n_u) ↦ gradient prob.ψ z.1) :=
      locallyLipschitzOn_comp (g := gradient prob.ψ)
        (locallyLipschitzOn_univ_of prob.locallyLipschitz_grad_ψ) hfst
        (fun _ _ ↦ Set.mem_univ _)
    exact (hφ.add (locallyLipschitzOn_mul_clm_apply hS hadj hψ)).neg
  have hCLip : ∀ k : Fin p ⊕ Fin m,
      LocallyLipschitzOn S (fun z ↦ cbfConstraintNormal ss prob z k) := fun k ↦ by
    cases k with
    | inl j =>
      have hℓj : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n_u) ↦ gradient (fun y ↦ prob.ℓ y j) z.1) :=
        locallyLipschitzOn_comp (g := fun x ↦ gradient (fun y ↦ prob.ℓ y j) x)
          (locallyLipschitzOn_gradient_vec_coord prob.contDiff_ℓ
            (locallyLipschitzOn_univ_of prob.locallyLipschitz_jac_ℓ) j) hfst
          (fun _ _ ↦ Set.mem_univ _)
      simpa [cbfConstraintNormal] using locallyLipschitzOn_mul_clm_apply hS hadj hℓj
    | inr i =>
      have hγi : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n_u) ↦ gradient (fun v ↦ prob.γ v i) z.2) :=
        locallyLipschitzOn_comp (g := fun v ↦ gradient (fun y ↦ prob.γ y i) v)
          (locallyLipschitzOn_gradient_vec_coord prob.contDiff_γ hγLip i) hsnd
          (fun _ hz ↦ hz.2)
      simpa [cbfConstraintNormal] using hγi
  have hdLip : ∀ k : Fin p ⊕ Fin m,
      LocallyLipschitzOn S (fun z ↦ cbfConstraintRhs prob β z k) := fun k ↦ by
    cases k with
    | inl j =>
      have hℓ_glob : LocallyLipschitz (fun y ↦ prob.ℓ y j) :=
        (EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
          prob.contDiff_ℓ.locallyLipschitz
      have hℓ : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n_u) ↦ prob.ℓ z.1 j) :=
        locallyLipschitzOn_comp (locallyLipschitzOn_univ_of hℓ_glob) hfst
          (fun _ _ ↦ Set.mem_univ _)
      simpa [cbfConstraintRhs] using locallyLipschitzOn_const_mul (-β) hℓ
    | inr i =>
      have hγ_glob : LocallyLipschitz (fun v ↦ prob.γ v i) :=
        (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
          prob.contDiff_γ.locallyLipschitz
      have hγ : LocallyLipschitzOn S (fun z : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n_u) ↦ prob.γ z.2 i) :=
        locallyLipschitzOn_comp (locallyLipschitzOn_univ_of hγ_glob) hsnd
          (fun _ _ ↦ Set.mem_univ _)
      simpa [cbfConstraintRhs] using locallyLipschitzOn_const_mul (-β) hγ
  obtain ⟨rS, hrS, hballS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hz₀)
  obtain ⟨Lv, tv, htv, hLv⟩ := hvLip hz₀
  obtain ⟨rv, hrv, hballv⟩ := Metric.mem_nhdsWithin_iff.mp htv
  have hC_ex : ∀ k : Fin p ⊕ Fin m, ∃ rk > 0, ∃ Lk : ℝ≥0,
      LipschitzOnWith Lk (fun z ↦ cbfConstraintNormal ss prob z k)
        (Metric.ball (x₀, u₀) rk ∩ S) := fun k ↦ by
    obtain ⟨Lk, tk, htk, hLk⟩ := hCLip k hz₀
    obtain ⟨rk, hrk, hballk⟩ := Metric.mem_nhdsWithin_iff.mp htk
    exact ⟨rk, hrk, Lk, hLk.mono hballk⟩
  have hd_ex : ∀ k : Fin p ⊕ Fin m, ∃ rk > 0, ∃ Lk : ℝ≥0,
      LipschitzOnWith Lk (fun z ↦ cbfConstraintRhs prob β z k)
        (Metric.ball (x₀, u₀) rk ∩ S) := fun k ↦ by
    obtain ⟨Lk, tk, htk, hLk⟩ := hdLip k hz₀
    obtain ⟨rk, hrk, hballk⟩ := Metric.mem_nhdsWithin_iff.mp htk
    exact ⟨rk, hrk, Lk, hLk.mono hballk⟩
  choose rC hrC LC hLC using hC_ex
  choose rd hrd Ld hLd using hd_ex
  let rC_min : ℝ := Finset.univ.fold min 1 rC
  let rd_min : ℝ := Finset.univ.fold min 1 rd
  have hrC_min : 0 < rC_min :=
    (Finset.lt_fold_min (0 : ℝ)).mpr ⟨zero_lt_one, fun k _ ↦ hrC k⟩
  have hrd_min : 0 < rd_min :=
    (Finset.lt_fold_min (0 : ℝ)).mpr ⟨zero_lt_one, fun k _ ↦ hrd k⟩
  let r₀ : ℝ := min (min rS rv) (min rC_min rd_min)
  have hr₀ : 0 < r₀ := lt_min (lt_min hrS hrv) (lt_min hrC_min hrd_min)
  have hball_sub_S : Metric.ball (x₀, u₀) r₀ ⊆ S :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hballS
  let LC_max : ℝ≥0 := Finset.univ.sup LC
  let Ld_max : ℝ≥0 := Finset.univ.sup Ld
  let L₀ : ℝ := max (Lv : ℝ) (max (LC_max : ℝ) (Ld_max : ℝ))
  refine ⟨r₀, hr₀, L₀, le_trans Lv.coe_nonneg (le_max_left _ _), hball_sub_S,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun k z₁ hz₁ z₂ hz₂ ↦ ?_, fun k z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hz₁v : z₁ ∈ tv := hballv ⟨Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_right _ _)) hz₁, hball_sub_S hz₁⟩
    have hz₂v : z₂ ∈ tv := hballv ⟨Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_right _ _)) hz₂, hball_sub_S hz₂⟩
    have h1 := hLv.dist_le_mul z₁ hz₁v z₂ hz₂v
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hrk : r₀ ≤ rC k := (min_le_right _ _).trans ((min_le_left _ _).trans
      ((Finset.fold_min_le (rC k)).mpr (Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩)))
    have h1 := (hLC k).dist_le_mul z₁ ⟨Metric.ball_subset_ball hrk hz₁, hball_sub_S hz₁⟩
      z₂ ⟨Metric.ball_subset_ball hrk hz₂, hball_sub_S hz₂⟩
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hLk : (LC k : ℝ) ≤ L₀ := le_trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ k)))
      ((le_max_left _ _).trans (le_max_right _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right hLk (norm_nonneg _))
  · have hrk : r₀ ≤ rd k := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((Finset.fold_min_le (rd k)).mpr (Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩)))
    have h1 := (hLd k).dist_le_mul z₁ ⟨Metric.ball_subset_ball hrk hz₁, hball_sub_S hz₁⟩
      z₂ ⟨Metric.ball_subset_ball hrk hz₂, hball_sub_S hz₂⟩
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hLk : (Ld k : ℝ) ≤ L₀ := le_trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ k)))
      ((le_max_right _ _).trans (le_max_right _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right hLk (norm_nonneg _))

private lemma exists_locallyLipschitz_ineqProjection {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n_u p m : ℕ}
    (v : X → EuclideanSpace ℝ (Fin n_u))
    (C : X → Fin p ⊕ Fin m → EuclideanSpace ℝ (Fin n_u))
    (d : X → Fin p ⊕ Fin m → ℝ)
    {z₀ : X} {r₀ L₀ : ℝ} (hr₀ : 0 < r₀) (hL₀ : 0 ≤ L₀)
    (hvLip : ∀ x ∈ Metric.ball z₀ r₀, ∀ y ∈ Metric.ball z₀ r₀, ‖v x - v y‖ ≤ L₀ * ‖x - y‖)
    (hCLip : ∀ j, ∀ x ∈ Metric.ball z₀ r₀, ∀ y ∈ Metric.ball z₀ r₀, ‖C x j - C y j‖ ≤ L₀ * ‖x - y‖)
    (hdLip : ∀ j, ∀ x ∈ Metric.ball z₀ r₀, ∀ y ∈ Metric.ball z₀ r₀, |d x j - d y j| ≤ L₀ * ‖x - y‖)
    {ξ₀ : EuclideanSpace ℝ (Fin n_u)}
    (hξ₀_feas : ∀ j, ⟪C z₀ j, ξ₀⟫_ℝ ≤ d z₀ j)
    (hξ₀_proj : ∀ ξ : EuclideanSpace ℝ (Fin n_u), (∀ j, ⟪C z₀ j, ξ⟫_ℝ ≤ d z₀ j) →
      ⟪v z₀ - ξ₀, ξ - ξ₀⟫_ℝ ≤ 0)
    (hSlater : ∃ dir : EuclideanSpace ℝ (Fin n_u), ∀ j, ⟪C z₀ j, ξ₀⟫_ℝ = d z₀ j →
      ⟪C z₀ j, dir⟫_ℝ < 0)
    (hCRCQ : ∀ I : Finset (Fin p ⊕ Fin m), (∀ j ∈ I, ⟪C z₀ j, ξ₀⟫_ℝ = d z₀ j) →
      ∀ᶠ x in 𝓝 z₀,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : I ↦ C x j.1))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : I ↦ C z₀ j.1)))) :
    ∃ r > 0, ∃ L : ℝ≥0, ∃ P : X → EuclideanSpace ℝ (Fin n_u),
      (∀ x ∈ Metric.ball z₀ r,
        (∀ j, ⟪C x j, P x⟫_ℝ ≤ d x j) ∧
        (∀ ξ, (∀ j, ⟪C x j, ξ⟫_ℝ ≤ d x j) → ⟪v x - P x, ξ - P x⟫_ℝ ≤ 0)) ∧
      LipschitzOnWith L P (Metric.ball z₀ r) := by
  have hCRCQ' : ∀ I : Finset (Fin p ⊕ Fin m), (∀ j ∈ I, ⟪C z₀ j, ξ₀⟫_ℝ = d z₀ j) →
      ∀ᶠ x in 𝓝 z₀,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          Empty.elim (fun j : I ↦ C x j.1)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          Empty.elim (fun j : I ↦ C z₀ j.1)))) := by
    intro I hI
    have hrange : ∀ w, Set.range (Sum.elim
        (Empty.elim : Empty → EuclideanSpace ℝ (Fin n_u)) (fun j : I ↦ C w j.1)) =
        Set.range (fun j : I ↦ C w j.1) := fun w ↦ by ext y; simp
    filter_upwards [hCRCQ I hI] with x hx
    rw [hrange x, hrange z₀]
    exact hx
  obtain ⟨r, hr, L, hL, P, _, hP_spec, hP_lip⟩ :=
    PaperLib.Optimization.exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank
      (κEq := Empty) (κIneq := Fin p ⊕ Fin m)
      v (fun _ ↦ Empty.elim) (fun _ ↦ Empty.elim) C d
      hr₀ hL₀ hvLip (fun i ↦ i.elim) (fun i ↦ i.elim) hCLip hdLip
      linearIndependent_empty_type
      ⟨fun i ↦ i.elim, hξ₀_feas⟩
      (fun ξ _ hξ ↦ hξ₀_proj ξ hξ)
      ⟨hSlater.choose, fun i ↦ i.elim, hSlater.choose_spec⟩
      hCRCQ'
  refine ⟨r, hr, ⟨L, hL⟩, P, fun x hx ↦ ⟨(hP_spec x hx).1.2,
    fun ξ hξ ↦ (hP_spec x hx).2 ξ (fun i ↦ i.elim) hξ⟩,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hP_lip x hx y hy

/-- **Proposition 3.2 (joint local Lipschitz regularity)**: under controller feasibility
(`HasControllerFeasibility`), local Lipschitzness of $J_\gamma$, and the QP constraint
qualification (`HasControllerCQ`), the safe gradient controller $(x, u) \mapsto F_\beta(x, u)$ is
Lipschitz on an open ball around every $(x_0, u_0) \in \mathcal{X} \times \mathcal{U}_c$. -/
theorem safeGradientController_locallyLipschitzOn_prod {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (hγLip : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ prob.γ u))
    (hfeas : HasControllerFeasibility ss prob β)
    (hcq : ∀ x ∈ plant.X, ∀ u ∈ plant.Uc, HasControllerCQ ss prob β x u) :
    ∀ x₀ ∈ plant.X, ∀ u₀ ∈ plant.Uc,
      ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
            safeGradientController ss prob β z.1 z.2)
          (Metric.ball (x₀, u₀) r) := by
  intro x₀ hx₀ u₀ hu₀
  obtain ⟨r₀, hr₀, L₀, hL₀, _, hvLip, hCLip, hdLip⟩ :=
    locallyLipschitzOn_cbf_data ss prob β hγLip hx₀ (plant.Uc_subset_U hu₀)
  have hne₀ : (cbfConstraintSet ss prob β x₀ u₀).Nonempty := hfeas x₀ hx₀ u₀ hu₀
  have hctrl₀ : safeGradientController ss prob β x₀ u₀ = ctrlMap ss prob β (x₀, u₀) := rfl
  have hξ₀_proj_full : ctrlMap ss prob β (x₀, u₀) ∈ cbfConstraintSet ss prob β x₀ u₀ ∧
      ∀ y ∈ cbfConstraintSet ss prob β x₀ u₀,
        ⟪nominalDescentDir ss prob x₀ u₀ - ctrlMap ss prob β (x₀, u₀),
          y - ctrlMap ss prob β (x₀, u₀)⟫_ℝ ≤ 0 := by
    rw [← hctrl₀]
    exact (GameTheory.eq_hilbertProjection_iff hne₀
      (isClosed_cbfConstraintSet ss prob β x₀ u₀).isComplete
      (convex_cbfConstraintSet ss prob β x₀ u₀)).mp
      (safeGradientController_eq_hilbertProjection ss prob β hne₀)
  obtain ⟨hSlater, hCRCQ⟩ := hcq x₀ hx₀ u₀ hu₀
  obtain ⟨r, hr, L, P, hP_spec, hP_lip⟩ :=
    exists_locallyLipschitz_ineqProjection
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        nominalDescentDir ss prob z.1 z.2)
      (cbfConstraintNormal ss prob) (cbfConstraintRhs prob β)
      hr₀ hL₀ hvLip hCLip hdLip
      ((mem_cbfConstraintSet_iff ss prob β x₀ u₀ (ctrlMap ss prob β (x₀, u₀))).mp
        hξ₀_proj_full.1)
      (fun ξ hξ ↦ hξ₀_proj_full.2 ξ
        ((mem_cbfConstraintSet_iff ss prob β x₀ u₀ ξ).mpr hξ))
      hSlater hCRCQ
  have hP_eq : ∀ z ∈ Metric.ball (x₀, u₀) r, P z = ctrlMap ss prob β z := by
    intro z hz
    obtain ⟨hPz_ineq, hPz_var⟩ := hP_spec z hz
    have hPz_mem : P z ∈ cbfConstraintSet ss prob β z.1 z.2 :=
      (mem_cbfConstraintSet_iff ss prob β z.1 z.2 (P z)).mpr hPz_ineq
    have hne_z : (cbfConstraintSet ss prob β z.1 z.2).Nonempty := ⟨P z, hPz_mem⟩
    dsimp [ctrlMap]
    rw [safeGradientController_eq_hilbertProjection ss prob β hne_z]
    exact (GameTheory.eq_hilbertProjection_iff hne_z
      (isClosed_cbfConstraintSet ss prob β z.1 z.2).isComplete
      (convex_cbfConstraintSet ss prob β z.1 z.2)).mpr
      ⟨hPz_mem, fun ξ hξ ↦ hPz_var ξ
        ((mem_cbfConstraintSet_iff ss prob β z.1 z.2 ξ).mp hξ)⟩
  refine ⟨r, hr, L, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  change dist (ctrlMap ss prob β z₁) (ctrlMap ss prob β z₂) ≤ L * dist z₁ z₂
  rw [← hP_eq z₁ hz₁, ← hP_eq z₂ hz₂]
  exact hP_lip.dist_le_mul z₁ hz₁ z₂ hz₂

/-- **Proposition 3.2(i)**: for any $w \in \mathcal{W}$, $u \mapsto F_\beta(h(u, w), u)$ is
Lipschitz on the compact admissible input set $\mathcal{U}_c$ with some positive constant
$\ell_{F_u} > 0$. -/
theorem safeGradientController_steadyState_lipschitzOn_Uc {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (hγLip : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ prob.γ u))
    (hfeas : HasControllerFeasibility ss prob β)
    (hcq : ∀ x ∈ plant.X, ∀ u ∈ plant.Uc, HasControllerCQ ss prob β x u)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.W) :
    ∃ l_Fu : ℝ≥0, 0 < l_Fu ∧
      LipschitzOnWith l_Fu (fun u ↦ safeGradientController ss prob β (ss.h u w) u) plant.Uc := by
  let fU : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_u) :=
    fun u ↦ ctrlMap ss prob β (ss.h u w, u)
  have hloc : LocallyLipschitzOn plant.Uc fU := by
    intro u₀ hu₀
    have hx₀ : ss.h u₀ w ∈ plant.X := ss.mapsTo_X u₀ (plant.Uc_subset_U hu₀) w hw
    obtain ⟨r, hr, L, hL⟩ :=
      safeGradientController_locallyLipschitzOn_prod ss prob β hγLip hfeas hcq
        (ss.h u₀ w) hx₀ u₀ hu₀
    have hL' : LipschitzOnWith L (ctrlMap ss prob β) (Metric.ball (ss.h u₀ w, u₀) r) := hL
    have hh_loc : LocallyLipschitzOn plant.U (fun u ↦ ss.h u w) := by
      intro u₁ hu₁
      obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp (plant.isOpen_U.mem_nhds hu₁)
      let r₂ : ℝ := rU / 2
      have hr₂ : 0 < r₂ := half_pos hrU
      have hcb_sub : Metric.closedBall u₁ r₂ ⊆ plant.U :=
        (Metric.closedBall_subset_ball (half_lt_self hrU)).trans hballU
      have hder_cont : ContinuousOn (fun u ↦ fderiv ℝ ss.hu u) (Metric.closedBall u₁ r₂) :=
        (ss.locallyLipschitzOn_jac.mono hcb_sub).continuousOn
      obtain ⟨Mh, hMh⟩ := (isCompact_closedBall u₁ r₂).exists_bound_of_continuousOn hder_cont
      let Lh : ℝ≥0 := ⟨max Mh 0, le_max_right Mh 0⟩
      refine ⟨Lh, plant.U ∩ Metric.ball u₁ r₂,
        inter_mem_nhdsWithin _ (Metric.ball_mem_nhds u₁ hr₂),
        LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
      have heq : ∀ v, ss.h v w = ss.hu v + ss.hw w := fun v ↦ ss.h_eq_add v w
      rw [heq a, heq b, dist_add_right, dist_eq_norm, dist_eq_norm]
      refine (convex_ball u₁ r₂).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy ↦ ?_) (fun y hy ↦ (hMh y (Metric.ball_subset_closedBall hy)).trans
          (le_max_left Mh 0)) hb.2 ha.2
      exact ((ss.contDiffOn_hu.contDiffAt (plant.isOpen_U.mem_nhds
        (hcb_sub (Metric.ball_subset_closedBall hy)))).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    obtain ⟨Lh, th, hth, hLh⟩ := hh_loc (plant.Uc_subset_U hu₀)
    obtain ⟨rh, hrh, hballh⟩ := Metric.mem_nhdsWithin_iff.mp hth
    obtain ⟨rU, hrU, hballU⟩ :=
      Metric.mem_nhds_iff.mp (plant.isOpen_U.mem_nhds (plant.Uc_subset_U hu₀))
    let r₁ : ℝ := min (min rh rU) (r / ((Lh : ℝ) + 2))
    have hr₁ : 0 < r₁ :=
      lt_min (lt_min hrh hrU) (div_pos hr (by linarith [Lh.coe_nonneg]))
    let L₁ : ℝ≥0 := L * (Lh + 1)
    refine ⟨L₁, plant.Uc ∩ Metric.ball u₀ r₁,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds u₀ hr₁),
      LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hmem_ball : ∀ u ∈ Metric.ball u₀ r₁, (ss.h u w, u) ∈ Metric.ball (ss.h u₀ w, u₀) r := by
      intro u hu
      have hu_rh : u ∈ Metric.ball u₀ rh :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hu
      have hu_rU : u ∈ plant.U := hballU
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu)
      have hd_h : dist (ss.h u w) (ss.h u₀ w) ≤ (Lh : ℝ) * dist u u₀ :=
        hLh.dist_le_mul u (hballh ⟨hu_rh, hu_rU⟩) u₀
          (hballh ⟨Metric.mem_ball_self hrh, plant.Uc_subset_U hu₀⟩)
      rw [Metric.mem_ball] at hu
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hu.trans_le ((min_le_right _ _).trans
        (div_le_self hr.le (by linarith [Lh.coe_nonneg])))⟩
      calc dist (ss.h u w) (ss.h u₀ w)
          ≤ (Lh : ℝ) * dist u u₀ := hd_h
        _ ≤ (Lh : ℝ) * r₁ := mul_le_mul_of_nonneg_left hu.le Lh.coe_nonneg
        _ ≤ (Lh : ℝ) * (r / ((Lh : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) Lh.coe_nonneg
        _ < r := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith [Lh.coe_nonneg])]
            nlinarith [Lh.coe_nonneg]
    have hdist_pair : ∀ u₁ ∈ Metric.ball u₀ r₁, ∀ u₂ ∈ Metric.ball u₀ r₁,
        dist (ss.h u₁ w, u₁) (ss.h u₂ w, u₂) ≤ ((Lh : ℝ) + 1) * dist u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      have hu₁_th : u₁ ∈ th := hballh ⟨Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hu₁,
        hballU (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu₁)⟩
      have hu₂_th : u₂ ∈ th := hballh ⟨Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hu₂,
        hballU (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu₂)⟩
      rw [Prod.dist_eq, max_le_iff]
      exact ⟨(hLh.dist_le_mul u₁ hu₁_th u₂ hu₂_th).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg),
        le_mul_of_one_le_left dist_nonneg (by linarith [Lh.coe_nonneg])⟩
    dsimp only [fU]
    calc dist (ctrlMap ss prob β (ss.h u₁ w, u₁)) (ctrlMap ss prob β (ss.h u₂ w, u₂))
        ≤ (L : ℝ) * dist (ss.h u₁ w, u₁) (ss.h u₂ w, u₂) :=
          hL'.dist_le_mul (ss.h u₁ w, u₁) (hmem_ball u₁ hu₁.2) (ss.h u₂ w, u₂) (hmem_ball u₂ hu₂.2)
      _ ≤ (L : ℝ) * (((Lh : ℝ) + 1) * dist u₁ u₂) :=
          mul_le_mul_of_nonneg_left (hdist_pair u₁ hu₁.2 u₂ hu₂.2) L.coe_nonneg
      _ = (L₁ : ℝ) * dist u₁ u₂ := by dsimp [L₁]; ring
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact plant.isCompact_Uc
  exact ⟨L + 1, by positivity, hL.weaken (by simp)⟩

/-- **Proposition 3.2(ii)**: for any $u \in \mathcal{U}_c$, $x \mapsto F_\beta(x, u)$ is locally
Lipschitz on $\mathcal{X}$. -/
theorem safeGradientController_locallyLipschitzOn_left {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (hγLip : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ prob.γ u))
    (hfeas : HasControllerFeasibility ss prob β)
    (hcq : ∀ x ∈ plant.X, ∀ u ∈ plant.Uc, HasControllerCQ ss prob β x u)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc) :
    LocallyLipschitzOn plant.X (fun x ↦ safeGradientController ss prob β x u) := by
  intro x₀ hx₀
  obtain ⟨r, hr, L, hL⟩ :=
    safeGradientController_locallyLipschitzOn_prod ss prob β hγLip hfeas hcq x₀ hx₀ u hu
  have hL' : LipschitzOnWith L (ctrlMap ss prob β) (Metric.ball (x₀, u) r) := hL
  refine ⟨L, plant.X ∩ Metric.ball x₀ r,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x₀ hr),
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hmem : ∀ x ∈ Metric.ball x₀ r, (x, u) ∈ Metric.ball (x₀, u) r := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hx, by simpa using hr⟩
  have h1 := hL'.dist_le_mul (x₁, u) (hmem x₁ hx₁.2) (x₂, u) (hmem x₂ hx₂.2)
  simpa [Prod.dist_eq, ctrlMap] using h1

/-- **Proposition 3.2(iii) (local Lipschitzness in $u$)**: for any subset
$\tilde{\mathcal{X}} \subseteq \mathcal{X}$ and any $x \in \tilde{\mathcal{X}}$,
$u \mapsto F_\beta(x, u)$ is locally Lipschitz on $\mathcal{U}_c$. -/
theorem safeGradientController_locallyLipschitzOn_right {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (hγLip : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ prob.γ u))
    (hfeas : HasControllerFeasibility ss prob β)
    (hcq : ∀ x ∈ plant.X, ∀ u ∈ plant.Uc, HasControllerCQ ss prob β x u)
    {Xtilde : Set (EuclideanSpace ℝ (Fin n))} (hXtilde_sub : Xtilde ⊆ plant.X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Xtilde) :
    LocallyLipschitzOn plant.Uc (fun u ↦ safeGradientController ss prob β x u) := by
  intro u₀ hu₀
  obtain ⟨r, hr, L, hL⟩ :=
    safeGradientController_locallyLipschitzOn_prod ss prob β hγLip hfeas hcq
      x (hXtilde_sub hx) u₀ hu₀
  have hL' : LipschitzOnWith L (ctrlMap ss prob β) (Metric.ball (x, u₀) r) := hL
  refine ⟨L, plant.Uc ∩ Metric.ball u₀ r,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds u₀ hr),
    LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  have hmem : ∀ u ∈ Metric.ball u₀ r, (x, u) ∈ Metric.ball (x, u₀) r := fun u hu ↦ by
    rw [Metric.mem_ball] at hu
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hr, hu⟩
  have h1 := hL'.dist_le_mul (x, u₁) (hmem u₁ hu₁.2) (x, u₂) (hmem u₂ hu₂.2)
  simpa [Prod.dist_eq, ctrlMap] using h1

/-- **Proposition 3.2(iii) (uniform Lipschitz bound in $x$)**: for any compact subset
$\tilde{\mathcal{X}} \subseteq \mathcal{X}$, there exists $\ell_{F_x} > 0$ such that
$\|F_\beta(x, u) - F_\beta(h(u, w), u)\| \le \ell_{F_x} \|x - h(u, w)\|$ for all
$x \in \tilde{\mathcal{X}}$, $u \in \mathcal{U}_c$, and $w \in \mathcal{W}_c$ with
$h(u, w) \in \tilde{\mathcal{X}}$. -/
theorem safeGradientController_uniform_lipschitz_x {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ)
    (hγLip : LocallyLipschitzOn plant.U (fun u ↦ fderiv ℝ prob.γ u))
    (hfeas : HasControllerFeasibility ss prob β)
    (hcq : ∀ x ∈ plant.X, ∀ u ∈ plant.Uc, HasControllerCQ ss prob β x u)
    {Xtilde : Set (EuclideanSpace ℝ (Fin n))} (hXtilde_comp : IsCompact Xtilde)
    (hXtilde_sub : Xtilde ⊆ plant.X) :
    ∃ l_Fx : ℝ, 0 < l_Fx ∧
      ∀ x ∈ Xtilde, ∀ u ∈ plant.Uc, ∀ w ∈ plant.Wc, ss.h u w ∈ Xtilde →
        ‖safeGradientController ss prob β x u - safeGradientController ss prob β (ss.h u w) u‖ ≤
          l_Fx * ‖x - ss.h u w‖ := by
  let K := Xtilde ×ˢ plant.Uc
  have hloc : LocallyLipschitzOn K (ctrlMap ss prob β) := by
    intro z₀ hz₀
    obtain ⟨r, hr, L, hL⟩ :=
      safeGradientController_locallyLipschitzOn_prod ss prob β hγLip hfeas hcq
        z₀.1 (hXtilde_sub hz₀.1) z₀.2 hz₀.2
    exact ⟨L, K ∩ Metric.ball z₀ r,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hr), hL.mono inter_subset_right⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (hXtilde_comp.prod plant.isCompact_Uc)
  refine ⟨(L : ℝ) + 1, by linarith [L.coe_nonneg], fun x hx u hu w _ hh_mem ↦ ?_⟩
  have h1 := hL.dist_le_mul (x, u) ⟨hx, hu⟩ (ss.h u w, u) ⟨hh_mem, hu⟩
  rw [dist_eq_norm, Prod.dist_eq] at h1
  simp only [dist_self, dist_eq_norm, max_eq_left (norm_nonneg _)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-! ### 2. Proposition 3.1: Forward Invariance of $\mathcal{U}_c$ -/

private def clampIcc (T s : ℝ) : ℝ := max 0 (min T s)

private lemma clampIcc_mem_Icc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : clampIcc T s ∈ Icc 0 T :=
  ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩

private lemma clampIcc_of_mem_Icc {T s : ℝ} (hs : s ∈ Icc 0 T) : clampIcc T s = s := by
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

private lemma lipschitzWith_clampIcc (T : ℝ) : LipschitzWith 1 (clampIcc T) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  dsimp [clampIcc]
  have hs12 : s₁ - s₂ ≤ |s₁ - s₂| := le_abs_self (s₁ - s₂)
  have hs21 : s₂ - s₁ ≤ |s₁ - s₂| := by simpa [abs_sub_comm] using le_abs_self (s₂ - s₁)
  constructor
  · have h1 : min T s₂ ≤ min T s₁ + |s₁ - s₂| := by
      rcases le_total T s₁ with hTs | hTs
      · rw [min_eq_left hTs]
        exact (min_le_left T s₂).trans (le_add_of_nonneg_right (abs_nonneg _))
      · rw [min_eq_right hTs]
        exact (min_le_right T s₂).trans (by linarith)
    have h2 : max 0 (min T s₂) ≤ max 0 (min T s₁) + |s₁ - s₂| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min T s₁), abs_nonneg (s₁ - s₂)])
        (by linarith [le_max_right (0 : ℝ) (min T s₁)])
    linarith
  · have h1 : min T s₁ ≤ min T s₂ + |s₁ - s₂| := by
      rcases le_total T s₂ with hTs | hTs
      · rw [min_eq_left hTs]
        exact (min_le_left T s₁).trans (le_add_of_nonneg_right (abs_nonneg _))
      · rw [min_eq_right hTs]
        exact (min_le_right T s₁).trans (by linarith)
    have h2 : max 0 (min T s₁) ≤ max 0 (min T s₂) + |s₁ - s₂| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min T s₂), abs_nonneg (s₁ - s₂)])
        (by linarith [le_max_right (0 : ℝ) (min T s₂)])
    linarith

private lemma exists_global_lipschitz_extension_prod {n_u : ℕ}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin n_u))} (hK : IsCompact K)
    {g : ℝ × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_u)}
    (hg : LocallyLipschitzOn K g) :
    ∃ (Kg : ℝ≥0) (gExt : ℝ × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_u)),
      LipschitzWith Kg gExt ∧ EqOn g gExt K := by
  obtain ⟨Kg, hKg⟩ := hg.exists_lipschitzOnWith_of_compact hK
  obtain ⟨gExt, hgExt_lip, hgExt_eq⟩ := hKg.extend_finite_dimension
  exact ⟨lipschitzExtensionConstant (EuclideanSpace ℝ (Fin n_u)) * Kg, gExt, hgExt_lip, hgExt_eq⟩

private lemma tangentConeAt_of_mfcq_nonpos {n_u m : ℕ}
    {γ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin m)}
    (hγ : ContDiff ℝ 1 γ) {Uc : Set (EuclideanSpace ℝ (Fin n_u))}
    (hUc : Uc = {u | ∀ i : Fin m, γ u i ≤ 0})
    (hmfcq : ∀ u ∈ Uc, ∃ d : EuclideanSpace ℝ (Fin n_u),
      ∀ i : Fin m, γ u i = 0 → inner ℝ (gradient (fun v ↦ γ v i) u) d < 0)
    {s : ℝ} {v w : EuclideanSpace ℝ (Fin n_u)} (hv : v ∈ Uc)
    (hw : ∀ i : Fin m, γ v i = 0 → inner ℝ (gradient (fun y ↦ γ y i) v) w ≤ 0) :
    ((1 : ℝ), w) ∈ tangentConeAt ℝ≥0 (Set.univ ×ˢ Uc) (s, v) := by
  obtain ⟨d, hd⟩ := hmfcq v hv
  let wk : ℕ → EuclideanSpace ℝ (Fin n_u) := fun k ↦ w + ((1 : ℝ) / (k + 1 : ℝ)) • d
  have hwk_mem : ∀ k : ℕ, ((1 : ℝ), wk k) ∈ tangentConeAt ℝ≥0 (Set.univ ×ˢ Uc) (s, v) := by
    intro k
    have hε : 0 < (1 : ℝ) / (k + 1 : ℝ) := by positivity
    have hevt : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin m, γ (v + t • wk k) i ≤ 0 := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      have hline : HasDerivAt (fun t : ℝ ↦ γ (v + t • wk k) i)
          (inner ℝ (gradient (fun y ↦ γ y i) v) (wk k)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ v + t • wk k) (wk k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (wk k)).const_add v
        have h2 : HasFDerivAt ((EuclideanSpace.proj i) ∘ γ)
            ((EuclideanSpace.proj i).comp (fderiv ℝ γ v)) (v + (0 : ℝ) • wk k) := by
          simpa only [zero_smul, add_zero] using
            (EuclideanSpace.proj i).hasFDerivAt.comp v
              ((hγ.differentiable one_ne_zero v).hasFDerivAt)
        refine (h2.comp_hasDerivAt 0 h1).congr_deriv ?_
        rw [inner_gradient_left, fderiv_coord_apply hγ]
        rfl
      by_cases hi : γ v i = 0
      · have hneg : inner ℝ (gradient (fun y ↦ γ y i) v) (wk k) < 0 := by
          dsimp [wk]
          rw [inner_add_right, real_inner_smul_right]
          nlinarith [hw i hi, hd i hi]
        have hslope : Tendsto (fun t : ℝ ↦ (γ (v + t • wk k) i - γ v i) / t)
            (𝓝[>] 0) (𝓝 (inner ℝ (gradient (fun y ↦ γ y i) v) (wk k))) := by
          have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (ht : 0 < _) ↦ ne_of_gt ht
          have h0 := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left (nhdsWithin_mono 0 hsub)
          refine h0.congr' (Eventually.of_forall fun t ↦ ?_)
          simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
        filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht htpos
        rw [Set.mem_Ioi] at htpos
        rw [hi, sub_zero, div_lt_iff₀ htpos, zero_mul] at ht
        exact ht.le
      · have hlt : γ v i < 0 := lt_of_le_of_ne ((hUc ▸ hv) i) hi
        have hcont : ContinuousAt (fun t : ℝ ↦ γ (v + t • wk k) i) 0 := hline.continuousAt
        have h0 : (fun t : ℝ ↦ γ (v + t • wk k) i) 0 < 0 := by simpa using hlt
        filter_upwards [(hcont.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds]
          with t ht using ht.le
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hevt
    let hseq : ℕ → ℝ := fun n ↦ δ / (n + 2 : ℝ)
    have hh_pos : ∀ n, 0 < hseq n := fun _ ↦ by positivity
    have hh_lt : ∀ n, hseq n < δ := fun n ↦
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hh_tend : Tendsto hseq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
      simpa only [hseq, mul_zero, mul_one_div] using h1.const_mul δ
    rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
    refine ⟨hseq, fun n ↦ (s + hseq n, v + hseq n • wk k), hh_pos, hh_tend, fun n ↦ ?_, ?_⟩
    · refine ⟨Set.mem_univ _, ?_⟩
      rw [hUc]
      refine hδ_prop ⟨?_, Set.mem_Ioi.mpr (hh_pos n)⟩
      simpa [Real.dist_eq, abs_of_pos (hh_pos n)] using hh_lt n
    · have hslope_eq : (fun n ↦ (hseq n)⁻¹ • ((s + hseq n, v + hseq n • wk k) - (s, v))) =
          fun _ ↦ ((1 : ℝ), wk k) := by
        funext n
        ext
        · simp [inv_mul_cancel₀ (hh_pos n).ne']
        · simp [smul_smul, inv_mul_cancel₀ (hh_pos n).ne']
      rw [hslope_eq]
      exact tendsto_const_nhds
  have hlim : Tendsto (fun k : ℕ ↦ ((1 : ℝ), wk k)) atTop (𝓝 ((1 : ℝ), w)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 1 : ℝ)) • d) atTop (𝓝 ((0 : ℝ) • d)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const d
    simpa [wk] using tendsto_const_nhds.add h0
  exact (ODE.isClosed_tangentConeAt (Set.univ ×ˢ Uc) (s, v)).mem_of_tendsto hlim
    (Eventually.of_forall hwk_mem)

/-- **Proposition 3.1 (forward invariance of $\mathcal{U}_c$)**: under input-set regularity
(`HasInputSetRegularity`), controller feasibility (`HasControllerFeasibility`), input MFCQ on
$\mathcal{U}_c$, and local Lipschitz continuity of $F_\beta$ near $\mathcal{X} \times
\mathcal{U}_c$, any interconnected closed-loop trajectory initialized with $u(t_0) \in
\mathcal{U}_c$ satisfies $u(t) \in \mathcal{U}_c$ for all $t \ge t_0$. -/
theorem forwardInvariant_Uc {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} {prob : ControlProblem n n_u p m} {β η : ℝ}
    (hreg : HasInputSetRegularity plant prob)
    (hfeas : HasControllerFeasibility ss prob β)
    (hη : 0 < η)
    (hmfcq : ∀ u ∈ plant.Uc, ∃ d : EuclideanSpace ℝ (Fin n_u),
      ∀ i : Fin m, prob.γ u i = 0 → inner ℝ (gradient (fun v ↦ prob.γ v i) u) d < 0)
    (hFlip : ∀ x₀ ∈ plant.X, ∀ u₀ ∈ plant.Uc,
      ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
            safeGradientController ss prob β z.1 z.2)
          (Metric.ball (x₀, u₀) r))
    {w : EuclideanSpace ℝ (Fin n_w)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {t0 : ℝ}
    (hsol : IsInterconnectedSolOn plant ss prob β η w x u (Ici t0))
    (hu0 : u t0 ∈ plant.Uc) :
    ∀ t ≥ t0, u t ∈ plant.Uc := by
  intro t1 ht1
  by_cases hteq : t1 = t0
  · exact hteq ▸ hu0
  let T : ℝ := t1 - t0
  have hT : 0 ≤ T := sub_nonneg.mpr ht1
  let xTil : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x (t0 + s)
  let uTil : ℝ → EuclideanSpace ℝ (Fin n_u) := fun s ↦ u (t0 + s)
  have hmaps : MapsTo (fun s : ℝ ↦ t0 + s) (Icc 0 T) (Ici t0) :=
    fun s hs ↦ Set.mem_Ici.mpr (by linarith [hs.1])
  have hxTil_X : ∀ s ∈ Icc 0 T, xTil s ∈ plant.X := fun s hs ↦ hsol.1 _ (hmaps hs)
  have hxTil_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt xTil (plant.f (xTil s) (uTil s) w) (Icc 0 T) s := fun s hs ↦ by
    simpa only [one_smul, Function.comp_def, xTil, uTil] using
      (hsol.2.1 _ (hmaps hs)).scomp s ((hasDerivAt_id' s).const_add t0).hasDerivWithinAt hmaps
  have huTil_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt uTil (η • ctrlMap ss prob β (xTil s, uTil s)) (Icc 0 T) s :=
    fun s hs ↦ by
      simpa only [one_smul, Function.comp_def, xTil, uTil, ctrlMap] using
        (hsol.2.2 _ (hmaps hs)).scomp s ((hasDerivAt_id' s).const_add t0).hasDerivWithinAt hmaps
  have hxTil_cont : ContinuousOn xTil (Icc 0 T) :=
    fun s hs ↦ (hxTil_deriv s hs).continuousWithinAt
  have huTil_cont : ContinuousOn uTil (Icc 0 T) :=
    fun s hs ↦ (huTil_deriv s hs).continuousWithinAt
  have hder_cont : ContinuousOn (fun s ↦ plant.f (xTil s) (uTil s) w) (Icc 0 T) := by
    have hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n_u) ↦ plant.f p.1 p.2 w) :=
      plant.contDiff_f.continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact hf_cont.comp_continuousOn (hxTil_cont.prodMk huTil_cont)
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hder_cont
  let Lx : ℝ≥0 := ⟨max Mx 0, le_max_right Mx 0⟩
  have hxTil_lip : LipschitzOnWith Lx xTil (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hxTil_deriv
        (fun s hs ↦ (hMx s hs).trans (le_max_left Mx 0)) hs₂ hs₁
  let xHat : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ xTil (clampIcc T s)
  have hxHat_lip : LipschitzWith Lx xHat := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    have hc : dist (clampIcc T s₁) (clampIcc T s₂) ≤ dist s₁ s₂ := by
      simpa using (lipschitzWith_clampIcc T).dist_le_mul s₁ s₂
    exact (hxTil_lip.dist_le_mul _ (clampIcc_mem_Icc hT s₁) _ (clampIcc_mem_Icc hT s₂)).trans
      (mul_le_mul_of_nonneg_left hc Lx.coe_nonneg)
  have hxHat_X : ∀ s : ℝ, xHat s ∈ plant.X := fun s ↦ hxTil_X _ (clampIcc_mem_Icc hT s)
  let g : ℝ × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_u) :=
    fun p ↦ η • ctrlMap ss prob β (xHat p.1, p.2)
  have hg_loc : LocallyLipschitzOn (Icc 0 T ×ˢ plant.Uc) g := by
    intro p₀ hp₀
    obtain ⟨r, hr, L, hL⟩ := hFlip (xHat p₀.1) (hxHat_X p₀.1) p₀.2 hp₀.2
    have hL' : LipschitzOnWith L (ctrlMap ss prob β) (Metric.ball (xHat p₀.1, p₀.2) r) := hL
    let Lmap : ℝ≥0 := max Lx 1
    let r₁ : ℝ := r / ((Lmap : ℝ) + 1)
    have hr₁ : 0 < r₁ := div_pos hr (by linarith [Lmap.coe_nonneg])
    let Lg : ℝ≥0 := ⟨η, hη.le⟩ * (L * Lmap)
    refine ⟨Lg, (Icc 0 T ×ˢ plant.Uc) ∩ Metric.ball p₀ r₁,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds p₀ hr₁),
      LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    have hmap_ball :
        ∀ p ∈ Metric.ball p₀ r₁, (xHat p.1, p.2) ∈ Metric.ball (xHat p₀.1, p₀.2) r := by
      intro p hp
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
      refine ⟨?_, hp.2.trans_le (div_le_self hr.le (by linarith [Lmap.coe_nonneg]))⟩
      calc dist (xHat p.1) (xHat p₀.1)
          ≤ (Lx : ℝ) * dist p.1 p₀.1 := hxHat_lip.dist_le_mul p.1 p₀.1
        _ ≤ (Lmap : ℝ) * r₁ := mul_le_mul (NNReal.coe_le_coe.mpr (le_max_left Lx 1))
            hp.1.le dist_nonneg Lmap.coe_nonneg
        _ < r := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith [Lmap.coe_nonneg])]
            nlinarith [Lmap.coe_nonneg]
    have hmap_dist : dist (xHat p₁.1, p₁.2) (xHat p₂.1, p₂.2) ≤ (Lmap : ℝ) * dist p₁ p₂ := by
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨(hxHat_lip.dist_le_mul p₁.1 p₂.1).trans ?_, ?_⟩
      · exact mul_le_mul (NNReal.coe_le_coe.mpr (le_max_left Lx 1))
          (le_max_left _ _) dist_nonneg Lmap.coe_nonneg
      · calc dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
          _ ≤ (Lmap : ℝ) * dist p₁ p₂ :=
              le_mul_of_one_le_left dist_nonneg (NNReal.coe_le_coe.mpr (le_max_right Lx 1))
    dsimp [g]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hη, ← dist_eq_norm]
    calc η * dist (ctrlMap ss prob β (xHat p₁.1, p₁.2)) (ctrlMap ss prob β (xHat p₂.1, p₂.2))
        ≤ η * ((L : ℝ) * dist (xHat p₁.1, p₁.2) (xHat p₂.1, p₂.2)) :=
          mul_le_mul_of_nonneg_left (hL'.dist_le_mul _ (hmap_ball p₁ hp₁.2) _ (hmap_ball p₂ hp₂.2))
            hη.le
      _ ≤ η * ((L : ℝ) * ((Lmap : ℝ) * dist p₁ p₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmap_dist L.coe_nonneg) hη.le
      _ = (Lg : ℝ) * dist p₁ p₂ := by
          have hLg_coe : (Lg : ℝ) = η * (L * Lmap) := rfl
          rw [hLg_coe]
          ring
  obtain ⟨Kg, gExt, hgExt_lip, hgExt_eq⟩ :=
    exists_global_lipschitz_extension_prod (isCompact_Icc.prod plant.isCompact_Uc) hg_loc
  let V : ℝ × EuclideanSpace ℝ (Fin n_u) → ℝ × EuclideanSpace ℝ (Fin n_u) :=
    fun p ↦ (1, gExt (clampIcc T p.1, p.2))
  have hV_lip : LipschitzWith Kg V := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨by rw [dist_self]; positivity, ?_⟩
    have hclamp_pair : dist (clampIcc T p₁.1, p₁.2) (clampIcc T p₂.1, p₂.2) ≤ dist p₁ p₂ := by
      have hc : dist (clampIcc T p₁.1) (clampIcc T p₂.1) ≤ dist p₁.1 p₂.1 := by
        simpa using (lipschitzWith_clampIcc T).dist_le_mul p₁.1 p₂.1
      rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
      exact ⟨hc.trans (le_max_left _ _), le_max_right _ _⟩
    exact (hgExt_lip.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left hclamp_pair Kg.coe_nonneg)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n_u)) := Set.univ ×ˢ plant.Uc
  have hS_closed : IsClosed S := isClosed_univ.prod plant.isCompact_Uc.isClosed
  have hV_tan : ∀ p ∈ S, V p ∈ tangentConeAt ℝ≥0 S p := by
    rintro ⟨s, v⟩ ⟨_, hv⟩
    let s' := clampIcc T s
    have hs' : (s', v) ∈ Icc 0 T ×ˢ plant.Uc := ⟨clampIcc_mem_Icc hT s, hv⟩
    have hV_eq : V (s, v) = (1, η • safeGradientController ss prob β (xHat s') v) := by
      change (1, gExt (s', v)) = (1, g (s', v))
      rw [← hgExt_eq hs']
    rw [hV_eq]
    refine tangentConeAt_of_mfcq_nonpos prob.contDiff_γ hreg.Uc_eq hmfcq hv fun i hi ↦ ?_
    have hmem := safeGradientController_mem ss prob β (hfeas (xHat s') (hxHat_X s') v hv)
    have hγi := ((mem_cbfConstraintSet_iff ss prob β (xHat s') v _).mp hmem) (Sum.inr i)
    simp only [cbfConstraintNormal, cbfConstraintRhs, Sum.elim_inr] at hγi
    rw [real_inner_smul_right]
    have hmul : η * inner ℝ (gradient (fun y ↦ prob.γ y i) v)
        (safeGradientController ss prob β (xHat s') v) ≤ η * (-β * prob.γ v i) :=
      mul_le_mul_of_nonneg_left hγi hη.le
    rw [hi, mul_zero, mul_zero] at hmul
    exact hmul
  let γ := fun τ : ℝ ↦ TauCeti.flowOfLipschitz V hV_lip τ (0, uTil 0)
  have hγ0 : γ 0 ∈ S := by
    simp [γ, S, uTil, hu0]
  have hγ_deriv : ∀ τ ∈ Icc 0 T, HasDerivAt γ (V (γ τ)) τ := fun τ _ ↦
    TauCeti.hasDerivAt_flowOfLipschitz hV_lip (0, uTil 0) τ
  have hγ_mem : ∀ τ ∈ Icc 0 T, γ τ ∈ S :=
    ODE.nagumo_viability hS_closed hV_lip hV_tan hγ0 hγ_deriv
  have hγ_fst : ∀ τ : ℝ, (γ τ).1 = τ := by
    intro τ
    have hd : ∀ t : ℝ, HasDerivWithinAt (fun r : ℝ ↦ (γ r).1 - r) 0 Set.univ t := fun t ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (γ r).1) 1 t :=
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n_u))).hasFDerivAt.comp_hasDerivAt
          t (TauCeti.hasDerivAt_flowOfLipschitz hV_lip (0, uTil 0) t)).congr_deriv (by simp [V])
      exact ((h1.sub (hasDerivAt_id t)).congr_deriv (sub_self 1)).hasDerivWithinAt
    have hbd := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ hd t) (fun _ _ ↦ norm_zero.le) (Set.mem_univ (0 : ℝ)) (Set.mem_univ τ)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
    have h0 : (γ 0).1 - 0 = 0 := by simp [γ]
    linarith
  let vFlow : ℝ → EuclideanSpace ℝ (Fin n_u) := fun τ ↦ (γ τ).2
  have hvFlow_mem : ∀ τ ∈ Icc 0 T, vFlow τ ∈ plant.Uc := fun τ hτ ↦ (hγ_mem τ hτ).2
  have hvFlow_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivAt vFlow (η • ctrlMap ss prob β (xTil τ, vFlow τ)) τ := by
    intro τ hτ
    have h1 : HasDerivAt vFlow (V (γ τ)).2 τ :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n_u))).hasFDerivAt.comp_hasDerivAt
        τ (TauCeti.hasDerivAt_flowOfLipschitz hV_lip (0, uTil 0) τ)
    have hp : (clampIcc T (γ τ).1, (γ τ).2) ∈ Icc 0 T ×ˢ plant.Uc := by
      rw [hγ_fst τ, clampIcc_of_mem_Icc hτ]
      exact ⟨hτ, hvFlow_mem τ hτ⟩
    have hV2 : (V (γ τ)).2 = η • ctrlMap ss prob β (xTil τ, vFlow τ) := by
      dsimp [V]
      rw [← hgExt_eq hp]
      dsimp [g, xHat, vFlow]
      rw [hγ_fst τ, clampIcc_of_mem_Icc hτ, clampIcc_of_mem_Icc hτ]
    exact hV2 ▸ h1
  let A : Set ℝ := {τ ∈ Icc 0 T | uTil τ = vFlow τ}
  have hvFlow_cont : Continuous vFlow :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n_u))).hasFDerivAt.comp_hasDerivAt
        t (TauCeti.hasDerivAt_flowOfLipschitz hV_lip (0, uTil 0) t)).continuousAt
  have hA_closed : IsClosed A := by
    have hsub_cont : ContinuousOn (fun τ ↦ uTil τ - vFlow τ) (Icc 0 T) :=
      huTil_cont.sub hvFlow_cont.continuousOn
    have hA_eq : A = Icc 0 T ∩ (fun τ ↦ uTil τ - vFlow τ) ⁻¹' {0} := by
      ext τ; simp [A, sub_eq_zero]
    rw [hA_eq]
    exact hsub_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, by simp [vFlow, γ]⟩
  let τStar : ℝ := sSup A
  have hτStar_mem : τStar ∈ A := hA_closed.csSup_mem ⟨0, h0A⟩ ⟨T, fun _ h ↦ h.1.2⟩
  have hτStar_eq : τStar = T := by
    by_contra hne
    have hτStar_lt : τStar < T := lt_of_le_of_ne hτStar_mem.1.2 hne
    obtain ⟨r, hr, L, hL⟩ := hFlip (xTil τStar) (hxTil_X τStar hτStar_mem.1)
      (vFlow τStar) (hvFlow_mem τStar hτStar_mem.1)
    have hL' : LipschitzOnWith L (ctrlMap ss prob β) (Metric.ball (xTil τStar, vFlow τStar) r) := hL
    have hcont_u : ContinuousWithinAt (fun s ↦ (xTil s, uTil s)) (Icc 0 T) τStar :=
      (hxTil_cont τStar hτStar_mem.1).prodMk (huTil_cont τStar hτStar_mem.1)
    have hcont_v : ContinuousWithinAt (fun s ↦ (xTil s, vFlow s)) (Icc 0 T) τStar :=
      (hxTil_cont τStar hτStar_mem.1).prodMk
        (hvFlow_deriv τStar hτStar_mem.1).continuousAt.continuousWithinAt
    have h0_u : (xTil τStar, uTil τStar) ∈ Metric.ball (xTil τStar, vFlow τStar) r := by
      rw [hτStar_mem.2]; exact Metric.mem_ball_self hr
    have h0_v : (xTil τStar, vFlow τStar) ∈ Metric.ball (xTil τStar, vFlow τStar) r :=
      Metric.mem_ball_self hr
    obtain ⟨δ₁, hδ₁, hball_u⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont_u.eventually (Metric.isOpen_ball.mem_nhds h0_u))
    obtain ⟨δ₂, hδ₂, hball_v⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont_v.eventually (Metric.isOpen_ball.mem_nhds h0_v))
    let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (T - τStar)
    have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (sub_pos.mpr hτStar_lt)
    let W : ℝ × EuclideanSpace ℝ (Fin n_u) → ℝ × EuclideanSpace ℝ (Fin n_u) :=
      fun p ↦ (1, η • ctrlMap ss prob β (xHat p.1, p.2))
    let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n_u)) :=
      {p | (xHat p.1, p.2) ∈ Metric.ball (xTil τStar, vFlow τStar) r}
    have hW_lip : LocallyLipschitzOn Ω W := by
      let LW : ℝ≥0 := ⟨η, hη.le⟩ * (L * max Lx 1)
      have hW_lipOn : LipschitzOnWith LW W Ω := by
        refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
        rw [Prod.dist_eq, max_le_iff]
        refine ⟨by rw [dist_self]; positivity, ?_⟩
        have hmap_dist : dist (xHat p₁.1, p₁.2) (xHat p₂.1, p₂.2) ≤
            ((max Lx 1 : ℝ≥0) : ℝ) * dist p₁ p₂ := by
          rw [Prod.dist_eq, max_le_iff]
          have h1 : dist (xHat p₁.1) (xHat p₂.1) ≤ ((max Lx 1 : ℝ≥0) : ℝ) * dist p₁ p₂ :=
            (hxHat_lip.dist_le_mul p₁.1 p₂.1).trans
              (mul_le_mul (NNReal.coe_le_coe.mpr (le_max_left Lx 1))
                (le_max_left _ _) dist_nonneg (max Lx 1).coe_nonneg)
          have h2 : dist p₁.2 p₂.2 ≤ ((max Lx 1 : ℝ≥0) : ℝ) * dist p₁ p₂ :=
            (le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)).trans
              (le_mul_of_one_le_left (dist_nonneg (x := p₁) (y := p₂))
                (NNReal.coe_le_coe.mpr (le_max_right Lx 1)))
          exact ⟨h1, h2⟩
        dsimp [W]
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hη, ← dist_eq_norm]
        calc η * dist (ctrlMap ss prob β (xHat p₁.1, p₁.2)) (ctrlMap ss prob β (xHat p₂.1, p₂.2))
            ≤ η * ((L : ℝ) * dist (xHat p₁.1, p₁.2) (xHat p₂.1, p₂.2)) :=
              mul_le_mul_of_nonneg_left (hL'.dist_le_mul _ hp₁ _ hp₂) hη.le
          _ ≤ η * ((L : ℝ) * (((max Lx 1 : ℝ≥0) : ℝ) * dist p₁ p₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmap_dist L.coe_nonneg) hη.le
          _ = (LW : ℝ) * dist p₁ p₂ := by
              have hLW_coe : (LW : ℝ) = η * (L * (max Lx 1 : ℝ≥0)) := rfl
              rw [hLW_coe]
              ring
      intro p _
      exact ⟨LW, Ω, self_mem_nhdsWithin, hW_lipOn⟩
    have hshift_maps : MapsTo (fun s : ℝ ↦ τStar + s) (Icc 0 δ) (Icc 0 T) :=
      fun s hs ↦ ⟨by linarith [hτStar_mem.1.1, hs.1],
        by linarith [hs.2, min_le_right (min (δ₁ / 2) (δ₂ / 2)) (T - τStar)]⟩
    have hsol_u : ODE.IsLocalForwardODESol W Ω (τStar, vFlow τStar) δ
        (fun s ↦ (τStar + s, uTil (τStar + s))) := by
      refine ⟨hδ.le, by simp [hτStar_mem.2], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hs_mem := hshift_maps hs
        change (xHat (τStar + s), uTil (τStar + s)) ∈ Metric.ball (xTil τStar, vFlow τStar) r
        dsimp [xHat]
        rw [clampIcc_of_mem_Icc hs_mem]
        refine hball_u ⟨?_, hs_mem⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
        linarith [hs.2, min_le_left (min (δ₁ / 2) (δ₂ / 2)) (T - τStar),
          min_le_left (δ₁ / 2) (δ₂ / 2)]
      · have hs_mem := hshift_maps hs
        have hd1 : HasDerivWithinAt (fun r : ℝ ↦ τStar + r) 1 (Icc 0 δ) s := by
          simpa using ((hasDerivAt_id' s).const_add τStar).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ uTil (τStar + r))
            (η • ctrlMap ss prob β (xTil (τStar + s), uTil (τStar + s)))
            (Icc 0 δ) s := by
          simpa only [one_smul, Function.comp_def] using
            (huTil_deriv _ hs_mem).scomp s hd1 hshift_maps
        have hW_eq : W (τStar + s, uTil (τStar + s)) =
            (1, η • ctrlMap ss prob β (xTil (τStar + s), uTil (τStar + s))) := by
          dsimp [W, xHat]
          rw [clampIcc_of_mem_Icc hs_mem]
        rw [hW_eq]
        exact hd1.prodMk hd2
    have hsol_v : ODE.IsLocalForwardODESol W Ω (τStar, vFlow τStar) δ
        (fun s ↦ (τStar + s, vFlow (τStar + s))) := by
      refine ⟨hδ.le, by simp, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hs_mem := hshift_maps hs
        change (xHat (τStar + s), vFlow (τStar + s)) ∈ Metric.ball (xTil τStar, vFlow τStar) r
        dsimp [xHat]
        rw [clampIcc_of_mem_Icc hs_mem]
        refine hball_v ⟨?_, hs_mem⟩
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
        linarith [hs.2, min_le_left (min (δ₁ / 2) (δ₂ / 2)) (T - τStar),
          min_le_right (δ₁ / 2) (δ₂ / 2)]
      · have hs_mem := hshift_maps hs
        have hd1 : HasDerivWithinAt (fun r : ℝ ↦ τStar + r) 1 (Icc 0 δ) s := by
          simpa using ((hasDerivAt_id' s).const_add τStar).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ vFlow (τStar + r))
            (η • ctrlMap ss prob β (xTil (τStar + s), vFlow (τStar + s)))
            (Icc 0 δ) s := by
          simpa only [one_smul, Function.comp_def] using
            (hvFlow_deriv _ hs_mem).hasDerivWithinAt.scomp s hd1 hshift_maps
        have hW_eq : W (τStar + s, vFlow (τStar + s)) =
            (1, η • ctrlMap ss prob β (xTil (τStar + s), vFlow (τStar + s))) := by
          dsimp [W, xHat]
          rw [clampIcc_of_mem_Icc hs_mem]
        rw [hW_eq]
        exact hd1.prodMk hd2
    have heq_δ := ODE.eqOn_Icc_of_locallyLipschitzOn hW_lip hsol_u hsol_v ⟨hδ.le, le_rfl⟩
    have hu_eq_δ : uTil (τStar + δ) = vFlow (τStar + δ) := congrArg Prod.snd heq_δ
    have hmem_δ : τStar + δ ∈ A := ⟨hshift_maps ⟨hδ.le, le_rfl⟩, hu_eq_δ⟩
    linarith [le_csSup ⟨T, fun _ (h : _ ∈ A) ↦ h.1.2⟩ hmem_δ]
  have hT_mem : T ∈ A := hτStar_eq ▸ hτStar_mem
  have huT : uTil T ∈ plant.Uc := hT_mem.2 ▸ hvFlow_mem T ⟨hT, le_rfl⟩
  simpa [uTil, T, add_sub_cancel] using huT

/-! ### 3. Proposition 3.4: Equilibrium–KKT Equivalence -/

private lemma fderiv_targetObj_apply {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (w : EuclideanSpace ℝ (Fin n_w)) {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U)
    (θ : EuclideanSpace ℝ (Fin n_u)) :
    fderiv ℝ (targetNonlinearProgram ss prob w).obj u θ =
      fderiv ℝ prob.φ u θ + fderiv ℝ prob.ψ (ss.h u w) (jacobianH ss u θ) := by
  have hd_φ : HasFDerivAt prob.φ (fderiv ℝ prob.φ u) u :=
    (prob.contDiff_φ.differentiable one_ne_zero u).hasFDerivAt
  have hd_hu : HasFDerivAt ss.hu (jacobianH ss u) u :=
    ((ss.contDiffOn_hu.contDiffAt (plant.isOpen_U.mem_nhds hu)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hd_h : HasFDerivAt (fun v ↦ ss.h v w) (jacobianH ss u) u := by
    have heq : (fun v ↦ ss.h v w) = (fun v ↦ ss.hu v + ss.hw w) := funext fun v ↦ ss.h_eq_add v w
    rw [heq]
    exact hd_hu.add_const (ss.hw w)
  have hd_ψ : HasFDerivAt (prob.ψ ∘ fun v ↦ ss.h v w)
      ((fderiv ℝ prob.ψ (ss.h u w)).comp (jacobianH ss u)) u :=
    ((prob.contDiff_ψ.differentiable one_ne_zero (ss.h u w)).hasFDerivAt).comp u hd_h
  have hd_obj : HasFDerivAt (targetNonlinearProgram ss prob w).obj
      (fderiv ℝ prob.φ u + (fderiv ℝ prob.ψ (ss.h u w)).comp (jacobianH ss u)) u :=
    hd_φ.add hd_ψ
  rw [hd_obj.fderiv]
  rfl

private lemma fderiv_targetIneq_apply {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (w : EuclideanSpace ℝ (Fin n_w)) {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U)
    (k : Fin p ⊕ Fin m) (θ : EuclideanSpace ℝ (Fin n_u)) :
    fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) u θ =
      -⟪cbfConstraintNormal ss prob (ss.h u w, u) k, θ⟫_ℝ := by
  cases k with
  | inl j =>
    have hd_hu : HasFDerivAt ss.hu (jacobianH ss u) u :=
      ((ss.contDiffOn_hu.contDiffAt (plant.isOpen_U.mem_nhds hu)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hd_h : HasFDerivAt (fun v ↦ ss.h v w) (jacobianH ss u) u := by
      have heq : (fun v ↦ ss.h v w) = (fun v ↦ ss.hu v + ss.hw w) :=
        funext fun v ↦ ss.h_eq_add v w
      rw [heq]
      exact hd_hu.add_const (ss.hw w)
    have hd_ℓj : HasFDerivAt ((EuclideanSpace.proj j) ∘ prob.ℓ)
        ((EuclideanSpace.proj j).comp (fderiv ℝ prob.ℓ (ss.h u w))) (ss.h u w) :=
      (EuclideanSpace.proj j).hasFDerivAt.comp (ss.h u w)
        ((prob.contDiff_ℓ.differentiable one_ne_zero (ss.h u w)).hasFDerivAt)
    have hd_comp : HasFDerivAt (fun v ↦ -(prob.ℓ (ss.h v w) j))
        (-(((EuclideanSpace.proj j).comp (fderiv ℝ prob.ℓ (ss.h u w))).comp (jacobianH ss u))) u :=
      (hd_ℓj.comp u hd_h).neg
    have heq_ineq : (targetNonlinearProgram ss prob w).ineqCon (Sum.inl j) =
        fun v ↦ -(prob.ℓ (ss.h v w) j) := rfl
    rw [heq_ineq, hd_comp.fderiv]
    simp only [cbfConstraintNormal, Sum.elim_inl, neg_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
      fderiv_coord_apply prob.contDiff_ℓ]
    rfl
  | inr i =>
    have hd_γi : HasFDerivAt (fun v ↦ -(prob.γ v i))
        (-((EuclideanSpace.proj i).comp (fderiv ℝ prob.γ u))) u :=
      ((EuclideanSpace.proj i).hasFDerivAt.comp u
        ((prob.contDiff_γ.differentiable one_ne_zero u).hasFDerivAt)).neg
    have heq_ineq : (targetNonlinearProgram ss prob w).ineqCon (Sum.inr i) =
        fun v ↦ -(prob.γ v i) := rfl
    rw [heq_ineq, hd_γi.fderiv]
    simp only [cbfConstraintNormal, Sum.elim_inr, neg_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, inner_gradient_left,
      fderiv_coord_apply prob.contDiff_γ]
    rfl

private lemma targetNonlinearProgram_ineqCon_inl {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (w : EuclideanSpace ℝ (Fin n_w))
    (j : Fin p) (u : EuclideanSpace ℝ (Fin n_u)) :
    (targetNonlinearProgram ss prob w).ineqCon (Sum.inl j) u = -(prob.ℓ (ss.h u w) j) := rfl

private lemma targetNonlinearProgram_ineqCon_inr {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (w : EuclideanSpace ℝ (Fin n_w))
    (i : Fin m) (u : EuclideanSpace ℝ (Fin n_u)) :
    (targetNonlinearProgram ss prob w).ineqCon (Sum.inr i) u = -(prob.γ u i) := rfl

private lemma interconnectedField_apply {n n_u n_w p m : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin n_w))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) :
    interconnectedField plant ss prob β η w z =
      (plant.f z.1 z.2 w, η • safeGradientController ss prob β z.1 z.2) := rfl

private lemma nominalDescentDir_apply {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) :
    nominalDescentDir ss prob x u =
      -(gradient prob.φ u +
        (ContinuousLinearMap.adjoint (jacobianH ss u)) (gradient prob.ψ x)) := rfl

private lemma zero_mem_cbfConstraintSet_iff_isFeasible {n n_u n_w p m : ℕ}
    {plant : PlantModel n n_u n_w} (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) {β : ℝ} (hβ : 0 < β)
    (w : EuclideanSpace ℝ (Fin n_w)) (u : EuclideanSpace ℝ (Fin n_u)) :
    (0 : EuclideanSpace ℝ (Fin n_u)) ∈ cbfConstraintSet ss prob β (ss.h u w) u ↔
      (targetNonlinearProgram ss prob w).IsFeasible u := by
  rw [mem_cbfConstraintSet_iff, Optimization.NonlinearProgram.isFeasible_iff]
  simp only [inner_zero_right, Sum.forall, cbfConstraintRhs, Sum.elim_inl, Sum.elim_inr,
    targetNonlinearProgram_ineqCon_inl, targetNonlinearProgram_ineqCon_inr,
    IsEmpty.forall_iff, true_and]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun i ↦ ?_)
  · have hmul : -β * prob.ℓ (ss.h u w) j = β * -(prob.ℓ (ss.h u w) j) := by ring
    rw [hmul, mul_nonneg_iff_of_pos_left hβ]
  · have hmul : -β * prob.γ u i = β * -(prob.γ u i) := by ring
    rw [hmul, mul_nonneg_iff_of_pos_left hβ]

/-- **Proposition 3.4 (equilibrium–KKT equivalence)**: for $w \in \mathcal{W}$ and
$u^* \in \mathcal{U}_c$ where the safe-gradient QP constraint set is nonempty, there exist KKT
multipliers $\lambda^*$ making $(u^*, \lambda^*)$ a KKT point of the steady-state optimization
problem if and only if $(h(u^*, w), u^*)$ is an equilibrium of the interconnected system. -/
theorem exists_kkt_iff_isEquilibrium {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) {β η : ℝ}
    (hβ : 0 < β) (hη : 0 < η)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.W)
    {uStar : EuclideanSpace ℝ (Fin n_u)} (huStar : uStar ∈ plant.Uc)
    (hne : (cbfConstraintSet ss prob β (ss.h uStar w) uStar).Nonempty) :
    (∃ lam : Fin p ⊕ Fin m → ℝ,
      (targetNonlinearProgram ss prob w).IsKKTPoint uStar Empty.elim lam) ↔
      interconnectedField plant ss prob β η w (ss.h uStar w, uStar) = 0 := by
  let P := targetNonlinearProgram ss prob w
  let K := cbfConstraintSet ss prob β (ss.h uStar w) uStar
  let xStar := ss.h uStar w
  have huU : uStar ∈ plant.U := plant.Uc_subset_U huStar
  have heq_f : plant.f xStar uStar w = 0 := ss.is_equilibrium uStar huU w hw
  have hF_zero_iff : interconnectedField plant ss prob β η w (xStar, uStar) = 0 ↔
      safeGradientController ss prob β xStar uStar = 0 := by
    simp only [interconnectedField_apply, Prod.mk_eq_zero, heq_f, true_and, smul_eq_zero,
      hη.ne', false_or]
  have hproj_iff : safeGradientController ss prob β xStar uStar = 0 ↔
      (0 : EuclideanSpace ℝ (Fin n_u)) ∈ K ∧
        ∀ θ ∈ K, 0 ≤ fderiv ℝ P.obj uStar θ := by
    rw [eq_comm, safeGradientController_eq_hilbertProjection ss prob β hne,
      GameTheory.eq_hilbertProjection_iff hne
        (isClosed_cbfConstraintSet ss prob β xStar uStar).isComplete
        (convex_cbfConstraintSet ss prob β xStar uStar)]
    refine and_congr_right fun _ ↦ forall₂_congr fun θ _ ↦ ?_
    dsimp only [P]
    simp only [sub_zero, nominalDescentDir_apply, inner_neg_left, neg_nonpos,
      inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
      fderiv_targetObj_apply ss prob w huU θ]
  rw [hF_zero_iff, hproj_iff, zero_mem_cbfConstraintSet_iff_isFeasible ss prob hβ w uStar]
  constructor
  · rintro ⟨lam, hfeas, hlam_nn, hcompl, hstat⟩
    refine ⟨hfeas, fun θ hθ ↦ ?_⟩
    have hstat_θ : fderiv ℝ P.obj uStar θ =
        ∑ k : Fin p ⊕ Fin m, lam k * fderiv ℝ (P.ineqCon k) uStar θ := by
      have h0 := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin n_u)) ↦ f θ) hstat
      simp only [Fintype.sum_empty, sub_zero, sub_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul, zero_apply, sub_eq_zero] at h0
      dsimp only [P]
      exact h0
    rw [hstat_θ]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hk_cbf := (mem_cbfConstraintSet_iff ss prob β xStar uStar θ).mp hθ k
    have hk_ineq : -β * P.ineqCon k uStar ≤ fderiv ℝ (P.ineqCon k) uStar θ := by
      rw [fderiv_targetIneq_apply ss prob w huU]
      cases k with
      | inl j =>
        dsimp only [P] at hk_cbf ⊢
        simp only [cbfConstraintRhs, Sum.elim_inl, targetNonlinearProgram_ineqCon_inl] at hk_cbf ⊢
        linarith
      | inr i =>
        dsimp only [P] at hk_cbf ⊢
        simp only [cbfConstraintRhs, Sum.elim_inr, targetNonlinearProgram_ineqCon_inr] at hk_cbf ⊢
        linarith
    have hmul : lam k * (-β * P.ineqCon k uStar) ≤ lam k * fderiv ℝ (P.ineqCon k) uStar θ :=
      mul_le_mul_of_nonneg_left hk_ineq (hlam_nn k)
    have hzero : lam k * (-β * P.ineqCon k uStar) = 0 := by
      calc lam k * (-β * P.ineqCon k uStar) = -β * (lam k * P.ineqCon k uStar) := by ring
        _ = 0 := by rw [hcompl k, mul_zero]
    linarith
  · rintro ⟨hfeas, hobj_nn⟩
    classical
    let κ := {k : Fin p ⊕ Fin m // P.ineqCon k uStar = 0}
    have hfarkas : ∀ d : EuclideanSpace ℝ (Fin n_u),
        (∀ k : κ, 0 ≤ fderiv ℝ (P.ineqCon k.1) uStar d) →
        0 ≤ fderiv ℝ P.obj uStar d := by
      intro d hd
      let S_inact : Finset (Fin p ⊕ Fin m) :=
        Finset.univ.filter fun k ↦ P.ineqCon k uStar ≠ 0
      let step : Fin p ⊕ Fin m → ℝ := fun k ↦
        (β * P.ineqCon k uStar) / (|fderiv ℝ (P.ineqCon k) uStar d| + 1)
      let t : ℝ := if hemp : S_inact.Nonempty then min 1 (S_inact.inf' hemp step) else 1
      have ht_pos : 0 < t := by
        dsimp [t]
        split_ifs with hemp
        · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hemp).mpr fun k hk ↦ ?_)
          have hne0 : P.ineqCon k uStar ≠ 0 := (Finset.mem_filter.mp hk).2
          have hpos : 0 < P.ineqCon k uStar := lt_of_le_of_ne (hfeas.2 k) hne0.symm
          exact div_pos (mul_pos hβ hpos) (by positivity)
        · exact zero_lt_one
      have htd_mem : t • d ∈ K := by
        rw [mem_cbfConstraintSet_iff]
        intro k
        have hderiv_td : fderiv ℝ (P.ineqCon k) uStar (t • d) =
            t * fderiv ℝ (P.ineqCon k) uStar d := by
          rw [map_smul, smul_eq_mul]
        have hineq_td : -β * P.ineqCon k uStar ≤ fderiv ℝ (P.ineqCon k) uStar (t • d) := by
          by_cases hk0 : P.ineqCon k uStar = 0
          · rw [hk0, mul_zero, hderiv_td]
            exact mul_nonneg ht_pos.le (hd ⟨k, hk0⟩)
          · have hk_mem : k ∈ S_inact := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
            have hemp : S_inact.Nonempty := ⟨k, hk_mem⟩
            have ht_le : t ≤ step k := by
              have heq_t : t = min 1 (S_inact.inf' hemp step) := by
                dsimp [t]; split_ifs; rfl
              rw [heq_t]
              exact (min_le_right _ _).trans (Finset.inf'_le step hk_mem)
            have hden : 0 < |fderiv ℝ (P.ineqCon k) uStar d| + 1 := by positivity
            have h1 : t * (|fderiv ℝ (P.ineqCon k) uStar d| + 1) ≤ β * P.ineqCon k uStar :=
              (le_div_iff₀ hden).mp ht_le
            have h2 : t * |fderiv ℝ (P.ineqCon k) uStar d| ≤ β * P.ineqCon k uStar := by
              nlinarith [ht_pos]
            have h3 : -(t * |fderiv ℝ (P.ineqCon k) uStar d|) ≤
                t * fderiv ℝ (P.ineqCon k) uStar d := by
              have habs := neg_abs_le (fderiv ℝ (P.ineqCon k) uStar d)
              nlinarith [mul_le_mul_of_nonneg_left habs ht_pos.le]
            rw [hderiv_td]
            linarith
        rw [fderiv_targetIneq_apply ss prob w huU] at hineq_td
        cases k with
        | inl j =>
          dsimp only [P] at hineq_td ⊢
          simp only [cbfConstraintRhs, Sum.elim_inl,
            targetNonlinearProgram_ineqCon_inl] at hineq_td ⊢
          linarith
        | inr i =>
          dsimp only [P] at hineq_td ⊢
          simp only [cbfConstraintRhs, Sum.elim_inr,
            targetNonlinearProgram_ineqCon_inr] at hineq_td ⊢
          linarith
      have hobj_td : 0 ≤ fderiv ℝ P.obj uStar (t • d) := hobj_nn (t • d) htd_mem
      rw [map_smul, smul_eq_mul] at hobj_td
      exact nonneg_of_mul_nonneg_right hobj_td ht_pos
    obtain ⟨c, hc_nn, hc_sum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
      (fun k : κ ↦ fderiv ℝ (P.ineqCon k.1) uStar) (fderiv ℝ P.obj uStar) hfarkas
    let lam : Fin p ⊕ Fin m → ℝ := fun k ↦ if hk : P.ineqCon k uStar = 0 then c ⟨k, hk⟩ else 0
    refine ⟨lam, hfeas, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · dsimp [lam]
      split_ifs with hk
      · exact hc_nn ⟨k, hk⟩
      · exact le_rfl
    · dsimp [lam]
      split_ifs with hk
      · rw [hk, mul_zero]
      · rw [zero_mul]
    · have hsum_eq : (∑ k : Fin p ⊕ Fin m, lam k • fderiv ℝ (P.ineqCon k) uStar) =
          ∑ k : κ, c k • fderiv ℝ (P.ineqCon k.1) uStar := by
        let sA : Finset (Fin p ⊕ Fin m) := Finset.univ.filter fun k ↦ P.ineqCon k uStar = 0
        have hsub : (∑ k ∈ Finset.univ, lam k • fderiv ℝ (P.ineqCon k) uStar) =
            ∑ k ∈ sA, lam k • fderiv ℝ (P.ineqCon k) uStar := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
          have hk0 : ¬P.ineqCon k uStar = 0 := by
            intro h0
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0⟩)
          simp [lam, hk0]
        rw [hsub]
        symm
        refine Finset.sum_nbij (fun k : κ ↦ k.1)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          (fun k _ ↦ ?_)
        simp [lam, k.2]
      change fderiv ℝ P.obj uStar - (∑ i : Empty, _) -
        (∑ j : Fin p ⊕ Fin m, lam j • fderiv ℝ (P.ineqCon j) uStar) = 0
      simp only [Fintype.sum_empty, sub_zero, hsum_eq, hc_sum, sub_self]

end Papers.arxiv_2311_18020
