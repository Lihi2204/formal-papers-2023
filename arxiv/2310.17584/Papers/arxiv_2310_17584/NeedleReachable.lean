module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Cipriani, Alessandro Scagliotti,
   Tobias Wöhrer, "A minimax optimal control approach for robust neural ODEs", arXiv:2310.17584,
   https://arxiv.org/abs/2310.17584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.BoltyanskiCone
public import Papers.arxiv_2310_17584.NeedleVariations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First-Order Needle Expansion and Boltyanski Reachable-Set Cone

Formalization of Section 3.2 (Proposition `\label{prop:appr_reachable}` and its componentwise
product factorization) of Cipriani, Scagliotti, and Wöhrer, "A minimax optimal control approach for
robust neural ODEs" (`arXiv:2310.17584`):

1. **First-order reachable-set Taylor expansion**: adjoint integral error decomposition, $o(\|c\|)$
   control-switching and state-linearization remainders, coordinatewise expansion, and full-ensemble
   multi-needle Taylor expansion `hasLittleO_ensembleTraj_multiNeedle`.
2. **Boltyanski needle cone and product factorization**: the needle variation direction `needleDir`,
   the cone generator map `needleConeLinearMap`, the coordinatewise positive-span inclusion
   `needleCone_subset_product`, and the Boltyanski approximating cone theorems
   `isBoltyanskiCone_reachableBall` and `isBoltyanskiCone_reachableSet`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

private noncomputable def ensembleToPiCLM' (M N d : ℕ) :
    EnsembleState M N d →L[ℝ] (Fin M → Fin N → StateVec d) :=
  ContinuousLinearMap.pi fun i ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ StateVec d)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin M ↦ PerturbedStates N d)).toContinuousLinearMap)

private noncomputable def ensembleEvalCLM' (M N d : ℕ) (i : Fin M) (j : Fin N) :
    EnsembleState M N d →L[ℝ] StateVec d :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp (ensembleToPiCLM' M N d))

private noncomputable def singleEnsembleCLM (M N d : ℕ) (i : Fin M) (j : Fin N) :
    StateVec d →L[ℝ] EnsembleState M N d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i' ↦ WithLp.toLp 2 fun j' ↦
        if hi : i' = i then if hj : j' = j then v else 0 else 0
      map_add' := fun _ _ ↦ PiLp.ext fun i' ↦ PiLp.ext fun j' ↦ by
        by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
      map_smul' := fun _ _ ↦ PiLp.ext fun i' ↦ PiLp.ext fun j' ↦ by
        by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj] }

private lemma ensemble_eq_sum_single (M N d : ℕ) (W : EnsembleState M N d) :
    W = ∑ i : Fin M, ∑ j : Fin N, singleEnsembleCLM M N d i j (W i j) := by
  refine PiLp.ext fun i' ↦ PiLp.ext fun j' ↦ ?_
  change W i' j' = ((∑ i : Fin M, ∑ j : Fin N, singleEnsembleCLM M N d i j (W i j)).ofLp i').ofLp j'
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i' (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
    change (if hi : i' = i then if hj : j' = j then W i j else 0 else 0) = 0; simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ i') h), Finset.sum_eq_single j' (fun j _ hne ↦ by
      change (if hi : i' = i' then if hj : j' = j then W i' j else 0 else 0) = 0; simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ j') h)]
  change W i' j' = (if hi : i' = i' then if hj : j' = j' then W i' j' else 0 else 0); simp

private lemma coord_mem_closedBall_of_norm_le {M N d : ℕ} {X : EnsembleState M N d} {R : ℝ}
    (hX : ‖X‖ ≤ R) (i : Fin M) (j : Fin N) : X i j ∈ Metric.closedBall 0 R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((PiLp.norm_apply_le (X i) j).trans (PiLp.norm_apply_le X i)).trans hX

private lemma norm_coord_sub_le {M N d : ℕ} (X Y : EnsembleState M N d) (i : Fin M) (j : Fin N) :
    ‖X i j - Y i j‖ ≤ ‖X - Y‖ :=
  (PiLp.norm_apply_le ((X - Y) i) j).trans (PiLp.norm_apply_le (X - Y) i)

private lemma isLittleO_finset_sum {ι α : Type*} [Fintype ι]
    {l : Filter α} {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i : ι, f i =o[l] g) :
    (fun x ↦ ∑ i : ι, f i x) =o[l] g :=
  (by ext x; simp : (∑ i : ι, f i) = fun x ↦ ∑ i : ι, f i x) ▸
    Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ ↦ hf i

/-! ### 1. First-Order Multi-Needle Reachable Set Expansion -/

section ReachableExpansion

/-- Needle variation jump vector `ℱ(X_bar(t), ω) - ℱ(X_bar(t), u_bar(t))` at time `t`. -/
@[expose] noncomputable def needleDir {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (t : ℝ) (ω : ControlVec m) : EnsembleState M N d :=
  ensembleField F (ensembleTraj hF hT hU u_bar x₀ α t) ω -
    ensembleField F (ensembleTraj hF hT hU u_bar x₀ α t) (u_bar.toLp t)

/-- Definitional unfolding of `needleDir`. -/
theorem needleDir_def {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (t : ℝ) (ω : ControlVec m) :
    needleDir hF hT hU u_bar x₀ α t ω =
      ensembleField F (ensembleTraj hF hT hU u_bar x₀ α t) ω -
        ensembleField F (ensembleTraj hF hT hU u_bar x₀ α t) (u_bar.toLp t) := rfl

/-- Coordinate evaluation of `needleDir`. -/
@[simp, grind =]
theorem needleDir_apply {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) (t : ℝ) (ω : ControlVec m) (i : Fin M) (j : Fin N) :
    needleDir hF hT hU u_bar x₀ α t ω i j =
      F (ensembleTraj hF hT hU u_bar x₀ α t i j) ω -
        F (ensembleTraj hF hT hU u_bar x₀ α t i j) (u_bar.toLp t) := rfl

private noncomputable def needleErrCtrl_k {d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) {T : ℝ} {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) (x_bar : ℝ → StateVec d) (p : ℝ → StateVec d)
    {r : ℕ} (t_pts : Fin r → ℝ) (ω : Fin r → ControlVec m) (k : Fin r)
    (c : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (∫ τ in needleInterval t_pts c k,
      inner ℝ (p τ) (F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ))) -
    c k * inner ℝ (p (t_pts k))
      (F (x_bar (t_pts k)) (ω k) - F (x_bar (t_pts k)) (u_bar.toLp (t_pts k)))

private noncomputable def needleErrState {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (z₀ : StateVec d) (x_bar : ℝ → StateVec d)
    (p : ℝ → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ) (ω : Fin r → ControlVec m)
    (hω : ∀ k, ω k ∈ U) (c : EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∫ τ, inner ℝ (p τ)
    (F (particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) z₀ τ)
        (multiNeedleRaw u_bar t_pts ω c τ) - F (x_bar τ) (multiNeedleRaw u_bar t_pts ω c τ) -
      fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)
        (particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) z₀ τ - x_bar τ))
    ∂(volume.restrict (Set.Icc (0 : ℝ) T))

private lemma inner_needle_error_eq {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T) (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U)
    (i : Fin M) (j : Fin N) (e : StateVec d)
    {p : ℝ → StateVec d} (hp_T : p T = e) (hp_cont : ContinuousOn p (Set.Icc 0 T))
    (hp_ode : ∀ t ∈ Set.Icc 0 T, p t = e + ∫ τ in t..T, (fderiv ℝ
      (fun z ↦ F z (u_bar.toLp τ)) (ensembleTraj hF hT hU u_bar x₀ α τ i j)).adjoint (p τ))
    {δ₁ : ℝ} (hdisj_fn : IsValidNeedleScale T t_pts δ₁)
    {c : EuclideanSpace ℝ (Fin r)} (hc : c ∈ nonnegOrthant r ∩ Metric.ball 0 δ₁) :
    inner ℝ e ((ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α T -
      ensembleTraj hF hT hU u_bar x₀ α T - ∑ k : Fin r,
        c k • ensemblePropagator hF hT hU u_bar
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
          (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))) i j) =
    (∑ k : Fin r, needleErrCtrl_k F u_bar
        (fun τ ↦ ensembleTraj hF hT hU u_bar x₀ α τ i j) p t_pts ω k c) +
      needleErrState hF hT hU u_bar (x₀ i + α i j)
        (fun τ ↦ ensembleTraj hF hT hU u_bar x₀ α τ i j) p t_pts ω hω c := by
  let X_bar := ensembleTraj hF hT hU u_bar x₀ α
  have hX_bar := continuousOn_ensembleTraj hF hT hU u_bar x₀ α
  let W : Fin r → EnsembleState M N d := fun k ↦ needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k)
  have ht_Icc : ∀ k : Fin r, t_pts k ∈ Set.Icc 0 T := fun k ↦ Set.Ioo_subset_Icc_self (ht_mem k)
  let x_bar : ℝ → StateVec d := fun τ ↦ X_bar τ i j
  have hx_bar : ContinuousOn x_bar (Set.Icc 0 T) := continuousOn_coord X_bar hX_bar i j
  let A : ℝ → StateVec d →L[ℝ] StateVec d := fun τ ↦ fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)
  have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar
  have hprop_inner : ∀ k : Fin r,
      inner ℝ e (ensemblePropagator hF hT hU u_bar hX_bar (t_pts k) T (W k) i j) =
        inner ℝ (p (t_pts k)) (W k i j) := by
    intro k; have hsub : Set.Icc (t_pts k) T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left (ht_Icc k).1
    let V : ℝ → StateVec d := fun τ ↦ particlePropagator hF hT hU u_bar hx_bar (t_pts k) τ (W k i j)
    have hV_sol : ∀ t ∈ Set.Icc (t_pts k) T,
        V t = V (t_pts k) + ∫ τ in t_pts k..t, (A τ (V τ) + 0) := fun t ht ↦ by
      dsimp only [V]; rw [particlePropagator_self hF hT hU u_bar hx_bar (ht_Icc k) (W k i j)]
      simpa only [add_zero] using
        particlePropagator_eq_add_intervalIntegral hF hT hU u_bar hx_bar (ht_Icc k) ht (W k i j)
    have hdual := ODE.inner_adjoint_sub_eq_integral (ht_Icc k).2
      (hAJ.1.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hAJ.2.mono_set hsub) (integrableOn_zero (μ := volume)) (integrableOn_zero (μ := volume))
      (continuousOn_particlePropagator_apply hF hT hU u_bar hx_bar (ht_Icc k) (W k i j))
      (hp_cont.mono hsub) hV_sol
      (fun t ht ↦ by rw [hp_T]; simpa only [add_zero] using hp_ode t (hsub ht))
    simp only [inner_zero_right, inner_zero_left, sub_zero, intervalIntegral.integral_zero,
      sub_eq_zero] at hdual
    rw [hp_T, particlePropagator_self hF hT hU u_bar hx_bar (ht_Icc k) (W k i j)] at hdual
    rw [ensemblePropagator_apply]; exact hdual
  obtain ⟨hdisj, hsub_Ioo, _, _⟩ := hdisj_fn c hc
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let M_p' : ℝ := max M_p 0; let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let u_c := multiNeedleControl hT hU u_bar t_pts ω hω c
  let x_c : ℝ → StateVec d := particleTraj hF hT hU u_c (x₀ i + α i j)
  let y : ℝ → StateVec d := fun τ ↦ x_c τ - x_bar τ
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    (continuousOn_particleTraj hF hT hU u_c (x₀ i + α i j)).sub hx_bar
  let v_c : ℝ → StateVec d :=
    fun τ ↦ F (x_c τ) (u_c.toLp τ) - F (x_bar τ) (u_bar.toLp τ) - A τ (y τ)
  have hFc_int : IntegrableOn (fun τ ↦ F (x_c τ) (u_c.toLp τ)) (Set.Icc 0 T) :=
    (isCaratheodoryLipschitzOn_particle hF hT hU u_c).choose_spec.2.integrableOn_comp
      (continuousOn_particleTraj hF hT hU u_c (x₀ i + α i j))
  have hFbar_int : IntegrableOn (fun τ ↦ F (x_bar τ) (u_bar.toLp τ)) (Set.Icc 0 T) :=
    (isCaratheodoryLipschitzOn_particle hF hT hU u_bar).choose_spec.2.integrableOn_comp hx_bar
  have hv_int : IntegrableOn v_c (Set.Icc 0 T) := by
    have hAy_int : IntegrableOn (fun τ ↦ A τ (y τ)) (Set.Icc 0 T) := by
      obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
      have hmeas_Ay : AEStronglyMeasurable (fun τ ↦ A τ (y τ)) μ :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hAJ.1.prodMk (hy_cont.aestronglyMeasurable measurableSet_Icc))
      refine (hAJ.2.mul_const (max M_y 0)).mono' hmeas_Ay ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((hM_y τ hτ).trans (le_max_left M_y 0)) (norm_nonneg _))
    exact (hFc_int.sub hFbar_int).sub hAy_int
  have hy_sol : ∀ t ∈ Set.Icc 0 T, y t = y 0 + ∫ τ in 0..t, (A τ (y τ) + v_c τ) := by
    intro t ht; rw [(by simp [y, x_c, x_bar, X_bar] : y 0 = 0), zero_add]
    have hxb : x_bar = particleTraj hF hT hU u_bar (x₀ i + α i j) := by
      funext s; exact ensembleTraj_apply hF hT hU u_bar x₀ α s i j
    have hsub_int : y t = ∫ τ in 0..t, (F (x_c τ) (u_c.toLp τ) - F (x_bar τ) (u_bar.toLp τ)) := by
      rw [intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hFc_int.mono_set (Set.Icc_subset_Icc_right ht.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hFbar_int.mono_set (Set.Icc_subset_Icc_right ht.2)))]
      change particleTraj hF hT hU u_c (x₀ i + α i j) t - x_bar t = _
      rw [hxb, particleTraj_eq_add_intervalIntegral hF hT hU u_c _ t ht,
        particleTraj_eq_add_intervalIntegral hF hT hU u_bar _ t ht, add_sub_add_left_eq_sub]
    rw [hsub_int]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; dsimp only [v_c]; abel
  have hadj := ODE.inner_adjoint_sub_eq_integral hT hAJ.1 hAJ.2 hv_int
    (integrableOn_zero (μ := volume)) hy_cont hp_cont hy_sol
    (fun t ht ↦ by rw [hp_T]; simpa only [add_zero] using hp_ode t ht)
  rw [(by simp [y, x_c, x_bar, X_bar] : y 0 = 0), inner_zero_right, sub_zero, hp_T] at hadj
  simp only [inner_zero_left, sub_zero] at hadj
  have hsum_prop : inner ℝ e ((∑ k : Fin r,
        c k • ensemblePropagator hF hT hU u_bar hX_bar (t_pts k) T (W k)) i j) =
      ∑ k : Fin r, c k * inner ℝ (p (t_pts k)) (W k i j) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, inner_sum,
      real_inner_smul_right, hprop_inner]
  let f_ctrl : ℝ → ℝ := fun τ ↦
    inner ℝ (p τ) (F (x_bar τ) (multiNeedleRaw u_bar t_pts ω c τ) - F (x_bar τ) (u_bar.toLp τ))
  let f_state : ℝ → ℝ := fun τ ↦ inner ℝ (p τ)
    (F (x_c τ) (multiNeedleRaw u_bar t_pts ω c τ) - F (x_bar τ) (multiNeedleRaw u_bar t_pts ω c τ) -
      A τ (x_c τ - x_bar τ))
  have hf_ctrl_int : Integrable f_ctrl μ := by
    obtain ⟨R, _hR_nn, hR⟩ := norm_ensembleTraj_le_uniform hF hT hU x₀ α; obtain ⟨M_F, hM_F⟩ :=
      ((isCompact_closedBall 0 R).prod hU).exists_bound_of_continuousOn hF.continuous.continuousOn
    refine (integrable_const (M_p' * (2 * max M_F 0))).mono'
      ((continuous_inner (𝕜 := ℝ) (E := StateVec d)).comp_aestronglyMeasurable
        ((hp_cont.aestronglyMeasurable measurableSet_Icc).prodMk
          ((hF.continuous.comp_aestronglyMeasurable
              ((hx_bar.aestronglyMeasurable measurableSet_Icc).prodMk
                (aestronglyMeasurable_multiNeedleRaw u_bar t_pts ω c))).sub
            hFbar_int.1))) ?_
    filter_upwards [u_bar.ae_mem, ae_restrict_mem measurableSet_Icc] with τ hτ_bar hτT
    have hγ := coord_mem_closedBall_of_norm_le (hR u_bar τ hτT) i j
    have h1 := (hM_F (x_bar τ, multiNeedleRaw u_bar t_pts ω c τ)
      ⟨hγ, multiNeedleRaw_mem u_bar t_pts ω hω c hτ_bar⟩).trans (le_max_left M_F (0 : ℝ))
    have h2 := (hM_F (x_bar τ, u_bar.toLp τ) ⟨hγ, hτ_bar⟩).trans (le_max_left M_F (0 : ℝ))
    change ‖F (x_bar τ) (multiNeedleRaw u_bar t_pts ω c τ)‖ ≤ max M_F 0 at h1
    change ‖F (x_bar τ) (u_bar.toLp τ)‖ ≤ max M_F 0 at h2
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((hM_p τ hτT).trans (le_max_left M_p (0 : ℝ)))
      ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity))
  have hcongr : (fun τ ↦ inner ℝ (p τ) (v_c τ)) =ᵐ[μ] (fun τ ↦ f_ctrl τ + f_state τ) := by
    filter_upwards [multiNeedleControl_ae_eq_raw hT hU u_bar t_pts ω hω c] with τ hτ
    dsimp only [f_ctrl, f_state, v_c, u_c, x_c, y]; rw [hτ, ← inner_add_right]; congr 1; abel
  have hinner_meas : ∀ (w : ℝ → StateVec d),
      AEStronglyMeasurable w (volume.restrict (Set.Icc 0 T)) →
      AEStronglyMeasurable (fun τ ↦ inner ℝ (p τ) (w τ))
        (volume.restrict (Set.Icc 0 T)) := fun w hw ↦
    (continuous_inner (𝕜 := ℝ) (E := StateVec d)).comp_aestronglyMeasurable
      ((hp_cont.aestronglyMeasurable measurableSet_Icc).prodMk hw)
  have hvc_int : Integrable (fun τ ↦ inner ℝ (p τ) (v_c τ)) (volume.restrict (Set.Icc 0 T)) := by
    refine (hv_int.norm.const_mul M_p').mono' (hinner_meas v_c hv_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτT
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM_p τ hτT).trans (le_max_left M_p (0 : ℝ))) (norm_nonneg _))
  have hf_state_int : Integrable f_state μ := by
    have hdiff_eq : (fun τ ↦ f_ctrl τ + f_state τ) - f_ctrl = f_state := by ext τ; simp
    rw [← hdiff_eq]
    exact (hvc_int.congr hcongr).sub hf_ctrl_int
  have hctrl_eq : (∫ τ, f_ctrl τ ∂μ) = ∑ k : Fin r, ∫ τ in needleInterval t_pts c k,
      inner ℝ (p τ) (F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ)) := by
    let g_k : Fin r → ℝ → ℝ := fun k τ ↦
      inner ℝ (p τ) (F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ))
    have hpt_sum : f_ctrl = fun τ ↦
        ∑ k : Fin r, (needleInterval t_pts c k).indicator (g_k k) τ := by
      ext τ; by_cases hmem : ∃ k : Fin r, τ ∈ needleInterval t_pts c k
      · obtain ⟨k₀, hk₀⟩ := hmem; rw [Finset.sum_eq_single k₀
          (fun k _ hne ↦ Set.indicator_of_notMem
            (fun hk ↦ Set.disjoint_left.1 (hdisj hne) hk hk₀) _)
          (fun h ↦ absurd (Finset.mem_univ k₀) h), Set.indicator_of_mem hk₀]
        dsimp only [f_ctrl, g_k]
        rw [multiNeedleRaw_eq_of_mem u_bar t_pts ω c hdisj hk₀]
      · push Not at hmem; rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hmem k) _]
        dsimp only [f_ctrl]
        rw [multiNeedleRaw_eq_base_of_notMem u_bar t_pts ω c hmem, sub_self, inner_zero_right]
    have hind_int : ∀ k : Fin r, Integrable ((needleInterval t_pts c k).indicator (g_k k)) μ := by
      intro k; have hk_eq : (needleInterval t_pts c k).indicator (g_k k) =
          (needleInterval t_pts c k).indicator f_ctrl := by
        ext τ; by_cases hτ : τ ∈ needleInterval t_pts c k
        · simp only [Set.indicator_of_mem hτ]; dsimp only [f_ctrl, g_k]
          rw [multiNeedleRaw_eq_of_mem u_bar t_pts ω c hdisj hτ]
        · simp [Set.indicator_of_notMem hτ]
      rw [hk_eq]; exact hf_ctrl_int.indicator (measurableSet_needleInterval t_pts c k)
    have hsum_int : ∀ s : Finset (Fin r),
        Integrable (fun τ ↦ ∑ k ∈ s, (needleInterval t_pts c k).indicator (g_k k) τ) μ ∧
        (∫ τ, ∑ k ∈ s, (needleInterval t_pts c k).indicator (g_k k) τ ∂μ) =
          ∑ k ∈ s, ∫ τ, (needleInterval t_pts c k).indicator (g_k k) τ ∂μ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
      | @insert k s hk ih => simp only [Finset.sum_insert hk]; exact ⟨(hind_int k).add ih.1,
          by rw [integral_add (hind_int k) ih.1, ih.2]⟩
    rw [hpt_sum, (hsum_int Finset.univ).2]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (measurableSet_needleInterval t_pts c k)]
    congr 1; exact Measure.restrict_restrict_of_subset ((hsub_Ioo k).trans Set.Ioo_subset_Icc_self)
  rw [show (ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α T -
      X_bar T - ∑ k : Fin r, c k • ensemblePropagator hF hT hU u_bar hX_bar (t_pts k) T (W k)) i j =
    y T - (∑ k : Fin r, c k • ensemblePropagator hF hT hU u_bar hX_bar (t_pts k) T (W k)) i j
    from rfl, inner_sub_right, hadj, hsum_prop,
    intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
  change _ = _ + ∫ τ, f_state τ ∂μ
  rw [integral_congr_ae hcongr, integral_add hf_ctrl_int hf_state_int, hctrl_eq]
  simp only [needleErrCtrl_k, Finset.sum_sub_distrib, W, needleDir_apply, x_bar]
  ring

private lemma isLittleO_needleErrCtrl_k {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_leb : ∀ k : Fin r,
      IsEnsembleLebesguePoint F T U u_bar (ensembleTraj hF hT hU u_bar x₀ α) (t_pts k))
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) (i : Fin M) (j : Fin N)
    {p : ℝ → StateVec d} (hp_cont : ContinuousOn p (Set.Icc 0 T))
    {δ₁ : ℝ} (hdisj_fn : IsValidNeedleScale T t_pts δ₁) (hδ₁ : 0 < δ₁) (k : Fin r) :
    needleErrCtrl_k F u_bar (fun τ ↦ ensembleTraj hF hT hU u_bar x₀ α τ i j) p t_pts ω k
      =o[𝓝[nonnegOrthant r] (0 : EuclideanSpace ℝ (Fin r))] (fun c ↦ ‖c‖) := by
  let X_bar := ensembleTraj hF hT hU u_bar x₀ α
  have hX_bar := continuousOn_ensembleTraj hF hT hU u_bar x₀ α
  let x_bar : ℝ → StateVec d := fun τ ↦ X_bar τ i j
  have hx_bar : ContinuousOn x_bar (Set.Icc 0 T) := continuousOn_coord X_bar hX_bar i j
  have ht_mem : t_pts k ∈ Set.Ioo 0 T := (ht_leb k).1
  have ht_Icc : t_pts k ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht_mem
  obtain ⟨R, _hR_nn, hR⟩ := norm_ensembleTraj_le_uniform hF hT hU x₀ α
  obtain ⟨M_F, hM_F⟩ :=
    ((isCompact_closedBall 0 R).prod hU).exists_bound_of_continuousOn hF.continuous.continuousOn
  let M_F' : ℝ := max M_F 0
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let M_p' : ℝ := max M_p 0
  have hFbar_int : IntegrableOn (fun τ ↦ F (x_bar τ) (u_bar.toLp τ)) (Set.Icc 0 T) :=
    (isCaratheodoryLipschitzOn_particle hF hT hU u_bar).choose_spec.2.integrableOn_comp hx_bar
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  have hIcc_nhds : Set.Icc 0 T ∈ 𝓝 (t_pts k) :=
    Filter.mem_of_superset (Ioo_mem_nhds ht_mem.1 ht_mem.2) Set.Ioo_subset_Icc_self
  have hp_cont_k : ContinuousAt p (t_pts k) := hp_cont.continuousAt hIcc_nhds
  have hFω_cont : ContinuousAt (fun τ ↦ F (x_bar τ) (ω k)) (t_pts k) :=
    (hF.continuous.comp (Continuous.prodMk_left (ω k))).continuousAt.comp
      (hx_bar.continuousAt hIcc_nhds)
  let G_ij : ℝ → StateVec d := fun r' ↦
    (ensembleEvalCLM' M N d i j) (∫ τ in (0 : ℝ)..r', ensembleField F (X_bar τ) (u_bar.toLp τ))
  have hG_lo := (HasFDerivAt.comp_hasDerivAt (t_pts k)
    ((ensembleEvalCLM' M N d i j).hasFDerivAt
      (x := ∫ τ in (0 : ℝ)..t_pts k, ensembleField F (X_bar τ) (u_bar.toLp τ)))
    (ht_leb k).2).isLittleO
  rw [Asymptotics.isLittleO_iff] at hG_lo
  let M_pk : ℝ := ‖p (t_pts k)‖ + 1; have hMp_pos : 0 < M_pk := by positivity
  let η_p : ℝ := ε / (3 * (2 * M_F' + 1) * ((r : ℝ) + 1))
  let η_F : ℝ := ε / (3 * M_pk * ((r : ℝ) + 1)); let η_leb : ℝ := ε / (6 * M_pk * ((r : ℝ) + 1))
  obtain ⟨δ_p, hδ_p, hp_ball⟩ :=
    Metric.continuousAt_iff.1 hp_cont_k η_p (div_pos hε (by positivity))
  obtain ⟨δ_F, hδ_F, hF_ball⟩ :=
    Metric.continuousAt_iff.1 hFω_cont η_F (div_pos hε (by positivity))
  obtain ⟨δ_leb, hδ_leb, hleb_ball⟩ := Metric.eventually_nhds_iff.1
    (hG_lo (div_pos hε (by positivity : 0 < 6 * M_pk * ((r : ℝ) + 1))))
  let δ_min : ℝ := min (min δ_p δ_F) (min δ₁ δ_leb)
  have hδ_min_pos : 0 < δ_min := lt_min (lt_min hδ_p hδ_F) (lt_min hδ₁ hδ_leb)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin r))
    (div_pos hδ_min_pos (by positivity) : 0 < δ_min / ((r : ℝ) + 1))] with c hc_ball hc_nn
  rw [Metric.mem_ball, dist_zero_right] at hc_ball
  have hr_norm_lt : (r : ℝ) * ‖c‖ < δ_min := r_mul_norm_lt hc_ball
  have hnorm_lt_min : ‖c‖ < δ_min :=
    (le_mul_of_one_le_left (norm_nonneg c) (by linarith : (1 : ℝ) ≤ (r : ℝ) + 1)).trans_lt
      ((mul_lt_mul_of_pos_left hc_ball (by positivity)).trans_eq
        (mul_div_cancel₀ δ_min (by positivity)))
  have hc_ball_δ₁ : c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hnorm_lt_min ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_hdisj, hsub_Ioo, hdist_k, hends⟩ := hdisj_fn c ⟨hc_nn, hc_ball_δ₁⟩
  let a_k : ℝ := t_pts k - needleLeftOffset c k; let b_k : ℝ := t_pts k - needleRightOffset c k
  have hab_k : a_k ≤ b_k := by
    dsimp only [a_k, b_k]; rw [needleLeftOffset_eq_rightOffset_add]; linarith [hc_nn k]
  have ha_ge0 : 0 ≤ a_k := (hends k).1.le; have hb_leT : b_k ≤ T := (hends k).2.le
  have hck_le_norm : c k ≤ ‖c‖ := (le_abs_self (c k)).trans (PiLp.norm_apply_le c k)
  have ha_dist : |a_k - t_pts k| ≤ (r : ℝ) * ‖c‖ := by
    dsimp only [a_k]; rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg
      (needleLeftOffset_eq_rightOffset_add c k ▸
        add_nonneg (needleRightOffset_nonneg hc_nn k) (hc_nn k))]
    exact (needleLeftOffset_le_sum hc_nn k).trans (sum_coord_le_norm c)
  have hb_dist : |b_k - t_pts k| ≤ (r : ℝ) * ‖c‖ := by
    dsimp only [b_k]
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (needleRightOffset_nonneg hc_nn k)]
    exact (needleLeftOffset_le_sum hc_nn k).trans'
      (by rw [needleLeftOffset_eq_rightOffset_add]; linarith [hc_nn k]) |>.trans
      (sum_coord_le_norm c)
  let v₀ : StateVec d := F (x_bar (t_pts k)) (u_bar.toLp (t_pts k))
  let w₀ : StateVec d := F (x_bar (t_pts k)) (ω k) - v₀
  have hIcc_k : needleInterval t_pts c k ⊆ Set.Icc 0 T := (hsub_Ioo k).trans Set.Ioo_subset_Icc_self
  have hfin_k := isFiniteMeasure_restrict_needle t_pts c k
  let φ₁ : ℝ → ℝ := fun τ ↦
    inner ℝ (p τ - p (t_pts k)) (F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ))
  let φ₂ : ℝ → ℝ := fun τ ↦ inner ℝ (p (t_pts k)) (F (x_bar τ) (ω k) - F (x_bar (t_pts k)) (ω k))
  let φ₃ : ℝ → ℝ := fun τ ↦ inner ℝ (p (t_pts k)) (F (x_bar τ) (u_bar.toLp τ) - v₀)
  have hφ₁_int : IntegrableOn φ₁ (needleInterval t_pts c k) := by
    refine (integrable_const ((2 * M_p') * (2 * M_F'))).mono'
      ((continuous_inner (𝕜 := ℝ) (E := StateVec d)).comp_aestronglyMeasurable
        ((((hp_cont.mono hIcc_k).sub continuousOn_const).aestronglyMeasurable
            (measurableSet_needleInterval t_pts c k)).prodMk
          ((((hF.continuous.comp (Continuous.prodMk_left (ω k))).comp_continuousOn
              (hx_bar.mono hIcc_k)).aestronglyMeasurable
              (measurableSet_needleInterval t_pts c k)).sub
            (hFbar_int.1.mono_measure (Measure.restrict_mono hIcc_k le_rfl))))) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hIcc_k u_bar.ae_mem,
      ae_restrict_mem (measurableSet_needleInterval t_pts c k)] with τ hτ_bar hτ_k
    have hγ := coord_mem_closedBall_of_norm_le (hR u_bar τ (hIcc_k hτ_k)) i j
    have h1 := (hM_F (x_bar τ, ω k) ⟨hγ, hω k⟩).trans (le_max_left M_F 0)
    have h2 := (hM_F (x_bar τ, u_bar.toLp τ) ⟨hγ, hτ_bar⟩).trans (le_max_left M_F 0)
    have hp1 := (hM_p τ (hIcc_k hτ_k)).trans (le_max_left M_p 0)
    have hp2 := (hM_p (t_pts k) ht_Icc).trans (le_max_left M_p 0)
    have hnorm_F : ‖F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ)‖ ≤ 2 * M_F' :=
      (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hnorm_p : ‖p τ - p (t_pts k)‖ ≤ 2 * M_p' :=
      (norm_sub_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hnorm_p hnorm_F (norm_nonneg _) (by positivity))
  have hφ₂_int : IntegrableOn φ₂ (needleInterval t_pts c k) :=
    (((innerSL ℝ (p (t_pts k))).continuous.comp_continuousOn
      (((hF.continuous.comp (Continuous.prodMk_left (ω k))).comp_continuousOn hx_bar).sub
        continuousOn_const)).integrableOn_compact isCompact_Icc).mono_set hIcc_k
  have hφ₃_int : IntegrableOn φ₃ (needleInterval t_pts c k) :=
    (((hFbar_int.mono_set hIcc_k).norm.add (integrableOn_const (C := ‖v₀‖)
      (hs := by rw [volume_needleInterval t_pts c k]; simp))).const_mul M_pk).mono'
      ((innerSL ℝ (p (t_pts k))).continuous.comp_aestronglyMeasurable
        ((hFbar_int.1.mono_measure (Measure.restrict_mono hIcc_k le_rfl)).sub
          aestronglyMeasurable_const))
      (Eventually.of_forall fun τ ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul (by linarith) (norm_sub_le _ _) (norm_nonneg _) hMp_pos.le))
  have hsplit_k : needleErrCtrl_k F u_bar x_bar p t_pts ω k c =
      (∫ τ in needleInterval t_pts c k, φ₁ τ) + (∫ τ in needleInterval t_pts c k, φ₂ τ) -
      (∫ τ in needleInterval t_pts c k, φ₃ τ) := by
    have hpt_eq : ∀ τ ∈ needleInterval t_pts c k,
        inner ℝ (p τ) (F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ)) -
          inner ℝ (p (t_pts k)) w₀ = φ₁ τ + φ₂ τ - φ₃ τ := fun τ _ ↦ by
      dsimp only [φ₁, φ₂, φ₃, w₀]; simp only [inner_sub_left, inner_sub_right]; ring
    have hrhs_int : IntegrableOn (fun _ : ℝ ↦ inner ℝ (p (t_pts k)) w₀)
        (needleInterval t_pts c k) :=
      integrableOn_const (hs := by rw [volume_needleInterval t_pts c k]; simp)
    have hck_eq : c k * inner ℝ (p (t_pts k)) w₀ =
        ∫ τ in needleInterval t_pts c k, inner ℝ (p (t_pts k)) w₀ := by
      rw [setIntegral_const, Measure.real, volume_needleInterval t_pts c k,
        ENNReal.toReal_ofReal (hc_nn k), smul_eq_mul]
    have h12 : IntegrableOn (fun τ ↦ φ₁ τ + φ₂ τ) (needleInterval t_pts c k) := hφ₁_int.add hφ₂_int
    change (∫ τ in needleInterval t_pts c k,
      inner ℝ (p τ) (F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ))) -
      c k * inner ℝ (p (t_pts k)) w₀ = _
    rw [hck_eq, ← integral_sub ((h12.sub hφ₃_int).add hrhs_int |>.congr_fun
        (fun τ hτ ↦ (sub_eq_iff_eq_add.mp (hpt_eq τ hτ)).symm)
        (measurableSet_needleInterval t_pts c k)) hrhs_int,
      setIntegral_congr_fun (measurableSet_needleInterval t_pts c k) hpt_eq,
      integral_sub h12 hφ₃_int, integral_add hφ₁_int hφ₂_int]
  have hvol_k : (volume.restrict (needleInterval t_pts c k)).real Set.univ = c k := by
    rw [Measure.real, Measure.restrict_apply_univ, volume_needleInterval t_pts c k,
      ENNReal.toReal_ofReal (hc_nn k)]
  have h1_le : |∫ τ in needleInterval t_pts c k, φ₁ τ| ≤ (ε / 3) * ‖c‖ := by
    have hpt : ∀ᵐ τ ∂(volume.restrict (needleInterval t_pts c k)), ‖φ₁ τ‖ ≤ η_p * (2 * M_F') := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hIcc_k u_bar.ae_mem,
        ae_restrict_mem (measurableSet_needleInterval t_pts c k)] with τ hτ_bar hτ_k
      have hγ := coord_mem_closedBall_of_norm_le (hR u_bar τ (hIcc_k hτ_k)) i j
      have hF1 := (hM_F (x_bar τ, ω k) ⟨hγ, hω k⟩).trans (le_max_left M_F 0)
      have hF2 := (hM_F (x_bar τ, u_bar.toLp τ) ⟨hγ, hτ_bar⟩).trans (le_max_left M_F 0)
      have hp_dist : ‖p τ - p (t_pts k)‖ ≤ η_p := (hp_ball (lt_of_le_of_lt (hdist_k k τ hτ_k)
        (lt_of_lt_of_le hr_norm_lt ((min_le_left _ _).trans (min_le_left _ _))))).le
      have hF_bd : ‖F (x_bar τ) (ω k) - F (x_bar τ) (u_bar.toLp τ)‖ ≤ 2 * M_F' :=
        (norm_sub_le _ _).trans ((add_le_add hF1 hF2).trans_eq (by ring))
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hp_dist hF_bd (norm_nonneg _) (by positivity))
    have hint := norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, hvol_k] at hint
    exact hint.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one : 2 * M_F' ≤ 2 * M_F' + 1) (by positivity))
      hck_le_norm (hc_nn k) (by positivity)).trans ((by
      dsimp only [η_p]; field_simp [show (2 * M_F' + 1) ≠ 0 by positivity] :
      η_p * (2 * M_F' + 1) * ‖c‖ = (ε / (3 * ((r : ℝ) + 1))) * ‖c‖) ▸
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)) (norm_nonneg c)))
  have h2_le : |∫ τ in needleInterval t_pts c k, φ₂ τ| ≤ (ε / 3) * ‖c‖ := by
    have hpt : ∀ᵐ τ ∂(volume.restrict (needleInterval t_pts c k)), ‖φ₂ τ‖ ≤ M_pk * η_F := by
      filter_upwards [ae_restrict_mem (measurableSet_needleInterval t_pts c k)] with τ hτ_k
      have hF_dist : ‖F (x_bar τ) (ω k) - F (x_bar (t_pts k)) (ω k)‖ ≤ η_F :=
        (hF_ball (lt_of_le_of_lt (hdist_k k τ hτ_k)
          (lt_of_lt_of_le hr_norm_lt ((min_le_left _ _).trans (min_le_right _ _))))).le
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (le_add_of_nonneg_right zero_le_one : ‖p (t_pts k)‖ ≤ M_pk)
          hF_dist (norm_nonneg _) hMp_pos.le)
    have hint := norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, hvol_k] at hint
    exact hint.trans ((mul_le_mul_of_nonneg_left hck_le_norm (by positivity)).trans ((by
      dsimp only [η_F]; field_simp [hMp_pos.ne'] :
      M_pk * η_F * ‖c‖ = (ε / (3 * ((r : ℝ) + 1))) * ‖c‖) ▸
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)) (norm_nonneg c)))
  have h3_le : |∫ τ in needleInterval t_pts c k, φ₃ τ| ≤ (ε / 3) * ‖c‖ := by
    have hFbar_ii_ab : IntervalIntegrable (fun τ ↦ F (x_bar τ) (u_bar.toLp τ)) volume a_k b_k :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab_k).mpr
        (hFbar_int.mono_set (Set.Icc_subset_Icc ha_ge0 hb_leT))
    have hphi3_eq : (∫ τ in needleInterval t_pts c k, φ₃ τ) =
        inner ℝ (p (t_pts k)) ((∫ τ in a_k..b_k, F (x_bar τ) (u_bar.toLp τ)) - c k • v₀) := by
      change (∫ τ in Set.Ioc a_k b_k,
        innerSL ℝ (p (t_pts k)) (F (x_bar τ) (u_bar.toLp τ) - v₀)) = _
      have hba : b_k - a_k = c k := by
        dsimp only [a_k, b_k]; rw [needleLeftOffset_eq_rightOffset_add]; ring
      rw [← intervalIntegral.integral_of_le hab_k,
        (innerSL ℝ (p (t_pts k))).intervalIntegral_comp_comm
          (hFbar_ii_ab.sub intervalIntegrable_const),
        intervalIntegral.integral_sub hFbar_ii_ab intervalIntegrable_const,
        intervalIntegral.integral_const, hba]
      rfl
    have hGij_eval : ∀ r' ∈ Set.Icc 0 T,
        G_ij r' = ∫ τ in (0 : ℝ)..r', F (x_bar τ) (u_bar.toLp τ) := fun r' hr' ↦ by
      obtain ⟨_C_e, _hC_e, hcar_e⟩ :=
        isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u_bar
      have hens_ii : IntervalIntegrable
          (fun τ ↦ ensembleField F (X_bar τ) (u_bar.toLp τ)) volume 0 r' :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr'.1).mpr
          ((hcar_e.integrableOn_comp hX_bar).mono_set (Set.Icc_subset_Icc_right hr'.2))
      exact ((ensembleEvalCLM' M N d i j).intervalIntegral_comp_comm hens_ii).symm
    have hFbar_ii_0a : IntervalIntegrable (fun τ ↦ F (x_bar τ) (u_bar.toLp τ)) volume 0 a_k :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha_ge0).mpr
        (hFbar_int.mono_set (Set.Icc_subset_Icc_right (hab_k.trans hb_leT)))
    have hdiff_decomp : (∫ τ in a_k..b_k, F (x_bar τ) (u_bar.toLp τ)) - c k • v₀ =
        (G_ij b_k - G_ij (t_pts k) - (b_k - t_pts k) • v₀) -
          (G_ij a_k - G_ij (t_pts k) - (a_k - t_pts k) • v₀) := by
      have hck_eq : c k = (b_k - t_pts k) - (a_k - t_pts k) := by
        dsimp only [a_k, b_k]; rw [needleLeftOffset_eq_rightOffset_add]; ring
      rw [hGij_eval a_k ⟨ha_ge0, hab_k.trans hb_leT⟩, hGij_eval b_k ⟨ha_ge0.trans hab_k, hb_leT⟩,
        ← intervalIntegral.integral_add_adjacent_intervals hFbar_ii_0a hFbar_ii_ab,
        hck_eq, sub_smul]; abel
    have hleb_pt : ∀ s : ℝ, |s - t_pts k| ≤ (r : ℝ) * ‖c‖ →
        ‖G_ij s - G_ij (t_pts k) - (s - t_pts k) • v₀‖ ≤ η_leb * ((r : ℝ) * ‖c‖) := fun s hs ↦ by
      have hdist : dist s (t_pts k) < δ_leb := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hs
          (lt_of_lt_of_le hr_norm_lt ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 := hleb_ball hdist
      simp only [Function.comp_apply] at h1
      rw [← Real.norm_eq_abs] at hs
      exact h1.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [hphi3_eq, hdiff_decomp]
    have htri : ‖(G_ij b_k - G_ij (t_pts k) - (b_k - t_pts k) • v₀) -
        (G_ij a_k - G_ij (t_pts k) - (a_k - t_pts k) • v₀)‖ ≤ 2 * η_leb * ((r : ℝ) + 1) * ‖c‖ := by
      have hr_le : η_leb * ((r : ℝ) * ‖c‖) ≤ η_leb * (((r : ℝ) + 1) * ‖c‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c))
          (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add (hleb_pt b_k hb_dist) (hleb_pt a_k ha_dist)).trans
        ((add_le_add hr_le hr_le).trans_eq (by ring)))
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _)).trans
      ((mul_le_mul (le_add_of_le_of_nonneg le_rfl zero_le_one) htri (norm_nonneg _)
        hMp_pos.le).trans_eq (by
        dsimp only [η_leb]; field_simp [hMp_pos.ne', (show ((r : ℝ) + 1) ≠ 0 by positivity)]; ring))
  rw [hsplit_k, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg c)]
  exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

private lemma isLittleO_needleErrState {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) (i : Fin M) (j : Fin N)
    {p : ℝ → StateVec d} (hp_cont : ContinuousOn p (Set.Icc 0 T)) :
    needleErrState hF hT hU u_bar (x₀ i + α i j)
      (fun τ ↦ ensembleTraj hF hT hU u_bar x₀ α τ i j) p t_pts ω hω
      =o[𝓝[nonnegOrthant r] (0 : EuclideanSpace ℝ (Fin r))] (fun c ↦ ‖c‖) := by
  let X_bar := ensembleTraj hF hT hU u_bar x₀ α
  have hX_bar := continuousOn_ensembleTraj hF hT hU u_bar x₀ α
  let x_bar : ℝ → StateVec d := fun τ ↦ X_bar τ i j
  have hx_bar : ContinuousOn x_bar (Set.Icc 0 T) := continuousOn_coord X_bar hX_bar i j
  let A : ℝ → StateVec d →L[ℝ] StateVec d := fun τ ↦ fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x_bar τ)
  have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar
  obtain ⟨δ₂, hδ₂, C₁, _hC₁_nn, hC₁_bound⟩ :=
    norm_ensembleTraj_multiNeedle_sub_le hF hT hU u_bar x₀ α t_pts ht_mem ω hω
  obtain ⟨C, hC_pos, hLip⟩ := hF.exists_lipschitz_const
  obtain ⟨R_U, hR_U⟩ := hU.isBounded.exists_norm_le
  let R_U' : ℝ := max R_U 0; let k_max : ℝ := C * (R_U' + 1)
  have hk_pos : 0 < k_max := by positivity
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let M_p' : ℝ := max M_p 0; let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let g : EuclideanSpace ℝ (Fin r) → ℝ := fun c ↦
    if c = 0 then 0 else ‖c‖⁻¹ * needleErrState hF hT hU u_bar (x₀ i + α i j) x_bar p t_pts ω hω c
  have hg_tendsto : Tendsto g (𝓝[nonnegOrthant r] 0) (𝓝 0) := by
    by_contra hnot; rw [Metric.tendsto_nhdsWithin_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε, hstep⟩ := hnot
    choose c hc_nn hc_dist hc_ge using fun n : ℕ ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity)
    have hc_tendsto : Tendsto c atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / η)
      refine ⟨N₀, fun n hn ↦ (hc_dist n).trans ?_⟩; rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < η * (n : ℝ) := by
        simpa only [mul_comm] using (div_lt_iff₀ hη).1 (hN₀.trans_le (Nat.cast_le.2 hn))
      nlinarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hc_tendsto) δ₂ hδ₂
    let f_seq : ℕ → ℝ → ℝ := fun n τ ↦
      let c_n := c (n + N₁)
      if c_n = 0 then 0 else
        ‖c_n‖⁻¹ * inner ℝ (p τ)
          (F (particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
              (x₀ i + α i j) τ) (multiNeedleRaw u_bar t_pts ω c_n τ) -
            F (x_bar τ) (multiNeedleRaw u_bar t_pts ω c_n τ) -
            A τ (particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
              (x₀ i + α i j) τ - x_bar τ))
    have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f_seq n) μ := by
      intro n; dsimp only [f_seq]; by_cases hc0 : c (n + N₁) = 0
      · simp only [hc0, ↓reduceIte]; exact aestronglyMeasurable_const
      · simp only [hc0, ↓reduceIte]; let c_n := c (n + N₁)
        have hxc_cont := continuousOn_particleTraj hF hT hU
          (multiNeedleControl hT hU u_bar t_pts ω hω c_n) (x₀ i + α i j)
        have hu_meas := aestronglyMeasurable_multiNeedleRaw u_bar t_pts ω c_n
        exact aestronglyMeasurable_const.mul
          ((continuous_inner (𝕜 := ℝ) (E := StateVec d)).comp_aestronglyMeasurable
            ((hp_cont.aestronglyMeasurable measurableSet_Icc).prodMk
              (((hF.continuous.comp_aestronglyMeasurable
                  ((hxc_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas)).sub
                (hF.continuous.comp_aestronglyMeasurable
                  ((hx_bar.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))).sub
                (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
                  (hAJ.1.prodMk ((hxc_cont.sub hx_bar).aestronglyMeasurable measurableSet_Icc))))))
    let B_dom : ℝ := M_p' * (2 * k_max * C₁)
    have hf_dom : ∀ n : ℕ, ∀ᵐ τ ∂μ, ‖f_seq n τ‖ ≤ B_dom := by
      intro n; dsimp only [f_seq]; by_cases hc0 : c (n + N₁) = 0
      · simp only [hc0, ↓reduceIte, norm_zero]
        exact Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right M_p 0) (by positivity)
      · simp only [hc0, ↓reduceIte]; let c_n := c (n + N₁)
        have hcn_pos : 0 < ‖c_n‖ := norm_pos_iff.2 hc0
        have hcn_mem : c_n ∈ nonnegOrthant r ∩ Metric.ball 0 δ₂ :=
          ⟨hc_nn (n + N₁), hN₁ (n + N₁) (Nat.le_add_left N₁ n)⟩
        filter_upwards [u_bar.ae_mem, ae_restrict_mem measurableSet_Icc] with τ hτ_bar hτT
        have hur_bd : ‖multiNeedleRaw u_bar t_pts ω c_n τ‖ ≤ R_U' :=
          (hR_U _ (multiNeedleRaw_mem u_bar t_pts ω hω c_n hτ_bar)).trans (le_max_left R_U 0)
        have hub_bd : ‖u_bar.toLp τ‖ ≤ R_U' := (hR_U _ hτ_bar).trans (le_max_left R_U 0)
        have hx_diff :
            ‖particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
                (x₀ i + α i j) τ - x_bar τ‖ ≤ C₁ * ‖c_n‖ :=
          (norm_coord_sub_le
            (ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n) x₀ α τ)
            (X_bar τ) i j).trans (hC₁_bound c_n hcn_mem τ hτT)
        have hLip1 : ‖F (particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
                (x₀ i + α i j) τ) (multiNeedleRaw u_bar t_pts ω c_n τ) -
              F (x_bar τ) (multiNeedleRaw u_bar t_pts ω c_n τ)‖ ≤ k_max * (C₁ * ‖c_n‖) :=
          (hLip _ (x_bar τ) (multiNeedleRaw u_bar t_pts ω c_n τ)).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
              hx_diff (norm_nonneg _) hk_pos.le)
        have hA_op : ‖A τ‖ ≤ k_max :=
          (hF.norm_fderiv_le hC_pos.le hLip (x_bar τ) (u_bar.toLp τ)).trans
            (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
        have hA_bd :
            ‖A τ (particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
                (x₀ i + α i j) τ - x_bar τ)‖ ≤ k_max * (C₁ * ‖c_n‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hA_op hx_diff (norm_nonneg _) hk_pos.le)
        have hp_bd : ‖p τ‖ ≤ M_p' := (hM_p τ hτT).trans (le_max_left M_p 0)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcn_pos)]
        exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul hp_bd
            ((norm_sub_le _ _).trans ((add_le_add hLip1 hA_bd).trans_eq
              (two_mul (k_max * (C₁ * ‖c_n‖))).symm))
            (norm_nonneg _) (by positivity)) (by positivity)).trans_eq
            (by dsimp only [B_dom]; field_simp [hcn_pos.ne']))
    have hfin_ne : ∀ᵐ τ ∂μ, ∀ k : Fin r, τ ≠ t_pts k := ae_all_iff.2 fun k ↦ by
      rw [ae_iff, (by ext x; simp : {τ : ℝ | ¬ (τ ≠ t_pts k)} = {t_pts k})]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_le_self {t_pts k}).trans (measure_singleton (t_pts k)).le)
    have hf_ae_zero : ∀ᵐ τ ∂μ, Tendsto (fun n ↦ f_seq n τ) atTop (𝓝 0) := by
      filter_upwards [u_bar.ae_mem, ae_restrict_mem measurableSet_Icc, hfin_ne]
        with τ hτ_bar hτT hτ_ne
      rw [Metric.tendsto_atTop]; intro η hη
      have hdiff := (hF.differentiable_state (u_bar.toLp τ) (x_bar τ)).hasFDerivAt.isLittleO
      rw [Asymptotics.isLittleO_iff] at hdiff
      obtain ⟨ρ, hρ_pos, hρ_bound⟩ := Metric.eventually_nhds_iff.1
        (hdiff (div_pos hη (by positivity : 0 < (M_p' + 1) * (C₁ + 1))))
      let ds : Finset ℝ := insert 1 (Finset.univ.image fun k : Fin r ↦ |τ - t_pts k|)
      have hd_pos : ∀ s ∈ ds, 0 < s := fun s hs ↦ (Finset.mem_insert.mp hs).elim
        (fun h ↦ h ▸ zero_lt_one) fun hs_img ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs_img
          exact abs_pos.2 (sub_ne_zero.2 (hτ_ne k))
      let d_min : ℝ := ds.min' (Finset.insert_nonempty _ _)
      have hd_min_pos : 0 < d_min := (Finset.lt_min'_iff _ _).2 hd_pos
      let δ_lim : ℝ := min (d_min / ((r : ℝ) + 1)) (ρ / (C₁ + 1))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hc_tendsto) δ_lim (by positivity)
      refine ⟨N₂, fun n hn ↦ ?_⟩; dsimp only [f_seq]; by_cases hc0 : c (n + N₁) = 0
      · simp [hc0, hη]
      · simp only [hc0, ↓reduceIte]; let c_n := c (n + N₁)
        have hcn_pos : 0 < ‖c_n‖ := norm_pos_iff.2 hc0
        have hcn_lt : ‖c_n‖ < δ_lim := by
          simpa only [dist_zero_right] using hN₂ (n + N₁) (hn.trans (Nat.le_add_right n N₁))
        have hnot_needle : ∀ k : Fin r, τ ∉ needleInterval t_pts c_n k := by
          intro k ⟨hτk1, hτk2⟩; have := needleLeftOffset_le_sum (hc_nn (n + N₁)) k
          have := needleRightOffset_nonneg (hc_nn (n + N₁)) k; have := sum_coord_le_norm c_n
          have hle1 : |τ - t_pts k| ≤ (r : ℝ) * ‖c_n‖ := abs_le.2 ⟨by linarith, by linarith⟩
          have hlt2 : (r : ℝ) * ‖c_n‖ < d_min := r_mul_norm_lt (hcn_lt.trans_le (min_le_left _ _))
          have hdk := Finset.min'_le ds |τ - t_pts k| (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
          linarith
        have hur_eq : multiNeedleRaw u_bar t_pts ω (c (n + N₁)) τ = u_bar.toLp τ :=
          multiNeedleRaw_eq_base_of_notMem u_bar t_pts ω c_n hnot_needle
        let z_n : StateVec d :=
          particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
            (x₀ i + α i j) τ - x_bar τ
        have hz_le : ‖z_n‖ ≤ C₁ * ‖c_n‖ := (norm_coord_sub_le
          (ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n) x₀ α τ)
          (X_bar τ) i j).trans
          (hC₁_bound c_n ⟨hc_nn (n + N₁), hN₁ (n + N₁) (Nat.le_add_left N₁ n)⟩ τ hτT)
        have htay := hρ_bound (by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact (show ‖z_n‖ ≤ (C₁ + 1) * ‖c_n‖ by nlinarith [norm_nonneg c_n]).trans_lt
            ((mul_lt_mul_of_pos_left (hcn_lt.trans_le (min_le_right _ _)) (by positivity)).trans_eq
              (mul_div_cancel₀ ρ (by positivity))))
        rw [add_sub_cancel_left] at htay
        have hxc_eq : particleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c_n)
            (x₀ i + α i j) τ = x_bar τ + z_n := (add_sub_cancel (x_bar τ) _).symm
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hcn_pos),
          hur_eq, hxc_eq, add_sub_cancel_left, ← Real.norm_eq_abs]
        have hp_bd : ‖p τ‖ ≤ M_p' := (hM_p τ hτT).trans (le_max_left M_p 0)
        have hp_lt : ‖p τ‖ < M_p' + 1 := hp_bd.trans_lt (lt_add_one M_p')
        have hz_le' : ‖z_n‖ ≤ (C₁ + 1) * ‖c_n‖ :=
          hz_le.trans (mul_le_mul_of_nonneg_right (by linarith) hcn_pos.le)
        have hF_le : ‖F (x_bar τ + z_n) (u_bar.toLp τ) - F (x_bar τ) (u_bar.toLp τ) -
            A τ z_n‖ ≤ (η / ((M_p' + 1) * (C₁ + 1))) * ((C₁ + 1) * ‖c_n‖) :=
          htay.trans (mul_le_mul_of_nonneg_left hz_le' (by positivity))
        have hprod_lt : ‖p τ‖ * ‖F (x_bar τ + z_n) (u_bar.toLp τ) - F (x_bar τ) (u_bar.toLp τ) -
            A τ z_n‖ < (M_p' + 1) * ((η / ((M_p' + 1) * (C₁ + 1))) * ((C₁ + 1) * ‖c_n‖)) :=
          mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp_lt hF_le (norm_nonneg _) (by positivity)
        calc ‖c_n‖⁻¹ * ‖inner ℝ (p τ) (F (x_bar τ + z_n) (u_bar.toLp τ) -
                F (x_bar τ) (u_bar.toLp τ) - A τ z_n)‖
            ≤ ‖c_n‖⁻¹ * (‖p τ‖ * ‖F (x_bar τ + z_n) (u_bar.toLp τ) -
                F (x_bar τ) (u_bar.toLp τ) - A τ z_n‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
          _ < ‖c_n‖⁻¹ * ((M_p' + 1) *
                ((η / ((M_p' + 1) * (C₁ + 1))) * ((C₁ + 1) * ‖c_n‖))) :=
              mul_lt_mul_of_pos_left hprod_lt (inv_pos.2 hcn_pos)
          _ = η := by
              have hM1 : M_p' + 1 ≠ 0 := by positivity
              have hC1 : C₁ + 1 ≠ 0 := by positivity
              field_simp [hcn_pos.ne', hM1, hC1]
    have hdom_tendsto := tendsto_integral_of_dominated_convergence
      (fun _ : ℝ ↦ B_dom) hf_meas (integrable_const B_dom) hf_dom hf_ae_zero
    simp only [integral_zero] at hdom_tendsto
    have hg_eq_int : ∀ n : ℕ, g (c (n + N₁)) = ∫ τ, f_seq n τ ∂μ := fun n ↦ by
      dsimp only [g, f_seq]; by_cases hc0 : c (n + N₁) = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]; rw [integral_const_mul]; rfl
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hdom_tendsto ε hε
    have hN₃' := hN₃ N₃ le_rfl
    rw [← hg_eq_int N₃] at hN₃'
    exact not_lt_of_ge (hc_ge (N₃ + N₁)) hN₃'
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg_tendsto ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin r)) hδ] with c hc_ball hc_nn
  by_cases hc0 : c = 0
  · subst hc0; simp [needleErrState]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
    have h1 := hbound hc_nn hc_ball; dsimp only [g] at h1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc0), dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.2 hpos), inv_mul_lt_iff₀ hpos, mul_comm ‖c‖] at h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg c)]; exact h1.le

private lemma hasLittleO_single_coord_needle {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_leb : ∀ k : Fin r,
      IsEnsembleLebesguePoint F T U u_bar (ensembleTraj hF hT hU u_bar x₀ α) (t_pts k))
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) (i : Fin M) (j : Fin N) (e : StateVec d) :
    (fun c : EuclideanSpace ℝ (Fin r) ↦ inner ℝ e
      ((ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α T -
        ensembleTraj hF hT hU u_bar x₀ α T - ∑ k : Fin r,
          c k • ensemblePropagator hF hT hU u_bar
            (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
            (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))) i j))
      =o[𝓝[nonnegOrthant r] (0 : EuclideanSpace ℝ (Fin r))] (fun c ↦ ‖c‖) := by
  have ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T := fun k ↦ (ht_leb k).1
  have hx_bar : ContinuousOn (fun τ ↦ ensembleTraj hF hT hU u_bar x₀ α τ i j) (Set.Icc 0 T) :=
    continuousOn_coord _ (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j
  have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_bar
  obtain ⟨p, hp_ac, hp_T, hp_ode, _hp_ae, _hp_uniq⟩ :=
    ODE.existsUnique_backwardAdjointSol hT hAJ.1 hAJ.2 (integrableOn_zero (μ := volume)) e
  have hp_cont : ContinuousOn p (Set.Icc 0 T) := Set.uIcc_of_le hT ▸ hp_ac.continuousOn
  obtain ⟨δ₁, hδ₁, hdisj_fn⟩ := needleInterval_disjoint_and_subset t_pts ht_mem
  refine ((isLittleO_finset_sum fun k : Fin r ↦
    isLittleO_needleErrCtrl_k hF hT hU u_bar x₀ α t_pts ht_leb ω hω i j hp_cont hdisj_fn hδ₁ k).add
    (isLittleO_needleErrState hF hT hU u_bar x₀ α t_pts ht_mem ω hω i j hp_cont)).congr'
    ?_ EventuallyEq.rfl
  change ∀ᶠ c in 𝓝[nonnegOrthant r] (0 : EuclideanSpace ℝ (Fin r)), _
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin r)) hδ₁] with c hc_ball hc_nn
  exact (inner_needle_error_eq hF hT hU u_bar x₀ α t_pts ht_mem ω hω i j e hp_T hp_cont
    (fun t ht ↦ by simpa only [add_zero] using hp_ode t ht) hdisj_fn ⟨hc_nn, hc_ball⟩).symm

/-- First-order Taylor expansion of the terminal ensemble state along `multiNeedleControl`:
`X^{u_c}(T) = X_bar(T) + ∑_{k=1}^r c_k ℳ(t_k, T) W_k + o(‖c‖)` as `c → 0` in `ℝ^r_+`. -/
theorem hasLittleO_ensembleTraj_multiNeedle {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_leb : ∀ k : Fin r,
      IsEnsembleLebesguePoint F T U u_bar (ensembleTraj hF hT hU u_bar x₀ α) (t_pts k))
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) :
    (fun c : EuclideanSpace ℝ (Fin r) ↦
      ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α T -
        (ensembleTraj hF hT hU u_bar x₀ α T + ∑ k : Fin r,
          c k • ensemblePropagator hF hT hU u_bar
            (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
            (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))))
      =o[𝓝[nonnegOrthant r] (0 : EuclideanSpace ℝ (Fin r))] (fun c ↦ ‖c‖) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  let E_rem : EuclideanSpace ℝ (Fin r) → EnsembleState M N d := fun c ↦
    ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α T -
      ensembleTraj hF hT hU u_bar x₀ α T - ∑ k : Fin r,
        c k • ensemblePropagator hF hT hU u_bar
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
          (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))
  have hsingle_op : ∀ (i : Fin M) (j : Fin N), ‖singleEnsembleCLM M N d i j‖ ≤ 1 := fun i j ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    have hinner : ∀ i' : Fin M,
        ‖(singleEnsembleCLM M N d i j a).ofLp i'‖ ^ 2 =
          ∑ j' : Fin N, ‖singleEnsembleCLM M N d i j a i' j'‖ ^ 2 :=
      fun i' ↦ by rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hinner]
    rw [Finset.sum_eq_single i (fun i' _ hne ↦ Finset.sum_eq_zero fun j' _ ↦ by
      change ‖(if hi : i' = i then if hj : j' = j then a else 0 else 0)‖ ^ 2 = 0; simp [hne])
      (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_single j (fun j' _ hne ↦ by
        change ‖(if hi : i = i then if hj : j' = j then a else 0 else 0)‖ ^ 2 = 0; simp [hne])
        (fun h ↦ absurd (Finset.mem_univ j) h),
      (show singleEnsembleCLM M N d i j a i j = a by
        change (if hi : i = i then if hj : j = j then a else 0 else 0) = a; simp), one_mul]
  have hnorm_bound : ∀ c : EuclideanSpace ℝ (Fin r),
      ‖E_rem c‖ ≤ ∑ i : Fin M, ∑ j : Fin N, ∑ q : Fin d, ‖inner ℝ (b q) ((E_rem c) i j)‖ := by
    intro c; have hexp : E_rem c = ∑ i : Fin M, ∑ j : Fin N, ∑ q : Fin d,
        singleEnsembleCLM M N d i j ((inner ℝ (b q) ((E_rem c) i j)) • b q) := by
      conv_lhs => rw [ensemble_eq_sum_single M N d (E_rem c)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [← b.sum_repr' ((E_rem c) i j), map_sum]
    conv_lhs => rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hsingle_op i j) (norm_nonneg _)).trans_eq
        (by rw [one_mul, norm_smul, b.norm_eq_one, mul_one]))
  have hE_eq : (fun c : EuclideanSpace ℝ (Fin r) ↦
        ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α T -
          (ensembleTraj hF hT hU u_bar x₀ α T + ∑ k : Fin r,
            c k • ensemblePropagator hF hT hU u_bar
              (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
              (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k)))) = E_rem := by
    ext c; dsimp only [E_rem]; abel_nf
  rw [hE_eq]; refine (Asymptotics.isBigO_iff.2 ⟨1, Eventually.of_forall fun c ↦ ?_⟩).trans_isLittleO
    (isLittleO_finset_sum fun i ↦ isLittleO_finset_sum fun j ↦ isLittleO_finset_sum fun q ↦
      (hasLittleO_single_coord_needle hF hT hU u_bar x₀ α t_pts ht_leb ω hω i j (b q)).norm_left)
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact hnorm_bound c

section NeedleCone

variable {M N d m : ℕ} {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
  {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
  (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
  (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ) (ω : Fin r → ControlVec m)

/-- Linear generator map `c ↦ ∑_{k=1}^r c_k ℳ(t_k, T) W_k` from `ℝ^r` into `((ℝ^d)^N)^M`
whose image on `nonnegOrthant r` is the Boltyanski needle approximating cone `\mathbf{R}`. -/
@[expose] noncomputable def needleConeLinearMap :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EnsembleState M N d where
  toFun c := ∑ k : Fin r,
    c k • ensemblePropagator hF hT hU u_bar (continuousOn_ensembleTraj hF hT hU u_bar x₀ α)
      (t_pts k) T (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k))
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional unfolding of `needleConeLinearMap`. -/
theorem needleConeLinearMap_def (c : EuclideanSpace ℝ (Fin r)) :
    needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω c =
      ∑ k : Fin r, c k • ensemblePropagator hF hT hU u_bar
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
        (needleDir hF hT hU u_bar x₀ α (t_pts k) (ω k)) := rfl

/-- Evaluation of `needleConeLinearMap` at `c : EuclideanSpace ℝ (Fin r)`. -/
@[simp, grind =]
theorem needleConeLinearMap_apply (c : EuclideanSpace ℝ (Fin r)) :
    needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω c =
      ∑ k : Fin r, c k • ensemblePropagator hF hT hU u_bar
        (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) (t_pts k) T
        (ensembleField F (ensembleTraj hF hT hU u_bar x₀ α (t_pts k)) (ω k) -
          ensembleField F (ensembleTraj hF hT hU u_bar x₀ α (t_pts k))
            (u_bar.toLp (t_pts k))) := rfl

/-- Coordinate evaluation of `needleConeLinearMap` at `(i, j)`. -/
theorem needleConeLinearMap_coord (c : EuclideanSpace ℝ (Fin r)) (i : Fin M) (j : Fin N) :
    needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω c i j =
      ∑ k : Fin r, c k • particlePropagator hF hT hU u_bar
        (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
          (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (t_pts k) T
        (F (ensembleTraj hF hT hU u_bar x₀ α (t_pts k) i j) (ω k) -
          F (ensembleTraj hF hT hU u_bar x₀ α (t_pts k) i j) (u_bar.toLp (t_pts k))) := by
  rw [needleConeLinearMap_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ensemblePropagator_apply,
    PiLp.sub_apply, ensembleField_apply]

/-- Coordinatewise positive-span inclusion for the needle cone: every element of
`\mathbf{R} = L(\mathbb{R}^r_+)` projects in each `(i, j)` slot into the single-particle
positive span `\mathrm{span}^+_{k=1..r} \{ M^{i,j}(t_k, T) w_k^{i,j} \}`. -/
theorem needleCone_subset_product {V : EnsembleState M N d}
    (hV : V ∈ (needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω) '' nonnegOrthant r) :
    ∀ (i : Fin M) (j : Fin N),
      V i j ∈ (fun c : EuclideanSpace ℝ (Fin r) ↦
        ∑ k : Fin r, c k • particlePropagator hF hT hU u_bar
          (continuousOn_coord (ensembleTraj hF hT hU u_bar x₀ α)
            (continuousOn_ensembleTraj hF hT hU u_bar x₀ α) i j) (t_pts k) T
          (F (ensembleTraj hF hT hU u_bar x₀ α (t_pts k) i j) (ω k) -
            F (ensembleTraj hF hT hU u_bar x₀ α (t_pts k) i j)
              (u_bar.toLp (t_pts k)))) '' nonnegOrthant r := by
  obtain ⟨c, hc, rfl⟩ := hV
  exact fun i j ↦ ⟨c, hc, (needleConeLinearMap_coord hF hT hU u_bar x₀ α t_pts ω c i j).symm⟩

/-- **Local reachable-ball Boltyanski approximating cone**
(Proposition `\label{prop:appr_reachable}`): for any `ε₀ > 0`, `r > 0`, Lebesgue points
`t_pts : Fin r → ℝ`, and `ω : Fin r → U`, the needle cone
`(needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω) '' nonnegOrthant r` is a Boltyanski
approximating cone at `X_bar(T)` to the image of `Metric.ball u_bar ε₀` under the terminal-state
map. -/
theorem isBoltyanskiCone_reachableBall {hr : 0 < r}
    (ht_leb : ∀ k : Fin r,
      IsEnsembleLebesguePoint F T U u_bar (ensembleTraj hF hT hU u_bar x₀ α) (t_pts k))
    (hω : ∀ k, ω k ∈ U) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Optimization.IsBoltyanskiCone
      ((fun u : AdmissibleControl T m U ↦ ensembleTraj hF hT hU u x₀ α T) '' Metric.ball u_bar ε₀)
      (ensembleTraj hF hT hU u_bar x₀ α T)
      ((needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω) '' nonnegOrthant r) := by
  obtain ⟨δ, hδ, hV_on⟩ :=
    continuousOn_multiNeedleControl hT hU u_bar t_pts (fun k ↦ (ht_leb k).1) ω hω
  obtain ⟨K, _hK_nn, hdist⟩ := dist_multiNeedleControl_le hT hU u_bar t_pts ω hω
  have hy_cont : Continuous (fun u : AdmissibleControl T m U ↦ ensembleTraj hF hT hU u x₀ α T) :=
    Metric.continuous_iff.2 fun u η hη ↦
      let ⟨ρ, hρ, hball⟩ := exists_ball_subset_c0_ball_ensembleTraj hF hT hU x₀ α u (half_pos hη)
      ⟨ρ, hρ, fun u' hu' ↦ by
        rw [dist_eq_norm]; exact (hball u' hu' T ⟨hT, le_rfl⟩).trans_lt (half_lt_self hη)⟩
  have hV_at0 : ContinuousAt (multiNeedleControl hT hU u_bar t_pts ω hω) 0 :=
    Metric.continuousAt_iff.2 fun η hη ↦ ⟨η ^ 2 / ((K + 1) ^ 2), by positivity, fun c hc ↦ by
      rw [dist_zero_right] at hc
      exact ((hdist c 0).trans_eq (by rw [sub_zero])).trans_lt
        (((mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one : K ≤ K + 1) (Real.sqrt_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (norm_nonneg _) hc) (by positivity))).trans_eq
          (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hη.le, Real.sqrt_sq (by positivity)];
              exact mul_div_cancel₀ η (by positivity)))⟩
  exact Optimization.isBoltyanskiCone_image_ball_of_variation hε₀ hr
    (nonnegOrthant_nonempty r) (convex_nonnegOrthant r) (fun _ hc _ ht ↦ isCone_nonnegOrthant hc ht)
    (needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω) hδ
    (multiNeedleControl_zero hT hU u_bar t_pts ω hω) hV_at0 (hy_cont.comp_continuousOn hV_on)
    (hasLittleO_ensembleTraj_multiNeedle hF hT hU u_bar x₀ α t_pts ht_leb ω hω)

/-- **Global reachable-set Boltyanski approximating cone**
(Proposition `\label{prop:appr_reachable}`): for any `r > 0`, Lebesgue points `t_pts : Fin r → ℝ`,
and `ω : Fin r → U`, the needle cone
`(needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω) '' nonnegOrthant r` is a Boltyanski
approximating cone at `X_bar(T)` to the full reachable set
`\mathcal{R} = \{ X^u(T) \mid u \in \mathcal{U} \}`. -/
theorem isBoltyanskiCone_reachableSet {hr : 0 < r}
    (ht_leb : ∀ k : Fin r,
      IsEnsembleLebesguePoint F T U u_bar (ensembleTraj hF hT hU u_bar x₀ α) (t_pts k))
    (hω : ∀ k, ω k ∈ U) :
    Optimization.IsBoltyanskiCone
      (Set.range fun u : AdmissibleControl T m U ↦ ensembleTraj hF hT hU u x₀ α T)
      (ensembleTraj hF hT hU u_bar x₀ α T)
      ((needleConeLinearMap hF hT hU u_bar x₀ α t_pts ω) '' nonnegOrthant r) :=
  (isBoltyanskiCone_reachableBall hF hT hU u_bar x₀ α t_pts ω (hr := hr) ht_leb hω
    zero_lt_one).mono (Set.image_subset_range _ _)

end NeedleCone

end ReachableExpansion

end Papers.arxiv_2310_17584

end
