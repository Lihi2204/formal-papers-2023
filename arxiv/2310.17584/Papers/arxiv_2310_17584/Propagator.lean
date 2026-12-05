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

public import Papers.arxiv_2310_17584.Model

/-!
# Linearized Fundamental Propagators and Backward Adjoint Duality

Formalization of the linearized variational propagators and backward adjoint duality used in
Section 3.2 (Proposition `\label{prop:appr_reachable}` and product factorization) of Cipriani,
Scagliotti, and Wöhrer, "A minimax optimal control approach for robust neural ODEs"
(`arXiv:2310.17584`):

1. **Particle and ensemble fundamental propagators**: `particlePropagator` (`M^{i,j}(s, t)`) and
   `ensemblePropagator` (`ℳ(s, t)`), with coordinatewise product factorization
   `ensemblePropagator_apply`.
2. **Initial identities, integral equations, and continuity**: `particlePropagator_self`,
   `particlePropagator_eq_add_intervalIntegral`, `continuousOn_particlePropagator_apply`,
   `continuousOn_particlePropagator`, `ensemblePropagator_self`,
   `continuousOn_ensemblePropagator_apply`, and `ensemblePropagator_eq_add_intervalIntegral`.
3. **Backward adjoint duality**: `inner_backwardAdjoint_ensemblePropagator` relating `ℳ(s, T)` to
   solutions of the backward adjoint ODE.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

section Propagator

/-- Coordinate projection of an ensemble trajectory `X : ℝ → EnsembleState M N d` preserves
continuity on `[0, T]`. -/
theorem continuousOn_coord {M N d : ℕ} {T : ℝ}
    (X : ℝ → EnsembleState M N d) (hX : ContinuousOn X (Set.Icc 0 T))
    (i : Fin M) (j : Fin N) :
    ContinuousOn (fun t ↦ X t i j) (Set.Icc 0 T) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ StateVec d) j).comp
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ PerturbedStates N d) i)).comp_continuousOn hX

private noncomputable def ensembleToPiCLM' (M N d : ℕ) :
    EnsembleState M N d →L[ℝ] (Fin M → Fin N → StateVec d) :=
  ContinuousLinearMap.pi fun i ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ StateVec d)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin M ↦ PerturbedStates N d)).toContinuousLinearMap)

private noncomputable def piToEnsembleCLM' (M N d : ℕ) :
    (Fin M → Fin N → StateVec d) →L[ℝ] EnsembleState M N d :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin M ↦ PerturbedStates N d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N ↦ StateVec d)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj i))

private noncomputable def ensembleEvalCLM' (M N d : ℕ) (i : Fin M) (j : Fin N) :
    EnsembleState M N d →L[ℝ] StateVec d :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp (ensembleToPiCLM' M N d))

@[simp]
private lemma ensembleEvalCLM'_apply (M N d : ℕ) (i : Fin M) (j : Fin N)
    (X : EnsembleState M N d) : ensembleEvalCLM' M N d i j X = X i j := rfl

private noncomputable def singleEnsembleCLM (M N d : ℕ) (i : Fin M) (j : Fin N) :
    StateVec d →L[ℝ] EnsembleState M N d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i' ↦ WithLp.toLp 2 fun j' ↦
        if hi : i' = i then if hj : j' = j then v else 0 else 0
      map_add' := fun v₁ v₂ ↦ by
        refine PiLp.ext fun i' ↦ PiLp.ext fun j' ↦ ?_
        by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
      map_smul' := fun a v ↦ by
        refine PiLp.ext fun i' ↦ PiLp.ext fun j' ↦ ?_
        by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj] }

private lemma ensemble_eq_sum_single (M N d : ℕ) (W : EnsembleState M N d) :
    W = ∑ i : Fin M, ∑ j : Fin N, singleEnsembleCLM M N d i j (W i j) := by
  refine PiLp.ext fun i' ↦ PiLp.ext fun j' ↦ ?_
  change W i' j' = ((∑ i : Fin M, ∑ j : Fin N, singleEnsembleCLM M N d i j (W i j)).ofLp i').ofLp j'
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i' (fun i _ hne ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (if hi : i' = i then if hj : j' = j then W i j else 0 else 0) = 0
    simp [hne.symm]) (fun hnot ↦ absurd (Finset.mem_univ i') hnot),
    Finset.sum_eq_single j' (fun j _ hne ↦ by
      change (if hi : i' = i' then if hj : j' = j then W i' j else 0 else 0) = 0
      simp [hne.symm]) (fun hnot ↦ absurd (Finset.mem_univ j') hnot)]
  change W i' j' = (if hi : i' = i' then if hj : j' = j' then W i' j' else 0 else 0)
  simp

private theorem particleCaratheodoryLin {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ODE.IsCaratheodoryLipschitzOn
      (fun τ v ↦ fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ) v + 0) s T
      (fun τ ↦ ‖fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)‖) := by
  have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx
  have hsub : Set.Icc s T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hs.1
  exact ODE.isCaratheodoryLipschitzOn_linear hs.2
    (hAJ.1.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hAJ.2.mono_set hsub) (integrableOn_zero (μ := volume))

private noncomputable def particlePropagatorAux {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc s T) :
    StateVec d →ₗ[ℝ] StateVec d :=
  let hf := particleCaratheodoryLin hF hT u_bar hx hs
  { toFun := fun v ↦ hf.forwardSol v t
    map_add' := fun v₁ v₂ ↦ by
      have hcont : ContinuousOn (fun r ↦ hf.forwardSol v₁ r + hf.forwardSol v₂ r)
          (Set.Icc s T) :=
        (hf.continuousOn_forwardSol v₁).add (hf.continuousOn_forwardSol v₂)
      have hint : ∀ r ∈ Set.Icc s T,
          hf.forwardSol v₁ r + hf.forwardSol v₂ r = (v₁ + v₂) +
            ∫ τ in s..r, (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)
              (hf.forwardSol v₁ τ + hf.forwardSol v₂ τ) + 0) := by
        intro r hr
        have h1 := hf.forwardSol_eq_add_intervalIntegral v₁ r hr
        have h2 := hf.forwardSol_eq_add_intervalIntegral v₂ r hr
        have hi1 : IntervalIntegrable (fun τ ↦
            fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ) (hf.forwardSol v₁ τ) + 0)
            volume s r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hf.integrableOn_comp (hf.continuousOn_forwardSol v₁)).mono_set
              (Set.Icc_subset_Icc_right hr.2))
        have hi2 : IntervalIntegrable (fun τ ↦
            fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ) (hf.forwardSol v₂ τ) + 0)
            volume s r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hf.integrableOn_comp (hf.continuousOn_forwardSol v₂)).mono_set
              (Set.Icc_subset_Icc_right hr.2))
        rw [h1, h2]
        have hadd_eq :
            (∫ τ in s..r, (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)
              (hf.forwardSol v₁ τ + hf.forwardSol v₂ τ) + 0)) =
            (∫ τ in s..r, (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)
              (hf.forwardSol v₁ τ) + 0)) +
            (∫ τ in s..r, (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)
              (hf.forwardSol v₂ τ) + 0)) := by
          rw [← intervalIntegral.integral_add hi1 hi2]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          simp only [map_add, add_zero]
        rw [hadd_eq]
        abel
      exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hcont hint ht).symm
    map_smul' := fun c v ↦ by
      have hcont : ContinuousOn (fun r ↦ c • hf.forwardSol v r) (Set.Icc s T) :=
        (continuous_const_smul c).comp_continuousOn (hf.continuousOn_forwardSol v)
      have hint : ∀ r ∈ Set.Icc s T,
          c • hf.forwardSol v r = c • v +
            ∫ τ in s..r, (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)
              (c • hf.forwardSol v τ) + 0) := by
        intro r hr
        have h1 := hf.forwardSol_eq_add_intervalIntegral v r hr
        rw [h1, smul_add]
        congr 1
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [map_smul, add_zero]
      exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hcont hint ht).symm }

/-- Linearized fundamental propagator `M(s, t)` along `(x, u_bar)` solving
`V(t) = v + ∫ τ in s..t, D_x F(x(τ), u_bar(τ)) V(τ)` for `0 ≤ s ≤ t ≤ T`. -/
noncomputable def particlePropagator {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (_hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) (s t : ℝ) :
    StateVec d →L[ℝ] StateVec d :=
  if hst : s ∈ Set.Icc 0 T ∧ t ∈ Set.Icc s T then
    LinearMap.toContinuousLinearMap (particlePropagatorAux hF hT u_bar hx hst.1 hst.2)
  else
    ContinuousLinearMap.id ℝ (StateVec d)

private lemma particlePropagator_eq_forwardSol {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc s T) (v : StateVec d) :
    particlePropagator hF hT hU u_bar hx s t v =
      (particleCaratheodoryLin hF hT u_bar hx hs).forwardSol v t := by
  dsimp only [particlePropagator]
  rw [dite_eq_left ⟨hs, ht⟩]
  rfl

/-- Initial identity `M(s, s) v = v` for `s ∈ [0, T]`. -/
theorem particlePropagator_self {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T) (v : StateVec d) :
    particlePropagator hF hT hU u_bar hx s s v = v := by
  rw [particlePropagator_eq_forwardSol hF hT hU u_bar hx hs ⟨le_rfl, hs.2⟩ v]
  exact (particleCaratheodoryLin hF hT u_bar hx hs).forwardSol_initial v

/-- Linearized integral equation satisfied by `particlePropagator` on `[s, T]`. -/
theorem particlePropagator_eq_add_intervalIntegral {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc s T) (v : StateVec d) :
    particlePropagator hF hT hU u_bar hx s t v =
      v + ∫ τ in s..t,
        fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (x τ)
          (particlePropagator hF hT hU u_bar hx s τ v) := by
  rw [particlePropagator_eq_forwardSol hF hT hU u_bar hx hs ht v,
    (particleCaratheodoryLin hF hT u_bar hx hs).forwardSol_eq_add_intervalIntegral v t ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hτ
  rw [particlePropagator_eq_forwardSol hF hT hU u_bar hx hs ⟨hτ.1, hτ.2.trans ht.2⟩ v, add_zero]

/-- Continuity of `t ↦ particlePropagator hF hT hU u_bar hx s t v` on `[s, T]`. -/
theorem continuousOn_particlePropagator_apply {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T) (v : StateVec d) :
    ContinuousOn (fun t ↦ particlePropagator hF hT hU u_bar hx s t v) (Set.Icc s T) :=
  ((particleCaratheodoryLin hF hT u_bar hx hs).continuousOn_forwardSol v).congr
    fun _t ht ↦ particlePropagator_eq_forwardSol hF hT hU u_bar hx hs ht v

/-- Operator-norm continuity of `t ↦ particlePropagator hF hT hU u_bar hx s t` on `[s, T]`. -/
theorem continuousOn_particlePropagator {d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {x : ℝ → StateVec d}
    (hx : ContinuousOn x (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ContinuousOn (fun t ↦ particlePropagator hF hT hU u_bar hx s t) (Set.Icc s T) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  let L : ℝ → StateVec d →L[ℝ] StateVec d := particlePropagator hF hT hU u_bar hx s
  have hnorm_le : ∀ t₁ t₂ : ℝ, ‖L t₁ - L t₂‖ ≤ ∑ q : Fin d, ‖L t₁ (b q) - L t₂ (b q)‖ := by
    intro t₁ t₂
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun q _ ↦ norm_nonneg _) fun v ↦ ?_
    have hv : (L t₁ - L t₂) v = ∑ q : Fin d, ⟪b q, v⟫ • (L t₁ (b q) - L t₂ (b q)) := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul]
      rfl
    rw [hv]
    calc ‖∑ q : Fin d, ⟪b q, v⟫ • (L t₁ (b q) - L t₂ (b q))‖
        ≤ ∑ q : Fin d, ‖⟪b q, v⟫ • (L t₁ (b q) - L t₂ (b q))‖ := norm_sum_le _ _
      _ = ∑ q : Fin d, |⟪b q, v⟫| * ‖L t₁ (b q) - L t₂ (b q)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ q : Fin d, ‖v‖ * ‖L t₁ (b q) - L t₂ (b q)‖ := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc |⟪b q, v⟫| ≤ ‖b q‖ * ‖v‖ := abs_real_inner_le_norm (b q) v
            _ = 1 * ‖v‖ := by rw [b.norm_eq_one]
            _ = ‖v‖ := one_mul _
      _ = (∑ q : Fin d, ‖L t₁ (b q) - L t₂ (b q)‖) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  have hcont_q : ∀ q : Fin d, ∃ δ > 0, ∀ t₂ ∈ Set.Icc s T,
      dist t₂ t₁ < δ → dist (L t₂ (b q)) (L t₁ (b q)) < ε / ((d : ℝ) + 1) := fun q ↦
    Metric.continuousOn_iff.1
      (continuousOn_particlePropagator_apply hF hT hU u_bar hx hs (b q))
      t₁ ht₁ (ε / ((d : ℝ) + 1)) (div_pos hε (by positivity))
  choose δ_q hδ_pos hδ_q using hcont_q
  set δ : ℝ := (insert (1 : ℝ) (Finset.univ.image δ_q)).min' (Finset.insert_nonempty _ _)
  have hδ : 0 < δ := by
    rw [Finset.lt_min'_iff]
    rintro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact hδ_pos q
  refine ⟨δ, hδ, fun t₂ ht₂ ht_dist ↦ ?_⟩
  rw [dist_eq_norm]
  have hq_lt : ∀ q : Fin d, ‖L t₂ (b q) - L t₁ (b q)‖ < ε / ((d : ℝ) + 1) := fun q ↦ by
    rw [← dist_eq_norm]
    exact hδ_q q t₂ ht₂ (lt_of_lt_of_le ht_dist
      (Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ q)))))
  calc ‖L t₂ - L t₁‖
      ≤ ∑ q : Fin d, ‖L t₂ (b q) - L t₁ (b q)‖ := hnorm_le t₂ t₁
    _ ≤ ∑ _q : Fin d, ε / ((d : ℝ) + 1) :=
        Finset.sum_le_sum fun q _ ↦ (hq_lt q).le
    _ = (d : ℝ) * (ε / ((d : ℝ) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ < ((d : ℝ) + 1) * (ε / ((d : ℝ) + 1)) := by
        gcongr; linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Componentwise Fréchet derivative of `Z ↦ ensembleField F Z ω`. -/
theorem fderiv_ensembleField_apply {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    (X W : EnsembleState M N d) (ω : ControlVec m) (i : Fin M) (j : Fin N) :
    fderiv ℝ (fun Z ↦ ensembleField F Z ω) X W i j =
      fderiv ℝ (fun z ↦ F z ω) (X i j) (W i j) := by
  let L_pi : EnsembleState M N d →L[ℝ] (Fin M → Fin N → StateVec d) :=
    ContinuousLinearMap.pi fun i' ↦ ContinuousLinearMap.pi fun j' ↦
      (fderiv ℝ (fun z ↦ F z ω) (X i' j')).comp (ensembleEvalCLM' M N d i' j')
  have hpi : HasFDerivAt
      (fun Z : EnsembleState M N d ↦ fun i' : Fin M ↦ fun j' : Fin N ↦ F (Z i' j') ω) L_pi X := by
    rw [hasFDerivAt_pi]
    intro i'
    rw [hasFDerivAt_pi]
    intro j'
    exact (hF.differentiable_state ω (X i' j')).hasFDerivAt.comp X
      (ensembleEvalCLM' M N d i' j').hasFDerivAt
  have hens : HasFDerivAt (fun Z ↦ ensembleField F Z ω)
      ((piToEnsembleCLM' M N d).comp L_pi) X :=
    (piToEnsembleCLM' M N d).hasFDerivAt.comp X hpi
  rw [hens.fderiv]
  rfl

/-- Linearized ensemble fundamental propagator `ℳ(s, t)` along `(X, u_bar)` defined
componentwise by `ℳ(s, t) W i j = M^{i,j}(s, t) W_{i,j}`. -/
@[expose] noncomputable def ensemblePropagator {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X (Set.Icc 0 T)) (s t : ℝ) :
    EnsembleState M N d →L[ℝ] EnsembleState M N d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
        particlePropagator hF hT hU u_bar (continuousOn_coord X hX i j) s t (W i j)
      map_add' := fun W₁ W₂ ↦ by
        refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
        simp [map_add]
      map_smul' := fun c W ↦ by
        refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
        simp [map_smul] }

/-- Coordinatewise product factorization of `ensemblePropagator`. -/
@[simp, grind =]
theorem ensemblePropagator_apply {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X (Set.Icc 0 T)) (s t : ℝ)
    (W : EnsembleState M N d) (i : Fin M) (j : Fin N) :
    ensemblePropagator hF hT hU u_bar hX s t W i j =
      particlePropagator hF hT hU u_bar (continuousOn_coord X hX i j) s t (W i j) := rfl

/-- Initial identity `ℳ(s, s) W = W` for `s ∈ [0, T]`. -/
theorem ensemblePropagator_self {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (W : EnsembleState M N d) :
    ensemblePropagator hF hT hU u_bar hX s s W = W := by
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  rw [ensemblePropagator_apply]
  exact particlePropagator_self hF hT hU u_bar (continuousOn_coord X hX i j) hs (W i j)

/-- Continuity of `t ↦ ensemblePropagator hF hT hU u_bar hX s t W` on `[s, T]`. -/
theorem continuousOn_ensemblePropagator_apply {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (W : EnsembleState M N d) :
    ContinuousOn (fun t ↦ ensemblePropagator hF hT hU u_bar hX s t W) (Set.Icc s T) := by
  have hpi : ContinuousOn (fun t ↦ fun i : Fin M ↦ fun j : Fin N ↦
      particlePropagator hF hT hU u_bar (continuousOn_coord X hX i j) s t (W i j))
      (Set.Icc s T) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      continuousOn_particlePropagator_apply hF hT hU u_bar (continuousOn_coord X hX i j) hs (W i j)
  exact (piToEnsembleCLM' M N d).continuous.comp_continuousOn hpi

/-- Linearized ensemble integral equation satisfied by `ensemblePropagator` on `[s, T]`. -/
theorem ensemblePropagator_eq_add_intervalIntegral {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X (Set.Icc 0 T)) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc s T) (W : EnsembleState M N d) :
    ensemblePropagator hF hT hU u_bar hX s t W =
      W + ∫ τ in s..t,
        fderiv ℝ (fun Z ↦ ensembleField F Z (u_bar.toLp τ)) (X τ)
          (ensemblePropagator hF hT hU u_bar hX s τ W) := by
  have hensF := isRegularDynamics_ensembleField (M := M) (N := N) hF
  obtain ⟨C, hC_pos, hLip⟩ := hensF.exists_lipschitz_const
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hu_int : Integrable u_bar.toLp (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    (Lp.memLp u_bar.toLp).integrable one_le_two
  have hk_int : IntegrableOn (fun τ ↦ C * (‖u_bar.toLp τ‖ + 1)) (Set.Icc 0 T) :=
    (hu_int.norm.add (integrable_const (1 : ℝ))).const_mul C
  let V : ℝ → EnsembleState M N d := fun τ ↦ ensemblePropagator hF hT hU u_bar hX s τ W
  have hV_cont : ContinuousOn V (Set.Icc s T) :=
    continuousOn_ensemblePropagator_apply hF hT hU u_bar hX hs W
  let G : ℝ → EnsembleState M N d := fun τ ↦
    fderiv ℝ (fun Z ↦ ensembleField F Z (u_bar.toLp τ)) (X τ) (V τ)
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Icc s T)) := by
    have hsub : Set.Icc s T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hs.1
    have hsum_eq : G = fun τ ↦ ∑ i : Fin M, ∑ j : Fin N,
        singleEnsembleCLM M N d i j
          (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X τ i j) (V τ i j)) := by
      funext τ
      conv_lhs => rw [ensemble_eq_sum_single M N d (G τ)]
      refine Finset.sum_congr rfl fun (i : Fin M) _ ↦ Finset.sum_congr rfl fun (j : Fin N) _ ↦ ?_
      rw [fderiv_ensembleField_apply hF (X τ) (V τ) (u_bar.toLp τ) i j]
    rw [hsum_eq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state
      hF hT u_bar (continuousOn_coord X hX i j)
    have hV_ij : AEStronglyMeasurable (fun τ ↦ V τ i j) (volume.restrict (Set.Icc s T)) :=
      ((ensembleEvalCLM' M N d i j).continuous.comp_continuousOn hV_cont).aestronglyMeasurable
        measurableSet_Icc
    have hA_ij : AEStronglyMeasurable
        (fun τ ↦ fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X τ i j))
        (volume.restrict (Set.Icc s T)) :=
      hAJ.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    have happ : Continuous (fun p : (StateVec d →L[ℝ] StateVec d) × StateVec d ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (singleEnsembleCLM M N d i j).continuous.comp_aestronglyMeasurable
      (happ.comp_aestronglyMeasurable (hA_ij.prodMk hV_ij))
  obtain ⟨M_V, hM_V⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  have hG_int : IntervalIntegrable G volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    refine ((hk_int.mono_set (Set.Icc_subset_Icc hs.1 ht.2)).mul_const (max M_V 0)).mono'
      (hG_meas.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    have hτs : τ ∈ Set.Icc s T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hop : ‖fderiv ℝ (fun Z ↦ ensembleField F Z (u_bar.toLp τ)) (X τ)‖ ≤
        C * (‖u_bar.toLp τ‖ + 1) :=
      hensF.norm_fderiv_le hC_pos.le hLip (X τ) (u_bar.toLp τ)
    calc ‖G τ‖
        ≤ ‖fderiv ℝ (fun Z ↦ ensembleField F Z (u_bar.toLp τ)) (X τ)‖ * ‖V τ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * (‖u_bar.toLp τ‖ + 1)) * max M_V 0 :=
          mul_le_mul hop ((hM_V τ hτs).trans (le_max_left M_V 0))
            (norm_nonneg _) (by positivity)
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  have hcomm := (ensembleEvalCLM' M N d i j).intervalIntegral_comp_comm hG_int
  change V t i j = W i j + (ensembleEvalCLM' M N d i j) (∫ τ in s..t, G τ)
  rw [← hcomm]
  dsimp only [V, G]
  rw [ensemblePropagator_apply,
    particlePropagator_eq_add_intervalIntegral hF hT hU u_bar (continuousOn_coord X hX i j)
      hs ht (W i j)]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  exact (fderiv_ensembleField_apply hF (X τ)
    (ensemblePropagator hF hT hU u_bar hX s τ W) (u_bar.toLp τ) i j).symm

/-- Backward adjoint duality for `ensemblePropagator`: for any continuous solution `P` of
`P(t)_{i,j} = P(T)_{i,j} + ∫ τ in t..T, D_x F(X(τ)_{i,j}, u_bar(τ))* P(τ)_{i,j}` on `[0, T]`
and any `s ∈ [0, T]`, `⟨P(T), ℳ(s, T) W⟩ = ⟨P(s), W⟩`. -/
theorem inner_backwardAdjoint_ensemblePropagator {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X (Set.Icc 0 T)) {P : ℝ → EnsembleState M N d}
    (hP_cont : ∀ i j, ContinuousOn (fun t ↦ P t i j) (Set.Icc 0 T))
    (hP_ode : ∀ i j, ∀ t ∈ Set.Icc 0 T,
      P t i j = P T i j + ∫ τ in t..T,
        (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X τ i j)).adjoint (P τ i j))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (W : EnsembleState M N d) :
    inner ℝ (P T) (ensemblePropagator hF hT hU u_bar hX s T W) = inner ℝ (P s) W := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx_ij := continuousOn_coord X hX i j
  have hAJ := aestronglyMeasurable_and_integrableOn_fderiv_state hF hT u_bar hx_ij
  have hsub : Set.Icc s T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hs.1
  let V : ℝ → StateVec d := fun τ ↦ particlePropagator hF hT hU u_bar hx_ij s τ (W i j)
  have hV_cont : ContinuousOn V (Set.Icc s T) :=
    continuousOn_particlePropagator_apply hF hT hU u_bar hx_ij hs (W i j)
  have hV_sol : ∀ t ∈ Set.Icc s T,
      V t = V s + ∫ τ in s..t,
        (fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X τ i j) (V τ) + 0) := by
    intro t ht
    dsimp only [V]
    rw [particlePropagator_self hF hT hU u_bar hx_ij hs (W i j)]
    simpa only [add_zero] using
      particlePropagator_eq_add_intervalIntegral hF hT hU u_bar hx_ij hs ht (W i j)
  have hP_sol : ∀ t ∈ Set.Icc s T,
      P t i j = P T i j + ∫ τ in t..T,
        ((fderiv ℝ (fun z ↦ F z (u_bar.toLp τ)) (X τ i j)).adjoint (P τ i j) + 0) := by
    intro t ht
    simpa only [add_zero] using hP_ode i j t (hsub ht)
  have hdual := ODE.inner_adjoint_sub_eq_integral hs.2
    (hAJ.1.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hAJ.2.mono_set hsub) (integrableOn_zero (μ := volume)) (integrableOn_zero (μ := volume))
    hV_cont ((hP_cont i j).mono hsub) hV_sol hP_sol
  simp only [inner_zero_right, inner_zero_left, sub_zero, intervalIntegral.integral_zero,
    sub_eq_zero] at hdual
  dsimp only [V] at hdual
  rw [particlePropagator_self hF hT hU u_bar hx_ij hs (W i j)] at hdual
  rw [ensemblePropagator_apply]
  exact hdual

end Propagator

end Papers.arxiv_2310_17584

end
