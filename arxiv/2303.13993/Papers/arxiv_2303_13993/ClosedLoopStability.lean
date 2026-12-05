module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.MHPEUniqueness
public import Papers.arxiv_2303_13993.DualMPC
public import Papers.arxiv_2303_13993.OutputFeedbackISS

/-!
# Recursive Feasibility, Error Contraction, and Output-Feedback ISS (Theorem 6.1 and Corollary 6.2)

Completion of Section 6 (`section:output-feedback_stab`) of Flayac, Nair, and Shames
(`arXiv:2303.13993v1`) under standard Lean axioms:

1. Forward invariance of the augmented sublevel set $\Omega_{\widebar{R}}$ under one-step
   Lyapunov dissipation and small-disturbance threshold (`sublevel_step_invariant`).
2. Recursive observability Gramian preservation along shifted sliding windows under parameter and
   measurement perturbations (`gramian_step_lower_bound`).
3. Inductive invariance of state bounds, control admissibility, MPC feasibility, observability
   Gramian lower bounds, and augmented Lyapunov sublevel membership
   (`closedLoop_invariant_induction`).
4. **Theorem 6.1 (`th:ISS_aug_sys`) and Corollary 6.2 (`cor:ISS_aug_sys`)**
   (`outputFeedback_iss_and_limsup_error`, `cor_ISS_aug_sys`): recursive feasibility of
   observability-seeking MPC, existence/uniqueness of local MHPE minimizers $p^*_t$, estimation
   error contraction `eq:th_bound_dyn_error`, augmented ISS-Lyapunov dissipation
   `eq:th_lya_dissipative_aug`, trajectory ISS bound, and asymptotic estimation-error bound
   $\limsup_{k \to +\infty} \Vert e_{L-1+k} \Vert \le \frac{1+\gamma}{1-\gamma}\nu$
   (`eq:lim_error`).

## Main declarations

* `Papers.arxiv_2303_13993.outputFeedback_iss_and_limsup_error`: Theorem 6.1 (`th:ISS_aug_sys`)
  and Corollary 6.2 (`cor:ISS_aug_sys`, `eq:lim_error`).
* `Papers.arxiv_2303_13993.cor_ISS_aug_sys`: Corollary 6.2 (`cor:ISS_aug_sys`), establishing
  forward invariance of $\Omega$, ISS-Lyapunov dissipation, closed-loop ISS bound, and the
  asymptotic estimation-error bound (`eq:lim_error`) directly from Theorem 6.1.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 6 (`\label{th:ISS_aug_sys}`,
    lines 376–446 and 608–618): `outputFeedback_iss_and_limsup_error`, `cor_ISS_aug_sys`.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

section ClosedLoopStabilityProofs

variable {nx nu np ny : ℕ}

private lemma sublevel_step_invariant {nx np : ℕ}
    {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αHigh α1 σ : ℝ → ℝ}
    (hHigh : ODE.IsClassKInf αHigh) (hσ : ODE.IsClassKInf σ) (hα1 : ODE.IsClassKInf α1)
    {lam Rbar ν : ℝ} (hlam : 0 < lam) (hRbar : 0 < Rbar) (hV_high : ∀ x, V x ≤ αHigh ‖x‖)
    {σ1 : ℝ → ℝ} {hσ1_id : ODE.IsClassKInf (fun r ↦ σ1 r + r)}
    (hν_le : ν ≤ Dynamics.invClassKInf _ hσ1_id
      (min (Rbar / 2) (α1 (Dynamics.invClassKInf (fun r ↦ 2 * augAlphaHigh αHigh σ lam r)
        ((isClassKInf_augAlphaHigh hHigh hσ hlam).const_mul two_pos) (Rbar / 2)))))
    {χCurr χNext : AugState nx np} {wCurr : AugDisturbance np nx}
    (hWCurr : augLyapunov V σ lam χCurr ≤ Rbar) (hw_le : ‖wCurr‖ ≤ ν)
    (hStep : augLyapunov V σ lam χNext ≤
      augLyapunov V σ lam χCurr - α1 ‖χCurr‖ + σ1 ‖wCurr‖) :
    augLyapunov V σ lam χNext ≤ Rbar := by
  let α1High : ℝ → ℝ := fun r ↦ 2 * augAlphaHigh αHigh σ lam r
  have hα1High := (isClassKInf_augAlphaHigh hHigh hσ hlam).const_mul two_pos
  let rThresh : ℝ := Dynamics.invClassKInf α1High hα1High (Rbar / 2)
  let cTarget : ℝ := min (Rbar / 2) (α1 rThresh)
  have hcTarget : 0 < cTarget := lt_min (half_pos hRbar)
    (hα1.isClassK.pos ((Dynamics.isClassKInf_invClassKInf hα1High).isClassK.pos (half_pos hRbar)))
  have hσ1_w : σ1 ‖wCurr‖ ≤ cTarget := by
    have hmono := hσ1_id.isClassK.monotoneOn (norm_nonneg wCurr)
      ((Dynamics.isClassKInf_invClassKInf hσ1_id).isClassK.nonneg hcTarget.le) (hw_le.trans hν_le)
    rw [Dynamics.apply_invClassKInf hσ1_id hcTarget.le] at hmono
    exact (le_add_of_nonneg_right (norm_nonneg wCurr)).trans hmono
  have hrThresh_nonneg : 0 ≤ rThresh :=
    (Dynamics.isClassKInf_invClassKInf hα1High).isClassK.nonneg (half_pos hRbar).le
  rcases le_or_gt ‖χCurr‖ rThresh with hsmall | hlarge
  · have hmono := hα1High.isClassK.monotoneOn (norm_nonneg χCurr) hrThresh_nonneg hsmall
    rw [Dynamics.apply_invClassKInf hα1High (half_pos hRbar).le] at hmono
    have hW_half := (augLyapunov_le_add_augAlphaHigh hHigh hσ hlam hV_high χCurr).trans hmono
    linarith [hα1.isClassK.nonneg (norm_nonneg χCurr), min_le_left (Rbar / 2) (α1 rThresh)]
  · have hα1_ge := (min_le_right (Rbar / 2) (α1 rThresh)).trans
      (hα1.isClassK.monotoneOn hrThresh_nonneg (norm_nonneg χCurr) hlarge.le)
    linarith

private lemma observabilityGramian_snoc_init_eq {nx nu np ny L' : ℕ}
    (dyn : ParamDynamics nx nu np ny) (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu))
    (uNew : EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) :
    observabilityGramian dyn xInit (Fin.snoc (Fin.init uSeq) uNew) p =
      observabilityGramian dyn xInit uSeq p := by
  calc observabilityGramian dyn xInit (Fin.snoc (Fin.init uSeq) uNew) p
      = pastObservabilityGramian dyn xInit (Fin.init uSeq) p :=
        pastObservabilityGramian_eq_of_snoc dyn xInit (Fin.init uSeq) uNew p
    _ = observabilityGramian dyn xInit
          (Fin.snoc (Fin.init uSeq) (uSeq (Fin.last (L' + 1)))) p :=
        (pastObservabilityGramian_eq_of_snoc dyn xInit (Fin.init uSeq)
          (uSeq (Fin.last (L' + 1))) p).symm
    _ = observabilityGramian dyn xInit uSeq p := by rw [Fin.snoc_init_self]

private lemma shiftedPastMeasuredInit_eq_curr_of_zero {nx L' : ℕ}
    (winX : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) (hL0 : L' = 0) :
    shiftedPastMeasuredInit winX v0 k = winX (Fin.last (L' + 1)) + v0 (L' + 1 + k) := by
  subst hL0; simp only [shiftedPastMeasuredInit_def, Fin.last]; congr 1; rw [Nat.zero_add, add_comm]

private lemma zero_mem_interior_augRegion {nx np : ℕ}
    {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αHigh σ : ℝ → ℝ}
    (hHigh : ODE.IsClassKInf αHigh) (hσ : ODE.IsClassKInf σ)
    {lam Rbar r0 : ℝ} (hlam : 0 < lam) (hRbar : 0 < Rbar) (hr0 : 0 < r0)
    (hV_high : ∀ x, V x ≤ αHigh ‖x‖) :
    (0 : AugState nx np) ∈
      interior (augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0)) := by
  rw [interior_inter, interior_prod_eq, interior_univ]
  exact ⟨zero_mem_interior_augSublevelSet hHigh hσ hlam hRbar hV_high,
    trivial, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr0)⟩

private lemma error_contraction_bound_and_limsup {np : ℕ} {γ ν : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hν : 0 ≤ ν)
    {e : ℕ → EuclideanSpace ℝ (Fin np)}
    (hstep : ∀ k : ℕ, ‖e (k + 1)‖ ≤ γ * ‖e k‖ + (1 + γ) * ν) :
    (∀ k : ℕ, ‖e k‖ ≤ γ ^ k * ‖e 0‖ + ((1 + γ) / (1 - γ)) * ν) ∧
    Filter.limsup (fun k : ℕ ↦ ‖e k‖) Filter.atTop ≤ ((1 + γ) / (1 - γ)) * ν := by
  have h1mg : 0 < 1 - γ := by linarith
  have hC_nonneg : 0 ≤ ((1 + γ) / (1 - γ)) * ν := by positivity
  have hbound : ∀ k : ℕ, ‖e k‖ ≤ γ ^ k * ‖e 0‖ + ((1 + γ) / (1 - γ)) * ν := by
    intro k; induction k with
    | zero => simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      have hgeo : γ * (((1 + γ) / (1 - γ)) * ν) + (1 + γ) * ν = ((1 + γ) / (1 - γ)) * ν := by
        field_simp [h1mg.ne']; ring
      calc ‖e (k + 1)‖ ≤ γ * ‖e k‖ + (1 + γ) * ν := hstep k
        _ ≤ γ * (γ ^ k * ‖e 0‖ + ((1 + γ) / (1 - γ)) * ν) + (1 + γ) * ν := by
              nlinarith [mul_le_mul_of_nonneg_left ih hγ0.le]
        _ = γ ^ (k + 1) * ‖e 0‖ + (γ * (((1 + γ) / (1 - γ)) * ν) + (1 + γ) * ν) := by ring
        _ = γ ^ (k + 1) * ‖e 0‖ + ((1 + γ) / (1 - γ)) * ν := by rw [hgeo]
  refine ⟨hbound, ?_⟩
  let C : ℝ := ((1 + γ) / (1 - γ)) * ν
  have h_tendsto : Filter.Tendsto (fun k : ℕ ↦ γ ^ k * ‖e 0‖ + C) Filter.atTop (𝓝 C) := by
    simpa [C] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const ‖e 0‖).add_const C
  have h_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦ ‖e k‖) :=
    ⟨0, fun b hb ↦ by
      rw [Filter.eventually_map] at hb; obtain ⟨k, hk⟩ := hb.exists
      exact (norm_nonneg (e k)).trans hk⟩
  calc Filter.limsup (fun k : ℕ ↦ ‖e k‖) Filter.atTop
      ≤ Filter.limsup (fun k : ℕ ↦ γ ^ k * ‖e 0‖ + C) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound) h_cobdd
          h_tendsto.isBoundedUnder_le
    _ = C := h_tendsto.limsup_eq

private lemma isClassKInf_add_id {σ1 : ℝ → ℝ} (hσ1 : ODE.IsClassK σ1) :
    ODE.IsClassKInf (fun r ↦ σ1 r + r) := by
  refine ⟨isClassK_add_of_le hσ1 continuousOn_id rfl monotoneOn_id, ?_⟩
  refine tendsto_atTop_mono' Filter.atTop ?_ tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
  simp only [id_eq]
  linarith [hσ1.nonneg hr]

private lemma gramian_step_lower_bound {nx nu np ny : ℕ}
    (dyn : ParamDynamics nx nu np ny) {L' : ℕ}
    {M0 rmax K' δ' δbar0 ν r0 : ℝ}
    (hK'_nonneg : 0 ≤ K')
    (hK'_lip : ∀ (p : EuclideanSpace ℝ (Fin np)), ‖p - dyn.trueParam‖ ≤ rmax →
      ∀ (xInit0 xInit : EuclideanSpace ℝ (Fin nx)),
        ‖xInit0‖ ≤ M0 + 1 → ‖xInit‖ ≤ M0 + 1 →
        ∀ (uSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)),
          (∀ k, uSeq k ∈ dyn.ctrlSet) →
          ∀ (v : Fin np →₀ ℝ),
            |v.sum fun i vi ↦ v.sum fun j vj ↦
              star vi * (observabilityGramian dyn xInit0 uSeq p -
                observabilityGramian dyn xInit uSeq dyn.trueParam) i j * vj| ≤
              K' * (‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖) * ∑ i, (v i) ^ 2)
    (hν_le_1 : ν ≤ 1) (hr0_le_rmax : r0 ≤ rmax)
    (hr0_le_δ : r0 ≤ (δ' / 4) / (K' + 1)) (hν_le_δ : ν ≤ (δ' / 4) / (K' + 1))
    {pHat : EuclideanSpace ℝ (Fin np)} (hp_r0 : ‖pHat - dyn.trueParam‖ ≤ r0)
    {xNext0 : EuclideanSpace ℝ (Fin nx)} (hxNext0 : ‖xNext0‖ ≤ M0)
    {v0Next : EuclideanSpace ℝ (Fin nx)} (hv0Next : ‖v0Next‖ ≤ ν)
    {uPastNext : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu)}
    (huPastNext : ∀ j, uPastNext j ∈ dyn.ctrlSet)
    {uNext : EuclideanSpace ℝ (Fin nu)} (huNext : uNext ∈ dyn.ctrlSet)
    (hPrevGram : (observabilityGramian dyn (xNext0 + v0Next)
      (Fin.snoc uPastNext uNext) pHat -
      δ' • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef) :
    (observabilityGramian dyn xNext0 (Fin.snoc uPastNext uNext) dyn.trueParam -
      min δbar0 (δ' / 2) • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef := by
  let uFull : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu) := Fin.snoc uPastNext uNext
  have huFull : ∀ j : Fin (L' + 2), uFull j ∈ dyn.ctrlSet := fun j ↦
    Fin.lastCases (by simpa [uFull] using huNext) (fun i ↦ by simpa [uFull] using huPastNext i) j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPrevGram ⊢
  refine ⟨(observabilityGramian_posSemidef _ _ _ _).isHermitian.sub
    (Matrix.isHermitian_one.smul (star_trivial _)), fun w ↦ ?_⟩
  have h1 := hPrevGram.2 w
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, smul_eq_mul] at h1 ⊢
  let wf : Fin np →₀ ℝ := Finsupp.equivFunOnFinite.symm w
  have hlip := hK'_lip pHat (hp_r0.trans hr0_le_rmax) (xNext0 + v0Next) xNext0
    ((norm_add_le _ _).trans (by linarith)) (by linarith) uFull huFull wf
  have hwf_sum : (wf.sum fun i vi ↦ wf.sum fun j vj ↦
      star vi * (observabilityGramian dyn (xNext0 + v0Next) uFull pHat -
        observabilityGramian dyn xNext0 uFull dyn.trueParam) i j * vj) =
      star w ⬝ᵥ (observabilityGramian dyn (xNext0 + v0Next) uFull pHat).mulVec w -
      star w ⬝ᵥ (observabilityGramian dyn xNext0 uFull dyn.trueParam).mulVec w := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner : ∀ i : Fin np,
        (wf.sum fun j vj ↦
          star (wf i) * (observabilityGramian dyn (xNext0 + v0Next) uFull pHat -
            observabilityGramian dyn xNext0 uFull dyn.trueParam) i j * vj) =
        ∑ j : Fin np,
          star (w i) * (observabilityGramian dyn (xNext0 + v0Next) uFull pHat -
            observabilityGramian dyn xNext0 uFull dyn.trueParam) i j * w j := fun i ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply,
      Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]; rfl
  have hwf_norm : ∑ i : Fin np, (wf i) ^ 2 = star w ⬝ᵥ w := by simp [wf, dotProduct, sq]
  rw [show (xNext0 + v0Next) - xNext0 = v0Next by abel, hwf_sum, hwf_norm] at hlip
  have hnonneg_star : 0 ≤ star w ⬝ᵥ w := by
    rw [← hwf_norm]; exact Finset.sum_nonneg fun m _ ↦ sq_nonneg (wf m)
  have hK'_bound : K' * (‖pHat - dyn.trueParam‖ + ‖v0Next‖) ≤ δ' / 2 := by
    have hsum_le := add_le_add (hp_r0.trans hr0_le_δ) (hv0Next.trans hν_le_δ)
    have hmul1 : K' * (‖pHat - dyn.trueParam‖ + ‖v0Next‖) ≤
        (K' + 1) * (‖pHat - dyn.trueParam‖ + ‖v0Next‖) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmul2 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ K' + 1)
    have hdiv : (K' + 1) * ((δ' / 4) / (K' + 1) + (δ' / 4) / (K' + 1)) = δ' / 2 := by
      field_simp [show K' + 1 ≠ 0 by linarith]; ring
    linarith
  have hmin_le : min δbar0 (δ' / 2) * (star w ⬝ᵥ w) ≤ (δ' / 2) * (star w ⬝ᵥ w) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg_star
  have hdiff_le : star w ⬝ᵥ (observabilityGramian dyn (xNext0 + v0Next) uFull pHat).mulVec w -
      star w ⬝ᵥ (observabilityGramian dyn xNext0 uFull dyn.trueParam).mulVec w ≤
      (δ' / 2) * (star w ⬝ᵥ w) :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_right hK'_bound hnonneg_star))
  dsimp only [uFull] at hdiff_le
  linarith

private lemma error_contraction_of_optimizer {np : ℕ} {γ : ℝ}
    {pNext pHat pstar pTrue : EuclideanSpace ℝ (Fin np)}
    (hγ0 : 0 ≤ γ) (hcontr : ‖pNext - pstar‖ ≤ γ * ‖pHat - pstar‖) :
    ‖pNext - pTrue‖ ≤ γ * ‖pHat - pTrue‖ + (1 + γ) * ‖pstar - pTrue‖ := by
  have htri1 := norm_sub_le_norm_sub_add_norm_sub pNext pstar pTrue
  have hrev : ‖pTrue - pstar‖ = ‖pstar - pTrue‖ := norm_sub_rev pTrue pstar
  have htri2 : ‖pHat - pstar‖ ≤ ‖pHat - pTrue‖ + ‖pstar - pTrue‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub pHat pTrue pstar]
  nlinarith [norm_nonneg (pstar - pTrue)]

private lemma augClosedLoopState_succ_fst {nx nu np ny L' : ℕ}
    (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny)) (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) (k : ℕ) :
    let W := augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0
    let χ := augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0
    (χ (k + 1)).1 =
      dyn.f (χ k).1 (κ ((χ k).1 + v0 (L' + 1 + k)) (dyn.trueParam + (χ k).2) +
        uObs (shiftedPastMeasuredInit (W k).winX v0 k) (Fin.tail (W k).winU)
          ((W k).winX (Fin.last (L' + 1)) + v0 (L' + 1 + k)) (W k).pHat)
        dyn.trueParam := by
  simp only [augClosedLoopState_def, augClosedLoopWindow_succ, stepClosedLoopWindow_def,
    windowAppliedControl_def, totalMPCControl_def, Fin.last]
  rw [dite_eq_right (fun h ↦ False.elim (Nat.lt_irrefl _ h))]
  congr 2; abel_nf

private theorem closedLoop_invariant_induction
    {dyn : ParamDynamics nx nu np ny}
    {θ : PenaltyFunction np dyn.paramSet}
    {L' : ℕ}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (hNom : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ)
    {s : ℝ} (hHom : IsHomogeneousClassKInf σ s)
    {ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np)}
    {rbar γ ν M0 δbar0 Rbar δbar r0 rmax lam δ' μ K' : ℝ}
    {α1 σ1 : ℝ → ℝ}
    (hOpt : FastOptimizerAssump dyn θ (L' + 2) ψ rbar γ ν)
    (hδbar_eq : δbar = δ' / 2) (hRbar : 0 < Rbar)
    (hlam : 0 < lam) (hμ0 : 0 < μ) (hα1 : ODE.IsClassKInf α1) (hσ1 : ODE.IsClassK σ1)
    (hRbar_M0 : ∀ χ : AugState nx np, χ ∈ augSublevelSet V σ lam Rbar → ‖χ.1‖ ≤ M0)
    (hK'_nonneg : 0 ≤ K')
    (hK'_lip : ∀ (p : EuclideanSpace ℝ (Fin np)),
      ‖p - dyn.trueParam‖ ≤ rmax →
      ∀ (xInit0 xInit : EuclideanSpace ℝ (Fin nx)),
        ‖xInit0‖ ≤ M0 + 1 → ‖xInit‖ ≤ M0 + 1 →
        ∀ (uSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)),
          (∀ k, uSeq k ∈ dyn.ctrlSet) →
          ∀ (v : Fin np →₀ ℝ),
            |v.sum fun i vi ↦ v.sum fun j vj ↦
              star vi * ((observabilityGramian dyn xInit0 uSeq p -
                observabilityGramian dyn xInit uSeq dyn.trueParam) i j) * vj| ≤
              K' * (‖p - dyn.trueParam‖ + ‖xInit0 - xInit‖) *
                (∑ i : Fin np, (v i) ^ 2))
    (hDiss : ∀ {x xNext : EuclideanSpace ℝ (Fin nx)}
      {e eNext pStarNext : EuclideanSpace ℝ (Fin np)}
      {v0Curr : EuclideanSpace ℝ (Fin nx)} {uObs : EuclideanSpace ℝ (Fin nu)},
      xNext = dyn.f x (κ (x + v0Curr) (dyn.trueParam + e) + uObs) dyn.trueParam →
      σ ‖uObs‖ ≤ (μ / 2) * α ((1 / 2) * ‖x + v0Curr‖) →
      ‖eNext‖ ≤ γ * ‖e‖ + (1 + γ) * ‖pStarNext - dyn.trueParam‖ →
      augLyapunov V σ lam (xNext, eNext) - augLyapunov V σ lam (x, e) ≤
        -α1 ‖((x, e) : AugState nx np)‖ +
          σ1 ‖((pStarNext - dyn.trueParam, v0Curr) : AugDisturbance np nx)‖)
    (hProp44 : ∀ {xInit : EuclideanSpace ℝ (Fin nx)}
        {uSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)}
        {vSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)},
        ‖xInit‖ ≤ M0 →
        (∀ k, uSeq k ∈ dyn.ctrlSet) →
        (observabilityGramian dyn xInit uSeq dyn.trueParam -
          min δbar0 δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef →
        ‖vSeq‖ ≤ ν →
        ∃! pstar : EuclideanSpace ℝ (Fin np),
          pstar ∈ Metric.closedBall dyn.trueParam ν ∧
          IsMinOn (cumulativeError dyn θ xInit uSeq vSeq)
            (Metric.closedBall dyn.trueParam ν) pstar)
    (hν_le_1 : ν ≤ 1) (hν_le_δ : ν ≤ (δ' / 4) / (K' + 1))
    (hν_le_r0 : ν ≤ ((1 - γ) / (1 + γ)) * r0)
    (hν_le_c : ν ≤ Dynamics.invClassKInf _ (isClassKInf_add_id hσ1)
      (min (Rbar / 2) (α1 (Dynamics.invClassKInf (fun r ↦ 2 * augAlphaHigh αHigh σ lam r)
        ((isClassKInf_augAlphaHigh hNom.isClassKInf_αHigh hHom.2.1 hlam).const_mul two_pos)
        (Rbar / 2)))))
    (hr0_le_rbar : r0 ≤ rbar) (hr0_le_rmax : r0 ≤ rmax) (hr0_le_δ : r0 ≤ (δ' / 4) / (K' + 1))
    (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
    (uInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu))
    (pHatInit : EuclideanSpace ℝ (Fin np))
    (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx))
    (hNoise : IsBoundedNoise ν v v0)
    (hxInit : ∀ j, ‖xInitSeq j‖ ≤ M0)
    (huInit : ∀ j, uInitSeq j ∈ dyn.ctrlSet)
    (hInitGram : (observabilityGramian dyn (xInitSeq 0) uInitSeq dyn.trueParam -
      δbar0 • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef)
    (hχ0 : (xInitSeq (Fin.last (L' + 1)), pHatInit - dyn.trueParam) ∈
      augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0))
    (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (huObs_feas : ∀ (xPastInit : EuclideanSpace ℝ (Fin nx))
      (uPast : Fin L' → EuclideanSpace ℝ (Fin nu))
      (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np)),
      ‖xPastInit‖ ≤ M0 + 1 → (∀ k, uPast k ∈ dyn.ctrlSet) → ‖xCurr‖ ≤ M0 + 1 →
      (L' = 0 → xPastInit = xCurr) →
      ∃ δ, IsMPCFeasiblePoint dyn κ α σ hHom.2.1 μ δ' xPastInit uPast xCurr pHat δ
        (uObs xPastInit uPast xCurr pHat)) :
    ∀ k : ℕ,
      let W := augClosedLoopWindow dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit v v0
      let χ := augClosedLoopState dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit v v0
      (∀ j, ‖(W k).winX j‖ ≤ M0) ∧
      (∀ j, (W k).winU j ∈ dyn.ctrlSet) ∧
      windowAppliedControl κ uObs v0 k (W k) ∈ dyn.ctrlSet ∧
      (∃ δ, IsMPCFeasiblePoint dyn κ α σ hHom.2.1 μ δ'
        (shiftedPastMeasuredInit (W k).winX v0 k) (Fin.tail (W k).winU)
        ((W k).winX (Fin.last (L' + 1)) + v0 (L' + 1 + k)) (W k).pHat δ
        (uObs (shiftedPastMeasuredInit (W k).winX v0 k) (Fin.tail (W k).winU)
          ((W k).winX (Fin.last (L' + 1)) + v0 (L' + 1 + k)) (W k).pHat)) ∧
      (observabilityGramian dyn ((W k).winX 0)
        (Fin.snoc (W k).winU (windowAppliedControl κ uObs v0 k (W k))) dyn.trueParam -
        min δbar0 δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef ∧
      χ k ∈ augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0) := by
  rcases hOpt with ⟨_, hγ0, hOpt_step⟩
  rcases hNoise with ⟨hν_pos, hNoise_bound⟩
  let W : ℕ → ClosedLoopWindow nx nu np L' :=
    augClosedLoopWindow dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit v v0
  let χ : ℕ → AugState nx np :=
    augClosedLoopState dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit v v0
  intro k
  induction k with
  | zero =>
    have hx0 : ∀ j, ‖(W 0).winX j‖ ≤ M0 := hxInit
    have hxP0 : ‖shiftedPastMeasuredInit (W 0).winX v0 0‖ ≤ M0 + 1 :=
      (norm_add_le _ _).trans (by linarith [hx0 ⟨1, by omega⟩, (hNoise_bound 1).2])
    have hxC0 : ‖(W 0).winX (Fin.last (L' + 1)) + v0 (L' + 1 + 0)‖ ≤ M0 + 1 :=
      (norm_add_le _ _).trans
        (by linarith [hx0 (Fin.last (L' + 1)), (hNoise_bound (L' + 1 + 0)).2])
    obtain ⟨δ0, hfeas0⟩ := huObs_feas _ (Fin.tail (W 0).winU) _ (W 0).pHat hxP0
      (fun i ↦ huInit i.succ.castSucc) hxC0
      (shiftedPastMeasuredInit_eq_curr_of_zero (W 0).winX v0 0)
    have hgram0 : (observabilityGramian dyn ((W 0).winX 0)
        (Fin.snoc (W 0).winU (windowAppliedControl κ uObs v0 0 (W 0))) dyn.trueParam -
        min δbar0 δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef := by
      change (observabilityGramian dyn (xInitSeq 0)
        (Fin.snoc (Fin.init uInitSeq) (windowAppliedControl κ uObs v0 0 (W 0))) dyn.trueParam -
        min δbar0 δbar • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef
      rw [observabilityGramian_snoc_init_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hInitGram
      refine ⟨(observabilityGramian_posSemidef _ _ _ _).isHermitian.sub
        (Matrix.isHermitian_one.smul (star_trivial _)), fun w ↦ ?_⟩
      have h1 := hInitGram.2 w
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul] at h1 ⊢
      have hnonneg_star : 0 ≤ star w ⬝ᵥ w := by
        simpa [dotProduct] using Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (w m)
      linarith [mul_le_mul_of_nonneg_right (min_le_left δbar0 δbar) hnonneg_star]
    exact ⟨hxInit, fun j ↦ huInit j.castSucc, hfeas0.1, ⟨δ0, hfeas0⟩, hgram0, hχ0⟩
  | succ k ih =>
    rcases ih with ⟨hxk, huk_past, huk_curr, ⟨δk, hfeask⟩, hgramk, hχk⟩
    have hu_all_k : ∀ j : Fin (L' + 2),
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin nu))
          (W k).winU (windowAppliedControl κ uObs v0 k (W k)) j ∈ dyn.ctrlSet := fun j ↦
      Fin.lastCases (by rw [Fin.snoc_last]; exact huk_curr)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact huk_past i) j
    have hv_all_k : ‖(fun j : Fin (L' + 2) ↦ v (k + j.1))‖ ≤ ν := by
      rw [pi_norm_le_iff_of_nonneg hν_pos.le]
      intro j; exact (hNoise_bound (k + j.1)).1
    have hExk := hProp44 (hxk 0) hu_all_k hgramk hv_all_k
    let pstark := hExk.choose
    have hpstark_ball : pstark ∈ Metric.closedBall dyn.trueParam ν := hExk.choose_spec.1.1
    have hpstark_min : IsMinOn (cumulativeError dyn θ ((W k).winX 0)
        (Fin.snoc (W k).winU (windowAppliedControl κ uObs v0 k (W k)))
        (fun j ↦ v (k + j.1)))
        (Metric.closedBall dyn.trueParam ν) pstark := hExk.choose_spec.1.2
    have hpstark_norm : ‖pstark - dyn.trueParam‖ ≤ ν := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hpstark_ball
    have hek_norm : ‖(χ k).2‖ ≤ r0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hχk.2.2
    have hpHatk_ball : (W k).pHat ∈ Metric.closedBall dyn.trueParam rbar := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hek_norm.trans hr0_le_rbar
    have heNext_bound : ‖(χ (k + 1)).2‖ ≤
        γ * ‖(χ k).2‖ + (1 + γ) * ‖pstark - dyn.trueParam‖ :=
      error_contraction_of_optimizer hγ0.le
        (hOpt_step (L' + 1 + k) (by omega) ((W k).winX 0)
          (Fin.snoc (W k).winU (windowAppliedControl κ uObs v0 k (W k)))
          (fun j ↦ v (k + j.1)) pstark hv_all_k hpstark_ball hpstark_min (W k).pHat hpHatk_ball)
    have hDissk : augLyapunov V σ lam (χ (k + 1)) ≤
        augLyapunov V σ lam (χ k) - α1 ‖χ k‖ +
          σ1 ‖((pstark - dyn.trueParam, v0 (L' + 1 + k)) : AugDisturbance np nx)‖ := by
      have hstep := sub_le_iff_le_add'.mp
        (hDiss (augClosedLoopState_succ_fst dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit
          v v0 k) (hfeask.sigma_norm_le hNom.isClassKInf_α.isClassK hμ0.le) heNext_bound)
      linarith
    have heNext_r0 : ‖(χ (k + 1)).2‖ ≤ r0 := by
      have h1 : γ * ‖(χ k).2‖ + (1 + γ) * ‖pstark - dyn.trueParam‖ ≤
          γ * r0 + (1 + γ) * (((1 - γ) / (1 + γ)) * r0) :=
        add_le_add (mul_le_mul_of_nonneg_left hek_norm hγ0.le)
          (mul_le_mul_of_nonneg_left (hpstark_norm.trans hν_le_r0) (by linarith))
      have hcancel : (1 + γ) * (((1 - γ) / (1 + γ)) * r0) = (1 - γ) * r0 := by
        field_simp [show 1 + γ ≠ 0 by linarith]
      linarith
    have hwk_norm : ‖((pstark - dyn.trueParam, v0 (L' + 1 + k)) : AugDisturbance np nx)‖ ≤ ν := by
      rw [Prod.norm_def]
      exact max_le hpstark_norm (hNoise_bound (L' + 1 + k)).2
    have hWNext_le : augLyapunov V σ lam (χ (k + 1)) ≤ Rbar :=
      sublevel_step_invariant hNom.isClassKInf_αHigh hHom.2.1 hα1 hlam hRbar
        (fun x ↦ (hNom.lyap_bounds x).2) hν_le_c hχk.1 hwk_norm hDissk
    have hχNext_mem : χ (k + 1) ∈ augSublevelSet V σ lam Rbar ∩
        (Set.univ ×ˢ Metric.closedBall 0 r0) := by
      refine ⟨hWNext_le, trivial, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact heNext_r0
    have hxNext_M0 : ∀ j : Fin (L' + 2), ‖(W (k + 1)).winX j‖ ≤ M0 := by
      intro ⟨j, hj⟩
      simp only [W, augClosedLoopWindow_succ, stepClosedLoopWindow_def]
      split_ifs with hj1
      · exact hxk ⟨j + 1, by omega⟩
      · have hlast_eq : (χ (k + 1)).1 =
            dyn.f ((W k).winX (Fin.last (L' + 1)))
              (windowAppliedControl κ uObs v0 k (W k)) dyn.trueParam := by
          simp only [χ, augClosedLoopState_def, augClosedLoopWindow_succ, stepClosedLoopWindow_def,
            Fin.last]
          rw [dite_eq_right (fun h ↦ False.elim (Nat.lt_irrefl _ h))]
        rw [← hlast_eq]
        exact hRbar_M0 (χ (k + 1)) hWNext_le
    have huNext_past : ∀ j : Fin (L' + 1), (W (k + 1)).winU j ∈ dyn.ctrlSet := fun j ↦
      Fin.lastCases (by
        simp only [W, augClosedLoopWindow_succ, stepClosedLoopWindow_def, Fin.snoc_last]
        exact huk_curr) (fun i ↦ by
        simp only [W, augClosedLoopWindow_succ, stepClosedLoopWindow_def, Fin.snoc_castSucc]
        exact huk_past i.succ) j
    have hxPNext : ‖shiftedPastMeasuredInit (W (k + 1)).winX v0 (k + 1)‖ ≤ M0 + 1 :=
      (norm_add_le _ _).trans
        (by linarith [hxNext_M0 ⟨1, by omega⟩, (hNoise_bound (k + 1 + 1)).2])
    have hxCNext : ‖(W (k + 1)).winX (Fin.last (L' + 1)) + v0 (L' + 1 + (k + 1))‖ ≤ M0 + 1 :=
      (norm_add_le _ _).trans
        (by linarith [hxNext_M0 (Fin.last (L' + 1)), (hNoise_bound (L' + 1 + (k + 1))).2])
    obtain ⟨δNext, hfeasNext⟩ := huObs_feas _ (Fin.tail (W (k + 1)).winU) _
      (W (k + 1)).pHat hxPNext (fun i ↦ huNext_past i.succ) hxCNext
      (shiftedPastMeasuredInit_eq_curr_of_zero (W (k + 1)).winX v0 (k + 1))
    have huNext_curr : windowAppliedControl κ uObs v0 (k + 1) (W (k + 1)) ∈ dyn.ctrlSet :=
      hfeasNext.1
    have hwinX0_eq : (W (k + 1)).winX 0 = (W k).winX ⟨1, by omega⟩ := by
      have h0lt : (0 : Fin (L' + 2)).1 < L' + 1 := Nat.zero_lt_succ L'
      simp only [W, augClosedLoopWindow_succ, stepClosedLoopWindow_def, h0lt, ↓reduceDIte]
      rfl
    have hprev_gram_rewritten :
        (observabilityGramian dyn ((W (k + 1)).winX 0 + v0 (k + 1))
          (Fin.snoc (W (k + 1)).winU (windowAppliedControl κ uObs v0 (k + 1) (W (k + 1))))
          (W k).pHat -
          δ' • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef := by
      have hshift_eq : shiftedPastMeasuredInit (W k).winX v0 k =
          (W (k + 1)).winX 0 + v0 (k + 1) := by
        simp only [shiftedPastMeasuredInit_def]; rw [hwinX0_eq]
      rw [← hshift_eq]
      exact hfeask.observabilityGramian_sub_smul_posSemidef
        (windowAppliedControl κ uObs v0 (k + 1) (W (k + 1)))
    have hgramNext := gramian_step_lower_bound dyn (δbar0 := δbar0) hK'_nonneg hK'_lip hν_le_1
      hr0_le_rmax hr0_le_δ hν_le_δ hek_norm (hxNext_M0 0) (hNoise_bound (k + 1)).2
      huNext_past huNext_curr hprev_gram_rewritten
    rw [hδbar_eq]
    exact ⟨hxNext_M0, huNext_past, huNext_curr, ⟨δNext, hfeasNext⟩, hgramNext, hχNext_mem⟩

/-- **Theorem 6.1 (`th:ISS_aug_sys`) and Corollary 6.2 (`cor:ISS_aug_sys`)**:
Under Assumptions `as:regularity+compact_control_set`, `as:bounded_noise`, `as:penalisation`,
`as:opti_algo` (uniformly over $0 < \nu \le \nu_{\mathrm{opt}}$ for some $\nu_{\mathrm{opt}} > 0$),
`as:ISS_nominal_state_feedback`, `as:MPC_admissiblity`, `as:homogeneous`, and
`as:initial_observability`, for horizon length $L = L' + 2 \ge 2$, there exist $\widebar{R} > 0$,
$\bar{\delta} > 0$, $0 < r_0 \le r_{\max}$, $\lambda > 0$, $\nu_{\max} > 0$, $\alpha_1 \in
\mathcal{K}_\infty$, and $\sigma_1 \in \mathcal{K}$ such that
$(0, 0) \in \mathrm{int}(\Omega_{\widebar{R}} \cap (\mathbb{R}^{n_x} \times \widebar{B}(0, r_0)))$
and whenever $0 < \nu \le \nu_{\max}$,
$K(M_0, \nu)\nu < \min(\bar{\delta}_0, \bar{\delta})$, initial window $(x_{L-1, L}, u_{L-1, L})$
satisfies $\Vert x_{L-1, L} \Vert \le M_0$ with initial $L$-step observability level
$\bar{\delta}_0$ at $t = L - 1$, noise bound `IsBoundedNoise ν v v0`, and
$\chi_{L-1} = (x_{L-1}, e_{L-1}) \in \Omega_{\widebar{R}} \cap (\mathbb{R}^{n_x} \times
\widebar{B}(0, r_0))$:

1. For every $k : \mathbb{N}$ ($t = L' + 1 + k \ge L - 1$), the control $\hat{u}_t \in \mathcal{U}$
   and local MHPE minimizer $p^*_t \in \widebar{B}(\bar{p}, \nu)$ are well defined,
   $\Vert x_{t, L} \Vert \le M_0$, $\chi_t \in \Omega_{\widebar{R}}$, and $\Vert e_t \Vert \le r_0$
   (`eq:th_bound_error`).
2. The estimation error contracts via
   $\Vert e_{t+1} \Vert \le \gamma \Vert e_t \Vert + (1 + \gamma) \Vert p^*_t - \bar{p} \Vert$
   (`eq:th_bound_dyn_error`), and the augmented Lyapunov function satisfies
   $W(\chi_{t+1}) \le W(\chi_t) - \alpha_1(\Vert \chi_t \Vert) + \sigma_1(\Vert w_t \Vert)$
   (`eq:th_lya_dissipative_aug`).
3. Consequently, $\Vert e_{L-1+k} \Vert \le \gamma^k \Vert e_{L-1} \Vert +
   \frac{1 + \gamma}{1 - \gamma} \nu$ for all $k : \mathbb{N}$, and
   $\limsup_{k \to +\infty} \Vert e_{L-1+k} \Vert \le \frac{1 + \gamma}{1 - \gamma} \nu$
   (`eq:lim_error`). -/
theorem outputFeedback_iss_and_limsup_error
    (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet)
    {L' : ℕ}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (hNom : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ)
    {s : ℝ} (hHom : IsHomogeneousClassKInf σ s)
    {ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np)}
    {rbar γ νOpt : ℝ} (hνOpt : 0 < νOpt)
    (hOpt : ∀ {ν : ℝ}, 0 < ν → ν ≤ νOpt → FastOptimizerAssump dyn θ (L' + 2) ψ rbar γ ν)
    (hγ_half : γ < 1 / 2)
    (hMPC : MPCAdmissibilityAssump dyn κ α σ hHom.2.1 L')
    {M0 δbar0 : ℝ}
    (hInitObs : InitialObservabilityAssump dyn (L' + 2) M0 δbar0) :
    ∃ (K : ℝ → ℝ → ℝ),
      (∀ M ν', 0 ≤ K M ν') ∧
      (∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) ∧
      ∃ (Rbar δbar r0 rmax lam νmax δ' μ : ℝ) (α1 σ1 : ℝ → ℝ)
        (β_iss : ℝ → ℝ → ℝ) (γ_iss : ℝ → ℝ),
        0 < Rbar ∧ 0 < δbar ∧ 0 < r0 ∧ r0 ≤ rmax ∧ 0 < rmax ∧ 0 < lam ∧ 0 < νmax ∧
        0 < δ' ∧ 0 < μ ∧ μ < 1 ∧
        ODE.IsClassKInf α1 ∧ ODE.IsClassK σ1 ∧
        ODE.IsClassKL β_iss ∧ ODE.IsClassK γ_iss ∧
        (0 : AugState nx np) ∈
          interior (augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0)) ∧
        ∀ {ν : ℝ}, 0 < ν → ν ≤ νmax → K M0 ν * ν < min δbar0 δbar →
          ∀ (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
            (uInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu))
            (pHatInit : EuclideanSpace ℝ (Fin np))
            (v : ℕ → EuclideanSpace ℝ (Fin ny))
            (v0 : ℕ → EuclideanSpace ℝ (Fin nx)),
            IsBoundedNoise ν v v0 →
            (∀ j, ‖xInitSeq j‖ ≤ M0) →
            (∀ j, uInitSeq j ∈ dyn.ctrlSet) →
            (observabilityGramian dyn (xInitSeq 0) uInitSeq dyn.trueParam -
              δbar0 • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef →
            (xInitSeq (Fin.last (L' + 1)), pHatInit - dyn.trueParam) ∈
              augSublevelSet V σ lam Rbar ∩
                (Set.univ ×ˢ Metric.closedBall 0 r0) →
            let uInitPast := Fin.init uInitSeq
            ∃ (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
                EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) →
                EuclideanSpace ℝ (Fin nu))
              (pStar : ℕ → EuclideanSpace ℝ (Fin np)),
              (∀ k : ℕ,
                let Wk := augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k
                let χk := augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k
                let χNext :=
                  augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 (k + 1)
                let wk : AugDisturbance np nx :=
                  (pStar k - dyn.trueParam, v0 (L' + 1 + k))
                (∀ j, Wk.winX j ∈ Metric.closedBall 0 M0) ∧
                windowAppliedControl κ uObs v0 k Wk ∈ dyn.ctrlSet ∧
                pStar k ∈ Metric.closedBall dyn.trueParam ν ∧
                IsMinOn (cumulativeError dyn θ (Wk.winX 0)
                  (Fin.snoc Wk.winU (windowAppliedControl κ uObs v0 k Wk))
                  (fun j ↦ v (k + j.1)))
                  (Metric.closedBall dyn.trueParam ν) (pStar k) ∧
                χk ∈ augSublevelSet V σ lam Rbar ∩
                  (Set.univ ×ˢ Metric.closedBall 0 r0) ∧
                ‖χNext.2‖ ≤ γ * ‖χk.2‖ + (1 + γ) * ‖pStar k - dyn.trueParam‖ ∧
                augLyapunov V σ lam χNext ≤
                  augLyapunov V σ lam χk - α1 ‖χk‖ + σ1 ‖wk‖) ∧
              (∀ k : ℕ,
                ‖augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k‖ ≤
                  β_iss ‖augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 0‖
                    (k : ℝ) +
                  γ_iss (seqLinfNorm fun j : ℕ ↦
                    ((pStar j - dyn.trueParam, v0 (L' + 1 + j)) : AugDisturbance np nx))) ∧
              (∀ k : ℕ,
                ‖(augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k).2‖ ≤
                  γ ^ k * ‖pHatInit - dyn.trueParam‖ + ((1 + γ) / (1 - γ)) * ν) ∧
              Filter.limsup (fun k : ℕ ↦
                ‖(augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k).2‖)
                Filter.atTop ≤ ((1 + γ) / (1 - γ)) * ν := by
  obtain ⟨K, hK_nonneg, hK_mono, hProp44⟩ :=
    exists_lipschitzBound_and_unique_mhpe_minimizer dyn θ (L' + 2)
  rcases hInitObs with ⟨hM0, hδbar0, _hInitObs_step⟩
  rcases hOpt hνOpt le_rfl with ⟨hrbar, hγ0, _⟩
  obtain ⟨δ', μ, hδ', hμ0, hμ1, hMPC_feas⟩ := hMPC (by linarith : 0 < M0 + 1)
  obtain ⟨lam, α1, σ1, hlam, hα1, hσ1, hDiss⟩ :=
    augLyapunov_oneStep_dissipation hNom hHom hμ0 hμ1 hγ0 hγ_half
  obtain ⟨Rbar, hRbar, hRbar_M0⟩ :=
    exists_sublevelRadius_norm_fst_le hNom.isClassKInf_αLow hHom.2.1 hlam hM0
      (fun x ↦ (hNom.lyap_bounds x).1)
  let rmax : ℝ := min rbar 1
  have hrmax : 0 < rmax := lt_min hrbar zero_lt_one
  let δbar : ℝ := δ' / 2
  have hδbar : 0 < δbar := half_pos hδ'
  obtain ⟨K', hK'_nonneg, hK'_lip⟩ :=
    exists_gramian_lipschitzBound dyn (L' + 2)
      (Mmax := M0 + 1) (rmax := rmax) hrmax
  let r0 : ℝ := min rmax ((δ' / 4) / (K' + 1))
  have hr0 : 0 < r0 := lt_min hrmax (div_pos (by linarith) (by linarith))
  let α1High : ℝ → ℝ := fun r ↦ 2 * augAlphaHigh αHigh σ lam r
  have hα1High : ODE.IsClassKInf α1High :=
    (isClassKInf_augAlphaHigh hNom.isClassKInf_αHigh hHom.2.1 hlam).const_mul two_pos
  obtain ⟨β_iss, γ_iss, hβ_iss, hγ_iss, hTraj_iss⟩ :=
    iss_bound_of_lyapunov_trajectory
      (isClassKInf_augAlphaLow hNom.isClassKInf_αLow hHom.2.1 hlam) hα1High hα1 hσ1
  let cTarget : ℝ := min (Rbar / 2) (α1 (Dynamics.invClassKInf α1High hα1High (Rbar / 2)))
  have hcTarget : 0 < cTarget :=
    lt_min (half_pos hRbar)
      (hα1.isClassK.pos ((Dynamics.isClassKInf_invClassKInf hα1High).isClassK.pos (half_pos hRbar)))
  have hσ1_id := isClassKInf_add_id hσ1
  let νmax : ℝ := min νOpt (min (min 1 ((δ' / 4) / (K' + 1)))
    (min (((1 - γ) / (1 + γ)) * r0) (Dynamics.invClassKInf _ hσ1_id cTarget)))
  have hνmax : 0 < νmax := lt_min hνOpt (lt_min
    (lt_min zero_lt_one (div_pos (by linarith) (by linarith)))
    (lt_min (mul_pos (div_pos (by linarith) (by linarith)) hr0)
      ((Dynamics.isClassKInf_invClassKInf hσ1_id).isClassK.pos hcTarget)))
  have h0_mem : (0 : AugState nx np) ∈
      interior (augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0)) :=
    zero_mem_interior_augRegion hNom.isClassKInf_αHigh hHom.2.1 hlam hRbar hr0
      (fun x ↦ (hNom.lyap_bounds x).2)
  refine ⟨K, hK_nonneg, hK_mono, Rbar, δbar, r0, rmax, lam, νmax, δ', μ, α1, σ1, β_iss, γ_iss,
    hRbar, hδbar, hr0, min_le_left _ _, hrmax, hlam, hνmax, hδ', hμ0, hμ1, hα1, hσ1, hβ_iss,
    hγ_iss, h0_mem, ?_⟩
  intro ν hν_pos hν_le hK_cond xInitSeq uInitSeq pHatInit v v0
    hNoise hxInit huInit hInitGram hχ0
  dsimp only
  rcases hNoise with ⟨_, hNoise_bound⟩
  rcases hOpt hν_pos (hν_le.trans (min_le_left _ _)) with ⟨_, _, hOpt_step⟩
  have hν_le_rest : ν ≤ min (min 1 ((δ' / 4) / (K' + 1)))
      (min (((1 - γ) / (1 + γ)) * r0) (Dynamics.invClassKInf _ hσ1_id cTarget)) :=
    hν_le.trans (min_le_right _ _)
  have hν_le_1 : ν ≤ 1 := hν_le_rest.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν_le_δ : ν ≤ (δ' / 4) / (K' + 1) :=
    hν_le_rest.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν_le_r0 : ν ≤ ((1 - γ) / (1 + γ)) * r0 :=
    hν_le_rest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν_le_c : ν ≤ Dynamics.invClassKInf _ hσ1_id cTarget :=
    hν_le_rest.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr0_le_rbar : r0 ≤ rbar := (min_le_left rmax _).trans (min_le_left rbar _)
  let uInitPast : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu) := Fin.init uInitSeq
  classical
  let uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
      EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu) :=
    fun xPastInit uPast xCurr pHat ↦
      if h : ∃ δ u, IsMPCFeasiblePoint dyn κ α σ hHom.2.1 μ δ' xPastInit uPast xCurr pHat δ u
      then h.choose_spec.choose
      else 0
  let W : ℕ → ClosedLoopWindow nx nu np L' :=
    augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0
  let χ : ℕ → AugState nx np :=
    augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0
  have huObs_feas : ∀ (xPastInit : EuclideanSpace ℝ (Fin nx))
      (uPast : Fin L' → EuclideanSpace ℝ (Fin nu))
      (xCurr : EuclideanSpace ℝ (Fin nx)) (pHat : EuclideanSpace ℝ (Fin np)),
      ‖xPastInit‖ ≤ M0 + 1 → (∀ k, uPast k ∈ dyn.ctrlSet) → ‖xCurr‖ ≤ M0 + 1 →
      (L' = 0 → xPastInit = xCurr) →
      ∃ δ, IsMPCFeasiblePoint dyn κ α σ hHom.2.1 μ δ' xPastInit uPast xCurr pHat δ
        (uObs xPastInit uPast xCurr pHat) := by
    intro xPastInit uPast xCurr pHat hxP huP hxC hL0
    dsimp only [uObs]
    split_ifs with h
    · exact ⟨h.choose, h.choose_spec.choose_spec⟩
    · exact False.elim (h (hMPC_feas xPastInit hxP uPast huP xCurr hxC pHat hL0))
  have hInv_all := closedLoop_invariant_induction hNom hHom ⟨hrbar, hγ0, hOpt_step⟩
    rfl hRbar hlam hμ0 hα1 hσ1 hRbar_M0 hK'_nonneg hK'_lip hDiss
    (fun hx hu hgram hv ↦
      hProp44 (M := M0) (lt_min hδbar0 hδbar) hν_pos hK_cond hx hu hgram hv)
    hν_le_1 hν_le_δ hν_le_r0 hν_le_c hr0_le_rbar (min_le_left _ _) (min_le_right _ _)
    xInitSeq uInitSeq pHatInit v v0 ⟨hν_pos, hNoise_bound⟩
    hxInit huInit hInitGram hχ0 uObs huObs_feas
  have hEx_all : ∀ k : ℕ, ∃! pstar : EuclideanSpace ℝ (Fin np),
      pstar ∈ Metric.closedBall dyn.trueParam ν ∧
      IsMinOn (cumulativeError dyn θ ((W k).winX 0)
        (Fin.snoc (W k).winU (windowAppliedControl κ uObs v0 k (W k)))
        (fun j ↦ v (k + j.1)))
        (Metric.closedBall dyn.trueParam ν) pstar := fun k ↦ by
    rcases hInv_all k with ⟨hxk, huk_past, huk_curr, _, hgramk, _⟩
    have hu_all_k : ∀ j : Fin (L' + 2),
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin nu))
          (W k).winU (windowAppliedControl κ uObs v0 k (W k)) j ∈ dyn.ctrlSet := fun j ↦
      Fin.lastCases (by rw [Fin.snoc_last]; exact huk_curr)
        (fun i ↦ by rw [Fin.snoc_castSucc]; exact huk_past i) j
    have hv_all_k : ‖(fun j : Fin (L' + 2) ↦ v (k + j.1))‖ ≤ ν :=
      (pi_norm_le_iff_of_nonneg hν_pos.le).mpr fun j ↦ (hNoise_bound (k + j.1)).1
    exact hProp44 (M := M0) (lt_min hδbar0 hδbar) hν_pos hK_cond (hxk 0) hu_all_k hgramk hv_all_k
  let pStar : ℕ → EuclideanSpace ℝ (Fin np) := fun k ↦ (hEx_all k).choose
  have hMain1 : ∀ k : ℕ,
      let Wk := augClosedLoopWindow dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k
      let χk := augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k
      let χNext := augClosedLoopState dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 (k + 1)
      let wk : AugDisturbance np nx := (pStar k - dyn.trueParam, v0 (L' + 1 + k))
      (∀ j, Wk.winX j ∈ Metric.closedBall 0 M0) ∧
      windowAppliedControl κ uObs v0 k Wk ∈ dyn.ctrlSet ∧
      pStar k ∈ Metric.closedBall dyn.trueParam ν ∧
      IsMinOn (cumulativeError dyn θ (Wk.winX 0)
        (Fin.snoc Wk.winU (windowAppliedControl κ uObs v0 k Wk))
        (fun j ↦ v (k + j.1)))
        (Metric.closedBall dyn.trueParam ν) (pStar k) ∧
      χk ∈ augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0) ∧
      ‖χNext.2‖ ≤ γ * ‖χk.2‖ + (1 + γ) * ‖pStar k - dyn.trueParam‖ ∧
      augLyapunov V σ lam χNext ≤ augLyapunov V σ lam χk - α1 ‖χk‖ + σ1 ‖wk‖ := fun k ↦ by
    rcases hInv_all k with ⟨hxk, _, huk_curr, ⟨δk, hfeask⟩, _, hχk⟩
    have hpstark_ball : pStar k ∈ Metric.closedBall dyn.trueParam ν :=
      (hEx_all k).choose_spec.1.1
    have hpstark_min : IsMinOn (cumulativeError dyn θ ((W k).winX 0)
        (Fin.snoc (W k).winU (windowAppliedControl κ uObs v0 k (W k)))
        (fun j ↦ v (k + j.1)))
        (Metric.closedBall dyn.trueParam ν) (pStar k) :=
      (hEx_all k).choose_spec.1.2
    have hek_norm : ‖(χ k).2‖ ≤ r0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hχk.2.2
    have hpHatk_ball : (W k).pHat ∈ Metric.closedBall dyn.trueParam rbar := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hek_norm.trans hr0_le_rbar
    have heNext_bound : ‖(χ (k + 1)).2‖ ≤
        γ * ‖(χ k).2‖ + (1 + γ) * ‖pStar k - dyn.trueParam‖ :=
      error_contraction_of_optimizer hγ0.le
        (hOpt_step (L' + 1 + k) (by omega) ((W k).winX 0)
          (Fin.snoc (W k).winU (windowAppliedControl κ uObs v0 k (W k)))
          (fun j ↦ v (k + j.1)) (pStar k)
          ((pi_norm_le_iff_of_nonneg hν_pos.le).mpr fun j ↦ (hNoise_bound (k + j.1)).1)
          hpstark_ball hpstark_min (W k).pHat hpHatk_ball)
    have hDissk : augLyapunov V σ lam (χ (k + 1)) ≤
        augLyapunov V σ lam (χ k) - α1 ‖χ k‖ +
          σ1 ‖((pStar k - dyn.trueParam, v0 (L' + 1 + k)) : AugDisturbance np nx)‖ := by
      have hstep := sub_le_iff_le_add'.mp
        (hDiss (augClosedLoopState_succ_fst dyn κ uObs ψ xInitSeq uInitPast pHatInit v v0 k)
          (hfeask.sigma_norm_le hNom.isClassKInf_α.isClassK hμ0.le) heNext_bound)
      linarith
    exact ⟨fun j ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hxk j,
      huk_curr, hpstark_ball, hpstark_min, hχk, heNext_bound, hDissk⟩
  obtain ⟨hMain2, hMain_lim⟩ := error_contraction_bound_and_limsup hγ0 (by linarith) hν_pos.le
    (e := fun k ↦ (χ k).2) fun k ↦ by
      rcases hMain1 k with ⟨_, _, hpstark_ball, _, _, heNext, _⟩
      have hpstark_norm : ‖pStar k - dyn.trueParam‖ ≤ ν := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hpstark_ball
      nlinarith [mul_le_mul_of_nonneg_left hpstark_norm (by linarith : 0 ≤ 1 + γ)]
  let wSeq : ℕ → AugDisturbance np nx := fun j ↦ (pStar j - dyn.trueParam, v0 (L' + 1 + j))
  have hwSeq_bdd : IsBoundedSeq wSeq :=
    isBoundedSeq_of_forall_norm_le fun j ↦ by
      rcases hMain1 j with ⟨_, _, hpstar_ball, _, _, _, _⟩
      have hp_norm : ‖pStar j - dyn.trueParam‖ ≤ ν := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hpstar_ball
      rw [Prod.norm_def]
      exact max_le hp_norm (hNoise_bound (L' + 1 + j)).2
  have hMain_iss : ∀ k : ℕ,
      ‖χ k‖ ≤ β_iss ‖χ 0‖ (k : ℝ) + γ_iss (seqLinfNorm wSeq) :=
    hTraj_iss (augLyapunov V σ lam) χ wSeq hwSeq_bdd
      (fun k ↦ (augAlphaLow_le_augLyapunov hNom.isClassKInf_αLow hHom.2.1 hlam
        (fun x ↦ (hNom.lyap_bounds x).1) (χ k)).trans'
        ((isClassKInf_augAlphaLow hNom.isClassKInf_αLow hHom.2.1 hlam).isClassK.nonneg
          (norm_nonneg _)))
      (fun k ↦ ⟨augAlphaLow_le_augLyapunov hNom.isClassKInf_αLow hHom.2.1 hlam
        (fun x ↦ (hNom.lyap_bounds x).1) (χ k),
        augLyapunov_le_add_augAlphaHigh hNom.isClassKInf_αHigh hHom.2.1 hlam
          (fun x ↦ (hNom.lyap_bounds x).2) (χ k)⟩)
      (fun k ↦ by rcases hMain1 k with ⟨_, _, _, _, _, _, hDissk⟩; linarith)
  exact ⟨uObs, pStar, hMain1, hMain_iss, hMain2, hMain_lim⟩

/-- **Corollary 6.2 (`cor:ISS_aug_sys`)**:
Under the exact hypotheses of Theorem 6.1 (`outputFeedback_iss_and_limsup_error`), there exist
$K$ (nonnegative and monotone in its second argument), $\widebar{R} > 0$, $\bar{\delta} > 0$,
$r_0 > 0$, $\lambda > 0$, $\nu_{\max} > 0$, $\alpha_1 \in \mathcal{K}_\infty$,
$\sigma_1 \in \mathcal{K}$, $\beta_{\mathrm{iss}} \in \mathcal{KL}$, and
$\gamma_{\mathrm{iss}} \in \mathcal{K}$ with
$(0, 0) \in \mathrm{int}(\Omega)$ where
$\Omega := \Omega_{\widebar{R}} \cap (\mathbb{R}^{n_x} \times \widebar{B}(0, r_0))$, such that
for every noise bound $0 < \nu \le \nu_{\max}$ satisfying
$K(M_0, \nu) \nu < \min(\bar{\delta}_0, \bar{\delta})$, every bounded noise realization
`IsBoundedNoise ν v v0`, and every admissible initial window starting in $\Omega$, there exist
an observability-seeking control law `uObs` and local MHPE minimizer sequence `pStar` whose
closed-loop trajectory $\chi$ and disturbance sequence $w_k = (p^*_k - \bar{p}, v_{0,L'+1+k})$
satisfy:

1. Forward invariance of $\Omega$: $\chi_k \in \Omega$ for all $k : \mathbb{N}$.
2. Disturbance bound: $w_k \in \widebar{B}(0, \nu)$ for all $k : \mathbb{N}$ and `IsBoundedSeq w`.
3. ISS-Lyapunov dissipation on $\Omega$:
   $W(\chi_{k+1}) \le W(\chi_k) - \alpha_1(\Vert \chi_k \Vert) + \sigma_1(\Vert w_k \Vert)$.
4. Closed-loop ISS bound on $\Omega$:
   $\Vert \chi_k \Vert \le \beta_{\mathrm{iss}}(\Vert \chi_0 \Vert, k) +
   \gamma_{\mathrm{iss}}(\Vert w \Vert_\infty)$.
5. Finite-time and asymptotic estimation-error bounds (`eq:lim_error`):
   $\Vert (\chi_k)_2 \Vert \le \gamma^k \Vert (\chi_0)_2 \Vert + \frac{1+\gamma}{1-\gamma}\nu$
   and $\limsup_{k \to +\infty} \Vert (\chi_k)_2 \Vert \le \frac{1+\gamma}{1-\gamma}\nu$.
-/
theorem cor_ISS_aug_sys
    (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet)
    {L' : ℕ}
    {κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu)}
    {Lκ : NNReal} {V : EuclideanSpace ℝ (Fin nx) → ℝ} {αLow αHigh α σ : ℝ → ℝ}
    (hNom : NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ)
    {s : ℝ} (hHom : IsHomogeneousClassKInf σ s)
    {ψ : ℕ → EuclideanSpace ℝ (Fin nx) → (Fin (L' + 2) → EuclideanSpace ℝ (Fin nu)) →
      (Fin (L' + 2) → EuclideanSpace ℝ (Fin ny)) → EuclideanSpace ℝ (Fin np) →
      EuclideanSpace ℝ (Fin np)}
    {rbar γ νOpt : ℝ} (hνOpt : 0 < νOpt)
    (hOpt : ∀ {ν : ℝ}, 0 < ν → ν ≤ νOpt → FastOptimizerAssump dyn θ (L' + 2) ψ rbar γ ν)
    (hγ_half : γ < 1 / 2)
    (hMPC : MPCAdmissibilityAssump dyn κ α σ hHom.2.1 L')
    {M0 δbar0 : ℝ}
    (hInitObs : InitialObservabilityAssump dyn (L' + 2) M0 δbar0) :
    ∃ (K : ℝ → ℝ → ℝ),
      (∀ M ν', 0 ≤ K M ν') ∧
      (∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) ∧
      ∃ (Rbar δbar r0 lam νmax : ℝ) (α1 σ1 : ℝ → ℝ)
        (β_iss : ℝ → ℝ → ℝ) (γ_iss : ℝ → ℝ),
        0 < Rbar ∧ 0 < δbar ∧ 0 < r0 ∧ 0 < lam ∧ 0 < νmax ∧
        ODE.IsClassKInf α1 ∧ ODE.IsClassK σ1 ∧
        ODE.IsClassKL β_iss ∧ ODE.IsClassK γ_iss ∧
        let Ω : Set (AugState nx np) :=
          augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0)
        (0 : AugState nx np) ∈ interior Ω ∧
        ∀ {ν : ℝ}, 0 < ν → ν ≤ νmax → K M0 ν * ν < min δbar0 δbar →
          ∀ (xInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx))
            (uInitSeq : Fin (L' + 2) → EuclideanSpace ℝ (Fin nu))
            (pHatInit : EuclideanSpace ℝ (Fin np))
            (v : ℕ → EuclideanSpace ℝ (Fin ny))
            (v0 : ℕ → EuclideanSpace ℝ (Fin nx)),
            IsBoundedNoise ν v v0 →
            (∀ j, ‖xInitSeq j‖ ≤ M0) →
            (∀ j, uInitSeq j ∈ dyn.ctrlSet) →
            (observabilityGramian dyn (xInitSeq 0) uInitSeq dyn.trueParam -
              δbar0 • (1 : Matrix (Fin np) (Fin np) ℝ)).PosSemidef →
            (xInitSeq (Fin.last (L' + 1)), pHatInit - dyn.trueParam) ∈ Ω →
            ∃ (uObs : EuclideanSpace ℝ (Fin nx) → (Fin L' → EuclideanSpace ℝ (Fin nu)) →
                EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) →
                EuclideanSpace ℝ (Fin nu))
              (pStar : ℕ → EuclideanSpace ℝ (Fin np)),
              let χ : ℕ → AugState nx np :=
                augClosedLoopState dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit v v0
              let wSeq : ℕ → AugDisturbance np nx :=
                fun j ↦ (pStar j - dyn.trueParam, v0 (L' + 1 + j))
              (∀ k : ℕ, χ k ∈ Ω) ∧
              ((∀ k : ℕ, wSeq k ∈ Metric.closedBall 0 ν) ∧ IsBoundedSeq wSeq) ∧
              (∀ k : ℕ, augLyapunov V σ lam (χ (k + 1)) ≤
                augLyapunov V σ lam (χ k) - α1 ‖χ k‖ + σ1 ‖wSeq k‖) ∧
              (∀ k : ℕ, ‖χ k‖ ≤ β_iss ‖χ 0‖ (k : ℝ) + γ_iss (seqLinfNorm wSeq)) ∧
              (∀ k : ℕ, ‖(χ k).2‖ ≤ γ ^ k * ‖(χ 0).2‖ + ((1 + γ) / (1 - γ)) * ν) ∧
              Filter.limsup (fun k : ℕ ↦ ‖(χ k).2‖) Filter.atTop ≤
                ((1 + γ) / (1 - γ)) * ν := by
  obtain ⟨K, hK_nonneg, hK_mono, Rbar, δbar, r0, _rmax, lam, νmax, _δ', _μ, α1, σ1, β_iss, γ_iss,
    hRbar, hδbar, hr0, _hr0_le, _hrmax, hlam, hνmax, _hδ', _hμ0, _hμ1, hα1, hσ1, hβ_iss, hγ_iss,
    h0_mem, hMain⟩ :=
    outputFeedback_iss_and_limsup_error dyn θ hNom hHom hνOpt hOpt hγ_half hMPC hInitObs
  refine ⟨K, hK_nonneg, hK_mono, Rbar, δbar, r0, lam, νmax, α1, σ1, β_iss, γ_iss,
    hRbar, hδbar, hr0, hlam, hνmax, hα1, hσ1, hβ_iss, hγ_iss, h0_mem, ?_⟩
  intro ν hν_pos hν_le hK_cond xInitSeq uInitSeq pHatInit v v0
    hNoise hxInit huInit hInitGram hχ0
  obtain ⟨uObs, pStar, hStep, hISS, hErr, hLim⟩ :=
    hMain hν_pos hν_le hK_cond xInitSeq uInitSeq pHatInit v v0
      hNoise hxInit huInit hInitGram hχ0
  have hw_norm : ∀ k : ℕ,
      ‖((pStar k - dyn.trueParam, v0 (L' + 1 + k)) : AugDisturbance np nx)‖ ≤ ν := fun k ↦ by
    have hp_norm : ‖pStar k - dyn.trueParam‖ ≤ ν := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hStep k).2.2.1
    rw [Prod.norm_def]
    exact max_le hp_norm (hNoise.2 (L' + 1 + k)).2
  refine ⟨uObs, pStar, fun k ↦ (hStep k).2.2.2.2.1,
    ⟨fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_norm k,
      isBoundedSeq_of_forall_norm_le hw_norm⟩,
    fun k ↦ (hStep k).2.2.2.2.2.2, hISS, hErr, hLim⟩

end ClosedLoopStabilityProofs

end Papers.arxiv_2303_13993

end
