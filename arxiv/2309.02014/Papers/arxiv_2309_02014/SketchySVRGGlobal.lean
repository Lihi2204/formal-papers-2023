module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02014.EffectiveDimension
public import Papers.arxiv_2309_02014.SketchySVRGGlobalLemmas

import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Linear Convergence of SketchySVRG and Fast Ridge Regression

Formalizes the outer contraction and global convergence theorems for SketchySVRG (`alg:sksvrg`,
Option II) from Section 4 (`theory.tex` lines 588–645, 840–889) of Zachary Frangella, Pratik
Rathore, Shipu Zhao, and Madeleine Udell, *PROMISE: Preconditioned Stochastic Optimization Methods
by Incorporating Scalable Curvature Estimates*, `arXiv:2309.02014` (compiled `\preprintfalse`
JMLR revision, dated `2023-09-05`; distinct from the longer preprint `arXiv:2309.02014v3` cited
in `main.tex:131`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Outer iteration contraction (`lem:sksvrg_out_contract`)**: `svrg_out_contract`.
* **Global linear convergence (`thm:conv_SketchySVRG`)**: `conv_sketchySVRG_of_ge`,
  `conv_sketchySVRG`, and the fast ridge regression corollary `conv_sketchySVRG_quadratic`.

## Formalization Notes

* In `theory.tex` (`\label{thm:conv_SketchySVRG}`, lines 595–604,
  and the fast ridge regression corollary, lines 635–643, compiled `\preprintfalse` revision of
  `arXiv:2309.02014`), `s = 10 log(1 / ε)` omits the initial suboptimality factor
  `F(w₀) - F(w_⋆)` present in the proof (line 884), and both the theorem and ridge corollary omit
  integer ceilings on `m` and `s`; moreover, `lem:sksvrg_out_contract`, `thm:conv_SketchySVRG`,
  and the fast ridge regression corollary implicitly require preconditioner constancy inside each
  inner epoch (`hU : ∀ s k, ... → 0 < k → k < m → m * s + k ∉ U`).
  `conv_sketchySVRG` and `conv_sketchySVRG_quadratic` prove the repaired bounds,
  `SketchySVRGGlobalCounterexamples.lean` constructs counterexamples to the unscaled `S` claims
  together with a joint `Fin 2` witness, and `SketchySVRGGlobalMidEpochCounterexamples.lean`
  constructs counterexamples to the unrestricted-`U` claims (`U = Set.univ`).
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Outer Iteration Contraction (`lem:sksvrg_out_contract`) -/

section OuterContraction

private lemma hasFDerivAt_eq_zero_of_isMin_glob {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {v wStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn F Set.univ wStar) (hd : HasFDerivAt F (innerSL ℝ v) wStar) : v = 0 := by
  have hloc : IsLocalMin (fun t : ℝ ↦ F (wStar + t • v)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (mem_univ (wStar + t • v))
  have hd0 : HasFDerivAt F (innerSL ℝ v) (wStar + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hd
  have hline : HasDerivAt (fun t : ℝ ↦ wStar + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add wStar
  have hφ : HasDerivAt (fun t : ℝ ↦ F (wStar + t • v)) (‖v‖ ^ 2) 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      hd0.comp_hasDerivAt (0 : ℝ) hline
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hloc.hasDerivAt_eq_zero hφ))

private lemma weightedNorm_le_of_isQuadRegular_isSpectralApprox {p : ℕ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_l ζ : ℝ} (hqr_l : IsLowerQuadRegular F Set.univ γ_l) (w_a : EuclideanSpace ℝ (Fin p))
    (happrox : IsSpectralApprox ζ P (Optimization.hessianMatrix F w_a))
    (w : EuclideanSpace ℝ (Fin p)) :
    Matrix.weightedNorm P (w - wStar) ^ 2 ≤ (2 / ((1 - ζ) * γ_l)) * (F w - F wStar) := by
  have hg_star : gradient F wStar = 0 := by
    have hg_eq : gradient F wStar = g_full wStar :=
      (hasGradientAt_iff_hasFDerivAt.2 ((hd_full wStar).congr_fderiv (by ext v; simp))).gradient
    rw [hg_eq, hasFDerivAt_eq_zero_of_isMin_glob hmin (hd_full wStar)]
  have h1 := hqr_l.2 w_a (mem_univ _) wStar (mem_univ _) w (mem_univ _)
  rw [hg_star, inner_zero_left, add_zero] at h1
  have hmono : (1 - ζ) * quadNormSq P (w - wStar) ≤
      quadNormSq (Optimization.hessianMatrix F w_a) (w - wStar) := by
    simpa only [quadNormSq_smul_left] using quadNormSq_mono happrox.lower (w - wStar)
  have hlow : ((1 - ζ) * γ_l / 2) * Matrix.weightedNorm P (w - wStar) ^ 2 ≤ F w - F wStar := by
    rw [← quadNormSq_eq_weightedNorm_sq hP.posSemidef]
    linarith [mul_le_mul_of_nonneg_left hmono (half_pos hqr_l.1).le]
  have hc_pos : 0 < (1 - ζ) * γ_l / 2 := div_pos (mul_pos happrox.one_sub_pos hqr_l.1) two_pos
  have hdiv := mul_le_mul_of_nonneg_left hlow (inv_pos.mpr hc_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hdiv
  refine hdiv.trans_eq ?_
  have h1z : 1 - ζ ≠ 0 := happrox.one_sub_pos.ne'
  have hγl : γ_l ≠ 0 := hqr_l.1.ne'
  field_simp [h1z, hγl]

private lemma gamma_u_pos_of_posDef {p : ℕ} (hp : 0 < p) {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF_pd : ∀ u, (Optimization.hessianMatrix F u).PosDef)
    {γ_l γ_u : ℝ} (hqrF : IsQuadRegular F Set.univ γ_l γ_u) : 0 < γ_u := by
  have hne : EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z ⟨0, hp⟩) h; simp at h0
  have hv := quadNormSq_pos_of_posDef (hF_pd 0) hne
  have h1 := hqrF.1.2 0 (mem_univ _) 0 (mem_univ _) (EuclideanSpace.single ⟨0, hp⟩ 1) (mem_univ _)
  have h2 := hqrF.2.2 0 (mem_univ _) 0 (mem_univ _) (EuclideanSpace.single ⟨0, hp⟩ 1) (mem_univ _)
  simp only [sub_zero] at h1 h2; have hl := hqrF.1.1; nlinarith

/-- **Outer iteration contraction for SketchySVRG Option II (`lem:sksvrg_out_contract`)**:
under `1 ≤ m`, `0 < η`, `2 * η * L_P < 1`, intra-epoch lazy update discipline, `st.η = η`,
`getLR _ _ = η`, and `IsSpectralApprox ζ P_s (H w_a)`,
`E[F(w_out) - F(wStar)] ≤ (1 / ((1 - ζ) γ_l η (1 - 2 η L_P) m) + 2 η L_P / (1 - 2 η L_P))`
times `F st.w - F wStar`. -/
theorem svrg_out_contract {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g m s p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    (hm : 1 ≤ m) {ep : Ω → EpochSample n m} (hep : IsUniformFintype ep μ)
    (U : Set ℕ) (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (hF_gdiff : ∀ u, ∀ i, DifferentiableAt ℝ (gradient (F_comp i)) u)
    (hComp_psd : ∀ u, ∀ i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef)
    (hF_pd : ∀ u, (Optimization.hessianMatrix F u).PosDef)
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_l γ_u γ_max τ_star ζ : ℝ} {γ_u_i : Fin n → ℝ}
    (hγ_i_pos : ∀ i, 0 < γ_u_i i) (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hqrF : IsQuadRegular F Set.univ γ_l γ_u)
    (hqrC : ∀ i, IsUpperQuadRegular (F_comp i) Set.univ (γ_u_i i))
    (hτ_pos : 0 < τ_star) (hdissim : hessianDissim F_comp Set.univ ≤ τ_star)
    (st : SketchySVRGState p) {η : ℝ}
    (happrox : ∃ w_a, IsSpectralApprox ζ
      (@ite _ (m * s ∈ U) (Classical.propDecidable _) (updP (m * s) st.w) st.precond)
      (Optimization.hessianMatrix F w_a))
    (hU : ∀ k : ℕ, 0 < k → k < m → m * s + k ∉ U)
    (hLR : ∀ j P', getLR j P' = η) (hst_η : st.η = η)
    (hη_pos : 0 < η) (h2ηL : 2 * η * precondSmoothConst n b_g γ_u γ_max τ_star ζ < 1) :
    let L_P := precondSmoothConst n b_g γ_u γ_max τ_star ζ
    ∫ ω, F (sketchySVRGOneEpochOptionII U updP getLR g m s g_full e st (ep ω)).w ∂μ - F wStar ≤
      (1 / ((1 - ζ) * γ_l * η * (1 - 2 * η * L_P) * (m : ℝ)) +
        (2 * η * L_P) / (1 - 2 * η * L_P)) * (F st.w - F wStar) := by
  rw [hep.integral_comp
    (fun s_ep ↦ F (sketchySVRGOneEpochOptionII U updP getLR g m s g_full e st s_ep).w),
    smul_eq_mul]
  obtain ⟨w_a, hwa⟩ := happrox
  let P_s := @ite _ (m * s ∈ U) (Classical.propDecidable _) (updP (m * s) st.w) st.precond
  have hP_s : P_s.PosDef := posDef_of_isSpectralApprox (hF_pd w_a) hwa
  have ⟨hH_dissim, hub_comp, hub_full⟩ := quadRegular_bridge (by omega) hF hd_comp hd_full
    hF_gdiff hComp_psd hF_pd hqrC hqrF.2 hdissim w_a
  have hγ_u_pos : 0 < γ_u := gamma_u_pos_of_posDef hp hF_pd hqrF
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  intro L_P
  let mSpaceP : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let mSingP : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ₀, _, hμ₀⟩ := @exists_isUniformFintype _ _ _ mSpaceP mSingP
  have h1_all (w : EuclideanSpace ℝ (Fin p)) :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
          Matrix.weightedNorm P_s ((w - η • P_s⁻¹.toEuclideanLin
            (svrgGradEst g (fun _ ↦ g_full st.w) (permBatch e σ) w st.w)) - wStar) ^ 2 ≤
        Matrix.weightedNorm P_s (w - wStar) ^ 2 +
          2 * η * (2 * η * L_P - 1) * (F w - F wStar) + 4 * η ^ 2 * L_P * (F st.w - F wStar) := by
    have h1 := @svrg_one_step_bound _ mSpaceP μ₀ _ _ _ hn hb_pos e hp id hμ₀ P_s
      (Optimization.hessianMatrix F w_a) hP_s (hF_pd w_a) ζ hwa _ (hComp_psd w_a) τ_star
      hτ_pos hH_dissim F_comp F hF g g_full hf_conv hd_comp hd_full wStar hmin γ_u_i γ_max γ_u
      hγ_i_pos hγ_i_le hub_comp hγ_u_pos hub_full η hη_pos.le w st.w
    dsimp only at h1
    rw [hμ₀.integral_comp (fun σ ↦ Matrix.weightedNorm P_s ((w - η • P_s⁻¹.toEuclideanLin
      (svrgGradEst g g_full (permBatch e σ) w st.w)) - wStar) ^ 2)] at h1
    simpa only [smul_eq_mul, svrgGradEst_def] using h1
  let seq : (Fin (m' + 1) → Equiv.Perm (Fin n)) → ℕ → SketchySVRGState p := fun π ↦
    sketchySVRGInnerStateSeq U updP getLR g (m' + 1) s g_full st.w
      (fun j ↦ permBatch e (π j)) st.precond st.η
  let D : ℕ → ℝ := fun k ↦ (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π : Fin (m' + 1) → Equiv.Perm (Fin n), Matrix.weightedNorm P_s ((seq π k).w - wStar) ^ 2
  let E : ℕ → ℝ := fun k ↦ (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π : Fin (m' + 1) → Equiv.Perm (Fin n), (F (seq π k).w - F wStar)
  have hstep (k : ℕ) (hk : k < m' + 1) :
      D (k + 1) ≤ D k + 2 * η * (2 * η * L_P - 1) * E k + 4 * η ^ 2 * L_P * (F st.w - F wStar) := by
    let ek := Fin.insertNthEquiv (fun _ : Fin (m' + 1) ↦ Equiv.Perm (Fin n)) ⟨k, hk⟩
    let w_k : (Fin m' → Equiv.Perm (Fin n)) → EuclideanSpace ℝ (Fin p) :=
      fun πr ↦ (seq (ek (1, πr)) k).w
    have hw_ind (σ : Equiv.Perm (Fin n)) (πr : Fin m' → Equiv.Perm (Fin n)) :
        (seq (ek (σ, πr)) k).w = w_k πr := by
      refine congrArg SketchySVRGState.w (sketchySVRGInnerStateSeq_congr_lt U updP getLR g (m' + 1)
        s g_full st.w st.precond st.η fun j hj ↦ ?_)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h : j = ⟨k, hk⟩ ↦ by simp [h] at hj)
      simp only [ek, ← hi, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
    have hnext (σ : Equiv.Perm (Fin n)) (πr : Fin m' → Equiv.Perm (Fin n)) :
        (seq (ek (σ, πr)) (k + 1)).w = w_k πr - η • P_s⁻¹.toEuclideanLin
          (svrgGradEst g (fun _ ↦ g_full st.w) (permBatch e σ) (w_k πr) st.w) := by
      have hc := (sketchySVRGInnerStateSeq_const_precond U updP getLR g (m' + 1) s g_full st.w
        (fun j ↦ permBatch e (ek (σ, πr) j)) st.precond hst_η hU hLR).2 k hk
      change (seq (ek (σ, πr)) (k + 1)).w = _ at hc
      have hsame : ek (σ, πr) ⟨k, hk⟩ = σ := by
        dsimp only [ek]; rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
      rw [hc, hw_ind σ πr, hsame]
    have hcard_eq : (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ) =
        (Fintype.card (Fin m' → Equiv.Perm (Fin n)) : ℝ) *
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      rw [← Fintype.card_congr ek, Fintype.card_prod, Nat.cast_mul, mul_comm]
    have havg_eq (φ : (Fin (m' + 1) → Equiv.Perm (Fin n)) → ℝ) :
        (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, φ π =
          (Fintype.card (Fin m' → Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ πr,
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, φ (ek (σ, πr))) := by
      rw [(Fintype.sum_equiv ek (fun p ↦ φ (ek p)) φ (fun _ ↦ rfl)).symm, Fintype.sum_prod_type,
        Finset.sum_comm, hcard_eq, _root_.mul_inv_rev,
        mul_comm (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun πr _ ↦ by ring
    have hcPerm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
    have hconst_avg (ψ : EuclideanSpace ℝ (Fin p) → ℝ) :
        (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, ψ (seq π k).w =
          (Fintype.card (Fin m' → Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ πr, ψ (w_k πr) := by
      rw [havg_eq]; refine congrArg _ (Finset.sum_congr rfl fun πr _ ↦ ?_)
      simp_rw [hw_ind _ πr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hcPerm, one_mul]
    have hD1 : D (k + 1) = (Fintype.card (Fin m' → Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ πr,
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, Matrix.weightedNorm P_s
          ((w_k πr - η • P_s⁻¹.toEuclideanLin
            (svrgGradEst g (fun _ ↦ g_full st.w) (permBatch e σ) (w_k πr) st.w)) -
            wStar) ^ 2) := by
      rw [show D (k + 1) = (Fintype.card _ : ℝ)⁻¹ * ∑ π, _ from rfl, havg_eq]
      exact congrArg _ (Finset.sum_congr rfl fun πr _ ↦ congrArg _ (Finset.sum_congr rfl
        fun σ _ ↦ by rw [hnext σ πr]))
    rw [hD1, show D k = _ from hconst_avg fun w ↦ Matrix.weightedNorm P_s (w - wStar) ^ 2,
      show E k = _ from hconst_avg fun w ↦ F w - F wStar]
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun (πr : Fin m' → Equiv.Perm (Fin n)) (_ : πr ∈ Finset.univ) ↦
        h1_all (w_k πr))
      (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin m' → Equiv.Perm (Fin n)))))
    refine hsum.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin m' → Equiv.Perm (Fin n)))]
  have hsum_step : D (m' + 1) - D 0 ≤
      2 * η * (2 * η * L_P - 1) * (∑ k ∈ Finset.range (m' + 1), E k) +
        ((m' + 1 : ℕ) : ℝ) * (4 * η ^ 2 * L_P * (F st.w - F wStar)) := by
    rw [← Finset.sum_range_sub D (m' + 1)]
    refine (Finset.sum_le_sum fun k (hk : k ∈ Finset.range (m' + 1)) ↦
      show D (k + 1) - D k ≤
        2 * η * (2 * η * L_P - 1) * E k + 4 * η ^ 2 * L_P * (F st.w - F wStar) by
          linarith [hstep k (Finset.mem_range.mp hk)]).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hDm_nn : 0 ≤ D (m' + 1) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hD0_bnd : D 0 ≤ (2 / ((1 - ζ) * γ_l)) * (F st.w - F wStar) := by
    rw [show D 0 = Matrix.weightedNorm P_s (st.w - wStar) ^ 2 by
      simp [D, show ∀ π, (seq π 0).w = st.w from fun _ ↦ rfl]]
    exact weightedNorm_le_of_isQuadRegular_isSpectralApprox hP_s hd_full hmin hqrF.1 w_a hwa st.w
  have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
  have hLHS_eq : (Fintype.card (EpochSample n (m' + 1)) : ℝ)⁻¹ * ∑ ep : EpochSample n (m' + 1),
      F (sketchySVRGOneEpochOptionII U updP getLR g (m' + 1) s g_full e st ep).w - F wStar =
      ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (m' + 1), E k := by
    have hcP : (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin (m' + 1) → Equiv.Perm (Fin n)))
    have hcard_ep : (Fintype.card (EpochSample n (m' + 1)) : ℝ) =
        (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ) * ((m' + 1 : ℕ) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hsum_t : ∑ ep : EpochSample n (m' + 1),
        F (sketchySVRGOneEpochOptionII U updP getLR g (m' + 1) s g_full e st ep).w =
        (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin n)) : ℝ) *
          (∑ k ∈ Finset.range (m' + 1), E k + ((m' + 1 : ℕ) : ℝ) * F wStar) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range E (m' + 1)]
      simp only [E, sketchySVRGOneEpochOptionII_w, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, mul_add]
      simp_rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcP, one_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_t, hcard_ep]; field_simp [hcP, hm_ne]; ring
  have hden_pos : 0 < 2 * η * (1 - 2 * η * L_P) * ((m' + 1 : ℕ) : ℝ) := by
    have : 0 < 1 - 2 * η * L_P := by linarith
    positivity
  have hcore : 2 * η * (1 - 2 * η * L_P) * ((m' + 1 : ℕ) : ℝ) *
      (((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (m' + 1), E k) ≤
      (2 / ((1 - ζ) * γ_l) + 4 * ((m' + 1 : ℕ) : ℝ) * η ^ 2 * L_P) * (F st.w - F wStar) := by
    rw [mul_assoc (2 * η * (1 - 2 * η * L_P)), show ((m' + 1 : ℕ) : ℝ) *
      (((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (m' + 1), E k) =
        ∑ k ∈ Finset.range (m' + 1), E k by field_simp [hm_ne]]
    linarith
  rw [hLHS_eq]
  have hdiv := mul_le_mul_of_nonneg_left hcore (inv_pos.mpr hden_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hwa.one_sub_pos.ne', hqrF.1.1.ne', hη_pos.ne', (sub_pos.mpr h2ηL).ne', hm_ne]; ring

end OuterContraction

/-! ### 2. Global Linear Convergence (`thm:conv_SketchySVRG`) and Ridge Regression -/

section GlobalConvergence

private lemma isUniformFintype_pi_glob {ι Ω α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [Fintype α] [Nonempty α] {μ : Measure Ω} {π : Ω → α}
    (hπ : IsUniformFintype π μ) :
    IsUniformFintype (fun (ωs : ι → Ω) (i : ι) ↦ π (ωs i)) (Measure.pi fun _ : ι ↦ μ) := by
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  refine isUniformFintype_iff.mpr ⟨fun f ↦ ?_, fun f ↦ ?_⟩ <;>
    have hpre : (fun (ωs : ι → Ω) i ↦ π (ωs i)) ⁻¹' {f} =
        Set.univ.pi fun i : ι ↦ π ⁻¹' {f i} := by ext ωs; simp [funext_iff]
  · rw [hpre]; exact MeasurableSet.univ_pi fun i ↦ hπ.measurable_preimage_singleton (f i)
  · rw [hpre, Measure.pi_pi]
    simp_rw [hπ.measure_preimage_singleton, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, ← ENNReal.inv_pow, Nat.cast_pow]

private lemma precondSmoothConst_pos {n b_g : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (hb_le : b_g ≤ n)
    {γ_u γ_max τ_star ζ : ℝ} (hγ_u : 0 < γ_u) (hγ_max : 0 < γ_max) (hτ : 0 < τ_star)
    (h1z : 0 < 1 + ζ) : 0 < precondSmoothConst n b_g γ_u γ_max τ_star ζ := by
  rw [precondSmoothConst_def]
  have hden : (0 : ℝ) < (b_g : ℝ) * ((n : ℝ) - 1) := by
    have : (0 : ℝ) < (b_g : ℝ) := Nat.cast_pos.mpr hb_pos
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    positivity
  have hb1 : (0 : ℝ) ≤ (b_g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ b_g := Nat.one_le_cast.mpr hb_pos; linarith
  have hnb : (0 : ℝ) ≤ (n : ℝ) - (b_g : ℝ) := by
    have : (b_g : ℝ) ≤ n := Nat.cast_le.mpr hb_le; linarith
  have hsum : 0 < ((n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_u +
      τ_star * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_max := by
    rcases eq_or_lt_of_le hb1 with hb1_eq | hb1_pos
    · have hn1 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have hnb_pos : 0 < (n : ℝ) - (b_g : ℝ) := by linarith
      have ht1 : 0 ≤ ((n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_u := by
        positivity
      have ht2 : 0 < τ_star * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_max := by
        positivity
      linarith
    · have ht1 : 0 < ((n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_u := by
        positivity
      have ht2 : 0 ≤ τ_star * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_max := by
        positivity
      linarith
  exact mul_pos hsum h1z

private lemma contraction_le_nine_tenths {L_P γ_l ζ η : ℝ} {m : ℕ}
    (hL_pos : 0 < L_P) (hγ_pos : 0 < γ_l) (h1mz : 0 < 1 - ζ) (hη_eq : η = 1 / (8 * L_P))
    (hm_ge : 19 / (1 - ζ) * (L_P / γ_l) ≤ (m : ℝ)) :
    1 / ((1 - ζ) * γ_l * η * (1 - 2 * η * L_P) * (m : ℝ)) + (2 * η * L_P) / (1 - 2 * η * L_P) ≤
      9 / 10 := by
  have h2ηL : 2 * η * L_P = 1 / 4 := by rw [hη_eq]; field_simp [hL_pos.ne']; norm_num
  have h1m : 1 - 2 * η * L_P = 3 / 4 := by rw [h2ηL]; norm_num
  have ht2 : (2 * η * L_P) / (1 - 2 * η * L_P) = 1 / 3 := by rw [h2ηL]; norm_num
  have hden_ge : 57 / 32 ≤ (1 - ζ) * γ_l * η * (1 - 2 * η * L_P) * (m : ℝ) := by
    have hcoeff_nn : 0 ≤ (1 - ζ) * γ_l * η * (1 - 2 * η * L_P) := by
      have : 0 ≤ η := by rw [hη_eq]; positivity
      rw [h1m]; positivity
    have h1 := mul_le_mul_of_nonneg_left hm_ge hcoeff_nn
    refine le_trans (le_of_eq ?_) h1
    rw [h1m, hη_eq]; field_simp [hL_pos.ne', hγ_pos.ne', h1mz.ne']; ring
  have ht1 : 1 / ((1 - ζ) * γ_l * η * (1 - 2 * η * L_P) * (m : ℝ)) ≤ 32 / 57 := by
    rw [one_div, inv_le_comm₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- **Global linear convergence of SketchySVRG Option II (`thm:conv_SketchySVRG`)** for any
inner loop count `m ≥ ⌈(19 / (1 - ζ)) * q̄⌉` and any `S` outer epochs:
expected suboptimality contracts at rate `(9 / 10) ^ S`, and reaches `≤ ε` once
`S ≥ ⌈10 * log((F w₀ - F wStar) / ε)⌉`. -/
theorem conv_sketchySVRG_of_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g m S p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {ep : Ω → EpochSample n m} (hep : IsUniformFintype ep μ)
    (U : Set ℕ) (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (hF_gdiff : ∀ u, ∀ i, DifferentiableAt ℝ (gradient (F_comp i)) u)
    (hComp_psd : ∀ u, ∀ i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef)
    (hF_pd : ∀ u, (Optimization.hessianMatrix F u).PosDef)
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_l γ_u γ_max τ_star ζ : ℝ} {γ_u_i : Fin n → ℝ}
    (hγ_i_pos : ∀ i, 0 < γ_u_i i) (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hqrF : IsQuadRegular F Set.univ γ_l γ_u)
    (hqrC : ∀ i, IsUpperQuadRegular (F_comp i) Set.univ (γ_u_i i))
    (hτ_pos : 0 < τ_star) (hdissim : hessianDissim F_comp Set.univ ≤ τ_star)
    (w₀ : EuclideanSpace ℝ (Fin p)) (P₀ : Matrix (Fin p) (Fin p) ℝ) {η ε : ℝ} (hε : 0 < ε)
    (hP₀ : ∃ w_a, IsSpectralApprox ζ P₀ (Optimization.hessianMatrix F w_a))
    (hupdP : ∀ j ∈ U, ∀ w, ∃ w_a, IsSpectralApprox ζ (updP j w) (Optimization.hessianMatrix F w_a))
    (hU : ∀ s k : ℕ, s < S → 0 < k → k < m → m * s + k ∉ U)
    (hLR : ∀ j P', getLR j P' = η)
    (hη_eq : η = 1 / (8 * precondSmoothConst n b_g γ_u γ_max τ_star ζ))
    (hm_ge : Nat.ceil ((19 / (1 - ζ)) *
      weightedQuadRegRatio n b_g γ_l γ_u γ_max τ_star ζ) ≤ m) :
    let L_P := precondSmoothConst n b_g γ_u γ_max τ_star ζ
    let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
    let w_out := fun ωs : Fin S → Ω ↦
      (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e
        { w := w₀, precond := P₀, η := η } S (fun s ↦ ep (ωs s))).w
    ∫ ωs, F (w_out ωs) ∂μ_S - F wStar ≤ (9 / 10 : ℝ) ^ S * (F w₀ - F wStar) ∧
      (Nat.ceil (10 * Real.log ((F w₀ - F wStar) / ε)) ≤ S →
        ∫ ωs, F (w_out ωs) ∂μ_S - F wStar ≤ ε) ∧
      1 / (8 * L_P) = η := by
  intro L_P μ_S w_out
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨w_a0, hwa0⟩ := hP₀
  have hγ_u_pos : 0 < γ_u := gamma_u_pos_of_posDef hp hF_pd hqrF
  have hγ_max_pos : 0 < γ_max := (hγ_i_pos ⟨0, by omega⟩).trans_le (hγ_i_le ⟨0, by omega⟩)
  have hL_pos : 0 < L_P :=
    precondSmoothConst_pos hn hb_pos hb_le hγ_u_pos hγ_max_pos hτ_pos hwa0.one_add_pos
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have h2ηL : 2 * η * L_P < 1 := by
    rw [show 2 * η * L_P = 1 / 4 by
      rw [hη_eq]; change 2 * (1 / (8 * L_P)) * L_P = 1 / 4
      field_simp [hL_pos.ne']; norm_num]
    norm_num
  have hq_pos : 0 < weightedQuadRegRatio n b_g γ_l γ_u γ_max τ_star ζ :=
    div_pos hL_pos hqrF.1.1
  have hm_real : 19 / (1 - ζ) * (L_P / γ_l) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ge)
  have hm_pos : 1 ≤ m := by
    have hpos_r : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos (div_pos (by norm_num) hwa0.one_sub_pos)
      hq_pos) hm_real
    exact_mod_cast hpos_r
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  have hcontr_le : 1 / ((1 - ζ) * γ_l * η * (1 - 2 * η * L_P) * (m : ℝ)) +
      (2 * η * L_P) / (1 - 2 * η * L_P) ≤ 9 / 10 :=
    contraction_le_nine_tenths hL_pos hqrF.1.1 hwa0.one_sub_pos hη_eq hm_real
  let st₀ : SketchySVRGState p := { w := w₀, precond := P₀, η := η }
  have hstate_inv : ∀ (k : ℕ) (hk : k ≤ S) (traj : Fin k → EpochSample n m),
      let st := sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k traj
      st.η = η ∧ ∃ w_a, IsSpectralApprox ζ st.precond (Optimization.hessianMatrix F w_a) := by
    intro k hk traj
    induction k with
    | zero => exact ⟨rfl, w_a0, hwa0⟩
    | succ k ih =>
      obtain ⟨hη_prev, w_prev, hw_prev⟩ := ih (Nat.le_of_succ_le hk) (Fin.init traj)
      set prev := sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k (Fin.init traj)
      have hc := (sketchySVRGInnerStateSeq_const_precond U updP getLR g m k g_full prev.w
        (fun j ↦ permBatch e ((traj (Fin.last k)).1 j)) prev.precond hη_prev
        (fun j hj1 hjm ↦ hU k j (Nat.lt_of_succ_le hk) hj1 hjm) hLR).1 m hm_pos le_rfl
      refine ⟨hc.2, ?_⟩
      change ∃ w_a, IsSpectralApprox ζ (sketchySVRGInnerStateSeq _ _ _ _ _ _ _ _ _ _ _ m).precond _
      rw [hc.1]
      by_cases hkU : m * k ∈ U
      · simpa only [hkU, ↓reduceIte] using hupdP (m * k) hkU prev.w
      · simpa only [hkU, ↓reduceIte] using ⟨w_prev, hw_prev⟩
  have havg_bound : ∀ (k : ℕ) (hk : k ≤ S),
      (Fintype.card (Fin k → EpochSample n m) : ℝ)⁻¹ * ∑ traj : Fin k → EpochSample n m,
          (F (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k traj).w - F wStar) ≤
        (9 / 10 : ℝ) ^ k * (F w₀ - F wStar) := by
    intro k hk
    induction k with
    | zero => simp [st₀]
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      let ek := Fin.snocEquiv (fun _ : Fin (k + 1) ↦ EpochSample n m)
      have hcard_eq : (Fintype.card (Fin (k + 1) → EpochSample n m) : ℝ) =
          (Fintype.card (Fin k → EpochSample n m) : ℝ) *
            (Fintype.card (EpochSample n m) : ℝ) := by
        rw [← Fintype.card_congr ek, Fintype.card_prod, Nat.cast_mul, mul_comm]
      let mSpaceE : MeasurableSpace (EpochSample n m) := ⊤
      let mSingE : MeasurableSingletonClass (EpochSample n m) := ⟨fun _ ↦ trivial⟩
      obtain ⟨μ_ep, _, hμ_ep⟩ := @exists_isUniformFintype _ _ _ mSpaceE mSingE
      have hone (traj : Fin k → EpochSample n m) :
          (Fintype.card (EpochSample n m) : ℝ)⁻¹ * ∑ ep_s : EpochSample n m,
              (F (sketchySVRGOneEpochOptionII U updP getLR g m k g_full e
                (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k traj) ep_s).w -
                F wStar) ≤
            (9 / 10 : ℝ) *
              (F (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k traj).w -
                F wStar) := by
        set st_k := sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k traj
        obtain ⟨hη_k, w_ak, hw_ak⟩ := hstate_inv k (Nat.le_of_succ_le hk) traj
        have happrox_k : ∃ w_a, IsSpectralApprox ζ
            (@ite _ (m * k ∈ U) (Classical.propDecidable _) (updP (m * k) st_k.w) st_k.precond)
            (Optimization.hessianMatrix F w_a) := by
          by_cases hkU : m * k ∈ U
          · simpa only [hkU, ↓reduceIte] using hupdP (m * k) hkU st_k.w
          · simpa only [hkU, ↓reduceIte] using ⟨w_ak, hw_ak⟩
        have hcon := @svrg_out_contract _ mSpaceE μ_ep _ _ _ _ _ hn hb_pos e hp hm_pos id
          hμ_ep U updP getLR _ _ _ _ hF hf_conv hd_comp hd_full hF_gdiff hComp_psd hF_pd
          _ hmin _ _ _ _ _ _ hγ_i_pos hγ_i_le hqrF hqrC hτ_pos hdissim st_k _ happrox_k
          (fun j hj1 hjm ↦ hU k j (Nat.lt_of_succ_le hk) hj1 hjm) hLR hη_k hη_pos h2ηL
        dsimp only at hcon
        rw [hμ_ep.integral_comp (fun s_ep ↦
          F (sketchySVRGOneEpochOptionII U updP getLR g m k g_full e st_k s_ep).w),
          smul_eq_mul] at hcon
        have hcEp : (Fintype.card (EpochSample n m) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := EpochSample n m))
        have hrew : (Fintype.card (EpochSample n m) : ℝ)⁻¹ * ∑ ep_s : EpochSample n m,
            (F (sketchySVRGOneEpochOptionII U updP getLR g m k g_full e st_k ep_s).w - F wStar) =
            (Fintype.card (EpochSample n m) : ℝ)⁻¹ * ∑ s_ep : EpochSample n m,
              F (sketchySVRGOneEpochOptionII U updP getLR g m k g_full e st_k s_ep).w -
                F wStar := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_sub, ← mul_assoc, inv_mul_cancel₀ hcEp, one_mul]
        have hdiff_nn : 0 ≤ F st_k.w - F wStar := hmin (mem_univ _) |> sub_nonneg.mpr
        rw [hrew]
        exact hcon.trans (mul_le_mul_of_nonneg_right hcontr_le hdiff_nn)
      have hsplit : (Fintype.card (Fin (k + 1) → EpochSample n m) : ℝ)⁻¹ *
          ∑ traj' : Fin (k + 1) → EpochSample n m,
            (F (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ (k + 1) traj').w -
              F wStar) =
          (Fintype.card (Fin k → EpochSample n m) : ℝ)⁻¹ * ∑ traj : Fin k → EpochSample n m,
            ((Fintype.card (EpochSample n m) : ℝ)⁻¹ * ∑ ep_s : EpochSample n m,
              (F (sketchySVRGOneEpochOptionII U updP getLR g m k g_full e
                (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ k traj) ep_s).w -
                F wStar)) := by
        rw [(Fintype.sum_equiv ek (fun p ↦ F (sketchySVRGMultiEpochOptionII U updP getLR g m
          g_full e st₀ (k + 1) (ek p)).w - F wStar) _ (fun _ ↦ rfl)).symm,
          Fintype.sum_prod_type, Finset.sum_comm, hcard_eq, _root_.mul_inv_rev,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun traj _ ↦ ?_
        rw [mul_comm (Fintype.card (EpochSample n m) : ℝ)⁻¹, mul_assoc]
        refine congrArg (fun z ↦ (Fintype.card (Fin k → EpochSample n m) : ℝ)⁻¹ *
          ((Fintype.card (EpochSample n m) : ℝ)⁻¹ * z))
          (Finset.sum_congr rfl fun ep_s _ ↦ ?_)
        simp only [ek, Fin.snocEquiv_apply, sketchySVRGMultiEpochOptionII_snoc]
      rw [hsplit]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun traj (_ : traj ∈ Finset.univ) ↦ hone traj)
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (Fin k → EpochSample n m))))).trans ?_
      rw [← Finset.mul_sum, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih' (by norm_num)).trans_eq (by ring)
  have h_main : ∫ ωs, F (w_out ωs) ∂μ_S - F wStar ≤ (9 / 10 : ℝ) ^ S * (F w₀ - F wStar) := by
    have : IsProbabilityMeasure μ := hep.isProbabilityMeasure
    have hpi_S := isUniformFintype_pi_glob (ι := Fin S) hep
    have hcS : (Fintype.card (Fin S → EpochSample n m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin S → EpochSample n m))
    have heq : ∫ ωs, F (w_out ωs) ∂μ_S - F wStar =
        (Fintype.card (Fin S → EpochSample n m) : ℝ)⁻¹ * ∑ traj : Fin S → EpochSample n m,
          (F (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ S traj).w - F wStar) := by
      rw [hpi_S.integral_comp (fun traj ↦
        F (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e st₀ S traj).w), smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hcS, one_mul]
    exact heq ▸ havg_bound S le_rfl
  refine ⟨h_main, fun hS_ge ↦ h_main.trans ?_, hη_eq.symm⟩
  have hw0_ge : 0 ≤ F w₀ - F wStar := sub_nonneg.mpr (hmin (mem_univ _))
  rcases eq_or_lt_of_le hw0_ge with h0 | hw0_pos
  · rw [← h0, mul_zero]; exact hε.le
  · rcases le_or_gt (F w₀ - F wStar) ε with hw0_le | hw0_gt
    · exact (mul_le_of_le_one_left hw0_ge (pow_le_one₀ (by norm_num) (by norm_num))).trans hw0_le
    · have hS_r : 10 * Real.log ((F w₀ - F wStar) / ε) ≤ (S : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hS_ge)
      have h910 : (9 / 10 : ℝ) ^ S ≤ Real.exp (-(S : ℝ) / 10) :=
        calc (9 / 10 : ℝ) ^ S ≤ (Real.exp (-1 / 10 : ℝ)) ^ S :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]) S
          _ = Real.exp (-(S : ℝ) / 10) := by rw [← Real.exp_nat_mul]; ring_nf
      have hexp_le : Real.exp (-(S : ℝ) / 10) ≤ ε / (F w₀ - F wStar) := by
        have h1 : -(S : ℝ) / 10 ≤ Real.log (ε / (F w₀ - F wStar)) := by
          rw [Real.log_div hε.ne' hw0_pos.ne', Real.log_div hw0_pos.ne' hε.ne'] at *; linarith
        exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hε hw0_pos))
      exact (mul_le_mul_of_nonneg_right (h910.trans hexp_le) hw0_pos.le).trans_eq
        (div_mul_cancel₀ ε hw0_pos.ne')

/-- **Global linear convergence of SketchySVRG Option II (`thm:conv_SketchySVRG`)**:
with `η = 1 / (8 * L_P)`, `m = ⌈(19 / (1 - ζ)) * q̄⌉`, and
`S = ⌈10 * log((F w₀ - F wStar) / ε)⌉`, `E[F(w_out) - F(wStar)] ≤ ε` using
`S * (n + b_g * m) ≤ S * (n + b_g * ((19 / (1 - ζ)) * q̄ + 1))` component gradient queries. -/
theorem conv_sketchySVRG {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g m S p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {ep : Ω → EpochSample n m} (hep : IsUniformFintype ep μ)
    (U : Set ℕ) (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (hF_gdiff : ∀ u, ∀ i, DifferentiableAt ℝ (gradient (F_comp i)) u)
    (hComp_psd : ∀ u, ∀ i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef)
    (hF_pd : ∀ u, (Optimization.hessianMatrix F u).PosDef)
    {wStar : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn F Set.univ wStar)
    {γ_l γ_u γ_max τ_star ζ : ℝ} {γ_u_i : Fin n → ℝ}
    (hγ_i_pos : ∀ i, 0 < γ_u_i i) (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hqrF : IsQuadRegular F Set.univ γ_l γ_u)
    (hqrC : ∀ i, IsUpperQuadRegular (F_comp i) Set.univ (γ_u_i i))
    (hτ_pos : 0 < τ_star) (hdissim : hessianDissim F_comp Set.univ ≤ τ_star)
    (w₀ : EuclideanSpace ℝ (Fin p)) (P₀ : Matrix (Fin p) (Fin p) ℝ) {η ε : ℝ} (hε : 0 < ε)
    (hP₀ : ∃ w_a, IsSpectralApprox ζ P₀ (Optimization.hessianMatrix F w_a))
    (hupdP : ∀ j ∈ U, ∀ w, ∃ w_a, IsSpectralApprox ζ (updP j w) (Optimization.hessianMatrix F w_a))
    (hU : ∀ s k : ℕ, s < S → 0 < k → k < m → m * s + k ∉ U)
    (hLR : ∀ j P', getLR j P' = η)
    (hη_eq : η = 1 / (8 * precondSmoothConst n b_g γ_u γ_max τ_star ζ))
    (hm_eq : m = Nat.ceil ((19 / (1 - ζ)) *
      weightedQuadRegRatio n b_g γ_l γ_u γ_max τ_star ζ))
    (hS_eq : S = Nat.ceil (10 * Real.log ((F w₀ - F wStar) / ε))) :
    let qBar := weightedQuadRegRatio n b_g γ_l γ_u γ_max τ_star ζ
    let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
    let w_out := fun ωs : Fin S → Ω ↦
      (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e
        { w := w₀, precond := P₀, η := η } S (fun s ↦ ep (ωs s))).w
    ∫ ωs, F (w_out ωs) ∂μ_S - F wStar ≤ ε ∧
      sketchySVRGGradQueries n b_g m S = (S : ℝ) * ((n : ℝ) + (b_g : ℝ) * (m : ℝ)) ∧
      sketchySVRGGradQueries n b_g m S ≤
        (S : ℝ) * ((n : ℝ) + (b_g : ℝ) * ((19 / (1 - ζ)) * qBar + 1)) := by
  intro qBar μ_S w_out
  obtain ⟨_, hconv, _⟩ := conv_sketchySVRG_of_ge hn hb_pos e hp hep U updP getLR hF hf_conv
    hd_comp hd_full hF_gdiff hComp_psd hF_pd hmin hγ_i_pos hγ_i_le hqrF hqrC hτ_pos hdissim
    w₀ P₀ hε hP₀ hupdP hU hLR hη_eq hm_eq.ge
  obtain ⟨_, hwa0⟩ := hP₀
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  have hγ_u_pos : 0 < γ_u := gamma_u_pos_of_posDef hp hF_pd hqrF
  have hγ_max_pos : 0 < γ_max := (hγ_i_pos ⟨0, by omega⟩).trans_le (hγ_i_le ⟨0, by omega⟩)
  have hL_pos : 0 < precondSmoothConst n b_g γ_u γ_max τ_star ζ :=
    precondSmoothConst_pos hn hb_pos hb_le hγ_u_pos hγ_max_pos hτ_pos hwa0.one_add_pos
  have hq_nn : 0 ≤ (19 / (1 - ζ)) * qBar :=
    mul_nonneg (div_nonneg (by norm_num) hwa0.one_sub_pos.le) (div_nonneg hL_pos.le hqrF.1.1.le)
  have hm_lt : (m : ℝ) ≤ (19 / (1 - ζ)) * qBar + 1 := by
    rw [hm_eq]; exact (Nat.ceil_lt_add_one hq_nn).le
  refine ⟨hconv hS_eq.ge, sketchySVRGGradQueries_def n b_g m S, ?_⟩
  rw [sketchySVRGGradQueries_def]; gcongr

private lemma ridge_comp_eq_quadraticObj {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (ν : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2 =
      quadraticObj (vecMulVec (A i) (A i) + ν • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(y i) • WithLp.toLp 2 (A i)) ((1 / 2 : ℝ) * y i ^ 2) w := by
  have h1 : quadNormSq (vecMulVec (A i) (A i)) w = ((A *ᵥ w.ofLp) i) ^ 2 := by
    rw [quadNormSq_eq_dotProduct]
    have hmul : vecMulVec (A i) (A i) *ᵥ w.ofLp = (A i ⬝ᵥ w.ofLp) • A i := by
      ext j
      simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm w.ofLp (A i), ← sq]; rfl
  have h2 : ⟪-(y i) • WithLp.toLp 2 (A i), w⟫_ℝ = -(y i * (A *ᵥ w.ofLp) i) := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp [mulVec, dotProduct, mul_comm]
  rw [quadraticObj_def, ← quadNormSq_def, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_one, h1, h2]; ring

private lemma ridge_full_eq_quadraticObj {n p : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (ν : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2) =
      quadraticObj ((n : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) ((2 * (n : ℝ))⁻¹ * (y ⬝ᵥ y)) w := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : quadNormSq (Aᵀ * A) w = ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 := by
    rw [quadNormSq_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, mulVec, sq]
  have h2 : ⟪-(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y), w⟫_ℝ =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, y i * (A *ᵥ w.ofLp) i := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_mulVec, vecMul_transpose, neg_mul]
    simp [dotProduct, mulVec, mul_comm]
  rw [quadraticObj_def, ← quadNormSq_def, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_smul_left, quadNormSq_one, h1, h2]
  simp only [sub_sq, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, dotProduct]
  have h2sum : ∑ i : Fin n, 2 * (A *ᵥ w.ofLp) i * y i =
      2 * ∑ i : Fin n, y i * (A *ᵥ w.ofLp) i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hysq : ∑ i : Fin n, y i * y i = ∑ i : Fin n, y i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm
  rw [h2sum, hysq]; field_simp [hn_ne]; ring

private lemma posDef_vecMulVec_add_smul_one {p : ℕ} (v : Fin p → ℝ) {ν : ℝ} (hν : 0 < ν) :
    (vecMulVec v v + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  have hpsd : (vecMulVec v v).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; simp [vecMulVec_apply, mul_comm]
    · have hmul : vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
        ext i
        simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm]
      exact mul_self_nonneg _
  rw [add_comm]
  exact ((PosDef.one (n := Fin p) (R := ℝ)).smul hν).add_posSemidef hpsd

private lemma ridge_precondSmoothConst_le {n b_g : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g)
    (hb_le : b_g ≤ n) {τ_star ζ : ℝ} (hτ_le : τ_star ≤ b_g ∨ b_g = n) (h1z : 0 ≤ 1 + ζ) :
    precondSmoothConst n b_g 1 1 τ_star ζ ≤ 2 * (1 + ζ) := by
  rw [precondSmoothConst_def, mul_one, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ h1z
  have hden_pos : (0 : ℝ) < (b_g : ℝ) * ((n : ℝ) - 1) := by
    have : (0 : ℝ) < (b_g : ℝ) := Nat.cast_pos.mpr hb_pos
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    positivity
  have hb_r : (1 : ℝ) ≤ b_g := Nat.one_le_cast.mpr hb_pos
  have hn_r : (b_g : ℝ) ≤ n := Nat.cast_le.mpr hb_le
  have ht1 : (n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one hden_pos]; nlinarith
  rcases hτ_le with hτ_b | rfl
  · have ht2 : τ_star * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
      have hsub_nn : 0 ≤ ((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1)) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hτ_b hsub_nn
      refine h1.trans ?_
      rw [mul_div_assoc', div_le_one hden_pos]; nlinarith
    linarith
  · simp only [sub_self, zero_div, mul_zero, add_zero]
    linarith [ht1]

private lemma ridgeLeverageCoherence_nonneg_glob {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ ridgeLeverageCoherence A ν := by
  rw [ridgeLeverageCoherence_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (effectiveDim_nonneg A hν))
    (maxRidgeLeverageScore_nonneg A hν)

private lemma ridge_hessianDissim_le {n p : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν) :
    hessianDissim (fun i w ↦ (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2)
      Set.univ ≤ 1 + ridgeLeverageCoherence A ν * effectiveDim A ν := by
  have hle1 : hessianDissim
      (fun i w ↦ (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2) Set.univ ≤
      1 + glmCoherence A (fun _ _ ↦ (1 : ℝ)) ν Set.univ * effectiveDim A ν :=
    hessianDissim_glm_le_one A Set.univ hn hν
      (φ := fun i t ↦ (1 / 2 : ℝ) * (t - y i) ^ 2) (φ' := fun i t ↦ t - y i)
      (φ'' := fun _ _ ↦ 1)
      (fun i t ↦ by
        simpa using ((hasDerivAt_id t).sub_const (y i)).pow 2 |>.const_mul (1 / 2 : ℝ))
      (fun i t ↦ (hasDerivAt_id t).sub_const (y i))
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hcoh : glmCoherence A (fun _ _ ↦ (1 : ℝ)) ν Set.univ = ridgeLeverageCoherence A ν := by
    simp only [glmCoherence_def, Real.sqrt_one, diagonal_one, Matrix.one_mul,
      Set.Nonempty.image_const Set.univ_nonempty, csSup_singleton]
  rwa [hcoh] at hle1

/-- **Fast global linear convergence for ridge regression (`Corollary [SketchySVRG: Fast ridge
regression]`, `theory.tex:633-644`)**: with batchsize
`b_g = min n ⌈1 + χ^ν(A) d_eff^ν(A)⌉`, inner loop `m = ⌈48 (1 + ζ) / (1 - ζ)⌉`, step size
`η = 1 / (8 L_P)`, and `S = ⌈10 log((F w₀ - F wStar) / ε)⌉` outer epochs, SketchySVRG achieves
`E[F(w_out) - F(wStar)] ≤ ε` using at most
`S * (n + b_g * (48 * (1 + ζ) / (1 - ζ) + 1))` component gradient queries. -/
theorem conv_sketchySVRG_quadratic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g m S p : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (A : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {ν : ℝ} (hν : 0 < ν)
    (hb_eq : b_g = min n (Nat.ceil (1 + ridgeLeverageCoherence A ν * effectiveDim A ν)))
    (e : Fin b_g ↪ Fin n) {ep : Ω → EpochSample n m} (hep : IsUniformFintype ep μ)
    (U : Set ℕ) (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hg : ∀ i x, g i x = gradient (fun w ↦ (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 +
      (ν / 2) * ‖w‖ ^ 2) x)
    (hg_full : ∀ x, g_full x = gradient (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2)) x)
    {wStar : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2)) Set.univ wStar)
    (w₀ : EuclideanSpace ℝ (Fin p)) (P₀ : Matrix (Fin p) (Fin p) ℝ) {ζ η ε : ℝ} (hε : 0 < ε)
    (hP₀ : ∃ w_a, IsSpectralApprox ζ P₀ (Optimization.hessianMatrix
      (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2)) w_a))
    (hupdP : ∀ j ∈ U, ∀ w, ∃ w_a, IsSpectralApprox ζ (updP j w) (Optimization.hessianMatrix
      (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2)) w_a))
    (hU : ∀ s k : ℕ, s < S → 0 < k → k < m → m * s + k ∉ U)
    (hLR : ∀ j P', getLR j P' = η)
    (hη_eq : η = 1 / (8 * precondSmoothConst n b_g 1 1
      (1 + ridgeLeverageCoherence A ν * effectiveDim A ν) ζ))
    (hm_eq : m = Nat.ceil (48 * (1 + ζ) / (1 - ζ)))
    (hS_eq : S = Nat.ceil (10 * Real.log (((n : ℝ)⁻¹ * ∑ i : Fin n,
      ((1 / 2 : ℝ) * ((A *ᵥ w₀.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w₀‖ ^ 2) -
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((1 / 2 : ℝ) * ((A *ᵥ wStar.ofLp) i - y i) ^ 2 + (ν / 2) * ‖wStar‖ ^ 2)) / ε))) :
    let F : EuclideanSpace ℝ (Fin p) → ℝ := fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2)
    let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
    let w_out := fun ωs : Fin S → Ω ↦
      (sketchySVRGMultiEpochOptionII U updP getLR g m g_full e
        { w := w₀, precond := P₀, η := η } S (fun s ↦ ep (ωs s))).w
    ∫ ωs, F (w_out ωs) ∂μ_S - F wStar ≤ ε ∧
      sketchySVRGGradQueries n b_g m S = (S : ℝ) * ((n : ℝ) + (b_g : ℝ) * (m : ℝ)) ∧
      sketchySVRGGradQueries n b_g m S ≤
        (S : ℝ) * ((n : ℝ) + (b_g : ℝ) * (48 * (1 + ζ) / (1 - ζ) + 1)) := by
  intro F μ_S w_out
  let F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun i w ↦ (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2
  let τ_star : ℝ := 1 + ridgeLeverageCoherence A ν * effectiveDim A ν
  have hn_pos : 0 < n := by omega
  have hb_pos : 1 ≤ b_g := by
    rw [hb_eq]; refine le_min (by omega) ?_
    exact Nat.ceil_pos.mpr (by
      have h1 := ridgeLeverageCoherence_nonneg_glob A hν.le
      have h2 := effectiveDim_nonneg A hν.le
      linarith [mul_nonneg h1 h2])
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  let Q_comp : Fin n → Matrix (Fin p) (Fin p) ℝ :=
    fun i ↦ vecMulVec (A i) (A i) + ν • (1 : Matrix (Fin p) (Fin p) ℝ)
  let b_comp : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ -(y i) • WithLp.toLp 2 (A i)
  let c_comp : Fin n → ℝ := fun i ↦ (1 / 2 : ℝ) * y i ^ 2
  have hF_comp_eq (i : Fin n) : F_comp i = quadraticObj (Q_comp i) (b_comp i) (c_comp i) :=
    funext (ridge_comp_eq_quadraticObj A y ν i)
  have hQ_comp_pd (i : Fin n) : (Q_comp i).PosDef := posDef_vecMulVec_add_smul_one (A i) hν
  let Q_full : Matrix (Fin p) (Fin p) ℝ :=
    (n : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin p) (Fin p) ℝ)
  let b_full : EuclideanSpace ℝ (Fin p) := -(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)
  let c_full : ℝ := (2 * (n : ℝ))⁻¹ * (y ⬝ᵥ y)
  have hF_eq : F = quadraticObj Q_full b_full c_full :=
    funext (ridge_full_eq_quadraticObj hn_pos A y ν)
  have hQ_full_pd : Q_full.PosDef := by
    dsimp only [Q_full]
    have hpsd : ((n : ℝ)⁻¹ • (Aᵀ * A)).PosSemidef :=
      ((by simpa using Matrix.posSemidef_conjTranspose_mul_self A : (Aᵀ * A).PosSemidef).smul
        (inv_nonneg.2 (Nat.cast_nonneg n)))
    rw [add_comm]
    exact ((PosDef.one (n := Fin p) (R := ℝ)).smul hν).add_posSemidef hpsd
  have hqrF : IsQuadRegular F Set.univ 1 1 :=
    hF_eq ▸ (isQuadRegular_quadratic hQ_full_pd b_full c_full).1
  have hqrC (i : Fin n) : IsUpperQuadRegular (F_comp i) Set.univ 1 :=
    (hF_comp_eq i ▸ (isQuadRegular_quadratic (hQ_comp_pd i) (b_comp i) (c_comp i)).1).2
  have hf_conv (i : Fin n) : ConvexOn ℝ Set.univ (F_comp i) := by
    rw [hF_comp_eq i]; exact convexOn_quadraticObj (hQ_comp_pd i).posSemidef _ _
  have hd_comp (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
      HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x := by
    rw [hg i x]
    change HasFDerivAt (F_comp i) (innerSL ℝ (gradient (F_comp i) x)) x
    rw [hF_comp_eq i, gradient_quadraticObj (hQ_comp_pd i).isHermitian.isSymm]
    exact hasFDerivAt_quadraticObj (hQ_comp_pd i).isHermitian.isSymm (b_comp i) (c_comp i) x
  have hd_full (x : EuclideanSpace ℝ (Fin p)) :
      HasFDerivAt F (innerSL ℝ (g_full x)) x := by
    rw [hg_full x]
    change HasFDerivAt F (innerSL ℝ (gradient F x)) x
    rw [hF_eq, gradient_quadraticObj hQ_full_pd.isHermitian.isSymm]
    exact hasFDerivAt_quadraticObj hQ_full_pd.isHermitian.isSymm b_full c_full x
  have hF_gdiff (u : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
      DifferentiableAt ℝ (gradient (F_comp i)) u := by
    rw [hF_comp_eq i]
    have hfn : gradient (quadraticObj (Q_comp i) (b_comp i) (c_comp i)) =
        fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q_comp i) x + b_comp i :=
      funext fun x ↦ by simp [gradient_quadraticObj (hQ_comp_pd i).isHermitian.isSymm]
    rw [hfn]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Q_comp i)).differentiableAt.add_const _)
  have hComp_psd (u : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
      (Optimization.hessianMatrix (F_comp i) u).PosSemidef := by
    rw [hF_comp_eq i, hessianMatrix_quadraticObj (hQ_comp_pd i).isHermitian.isSymm]
    exact (hQ_comp_pd i).posSemidef
  have hF_pd (u : EuclideanSpace ℝ (Fin p)) :
      (Optimization.hessianMatrix F u).PosDef := by
    rw [hF_eq, hessianMatrix_quadraticObj hQ_full_pd.isHermitian.isSymm]
    exact hQ_full_pd
  have hdiss : hessianDissim F_comp Set.univ ≤ τ_star :=
    ridge_hessianDissim_le hn_pos A y hν
  have hτ_pos : 0 < τ_star := by
    have h1 := ridgeLeverageCoherence_nonneg_glob A hν.le
    have h2 := effectiveDim_nonneg A hν.le
    dsimp only [τ_star]; linarith [mul_nonneg h1 h2]
  have ⟨_, hwa0⟩ := hP₀
  have hτ_or : τ_star ≤ (b_g : ℝ) ∨ b_g = n := by
    rcases le_or_gt n (Nat.ceil τ_star) with hn_le | hn_lt
    · right; rw [hb_eq, min_eq_left hn_le]
    · left; rw [hb_eq, min_eq_right hn_lt.le]; exact Nat.le_ceil _
  have hL_le : precondSmoothConst n b_g 1 1 τ_star ζ ≤ 2 * (1 + ζ) :=
    ridge_precondSmoothConst_le hn hb_pos hb_le hτ_or hwa0.one_add_pos.le
  have hm_ge : Nat.ceil ((19 / (1 - ζ)) *
      weightedQuadRegRatio n b_g 1 1 1 τ_star ζ) ≤ m := by
    rw [hm_eq]
    refine Nat.ceil_mono ?_
    rw [weightedQuadRegRatio_def, div_one]
    have h1 : (19 / (1 - ζ)) * precondSmoothConst n b_g 1 1 τ_star ζ ≤
        (19 / (1 - ζ)) * (2 * (1 + ζ)) :=
      mul_le_mul_of_nonneg_left hL_le (div_nonneg (by norm_num) hwa0.one_sub_pos.le)
    refine h1.trans ?_
    rw [show (19 / (1 - ζ)) * (2 * (1 + ζ)) = 38 * (1 + ζ) / (1 - ζ) by ring,
      div_le_div_iff_of_pos_right hwa0.one_sub_pos]
    linarith [hwa0.one_add_pos]
  obtain ⟨_, hconv, _⟩ := conv_sketchySVRG_of_ge hn hb_pos e hp hep U updP getLR
    (fun _ ↦ rfl) hf_conv hd_comp hd_full hF_gdiff hComp_psd hF_pd hmin
    (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hqrF hqrC hτ_pos hdiss w₀ P₀ hε hP₀ hupdP
    hU hLR hη_eq hm_ge
  have hm_lt : (m : ℝ) ≤ 48 * (1 + ζ) / (1 - ζ) + 1 := by
    rw [hm_eq]
    exact (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hwa0.one_add_pos.le)
      hwa0.one_sub_pos.le)).le
  refine ⟨hconv hS_eq.ge, sketchySVRGGradQueries_def n b_g m S, ?_⟩
  rw [sketchySVRGGradQueries_def]; gcongr

end GlobalConvergence

end Papers.arxiv_2309_02014

end
