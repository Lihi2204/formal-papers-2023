module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothChainRule
public import Papers.arxiv_2308_08852.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proximal Mappings and Surrogate Generalized Jacobians for Hub Graphical Lasso

Closed-form proximal mappings, Fenchel conjugates, Moreau envelope gradients, surrogate generalized
Jacobians, self-adjoint positive-semidefiniteness bounds, strong semismoothness, and a `2 × 2`
unsymmetrized surrogate-Jacobian counterexample. All results use standard Lean axioms only.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852
open Filter Set Optimization TauCeti
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal Topology Gradient

private abbrev SqMat (p : ℕ) : Type := Matrix (Fin p) (Fin p) ℝ
private abbrev Euc (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)
private abbrev idMat (p : ℕ) : SqMat p →L[ℝ] SqMat p := ContinuousLinearMap.id ℝ (SqMat p)
private abbrev idEuc (p : ℕ) : Euc p →L[ℝ] Euc p := ContinuousLinearMap.id ℝ (Euc p)
variable {p : ℕ}

/-! ### Block-Wise Metric Projections -/
private lemma projLinfBall_coord {d : Type*} (L : ℝ) (x : EuclideanSpace ℝ d) (i : d) :
    projLinfBall L x i = max (-L) (min L (x i)) := rfl
private lemma mem_projLinfBallJacobian_iff {d : Type*} [Fintype d] {L : ℝ} {x : EuclideanSpace ℝ d}
    {T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} : T ∈ projLinfBallJacobian L x ↔ ∃ q : d → ℝ,
    (∀ i, q i ∈ if L < |x i| then ({0} : Set ℝ) else if |x i| = L then Icc 0 1 else {1}) ∧
      diagCLM q = T := Iff.rfl
private lemma projClosedBallJacobian_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ) (x : H) : projClosedBallJacobian L x = if ‖x‖ < L then {ContinuousLinearMap.id ℝ H}
    else if ‖x‖ = L then {ContinuousLinearMap.id ℝ H - (t / L ^ 2) • rankOneCLM x x |
      t ∈ Icc (0 : ℝ) 1}
    else {(L / ‖x‖) • (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x)} := rfl

/-- Block-column `ℓ_∞`-ball projection applying `Optimization.projLinfBall (w₁ j)` to block `j`. -/
def projBlockLinf (w₁ : Fin p → ℝ) (u : OffDiagBlockSpace p) : OffDiagBlockSpace p :=
  WithLp.toLp 2 (fun j ↦ projLinfBall (w₁ j) (u j))
/-- Block-column `ℓ₂` closed-ball projection applying `TauCeti.projClosedBall 0 (w₂ j)` on `j`. -/
def projBlockL2 (w₂ : Fin p → ℝ) (u : OffDiagBlockSpace p) : OffDiagBlockSpace p :=
  WithLp.toLp 2 (fun j ↦ projClosedBall (0 : EuclideanSpace ℝ (Fin p)) (w₂ j) (u j))
section
variable (w₁ w₂ : Fin p → ℝ) (u : OffDiagBlockSpace p) (j : Fin p)
theorem projBlockLinf_def :
    projBlockLinf w₁ u = WithLp.toLp 2 fun j ↦ projLinfBall (w₁ j) (u j) := by rfl
@[simp, grind =] theorem projBlockLinf_apply :
    projBlockLinf w₁ u j = projLinfBall (w₁ j) (u j) := by rfl
theorem projBlockL2_def : projBlockL2 w₂ u =
    WithLp.toLp 2 fun j ↦ projClosedBall (0 : EuclideanSpace ℝ (Fin p)) (w₂ j) (u j) := by rfl
@[simp, grind =] theorem projBlockL2_apply :
    projBlockL2 w₂ u j = projClosedBall (0 : EuclideanSpace ℝ (Fin p)) (w₂ j) (u j) := by rfl
theorem projBlockL2_apply_ite :
    projBlockL2 w₂ u j = if w₂ j < ‖u j‖ then (w₂ j / ‖u j‖) • u j else u j := by
  rw [projBlockL2_apply, projClosedBall_def, sub_zero, zero_add]
  by_cases hlt : w₂ j < ‖u j‖ <;> simp [hlt, not_le.mpr, not_lt.mp]
end
theorem projBlockLinf_coord_eq_sign_mul_min {w₁ : Fin p → ℝ} (u : OffDiagBlockSpace p) {j : Fin p}
    (hw₁ : 0 ≤ w₁ j) (i : Fin p) :
    projBlockLinf w₁ u j i = realSign (u j i) * min |u j i| (w₁ j) := by
  rw [projBlockLinf_apply, projLinfBall_coord, realSign_apply]; split_ifs with hp hn
  · rw [one_mul, abs_of_pos hp, min_comm]; exact max_eq_right (le_min (by linarith) (by linarith))
  · rw [neg_one_mul, abs_of_neg hn, min_eq_right (hn.le.trans hw₁)]
    rcases le_total (-u j i) (w₁ j) with h | h <;> [rw [min_eq_left h, neg_neg,
      max_eq_right (by linarith)]; rw [min_eq_right h, max_eq_left (by linarith)]]
  · simp [le_antisymm (not_lt.mp hp) (not_lt.mp hn), hw₁]

/-! ### Private Variational and Matrix-Column Helpers -/
private lemma matrix_inner_eq_diag_add_offDiagCol (A B : SqMat p) :
    ⟪A, B⟫_ℝ = (∑ j, A j j * B j j) + ∑ j, ⟪offDiagColCLM j A, offDiagColCLM j B⟫_ℝ := by
  rw [inner_matrix_apply, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [PiLp.inner_apply]
  have hs (i : Fin p) : A i j * B i j = (if i = j then A j j * B j j else 0) +
      offDiagColCLM j B i * offDiagColCLM j A i := by
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, mul_comm]
  simp [Finset.sum_congr rfl fun x _ ↦ hs x, Finset.sum_add_distrib, RCLike.inner_apply, mul_comm]
private def IsSublinearCont {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) :
    Prop := ConvexOn ℝ univ f ∧ Continuous f ∧ f 0 = 0 ∧ ∀ {c : ℝ}, 0 ≤ c → ∀ x, f (c • x) = c * f x
private lemma isSublinearCont_of_subadd {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hc : Continuous f) (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ {c : ℝ}, 0 ≤ c → ∀ x, f (c • x) = c * f x) : IsSublinearCont f :=
  ⟨⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ (hadd _ _).trans_eq (by rw [hsmul ha, hsmul hb]; rfl)⟩,
    hc, by simpa using hsmul le_rfl (0 : E), hsmul⟩
private lemma IsSublinearCont.add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} (h₁ : IsSublinearCont f₁) (h₂ : IsSublinearCont f₂) :
    IsSublinearCont (fun x ↦ f₁ x + f₂ x) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, by simp [h₁.2.2.1, h₂.2.2.1],
    fun hc x ↦ by dsimp only; rw [h₁.2.2.2 hc, h₂.2.2.2 hc, mul_add]⟩
private lemma IsSublinearCont.comp_clm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : IsSublinearCont f)
    (L : F →L[ℝ] E) : IsSublinearCont (fun x ↦ f (L x)) :=
  ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simpa only [map_add, map_smul] using @hf.1.2 (L x) trivial (L y) trivial a b ha hb hab⟩,
    hf.2.1.comp L.continuous, by simp [hf.2.2.1],
    fun hc x ↦ by dsimp only; rw [map_smul, hf.2.2.2 hc]⟩
private lemma convex_epigraph_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
  have hcv := @hf.2 x₁ trivial x₂ trivial a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.fst_add, Prod.smul_snd,
    Prod.snd_add, smul_eq_mul] at hx₁ hx₂ hcv ⊢; nlinarith
private lemma strong_min_of_sub_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {y p₀ : H}
    (hp : y - p₀ ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) p₀) (z : H) :
    ((1 / 2) * ‖p₀ - y‖ ^ 2 + f p₀) + (1 / 2) * ‖z - p₀‖ ^ 2 ≤ (1 / 2) * ‖z - y‖ ^ 2 + f z := by
  have hsub := (mem_subdifferential_coe_iff (innerₗ H) f).mp hp z
  have hnorm := norm_sub_sq_real (z - p₀) (y - p₀)
  rw [show (z - p₀) - (y - p₀) = z - y by abel, norm_sub_rev y p₀] at hnorm
  rw [innerₗ_apply_apply] at hsub; linarith
private lemma proximalMap_one_eq_of_sub_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : IsSublinearCont f) {y p₀ : H}
    (hp : y - p₀ ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) p₀) :
    proximalMap (fun z ↦ (f z : EReal)) 1 y = p₀ :=
  (((eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_coe f)
    (convex_epigraph_of_convexOn hf.1) (continuous_coe_real_ereal.comp hf.2.1).lowerSemicontinuous
    zero_lt_one).mpr ((mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_coe f)
      (convex_epigraph_of_convexOn hf.1) zero_lt_one).mpr (by simpa using hp)))).symm
private lemma proximalMap_coe_toNNReal {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) {σ : ℝ}
    (hσ : 0 < σ) (w : H) : proximalMap (fun z ↦ (f z : EReal)) (Real.toNNReal σ) w =
    proximalMap (fun z ↦ ((σ * f z : ℝ) : EReal)) 1 w := by
  rw [proximalMap_def, proximalMap_def]; refine congrArg (fun S : Set H ↦ @dite H S.Nonempty
    (Classical.propDecidable _) (fun hS ↦ hS.some) (fun _ ↦ w)) (Set.ext fun y ↦ ?_)
  simp only [mem_moreauYosidaResolvent_iff, coe_edist_sq_div_eq_coe_dist_sq_div
    (Real.toNNReal_pos.mpr hσ), coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, Real.coe_toNNReal
    σ hσ.le, NNReal.coe_one, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid (u : H) : σ * (f u + dist w u ^ 2 / (2 * σ)) = σ * f u + dist w u ^ 2 / 2 := by
    field_simp [hσ.ne']
  exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ⟨fun h ↦ by
    linarith [mul_le_mul_of_nonneg_left h hσ.le, hid y, hid z],
    fun h ↦ le_of_mul_le_mul_left (by linarith [hid y, hid z]) hσ⟩
private lemma fenchelConjugate_homog {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hf : IsSublinearCont f) (y : H) :
    ((∀ z, ⟪z, y⟫_ℝ ≤ f z) → fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y = 0) ∧
    ((¬ ∀ z, ⟪z, y⟫_ℝ ≤ f z) → fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y = ⊤) := by
  refine ⟨fun hle ↦ le_antisymm (fenchelConjugate_le _ fun z ↦ ?_) ?_, fun hnot ↦ ?_⟩
  · rw [innerₗ_apply_apply, ← EReal.coe_sub]; exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (hle z))
  · rw [fenchelConjugate_apply]; exact le_iSup_of_le 0 (by simp [hf.2.2.1])
  · push Not at hnot; obtain ⟨z₀, hz₀⟩ := hnot; have hδ : 0 < ⟪z₀, y⟫_ℝ - f z₀ := sub_pos.mpr hz₀
    rw [fenchelConjugate_apply, show (⨆ z : H, (innerₗ H z y : EReal) - (f z : EReal)) =
      ⨆ z : H, ((⟪z, y⟫_ℝ - f z : ℝ) : EReal) by simp only [innerₗ_apply_apply, ← EReal.coe_sub],
      EReal.eq_top_iff_forall_lt]; intro M
    refine lt_of_lt_of_le ?_ (le_iSup (fun z : H ↦ ((⟪z, y⟫_ℝ - f z : ℝ) : EReal))
      ((max 0 (M + 1) / (⟪z₀, y⟫_ℝ - f z₀)) • z₀))
    rw [EReal.coe_lt_coe_iff, real_inner_smul_left, hf.2.2.2 (div_nonneg (le_max_left _ _) hδ.le),
      ← mul_sub, div_mul_cancel₀ _ hδ.ne']; linarith [le_max_right 0 (M + 1)]
private lemma conjugate_moreau_identities {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g : H → EReal} (hf : IsSublinearCont f)
    (hg : g = fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) {σ : ℝ} (hσ : 0 < σ) :
    (∀ w : H, proximalMap (fun γ ↦ ((σ⁻¹ : ℝ) : EReal) * g γ) 1 w =
      w - σ⁻¹ • proximalMap (fun z ↦ (f z : EReal)) (Real.toNNReal σ) (σ • w)) ∧
    ∀ (A : E →L[ℝ] H) (Astar : H →L[ℝ] E), (∀ (u : H) (v : E), ⟪Astar u, v⟫_ℝ = ⟪u, A v⟫_ℝ) →
      ∀ (zBar : H) (y : E), HasGradientAt (fun y' : E ↦ σ * moreauEnvelope
        (fun γ ↦ ((σ⁻¹ : ℝ) : EReal) * g γ) 1 (A y' + σ⁻¹ • zBar))
        (Astar (proximalMap (fun z ↦ (f z : EReal)) (Real.toNNReal σ) (A (σ • y) + zBar))) y := by
  subst hg; have hφ := isProper_coe f; have hconv := convex_epigraph_of_convexOn hf.1
  have hlsc := (continuous_coe_real_ereal.comp hf.2.1).lowerSemicontinuous
  set g := fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))
  have hg_prop : IsProper g := isProper_fenchelConjugate_innerₗ hφ hconv hlsc
  have hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2} := convex_epigraph_fenchelConjugate _ _
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_fenchelConjugate_innerₗ _
  have hg0top (y : H) : g y = 0 ∨ g y = ⊤ := by
    by_cases h : ∀ z, ⟪z, y⟫_ℝ ≤ f z <;> [exact Or.inl ((fenchelConjugate_homog hf y).1 h);
      exact Or.inr ((fenchelConjugate_homog hf y).2 h)]
  have hmul : (fun γ ↦ ((σ⁻¹ : ℝ) : EReal) * g γ) = g := funext fun γ ↦ by
    rcases hg0top γ with h | h <;> simp [h, EReal.coe_mul_top_of_pos (inv_pos.mpr hσ)]
  set τ : ℝ≥0 := Real.toNNReal σ; have hτ : 0 < τ := Real.toNNReal_pos.mpr hσ
  have hτ_coe : (τ : ℝ) = σ := Real.coe_toNNReal σ hσ.le
  have hsub0 {u p : H} (hp : g p ≠ ⊤) :
      u ∈ subdifferential (innerₗ H) g p ↔ ∀ z, g z ≠ ⊤ → ⟪z - p, u⟫_ℝ ≤ 0 := by
    rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg_prop.ne_bot hp]
    refine forall₂_congr fun z hz ↦ ?_
    rw [(hg0top p).resolve_right hp, (hg0top z).resolve_right hz]
    simp [innerₗ_apply_apply, inner_sub_left]
  have hp_eq (w : H) : proximalMap g 1 w = proximalMap g τ⁻¹ w := by
    have hp_top := apply_proximalMap_ne_top hg_prop hg_conv hg_lsc (inv_pos.mpr hτ) w
    have hp_sub :=
      smul_sub_proximalMap_mem_subdifferential hg_prop hg_conv hg_lsc (inv_pos.mpr hτ) w
    rw [NNReal.coe_inv, inv_inv, hτ_coe, hsub0 hp_top] at hp_sub
    refine ((eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc zero_lt_one).mpr
      ((mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv zero_lt_one).mpr ?_)).symm
    rw [NNReal.coe_one, inv_one, one_smul, hsub0 hp_top]; intro z hz
    have h := hp_sub z hz; rw [real_inner_smul_right] at h; nlinarith
  have hprox (w : H) : proximalMap (fun γ ↦ ((σ⁻¹ : ℝ) : EReal) * g γ) 1 w =
      w - σ⁻¹ • proximalMap (fun z ↦ (f z : EReal)) τ (σ • w) := by
    rw [hmul, hp_eq w]; conv_lhs => rw [show w = (τ : ℝ)⁻¹ • (σ • w) by
      rw [hτ_coe, inv_smul_smul₀ hσ.ne']]
    rw [proximalMap_fenchelConjugate_inv_smul hφ hconv hlsc hτ (σ • w), hτ_coe, smul_sub,
      inv_smul_smul₀ hσ.ne']
  refine ⟨hprox, fun A Astar hAdj zBar y ↦ ?_⟩; rw [hmul, hasGradientAt_iff_hasFDerivAt]
  set w₀ := A y + σ⁻¹ • zBar; refine (((hasGradientAt_moreauEnvelope hg_prop hg_conv hg_lsc
    zero_lt_one w₀).hasFDerivAt.const_mul σ).comp y
      (A.hasFDerivAt.add_const (σ⁻¹ • zBar))).congr_fderiv ?_
  have hg_eq : σ • ((1 : ℝ≥0) : ℝ)⁻¹ • (w₀ - proximalMap g 1 w₀) =
      proximalMap (fun z ↦ (f z : EReal)) τ (A (σ • y) + zBar) := by
    have hpw := hprox w₀; rw [hmul] at hpw; rw [NNReal.coe_one, inv_one, one_smul, hpw,
      sub_sub_cancel, smul_inv_smul₀ hσ.ne',
      show σ • w₀ = A (σ • y) + zBar by simp [w₀, smul_add, map_smul, smul_inv_smul₀ hσ.ne']]
  ext v; rw [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    ← real_inner_smul_left, hg_eq, hAdj]

/-! ### Off-Diagonal `ℓ₁` Proximal Operator `proxPsi` and Graphical Lasso `proxGlPenalty` -/
private def symPartCLM (p : ℕ) : SqMat p →L[ℝ] SymMatrix p := (1 / 2 : ℝ) • symSumCLM p
private def symInclCLM (p : ℕ) : SymMatrix p →L[ℝ] SqMat p :=
  (selfAdjoint.submodule ℝ (SqMat p)).subtypeL
private lemma symPartCLM_apply (X : SqMat p) : symPartCLM p X = symPart X := by
  ext i j; simp [symPartCLM, coe_symPart]
private lemma inner_symPart_right (A : SqMat p) (H : SymMatrix p) :
    ⟪symPart A, H⟫_ℝ = ⟪A, (H : SqMat p)⟫_ℝ := by
  rw [← symPartCLM_apply, symPartCLM, smul_apply, real_inner_smul_left, inner_symSumCLM_eq,
    symSumAdjCLM_apply, real_inner_smul_right]; ring

/-- Closed-form proximal mapping of the off-diagonal column-wise `ℓ₁` penalty `psiPenalty w₁`. -/
def proxPsi (w₁ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Y - offDiagStackAdjCLM p (projBlockLinf w₁ (offDiagStackCLM p Y))
theorem proxPsi_def (w₁ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    proxPsi w₁ Y = Y - offDiagStackAdjCLM p (projBlockLinf w₁ (offDiagStackCLM p Y)) := by rfl
@[simp, grind =] theorem proxPsi_apply (w₁ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    proxPsi w₁ Y i j = Y i j - if i = j then 0 else projBlockLinf w₁ (offDiagStackCLM p Y) j i := by
  rw [proxPsi_def, Matrix.sub_apply, offDiagStackAdjCLM_apply]
private lemma isSublinearCont_psiPenalty {w₁ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j) :
    IsSublinearCont (psiPenalty w₁) := by
  refine isSublinearCont_of_subadd (by rw [funext (psiPenalty_def w₁)]; fun_prop)
    (fun X Y ↦ ?_) fun {c} hc V ↦ ?_
  · simp only [psiPenalty_def, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
      rw [map_add, PiLp.add_apply]; exact abs_add_le _ _) (hw₁ j)
  · simp only [psiPenalty_def, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      ← Finset.mul_sum, mul_left_comm]
private lemma isSublinearCont_phiPenalty {w₂ : Fin p → ℝ} (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) :
    IsSublinearCont (phiPenalty w₂) := by
  refine isSublinearCont_of_subadd (by rw [funext (phiPenalty_def w₂)]; fun_prop)
    (fun X Y ↦ ?_) fun {c} hc V ↦ ?_
  · simp only [phiPenalty_def, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by rw [map_add]; exact norm_add_le _ _) (hw₂ j)
  · simp only [phiPenalty_def, map_smul, norm_smul, Real.norm_of_nonneg hc, Finset.mul_sum,
      mul_left_comm]
private lemma mem_subdifferential_psiPenalty_iff {w₁ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (X G : SqMat p) : G ∈ subdifferential (innerₗ (SqMat p)) (fun V ↦ (psiPenalty w₁ V : EReal)) X ↔
    (∀ j, G j j = 0) ∧ ∀ i j, i ≠ j → |G i j| ≤ w₁ j ∧ X i j * G i j = w₁ j * |X i j| := by
  let wt (i j : Fin p) : ℝ := if i = j then 0 else w₁ j
  have hwt (i j : Fin p) : 0 ≤ wt i j := by dsimp [wt]; split_ifs <;> [exact le_rfl; exact hw₁ j]
  have hpen (A : SqMat p) : psiPenalty w₁ A = ∑ i, ∑ j, wt i j * |A i j| := by
    rw [psiPenalty_def]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hij : i = j <;> simp [wt, hij]
  have hmul_le {a g w : ℝ} (hg : |g| ≤ w) : a * g ≤ w * |a| := (le_abs_self _).trans
    (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  have hscalar {x g w : ℝ} (hw : 0 ≤ w) :
      (∀ t : ℝ, w * |x| + (t - x) * g ≤ w * |t|) ↔ |g| ≤ w ∧ x * g = w * |x| := by
    refine ⟨fun h1 ↦ ?_, fun ⟨hg, hx⟩ t ↦ by linarith [hmul_le (a := t) hg]⟩
    have hb (s : ℝ) (hs : |s| = 1) : s * g ≤ w := by
      have h := (h1 (x + s)).trans (mul_le_mul_of_nonneg_left (abs_add_le x s) hw)
      rw [add_sub_cancel_left, mul_add, hs, mul_one] at h; linarith
    have habs : |g| ≤ w :=
      abs_le.mpr ⟨by linarith [hb (-1) (by norm_num)], by linarith [hb 1 abs_one]⟩
    have h0 := h1 0; simp only [zero_sub, neg_mul, abs_zero, mul_zero] at h0
    exact ⟨habs, le_antisymm (hmul_le habs) (by linarith)⟩
  refine (mem_subdifferential_coe_iff (innerₗ (SqMat p)) (psiPenalty w₁)).trans
    ⟨fun hall ↦ ?_, fun ⟨hd, ho⟩ V ↦ ?_⟩
  · have hentry (i j : Fin p) : |G i j| ≤ wt i j ∧ X i j * G i j = wt i j * |X i j| :=
      (hscalar (hwt i j)).mp fun t ↦ by
        let V : SqMat p := Matrix.of fun r c ↦ if r = i ∧ c = j then t else X r c
        have hV := hall V; rw [innerₗ_apply_apply, hpen X, hpen V, inner_matrix_apply] at hV
        have hdiff : 0 ≤ ∑ r, ∑ c,
            (wt r c * |V r c| - (wt r c * |X r c| + (V - X) r c * G r c)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith
        rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [V, hr])
          (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_single j
          (fun c _ hc ↦ by simp [V, hc]) (fun h ↦ absurd (Finset.mem_univ j) h)] at hdiff
        simp only [V, Matrix.of_apply, and_self, ↓reduceIte, Matrix.sub_apply] at hdiff; linarith
    exact ⟨fun j ↦ abs_nonpos_iff.mp (by simpa [wt] using (hentry j j).1),
      fun i j hij ↦ by simpa [wt, hij] using hentry i j⟩
  · rw [innerₗ_apply_apply, hpen X, hpen V, inner_matrix_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ (hscalar (hwt i j)).mpr ?_ (V i j)
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [wt, *]
private lemma sub_proxPsi_mem_subdifferential {w₁ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (Y : SqMat p) : Y - proxPsi w₁ Y ∈
    subdifferential (innerₗ (SqMat p)) (fun V ↦ (psiPenalty w₁ V : EReal)) (proxPsi w₁ Y) := by
  refine (mem_subdifferential_psiPenalty_iff hw₁ _ _).mpr ⟨fun j ↦ by simp, fun i j hij ↦ ?_⟩
  rw [show (Y - proxPsi w₁ Y) i j = max (-w₁ j) (min (w₁ j) (Y i j)) by
      simp [hij, projLinfBall_coord],
    show proxPsi w₁ Y i j = Y i j - max (-w₁ j) (min (w₁ j) (Y i j)) by
      simp [hij, projLinfBall_coord]]
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [hw₁ j]) (min_le_left _ _)⟩, ?_⟩
  rcases lt_trichotomy (Y i j) (-w₁ j) with hlt | heq | hgt
  · rw [min_eq_right (by linarith [hw₁ j]), max_eq_left hlt.le, abs_of_neg (by linarith)]; ring
  · rw [heq]; simp [min_eq_right (by linarith [hw₁ j] : -w₁ j ≤ w₁ j)]
  · rcases le_or_gt (Y i j) (w₁ j) with hle | hgt2
    · rw [min_eq_right hle, max_eq_right hgt.le, sub_self, zero_mul, abs_zero, mul_zero]
    · rw [min_eq_left hgt2.le, max_eq_right (by linarith [hw₁ j]), abs_of_pos (by linarith)]; ring
theorem proximalMap_psiPenalty {w₁ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    proximalMap (fun V ↦ (psiPenalty w₁ V : EReal)) 1 Y = proxPsi w₁ Y :=
  proximalMap_one_eq_of_sub_mem (isSublinearCont_psiPenalty hw₁)
    (sub_proxPsi_mem_subdifferential hw₁ Y)
theorem isSymm_offDiagStackAdjCLM_projBlockLinf (lam₁ : ℝ) (Y : SymMatrix p) :
    (offDiagStackAdjCLM p (projBlockLinf (fun _ ↦ lam₁)
      (offDiagStackCLM p (Y : Matrix (Fin p) (Fin p) ℝ)))).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j <;> [rw [hij]; simp [hij, Ne.symm hij, projLinfBall_coord,
    selfAdjoint.coe_apply_comm Y j i]]
/-- Closed-form proximal mapping of `glPenalty lam₁` on `SymMatrix p`. -/
def proxGlPenalty (lam₁ : ℝ) (Y : SymMatrix p) : SymMatrix p :=
  Y - symOfIsSymm (isSymm_offDiagStackAdjCLM_projBlockLinf lam₁ Y)
theorem proxGlPenalty_def (lam₁ : ℝ) (Y : SymMatrix p) : proxGlPenalty lam₁ Y =
    Y - symOfIsSymm (isSymm_offDiagStackAdjCLM_projBlockLinf lam₁ Y) := by rfl
@[simp, grind =] theorem coe_proxGlPenalty (lam₁ : ℝ) (Y : SymMatrix p) :
    ((proxGlPenalty lam₁ Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      (Y : Matrix (Fin p) (Fin p) ℝ) - offDiagStackAdjCLM p (projBlockLinf (fun _ ↦ lam₁)
        (offDiagStackCLM p (Y : Matrix (Fin p) (Fin p) ℝ))) := by
  rw [proxGlPenalty_def, Submodule.coe_sub, coe_symOfIsSymm]
theorem coe_proxGlPenalty_eq_proxPsi (lam₁ : ℝ) (Y : SymMatrix p) :
    ((proxGlPenalty lam₁ Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      proxPsi (fun _ ↦ lam₁) (Y : Matrix (Fin p) (Fin p) ℝ) := by
  rw [coe_proxGlPenalty, proxPsi_def]
section
variable {lam₁ σ : ℝ}
private lemma isSublinearCont_glPenalty (hlam₁ : 0 ≤ lam₁) :
    IsSublinearCont (glPenalty (p := p) lam₁) := by
  have heq : glPenalty (p := p) lam₁ = fun Z ↦ psiPenalty (fun _ ↦ lam₁) (symInclCLM p Z) :=
    funext fun Z ↦ by rw [glPenalty_eq_sum_offDiagCol, psiPenalty_def]; rfl
  rw [heq]; exact (isSublinearCont_psiPenalty (fun _ ↦ hlam₁)).comp_clm (symInclCLM p)
private lemma sub_proxGlPenalty_mem_subdifferential (hlam₁ : 0 ≤ lam₁) (Y : SymMatrix p) :
    Y - proxGlPenalty lam₁ Y ∈ subdifferential (innerₗ (SymMatrix p))
      (fun Z ↦ (glPenalty lam₁ Z : EReal)) (proxGlPenalty lam₁ Y) := by
  refine (mem_subdifferential_coe_iff (innerₗ (SymMatrix p)) (glPenalty lam₁)).mpr fun Z ↦ ?_
  have h := (mem_subdifferential_coe_iff (innerₗ (SqMat p)) (psiPenalty (fun _ ↦ lam₁))).mp
    (sub_proxPsi_mem_subdifferential (fun _ ↦ hlam₁) (Y : SqMat p)) (Z : SqMat p)
  simpa only [innerₗ_apply_apply, ← coe_inner_symMatrix, Submodule.coe_sub,
    glPenalty_eq_sum_offDiagCol, psiPenalty_def, coe_proxGlPenalty_eq_proxPsi] using h
theorem isMinOn_proxGlPenalty (hlam₁ : 0 ≤ lam₁) (Y : SymMatrix p) :
    IsMinOn (fun Z : SymMatrix p ↦ (1 / 2) * ‖Z - Y‖ ^ 2 + glPenalty lam₁ Z) univ
      (proxGlPenalty lam₁ Y) := isMinOn_iff.mpr fun Z _ ↦ by
  linarith [strong_min_of_sub_mem_subdifferential (sub_proxGlPenalty_mem_subdifferential hlam₁ Y) Z,
    sq_nonneg ‖Z - proxGlPenalty lam₁ Y‖]
theorem eq_proxGlPenalty_of_le (hlam₁ : 0 ≤ lam₁) {Y Z : SymMatrix p}
    (hZ : (1 / 2) * ‖Z - Y‖ ^ 2 + glPenalty lam₁ Z ≤
      (1 / 2) * ‖proxGlPenalty lam₁ Y - Y‖ ^ 2 + glPenalty lam₁ (proxGlPenalty lam₁ Y)) :
    Z = proxGlPenalty lam₁ Y := by
  have h := strong_min_of_sub_mem_subdifferential (sub_proxGlPenalty_mem_subdifferential hlam₁ Y) Z
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
theorem proximalMap_glPenalty (hlam₁ : 0 ≤ lam₁) (Y : SymMatrix p) :
    proximalMap (fun Z : SymMatrix p ↦ (glPenalty lam₁ Z : EReal)) 1 Y = proxGlPenalty lam₁ Y :=
  proximalMap_one_eq_of_sub_mem (isSublinearCont_glPenalty hlam₁)
    (sub_proxGlPenalty_mem_subdifferential hlam₁ Y)
theorem proximalMap_glPenalty_toNNReal (hlam₁ : 0 ≤ lam₁) (hσ : 0 < σ) (Y : SymMatrix p) :
    proximalMap (fun Z : SymMatrix p ↦ (glPenalty lam₁ Z : EReal)) (Real.toNNReal σ) Y =
      proxGlPenalty (σ * lam₁) Y := by
  rw [proximalMap_coe_toNNReal (glPenalty lam₁) hσ Y, show (fun Z : SymMatrix p ↦ ((σ * glPenalty
    lam₁ Z : ℝ) : EReal)) = fun Z ↦ (glPenalty (σ * lam₁) Z : EReal) from funext
      fun Z ↦ congrArg Real.toEReal (by rw [glPenalty_def, glPenalty_def, mul_assoc]),
    proximalMap_glPenalty (mul_nonneg hσ.le hlam₁) Y]
theorem proximalMap_inv_mul_glConjugate (hlam₁ : 0 ≤ lam₁) (hσ : 0 < σ) (W : SymMatrix p) :
    proximalMap (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 W =
      W - σ⁻¹ • proxGlPenalty (σ * lam₁) (σ • W) := by
  have h := (conjugate_moreau_identities (E := SymMatrix p) (isSublinearCont_glPenalty hlam₁)
    (funext (glConjugate_def lam₁)) hσ).1 W; rwa [proximalMap_glPenalty_toNNReal hlam₁ hσ] at h
theorem hasGradientAt_moreauEnvelope_glConjugate (hlam₁ : 0 ≤ lam₁) (hσ : 0 < σ)
    (ZBar Y : SymMatrix p) : HasGradientAt (fun Y' : SymMatrix p ↦ σ * moreauEnvelope
      (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y' + σ⁻¹ • ZBar))
      (proxGlPenalty (σ * lam₁) (σ • Y + ZBar)) Y := by
  simpa only [ContinuousLinearMap.id_apply, proximalMap_glPenalty_toNNReal hlam₁ hσ] using
    (conjugate_moreau_identities (E := SymMatrix p) (isSublinearCont_glPenalty hlam₁)
      (funext (glConjugate_def lam₁)) hσ).2 (ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.id ℝ _) (fun _ _ ↦ rfl) ZBar Y
end

/-! ### Surrogate Generalized Jacobian of `proxGlPenalty` and Symmetry Discrepancy -/
private lemma apply_eq_zero_of_mem_projLinfBallJacobian {L : ℝ} {x v : Euc p} {j : Fin p}
    {T : Euc p →L[ℝ] Euc p} (hT : T ∈ projLinfBallJacobian L x) (hv : v j = 0) : T v j = 0 := by
  obtain ⟨q, _, rfl⟩ := mem_projLinfBallJacobian_iff.mp hT; simp [hv]
private lemma offDiag_op_col (Cc : Fin p → Euc p →L[ℝ] Euc p)
    (hC0 : ∀ (j : Fin p) (v : Euc p), v j = 0 → Cc j v j = 0) (M : SqMat p) (j : Fin p) :
    let W := idMat p - (offDiagStackAdjCLM p).comp ((piLpBlockDiagCLM Cc).comp (offDiagStackCLM p))
    W M j j = M j j ∧ offDiagColCLM j (W M) = (idEuc p - Cc j) (offDiagColCLM j M) := by
  refine ⟨by simp, ?_⟩; ext i
  change offDiagColCLM j _ i = offDiagColCLM j M i - Cc j (offDiagColCLM j M) i
  rw [offDiagColCLM_apply]; by_cases hij : i = j <;> [subst hij; skip] <;>
    [simp [hC0 i (offDiagColCLM i M) (by simp)]; simp [hij]]
private lemma symm_psd_of_diag_and_col {W : SqMat p →L[ℝ] SqMat p} (T : Fin p → Euc p →L[ℝ] Euc p)
    (hd : ∀ (M : SqMat p) (j : Fin p), W M j j = M j j)
    (hc : ∀ (M : SqMat p) (j : Fin p), offDiagColCLM j (W M) = T j (offDiagColCLM j M))
    (hT : ∀ (j : Fin p) (u v : Euc p), ⟪T j u, v⟫_ℝ = ⟪u, T j v⟫_ℝ ∧ 0 ≤ ⟪T j u, u⟫_ℝ ∧
      ⟪T j u, u⟫_ℝ ≤ ‖u‖ ^ 2) {H₁ H₂ H : SqMat p} :
    ⟪W H₁, H₂⟫_ℝ = ⟪H₁, W H₂⟫_ℝ ∧ 0 ≤ ⟪W H, H⟫_ℝ ∧ ⟪W H, H⟫_ℝ ≤ ‖H‖ ^ 2 :=
  ⟨by rw [matrix_inner_eq_diag_add_offDiagCol, matrix_inner_eq_diag_add_offDiagCol]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hd, hd])
        (Finset.sum_congr rfl fun j _ ↦ by rw [hc, hc, (hT j _ _).1]),
   by rw [matrix_inner_eq_diag_add_offDiagCol]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ by rw [hd]; exact mul_self_nonneg _)
        (Finset.sum_nonneg fun j _ ↦ by rw [hc]; exact (hT j _ 0).2.1),
   by rw [matrix_inner_eq_diag_add_offDiagCol, ← real_inner_self_eq_norm_sq,
        matrix_inner_eq_diag_add_offDiagCol]
      exact add_le_add (Finset.sum_le_sum fun j _ ↦ by rw [hd])
        (Finset.sum_le_sum fun j _ ↦ by rw [hc, real_inner_self_eq_norm_sq]; exact (hT j _ 0).2.2)⟩
/-- Unsymmetrized block-wise surrogate generalized Jacobian `I - P* S P` of `proxGlPenalty`. -/
def surrogateJacProxQ (lam₁ : ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ) :=
  {W | ∃ S ∈ blockDiagSet (fun _ : Fin p ↦ projLinfBallJacobian lam₁) (offDiagStackCLM p Y),
    ContinuousLinearMap.id ℝ _ - (offDiagStackAdjCLM p).comp (S.comp (offDiagStackCLM p)) = W}
/-- Symmetrized surrogate generalized Jacobian on `SymMatrix p` induced by `H ↦ symPart (W H)`. -/
def symSurrogateJacProxQ (lam₁ : ℝ) (Y : SymMatrix p) : Set (SymMatrix p →L[ℝ] SymMatrix p) :=
  {Ws | ∃ W ∈ surrogateJacProxQ lam₁ (Y : Matrix (Fin p) (Fin p) ℝ),
    ∀ H : SymMatrix p, Ws H = symPart (W (H : Matrix (Fin p) (Fin p) ℝ))}
theorem surrogateJacProxQ_def (lam₁ : ℝ) (Ym : Matrix (Fin p) (Fin p) ℝ) :
    surrogateJacProxQ lam₁ Ym = {W | ∃ S ∈ blockDiagSet (fun _ : Fin p ↦ projLinfBallJacobian lam₁)
      (offDiagStackCLM p Ym), ContinuousLinearMap.id ℝ _ -
      (offDiagStackAdjCLM p).comp (S.comp (offDiagStackCLM p)) = W} := by rfl
theorem symSurrogateJacProxQ_def (lam₁ : ℝ) (Y : SymMatrix p) : symSurrogateJacProxQ lam₁ Y =
    {Ws | ∃ W ∈ surrogateJacProxQ lam₁ (Y : Matrix (Fin p) (Fin p) ℝ),
      ∀ H : SymMatrix p, Ws H = symPart (W (H : Matrix (Fin p) (Fin p) ℝ))} := by rfl
section
variable {lam₁ : ℝ} {Ym : Matrix (Fin p) (Fin p) ℝ}
  {W : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ}
  {Y : SymMatrix p} {Ws : SymMatrix p →L[ℝ] SymMatrix p}
@[simp, grind =] theorem mem_surrogateJacProxQ_iff : W ∈ surrogateJacProxQ lam₁ Ym ↔
    ∃ S ∈ blockDiagSet (fun _ : Fin p ↦ projLinfBallJacobian lam₁) (offDiagStackCLM p Ym),
      ContinuousLinearMap.id ℝ _ -
        (offDiagStackAdjCLM p).comp (S.comp (offDiagStackCLM p)) = W := by rfl
@[simp, grind =] theorem mem_symSurrogateJacProxQ_iff : Ws ∈ symSurrogateJacProxQ lam₁ Y ↔
    ∃ W ∈ surrogateJacProxQ lam₁ (Y : Matrix (Fin p) (Fin p) ℝ),
      ∀ H : SymMatrix p, Ws H = symPart (W (H : Matrix (Fin p) (Fin p) ℝ)) := by rfl
theorem surrogateJacProxQ_symm_psd (hlam₁ : 0 ≤ lam₁) (hW : W ∈ surrogateJacProxQ lam₁ Ym)
    (H₁ H₂ H : Matrix (Fin p) (Fin p) ℝ) :
    ⟪W H₁, H₂⟫_ℝ = ⟪H₁, W H₂⟫_ℝ ∧ 0 ≤ ⟪W H, H⟫_ℝ ∧ ⟪W H, H⟫_ℝ ≤ ‖H‖ ^ 2 := by
  obtain ⟨S, hS, rfl⟩ := hW; obtain ⟨Mc, hMc, rfl⟩ := mem_blockDiagSet_iff.mp hS
  have hc := offDiag_op_col Mc (fun j _ ↦ apply_eq_zero_of_mem_projLinfBallJacobian (hMc j))
  refine symm_psd_of_diag_and_col (fun j ↦ idEuc p - Mc j) (fun M j ↦ (hc M j).1)
    (fun M j ↦ (hc M j).2) fun j u v ↦ ?_
  have h := projLinfBallJacobian_symm_psd hlam₁ (hMc j)
  simp only [idEuc, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, (h u v).1]
  exact ⟨trivial, by linarith [(h u u).2.2], by linarith [(h u u).2.1]⟩
theorem symSurrogateJacProxQ_symm_psd (hlam₁ : 0 ≤ lam₁) (hWs : Ws ∈ symSurrogateJacProxQ lam₁ Y)
    (H₁ H₂ H : SymMatrix p) :
    ⟪Ws H₁, H₂⟫_ℝ = ⟪H₁, Ws H₂⟫_ℝ ∧ 0 ≤ ⟪Ws H, H⟫_ℝ ∧ ⟪Ws H, H⟫_ℝ ≤ ‖H‖ ^ 2 := by
  obtain ⟨W₀, hW₀, hWs_eq⟩ := hWs
  have h12 := surrogateJacProxQ_symm_psd hlam₁ hW₀ (H₁ : SqMat p) (H₂ : SqMat p) (H : SqMat p)
  have hsym : ⟪Ws H₁, H₂⟫_ℝ = ⟪H₁, Ws H₂⟫_ℝ := by
    rw [hWs_eq H₁, hWs_eq H₂, inner_symPart_right, real_inner_comm _ H₁, inner_symPart_right,
      real_inner_comm (H₁ : SqMat p), h12.1]
  rw [hWs_eq H, inner_symPart_right, ← norm_coe_symMatrix]; exact ⟨hsym, h12.2⟩
end
theorem exists_not_isSymm_surrogateJacProxQ : ∃ (Y H : SymMatrix 2)
    (W : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ),
    W ∈ surrogateJacProxQ 1 (Y : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ (W (H : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm ∧
    ∀ M ∈ VariationalAnalysis.clarkeJacobian (proxGlPenalty (p := 2) 1) Y,
      (M H : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
        W (H : Matrix (Fin 2) (Fin 2) ℝ) ≠ (M H : Matrix (Fin 2) (Fin 2) ℝ) := by
  let Ymat : SqMat 2 := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hYsym : Ymat.IsSymm := by ext i j; simp [Ymat, eq_comm]
  let Y : SymMatrix 2 := symOfIsSymm hYsym
  let q (j i : Fin 2) : ℝ := if j = 0 ∧ i = 1 then 0 else 1
  let M : Fin 2 → Euc 2 →L[ℝ] Euc 2 := fun j ↦ diagCLM (q j); let S := piLpBlockDiagCLM M
  let W := idMat 2 - (offDiagStackAdjCLM 2).comp (S.comp (offDiagStackCLM 2))
  have hns : ¬ (W (Y : SqMat 2)).IsSymm := fun hsym ↦ by
    have heq := congrFun (congrFun hsym 0) 1
    rw [Matrix.transpose_apply, show W (Y : SqMat 2) 1 0 = 1 by simp [W, S, M, q, Y, Ymat],
      show W (Y : SqMat 2) 0 1 = 0 by simp [W, S, M, q, Y, Ymat]] at heq; norm_num at heq
  refine ⟨Y, Y, W, ⟨S, mem_blockDiagSet_iff.mpr ⟨M, fun j ↦ mem_projLinfBallJacobian_iff.mpr
    ⟨q j, fun i ↦ by fin_cases j <;> fin_cases i <;> norm_num [q, Y, Ymat], rfl⟩, rfl⟩, rfl⟩,
    hns, fun M₀ _ ↦ ⟨isSymm_coe_symMatrix (M₀ Y),
      fun heq ↦ hns (heq ▸ isSymm_coe_symMatrix (M₀ Y))⟩⟩
theorem isSymm_and_coe_symPart_surrogateJacProxQ_of_isSymm_mask {lam₁ : ℝ} (Y : SymMatrix p)
    {U : Matrix (Fin p) (Fin p) ℝ} (hUsym : U.IsSymm) (hU : ∀ i j : Fin p, U i j ∈
      if lam₁ < |offDiagColCLM j (Y : Matrix (Fin p) (Fin p) ℝ) i| then ({0} : Set ℝ)
      else if |offDiagColCLM j (Y : Matrix (Fin p) (Fin p) ℝ) i| = lam₁ then Icc 0 1 else {1}) :
    let S := piLpBlockDiagCLM (fun j : Fin p ↦ diagCLM (fun i ↦ U i j))
    let W := ContinuousLinearMap.id ℝ (Matrix (Fin p) (Fin p) ℝ) -
      (offDiagStackAdjCLM p).comp (S.comp (offDiagStackCLM p))
    W ∈ surrogateJacProxQ lam₁ (Y : Matrix (Fin p) (Fin p) ℝ) ∧
      ∀ H : SymMatrix p, (W (H : Matrix (Fin p) (Fin p) ℝ)).IsSymm ∧
        ((symPart (W (H : Matrix (Fin p) (Fin p) ℝ)) : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
          W (H : Matrix (Fin p) (Fin p) ℝ) := by
  intro S W; refine ⟨⟨S, mem_blockDiagSet_iff.mpr ⟨_, fun j ↦ mem_projLinfBallJacobian_iff.mpr
    ⟨_, fun i ↦ by rw [offDiagStackCLM_apply]; exact hU i j, rfl⟩, rfl⟩, rfl⟩, fun H ↦ ?_⟩
  have hsym : (W (H : SqMat p)).IsSymm := by
    ext i j; rw [Matrix.transpose_apply]
    by_cases hij : i = j <;> [rw [hij]; simp [W, S, hij, Ne.symm hij, hUsym.apply i j,
      selfAdjoint.coe_apply_comm H j i]]
  exact ⟨hsym, by rw [coe_symPart, hsym.eq, ← two_smul ℝ, smul_smul]; norm_num⟩

/-! ### Hub Group-Lasso Conjugate, `proxPhi`, and Composite Proximal Decomposition -/
/-- Closed-form proximal mapping of the off-diagonal column-wise `ℓ₂` penalty `phiPenalty w₂`. -/
def proxPhi (w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Y - offDiagStackAdjCLM p (projBlockL2 w₂ (offDiagStackCLM p Y))
/-- Composite proximal operator `proxPhi w₂ ∘ proxPsi w₁` for the weighted group-lasso penalty. -/
def proxHubGroup (w₁ w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  proxPhi w₂ (proxPsi w₁ Y)
theorem proxPhi_def (w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    proxPhi w₂ Y = Y - offDiagStackAdjCLM p (projBlockL2 w₂ (offDiagStackCLM p Y)) := by rfl
@[simp, grind =] theorem proxPhi_apply (w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) :
    proxPhi w₂ Y i j = Y i j - if i = j then 0 else projBlockL2 w₂ (offDiagStackCLM p Y) j i := by
  rw [proxPhi_def, Matrix.sub_apply, offDiagStackAdjCLM_apply]
theorem proxHubGroup_def (w₁ w₂ : Fin p → ℝ) :
    proxHubGroup w₁ w₂ = fun Y ↦ proxPhi w₂ (proxPsi w₁ Y) := by rfl
@[simp, grind =] theorem proxHubGroup_apply (w₁ w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    proxHubGroup w₁ w₂ Y = proxPhi w₂ (proxPsi w₁ Y) := by rfl
section
variable {w₁ w₂ : Fin p → ℝ}
theorem fenchelConjugate_phiPenalty (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) (Y : Matrix (Fin p) (Fin p) ℝ) :
    fenchelConjugate (innerₗ (Matrix (Fin p) (Fin p) ℝ)) (fun V ↦ (phiPenalty w₂ V : EReal)) Y =
      if ∀ j : Fin p, ‖offDiagColCLM j Y‖ ≤ w₂ j ∧ Y j j = 0 then 0 else ⊤ := by
  have hhom := fenchelConjugate_homog (isSublinearCont_phiPenalty hw₂) Y
  have hdecomp (V : SqMat p) : ⟪V, Y⟫_ℝ - phiPenalty w₂ V = ∑ j, (V j j * Y j j +
      (⟪offDiagColCLM j V, offDiagColCLM j Y⟫_ℝ - w₂ j * ‖offDiagColCLM j V‖)) := by
    rw [matrix_inner_eq_diag_add_offDiagCol V Y, phiPenalty_def, add_sub_assoc,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  split_ifs with hC
  · refine hhom.1 fun V ↦ sub_nonpos.mp ?_; rw [hdecomp V]; refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [(hC j).2, mul_zero, zero_add]; linarith [real_inner_le_norm (offDiagColCLM j V)
      (offDiagColCLM j Y), mul_le_mul_of_nonneg_left (hC j).1 (norm_nonneg (offDiagColCLM j V))]
  · refine hhom.2 fun hall ↦ hC fun j₀ ↦ ⟨?_, ?_⟩
    · set y₀ := offDiagColCLM j₀ Y; have h := hall (offDiagColAdjCLM j₀ y₀)
      have hcol (j : Fin p) :
          offDiagColCLM j (offDiagColAdjCLM j₀ y₀) = if j = j₀ then y₀ else 0 := by
        ext i; by_cases hjj : j = j₀ <;> [subst hjj; skip] <;>
          by_cases hij : i = j <;> [subst hij; skip; skip; skip] <;> simp [y₀, *]
      rw [real_inner_comm Y _, ← inner_offDiagColCLM_eq, real_inner_self_eq_norm_sq,
        phiPenalty_def, Finset.sum_eq_single j₀ (fun j _ hjj ↦ by simp [hcol j, hjj])
          (fun h' ↦ absurd (Finset.mem_univ j₀) h')] at h; simp only [hcol j₀, ↓reduceIte] at h
      by_cases hy : ‖y₀‖ = 0 <;> [exact hy ▸ hw₂ j₀;
        exact le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))]
    · let V₀ : SqMat p := Matrix.diagonal fun j ↦ if j = j₀ then Y j₀ j₀ else 0
      have hcol (j : Fin p) : offDiagColCLM j V₀ = 0 := by
        ext i; by_cases hij : i = j <;> simp [V₀, hij, Matrix.diagonal_apply_ne]
      have h := sub_nonpos.mpr (hall V₀)
      rw [hdecomp V₀, Finset.sum_eq_single j₀ (fun j _ hjj ↦ by simp [V₀, hjj, hcol j])
        (fun h' ↦ absurd (Finset.mem_univ j₀) h')] at h
      simp only [V₀, Matrix.diagonal_apply_eq, ↓reduceIte, hcol j₀, inner_zero_left, norm_zero,
        mul_zero, sub_self, add_zero] at h
      exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
theorem proximalMap_phiPenalty (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) (Y : Matrix (Fin p) (Fin p) ℝ) :
    proximalMap (fun V ↦ (phiPenalty w₂ V : EReal)) 1 Y = proxPhi w₂ Y := by
  refine proximalMap_one_eq_of_sub_mem (isSublinearCont_phiPenalty hw₂) ?_
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq]
  set U := offDiagStackAdjCLM p (projBlockL2 w₂ (offDiagStackCLM p Y))
  have hU_col (j : Fin p) : offDiagColCLM j U = projBlockL2 w₂ (offDiagStackCLM p Y) j := by
    rw [← offDiagStackCLM_apply]; exact congrArg (fun u : OffDiagBlockSpace p ↦ u j)
      (offDiagStackCLM_offDiagStackAdjCLM_of_diag_zero fun k ↦ by
        rw [projBlockL2_apply_ite]; split_ifs <;> simp [PiLp.smul_apply])
  have hU_feas (j : Fin p) : ‖offDiagColCLM j U‖ ≤ w₂ j ∧ U j j = 0 := ⟨by
    rw [hU_col j, projBlockL2_apply]; simpa only [sub_zero] using
      norm_projClosedBall_sub_le (c := (0 : Euc p)) (hw₂ j) (offDiagStackCLM p Y j), by simp [U]⟩
  rw [show Y - proxPhi w₂ Y = U by rw [proxPhi_def, sub_sub_cancel],
    fenchelConjugate_phiPenalty hw₂ U, ite_eq_left_iff.mpr fun h ↦ absurd hU_feas h, add_zero,
    innerₗ_apply_apply]; refine congrArg Real.toEReal ?_
  rw [phiPenalty_def, matrix_inner_eq_diag_add_offDiagCol (proxPhi w₂ Y) U,
    show (∑ j, proxPhi w₂ Y j j * U j j) = 0 from Finset.sum_eq_zero fun j _ ↦ by
      rw [(hU_feas j).2, mul_zero], zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show offDiagColCLM j (proxPhi w₂ Y) = offDiagColCLM j Y - offDiagColCLM j U by
      rw [proxPhi_def, map_sub], hU_col j, projBlockL2_apply_ite, offDiagStackCLM_apply]
  set y := offDiagColCLM j Y; split_ifs with hgt
  · have hy_pos : 0 < ‖y‖ := (hw₂ j).trans_lt hgt
    rw [show y - (w₂ j / ‖y‖) • y = (1 - w₂ j / ‖y‖) • y by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hy_pos).mpr hgt.le)),
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hy_pos.ne']
  · rw [sub_self, norm_zero, mul_zero, inner_zero_left]
theorem subdifferential_psiPenalty_subset_proxPhi (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) (X : Matrix (Fin p) (Fin p) ℝ) :
    subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ)) (fun V ↦ (psiPenalty w₁ V : EReal)) X ⊆
      subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
        (fun V ↦ (psiPenalty w₁ V : EReal)) (proxPhi w₂ X) := by
  intro G hG; obtain ⟨hG1, hG2⟩ := (mem_subdifferential_psiPenalty_iff hw₁ X G).mp hG
  refine (mem_subdifferential_psiPenalty_iff hw₁ (proxPhi w₂ X) G).mpr
    ⟨hG1, fun i j hij ↦ ⟨(hG2 i j hij).1, ?_⟩⟩
  rw [proxPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, projBlockL2_apply_ite,
    offDiagStackCLM_apply]; split_ifs with hgt
  · simp only [PiLp.smul_apply, smul_eq_mul, offDiagColCLM_apply, hij, ↓reduceIte]
    have hc_pos : 0 < 1 - w₂ j / ‖offDiagColCLM j X‖ :=
      sub_pos.mpr ((div_lt_one ((hw₂ j).trans_lt hgt)).mpr hgt)
    rw [show X i j - w₂ j / ‖offDiagColCLM j X‖ * X i j = (1 - w₂ j / ‖offDiagColCLM j X‖) * X i j
      by ring, abs_mul, abs_of_pos hc_pos, mul_assoc, (hG2 i j hij).2]; ring
  · simp [hij]
theorem sub_proxHubGroup_mem_subdifferential (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) (Y : Matrix (Fin p) (Fin p) ℝ) :
    Y - proxHubGroup w₁ w₂ Y ∈ subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
      (fun V ↦ ((psiPenalty w₁ V + phiPenalty w₂ V : ℝ) : EReal)) (proxHubGroup w₁ w₂ Y) := by
  have hφ := isSublinearCont_phiPenalty hw₂; set X := proxPsi w₁ Y; set Z := proxHubGroup w₁ w₂ Y
  have h₁ := (mem_subdifferential_coe_iff (innerₗ _) (psiPenalty w₁)).mp
    (show Y - X ∈ subdifferential (innerₗ _) _ Z from
      subdifferential_psiPenalty_subset_proxPhi hw₁ hw₂ X (sub_proxPsi_mem_subdifferential hw₁ Y))
  have h₂ := (mem_subdifferential_coe_iff (innerₗ _) (phiPenalty w₂)).mp
    (show X - Z ∈ subdifferential (innerₗ _) _ Z by
      simpa [proximalMap_phiPenalty hw₂ X, Z, proxHubGroup_apply] using
        smul_sub_proximalMap_mem_subdifferential (isProper_coe _) (convex_epigraph_of_convexOn hφ.1)
          ((continuous_coe_real_ereal.comp hφ.2.1).lowerSemicontinuous) zero_lt_one X)
  refine (mem_subdifferential_coe_iff (innerₗ _) (fun V ↦ psiPenalty w₁ V + phiPenalty w₂ V)).mpr
    fun V ↦ ?_
  have h1V := h₁ V; have h2V := h₂ V; simp only [innerₗ_apply_apply] at h1V h2V ⊢
  rw [show Y - Z = (Y - X) + (X - Z) by abel, inner_add_right]; linarith
end

section
variable (D : Finset (Fin p)) {lam₂ lam₃ lam₄ lam₅ σ : ℝ}
private lemma hubWeights_nonneg (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    (∀ j, 0 ≤ hubWeight1 D lam₂ lam₄ j) ∧ ∀ j, 0 ≤ hubWeight2 D lam₃ lam₅ j :=
  ⟨fun j ↦ by rw [hubWeight1_apply]; split_ifs <;> assumption,
    fun j ↦ by rw [hubWeight2_apply]; split_ifs <;> assumption⟩
private lemma isSublinearCont_hubGroupPenalty (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) : IsSublinearCont (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅) := by
  obtain ⟨hw₁, hw₂⟩ := hubWeights_nonneg D h₂ h₃ h₄ h₅
  rw [funext (hubGroupPenalty_def D lam₂ lam₃ lam₄ lam₅)]
  exact (isSublinearCont_psiPenalty hw₁).add (isSublinearCont_phiPenalty hw₂)
theorem proximalMap_hubGroupPenalty (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (Y : Matrix (Fin p) (Fin p) ℝ) :
    proximalMap (fun V ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) 1 Y =
      proxHubGroup (hubWeight1 D lam₂ lam₄) (hubWeight2 D lam₃ lam₅) Y := by
  obtain ⟨hw₁, hw₂⟩ := hubWeights_nonneg D h₂ h₃ h₄ h₅
  rw [show (fun V ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) = fun V ↦ ((psiPenalty
    (hubWeight1 D lam₂ lam₄) V + phiPenalty (hubWeight2 D lam₃ lam₅) V : ℝ) : EReal) from funext
    fun V ↦ congrArg Real.toEReal (hubGroupPenalty_def D lam₂ lam₃ lam₄ lam₅ V)]
  exact proximalMap_one_eq_of_sub_mem ((isSublinearCont_psiPenalty hw₁).add
    (isSublinearCont_phiPenalty hw₂)) (sub_proxHubGroup_mem_subdifferential hw₁ hw₂ Y)
theorem proximalMap_hubGroupPenalty_toNNReal (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    proximalMap (fun V ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) (Real.toNNReal σ) Y =
      proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅) Y := by
  have hw₁ : σ • hubWeight1 D lam₂ lam₄ = hubWeight1 D (σ * lam₂) (σ * lam₄) := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, hubWeight1_apply]; split_ifs <;> rfl
  have hw₂ : σ • hubWeight2 D lam₃ lam₅ = hubWeight2 D (σ * lam₃) (σ * lam₅) := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, hubWeight2_apply]; split_ifs <;> rfl
  rw [proximalMap_coe_toNNReal _ hσ Y, hw₁, hw₂, ← proximalMap_hubGroupPenalty D
    (mul_nonneg hσ.le h₂) (mul_nonneg hσ.le h₃) (mul_nonneg hσ.le h₄) (mul_nonneg hσ.le h₅) Y]
  refine congrArg (fun f ↦ proximalMap f 1 Y) (funext fun V ↦ congrArg Real.toEReal ?_)
  simp only [hubGroupPenalty_def, ← hw₁, ← hw₂, psiPenalty_def, phiPenalty_def, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
theorem proximalMap_inv_mul_hubGroupConjugate (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄)
    (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (W : Matrix (Fin p) (Fin p) ℝ) :
    proximalMap (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦ ((σ⁻¹ : ℝ) : EReal) *
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1 W =
      W - σ⁻¹ • proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅) (σ • W) := by
  have h := (conjugate_moreau_identities (E := SqMat p)
    (isSublinearCont_hubGroupPenalty D h₂ h₃ h₄ h₅)
    (funext (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅)) hσ).1 W
  rwa [proximalMap_hubGroupPenalty_toNNReal D h₂ h₃ h₄ h₅ hσ] at h
theorem hasGradientAt_moreauEnvelope_hubGroupConjugate (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (VBar : Matrix (Fin p) (Fin p) ℝ)
    (Y : SymMatrix p) : HasGradientAt (fun Y' : SymMatrix p ↦ σ * moreauEnvelope
      (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦ ((σ⁻¹ : ℝ) : EReal) *
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1 (symSumAdjCLM p Y' + σ⁻¹ • VBar))
      (symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
        (symSumAdjCLM p (σ • Y) + VBar))) Y := by
  have h := (conjugate_moreau_identities (E := SymMatrix p)
    (isSublinearCont_hubGroupPenalty D h₂ h₃ h₄ h₅)
    (funext (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅)) hσ).2
    (symSumAdjCLM p) (symSumCLM p) (fun u v ↦ inner_symSumCLM_eq u v) VBar Y
  rwa [← proximalMap_hubGroupPenalty_toNNReal D h₂ h₃ h₄ h₅ hσ]
end

/-! ### Composite Surrogate Generalized Jacobian and Strong Semismoothness -/
/-- Composite surrogate generalized Jacobian `(I - P* Δ P)(I - P* Ξ P)` of `proxHubGroup w₁ w₂`
(using `{0}`, the exact Clarke generalized Jacobian of `Π_{B_2^0} ≡ 0`, when `w₂ j ≤ 0`). -/
def surrogateJacProxR (w₁ w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ) :=
  {W | ∃ Δ ∈ blockDiagSet
      (fun j ↦ if w₂ j ≤ 0 then fun _ ↦ {0} else projClosedBallJacobian (w₂ j))
      (offDiagStackCLM p (proxPsi w₁ Y)),
    ∃ Ξ ∈ blockDiagSet (fun j ↦ projLinfBallJacobian (w₁ j)) (offDiagStackCLM p Y),
    (ContinuousLinearMap.id ℝ _ - (offDiagStackAdjCLM p).comp (Δ.comp (offDiagStackCLM p))).comp
      (ContinuousLinearMap.id ℝ _ - (offDiagStackAdjCLM p).comp (Ξ.comp (offDiagStackCLM p))) = W}
theorem surrogateJacProxR_def (w₁ w₂ : Fin p → ℝ) (Y : Matrix (Fin p) (Fin p) ℝ) :
    surrogateJacProxR w₁ w₂ Y = {W | ∃ Δ ∈ blockDiagSet
      (fun j ↦ if w₂ j ≤ 0 then fun _ ↦ {0} else projClosedBallJacobian (w₂ j))
      (offDiagStackCLM p (proxPsi w₁ Y)),
      ∃ Ξ ∈ blockDiagSet (fun j ↦ projLinfBallJacobian (w₁ j)) (offDiagStackCLM p Y),
      (ContinuousLinearMap.id ℝ _ - (offDiagStackAdjCLM p).comp (Δ.comp (offDiagStackCLM p))).comp
        (ContinuousLinearMap.id ℝ _ -
          (offDiagStackAdjCLM p).comp (Ξ.comp (offDiagStackCLM p))) = W} := by rfl
section
variable {w₁ w₂ : Fin p → ℝ} {Y : Matrix (Fin p) (Fin p) ℝ}
  {W : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ}
@[simp, grind =] theorem mem_surrogateJacProxR_iff : W ∈ surrogateJacProxR w₁ w₂ Y ↔
    ∃ Δ ∈ blockDiagSet
      (fun j ↦ if w₂ j ≤ 0 then fun _ ↦ {0} else projClosedBallJacobian (w₂ j))
      (offDiagStackCLM p (proxPsi w₁ Y)),
      ∃ Ξ ∈ blockDiagSet (fun j ↦ projLinfBallJacobian (w₁ j)) (offDiagStackCLM p Y),
      (ContinuousLinearMap.id ℝ _ - (offDiagStackAdjCLM p).comp (Δ.comp (offDiagStackCLM p))).comp
        (ContinuousLinearMap.id ℝ _ -
          (offDiagStackAdjCLM p).comp (Ξ.comp (offDiagStackCLM p))) = W := by rfl
theorem surrogateJacProxR_symm_psd (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j) (_hw₂ : ∀ j : Fin p, 0 ≤ w₂ j)
    (hW : W ∈ surrogateJacProxR w₁ w₂ Y) (H₁ H₂ H : Matrix (Fin p) (Fin p) ℝ) :
    ⟪W H₁, H₂⟫_ℝ = ⟪H₁, W H₂⟫_ℝ ∧ 0 ≤ ⟪W H, H⟫_ℝ ∧ ⟪W H, H⟫_ℝ ≤ ‖H‖ ^ 2 := by
  obtain ⟨Δ, hΔ, Ξ, hΞ, rfl⟩ := hW; obtain ⟨Δc, hΔc, rfl⟩ := mem_blockDiagSet_iff.mp hΔ
  obtain ⟨Ξc, hΞc, rfl⟩ := mem_blockDiagSet_iff.mp hΞ
  have hΔ_ab (j : Fin p) : let z := offDiagColCLM j (proxPsi w₁ Y)
      ∃ a b : ℝ, ∀ x, (idEuc p - Δc j) x = a • x + b • rankOneCLM z z x := by
    intro z; have hΔM := hΔc j
    rw [offDiagStackCLM_apply] at hΔM
    by_cases hwj : w₂ j ≤ 0
    · rw [ite_eq_left hwj] at hΔM
      exact ⟨1, 0, fun x ↦ by simp [idEuc, mem_singleton_iff.mp hΔM]⟩
    · rw [ite_eq_right hwj, show offDiagColCLM j (proxPsi w₁ Y) = z from rfl,
        projClosedBallJacobian_eq] at hΔM; split_ifs at hΔM
      · exact ⟨0, 0, fun x ↦ by simp [idEuc, mem_singleton_iff.mp hΔM]⟩
      · obtain ⟨t, _, hΔeq⟩ := hΔM
        exact ⟨0, t / w₂ j ^ 2, fun x ↦ by change x - Δc j x = _; rw [← hΔeq]; simp⟩
      · refine ⟨1 - w₂ j / ‖z‖, (w₂ j / ‖z‖) * (1 / ‖z‖ ^ 2), fun x ↦ ?_⟩
        change x - Δc j x = _; rw [mem_singleton_iff.mp hΔM]
        simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul]; module
  have hcΞ := offDiag_op_col Ξc (fun j _ ↦ apply_eq_zero_of_mem_projLinfBallJacobian (hΞc j))
  have hcΔ := offDiag_op_col Δc fun j v hv ↦ by
    obtain ⟨a, b, hEq⟩ := hΔ_ab j; have h := congrArg (fun u : Euc p ↦ u j) (hEq v)
    simp [idEuc, rankOneCLM_apply, hv] at h; linarith
  refine symm_psd_of_diag_and_col (fun j ↦ (idEuc p - Δc j).comp (idEuc p - Ξc j))
    (fun M j ↦ by simp [ContinuousLinearMap.comp_apply])
    (fun M j ↦ by simp only [ContinuousLinearMap.comp_apply]; rw [(hcΔ _ j).2, (hcΞ M j).2])
    fun j u v ↦ ?_
  set z := offDiagColCLM j (proxPsi w₁ Y); set Dj := idEuc p - Δc j; set Sj := idEuc p - Ξc j
  obtain ⟨q, hq, hΞeq⟩ := mem_projLinfBallJacobian_iff.mp (hΞc j)
  have hq1 (i : Fin p) : 0 ≤ 1 - q i := by have h := hq i; split_ifs at h <;> simp_all
  let Rj := diagCLM fun i ↦ Real.sqrt (1 - q i)
  have hRj_symm (x y : Euc p) : ⟪Rj x, y⟫_ℝ = ⟪x, Rj y⟫_ℝ := by
    simp [Rj, PiLp.inner_apply, mul_assoc, mul_left_comm]
  have hRj_sq (x : Euc p) : Rj (Rj x) = Sj x := by
    ext i; change Real.sqrt (1 - q i) * (Real.sqrt (1 - q i) * x i) = x i - Ξc j x i
    rw [← hΞeq, diagCLM_apply, ← mul_assoc, Real.mul_self_sqrt (hq1 i)]; ring
  have hRj_z : Rj z = z := by
    ext i; change Real.sqrt (1 - q i) * z i = z i; by_cases hij : i = j <;> [simp [hij, z]; skip]
    have hqi := hq i; rw [offDiagStackCLM_apply] at hqi
    by_cases hgt : w₁ j < |offDiagColCLM j Y i|
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, mem_singleton_iff] at hqi; simp [hqi]
    · have hb := abs_le.mp (by simpa [offDiagColCLM_apply, hij] using not_lt.mp hgt)
      simp [z, hij, projLinfBall_coord, min_eq_right hb.2, max_eq_right hb.1]
  obtain ⟨a, b, hD_eq⟩ := hΔ_ab j
  have hcomm (x : Euc p) : Dj (Sj x) = Rj (Dj (Rj x)) := by
    rw [← hRj_sq x, hD_eq (Rj (Rj x)), hD_eq (Rj x), map_add, map_smul, map_smul,
      rankOneCLM_apply, rankOneCLM_apply, map_smul, hRj_z, ← hRj_symm z (Rj x), hRj_z]
  have hΔp : ∀ x y : Euc p,
      ⟪Δc j x, y⟫_ℝ = ⟪x, Δc j y⟫_ℝ ∧ 0 ≤ ⟪Δc j x, x⟫_ℝ ∧ ⟪Δc j x, x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    by_cases hwj : w₂ j ≤ 0
    · have hΔ0 : Δc j = 0 := by
        have h := hΔc j; rw [offDiagStackCLM_apply, ite_eq_left hwj] at h
        exact mem_singleton_iff.mp h
      intro x y; simp [hΔ0]
    · have hwj_pos : 0 < w₂ j := lt_of_not_ge hwj
      have h := hΔc j; rw [offDiagStackCLM_apply, ite_eq_right hwj] at h
      exact fun x y ↦ projClosedBallJacobian_symm_psd hwj_pos h x y
  have hRn : ‖Rj u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hΞp := projLinfBallJacobian_symm_psd (hw₁ j) (hΞc j) u u
    rw [← real_inner_self_eq_norm_sq, hRj_symm, hRj_sq]
    simp only [Sj, idEuc, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, ← hΞp.1]; linarith [hΞp.2.1]
  have h2 : ⟪Dj (Sj u), u⟫_ℝ = ‖Rj u‖ ^ 2 - ⟪Δc j (Rj u), Rj u⟫_ℝ := by
    rw [hcomm u, hRj_symm]
    simp only [Dj, idEuc, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
  have h1 : ⟪Dj (Sj u), v⟫_ℝ = ⟪u, Dj (Sj v)⟫_ℝ := by
    rw [hcomm u, hcomm v, hRj_symm, ← hRj_symm u (Dj (Rj v))]
    simp [Dj, idEuc, inner_sub_left, inner_sub_right, (hΔp (Rj u) (Rj v)).1]
  refine ⟨by simpa only [ContinuousLinearMap.comp_apply] using h1,
    by simp only [ContinuousLinearMap.comp_apply]; rw [h2]; linarith [(hΔp (Rj u) (Rj u)).2.2],
    by simp only [ContinuousLinearMap.comp_apply]; rw [h2]; linarith [(hΔp (Rj u) (Rj u)).2.1, hRn]⟩
end

private abbrev offDiagJacSet (𝓜 : Fin p → Euc p → Set (Euc p →L[ℝ] Euc p)) (Y' : SqMat p) :
    Set (SqMat p →L[ℝ] SqMat p) :=
  {W | ∃ M ∈ blockDiagSet 𝓜 (offDiagStackCLM p Y'),
    idMat p - (offDiagStackAdjCLM p).comp (M.comp (offDiagStackCLM p)) = W}
private abbrev jacPsiSet (w₁ : Fin p → ℝ) := offDiagJacSet (fun j ↦ projLinfBallJacobian (w₁ j))
private abbrev jacPhiSet (w₂ : Fin p → ℝ) :=
  offDiagJacSet (fun j ↦ if w₂ j ≤ 0 then fun _ ↦ {0} else projClosedBallJacobian (w₂ j))
private lemma isStronglySemismoothWrtAt_offDiagProx (g : Fin p → Euc p → Euc p)
    (𝓜 : Fin p → Euc p → Set (Euc p →L[ℝ] Euc p)) {X : SqMat p}
    (hg : ∀ j, IsStronglySemismoothWrtAt (g j) (𝓜 j) (offDiagColCLM j X)) :
    IsStronglySemismoothWrtAt (fun Y ↦ Y - offDiagStackAdjCLM p
      (WithLp.toLp 2 fun j ↦ g j (offDiagStackCLM p Y j))) (offDiagJacSet 𝓜) X := by
  have hblk : IsStronglySemismoothWrtAt (fun y : OffDiagBlockSpace p ↦ WithLp.toLp 2 fun j ↦
      g j (y j)) (blockDiagSet 𝓜) (offDiagStackCLM p X + 0) :=
    isStronglySemismoothWrtAt_blockDiag fun j ↦ by
      simpa only [PiLp.add_apply, PiLp.zero_apply, add_zero, offDiagStackCLM_apply] using hg j
  exact (show (fun y : SqMat p ↦ y - offDiagStackAdjCLM p (WithLp.toLp 2 fun j ↦ g j
      ((offDiagStackCLM p y + 0) j))) = fun Y ↦ Y - offDiagStackAdjCLM p
      (WithLp.toLp 2 fun j ↦ g j (offDiagStackCLM p Y j)) by ext y i j; simp) ▸
    (show (fun y : SqMat p ↦ (fun M ↦ idMat p - M) ''
      ((fun M ↦ (offDiagStackAdjCLM p).comp (M.comp (offDiagStackCLM p))) ''
        blockDiagSet 𝓜 (offDiagStackCLM p y + 0))) = offDiagJacSet 𝓜 by
      ext y W; simp [offDiagJacSet]) ▸
    (hblk.comp_affine (offDiagStackAdjCLM p) (offDiagStackCLM p) 0).id_sub
private lemma isStronglySemismoothWrtAt_proxPsi {w₁ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (Y : SqMat p) : IsStronglySemismoothWrtAt (proxPsi w₁) (jacPsiSet w₁) Y :=
  isStronglySemismoothWrtAt_offDiagProx _ _ fun j ↦ isStronglySemismoothWrtAt_projLinfBall (hw₁ j) _
theorem isStronglySemismoothWrtAt_proxGlPenalty {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (X : SymMatrix p) :
    IsStronglySemismoothWrtAt (proxGlPenalty lam₁) (symSurrogateJacProxQ lam₁) X := by
  have hcomp := (isStronglySemismoothWrtAt_proxPsi (p := p) (w₁ := fun _ ↦ lam₁)
    (fun _ ↦ hlam₁) (symInclCLM p X + 0)).comp_affine (symPartCLM p) (symInclCLM p) 0
  have hfun : (fun y : SymMatrix p ↦ symPartCLM p (proxPsi (fun _ ↦ lam₁) (symInclCLM p y + 0))) =
      proxGlPenalty lam₁ := by
    ext y : 1; rw [add_zero, symPartCLM_apply]
    change symPart (proxPsi (fun _ ↦ lam₁) (y : SqMat p)) = proxGlPenalty lam₁ y
    rw [← coe_proxGlPenalty_eq_proxPsi, symPart_coe]
  have hset : (fun y : SymMatrix p ↦ (fun M ↦ (symPartCLM p).comp (M.comp (symInclCLM p))) ''
      jacPsiSet (fun _ ↦ lam₁) (symInclCLM p y + 0)) = symSurrogateJacProxQ lam₁ := by
    ext y Ws; rw [mem_image, mem_symSurrogateJacProxQ_iff]
    exact ⟨fun ⟨W, hW, hWeq⟩ ↦ ⟨W, by rwa [add_zero] at hW, fun H ↦ by
        rw [← hWeq]; exact symPartCLM_apply _⟩,
      fun ⟨W, hW, hWeq⟩ ↦ ⟨W, by rwa [add_zero], by ext H : 1; simp [hWeq H, symPartCLM_apply,
        symInclCLM]⟩⟩
  rw [← hfun, ← hset]; exact hcomp
theorem eventually_norm_proxGlPenalty_sub_le {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (X : SymMatrix p) :
    ∃ C ≥ 0, ∀ᶠ (Y : SymMatrix p) in 𝓝 X,
      ∀ W ∈ surrogateJacProxQ lam₁ (Y : Matrix (Fin p) (Fin p) ℝ),
        ‖(proxGlPenalty lam₁ Y : Matrix (Fin p) (Fin p) ℝ) -
          (proxGlPenalty lam₁ X : Matrix (Fin p) (Fin p) ℝ) -
          W ((Y - X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)‖ ≤ C * ‖Y - X‖ ^ 2 := by
  obtain ⟨_, _, _, C, hC, hq⟩ := isStronglySemismoothWrtAt_iff.mp
    (isStronglySemismoothWrtAt_proxPsi (p := p) (w₁ := fun _ ↦ lam₁) (fun _ ↦ hlam₁) (X : SqMat p))
  have htend : Tendsto (fun Y : SymMatrix p ↦ ((Y - X : SymMatrix p) : SqMat p)) (𝓝 X) (𝓝 0) :=
    (continuous_subtype_val.comp (continuous_id.sub continuous_const)).tendsto' X 0 (by simp)
  refine ⟨C, hC, (htend.eventually hq).mono fun Y hY W hW ↦ ?_⟩
  have hadd : (X : SqMat p) + ((Y - X : SymMatrix p) : SqMat p) = (Y : SqMat p) := by simp
  have hbd := hY W (by rwa [hadd])
  rwa [hadd, ← coe_proxGlPenalty_eq_proxPsi, ← coe_proxGlPenalty_eq_proxPsi, norm_coe_symMatrix]
    at hbd
private lemma projClosedBall_zero_eq_zero (x : Euc p) :
    projClosedBall (0 : Euc p) 0 x = 0 := by
  rw [projClosedBall_def, sub_zero, zero_add]
  split_ifs with hlt
  · exact norm_eq_zero.mp (le_antisymm hlt (norm_nonneg x))
  · simp
theorem isStronglySemismoothWrtAt_proxHubGroup {w₁ w₂ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) (U : Matrix (Fin p) (Fin p) ℝ) :
    IsStronglySemismoothWrtAt (proxHubGroup w₁ w₂) (surrogateJacProxR w₁ w₂) U := by
  have hφ : IsStronglySemismoothWrtAt (proxPhi w₂) (jacPhiSet w₂) (proxPsi w₁ U) := by
    refine isStronglySemismoothWrtAt_offDiagProx _ _ fun j ↦ ?_
    by_cases hwj : w₂ j ≤ 0
    · have hwj0 : w₂ j = 0 := le_antisymm hwj (hw₂ j)
      have hfun : projClosedBall (0 : Euc p) (w₂ j) =
          fun y ↦ (0 : Euc p →L[ℝ] Euc p) y + 0 :=
        funext fun x ↦ by rw [hwj0, projClosedBall_zero_eq_zero]; simp
      rw [ite_eq_left hwj, hfun]
      exact isStronglySemismoothWrtAt_affine 0 0 _
    · rw [ite_eq_right hwj]
      exact isStronglySemismoothWrtAt_projClosedBall (lt_of_not_ge hwj) _
  have hset : compJacobianSet (jacPhiSet w₂) (jacPsiSet w₁) (proxPsi w₁) =
      surrogateJacProxR w₁ w₂ := by
    ext Y W; refine mem_compJacobianSet_iff.trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨Δ, hΔ, rfl⟩, _, ⟨Ξ, hΞ, rfl⟩, rfl⟩; exact ⟨Δ, hΔ, Ξ, hΞ, rfl⟩
    · rintro ⟨Δ, hΔ, Ξ, hΞ, rfl⟩; exact ⟨_, ⟨Δ, hΔ, rfl⟩, _, ⟨Ξ, hΞ, rfl⟩, rfl⟩
  exact hset ▸ hφ.comp (isStronglySemismoothWrtAt_proxPsi hw₁ U)
theorem eventually_norm_proxHubGroup_sub_le {w₁ w₂ : Fin p → ℝ} (hw₁ : ∀ j : Fin p, 0 ≤ w₁ j)
    (hw₂ : ∀ j : Fin p, 0 ≤ w₂ j) (U : Matrix (Fin p) (Fin p) ℝ) :
    ∃ C ≥ 0, ∀ᶠ V in 𝓝 U, ∀ W ∈ surrogateJacProxR w₁ w₂ V,
      ‖proxHubGroup w₁ w₂ V - proxHubGroup w₁ w₂ U - W (V - U)‖ ≤ C * ‖V - U‖ ^ 2 := by
  obtain ⟨_, _, _, C, hC, hq⟩ := isStronglySemismoothWrtAt_iff.mp
    (isStronglySemismoothWrtAt_proxHubGroup hw₁ hw₂ U)
  have htend : Tendsto (fun V : SqMat p ↦ V - U) (𝓝 U) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' U 0 (sub_self U)
  refine ⟨C, hC, (htend.eventually hq).mono fun V hV W hW ↦ ?_⟩
  have hbd := hV W (by rwa [add_sub_cancel]); rwa [add_sub_cancel] at hbd

private lemma norm_sub_apply_lt_of_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M M₀ : E →L[ℝ] E} {r : ℝ} (h : ‖M - M₀‖ < r) (x : E) (hx : ‖x‖ = 1) :
    ‖M x - M₀ x‖ < r := by
  calc ‖M x - M₀ x‖ = ‖(M - M₀) x‖ := rfl
    _ ≤ ‖M - M₀‖ * ‖x‖ := (M - M₀).le_opNorm x
    _ = ‖M - M₀‖ := by rw [hx, mul_one]
    _ < r := h

/-- Counterexample showing that if `surrogateJacProxR` uses the literal `projClosedBallJacobian`
formula of Definition 1 without handling the `w₂ j = 0` division-by-zero degeneracy (so
`projClosedBallJacobian 0 0 = {id}`), strong semismoothness fails at `U = !![0, 1; 1, 0]` on
`Fin 2`. -/
theorem exists_not_isStronglySemismoothWrtAt_paper_def1_w2_zero :
    let w₁ : Fin 2 → ℝ := fun _ ↦ 1
    let w₂ : Fin 2 → ℝ := fun _ ↦ 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let paperJac : Matrix (Fin 2) (Fin 2) ℝ →
        Set (Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := fun Y ↦
      {W | ∃ Δ ∈ blockDiagSet (fun j ↦ projClosedBallJacobian (w₂ j))
          (offDiagStackCLM 2 (proxPsi w₁ Y)),
        ∃ Ξ ∈ blockDiagSet (fun j ↦ projLinfBallJacobian (w₁ j)) (offDiagStackCLM 2 Y),
        (ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) -
            (offDiagStackAdjCLM 2).comp (Δ.comp (offDiagStackCLM 2))).comp
          (ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) -
            (offDiagStackAdjCLM 2).comp (Ξ.comp (offDiagStackCLM 2))) = W}
    ¬ IsStronglySemismoothWrtAt (proxHubGroup w₁ w₂) paperJac U := by
  intro w₁ w₂ U paperJac hss
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := ContinuousLinearMap.id ℝ _
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)
  let x : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ (1 + (1 : ℝ) / ((n : ℝ) + 2)) • U
  have hx_tend : Tendsto x atTop (𝓝 U) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [x] using h0.smul_const U
  have hI_mem (n : ℕ) : I₂ ∈ paperJac (x n) := by
    have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hprox_x : proxPsi w₁ (x n) = ((1 : ℝ) / ((n : ℝ) + 2)) • U := by
      have hle : (1 : ℝ) ≤ 1 + ((n : ℝ) + 2)⁻¹ := le_add_of_nonneg_right (by positivity)
      have hmin : min (1 : ℝ) (1 + ((n : ℝ) + 2)⁻¹) = 1 := min_eq_left hle
      ext i j; fin_cases i <;> fin_cases j
      · simp [proxPsi_apply, x, U]
      · simp [proxPsi_apply, projLinfBall_coord, x, U, w₁, hmin]
      · simp [proxPsi_apply, projLinfBall_coord, x, U, w₁, hmin]
      · simp [proxPsi_apply, x, U]
    have hcol (j : Fin 2) : ‖offDiagColCLM j (proxPsi w₁ (x n))‖ = 1 / ((n : ℝ) + 2) := by
      rw [hprox_x]
      refine (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases j <;> simp [U]
    refine ⟨0, mem_blockDiagSet_iff.mpr ⟨fun _ ↦ 0, fun j ↦ ?_, by ext u k; simp⟩,
      piLpBlockDiagCLM (fun j ↦ diagCLM (fun i ↦ if i = j then 1 else 0)),
      mem_blockDiagSet_iff.mpr ⟨_, fun j ↦ mem_projLinfBallJacobian_iff.mpr ⟨_, fun i ↦ ?_, rfl⟩,
        rfl⟩, ?_⟩
    · rw [offDiagStackCLM_apply, projClosedBallJacobian_eq, hcol j]
      simp only [w₂, show ¬ (1 / ((n : ℝ) + 2) < 0) by linarith,
        show 1 / ((n : ℝ) + 2) ≠ 0 by positivity, ↓reduceIte, zero_div, zero_smul,
        mem_singleton_iff]
    · by_cases hij : i = j
      · subst hij; simp [w₁, offDiagColCLM_apply]; norm_num
      · have hgt : w₁ j < |offDiagColCLM j (x n) i| := by
          have hpos : (0 : ℝ) < 1 + ((n : ℝ) + 2)⁻¹ := by positivity
          have hadd : (1 : ℝ) < 1 + ((n : ℝ) + 2)⁻¹ := lt_add_of_pos_right 1 (by positivity)
          fin_cases j <;> fin_cases i
          · exact absurd rfl hij
          · simpa [w₁, x, U, abs_of_pos hpos] using hadd
          · simpa [w₁, x, U, abs_of_pos hpos] using hadd
          · exact absurd rfl hij
        rw [offDiagStackCLM_apply, ite_eq_right hij, ite_eq_left hgt]
        exact mem_singleton _
    · ext H i j; by_cases hij : i = j <;> simp [I₂, hij]
  obtain ⟨n, _, hnM⟩ := (hx_tend.eventually (hss.2.1.2 (1 / 2) (by norm_num))).exists
  obtain ⟨M₀, hM₀, hnorm⟩ := hnM I₂ (hI_mem n)
  obtain ⟨Δ, hΔ, _, _, hWeq⟩ := hM₀
  obtain ⟨Δc, hΔc, rfl⟩ := mem_blockDiagSet_iff.mp hΔ
  have hΔc0 : Δc 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
    have hm := hΔc 0
    have hz : offDiagStackCLM 2 (proxPsi w₁ U) 0 = 0 := by
      ext i; fin_cases i <;> simp [proxPsi_apply, projLinfBall_coord, w₁, U]
    rw [hz, projClosedBallJacobian_eq, norm_zero] at hm
    simp only [w₂, lt_irrefl, ↓reduceIte, mem_ofPred_eq] at hm
    obtain ⟨t, _, hΔ0⟩ := hm
    rw [← hΔ0]; ext u i; simp
  have hA_eq := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ ↦
    T A 1 0) hWeq
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    Matrix.sub_apply, offDiagStackAdjCLM_apply, piLpBlockDiagCLM_apply, offDiagStackCLM_apply,
    offDiagColCLM_apply, hΔc0, A, Matrix.single_apply] at hA_eq
  norm_num at hA_eq
  have hA_norm : ‖A‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_matrix_apply]
    simp [A, Fin.sum_univ_two]
  have h_lt : ‖I₂ A - M₀ A‖ < 1 / 2 := norm_sub_apply_lt_of_norm_lt hnorm A hA_norm
  have hM0_val : M₀ A 1 0 = 0 := hA_eq.symm
  have hdiff10 : (I₂ A - M₀ A) 1 0 = 1 := by
    change I₂ A 1 0 - M₀ A 1 0 = 1
    rw [hM0_val, sub_zero]
    simp [I₂, A]
  have hB_le : ((I₂ A - M₀ A) 1 0) ^ 2 ≤ ‖I₂ A - M₀ A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_matrix_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    nlinarith [mul_self_nonneg ((I₂ A - M₀ A) 0 0), mul_self_nonneg ((I₂ A - M₀ A) 0 1),
      mul_self_nonneg ((I₂ A - M₀ A) 1 1)]
  rw [hdiff10, one_pow] at hB_le
  nlinarith [norm_nonneg (I₂ A - M₀ A)]

end Papers.arxiv_2308_08852
