module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.LyapunovNorm
public import Papers.arxiv_2310_09936.LyapunovDeriv
public import Papers.arxiv_2310_09936.LyapunovDecay
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingBounds
public import Papers.arxiv_2310_09936.CrossingMaps
public import Papers.arxiv_2310_09936.FlowRegularity
public import Papers.arxiv_2310_09936.LyapunovRegularity
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# $C^1$ Diffeomorphism Regularity of Crossing Maps at `t = 0`

This module establishes $C^1$ regularity of the backward nonlinear flow `(z, u) ↦ yFlow ... 0 u z`,
the crossing times `tauY ... 0` and `tauX ... 0` away from zero, and the crossing homeomorphisms
`crossG ... 0` and `crossH ... 0` on all of `Vec n`, for Álvaro Castañeda and Fernanda Torres,
*A nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.contDiff_one_yFlow_bwd_apply`: joint $C^1$ regularity of
  `(z, u) ↦ yFlow A f₀ α ε 0 u z`.
* `Papers.arxiv_2310_09936.contDiff_one_tauY_zero` and
  `Papers.arxiv_2310_09936.contDiff_one_tauX_zero`: local $C^1$ regularity of crossing times away
  from zero.
* `Papers.arxiv_2310_09936.contDiff_one_crossG_zero` and
  `Papers.arxiv_2310_09936.contDiff_one_crossH_zero`: global $C^1$ regularity of `crossG ... 0`
  and `crossH ... 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Fixed-Time `yFlow` Smoothness and Implicit Function Helpers -/

private lemma contDiff_yFlow_fixed_times {n r : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {α ε γ₀ : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r) (hε : 0 < ε) (t s : ℝ) :
    ContDiff ℝ r (fun x : Vec n ↦ yFlow A f₀ α ε t s x) := by
  let a := min s t - 1
  let b := max s t + 1
  have hab : a ≤ b := by linarith [min_le_left s t, le_max_left s t]
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  obtain ⟨hf_cont, hγ₀, hf_lip⟩ := (satisfiesP2_iff f₀ γ₀).mp hP2
  have hcont_A : Continuous (extA A α ε) := continuous_extA hA α hε
  let F : ℝ → Vec n → Vec n := fun τ y ↦ extA A α ε τ y + extF f₀ ε τ y
  have hF_cont : Continuous (Function.uncurry F) :=
    ((hcont_A.comp continuous_fst).clm_apply continuous_snd).add
      (continuous_extF hf_cont.continuousOn hε)
  obtain ⟨K₀, hK₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hcont_A.continuousOn (s := Icc a b)
  let L : ℝ := max K₀ 0 + γ₀
  have hF_lip : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : Vec n, ‖F τ y₁ - F τ y₂‖ ≤ L * ‖y₁ - y₂‖ := by
    intro τ hτ y₁ y₂
    have hrew : F τ y₁ - F τ y₂ = extA A α ε τ (y₁ - y₂) + (extF f₀ ε τ y₁ - extF f₀ ε τ y₂) := by
      dsimp [F]; simp only [map_sub]; abel
    rw [hrew]
    have h1 : ‖extA A α ε τ (y₁ - y₂)‖ ≤ max K₀ 0 * ‖y₁ - y₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hK₀ τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
    exact (norm_add_le _ _).trans
      ((add_le_add h1 (norm_extF_sub_le hγ₀ hf_lip ε τ y₁ y₂)).trans_eq (by ring))
  let G : ℝ → Vec n → Vec n := fun τ y ↦ F (projIcc a b hab τ) y
  have hproj : Continuous (fun p : ℝ × Vec n ↦ ((projIcc a b hab p.1 : ℝ), p.2)) :=
    ((continuous_subtype_val.comp (continuous_projIcc (h := hab))).comp continuous_fst).prodMk
      continuous_snd
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous (fun p : ℝ × Vec n ↦ Function.uncurry F ((projIcc a b hab p.1 : ℝ), p.2))
    exact hF_cont.comp hproj
  have hG_lip : ∀ τ : ℝ, ∀ y₁ y₂ : Vec n, ‖G τ y₁ - G τ y₂‖ ≤ L * ‖y₁ - y₂‖ := fun τ y₁ y₂ ↦
    hF_lip (projIcc a b hab τ) (projIcc a b hab τ).2 y₁ y₂
  have hG_smooth : ∀ τ : ℝ, ContDiff ℝ r (G τ) := fun τ ↦
    (extA A α ε _).contDiff.add (contDiff_extF hP5 ε _)
  have hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2) := fun k hk ↦ by
    have heq : (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2) =
        fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (fun y ↦ extA A α ε p.1 y) p.2 +
          iteratedFDeriv ℝ k (extF f₀ ε p.1) p.2 := by
      funext p
      have hcd : ContDiffAt ℝ k (extF f₀ ε p.1) p.2 :=
        ((contDiff_extF hP5 ε p.1).of_le (by exact_mod_cast hk)).contDiffAt
      exact iteratedFDeriv_add_apply (extA A α ε p.1).contDiff.contDiffAt hcd
    rw [heq]
    exact (continuous_iteratedFDeriv_linOp hcont_A k).add
      (continuous_iteratedFDeriv_extF hP5 hε k hk)
  have hG_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (G p.1) p.2) := fun k hk ↦ by
    change Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F (projIcc a b hab p.1 : ℝ)) p.2)
    exact (hF_iter k hk).comp hproj
  have hcd := contDiff_nonautFlowGlobal hr hG_cont hG_lip hG_smooth hG_iter t s
  have heq : (fun x : Vec n ↦ yFlow A f₀ α ε t s x) =
      fun x : Vec n ↦ ODE.nonautFlowGlobal G s x t := by
    funext x
    rw [yFlow_def,
      ODE.nonautFlowGlobal_eq_nonautFlow hs ht hF_cont.continuousOn hF_lip x,
      ODE.nonautFlowGlobal_eq_nonautFlow hs ht hG_cont.continuousOn (fun τ _ ↦ hG_lip τ) x]
    refine (ODE.eq_nonautFlow_of_hasDerivAt hs hF_cont.continuousOn hF_lip
      (ODE.continuousOn_nonautFlow hs hG_cont.continuousOn (fun τ _ ↦ hG_lip τ) x)
      (ODE.nonautFlow_init G hs x) (fun τ hτ ↦ ?_) ht).symm
    have hd := ODE.hasDerivAt_nonautFlow hs hG_cont.continuousOn (fun u _ ↦ hG_lip u) x hτ
    rwa [show G τ (ODE.nonautFlow G a b s x τ) = F τ (ODE.nonautFlow G a b s x τ) by
      simp [G, projIcc_of_mem hab (Ioo_subset_Icc_self hτ)]] at hd
  rw [heq]
  exact hcd

private lemma isInvertible_inr_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ 1 F) {x₀ : E} {u₀ d : ℝ}
    (hd : HasDerivAt (fun u ↦ F (x₀, u)) d u₀) (hd0 : d ≠ 0) :
    (fderiv ℝ F (x₀, u₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
  have hinr : HasFDerivAt (fun u : ℝ ↦ (x₀, u)) (ContinuousLinearMap.inr ℝ E ℝ) u₀ := by
    refine (((ContinuousLinearMap.inr ℝ E ℝ).hasFDerivAt (x := u₀)).const_add
      (x₀, 0)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    simp
  have hcomp : HasFDerivAt (fun u : ℝ ↦ F (x₀, u))
      (fderiv ℝ F (x₀, u₀) ∘L ContinuousLinearMap.inr ℝ E ℝ) u₀ :=
    ((hF.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp u₀ hinr
  have heq : fderiv ℝ F (x₀, u₀) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d :=
    hcomp.unique hd.hasFDerivAt
  rw [heq]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext_ring
    simp [inv_mul_cancel₀ hd0]
  · apply ContinuousLinearMap.ext_ring
    simp [inv_mul_cancel₀ hd0]

/-! ### 2. $C^1$ Regularity of `yFlow` (Backward), `tauY`, and `tauX` -/

/-- Joint $C^1$ regularity of `(z, u) ↦ yFlow A f₀ α ε 0 u z` on `Vec n × ℝ`. -/
theorem contDiff_one_yFlow_bwd_apply {n r : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {α ε γ₀ : ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r) (hε : 0 < ε) :
    ContDiff ℝ 1 (fun p : Vec n × ℝ ↦ yFlow A f₀ α ε 0 p.2 p.1) := by
  let R : (Vec n × ℝ) × Vec n → Vec n := fun p ↦ yFlow A f₀ α ε p.1.2 0 p.2 - p.1.1
  have hfwd := contDiff_one_yFlow_fwd_apply (α := α) hA hP2 hP5 hr hε
  have hR_cd : ContDiff ℝ 1 R :=
    (hfwd.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).sub
      (contDiff_fst.comp contDiff_fst)
  rw [contDiff_iff_contDiffAt]
  intro ⟨z₀, u₀⟩
  let w₀ : Vec n := yFlow A f₀ α ε 0 u₀ z₀
  have hR0 : R ((z₀, u₀), w₀) = 0 := by
    dsimp [R, w₀]
    rw [yFlow_comp hA hP2 hε u₀ 0 u₀ z₀, yFlow_self, sub_self]
  let G : Vec n → Vec n := fun w ↦ yFlow A f₀ α ε u₀ 0 w
  let H : Vec n → Vec n := fun z ↦ yFlow A f₀ α ε 0 u₀ z
  have hG_cd : ContDiff ℝ 1 G :=
    (contDiff_yFlow_fixed_times hA hP2 hP5 hr hε u₀ 0).of_le (by exact_mod_cast hr)
  have hH_cd : ContDiff ℝ 1 H :=
    (contDiff_yFlow_fixed_times hA hP2 hP5 hr hε 0 u₀).of_le (by exact_mod_cast hr)
  have hR_at : ContDiffAt ℝ 1 R ((z₀, u₀), w₀) := hR_cd.contDiffAt
  have hinr : HasFDerivAt (fun w : Vec n ↦ ((z₀, u₀), w))
      (ContinuousLinearMap.inr ℝ (Vec n × ℝ) (Vec n)) w₀ := by
    refine (((ContinuousLinearMap.inr ℝ (Vec n × ℝ) (Vec n)).hasFDerivAt
      (x := w₀)).const_add ((z₀, u₀), 0)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    simp
  have hG_diff : HasFDerivAt G (fderiv ℝ G w₀) w₀ :=
    (hG_cd.differentiable one_ne_zero w₀).hasFDerivAt
  have hR_part : HasFDerivAt (fun w : Vec n ↦ R ((z₀, u₀), w)) (fderiv ℝ G w₀) w₀ := by
    simpa [R, G] using hG_diff.sub_const z₀
  have hcomp_deriv : fderiv ℝ R ((z₀, u₀), w₀) ∘L ContinuousLinearMap.inr ℝ (Vec n × ℝ) (Vec n) =
      fderiv ℝ G w₀ :=
    (((hR_at.differentiableAt one_ne_zero).hasFDerivAt).comp w₀ hinr).unique hR_part
  have hinv : (fderiv ℝ R ((z₀, u₀), w₀) ∘L
      ContinuousLinearMap.inr ℝ (Vec n × ℝ) (Vec n)).IsInvertible := by
    rw [hcomp_deriv]
    have hH_diff : HasFDerivAt H (fderiv ℝ H z₀) z₀ :=
      (hH_cd.differentiable one_ne_zero z₀).hasFDerivAt
    have hGH : G ∘ H = id := funext fun z ↦ by
      dsimp [G, H]; rw [yFlow_comp hA hP2 hε u₀ 0 u₀ z, yFlow_self]
    have hHG : H ∘ G = id := funext fun w ↦ by
      dsimp [G, H]; rw [yFlow_comp hA hP2 hε 0 u₀ 0 w, yFlow_self]
    have hGw₀ : G w₀ = z₀ := by
      dsimp [G, w₀]; rw [yFlow_comp hA hP2 hε u₀ 0 u₀ z₀, yFlow_self]
    have h1 : fderiv ℝ G w₀ ∘L fderiv ℝ H z₀ = ContinuousLinearMap.id ℝ (Vec n) := by
      have hG_diff' : HasFDerivAt G (fderiv ℝ G w₀) (H z₀) := hG_diff
      have hc := hG_diff'.comp z₀ hH_diff
      rw [hGH] at hc
      exact hc.unique (hasFDerivAt_id z₀)
    have h2 : fderiv ℝ H z₀ ∘L fderiv ℝ G w₀ = ContinuousLinearMap.id ℝ (Vec n) := by
      have hH_diff' : HasFDerivAt H (fderiv ℝ H z₀) (G w₀) := by
        simpa only [hGw₀] using hH_diff
      have hc := hH_diff'.comp w₀ hG_diff
      rw [hHG] at hc
      exact hc.unique (hasFDerivAt_id w₀)
    exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2
  refine (hR_at.contDiffAt_implicitFunction one_ne_zero hinv).congr_of_eventuallyEq ?_
  filter_upwards [hR_at.eventually_apply_implicitFunction one_ne_zero hinv] with p hp
  rw [hR0] at hp
  change yFlow A f₀ α ε p.2 0 (hR_at.implicitFunction one_ne_zero hinv p) - p.1 = 0 at hp
  have hp' : yFlow A f₀ α ε p.2 0 (hR_at.implicitFunction one_ne_zero hinv p) = p.1 :=
    sub_eq_zero.mp hp
  have hinv_p := congrArg (fun y : Vec n ↦ yFlow A f₀ α ε 0 p.2 y) hp'
  simpa only [yFlow_comp hA hP2 hε 0 p.2 0, yFlow_self] using hinv_p.symm

/-- Local $C^1$ regularity of `tauY ... 0` away from `0`. -/
theorem contDiff_one_tauY_zero {n r : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    {η₀ : Vec n} (hη₀ : η₀ ≠ 0) :
    ContDiffAt ℝ 1 (tauY A f₀ α ε δ m 0) η₀ := by
  let F : Vec n × ℝ → ℝ := fun p ↦ lyapJ A α ε δ m p.2 (yFlow A f₀ α ε p.2 0 p.1)
  have hJ := contDiff_one_lyapJ hA.continuous_A.continuousOn hε hphi hδα hm
  have hy := contDiff_one_yFlow_fwd_apply (α := α) hA.continuous_A.continuousOn hP2 hP5 hr hε
  have hF : ContDiff ℝ 1 F := hJ.comp (contDiff_snd.prodMk hy)
  let u₀ : ℝ := tauY A f₀ α ε δ m 0 η₀
  have hF0 : F (η₀, u₀) = 1 := tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm 0 hη₀
  have hd := lyapJ_nonlinear_hasDerivAt hA.continuous_A.continuousOn hP2 hε hphi hδα hm u₀ 0 η₀
  have hdle := lyapJ_nonlinear_deriv_le hA hP2 hf0 hα hε hphi hδα hm u₀ 0 η₀
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hd_neg :
      -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m u₀ (yFlow A f₀ α ε u₀ 0 η₀) -
        ‖yFlow A f₀ α ε u₀ 0 η₀‖ ^ (2 * m) +
        (2 * (m : ℝ)) * ∫ u in Ioi (0 : ℝ),
          Real.exp ((2 * (m : ℝ)) * δ * u) *
            ‖phiExt A α ε (u₀ + u) u₀ (yFlow A f₀ α ε u₀ 0 η₀)‖ ^ (2 * m - 2) *
            inner ℝ (phiExt A α ε (u₀ + u) u₀ (yFlow A f₀ α ε u₀ 0 η₀))
              (phiExt A α ε (u₀ + u) u₀ (extF f₀ ε u₀ (yFlow A f₀ α ε u₀ 0 η₀))) < 0 := by
    have hnn : 0 ≤ ‖yFlow A f₀ α ε u₀ 0 η₀‖ ^ (2 * m) := pow_nonneg (norm_nonneg _) _
    have hJ1 : lyapJ A α ε δ m u₀ (yFlow A f₀ α ε u₀ 0 η₀) = 1 := hF0
    have hrhs : -‖yFlow A f₀ α ε u₀ 0 η₀‖ ^ (2 * m) - 2 * (m : ℝ) *
        (δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) *
        lyapJ A α ε δ m u₀ (yFlow A f₀ α ε u₀ 0 η₀) < 0 := by
      rw [hJ1, mul_one]
      nlinarith
    exact hdle.trans_lt hrhs
  have hinv := isInvertible_inr_of_hasDerivAt hF hd hd_neg.ne
  have hF_at : ContDiffAt ℝ 1 F (η₀, u₀) := hF.contDiffAt
  refine (hF_at.contDiffAt_implicitFunction one_ne_zero hinv).congr_of_eventuallyEq ?_
  filter_upwards [hF_at.eventually_apply_implicitFunction one_ne_zero hinv] with η hη
  rw [hF0] at hη
  exact (tauY_unique hA hP2 hf0 hα hε hphi hδα hm hδm hη).symm

/-- Local $C^1$ regularity of `tauX ... 0` away from `0`. -/
theorem contDiff_one_tauX_zero {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    {ξ₀ : Vec n} (hξ₀ : ξ₀ ≠ 0) :
    ContDiffAt ℝ 1 (tauX A α ε δ m 0) ξ₀ := by
  let F : Vec n × ℝ → ℝ := fun p ↦ lyapJ A α ε δ m p.2 (phiExt A α ε p.2 0 p.1)
  have hJ := contDiff_one_lyapJ hA.continuous_A.continuousOn hε hphi hδα hm
  have hx := contDiff_one_phiExt_left_apply (α := α) hA.continuous_A.continuousOn hε
  have hF : ContDiff ℝ 1 F := hJ.comp (contDiff_snd.prodMk hx)
  let u₀ : ℝ := tauX A α ε δ m 0 ξ₀
  have hF0 : F (ξ₀, u₀) = 1 := tauX_spec hA hα hε hphi hδ0 hδα hm 0 hξ₀
  have hd := lyapJ_linear_hasDerivAt hA.continuous_A.continuousOn hε hphi hδα hm u₀ 0 ξ₀
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hd_neg :
      -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m u₀ (phiExt A α ε u₀ 0 ξ₀) -
        ‖phiExt A α ε u₀ 0 ξ₀‖ ^ (2 * m) < 0 := by
    have hnn : 0 ≤ ‖phiExt A α ε u₀ 0 ξ₀‖ ^ (2 * m) := pow_nonneg (norm_nonneg _) _
    have hJ1 : lyapJ A α ε δ m u₀ (phiExt A α ε u₀ 0 ξ₀) = 1 := hF0
    rw [hJ1, mul_one]
    nlinarith
  have hinv := isInvertible_inr_of_hasDerivAt hF hd hd_neg.ne
  have hF_at : ContDiffAt ℝ 1 F (ξ₀, u₀) := hF.contDiffAt
  refine (hF_at.contDiffAt_implicitFunction one_ne_zero hinv).congr_of_eventuallyEq ?_
  filter_upwards [hF_at.eventually_apply_implicitFunction one_ne_zero hinv] with ξ hξ
  rw [hF0] at hξ
  exact (tauX_unique hA hα hε hphi hδ0 hδα hm hξ).symm

/-! ### 3. Global $C^1$ Regularity of `crossG 0` and `crossH 0` -/

/-- Global $C^1$ regularity of `crossG A f₀ α ε δ m 0` on `Vec n`. -/
theorem contDiff_one_crossG_zero {n r : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    ContDiff ℝ 1 (crossG A f₀ α ε δ m 0) := by
  rw [contDiff_iff_contDiffAt]
  intro η₀
  by_cases hη₀ : η₀ = 0
  · subst hη₀
    obtain ⟨r₀, hr₀, hnear⟩ := crossG_eq_near_zero hA hP2 hf0 hα hε hphi hδα hm hδm
    have hy_cd : ContDiff ℝ 1 (fun η : Vec n ↦ yFlow A f₀ α ε (-ε) 0 η) :=
      (contDiff_yFlow_fixed_times hA.continuous_A.continuousOn hP2 hP5 hr hε (-ε) 0).of_le
        (by exact_mod_cast hr)
    have hcomp_cd : ContDiff ℝ 1
        (fun η : Vec n ↦ phiExt A α ε 0 (-ε) (yFlow A f₀ α ε (-ε) 0 η)) :=
      (phiExt A α ε 0 (-ε)).contDiff.comp hy_cd
    refine hcomp_cd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec n) hr₀] with η hη
    exact hnear η (by simpa [Metric.mem_ball, dist_zero_right] using hη)
  · have hτ : ContDiffAt ℝ 1 (tauY A f₀ α ε δ m 0) η₀ :=
      contDiff_one_tauY_zero hA hP2 hP5 hr hf0 hα hε hphi hδα hm hδm hη₀
    have hy_fwd := contDiff_one_yFlow_fwd_apply (α := α) hA.continuous_A.continuousOn hP2 hP5 hr hε
    have hphi_r := contDiff_one_phiExt_right_apply (α := α) hA.continuous_A.continuousOn hε
    have hyτ : ContDiffAt ℝ 1 (fun η ↦ yFlow A f₀ α ε (tauY A f₀ α ε δ m 0 η) 0 η) η₀ :=
      hy_fwd.contDiffAt.comp η₀ (contDiffAt_id.prodMk hτ)
    have hcomp : ContDiffAt ℝ 1 (fun η ↦ phiExt A α ε 0 (tauY A f₀ α ε δ m 0 η)
        (yFlow A f₀ α ε (tauY A f₀ α ε δ m 0 η) 0 η)) η₀ :=
      hphi_r.contDiffAt.comp η₀ (hyτ.prodMk hτ)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hη₀] with η hη
    exact crossG_of_ne_zero A f₀ α ε δ m 0 hη

/-- Global $C^1$ regularity of `crossH A f₀ α ε δ m 0` on `Vec n`. -/
theorem contDiff_one_crossH_zero {n r : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) :
    ContDiff ℝ 1 (crossH A f₀ α ε δ m 0) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ₀
  by_cases hξ₀ : ξ₀ = 0
  · subst hξ₀
    obtain ⟨r₀, hr₀, hnear⟩ := crossH_eq_near_zero hA hP2 hf0 hα hε hphi hδ0 hδα hm
    have hy_cd : ContDiff ℝ 1 (fun y : Vec n ↦ yFlow A f₀ α ε 0 (-ε) y) :=
      (contDiff_yFlow_fixed_times hA.continuous_A.continuousOn hP2 hP5 hr hε 0 (-ε)).of_le
        (by exact_mod_cast hr)
    have hcomp_cd : ContDiff ℝ 1
        (fun ξ : Vec n ↦ yFlow A f₀ α ε 0 (-ε) (phiExt A α ε (-ε) 0 ξ)) :=
      hy_cd.comp (phiExt A α ε (-ε) 0).contDiff
    refine hcomp_cd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Vec n) hr₀] with ξ hξ
    exact hnear ξ (by simpa [Metric.mem_ball, dist_zero_right] using hξ)
  · have hτ : ContDiffAt ℝ 1 (tauX A α ε δ m 0) ξ₀ :=
      contDiff_one_tauX_zero hA hα hε hphi hδ0 hδα hm hξ₀
    have hphi_l := contDiff_one_phiExt_left_apply (α := α) hA.continuous_A.continuousOn hε
    have hy_bwd := contDiff_one_yFlow_bwd_apply (α := α) hA.continuous_A.continuousOn hP2 hP5 hr hε
    have hxτ : ContDiffAt ℝ 1 (fun ξ ↦ phiExt A α ε (tauX A α ε δ m 0 ξ) 0 ξ) ξ₀ :=
      hphi_l.contDiffAt.comp ξ₀ (contDiffAt_id.prodMk hτ)
    have hcomp : ContDiffAt ℝ 1 (fun ξ ↦ yFlow A f₀ α ε 0 (tauX A α ε δ m 0 ξ)
        (phiExt A α ε (tauX A α ε δ m 0 ξ) 0 ξ)) ξ₀ :=
      hy_bwd.contDiffAt.comp ξ₀ (hxτ.prodMk hτ)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hξ₀] with ξ hξ
    exact crossH_of_ne_zero A f₀ α ε δ m 0 hξ

end Papers.arxiv_2310_09936

end
