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
public import Papers.arxiv_2310_09936.FlowRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $C^1$ Regularity of Extended Flows and Smooth $L^{2m}$ Lyapunov Norm

This module establishes joint $C^1$ regularity in `(x, t)` for the extended linear and nonlinear
flows `phiExt` and `yFlow`, and joint $C^1$ regularity in `(t, z)` for the smooth $L^{2m}$
Lyapunov function `lyapJ`, for Álvaro Castañeda and Fernanda Torres, *A nonautonomous
$C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.contDiff_one_phiExt_right_apply`: joint $C^1$ regularity of
  `(z, u) ↦ phiExt A α ε 0 u z`.
* `Papers.arxiv_2310_09936.contDiff_one_phiExt_left_apply`: joint $C^1$ regularity of
  `(ξ, t) ↦ phiExt A α ε t 0 ξ`.
* `Papers.arxiv_2310_09936.contDiff_one_yFlow_fwd_apply`: joint $C^1$ regularity of
  `(η, t) ↦ yFlow A f₀ α ε t 0 η`.
* `Papers.arxiv_2310_09936.contDiff_one_lyapJ`: joint $C^1$ regularity of
  `(u, z) ↦ lyapJ A α ε δ m u z`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. $C^1$ Regularity of `phiExt` and `yFlow` -/

private lemma linOp_eq_sum_smulRight {n : ℕ} (L : LinOp n) :
    L = ∑ i : Fin n, ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n)
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i))
      (L (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
  calc L v = L (∑ i : Fin n, inner ℝ (b i) v • b i) := by rw [b.sum_repr' v]
    _ = ∑ i : Fin n, inner ℝ (b i) v • L (b i) := by simp [map_sum, map_smul]

private lemma hasDerivAt_phiExt_right_op {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (fun σ ↦ phiExt A α ε 0 σ) (-(phiExt A α ε 0 u ∘L extA A α ε u)) u := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let S : Fin n → Vec n →L[ℝ] LinOp n := fun i ↦
    ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n) (innerSL ℝ (b i))
  have hfun : (fun σ ↦ phiExt A α ε 0 σ) =
      fun σ ↦ ∑ i : Fin n, S i (phiExt A α ε 0 σ (b i)) :=
    funext fun σ ↦ linOp_eq_sum_smulRight (phiExt A α ε 0 σ)
  rw [hfun]
  have hsum : HasDerivAt (fun σ ↦ ∑ i : Fin n, S i (phiExt A α ε 0 σ (b i)))
      (∑ i : Fin n, S i (-(phiExt A α ε 0 u (extA A α ε u (b i))))) u := by
    convert HasDerivAt.sum fun i _ ↦
      (S i).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_phiExt_right (α := α) hA hε 0 u (b i)) using 1
    funext σ; simp
  refine hsum.congr_deriv ?_
  simp only [map_neg, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (linOp_eq_sum_smulRight (phiExt A α ε 0 u ∘L extA A α ε u)).symm

/-- Joint $C^1$ regularity of `(z, u) ↦ phiExt A α ε 0 u z` on `Vec n × ℝ`. -/
theorem contDiff_one_phiExt_right_apply {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) :
    ContDiff ℝ 1 (fun p : Vec n × ℝ ↦ phiExt A α ε 0 p.2 p.1) := by
  have hd := hasDerivAt_phiExt_right_op (α := α) hA hε
  have hcont : Continuous (deriv (fun σ ↦ phiExt A α ε 0 σ)) := by
    rw [show deriv (fun σ ↦ phiExt A α ε 0 σ) = fun u ↦ -(phiExt A α ε 0 u ∘L extA A α ε u)
      from funext fun u ↦ (hd u).deriv]
    exact (((continuous_phiExt (α := α) hA hε).comp
      (continuous_const.prodMk continuous_id)).clm_comp (continuous_extA hA α hε)).neg
  exact ((contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hd u).differentiableAt, hcont⟩).comp
    contDiff_snd).clm_apply contDiff_fst

private lemma contDiff_one_nonautFlowGlobal_local {n r : ℕ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ a b : ℝ, ∃ K_ab : ℝ, 0 ≤ K_ab ∧
      ∀ t ∈ Icc a b, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ K_ab * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (s : ℝ) :
    ContDiff ℝ 1 (fun p : Vec n × ℝ ↦ ODE.nonautFlowGlobal F s p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨x₀, t₀⟩
  let a := min s t₀ - 1; let b := max s t₀ + 1
  have hab : a ≤ b := by linarith [min_le_left s t₀, le_max_left s t₀]
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t₀], by linarith [le_max_left s t₀]⟩
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith [min_le_right s t₀], by linarith [le_max_right s t₀]⟩
  obtain ⟨K_ab, _, hlip⟩ := hF_lip a b
  let G : ℝ → Vec n → Vec n := fun t x ↦ F (projIcc a b hab t) x
  have hproj : Continuous (fun p : ℝ × Vec n ↦ ((projIcc a b hab p.1 : ℝ), p.2)) :=
    ((continuous_subtype_val.comp (continuous_projIcc (h := hab))).comp continuous_fst).prodMk
      continuous_snd
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous (fun p : ℝ × Vec n ↦ Function.uncurry F ((projIcc a b hab p.1 : ℝ), p.2))
    exact hF_cont.comp hproj
  have hG_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖G t x - G t y‖ ≤ K_ab * ‖x - y‖ := fun t x y ↦
    hlip (projIcc a b hab t) (projIcc a b hab t).2 x y
  have hG_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (G p.1) p.2) := fun k hk ↦ by
    change Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (F (projIcc a b hab p.1 : ℝ)) p.2)
    exact (hF_iter k hk).comp hproj
  have hcd_G := contDiff_nonautFlowGlobal_time_space_one hr hG_cont hG_lip
    (fun t ↦ hF_smooth _) hG_iter s
  refine hcd_G.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds Filter.univ_mem (Icc_mem_nhds ht₀.1 ht₀.2)] with ⟨x, t⟩ ⟨_, ht⟩
  rw [ODE.nonautFlowGlobal_eq_nonautFlow hs ht hF_cont.continuousOn hlip x,
    ODE.nonautFlowGlobal_eq_nonautFlow hs ht hG_cont.continuousOn (fun τ _ ↦ hG_lip τ) x]
  refine (ODE.eq_nonautFlow_of_hasDerivAt hs hF_cont.continuousOn hlip
    (ODE.continuousOn_nonautFlow hs hG_cont.continuousOn (fun τ _ ↦ hG_lip τ) x)
    (ODE.nonautFlow_init G hs x) (fun τ hτ ↦ ?_) ht).symm
  have hd := ODE.hasDerivAt_nonautFlow hs hG_cont.continuousOn (fun u _ ↦ hG_lip u) x hτ
  rwa [show G τ (ODE.nonautFlow G a b s x τ) = F τ (ODE.nonautFlow G a b s x τ) by
    simp [G, projIcc_of_mem hab (Ioo_subset_Icc_self hτ)]] at hd

/-- Joint $C^1$ regularity of `(ξ, t) ↦ phiExt A α ε t 0 ξ` on `Vec n × ℝ`. -/
theorem contDiff_one_phiExt_left_apply {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) :
    ContDiff ℝ 1 (fun p : Vec n × ℝ ↦ phiExt A α ε p.2 0 p.1) := by
  rw [show (fun p : Vec n × ℝ ↦ phiExt A α ε p.2 0 p.1) =
      fun p : Vec n × ℝ ↦ ODE.nonautFlowGlobal (fun r x ↦ extA A α ε r x) 0 p.1 p.2
    from funext fun p ↦ by rw [phiExt_apply hA hε, xFlow_def]]
  have hcont_A : Continuous (extA A α ε) := continuous_extA hA α hε
  refine contDiff_one_nonautFlowGlobal_local le_rfl
    ((hcont_A.comp continuous_fst).clm_apply continuous_snd)
    (fun a b ↦ ?_) (fun t ↦ (extA A α ε t).contDiff)
    (fun k _ ↦ continuous_iteratedFDeriv_linOp hcont_A k) 0
  rcases lt_or_ge b a with hab | _
  · exact ⟨0, le_rfl, fun τ hτ ↦ absurd (hτ.1.trans hτ.2) (not_le.mpr hab)⟩
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_A.continuousOn (s := Icc a b)
  exact ⟨max K0 0, le_max_right _ _, fun τ hτ x y ↦ by
    rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hK0 τ hτ).trans (le_max_left _ _)) (norm_nonneg _))⟩

/-- Joint $C^1$ regularity of `(η, t) ↦ yFlow A f₀ α ε t 0 η` on `Vec n × ℝ`. -/
theorem contDiff_one_yFlow_fwd_apply {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {α ε γ₀ : ℝ} {r : ℕ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r) (hε : 0 < ε) :
    ContDiff ℝ 1 (fun p : Vec n × ℝ ↦ yFlow A f₀ α ε p.2 0 p.1) := by
  rw [show (fun p : Vec n × ℝ ↦ yFlow A f₀ α ε p.2 0 p.1) =
      fun p : Vec n × ℝ ↦
        ODE.nonautFlowGlobal (fun t y ↦ extA A α ε t y + extF f₀ ε t y) 0 p.1 p.2
    from funext fun p ↦ yFlow_def A f₀ α ε p.2 0 p.1]
  obtain ⟨hf_cont, hγ₀, hf_lip⟩ := (satisfiesP2_iff f₀ γ₀).mp hP2
  have hcont_A : Continuous (extA A α ε) := continuous_extA hA α hε
  have hcont_F : Continuous (Function.uncurry (fun t y ↦ extA A α ε t y + extF f₀ ε t y)) :=
    ((hcont_A.comp continuous_fst).clm_apply continuous_snd).add
      (continuous_extF hf_cont.continuousOn hε)
  refine contDiff_one_nonautFlowGlobal_local hr hcont_F (fun a b ↦ ?_)
    (fun t ↦ (extA A α ε t).contDiff.add (contDiff_extF hP5 ε t)) (fun k hk ↦ ?_) 0
  · rcases lt_or_ge b a with hab | _
    · exact ⟨0, le_rfl, fun τ hτ ↦ absurd (hτ.1.trans hτ.2) (not_le.mpr hab)⟩
    obtain ⟨K0, hK0⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn hcont_A.continuousOn (s := Icc a b)
    refine ⟨max K0 0 + γ₀, add_nonneg (le_max_right _ _) hγ₀, fun τ hτ y₁ y₂ ↦ ?_⟩
    rw [show (extA A α ε τ y₁ + extF f₀ ε τ y₁) - (extA A α ε τ y₂ + extF f₀ ε τ y₂) =
        extA A α ε τ (y₁ - y₂) + (extF f₀ ε τ y₁ - extF f₀ ε τ y₂) by
      simp only [map_sub]; abel]
    have h1 : ‖extA A α ε τ (y₁ - y₂)‖ ≤ max K0 0 * ‖y₁ - y₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hK0 τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
    exact (norm_add_le _ _).trans
      ((add_le_add h1 (norm_extF_sub_le hγ₀ hf_lip ε τ y₁ y₂)).trans_eq (by ring))
  · have heq : (fun p : ℝ × Vec n ↦
          iteratedFDeriv ℝ k (fun y ↦ extA A α ε p.1 y + extF f₀ ε p.1 y) p.2) =
        fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (fun y ↦ extA A α ε p.1 y) p.2 +
          iteratedFDeriv ℝ k (extF f₀ ε p.1) p.2 := by
      funext p
      have hcd : ContDiffAt ℝ k (extF f₀ ε p.1) p.2 :=
        ((contDiff_extF hP5 ε p.1).of_le (by exact_mod_cast hk)).contDiffAt
      exact iteratedFDeriv_add_apply (extA A α ε p.1).contDiff.contDiffAt hcd
    rw [heq]
    exact (continuous_iteratedFDeriv_linOp hcont_A k).add
      (continuous_iteratedFDeriv_extF hP5 hε k hk)

/-! ### 2. $C^1$ Regularity of `lyapJ` -/

private noncomputable def lyapIntegrand {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ)
    (v : ℝ) (w : Vec n) : ℝ :=
  Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 w‖ ^ (2 * m)

private noncomputable def lyapIntegrandDeriv {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ)
    (v : ℝ) (w : Vec n) : Vec n →L[ℝ] ℝ :=
  (2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v 0 w‖ ^ (2 * m - 2)) •
    ((innerSL ℝ (phiExt A α ε v 0 w)).comp (phiExt A α ε v 0))

private lemma continuous_lyapIntegrand {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ) :
    Continuous (Function.uncurry (lyapIntegrand A α ε δ m)) := by
  have hphi : Continuous (fun p : ℝ × Vec n ↦ phiExt A α ε p.1 0 p.2) :=
    ((continuous_phiExt (α := α) hA hε).comp (continuous_fst.prodMk continuous_const)).clm_apply
      continuous_snd
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hphi.norm.pow (2 * m))

private lemma continuous_lyapIntegrandDeriv {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ) :
    Continuous (Function.uncurry (lyapIntegrandDeriv A α ε δ m)) := by
  have hL : Continuous (fun v : ℝ ↦ phiExt A α ε v 0) :=
    (continuous_phiExt (α := α) hA hε).comp (continuous_id.prodMk continuous_const)
  have hphi : Continuous (fun p : ℝ × Vec n ↦ phiExt A α ε p.1 0 p.2) :=
    (hL.comp continuous_fst).clm_apply continuous_snd
  have hscal : Continuous (fun p : ℝ × Vec n ↦
      2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * p.1) *
        ‖phiExt A α ε p.1 0 p.2‖ ^ (2 * m - 2)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      (hphi.norm.pow (2 * m - 2))
  exact hscal.smul (((innerSL ℝ).continuous.comp hphi).clm_comp (hL.comp continuous_fst))

private lemma hasFDerivAt_lyapIntegrand {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) {m : ℕ}
    (v : ℝ) (w : Vec n) :
    HasFDerivAt (lyapIntegrand A α ε δ m v) (lyapIntegrandDeriv A α ε δ m v w) w := by
  let L : LinOp n := phiExt A α ε v 0
  have hpow2 : (‖L w‖ ^ 2) ^ (m - 1) = ‖L w‖ ^ (2 * m - 2) := by
    rw [← pow_mul]; congr 1; omega
  have hfun : (fun x : Vec n ↦ Real.exp ((2 * (m : ℝ)) * δ * v) * (‖L x‖ ^ 2) ^ m) =
      lyapIntegrand A α ε δ m v := by
    ext x; simp [lyapIntegrand, L, ← pow_mul]
  rw [← hfun]
  refine (((L.hasFDerivAt (x := w)).norm_sq.pow m).const_mul
    (Real.exp ((2 * (m : ℝ)) * δ * v))).congr_fderiv ?_
  ext h
  simp only [lyapIntegrandDeriv, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, hpow2, L]
  ring

private lemma norm_lyapIntegrandDeriv_dom {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hm : 1 ≤ m) {v : ℝ} (hv : 0 ≤ v) {w w₀ : Vec n} (hw : w ∈ Metric.ball w₀ 1) :
    ‖lyapIntegrandDeriv A α ε δ m v w‖ ≤
      (2 * (m : ℝ) * K_ext ^ (2 * m) * (‖w₀‖ + 1) ^ (2 * m - 1)) *
        Real.exp (-(2 * (m : ℝ) * (α - δ)) * v) := by
  let L : LinOp n := phiExt A α ε v 0
  have hK : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  have hL_le : ‖L‖ ≤ K_ext * Real.exp (-α * v) := by
    simpa only [sub_zero] using hphi v 0 hv
  have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
    have := Metric.mem_ball.mp hw; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le w w₀]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hpow1 : ‖L w‖ ^ (2 * m - 2) * ‖L w‖ = ‖L w‖ ^ (2 * m - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hpow2 : ‖L‖ ^ (2 * m - 1) * ‖L‖ = ‖L‖ ^ (2 * m) :=
    pow_sub_one_mul_self (by omega : 1 ≤ 2 * m)
  have hL_pow : ‖L‖ ^ (2 * m) ≤ K_ext ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * α * v)) :=
    (pow_le_pow_left₀ (norm_nonneg _) hL_le (2 * m)).trans_eq (exp_neg_mul_pow_2m K_ext α v m)
  have h1 : ‖lyapIntegrandDeriv A α ε δ m v w h‖ =
      2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖L w‖ ^ (2 * m - 2) *
        |inner ℝ (L w) (L h)| := by
    simp only [lyapIntegrandDeriv, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _), L]
  calc ‖lyapIntegrandDeriv A α ε δ m v w h‖
      ≤ 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖L w‖ ^ (2 * m - 2) *
          (‖L w‖ * ‖L h‖) := h1 ▸ by gcongr; exact abs_real_inner_le_norm _ _
    _ = 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖L w‖ ^ (2 * m - 1) * ‖L h‖ := by
        rw [mul_assoc (2 * (m : ℝ) * Real.exp _), ← mul_assoc (‖L w‖ ^ _), hpow1, ← mul_assoc]
    _ ≤ 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * (‖L‖ * ‖w‖) ^ (2 * m - 1) *
          (‖L‖ * ‖h‖) := by gcongr <;> exact L.le_opNorm _
    _ = 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) * ‖L‖ ^ (2 * m) *
          ‖w‖ ^ (2 * m - 1) * ‖h‖ := by rw [mul_pow, ← hpow2]; ring
    _ ≤ 2 * (m : ℝ) * Real.exp ((2 * (m : ℝ)) * δ * v) *
          (K_ext ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * α * v))) *
          (‖w₀‖ + 1) ^ (2 * m - 1) * ‖h‖ := by gcongr
    _ = (2 * (m : ℝ) * K_ext ^ (2 * m) * (‖w₀‖ + 1) ^ (2 * m - 1)) *
          (Real.exp ((2 * (m : ℝ)) * δ * v) * Real.exp (-(2 * (m : ℝ) * α * v))) * ‖h‖ := by
        ring
    _ = (2 * (m : ℝ) * K_ext ^ (2 * m) * (‖w₀‖ + 1) ^ (2 * m - 1)) *
          Real.exp (-(2 * (m : ℝ) * (α - δ)) * v) * ‖h‖ := by
        rw [← Real.exp_add]; congr 3; ring

private lemma integrableOn_lyapIntegrand_Ioi {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ}
    {m : ℕ} (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (a : ℝ) (w : Vec n) :
    IntegrableOn (fun v ↦ lyapIntegrand A α ε δ m v w) (Ioi a) := by
  refine integrableOn_Ioi_shift_left (t := a) ?_
  have hshift : (fun u : ℝ ↦ lyapIntegrand A α ε δ m (a + u) w) = fun u : ℝ ↦
      Real.exp ((2 * (m : ℝ)) * δ * a) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
        ‖phiExt A α ε (a + u) a (phiExt A α ε a 0 w)‖ ^ (2 * m)) := by
    ext u
    have hcomp : phiExt A α ε (a + u) 0 w = phiExt A α ε (a + u) a (phiExt A α ε a 0 w) := by
      simpa [ContinuousLinearMap.comp_apply] using
        (congr_arg (fun L : LinOp n ↦ L w) (phiExt_comp (α := α) hA hε (a + u) a 0)).symm
    have hexp : Real.exp ((2 * (m : ℝ)) * δ * (a + u)) =
        Real.exp ((2 * (m : ℝ)) * δ * a) * Real.exp ((2 * (m : ℝ)) * δ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [lyapIntegrand]; rw [hcomp, hexp]; ring
  rw [hshift]
  exact (lyapJ_integrableOn hA hε hphi hδα hm a (phiExt A α ε a 0 w)).const_mul _

private lemma contDiff_one_lyapTailZero {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) :
    ContDiff ℝ 1 (fun w : Vec n ↦ ∫ v in Ioi (0 : ℝ), lyapIntegrand A α ε δ m v w) := by
  let I₀ : Vec n → ℝ := fun w ↦ ∫ v in Ioi (0 : ℝ), lyapIntegrand A α ε δ m v w
  let I₀' : Vec n → Vec n →L[ℝ] ℝ := fun w ↦
    ∫ v in Ioi (0 : ℝ), lyapIntegrandDeriv A α ε δ m v w
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by have := sub_pos.mpr hδα; nlinarith
  have hg_cont : ∀ w : Vec n, Continuous (fun v ↦ lyapIntegrand A α ε δ m v w) := fun w ↦
    (continuous_lyapIntegrand hA α hε δ m).comp (continuous_id.prodMk continuous_const)
  have hD_cont : ∀ w : Vec n, Continuous (fun v ↦ lyapIntegrandDeriv A α ε δ m v w) := fun w ↦
    (continuous_lyapIntegrandDeriv hA α hε δ m).comp (continuous_id.prodMk continuous_const)
  have hHas : ∀ w₀ : Vec n, HasFDerivAt I₀ (I₀' w₀) w₀ := fun w₀ ↦ by
    let C := 2 * (m : ℝ) * K_ext ^ (2 * m) * (‖w₀‖ + 1) ^ (2 * m - 1)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds w₀ zero_lt_one)
      (Eventually.of_forall fun w ↦ (hg_cont w).aestronglyMeasurable)
      ((lyapJ_integrableOn hA hε hphi hδα hm 0 w₀).congr_fun
        (fun u _ ↦ by simp [lyapIntegrand]) measurableSet_Ioi)
      (hD_cont w₀).aestronglyMeasurable ?_ (integrableOn_exp_neg_const_Ioi ha_neg C)
      (ae_of_all _ fun v w _ ↦ hasFDerivAt_lyapIntegrand A α ε δ v w)
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun v (hv : 0 < v) w hw ↦ norm_lyapIntegrandDeriv_dom hphi hm hv.le hw
  have hcont : Continuous I₀' := by
    rw [continuous_iff_continuousAt]
    intro w₀
    let C := 2 * (m : ℝ) * K_ext ^ (2 * m) * (‖w₀‖ + 1) ^ (2 * m - 1)
    refine continuousAt_of_dominated (Eventually.of_forall fun w ↦ (hD_cont w).aestronglyMeasurable)
      ?_ (integrableOn_exp_neg_const_Ioi ha_neg C) (ae_of_all _ fun v ↦
        ((continuous_lyapIntegrandDeriv hA α hε δ m).comp
          (continuous_const.prodMk continuous_id)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w hw
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun v (hv : 0 < v) ↦ norm_lyapIntegrandDeriv_dom hphi hm hv.le hw
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun w ↦ (hHas w).differentiableAt,
    (show fderiv ℝ I₀ = I₀' from funext fun w ↦ (hHas w).fderiv) ▸ hcont⟩

private lemma exists_bound_lyapDeriv_Icc {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ)
    (a b : ℝ) (w₀ : Vec n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ Icc a b, ∀ w ∈ Metric.closedBall w₀ 1,
      ‖lyapIntegrandDeriv A α ε δ m v w‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod (isCompact_closedBall w₀ 1)).exists_bound_of_continuousOn
    (continuous_lyapIntegrandDeriv hA α hε δ m).continuousOn (s :=
      Icc a b ×ˢ Metric.closedBall w₀ 1)
  exact ⟨max B₀ 0, le_max_right _ _, fun v hv w hw ↦ (hB₀ (v, w) ⟨hv, hw⟩).trans (le_max_left _ _)⟩

private lemma hasFDerivAt_lyapInterval_space {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ)
    (u₀ : ℝ) (w₀ : Vec n) :
    HasFDerivAt (fun w : Vec n ↦ ∫ v in (0 : ℝ)..u₀, lyapIntegrand A α ε δ m v w)
      (∫ v in (0 : ℝ)..u₀, lyapIntegrandDeriv A α ε δ m v w₀) w₀ := by
  have hg_cont : ∀ w : Vec n, Continuous (fun v ↦ lyapIntegrand A α ε δ m v w) := fun w ↦
    (continuous_lyapIntegrand hA α hε δ m).comp (continuous_id.prodMk continuous_const)
  have hD_cont := continuous_lyapIntegrandDeriv hA α hε δ m
  obtain ⟨B, _, hB⟩ := exists_bound_lyapDeriv_Icc hA α hε δ m (min 0 u₀) (max 0 u₀) w₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w ↦ (hg_cont w).aestronglyMeasurable)
    ((hg_cont w₀).intervalIntegrable 0 u₀)
    ((hD_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_
    (intervalIntegrable_const (c := B))
    (ae_of_all _ fun v w _ ↦ hasFDerivAt_lyapIntegrand A α ε δ v w)
  rw [ae_restrict_iff' measurableSet_uIoc]
  exact ae_of_all _ fun v hv w hw ↦ hB v (uIoc_subset_uIcc hv) w (Metric.ball_subset_closedBall hw)

private lemma continuous_lyapInterval_spaceDeriv {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ) :
    Continuous (fun p : ℝ × Vec n ↦ ∫ v in (0 : ℝ)..p.1, lyapIntegrandDeriv A α ε δ m v p.2) := by
  let D := lyapIntegrandDeriv A α ε δ m
  have hD_cont := continuous_lyapIntegrandDeriv hA α hε δ m
  rw [continuous_iff_continuousAt]
  intro ⟨u₀, w₀⟩
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨B', _, hB'⟩ := exists_bound_lyapDeriv_Icc hA α hε δ m (min 0 u₀) (max 0 u₀) w₀
  have hc_w : ContinuousAt (fun w : Vec n ↦ ∫ v in (0 : ℝ)..u₀, D v w) w₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B')
      (Eventually.of_forall fun w ↦
        (hD_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ?_ (intervalIntegrable_const (c := B')) (ae_of_all _ fun v _ ↦
        (hD_cont.comp (continuous_const.prodMk continuous_id)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w hw
    exact ae_of_all _ fun v hv ↦ hB' v (uIoc_subset_uIcc hv) w (Metric.ball_subset_closedBall hw)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc_w (η / 2) (half_pos hη)
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_lyapDeriv_Icc hA α hε δ m (u₀ - 1) (u₀ + 1) w₀
  let δ₂ : ℝ := min 1 (η / (2 * (B + 1)))
  have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {p} hp ↦ ?_⟩
  rcases p with ⟨u, w⟩
  have hpw : dist w w₀ < δ₁ :=
    (le_max_right (dist u u₀) (dist w w₀)).trans_lt (hp.trans_le (min_le_left _ _))
  have hp2 : dist (u, w) (u₀, w₀) < δ₂ := hp.trans_le (min_le_right _ _)
  have hu1 : dist u u₀ < 1 :=
    (le_max_left (dist u u₀) (dist w w₀)).trans_lt (hp2.trans_le (min_le_left _ _))
  have hw1 : dist w w₀ < 1 :=
    (le_max_right (dist u u₀) (dist w w₀)).trans_lt (hp2.trans_le (min_le_left _ _))
  have hu_le : |u - u₀| ≤ η / (2 * (B + 1)) := by
    rw [← Real.dist_eq]
    exact ((le_max_left (dist u u₀) (dist w w₀)).trans_lt (hp2.trans_le (min_le_right _ _))).le
  have hci : ∀ a b : ℝ, IntervalIntegrable (fun v ↦ D v w) volume a b := fun a b ↦
    (hD_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hsplit : (∫ v in (0 : ℝ)..u, D v w) - (∫ v in (0 : ℝ)..u₀, D v w₀) =
      (∫ v in u₀..u, D v w) + ((∫ v in (0 : ℝ)..u₀, D v w) - (∫ v in (0 : ℝ)..u₀, D v w₀)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 u₀) (hci u₀ u)]; abel
  have hu_Icc : u ∈ Icc (u₀ - 1) (u₀ + 1) := by
    rw [Real.dist_eq, abs_lt] at hu1; exact ⟨by linarith, by linarith⟩
  have hterm1 : ‖∫ v in u₀..u, D v w‖ ≤ η / 2 := by
    have hpt : ∀ v ∈ uIoc u₀ u, ‖D v w‖ ≤ B := fun v hv ↦
      hB v (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hu_Icc (uIoc_subset_uIcc hv))
        w (Metric.ball_subset_closedBall (Metric.mem_ball.mpr hw1))
    calc ‖∫ v in u₀..u, D v w‖ ≤ B * |u - u₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ B * (η / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hu_le hB_nn
      _ = (η / 2) * (B / (B + 1)) := by field_simp
      _ ≤ (η / 2) * 1 := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
      _ = η / 2 := mul_one _
  have hterm2 : ‖(∫ v in (0 : ℝ)..u₀, D v w) - (∫ v in (0 : ℝ)..u₀, D v w₀)‖ < η / 2 := by
    rw [← dist_eq_norm]; exact h1 hpw
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hterm1 hterm2).trans_eq (add_halves η))

private lemma hasFDerivAt_lyapInterval_rem {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ)
    (u₀ : ℝ) (w₀ : Vec n) :
    HasFDerivAt (fun p : ℝ × Vec n ↦
      ∫ v in u₀..p.1, (lyapIntegrand A α ε δ m v p.2 - lyapIntegrand A α ε δ m v w₀))
      (0 : ℝ × Vec n →L[ℝ] ℝ) (u₀, w₀) := by
  let g := lyapIntegrand A α ε δ m
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_lyapDeriv_Icc hA α hε δ m (u₀ - 1) (u₀ + 1) w₀
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.mem_nhds_iff.mpr ⟨min 1 (c / (B + 1)), lt_min zero_lt_one (by positivity),
    fun ⟨u, w⟩ hp ↦ ?_⟩
  have hu1 : dist u u₀ < 1 :=
    (le_max_left (dist u u₀) (dist w w₀)).trans_lt
      ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _))
  have hw1 : dist w w₀ < 1 :=
    (le_max_right (dist u u₀) (dist w w₀)).trans_lt
      ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _))
  have hw_c : ‖w - w₀‖ ≤ c / (B + 1) := by
    rw [← dist_eq_norm]
    exact ((le_max_right (dist u u₀) (dist w w₀)).trans_lt
      ((Metric.mem_ball.mp hp).trans_le (min_le_right _ _))).le
  have hu_Icc : u ∈ Icc (u₀ - 1) (u₀ + 1) := by
    rw [Real.dist_eq, abs_lt] at hu1; exact ⟨by linarith, by linarith⟩
  have hpt : ∀ v ∈ uIoc u₀ u, ‖g v w - g v w₀‖ ≤ B * ‖w - w₀‖ := fun v hv ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hasFDerivAt_lyapIntegrand A α ε δ v y).differentiableAt)
      (fun y hy ↦ by
        rw [(hasFDerivAt_lyapIntegrand A α ε δ v y).fderiv]
        exact hB v (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hu_Icc (uIoc_subset_uIcc hv)) y hy)
      (convex_closedBall w₀ 1) (Metric.mem_closedBall_self zero_le_one)
      (Metric.ball_subset_closedBall (Metric.mem_ball.mpr hw1))
  have hu_norm : |u - u₀| ≤ ‖(u, w) - (u₀, w₀)‖ :=
    (Real.norm_eq_abs (u - u₀)).symm.trans_le (norm_fst_le ((u, w) - (u₀, w₀)))
  simp only [intervalIntegral.integral_same, sub_zero, zero_apply]
  calc ‖∫ v in u₀..u, (g v w - g v w₀)‖
      ≤ (B * ‖w - w₀‖) * |u - u₀| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ ≤ (B * (c / (B + 1))) * ‖(u, w) - (u₀, w₀)‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw_c hB_nn) hu_norm (abs_nonneg _)
          (mul_nonneg hB_nn (by positivity))
    _ ≤ c * ‖(u, w) - (u₀, w₀)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc B * (c / (B + 1)) = c * (B / (B + 1)) := by field_simp
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) hc.le
          _ = c := mul_one c

private lemma hasFDerivAt_lyapInterval {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ)
    (p₀ : ℝ × Vec n) :
    HasFDerivAt (fun p : ℝ × Vec n ↦ ∫ v in (0 : ℝ)..p.1, lyapIntegrand A α ε δ m v p.2)
      ((lyapIntegrand A α ε δ m p₀.1 p₀.2) • ContinuousLinearMap.fst ℝ ℝ (Vec n) +
        (∫ v in (0 : ℝ)..p₀.1, lyapIntegrandDeriv A α ε δ m v p₀.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec n))) p₀ := by
  rcases p₀ with ⟨u₀, w₀⟩
  let g := lyapIntegrand A α ε δ m
  have hg_cont : Continuous (Function.uncurry g) := continuous_lyapIntegrand hA α hε δ m
  have h1 : HasFDerivAt (fun p : ℝ × Vec n ↦ ∫ v in u₀..p.1, g v w₀)
      ((g u₀ w₀) • ContinuousLinearMap.fst ℝ ℝ (Vec n)) (u₀, w₀) := by
    have hc : Continuous (fun v ↦ g v w₀) := hg_cont.comp (continuous_id.prodMk continuous_const)
    have hftc : HasDerivAt (fun u ↦ ∫ v in u₀..u, g v w₀) (g u₀ w₀) u₀ :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable u₀ u₀)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    change HasFDerivAt ((fun u ↦ ∫ v in u₀..u, g v w₀) ∘
      ContinuousLinearMap.fst ℝ ℝ (Vec n)) _ (u₀, w₀)
    refine (hftc.hasFDerivAt.comp (u₀, w₀)
      (ContinuousLinearMap.fst ℝ ℝ (Vec n)).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p ↦ by simp [smul_eq_mul, mul_comm]
  have h2 : HasFDerivAt (fun p : ℝ × Vec n ↦ ∫ v in (0 : ℝ)..u₀, g v p.2)
      ((∫ v in (0 : ℝ)..u₀, lyapIntegrandDeriv A α ε δ m v w₀).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec n))) (u₀, w₀) := by
    change HasFDerivAt ((fun w ↦ ∫ v in (0 : ℝ)..u₀, g v w) ∘
      ContinuousLinearMap.snd ℝ ℝ (Vec n)) _ (u₀, w₀)
    exact (hasFDerivAt_lyapInterval_space hA α hε δ m u₀ w₀).comp (u₀, w₀)
      (ContinuousLinearMap.snd ℝ ℝ (Vec n)).hasFDerivAt
  have h3 := hasFDerivAt_lyapInterval_rem hA α hε δ m u₀ w₀
  have hsum : (fun p : ℝ × Vec n ↦ ∫ v in (0 : ℝ)..p.1, g v p.2) =
      fun p : ℝ × Vec n ↦ (∫ v in u₀..p.1, g v w₀) + (∫ v in (0 : ℝ)..u₀, g v p.2) +
        (∫ v in u₀..p.1, (g v p.2 - g v w₀)) := by
    ext ⟨u, w⟩
    have hci : ∀ a b : ℝ, ∀ y : Vec n, IntervalIntegrable (fun v ↦ g v y) volume a b := fun a b y ↦
      (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    rw [intervalIntegral.integral_sub (hci u₀ u w) (hci u₀ u w₀),
      ← intervalIntegral.integral_add_adjacent_intervals (hci 0 u₀ w) (hci u₀ u w)]
    ring
  rw [hsum]
  exact ((h1.add h2).add h3).congr_fderiv (by simp [g])

private lemma contDiff_one_lyapInterval {n : ℕ} {A : ℝ → LinOp n}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (m : ℕ) :
    ContDiff ℝ 1
      (fun p : ℝ × Vec n ↦ ∫ v in (0 : ℝ)..p.1, lyapIntegrand A α ε δ m v p.2) := by
  let L : ℝ × Vec n → ℝ × Vec n →L[ℝ] ℝ := fun p ↦
    (lyapIntegrand A α ε δ m p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ (Vec n) +
      (∫ v in (0 : ℝ)..p.1, lyapIntegrandDeriv A α ε δ m v p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec n))
  have hHas := hasFDerivAt_lyapInterval hA α hε δ m
  have hL_cont : Continuous L :=
    ((continuous_lyapIntegrand hA α hε δ m).smul continuous_const).add
      ((continuous_lyapInterval_spaceDeriv hA α hε δ m).clm_comp continuous_const)
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun p ↦ (hHas p).differentiableAt,
    (show fderiv ℝ (fun q : ℝ × Vec n ↦ ∫ v in (0 : ℝ)..q.1, lyapIntegrand A α ε δ m v q.2) =
      L from funext fun p ↦ (hHas p).fderiv) ▸ hL_cont⟩

/-- Joint $C^1$ regularity of `(u, z) ↦ lyapJ A α ε δ m u z` on `ℝ × Vec n`. -/
theorem contDiff_one_lyapJ {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) :
    ContDiff ℝ 1 (fun p : ℝ × Vec n ↦ lyapJ A α ε δ m p.1 p.2) := by
  let I₀ : Vec n → ℝ := fun w ↦ ∫ v in Ioi (0 : ℝ), lyapIntegrand A α ε δ m v w
  let ψ : ℝ × Vec n → ℝ := fun q ↦ ∫ v in (0 : ℝ)..q.1, lyapIntegrand A α ε δ m v q.2
  have hI₀ : ContDiff ℝ 1 I₀ := contDiff_one_lyapTailZero hA hε hphi hδα hm
  have hψ : ContDiff ℝ 1 ψ := contDiff_one_lyapInterval hA α hε δ m
  have hw : ContDiff ℝ 1 (fun p : ℝ × Vec n ↦ phiExt A α ε 0 p.1 p.2) :=
    (contDiff_one_phiExt_right_apply hA hε).comp (contDiff_snd.prodMk contDiff_fst)
  have hexp : ContDiff ℝ 1 (fun p : ℝ × Vec n ↦ Real.exp (-(2 * (m : ℝ)) * δ * p.1)) :=
    ((contDiff_const.mul contDiff_fst).exp).of_le le_top
  have hrew : (fun p : ℝ × Vec n ↦ lyapJ A α ε δ m p.1 p.2) = fun p : ℝ × Vec n ↦
      Real.exp (-(2 * (m : ℝ)) * δ * p.1) *
        (I₀ (phiExt A α ε 0 p.1 p.2) - ψ (p.1, phiExt A α ε 0 p.1 p.2)) := by
    ext ⟨u, z⟩
    rw [lyapJ_eq_tail_Ioi hA hε δ m u z]
    congr 1
    set w := phiExt A α ε 0 u z
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi'
      (integrableOn_lyapIntegrand_Ioi hA hε hphi hδα hm 0 w)
      (integrableOn_lyapIntegrand_Ioi hA hε hphi hδα hm u w)
    change ∫ v in Ioi u, lyapIntegrand A α ε δ m v w = I₀ w - ψ (u, w)
    linarith
  rw [hrew]
  exact hexp.mul ((hI₀.comp hw).sub (hψ.comp (contDiff_fst.prodMk hw)))

end Papers.arxiv_2310_09936

end
