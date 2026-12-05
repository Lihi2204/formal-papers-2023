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

public import Papers.arxiv_2310_09936.FlowRegularity
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Backward and Path-Composition `C^r` Regularity of Nonautonomous Flows

This module establishes `C^r` Nemytskii path composition and `C^r` backward/inverse-flow
regularity `η ↦ (t ↦ ODE.nonautFlowGlobal F t η s)` via the implicit function theorem for
Section 5 of Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence
involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`), using only standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.contDiff_path_comp` and
  `Papers.arxiv_2310_09936.continuous_iteratedFDeriv_path_comp`: `C^r` path composition and joint
  continuity of its spatial derivatives up to order `r`.
* `Papers.arxiv_2310_09936.contDiff_nonautFlowGlobal_bwd_path` and
  `Papers.arxiv_2310_09936.continuous_iteratedFDeriv_nonautFlowGlobal_bwd`: `C^r` inverse-path
  regularity `η ↦ (t ↦ ODE.nonautFlowGlobal F t η s)` and joint continuity of its spatial
  derivatives up to order `r`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Nonautonomous Nemytskii (superposition) operator `γ ↦ (t ↦ P t (γ t))` on `C(K, E)`. -/
private noncomputable def nemytskii {K E F : Type*} [TopologicalSpace K]
    [TopologicalSpace E] [TopologicalSpace F]
    (P : K → E → F) (hP : Continuous (Function.uncurry P)) (γ : C(K, E)) : C(K, F) :=
  ⟨fun t ↦ P t (γ t), hP.comp (continuous_id.prodMk γ.continuous)⟩

private lemma continuous_nemytskii {K E F : Type*} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : K → E → F) (hP : Continuous (Function.uncurry P)) :
    Continuous (nemytskii P hP) := by
  rw [continuous_iff_continuousAt]
  intro γ
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (Function.uncurry P)
      (fun _ _ ↦ hP.continuousAt) (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [Metric.ball_mem_nhds γ hδ] with h hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_)
    (half_lt_self hε)
  have hpair : dist (t, γ t) (t, h t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hlt : dist (P t (γ t)) (P t (h t)) < ε / 2 := hd hpair (mem_range_self t)
  rw [dist_comm, dist_eq_norm] at hlt
  exact hlt.le

private lemma hasFDerivAt_nemytskii {K E F : Type*} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : K → E → F) (hP_cont : Continuous (Function.uncurry P))
    (hP_diff : ∀ t : K, Differentiable ℝ (P t))
    (hP_fderiv : Continuous (fun p : K × E ↦ fderiv ℝ (P p.1) p.2)) (γ : C(K, E)) :
    HasFDerivAt (nemytskii P hP_cont)
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (P t) (γ t),
          hP_fderiv.comp (continuous_id.prodMk γ.continuous)⟩) γ := by
  let DP : K × E → E →L[ℝ] F := fun p ↦ fderiv ℝ (P p.1) p.2
  have hcomp : IsCompact (range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt DP
      (fun _ _ ↦ hP_fderiv.continuousAt) (Metric.dist_mem_uniformity hc)
  filter_upwards [Metric.ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbound : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (P t) z - fderiv ℝ (P t) (γ t)‖ ≤ c := by
    intro z hz
    have hseg : dist z (γ t) < δ := by
      simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
        (by simpa only [dist_eq_norm] using hpoint)
    have hpair : dist (t, γ t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hseg
    have hlt : dist (DP (t, γ t)) (DP (t, z)) < c := hd hpair (mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  simp only [ContinuousMap.sub_apply, nemytskii, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ (hP_diff t z)) hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

private lemma contDiff_nemytskii_nat_max.{u₁, u₂, u₃} {K : Type u₁} [MetricSpace K]
    [CompactSpace K] {E : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {F : Type (max u₂ u₃)} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (P : K → E → F) (hP_cont : Continuous (Function.uncurry P))
      (_hP_smooth : ∀ t : K, ContDiff ℝ m (P t))
      (_hP_iter : ∀ k ≤ m, Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (P p.1) p.2)),
      ContDiff ℝ m (nemytskii P hP_cont) := by
  intro m
  induction m with
  | zero =>
    intro F _ _ P hP_cont _ _
    exact contDiff_zero.mpr (continuous_nemytskii P hP_cont)
  | succ m ih =>
    intro F _ _ P hP_cont hP_smooth hP_iter
    have hP_fderiv_cont := continuous_fderiv_of_iter1 (hP_iter 1 (Nat.succ_le_succ (Nat.zero_le m)))
    have hP'_iter : ∀ k ≤ m,
        Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (P p.1) x) p.2) := by
      intro k hk
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (P p.1) x) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ (k + 1) (P p.1) p.2) := by
        ext p
        simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp
        (hP_iter (k + 1) (Nat.succ_le_succ hk))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ ↦ ContinuousMap.applyContinuousLinearMap
        (nemytskii (fun t x ↦ fderiv ℝ (P t) x) hP_fderiv_cont γ),
      (ContinuousMap.applyContinuousLinearMap (K := K) (E := E) (F := F) (𝕜 := ℝ)).contDiff.comp
        (ih (fun t x ↦ fderiv ℝ (P t) x) hP_fderiv_cont
          (fun t ↦ (hP_smooth t).fderiv_right (m := m) (by exact_mod_cast le_rfl)) hP'_iter),
      fun γ ↦ hasFDerivAt_nemytskii P hP_cont
        (fun t ↦ (hP_smooth t).differentiable (by simp)) hP_fderiv_cont γ⟩

private lemma contDiff_nemytskii_nat.{u₁, u₂, u₃} {K : Type u₁} [MetricSpace K]
    [CompactSpace K] {E : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {F : Type u₃} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : K → E → F) (hP_cont : Continuous (Function.uncurry P))
    (hP_smooth : ∀ t : K, ContDiff ℝ m (P t))
    (hP_iter : ∀ k ≤ m, Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (P p.1) p.2)) :
    ContDiff ℝ m (nemytskii P hP_cont) := by
  cases m with
  | zero => exact contDiff_zero.mpr (continuous_nemytskii P hP_cont)
  | succ m =>
    have hP_fderiv_cont := continuous_fderiv_of_iter1 (hP_iter 1 (Nat.succ_le_succ (Nat.zero_le m)))
    have hP'_iter : ∀ k ≤ m,
        Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (P p.1) x) p.2) := by
      intro k hk
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (P p.1) x) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ (k + 1) (P p.1) p.2) := by
        ext p
        simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp
        (hP_iter (k + 1) (Nat.succ_le_succ hk))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ ↦ ContinuousMap.applyContinuousLinearMap
        (nemytskii (fun t x ↦ fderiv ℝ (P t) x) hP_fderiv_cont γ),
      (ContinuousMap.applyContinuousLinearMap (K := K) (E := E) (F := F) (𝕜 := ℝ)).contDiff.comp
        (contDiff_nemytskii_nat_max.{u₁, u₂, u₃} m (fun t x ↦ fderiv ℝ (P t) x) hP_fderiv_cont
          (fun t ↦ (hP_smooth t).fderiv_right (m := m) (by exact_mod_cast le_rfl)) hP'_iter),
      fun γ ↦ hasFDerivAt_nemytskii P hP_cont
        (fun t ↦ (hP_smooth t).differentiable (by simp)) hP_fderiv_cont γ⟩

/-- Smoothness of nonautonomous path composition `x ↦ (t ↦ P t (Q x t))` into `C(K, F)` for a
`C^r` family `P : K → E → F` on a compact metric space `K` and a `C^r` path `Q : X → C(K, E)`. -/
theorem contDiff_path_comp {r : ℕ} {K X E F : Type*} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : K → E → F} (hP_smooth : ∀ t : K, ContDiff ℝ r (P t))
    (hP_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (P p.1) p.2))
    {Q : X → C(K, E)} (hQ : ContDiff ℝ r Q) :
    ContDiff ℝ r (fun x : X ↦
      (⟨fun t : K ↦ P t (Q x t),
        (continuous_uncurry_of_iter0 (hP_iter 0 (Nat.zero_le r))).comp
          (continuous_id.prodMk (Q x).continuous)⟩ : C(K, F))) := by
  have hP_cont := continuous_uncurry_of_iter0 (hP_iter 0 (Nat.zero_le r))
  exact (contDiff_nemytskii_nat r P hP_cont hP_smooth hP_iter).comp hQ

/-- Joint continuity of `(t, x) ↦ iteratedFDeriv ℝ k (fun y ↦ P t (Q y t)) x` on `K × Vec n` for
all `k ≤ r` when `P : K → E → F` and `Q : Vec n → C(K, E)` are `C^r`. -/
theorem continuous_iteratedFDeriv_path_comp {n r k : ℕ} {K E F : Type*} [MetricSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : K → E → F} (hP_smooth : ∀ t : K, ContDiff ℝ r (P t))
    (hP_iter : ∀ j : ℕ, j ≤ r →
      Continuous (fun p : K × E ↦ iteratedFDeriv ℝ j (P p.1) p.2))
    {Q : Vec n → C(K, E)} (hQ : ContDiff ℝ r Q) (hk : k ≤ r) :
    Continuous (fun p : K × Vec n ↦ iteratedFDeriv ℝ k (fun y ↦ P p.1 (Q y p.1)) p.2) :=
  continuous_iteratedFDeriv_of_contDiff_path (contDiff_path_comp hP_smooth hP_iter hQ) hk

/-- Pointwise invertibility of `A : C(K, E →L[ℝ] E)` on a Banach space `E` implies invertibility of
the multiplication operator `ContinuousMap.applyContinuousLinearMap A` on `C(K, E)`. -/
private lemma isInvertible_applyContinuousLinearMap {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : C(K, E →L[ℝ] E)} (hA : ∀ t : K, (A t).IsInvertible) :
    (ContinuousMap.applyContinuousLinearMap A).IsInvertible := by
  have hinv_cont : Continuous (fun t : K ↦ Ring.inverse (A t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    let u : (E →L[ℝ] E)ˣ :=
      ⟨A t, (A t).inverse, (hA t).self_comp_inverse, (hA t).inverse_comp_self⟩
    have hinv_at : ContinuousAt Ring.inverse (A t) := NormedRing.inverse_continuousAt u
    exact hinv_at.comp (A.continuous.continuousAt (x := t))
  let A_inv : C(K, E →L[ℝ] E) := ⟨fun t ↦ Ring.inverse (A t), hinv_cont⟩
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousMap.applyContinuousLinearMap A_inv) ?_ ?_
  · apply ContinuousLinearMap.ext; intro γ; apply ContinuousMap.ext; intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousLinearMap.id_apply, A_inv, ContinuousMap.coe_mk,
      ContinuousLinearMap.ringInverse_eq_inverse]
    exact (hA t).self_apply_inverse (γ t)
  · apply ContinuousLinearMap.ext; intro γ; apply ContinuousMap.ext; intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousMap.applyContinuousLinearMap_apply,
      ContinuousLinearMap.id_apply, A_inv, ContinuousMap.coe_mk,
      ContinuousLinearMap.ringInverse_eq_inverse]
    exact (hA t).inverse_apply_self (γ t)

/-- Backward/inverse `C^r` path regularity `η ↦ (t ↦ ODE.nonautFlowGlobal F t η s)` into
`C(Icc a b, Vec n)` for fixed `a, b, s : ℝ`. -/
theorem contDiff_nonautFlowGlobal_bwd_path {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (a b s : ℝ) :
    ContDiff ℝ r (fun η : Vec n ↦
      (⟨fun t : Icc a b ↦ ODE.nonautFlowGlobal F t η s,
        (continuous_nonautFlowGlobal_initTime hr hF_cont hF_lip hF_smooth hF_iter
          s η).comp continuous_subtype_val⟩ : C(Icc a b, Vec n))) := by
  let G : Icc a b → Vec n → Vec n := fun t x ↦ ODE.nonautFlowGlobal F s x t
  have hG_smooth : ∀ t : Icc a b, ContDiff ℝ r (G t) :=
    fun t ↦ contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter t s
  have hG_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : Icc a b × Vec n ↦ iteratedFDeriv ℝ k (G p.1) p.2) := fun k hk ↦
    (continuous_iteratedFDeriv_nonautFlowGlobal_fwd hr hF_cont hF_lip hF_smooth hF_iter s hk).comp
      (continuous_subtype_val.prodMap continuous_id)
  have hG_cont : Continuous (Function.uncurry G) :=
    continuous_uncurry_of_iter0 (hG_iter 0 (Nat.zero_le r))
  have hG_fderiv_cont : Continuous (fun p : Icc a b × Vec n ↦ fderiv ℝ (G p.1) p.2) :=
    continuous_fderiv_of_iter1 (hG_iter 1 hr)
  let Ψ : Vec n → C(Icc a b, Vec n) := fun η ↦
    ⟨fun t : Icc a b ↦ ODE.nonautFlowGlobal F t η s,
      (continuous_nonautFlowGlobal_initTime hr hF_cont hF_lip hF_smooth hF_iter
        s η).comp continuous_subtype_val⟩
  let R : Vec n × C(Icc a b, Vec n) → C(Icc a b, Vec n) := fun p ↦
    nemytskii G hG_cont p.2 - ContinuousLinearMap.const ℝ (Icc a b) p.1
  have hN_smooth : ContDiff ℝ r (nemytskii G hG_cont) :=
    contDiff_nemytskii_nat r G hG_cont hG_smooth hG_iter
  have hconst_smooth : ContDiff ℝ r
      (fun p : Vec n × C(Icc a b, Vec n) ↦
        (ContinuousLinearMap.const ℝ (Icc a b) : Vec n →L[ℝ] C(Icc a b, Vec n)) p.1) :=
    (ContinuousLinearMap.const ℝ (Icc a b) : Vec n →L[ℝ] C(Icc a b, Vec n)).contDiff.comp
      contDiff_fst
  have hR_smooth : ContDiff ℝ r R :=
    (hN_smooth.comp contDiff_snd).sub hconst_smooth
  have hR_zero (η : Vec n) : R (η, Ψ η) = 0 := by
    apply ContinuousMap.ext
    intro t
    simp only [R, ContinuousMap.sub_apply, nemytskii,
      ContinuousLinearMap.const_apply_apply, ContinuousMap.zero_apply, sub_eq_zero]
    exact nonautFlowGlobal_inv hF_cont hF_lip t s η
  rw [contDiff_iff_contDiffAt]
  intro η₀
  set γ₀ := Ψ η₀
  have hR_at : ContDiffAt ℝ r R (η₀, γ₀) := hR_smooth.contDiffAt
  have hn : (r : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hr)
  let A_map : C(Icc a b, LinOp n) :=
    ⟨fun t ↦ fderiv ℝ (G t) (γ₀ t), hG_fderiv_cont.comp (continuous_id.prodMk γ₀.continuous)⟩
  have hpartial : HasFDerivAt (fun γ ↦ R (η₀, γ))
      (ContinuousMap.applyContinuousLinearMap A_map) γ₀ :=
    (hasFDerivAt_nemytskii G hG_cont
      (fun t ↦ (hG_smooth t).differentiable (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hr)))
      hG_fderiv_cont γ₀).sub_const ((ContinuousLinearMap.const ℝ (Icc a b)) η₀)
  have hinv : (fderiv ℝ R (η₀, γ₀) ∘L
      ContinuousLinearMap.inr ℝ (Vec n) C(Icc a b, Vec n)).IsInvertible := by
    have hinr : HasFDerivAt (fun γ : C(Icc a b, Vec n) ↦ (η₀, γ))
        (ContinuousLinearMap.inr ℝ (Vec n) C(Icc a b, Vec n)) γ₀ := by
      refine (((ContinuousLinearMap.inr ℝ (Vec n)
        C(Icc a b, Vec n)).hasFDerivAt (x := γ₀)).const_add (η₀, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun γ ↦ ?_)
      simp
    rw [((hR_at.differentiableAt hn).hasFDerivAt.comp γ₀ hinr).unique hpartial]
    refine isInvertible_applyContinuousLinearMap fun t ↦ ?_
    let H_t : Vec n → Vec n := fun v ↦ ODE.nonautFlowGlobal F t v s
    have hH_smooth : ContDiff ℝ r H_t :=
      contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter s t
    have hr_ne : (r : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hr)
    have hG_diff : HasFDerivAt (G t) (A_map t) (H_t η₀) :=
      ((hG_smooth t).differentiable hr_ne (γ₀ t)).hasFDerivAt
    have hH_diff : HasFDerivAt H_t (fderiv ℝ H_t η₀) η₀ :=
      (hH_smooth.differentiable hr_ne η₀).hasFDerivAt
    have hG_γ₀ : G t (γ₀ t) = η₀ := nonautFlowGlobal_inv hF_cont hF_lip t s η₀
    have hGH : G t ∘ H_t = id := by
      funext v
      exact nonautFlowGlobal_inv hF_cont hF_lip t s v
    have hHG : H_t ∘ G t = id := by
      funext y
      exact nonautFlowGlobal_inv hF_cont hF_lip s t y
    have h1 : A_map t ∘L fderiv ℝ H_t η₀ = ContinuousLinearMap.id ℝ (Vec n) := by
      have hc := hG_diff.comp η₀ hH_diff
      rw [hGH] at hc
      exact hc.unique (hasFDerivAt_id η₀)
    have h2 : fderiv ℝ H_t η₀ ∘L A_map t = ContinuousLinearMap.id ℝ (Vec n) := by
      have hH_diff' : HasFDerivAt H_t (fderiv ℝ H_t η₀) (G t (γ₀ t)) := by
        simpa only [hG_γ₀] using hH_diff
      have hc := hH_diff'.comp (γ₀ t) hG_diff
      rw [hHG] at hc
      exact hc.unique (hasFDerivAt_id (γ₀ t))
    exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2
  obtain ⟨U, hU, hη₀U, hψU⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hR_smooth.contDiffOn isOpen_univ
      (mem_univ (η₀, γ₀)) hn hinv
  set ψ : Vec n → C(Icc a b, Vec n) := hR_at.implicitFunction hn hinv
  refine (hψU.contDiffAt (hU.mem_nhds hη₀U)).congr_of_eventuallyEq ?_
  filter_upwards [hR_at.eventually_apply_implicitFunction hn hinv] with η hη
  rw [hR_zero η₀] at hη
  change R (η, ψ η) = 0 at hη
  apply ContinuousMap.ext
  intro t
  have ht : ODE.nonautFlowGlobal F s (ψ η t) t = η := by
    have hpt := congrArg (fun w : C(Icc a b, Vec n) ↦ w t) hη
    dsimp only [R, ContinuousMap.sub_apply, nemytskii, G,
      ContinuousLinearMap.const_apply_apply, ContinuousMap.zero_apply] at hpt
    exact sub_eq_zero.mp hpt
  have hinv_t := congrArg (fun y : Vec n ↦ ODE.nonautFlowGlobal F t y s) ht
  simpa only [nonautFlowGlobal_inv hF_cont hF_lip s t (ψ η t), Ψ, ContinuousMap.coe_mk] using
    hinv_t.symm

/-- Joint continuity of `(t, η) ↦ iteratedFDeriv ℝ k (fun x ↦ ODE.nonautFlowGlobal F t x s) η`
for all `k ≤ r`. -/
theorem continuous_iteratedFDeriv_nonautFlowGlobal_bwd {n r : ℕ} {L : ℝ} {F : ℝ → Vec n → Vec n}
    (hr : 1 ≤ r) (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ t : ℝ, ∀ x y : Vec n, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_smooth : ∀ t : ℝ, ContDiff ℝ r (F t))
    (hF_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F p.1) p.2))
    (s : ℝ) {k : ℕ} (hk : k ≤ r) :
    Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun η ↦ ODE.nonautFlowGlobal F p.1 η s) p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, η₀⟩
  let a := t₀ - 1
  let b := t₀ + 1
  have hab : a ≤ b := by linarith
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hpath := contDiff_nonautFlowGlobal_bwd_path hr hF_cont hF_lip hF_smooth hF_iter a b s
  have hcont_Icc := continuous_iteratedFDeriv_of_contDiff_path hpath hk
  have hproj_cont : Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun η ↦ ODE.nonautFlowGlobal F (projIcc a b hab p.1 : ℝ) η s) p.2) :=
    hcont_Icc.comp ((continuous_projIcc (h := hab)).prodMap continuous_id)
  refine hproj_cont.continuousAt.congr_of_eventuallyEq ?_
  have hnhds : Icc a b ×ˢ (univ : Set (Vec n)) ∈ 𝓝 (t₀, η₀) :=
    prod_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem
  filter_upwards [hnhds] with ⟨t, η⟩ ⟨ht, _⟩
  simp only [projIcc_of_mem hab ht]

end Papers.arxiv_2310_09936

end
