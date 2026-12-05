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
public import Papers.arxiv_2310_09936.FlowUniqueness
public import Papers.arxiv_2310_09936.FlowConjugacy
public import Papers.arxiv_2310_09936.FlowConjugacyNonlin
public import Papers.arxiv_2310_09936.FlowRegularity
public import Papers.arxiv_2310_09936.FlowInverseRegularity
public import Papers.arxiv_2310_09936.WhitneySmoothing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Smooth Conjugacy Lifting via Whitney Approximation

This module proves asymptotic preservation of uniform-in-time continuity and coercivity, together
with the `C^r` smooth conjugacy lifting theorem `exists_isCr_of_contDiff_one_equiv` that upgrades
a `C^1`-at-zero continuous equivalence to a `C^r`-continuous topological equivalence via Whitney
`C^∞` diffeomorphism approximation, for Section 5 of Álvaro Castañeda and Fernanda Torres,
*A nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.isUniformInTimeContinuous_of_asymptotic`: asymptotic preservation of
  uniform-in-time continuity on `ℝ⁺ × ℝ^n`.
* `Papers.arxiv_2310_09936.isUniformInTimeCoercive_of_bounded_diff`: bounded-difference
  preservation of uniform-in-time coercivity.
* `Papers.arxiv_2310_09936.exists_isCr_of_contDiff_one_equiv`: `C^r` smooth conjugacy lifting
  from a `C^1`-at-zero continuous equivalence conjugated along `(phiExt, yFlow)`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Asymptotic Preservation of Uniform Continuity and Coercivity -/

/-- If `F` is jointly continuous on `ℝ⁺ × ℝ^n` and uniformly asymptotic in `x` to a
uniform-in-time continuous map `F₀` as `t → +∞`, then `F` is uniform-in-time continuous. -/
theorem isUniformInTimeContinuous_of_asymptotic {n : ℕ} {F F₀ : ℝ → Vec n → Vec n}
    (hF₀ : IsUniformInTimeContinuous F₀)
    (hF_cont : ContinuousOn (Function.uncurry F) (Ici (0 : ℝ) ×ˢ univ))
    (h_asymp : ∀ ρ : ℝ, 0 < ρ → ∃ T : ℝ, 0 ≤ T ∧
      ∀ t : ℝ, T ≤ t → ∀ x : Vec n, ‖F t x - F₀ t x‖ < ρ) :
    IsUniformInTimeContinuous F := by
  rw [isUniformInTimeContinuous_iff] at hF₀ ⊢
  intro x₀ ε hε
  obtain ⟨T, hT0, hT⟩ := h_asymp (ε / 3) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hF₀ x₀ (ε / 3) (by positivity)
  let K : Set (ℝ × Vec n) := Icc (0 : ℝ) T ×ˢ closedBall x₀ 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ 1)
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ univ := fun ⟨t, _⟩ ht ↦ ⟨ht.1.1, mem_univ _⟩
  have hK_uc : UniformContinuousOn (Function.uncurry F) K :=
    hK_comp.uniformContinuousOn_of_continuous (hF_cont.mono hK_sub)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hK_uc ε hε
  refine ⟨min δ₀ (min 1 δ₁), lt_min hδ₀_pos (lt_min one_pos hδ₁_pos), fun x hx t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | htT
  · have hx1 : ‖x - x₀‖ < 1 := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx_mem : (t, x) ∈ K := ⟨⟨ht, htT⟩, by simpa [mem_closedBall, dist_eq_norm] using hx1.le⟩
    have hx₀_mem : (t, x₀) ∈ K := ⟨⟨ht, htT⟩, mem_closedBall_self zero_le_one⟩
    have hdist : dist (t, x) (t, x₀) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      exact hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa [dist_eq_norm] using hδ₁ (t, x) hx_mem (t, x₀) hx₀_mem hdist
  · have h1 : ‖F t x - F₀ t x‖ < ε / 3 := hT t htT.le x
    have h2 : ‖F₀ t x - F₀ t x₀‖ < ε / 3 := hδ₀ x (hx.trans_le (min_le_left _ _)) t ht
    have h3 : ‖F₀ t x₀ - F t x₀‖ < ε / 3 := by
      rw [norm_sub_rev]; exact hT t htT.le x₀
    calc ‖F t x - F t x₀‖
        ≤ ‖F t x - F₀ t x‖ + ‖F₀ t x - F t x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖F t x - F₀ t x‖ + (‖F₀ t x - F₀ t x₀‖ + ‖F₀ t x₀ - F t x₀‖) :=
          add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring

/-- Uniform-in-time coercivity is preserved under uniformly bounded perturbations on `ℝ⁺ × ℝ^n`. -/
theorem isUniformInTimeCoercive_of_bounded_diff {n : ℕ} {F F₀ : ℝ → Vec n → Vec n}
    (hF₀ : IsUniformInTimeCoercive F₀)
    {B : ℝ} (hB : ∀ t : ℝ, 0 ≤ t → ∀ x : Vec n, ‖F t x - F₀ t x‖ ≤ B) :
    IsUniformInTimeCoercive F := by
  rw [isUniformInTimeCoercive_iff] at hF₀ ⊢
  intro R
  obtain ⟨M_R, hM⟩ := hF₀ (R + B)
  refine ⟨M_R, fun x hx t ht ↦ ?_⟩
  have htri : ‖F₀ t x‖ ≤ ‖F t x - F₀ t x‖ + ‖F t x‖ := by
    have h := norm_add_le (F₀ t x - F t x) (F t x)
    rwa [sub_add_cancel, norm_sub_rev] at h
  linarith [hM x hx t ht, hB t ht x]

/-! ### 2. Private Helpers for `C^r` Conjugacy Lifting -/

private lemma local_lipschitz_of_contDiff_one {n : ℕ} {φ : Vec n → Vec n}
    (hφ : ContDiff ℝ 1 φ) (x₀ : Vec n) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Vec n, ‖x - x₀‖ < r → ‖φ x - φ x₀‖ ≤ L * ‖x - x₀‖ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    (hφ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨1, one_pos, max B 0, le_max_right B 0, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ closedBall x₀ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx.le
  exact (convex_closedBall x₀ 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hφ.differentiable one_ne_zero z)
    (fun z hz ↦ (hB z hz).trans (le_max_left B 0))
    (mem_closedBall_self zero_le_one) hx_mem

private lemma exists_time_exp_mul_lt {C β ρ : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → C * Real.exp (-β * t) < ρ := by
  let T : ℝ := max 0 (Real.log ((C + 1) / ρ) / β)
  refine ⟨T, le_max_left _ _, fun t ht ↦ ?_⟩
  have hdiv : Real.log ((C + 1) / ρ) / β ≤ t := (le_max_right 0 _).trans ht
  have hlog : Real.log ((C + 1) / ρ) ≤ β * t := by linarith [(div_le_iff₀ hβ).mp hdiv]
  have hexp : Real.exp (-β * t) ≤ ρ / (C + 1) := by
    have h1 : Real.exp (-β * t) ≤ Real.exp (-Real.log ((C + 1) / ρ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hρ), inv_div] at h1
    exact h1
  calc C * Real.exp (-β * t)
      < (C + 1) * Real.exp (-β * t) := mul_lt_mul_of_pos_right (lt_add_one C) (Real.exp_pos _)
    _ ≤ (C + 1) * (ρ / (C + 1)) := mul_le_mul_of_nonneg_left hexp (by linarith)
    _ = ρ := mul_div_cancel₀ ρ (by linarith)

private lemma extAF_cont_lip_smooth_iter {n r : ℕ} {A : ℝ → LinOp n}
    {f₀ : ℝ → Vec n → Vec n} {M α ε γ₀ : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hα : 0 < α) (hε : 0 < ε) :
    let F_ext : ℝ → Vec n → Vec n := fun τ y ↦ extA A α ε τ y + extF f₀ ε τ y
    Continuous (Function.uncurry F_ext) ∧
    (∀ τ : ℝ, ∀ y₁ y₂ : Vec n, ‖F_ext τ y₁ - F_ext τ y₂‖ ≤ (max M α + γ₀) * ‖y₁ - y₂‖) ∧
    (∀ τ : ℝ, ContDiff ℝ r (F_ext τ)) ∧
    (∀ k : ℕ, k ≤ r → Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (F_ext p.1) p.2)) := by
  obtain ⟨hf₀_cont, hγ₀, hf₀_lip⟩ := (satisfiesP2_iff f₀ γ₀).mp hP2
  have hA_cont : Continuous (extA A α ε) := continuous_extA hA.continuous_A.continuousOn α hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hA_cont.comp continuous_fst).clm_apply continuous_snd).add
      (continuous_extF hf₀_cont.continuousOn hε)
  · intro τ y₁ y₂
    have hrew : (extA A α ε τ y₁ + extF f₀ ε τ y₁) - (extA A α ε τ y₂ + extF f₀ ε τ y₂) =
        extA A α ε τ (y₁ - y₂) + (extF f₀ ε τ y₁ - extF f₀ ε τ y₂) := by
      simp only [map_sub]; abel
    rw [hrew]
    calc ‖extA A α ε τ (y₁ - y₂) + (extF f₀ ε τ y₁ - extF f₀ ε τ y₂)‖
        ≤ ‖extA A α ε τ (y₁ - y₂)‖ + ‖extF f₀ ε τ y₁ - extF f₀ ε τ y₂‖ := norm_add_le _ _
      _ ≤ ‖extA A α ε τ‖ * ‖y₁ - y₂‖ + γ₀ * ‖y₁ - y₂‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (norm_extF_sub_le hγ₀ hf₀_lip ε τ y₁ y₂)
      _ ≤ max M α * ‖y₁ - y₂‖ + γ₀ * ‖y₁ - y₂‖ := by
          gcongr; exact norm_extA_le (fun u hu ↦ hA.norm_le hu) hα.le τ
      _ = (max M α + γ₀) * ‖y₁ - y₂‖ := by ring
  · intro τ
    exact (extA A α ε τ).contDiff.add (contDiff_extF hP5 ε τ)
  · intro k hk
    have h1 := continuous_iteratedFDeriv_linOp hA_cont k
    have h2 := continuous_iteratedFDeriv_extF hP5 hε k hk
    have heq : (fun p : ℝ × Vec n ↦
        iteratedFDeriv ℝ k (fun y ↦ extA A α ε p.1 y + extF f₀ ε p.1 y) p.2) =
        fun p : ℝ × Vec n ↦
          iteratedFDeriv ℝ k (fun y ↦ extA A α ε p.1 y) p.2 +
            iteratedFDeriv ℝ k (extF f₀ ε p.1) p.2 := by
      funext p
      have hd1 : ContDiffAt ℝ k (fun y ↦ extA A α ε p.1 y) p.2 :=
        (extA A α ε p.1).contDiff.contDiffAt
      have hd2 : ContDiffAt ℝ k (extF f₀ ε p.1) p.2 :=
        ((contDiff_extF hP5 ε p.1).of_le (by exact_mod_cast hk)).contDiffAt
      exact iteratedFDeriv_add_apply (𝕜 := ℝ) hd1 hd2
    rw [heq]
    exact h1.add h2

private lemma continuous_iteratedFDeriv_smoothConjG {n r : ℕ} {A : ℝ → LinOp n}
    {f₀ : ℝ → Vec n → Vec n} {M α ε γ₀ : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r) (hα : 0 < α) (hε : 0 < ε)
    {g₀ : Vec n → Vec n} (hg₀ : ContDiff ℝ ∞ g₀) {k : ℕ} (hk : k ≤ r) :
    Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun η ↦ phiExt A α ε p.1 0 (g₀ (yFlow A f₀ α ε 0 p.1 η))) p.2) := by
  obtain ⟨hF_cont, hF_lip, hF_smooth, hF_iter⟩ := extAF_cont_lip_smooth_iter hA hP2 hP5 hα hε
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, η₀⟩
  let a := t₀ - 1
  let b := t₀ + 1
  have hab : a ≤ b := by linarith
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hQ := contDiff_nonautFlowGlobal_bwd_path hr hF_cont hF_lip hF_smooth hF_iter a b 0
  have hg₀_r : ContDiff ℝ r g₀ := hg₀.of_le (WithTop.coe_le_coe.mpr le_top)
  have hQ₁ := contDiff_path_comp (P := fun (_ : Icc a b) x ↦ g₀ x) (fun _ ↦ hg₀_r)
    (fun j hj ↦ (hg₀_r.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_snd) hQ
  have hL_cont : Continuous (fun t : Icc a b ↦ phiExt A α ε t.1 0) :=
    (continuous_phiExt hA.continuous_A.continuousOn hε).comp
      (continuous_subtype_val.prodMk continuous_const)
  have hΦ_G := (ContinuousMap.applyContinuousLinearMap
      ⟨fun t : Icc a b ↦ phiExt A α ε t.1 0, hL_cont⟩).contDiff.comp hQ₁
  have hcont_Icc := continuous_iteratedFDeriv_of_contDiff_path hΦ_G hk
  have hproj_cont : Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun η ↦
        phiExt A α ε (projIcc a b hab p.1 : ℝ) 0
          (g₀ (yFlow A f₀ α ε 0 (projIcc a b hab p.1 : ℝ) η))) p.2) := by
    simpa [Function.comp_def, yFlow_apply, ContinuousMap.applyContinuousLinearMap_apply] using
      hcont_Icc.comp ((continuous_projIcc (h := hab)).prodMap continuous_id)
  refine hproj_cont.continuousAt.congr_of_eventuallyEq ?_
  have hnhds : Icc a b ×ˢ (univ : Set (Vec n)) ∈ 𝓝 (t₀, η₀) :=
    prod_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem
  filter_upwards [hnhds] with ⟨t, η⟩ ⟨ht, _⟩
  simp only [projIcc_of_mem hab ht]

private lemma continuous_iteratedFDeriv_smoothConjH {n r : ℕ} {A : ℝ → LinOp n}
    {f₀ : ℝ → Vec n → Vec n} {M α ε γ₀ : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r) (hα : 0 < α) (hε : 0 < ε)
    {g₀_inv : Vec n → Vec n} (hg₀_inv : ContDiff ℝ ∞ g₀_inv) {k : ℕ} (hk : k ≤ r) :
    Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun ξ ↦ yFlow A f₀ α ε p.1 0 (g₀_inv (phiExt A α ε 0 p.1 ξ))) p.2) := by
  obtain ⟨hF_cont, hF_lip, hF_smooth, hF_iter⟩ := extAF_cont_lip_smooth_iter hA hP2 hP5 hα hε
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, ξ₀⟩
  let a := min 0 t₀ - 1
  let b := max 0 t₀ + 1
  have hab : a ≤ b := by linarith [min_le_left 0 t₀, le_max_left 0 t₀]
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith [min_le_right 0 t₀], by linarith [le_max_right 0 t₀]⟩
  have hL_cont : Continuous (fun t : Icc a b ↦ phiExt A α ε 0 t.1) :=
    (continuous_phiExt hA.continuous_A.continuousOn hε).comp
      (continuous_const.prodMk continuous_subtype_val)
  have hQ₁ : ContDiff ℝ r (fun ξ : Vec n ↦
      (⟨fun t : Icc a b ↦ phiExt A α ε 0 t.1 ξ, hL_cont.clm_apply continuous_const⟩ :
        C(Icc a b, Vec n))) :=
    contDiff_linOp_path hL_cont (r : ℕ∞ω)
  have hg₀_r : ContDiff ℝ r g₀_inv := hg₀_inv.of_le (WithTop.coe_le_coe.mpr le_top)
  have hQ₂ := contDiff_path_comp (P := fun (_ : Icc a b) w ↦ g₀_inv w) (fun _ ↦ hg₀_r)
    (fun j hj ↦ (hg₀_r.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp continuous_snd) hQ₁
  have hP_y_smooth : ∀ t : Icc a b,
      ContDiff ℝ r (fun w : Vec n ↦
        ODE.nonautFlowGlobal (fun τ y ↦ extA A α ε τ y + extF f₀ ε τ y) 0 w t.1) := fun t ↦
    contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter t.1 0
  have hP_y_iter : ∀ j : ℕ, j ≤ r →
      Continuous (fun p : Icc a b × Vec n ↦
        iteratedFDeriv ℝ j
          (fun w : Vec n ↦
            ODE.nonautFlowGlobal (fun τ y ↦ extA A α ε τ y + extF f₀ ε τ y) 0 w p.1.1) p.2) :=
    fun j hj ↦
      (continuous_iteratedFDeriv_nonautFlowGlobal_fwd hr hF_cont hF_lip hF_smooth hF_iter 0
        hj).comp (continuous_subtype_val.prodMap continuous_id)
  have hΦ_H := contDiff_path_comp hP_y_smooth hP_y_iter hQ₂
  have hcont_Icc := continuous_iteratedFDeriv_of_contDiff_path hΦ_H hk
  have hproj_cont : Continuous (fun p : ℝ × Vec n ↦
      iteratedFDeriv ℝ k (fun ξ ↦
        yFlow A f₀ α ε (projIcc a b hab p.1 : ℝ) 0
          (g₀_inv (phiExt A α ε 0 (projIcc a b hab p.1 : ℝ) ξ))) p.2) := by
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, yFlow_apply,
      ContinuousMap.coe_mk] using hcont_Icc.comp ((continuous_projIcc (h :=
        hab)).prodMap continuous_id)
  refine hproj_cont.continuousAt.congr_of_eventuallyEq ?_
  have hnhds : Icc a b ×ˢ (univ : Set (Vec n)) ∈ 𝓝 (t₀, ξ₀) :=
    prod_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2) Filter.univ_mem
  filter_upwards [hnhds] with ⟨t, ξ⟩ ⟨ht, _⟩
  simp only [projIcc_of_mem hab ht]

/-! ### 3. `C^r` Smooth Conjugacy Lifting Theorem -/

/-- Lifting a `C^1`-at-zero continuous equivalence `(H_base, G_base)` conjugated along
`(phiExt, yFlow)` to a `C^r`-continuous topological equivalence via Whitney `C^∞` diffeomorphism
approximation (`exists_smooth_diffeo_approx`). -/
theorem exists_isCr_of_contDiff_one_equiv {n r : ℕ} {A : ℝ → LinOp n}
    {f₀ : ℝ → Vec n → Vec n} {M α ε γ₀ K_ext : ℝ}
    {H_base G_base : ℝ → Vec n → Vec n}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hP5 : SatisfiesP5 f₀ r) (hr : 1 ≤ r)
    (_hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hsmall0 : K_ext * γ₀ < α)
    (hBase : IsRPlusContinuouslyTopologicallyEquivalent A f₀ H_base G_base)
    (hH0_cd : ContDiff ℝ 1 (H_base 0)) (hG0_cd : ContDiff ℝ 1 (G_base 0))
    (hH_conj : ∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
      H_base t ξ = yFlow A f₀ α ε t 0 (H_base 0 (phiExt A α ε 0 t ξ)))
    (hG_conj : ∀ t : ℝ, 0 ≤ t → ∀ η : Vec n,
      G_base t η = phiExt A α ε t 0 (G_base 0 (yFlow A f₀ α ε 0 t η))) :
    AreCrContinuouslyTopologicallyEquivalent A f₀ r := by
  have hA_cont : ContinuousOn A (Ici (0 : ℝ)) := hA.continuous_A.continuousOn
  have hK_ext : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  obtain ⟨_, _, hGH0, hHG0⟩ :=
    (isSpatialHomeomorphismPair_iff _ _).mp hBase.toTopEq.spatial_homeo 0 le_rfl
  obtain ⟨g₀, g₀_inv, hg₀_cd, hg₀_inv_cd, hg₀_left, hg₀_right, hg₀_close, hg₀_inv_close⟩ :=
    exists_smooth_diffeo_approx (G_base 0) (H_base 0) hG0_cd hH0_cd hHG0 hGH0
  let H : ℝ → Vec n → Vec n := fun t ξ ↦ yFlow A f₀ α ε t 0 (g₀_inv (phiExt A α ε 0 t ξ))
  let G : ℝ → Vec n → Vec n := fun t η ↦ phiExt A α ε t 0 (g₀ (yFlow A f₀ α ε 0 t η))
  have hH0_eq : ∀ ξ : Vec n, H 0 ξ = g₀_inv ξ := fun ξ ↦ by
    simp [H, phiExt_self hA_cont hε 0]
  have hG0_eq : ∀ η : Vec n, G 0 η = g₀ η := fun η ↦ by
    simp [G, phiExt_self hA_cont hε 0]
  have hH_conj' : ∀ s : ℝ, ∀ x : Vec n,
      H s (phiExt A α ε s 0 x) = yFlow A f₀ α ε s 0 (H 0 x) := fun s x ↦ by
    have hcomp := congrArg (fun L : LinOp n ↦ L x) (phiExt_comp (α := α) hA_cont hε 0 s 0)
    simp only [ContinuousLinearMap.comp_apply, phiExt_self hA_cont hε 0,
      ContinuousLinearMap.id_apply] at hcomp
    simp only [H, hcomp, hH0_eq]
  have hG_conj' : ∀ s : ℝ, ∀ y : Vec n,
      G s (yFlow A f₀ α ε s 0 y) = phiExt A α ε s 0 (G 0 y) := fun s y ↦ by
    simp only [G, yFlow_comp hA_cont hP2 hε 0 s 0 y, yFlow_self, hG0_eq]
  have hH_lip : ∀ x₀ : Vec n, ∃ ρ > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Vec n, ‖x - x₀‖ < ρ →
      ‖H 0 x - H 0 x₀‖ ≤ L * ‖x - x₀‖ := fun x₀ ↦ by
    simpa only [hH0_eq] using
      local_lipschitz_of_contDiff_one (hg₀_inv_cd.of_le (WithTop.coe_le_coe.mpr le_top)) x₀
  have hG_lip : ∀ y₀ : Vec n, ∃ ρ > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ y : Vec n, ‖y - y₀‖ < ρ →
      ‖G 0 y - G 0 y₀‖ ≤ L * ‖y - y₀‖ := fun y₀ ↦ by
    simpa only [hG0_eq] using
      local_lipschitz_of_contDiff_one (hg₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)) y₀
  have hH_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (H p.1) p.2) := fun k hk ↦
    continuous_iteratedFDeriv_smoothConjH hA hP2 hP5 hr hα hε hg₀_inv_cd hk
  have hG_iter : ∀ k : ℕ, k ≤ r →
      Continuous (fun p : ℝ × Vec n ↦ iteratedFDeriv ℝ k (G p.1) p.2) := fun k hk ↦
    continuous_iteratedFDeriv_smoothConjG hA hP2 hP5 hr hα hε hg₀_cd hk
  have hH_cont : ContinuousOn (Function.uncurry H) (Ici (0 : ℝ) ×ˢ univ) :=
    (continuous_uncurry_of_iter0 (hH_iter 0 (Nat.zero_le r))).continuousOn
  have hG_cont : ContinuousOn (Function.uncurry G) (Ici (0 : ℝ) ×ˢ univ) :=
    (continuous_uncurry_of_iter0 (hG_iter 0 (Nat.zero_le r))).continuousOn
  have hG_diff_exp : ∀ t : ℝ, 0 ≤ t → ∀ η : Vec n,
      ‖G t η - G_base t η‖ ≤ (K_ext / 2) * Real.exp (-α * t) := fun t ht η ↦ by
    rw [hG_conj t ht η]
    change ‖phiExt A α ε t 0 (g₀ (yFlow A f₀ α ε 0 t η)) -
        phiExt A α ε t 0 (G_base 0 (yFlow A f₀ α ε 0 t η))‖ ≤ _
    rw [← map_sub]
    calc ‖phiExt A α ε t 0 (g₀ (yFlow A f₀ α ε 0 t η) - G_base 0 (yFlow A f₀ α ε 0 t η))‖
        ≤ ‖phiExt A α ε t 0‖ *
            ‖g₀ (yFlow A f₀ α ε 0 t η) - G_base 0 (yFlow A f₀ α ε 0 t η)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K_ext * Real.exp (-α * (t - 0))) * (1 / 2) :=
          mul_le_mul (hphi t 0 ht) (hg₀_close _) (norm_nonneg _) (by positivity)
      _ = (K_ext / 2) * Real.exp (-α * t) := by rw [sub_zero]; ring
  have hG_diff_bd : ∀ t : ℝ, 0 ≤ t → ∀ η : Vec n, ‖G t η - G_base t η‖ ≤ K_ext / 2 :=
    fun t ht η ↦ (hG_diff_exp t ht η).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hH_diff_exp : ∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n,
      ‖H t ξ - H_base t ξ‖ ≤ (K_ext / 2) * Real.exp (-(α - K_ext * γ₀) * t) := fun t ht ξ ↦ by
    rw [hH_conj t ht ξ]
    change ‖yFlow A f₀ α ε t 0 (g₀_inv (phiExt A α ε 0 t ξ)) -
        yFlow A f₀ α ε t 0 (H_base 0 (phiExt A α ε 0 t ξ))‖ ≤ _
    calc ‖yFlow A f₀ α ε t 0 (g₀_inv (phiExt A α ε 0 t ξ)) -
            yFlow A f₀ α ε t 0 (H_base 0 (phiExt A α ε 0 t ξ))‖
        ≤ K_ext * ‖g₀_inv (phiExt A α ε 0 t ξ) - H_base 0 (phiExt A α ε 0 t ξ)‖ *
            Real.exp (-(α - K_ext * γ₀) * (t - 0)) :=
          yFlow_sub_norm_le_exp_forward hA_cont hP2 hε hphi ht _ _
      _ ≤ K_ext * (1 / 2) * Real.exp (-(α - K_ext * γ₀) * (t - 0)) := by
          gcongr; exact hg₀_inv_close _
      _ = (K_ext / 2) * Real.exp (-(α - K_ext * γ₀) * t) := by rw [sub_zero]; ring
  have hH_diff_bd : ∀ t : ℝ, 0 ≤ t → ∀ ξ : Vec n, ‖H t ξ - H_base t ξ‖ ≤ K_ext / 2 :=
    fun t ht ξ ↦ (hH_diff_exp t ht ξ).trans
      (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)))
  obtain ⟨hF_cont, hF_lip, hF_smooth, hF_iter⟩ := extAF_cont_lip_smooth_iter hA hP2 hP5 hα hε
  have hH_cd : ∀ t : ℝ, ContDiff ℝ r (H t) := fun t ↦ by
    have hy : ContDiff ℝ r (fun w : Vec n ↦ ODE.nonautFlowGlobal
        (fun τ y ↦ extA A α ε τ y + extF f₀ ε τ y) 0 w t) :=
      contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter t 0
    have hcomp := (hy.comp (hg₀_inv_cd.of_le (WithTop.coe_le_coe.mpr le_top))).comp
      (phiExt A α ε 0 t).contDiff
    simpa only [Function.comp_def, H, yFlow_apply] using hcomp
  have hG_cd : ∀ t : ℝ, ContDiff ℝ r (G t) := fun t ↦ by
    have hy : ContDiff ℝ r (fun w : Vec n ↦ ODE.nonautFlowGlobal
        (fun τ y ↦ extA A α ε τ y + extF f₀ ε τ y) t w 0) :=
      contDiff_nonautFlowGlobal hr hF_cont hF_lip hF_smooth hF_iter 0 t
    have hg₀_r : ContDiff ℝ r g₀ := hg₀_cd.of_le (by simp)
    have hcomp := ((phiExt A α ε t 0).contDiff).comp (hg₀_r.comp hy)
    simpa only [Function.comp_def, G, yFlow_apply] using hcomp
  refine (areCrContinuouslyTopologicallyEquivalent_iff A f₀ r).mpr ⟨H, G, ?_⟩
  exact
    { one_le_r := hr
      toContTopEq :=
        { toTopEq :=
            { maps_lin_to_nonlin := flowConj_maps_lin_to_nonlin hA hP2 hα hε hH_conj' hH_lip
              maps_nonlin_to_lin := flowConj_maps_nonlin_to_lin hA hP2 hα hε hG_conj' hG_lip
              uniform_cont_H := isUniformInTimeContinuous_of_asymptotic
                hBase.toTopEq.uniform_cont_H hH_cont fun ρ hρ ↦ by
                  obtain ⟨T, hT0, hT⟩ :=
                    exists_time_exp_mul_lt (by positivity : 0 ≤ K_ext / 2)
                      (sub_pos.mpr hsmall0) hρ
                  exact ⟨T, hT0, fun t ht ξ ↦ (hH_diff_exp t (hT0.trans ht) ξ).trans_lt (hT t ht)⟩
              uniform_cont_G := isUniformInTimeContinuous_of_asymptotic
                hBase.toTopEq.uniform_cont_G hG_cont fun ρ hρ ↦ by
                  obtain ⟨T, hT0, hT⟩ :=
                    exists_time_exp_mul_lt (by positivity : 0 ≤ K_ext / 2) hα hρ
                  exact ⟨T, hT0, fun t ht η ↦ (hG_diff_exp t (hT0.trans ht) η).trans_lt (hT t ht)⟩
              coercive_H := isUniformInTimeCoercive_of_bounded_diff
                hBase.toTopEq.coercive_H hH_diff_bd
              coercive_G := isUniformInTimeCoercive_of_bounded_diff
                hBase.toTopEq.coercive_G hG_diff_bd
              spatial_homeo := (isSpatialHomeomorphismPair_iff _ _).mpr fun τ _ ↦
                ⟨(hH_cd τ).continuous, (hG_cd τ).continuous,
                  fun u ↦ by
                    have hp := congrArg (fun L : LinOp n ↦ L u)
                      (phiExt_comp (α := α) hA_cont hε τ 0 τ)
                    simp only [ContinuousLinearMap.comp_apply, phiExt_self hA_cont hε τ,
                      ContinuousLinearMap.id_apply] at hp
                    dsimp only [G, H]
                    rw [yFlow_comp hA_cont hP2 hε 0 τ 0, yFlow_self, hg₀_right, hp],
                  fun v ↦ by
                    have hp := congrArg (fun L : LinOp n ↦ L (g₀ (yFlow A f₀ α ε 0 τ v)))
                      (phiExt_comp (α := α) hA_cont hε 0 τ 0)
                    simp only [ContinuousLinearMap.comp_apply, phiExt_self hA_cont hε 0,
                      ContinuousLinearMap.id_apply] at hp
                    dsimp only [H, G]
                    rw [hp, hg₀_left, yFlow_comp hA_cont hP2 hε τ 0 τ, yFlow_self]⟩ }
          continuousOn_H := hH_cont
          continuousOn_G := hG_cont }
      contDiff_H := fun t _ ↦ hH_cd t
      contDiff_G := fun t _ ↦ hG_cd t
      continuousOn_iteratedFDeriv_H := fun k hk ↦ (hH_iter k hk).continuousOn
      continuousOn_iteratedFDeriv_G := fun k hk ↦ (hG_iter k hk).continuousOn }

end Papers.arxiv_2310_09936

end
