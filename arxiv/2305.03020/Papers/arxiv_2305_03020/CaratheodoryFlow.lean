module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03020.CharacteristicFlow
public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Carathéodory $L^1((0, T))$ Domain Flows, Piecewise-Constant Equivalence, and Greedy vs. Joint

Formalizes the Carathéodory $L^1((0, T))$ flow theory and multi-step remark from Zapf, Haubner,
Baumgärtner, and Schmidt (`arXiv:2305.03020`) under standard Lean axioms:

1. **Boundary-vanishing zero extension**: `lipschitzWith_indicator_of_lipschitzOn_closure`,
   `zeroExtendVelocity`, and `zeroExtendVelocity_isCaratheodoryLipschitzOn`.
2. **Carathéodory $L^1$ domain flow**:
   `caratheodoryForward_frontier_fixed`, `caratheodoryBackward_frontier_fixed`,
   `caratheodoryForward_mem_of_mem`, `caratheodoryBackward_mem_of_mem`,
   `caratheodoryDomainFlowEquiv`, `lemma_2_1_caratheodory_biLipschitz`,
   `lemma_2_1_caratheodory_ode`, and `lemma_2_1_caratheodory_witness`.
3. **Piecewise-constant multi-step Carathéodory equivalence**:
   `piecewiseConstVelocity_isCaratheodoryLipschitzOn` and
   `caratheodoryForwardSol_piecewiseConstVelocity_eq`.
4. **Greedy vs. joint multi-step counterexample (Remark 3.8, line 765)**:
   `greedy_multistep_not_eq_joint_min`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_03020

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

section ZeroExtension

private lemma continuous_affineLineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : Continuous (fun θ : ℝ ↦ (1 - θ) • x + θ • y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma exists_frontier_on_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ∃ θ ∈ Icc (0 : ℝ) 1,
      ((1 - θ) • x + θ • y) ∈ frontier Ω ∧
      ((1 - θ) • x + θ • y) ∈ closure Ω ∧
      ‖((1 - θ) • x + θ • y) - x‖ ≤ ‖y - x‖ := by
  let γ : ℝ → E := fun θ ↦ (1 - θ) • x + θ • y
  let S : Set ℝ := {θ ∈ Icc (0 : ℝ) 1 | γ θ ∉ Ω}
  have hγ_cont : Continuous γ := continuous_affineLineMap x y
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hΩ.isClosed_compl.preimage hγ_cont)
  have h1_mem : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, by simpa [γ] using hy⟩
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let θ₀ : ℝ := sInf S
  have hθ₀_mem : θ₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hθ₀_pos : 0 < θ₀ := by
    refine lt_of_le_of_ne hθ₀_mem.1.1 ?_
    intro h0
    have hγ0 : γ 0 ∈ Ω := by simpa [γ] using hx
    exact hθ₀_mem.2 (h0 ▸ hγ0)
  have hlt_mem : ∀ θ ∈ Ico (0 : ℝ) θ₀, γ θ ∈ Ω := fun θ hθ ↦ by
    by_contra hnot
    have hmemS : θ ∈ S := ⟨⟨hθ.1, hθ.2.le.trans hθ₀_mem.1.2⟩, hnot⟩
    exact (not_le_of_gt hθ.2) (csInf_le hS_bdd hmemS)
  have hθ₀_cl : γ θ₀ ∈ closure Ω := by
    have htend : Tendsto γ (𝓝[<] θ₀) (𝓝 (γ θ₀)) := hγ_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    have hev : ∀ᶠ θ in 𝓝[<] θ₀, γ θ ∈ Ω := by
      filter_upwards [Ico_mem_nhdsLT hθ₀_pos] with θ hθ
      exact hlt_mem θ hθ
    exact mem_closure_of_tendsto htend hev
  have hθ₀_front : γ θ₀ ∈ frontier Ω := by
    rw [frontier_eq_closure_inter_closure, mem_inter_iff]
    exact ⟨hθ₀_cl, subset_closure hθ₀_mem.2⟩
  refine ⟨θ₀, hθ₀_mem.1, hθ₀_front, hθ₀_cl, ?_⟩
  have hdiff : γ θ₀ - x = θ₀ • (y - x) := by
    dsimp only [γ]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hθ₀_mem.1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ₀_mem.1.2

private lemma edist_frontier_le_of_mem_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {v : E → E} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (closure Ω))
    (hv_bdry : ∀ z ∈ frontier Ω, v z = 0)
    {x y : E} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    edist (v x) 0 ≤ L * edist x y := by
  obtain ⟨θ, _, hz_front, hz_cl, hnorm_le⟩ := exists_frontier_on_segment hΩ hx hy
  let z := (1 - θ) • x + θ • y
  have hvz : v z = 0 := hv_bdry z hz_front
  have hx_cl : x ∈ closure Ω := subset_closure hx
  calc edist (v x) 0 = edist (v x) (v z) := by rw [hvz]
    _ ≤ L * edist x z := hv_lip hx_cl hz_cl
    _ ≤ L * edist x y := by
      gcongr
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, norm_sub_rev x z, norm_sub_rev x y]
      exact ENNReal.ofReal_le_ofReal hnorm_le

/-- **Zero-extension of a spatially Lipschitz boundary-vanishing vector field**:
if `Ω : Set E` is open, `v : E → E` is `L`-Lipschitz on `closure Ω`, and `v` vanishes on
`frontier Ω`, then `Set.indicator Ω v` is globally `L`-Lipschitz on `E`. -/
theorem lipschitzWith_indicator_of_lipschitzOn_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {v : E → E} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (closure Ω))
    (hv_bdry : ∀ y ∈ frontier Ω, v y = 0) :
    LipschitzWith L (Set.indicator Ω v) := by
  intro x y
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    exact hv_lip (subset_closure hx) (subset_closure hy)
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
    exact edist_frontier_le_of_mem_notMem hΩ hv_lip hv_bdry hx hy
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hy]
    rw [edist_comm, edist_comm x y]
    exact edist_frontier_le_of_mem_notMem hΩ hv_lip hv_bdry hy hx
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, edist_self, zero_le]

/-- Zero-extension of a time-dependent vector field `v : ℝ → E → E` outside `Ω`. -/
@[expose]
def zeroExtendVelocity {E : Type*} [Zero E] (Ω : Set E) (v : ℝ → E → E) : ℝ → E → E :=
  fun t ↦ Set.indicator Ω (v t)

theorem zeroExtendVelocity_def {E : Type*} [Zero E] (Ω : Set E) (v : ℝ → E → E) :
    zeroExtendVelocity Ω v = fun t ↦ Set.indicator Ω (v t) := rfl

@[simp, grind =]
theorem zeroExtendVelocity_apply_mem {E : Type*} [Zero E] (Ω : Set E) (v : ℝ → E → E)
    (t : ℝ) {x : E} (hx : x ∈ Ω) :
    zeroExtendVelocity Ω v t x = v t x :=
  Set.indicator_of_mem hx (v t)

@[simp, grind =]
theorem zeroExtendVelocity_apply_notMem {E : Type*} [Zero E] (Ω : Set E) (v : ℝ → E → E)
    (t : ℝ) {x : E} (hx : x ∉ Ω) :
    zeroExtendVelocity Ω v t x = 0 :=
  Set.indicator_of_notMem hx (v t)

theorem zeroExtendVelocity_apply {E : Type*} [Zero E] (Ω : Set E) (v : ℝ → E → E)
    [DecidablePred (· ∈ Ω)] (t : ℝ) (x : E) :
    zeroExtendVelocity Ω v t x = if x ∈ Ω then v t x else 0 := by
  by_cases hx : x ∈ Ω <;> simp [zeroExtendVelocity, hx]

/-- Sufficient conditions ensuring that `zeroExtendVelocity Ω v` is
$L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `k` whenever `v t` is `k(t)`-Lipschitz on
`closure Ω` and vanishes on `frontier Ω` for a.e. `t ∈ [a, b]`. -/
theorem zeroExtendVelocity_isCaratheodoryLipschitzOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hab : a ≤ b)
    (hk_int : IntegrableOn k (Icc a b))
    (hk_nonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hv_meas : ∀ x ∈ Ω, AEStronglyMeasurable (fun t ↦ v t x) (volume.restrict (Icc a b)))
    (hv_zero_int : IntegrableOn (fun t ↦ zeroExtendVelocity Ω v t 0) (Icc a b))
    (hv_lip : ∀ᵐ t ∂volume.restrict (Icc a b),
      LipschitzOnWith (Real.toNNReal (k t)) (v t) (closure Ω))
    (hv_bdry : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y ∈ frontier Ω, v t y = 0) :
    ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k := by
  refine ⟨hab, hk_int, hk_nonneg, fun x ↦ ?_, hv_zero_int, ?_⟩
  · by_cases hx : x ∈ Ω
    · simpa only [zeroExtendVelocity, Set.indicator_of_mem hx] using hv_meas x hx
    · simpa only [zeroExtendVelocity, Set.indicator_of_notMem hx] using aestronglyMeasurable_const
  · filter_upwards [hk_nonneg, hv_lip, hv_bdry] with t hk0 hlip hbdry x y
    have hglob := lipschitzWith_indicator_of_lipschitzOn_closure hΩ hlip hbdry
    simpa only [dist_eq_norm, Real.coe_toNNReal _ hk0, zeroExtendVelocity] using
      hglob.dist_le_mul x y

end ZeroExtension

section CaratheodoryDomainFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma zeroExtendVelocity_eq_zero_of_mem_frontier {Ω : Set E}
    {v : ℝ → E → E} {a b : ℝ} (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    {t : ℝ} (ht : t ∈ Icc a b) {y : E} (hy : y ∈ frontier Ω) :
    zeroExtendVelocity Ω v t y = 0 := by
  by_cases hyΩ : y ∈ Ω
  · rw [zeroExtendVelocity_apply_mem _ _ _ hyΩ]
    exact hv_bdry t ht y hy
  · exact zeroExtendVelocity_apply_notMem _ _ _ hyΩ

/-- Boundary points on `frontier Ω` remain fixed along the Carathéodory forward flow of
`zeroExtendVelocity Ω v` on `[a, b]` whenever `v` vanishes on `frontier Ω`. -/
theorem caratheodoryForward_frontier_fixed {Ω : Set E}
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    {y : E} (hy : y ∈ frontier Ω) :
    ∀ t ∈ Icc a b, hf.forwardSol y t = y := by
  have heq : EqOn (fun _ : ℝ ↦ y) (hf.forwardSol y) (Icc a b) :=
    hf.eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_const fun t ht ↦ by
      have hcongr : EqOn (fun s ↦ zeroExtendVelocity Ω v s y) (fun _ ↦ 0) (uIcc a t) := by
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        exact zeroExtendVelocity_eq_zero_of_mem_frontier hv_bdry ⟨hs.1, hs.2.trans ht.2⟩ hy
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]
  exact fun t ht ↦ (heq ht).symm

/-- Boundary points on `frontier Ω` remain fixed along the Carathéodory backward flow of
`zeroExtendVelocity Ω v` on `[a, b]` whenever `v` vanishes on `frontier Ω`. -/
theorem caratheodoryBackward_frontier_fixed {Ω : Set E}
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    {y : E} (hy : y ∈ frontier Ω) :
    ∀ t ∈ Icc a b, hf.backwardSol y t = y := by
  have heq : EqOn (fun _ : ℝ ↦ y) (hf.backwardSol y) (Icc a b) :=
    hf.eqOn_backwardSol_of_eq_sub_intervalIntegral continuousOn_const fun t ht ↦ by
      have hcongr : EqOn (fun s ↦ zeroExtendVelocity Ω v s y) (fun _ ↦ 0) (uIcc t b) := by
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        exact zeroExtendVelocity_eq_zero_of_mem_frontier hv_bdry ⟨ht.1.trans hs.1, hs.2⟩ hy
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, sub_zero]
  exact fun t ht ↦ (heq ht).symm

private lemma intervalIntegrable_sub_Icc {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg.mono_set (Icc_subset_Icc hc.1 hd.2))

private lemma caratheodoryBackward_forward_eq {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (x : E) :
    ∀ t ∈ Icc a b, hf.backwardSol (hf.forwardSol x b) t = hf.forwardSol x t := by
  refine (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (hf.continuousOn_forwardSol x) ?_).symm
  intro t ht
  have hf_int := hf.integrableOn_comp (hf.continuousOn_forwardSol x)
  have h1 := hf.forwardSol_eq_add_intervalIntegral x t ht
  have h2 := hf.forwardSol_eq_add_intervalIntegral x b (right_mem_Icc.mpr hf.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_Icc hf_int (left_mem_Icc.mpr hf.le) ht ht.1)
    (intervalIntegrable_sub_Icc hf_int ht (right_mem_Icc.mpr hf.le) ht.2)
  rw [h2, ← hsplit, h1]
  abel

private lemma caratheodoryForward_backward_eq {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f a b k) (y : E) :
    ∀ t ∈ Icc a b, hf.forwardSol (hf.backwardSol y a) t = hf.backwardSol y t := by
  refine (hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hf.continuousOn_backwardSol y) ?_).symm
  intro t ht
  have hb_int := hf.integrableOn_comp (hf.continuousOn_backwardSol y)
  have h1 := hf.backwardSol_eq_sub_intervalIntegral y t ht
  have h2 := hf.backwardSol_eq_sub_intervalIntegral y a (left_mem_Icc.mpr hf.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_Icc hb_int (left_mem_Icc.mpr hf.le) ht ht.1)
    (intervalIntegrable_sub_Icc hb_int ht (right_mem_Icc.mpr hf.le) ht.2)
  rw [h2, ← hsplit, h1]
  abel

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma isConnected_subset_of_disjoint_frontier_open {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsConnected K) (hdisj : Disjoint K (frontier Ω)) (hne : (K ∩ Ω).Nonempty) : K ⊆ Ω :=
  hK.isPreconnected.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_le_compl subset_closure))
    (fun z hz ↦ by
      by_cases hzΩ : z ∈ Ω
      · exact Or.inl hzΩ
      · exact Or.inr fun hcl ↦
          ((closure_eq_self_union_frontier Ω).subset hcl).elim hzΩ
            (Set.disjoint_left.mp hdisj hz))
    hne

private lemma forwardSol_eq_const_of_frontier {Ω : Set E}
    {v : ℝ → E → E} {a b t₁ : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    (ht₁ : t₁ ∈ Icc a b) {x : E} (hfront : hf.forwardSol x t₁ ∈ frontier Ω) :
    ∀ t ∈ Icc a t₁, hf.forwardSol x t = hf.forwardSol x t₁ := by
  let y := hf.forwardSol x t₁
  have hsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right ht₁.2
  have hf_sub : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a t₁ k :=
    ⟨ht₁.1, hf.integrableOn_bound.mono_set hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
      fun z ↦ (hf.aestronglyMeasurable z).mono_set hsub,
      hf.integrableOn_zero.mono_set hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩
  have hf_int : IntegrableOn (fun s ↦ zeroExtendVelocity Ω v s (hf.forwardSol x s)) (Icc a t₁) :=
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x)).mono_set hsub
  have hfwd_eq : ∀ r ∈ Icc a t₁,
      hf.forwardSol x r = y - ∫ s in r..t₁, zeroExtendVelocity Ω v s (hf.forwardSol x s) := by
    intro r hr
    have h1 := hf.forwardSol_eq_add_intervalIntegral x r (hsub hr)
    have h2 := hf.forwardSol_eq_add_intervalIntegral x t₁ ht₁
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc hf_int (left_mem_Icc.mpr ht₁.1) hr hr.1)
      (intervalIntegrable_sub_Icc hf_int hr (right_mem_Icc.mpr ht₁.1) hr.2)
    dsimp only [y]
    rw [h2, ← hsplit, h1]
    abel
  have hconst_eq : ∀ r ∈ Icc a t₁,
      y = y - ∫ s in r..t₁, zeroExtendVelocity Ω v s y := by
    intro r hr
    have hcongr : EqOn (fun s ↦ zeroExtendVelocity Ω v s y) (fun _ ↦ 0) (uIcc r t₁) := by
      intro s hs
      rw [uIcc_of_le hr.2] at hs
      exact zeroExtendVelocity_eq_zero_of_mem_frontier hv_bdry
        ⟨hr.1.trans hs.1, hs.2.trans ht₁.2⟩ hfront
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, sub_zero]
  have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf_sub
    ((hf.continuousOn_forwardSol x).mono hsub) continuousOn_const
    (integrableOn_zero.congr_fun (fun s hs ↦
      (zeroExtendVelocity_eq_zero_of_mem_frontier hv_bdry (hsub hs) hfront).symm)
      measurableSet_Icc)
    hfwd_eq hconst_eq
  intro t ht
  have ht_le := hbound t ht
  have hdiff0 : EqOn
      (fun s ↦ ‖zeroExtendVelocity Ω v s y - zeroExtendVelocity Ω v s y‖)
      (fun _ ↦ 0) (uIcc t t₁) := fun _ _ ↦ by simp
  have hnorm0 : ‖hf.forwardSol x t₁ - y‖ = 0 := by simp [y]
  rw [hnorm0, intervalIntegral.integral_congr hdiff0,
    intervalIntegral.integral_zero, add_zero, zero_mul] at ht_le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht_le)

private lemma backwardSol_eq_const_of_frontier {Ω : Set E}
    {v : ℝ → E → E} {a b t₁ : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    (ht₁ : t₁ ∈ Icc a b) {y : E} (hfront : hf.backwardSol y t₁ ∈ frontier Ω) :
    ∀ t ∈ Icc t₁ b, hf.backwardSol y t = hf.backwardSol y t₁ := by
  let z := hf.backwardSol y t₁
  have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc_left ht₁.1
  have hf_sub : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) t₁ b k :=
    ⟨ht₁.2, hf.integrableOn_bound.mono_set hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
      fun w ↦ (hf.aestronglyMeasurable w).mono_set hsub,
      hf.integrableOn_zero.mono_set hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩
  have hb_int : IntegrableOn (fun s ↦ zeroExtendVelocity Ω v s (hf.backwardSol y s)) (Icc t₁ b) :=
    (hf.integrableOn_comp (hf.continuousOn_backwardSol y)).mono_set hsub
  have hbwd_eq : ∀ r ∈ Icc t₁ b,
      hf.backwardSol y r = z + ∫ s in t₁..r, zeroExtendVelocity Ω v s (hf.backwardSol y s) := by
    intro r hr
    have h1 := hf.backwardSol_eq_sub_intervalIntegral y r (hsub hr)
    have h2 := hf.backwardSol_eq_sub_intervalIntegral y t₁ ht₁
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc hb_int (left_mem_Icc.mpr ht₁.2) hr hr.1)
      (intervalIntegrable_sub_Icc hb_int hr (right_mem_Icc.mpr ht₁.2) hr.2)
    dsimp only [z]
    rw [h2, ← hsplit, h1]
    abel
  have hconst_eq : ∀ r ∈ Icc t₁ b,
      z = z + ∫ s in t₁..r, zeroExtendVelocity Ω v s z := by
    intro r hr
    have hcongr : EqOn (fun s ↦ zeroExtendVelocity Ω v s z) (fun _ ↦ 0) (uIcc t₁ r) := by
      intro s hs
      rw [uIcc_of_le hr.1] at hs
      exact zeroExtendVelocity_eq_zero_of_mem_frontier hv_bdry
        ⟨ht₁.1.trans hs.1, hs.2.trans hr.2⟩ hfront
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf_sub
    ((hf.continuousOn_backwardSol y).mono hsub) continuousOn_const
    (integrableOn_zero.congr_fun (fun s hs ↦
      (zeroExtendVelocity_eq_zero_of_mem_frontier hv_bdry (hsub hs) hfront).symm)
      measurableSet_Icc)
    hbwd_eq hconst_eq
  intro t ht
  have ht_le := hbound t ht
  have hdiff0 : EqOn
      (fun s ↦ ‖zeroExtendVelocity Ω v s z - zeroExtendVelocity Ω v s z‖)
      (fun _ ↦ 0) (uIcc t₁ t) := fun _ _ ↦ by simp
  have hnorm0 : ‖hf.backwardSol y t₁ - z‖ = 0 := by simp [z]
  rw [hnorm0, intervalIntegral.integral_congr hdiff0,
    intervalIntegral.integral_zero, add_zero, zero_mul] at ht_le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht_le)

/-- **Domain invariance of the Carathéodory forward flow**:
if `Ω` is open and `v` vanishes on `frontier Ω` for all `t ∈ [a, b]`, then `hf.forwardSol x t ∈ Ω`
for every `x ∈ Ω` and `t ∈ [a, b]`. -/
theorem caratheodoryForward_mem_of_mem {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    {x : E} (hx : x ∈ Ω) :
    ∀ t ∈ Icc a b, hf.forwardSol x t ∈ Ω := by
  intro t ht
  let γ : ℝ → E := hf.forwardSol x
  have hK : IsConnected (γ '' Icc a t) :=
    (isConnected_Icc ht.1).image γ ((hf.continuousOn_forwardSol x).mono (Icc_subset_Icc_right ht.2))
  have hdisj : Disjoint (γ '' Icc a t) (frontier Ω) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ hfront
    have hback := forwardSol_eq_const_of_frontier hf hv_bdry ⟨ht₁.1, ht₁.2.trans ht.2⟩
      hfront a (left_mem_Icc.mpr ht₁.1)
    change hf.forwardSol x a = hf.forwardSol x t₁ at hback
    rw [hf.forwardSol_initial] at hback
    have hmem : hf.forwardSol x t₁ ∈ Ω := by rw [← hback]; exact hx
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ) hfront hmem
  exact isConnected_subset_of_disjoint_frontier_open hΩ hK hdisj
    ⟨x, ⟨a, left_mem_Icc.mpr ht.1, hf.forwardSol_initial x⟩, hx⟩ ⟨t, right_mem_Icc.mpr ht.1, rfl⟩

/-- **Domain invariance of the Carathéodory backward flow**:
if `Ω` is open and `v` vanishes on `frontier Ω` for all `t ∈ [a, b]`, then `hf.backwardSol y t ∈ Ω`
for every `y ∈ Ω` and `t ∈ [a, b]`. -/
theorem caratheodoryBackward_mem_of_mem {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    {y : E} (hy : y ∈ Ω) :
    ∀ t ∈ Icc a b, hf.backwardSol y t ∈ Ω := by
  intro t ht
  let γ : ℝ → E := hf.backwardSol y
  have hK : IsConnected (γ '' Icc t b) :=
    (isConnected_Icc ht.2).image γ ((hf.continuousOn_backwardSol y).mono (Icc_subset_Icc_left ht.1))
  have hdisj : Disjoint (γ '' Icc t b) (frontier Ω) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ hfront
    have hfwd := backwardSol_eq_const_of_frontier hf hv_bdry ⟨ht.1.trans ht₁.1, ht₁.2⟩
      hfront b (right_mem_Icc.mpr ht₁.2)
    change hf.backwardSol y b = hf.backwardSol y t₁ at hfwd
    rw [hf.backwardSol_terminal] at hfwd
    have hmem : hf.backwardSol y t₁ ∈ Ω := by rw [← hfwd]; exact hy
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ) hfront hmem
  exact isConnected_subset_of_disjoint_frontier_open hΩ hK hdisj
    ⟨y, ⟨b, right_mem_Icc.mpr ht.2, hf.backwardSol_terminal y⟩, hy⟩ ⟨t, left_mem_Icc.mpr ht.2, rfl⟩

/-- The Carathéodory $L^1((a, b))$ domain flow equivalence `τ_{a, b} : Ω ≃ Ω` mapping `x` to
`hf.forwardSol x b`, with explicit inverse `y ↦ hf.backwardSol y a`
(Lemma 3.1 / `\label{lemma:2-1}`). -/
@[expose]
def caratheodoryDomainFlowEquiv {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0) : Ω ≃ Ω where
  toFun x := ⟨hf.forwardSol x.1 b,
    caratheodoryForward_mem_of_mem hΩ hf hv_bdry x.2 b (right_mem_Icc.mpr hf.le)⟩
  invFun y := ⟨hf.backwardSol y.1 a,
    caratheodoryBackward_mem_of_mem hΩ hf hv_bdry y.2 a (left_mem_Icc.mpr hf.le)⟩
  left_inv x := Subtype.ext <| by
    simpa only [hf.forwardSol_initial] using
      caratheodoryBackward_forward_eq hf x.1 a (left_mem_Icc.mpr hf.le)
  right_inv y := Subtype.ext <| by
    simpa only [hf.backwardSol_terminal] using
      caratheodoryForward_backward_eq hf y.1 b (right_mem_Icc.mpr hf.le)

@[simp, grind =]
theorem caratheodoryDomainFlowEquiv_apply {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0) (x : Ω) :
    (caratheodoryDomainFlowEquiv hΩ hf hv_bdry x : E) = hf.forwardSol x.1 b := rfl

@[simp, grind =]
theorem caratheodoryDomainFlowEquiv_symm_apply {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0) (y : Ω) :
    ((caratheodoryDomainFlowEquiv hΩ hf hv_bdry).symm y : E) = hf.backwardSol y.1 a := rfl

/-- **Lemma 3.1 (`\label{lemma:2-1}`, Carathéodory $L^1((0, T))$ bi-Lipschitz estimate)**:
both `caratheodoryDomainFlowEquiv` and its inverse are Lipschitz on `Ω` with constant
`Real.exp (∫ s in a..b, k s)`. -/
theorem lemma_2_1_caratheodory_biLipschitz {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0) :
    LipschitzWith ⟨Real.exp (∫ s in a..b, k s), (Real.exp_pos _).le⟩
        (caratheodoryDomainFlowEquiv hΩ hf hv_bdry) ∧
      LipschitzWith ⟨Real.exp (∫ s in a..b, k s), (Real.exp_pos _).le⟩
        (caratheodoryDomainFlowEquiv hΩ hf hv_bdry).symm := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  · have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf
      (hf.continuousOn_forwardSol x₁.1) (hf.continuousOn_forwardSol x₂.1)
      (hf.integrableOn_comp (hf.continuousOn_forwardSol x₂.1))
      (fun r hr ↦ by
        rw [hf.forwardSol_initial]
        exact hf.forwardSol_eq_add_intervalIntegral x₁.1 r hr)
      (fun r hr ↦ by
        rw [hf.forwardSol_initial]
        exact hf.forwardSol_eq_add_intervalIntegral x₂.1 r hr)
      b (right_mem_Icc.mpr hf.le)
    have hdiff0 : EqOn
        (fun s ↦ ‖zeroExtendVelocity Ω v s (hf.forwardSol x₂.1 s) -
          zeroExtendVelocity Ω v s (hf.forwardSol x₂.1 s)‖) (fun _ ↦ 0) (uIcc a b) :=
      fun _ _ ↦ by simp
    simp only [hf.forwardSol_initial] at hbound
    rw [intervalIntegral.integral_congr hdiff0, intervalIntegral.integral_zero, add_zero] at hbound
    change dist (hf.forwardSol x₁.1 b) (hf.forwardSol x₂.1 b) ≤
      Real.exp (∫ s in a..b, k s) * dist x₁.1 x₂.1
    rw [dist_eq_norm, dist_eq_norm, mul_comm]
    exact hbound
  · have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf
      (hf.continuousOn_backwardSol y₁.1) (hf.continuousOn_backwardSol y₂.1)
      (hf.integrableOn_comp (hf.continuousOn_backwardSol y₂.1))
      (fun r hr ↦ by
        rw [hf.backwardSol_terminal]
        exact hf.backwardSol_eq_sub_intervalIntegral y₁.1 r hr)
      (fun r hr ↦ by
        rw [hf.backwardSol_terminal]
        exact hf.backwardSol_eq_sub_intervalIntegral y₂.1 r hr)
      a (left_mem_Icc.mpr hf.le)
    have hdiff0 : EqOn
        (fun s ↦ ‖zeroExtendVelocity Ω v s (hf.backwardSol y₂.1 s) -
          zeroExtendVelocity Ω v s (hf.backwardSol y₂.1 s)‖) (fun _ ↦ 0) (uIcc a b) :=
      fun _ _ ↦ by simp
    simp only [hf.backwardSol_terminal] at hbound
    rw [intervalIntegral.integral_congr hdiff0, intervalIntegral.integral_zero, add_zero] at hbound
    change dist (hf.backwardSol y₁.1 a) (hf.backwardSol y₂.1 a) ≤
      Real.exp (∫ s in a..b, k s) * dist y₁.1 y₂.1
    rw [dist_eq_norm, dist_eq_norm, mul_comm]
    exact hbound

/-- **Lemma 3.1 (`\label{lemma:2-1}`, Carathéodory a.e. ODE)**: for every `x ∈ Ω` and `y ∈ Ω`,
the forward flow `t ↦ hf.forwardSol x t` and backward flow `t ↦ hf.backwardSol y t` solve
`∂_t γ(t) = v(t, γ(t))` for a.e. `t ∈ [a, b]` inside `Ω`. -/
theorem lemma_2_1_caratheodory_ode {Ω : Set E} (hΩ : IsOpen Ω)
    {v : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) a b k)
    (hv_bdry : ∀ t ∈ Icc a b, ∀ y ∈ frontier Ω, v t y = 0)
    {x : E} (hx : x ∈ Ω) {y : E} (hy : y ∈ Ω) :
    (∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.forwardSol x) (v t (hf.forwardSol x t)) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.backwardSol y) (v t (hf.backwardSol y t)) t) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.ae_hasDerivAt_forwardSol x, ae_restrict_mem measurableSet_Icc]
      with t hdt ht
    have hmem := caratheodoryForward_mem_of_mem hΩ hf hv_bdry hx t ht
    rwa [zeroExtendVelocity_apply_mem _ _ _ hmem] at hdt
  · filter_upwards [hf.ae_hasDerivAt_backwardSol y, ae_restrict_mem measurableSet_Icc]
      with t hdt ht
    have hmem := caratheodoryBackward_mem_of_mem hΩ hf hv_bdry hy t ht
    rwa [zeroExtendVelocity_apply_mem _ _ _ hmem] at hdt

end CaratheodoryDomainFlow

section MultiStepCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma piecewiseConstVelocity_eq_zero_of_not {N : ℕ} (vs : Fin N → E → E) {t : ℝ}
    (hex : ¬ ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1) (x : E) :
    piecewiseConstVelocity vs t x = 0 := by
  classical
  change (if h : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 then vs (Classical.choose h) x
    else 0) = 0
  exact dite_eq_right fun h ↦ (hex h).elim

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma piecewiseConstVelocity_eq_of_mem_Ioc {N : ℕ} (vs : Fin N → E → E) (k : Fin N)
    {t : ℝ} (ht1 : (k : ℝ) < t) (ht2 : t ≤ (k : ℝ) + 1) (x : E) :
    piecewiseConstVelocity vs t x = vs k x := by
  classical
  have hex : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 := ⟨k, ht1, ht2⟩
  change (if h : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 then vs (Classical.choose h) x
    else 0) = vs k x
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have h1 : ((Classical.choose hex : Fin N) : ℕ) < (k : ℕ) + 1 :=
    (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hspec.1, ht2])
  have h2 : (k : ℕ) < ((Classical.choose hex : Fin N) : ℕ) + 1 :=
    (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hspec.2, ht1])
  congr 1
  exact Fin.ext (by omega)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma piecewiseConstVelocity_eq_sum {N : ℕ} (vs : Fin N → E → E) (x : E) :
    (fun t ↦ piecewiseConstVelocity vs t x) =
      fun t ↦ ∑ i : Fin N, (Ioc (i : ℝ) ((i : ℝ) + 1)).indicator (fun _ ↦ vs i x) t := by
  classical
  ext t
  by_cases hex : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1
  · have ⟨i₀, hi₀1, hi₀2⟩ := hex
    have huniq : ∀ j : Fin N, t ∈ Ioc (j : ℝ) ((j : ℝ) + 1) → j = i₀ := fun j hj ↦ by
      have h1 : (j : ℕ) < (i₀ : ℕ) + 1 :=
        (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hj.1, hi₀2])
      have h2 : (i₀ : ℕ) < (j : ℕ) + 1 :=
        (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hj.2, hi₀1])
      exact Fin.ext (by omega)
    rw [piecewiseConstVelocity_eq_of_mem_Ioc vs i₀ hi₀1 hi₀2 x]
    refine Eq.symm ((Finset.sum_eq_single i₀
      (fun j _ hj ↦ Set.indicator_of_notMem (fun hmem ↦ hj (huniq j hmem)) _)
      (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)).trans ?_)
    exact Set.indicator_of_mem (s := Ioc (i₀ : ℝ) ((i₀ : ℝ) + 1)) ⟨hi₀1, hi₀2⟩ _
  · rw [piecewiseConstVelocity_eq_zero_of_not vs hex x]
    refine Eq.symm (Finset.sum_eq_zero fun j _ ↦ ?_)
    exact Set.indicator_of_notMem (fun (hj : t ∈ Ioc (j : ℝ) ((j : ℝ) + 1)) ↦ hex ⟨j, hj.1, hj.2⟩) _

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Remark 3.8**: any finite family of globally
`L`-Lipschitz velocities `vs : Fin N → E → E` defines an $L^1([0, N])$-Carathéodory-Lipschitz
piecewise-constant-in-time vector field `piecewiseConstVelocity vs` with constant weight `L`. -/
theorem piecewiseConstVelocity_isCaratheodoryLipschitzOn {N : ℕ} (vs : Fin N → E → E)
    {L : ℝ≥0} (hvs : ∀ i, LipschitzWith L (vs i)) :
    ODE.IsCaratheodoryLipschitzOn (piecewiseConstVelocity vs) 0 (N : ℝ) (fun _ ↦ (L : ℝ)) := by
  classical
  refine ⟨Nat.cast_nonneg N, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ L.coe_nonneg, fun x ↦ ?_, ?_,
    Eventually.of_forall fun t x y ↦ ?_⟩
  · rw [piecewiseConstVelocity_eq_sum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    exact aestronglyMeasurable_const.indicator measurableSet_Ioc
  · rw [piecewiseConstVelocity_eq_sum]
    refine MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact (integrableOn_const (C := vs i 0) (hs := measure_Icc_lt_top.ne)).indicator
      measurableSet_Ioc
  · by_cases hex : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1
    · obtain ⟨i₀, hi₀1, hi₀2⟩ := hex
      rw [piecewiseConstVelocity_eq_of_mem_Ioc vs i₀ hi₀1 hi₀2 x,
        piecewiseConstVelocity_eq_of_mem_Ioc vs i₀ hi₀1 hi₀2 y, ← dist_eq_norm, ← dist_eq_norm]
      exact (hvs i₀).dist_le_mul x y
    · rw [piecewiseConstVelocity_eq_zero_of_not vs hex x,
        piecewiseConstVelocity_eq_zero_of_not vs hex y, sub_self, norm_zero]
      exact mul_nonneg L.coe_nonneg (norm_nonneg _)

/-- **Remark 3.8 (`\label{sec:remark-time-dependency}`, Carathéodory flow equivalence)**:
for every `m ≤ N` and `x : E`, the Carathéodory `forwardSol` of `piecewiseConstVelocity vs`
evaluated at integer time `t = m` coincides with the sequential composition of autonomous
unit-time flows `sequentialAutonomousFlow vs hvs m hm x`. -/
theorem caratheodoryForwardSol_piecewiseConstVelocity_eq {N : ℕ} (vs : Fin N → E → E)
    {L : ℝ≥0} (hvs : ∀ i, LipschitzWith L (vs i)) (m : ℕ) (hm : m ≤ N) (x : E) :
    (piecewiseConstVelocity_isCaratheodoryLipschitzOn vs hvs).forwardSol x (m : ℝ) =
      sequentialAutonomousFlow vs hvs m hm x := by
  classical
  let hf := piecewiseConstVelocity_isCaratheodoryLipschitzOn vs hvs
  induction m generalizing x with
  | zero =>
    rw [Nat.cast_zero, hf.forwardSol_initial, sequentialAutonomousFlow_zero]
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    let idx : Fin N := ⟨m, hm⟩
    let y₀ : E := sequentialAutonomousFlow vs hvs m hm_le x
    let g : ℝ → E := fun t ↦ ODE.globalSolution (vs idx) (hvs idx) y₀ (t - (m : ℝ))
    have hg_cont : ContinuousOn g (Icc (m : ℝ) ((m : ℝ) + 1)) :=
      ((continuous_iff_continuousAt.mpr fun s ↦
        (ODE.hasDerivAt_globalSolution (vs idx) (hvs idx) y₀ s).continuousAt).comp
        (continuous_id.sub continuous_const)).continuousOn
    have hsub : Icc (m : ℝ) ((m : ℝ) + 1) ⊆ Icc (0 : ℝ) (N : ℝ) :=
      Icc_subset_Icc (Nat.cast_nonneg m) (by exact_mod_cast hm)
    have hf_sub : ODE.IsCaratheodoryLipschitzOn (piecewiseConstVelocity vs)
        (m : ℝ) ((m : ℝ) + 1) (fun _ ↦ (L : ℝ)) :=
      ⟨by linarith, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ L.coe_nonneg,
        fun z ↦ (hf.aestronglyMeasurable z).mono_set hsub,
        hf.integrableOn_zero.mono_set hsub,
        ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩
    have hsol1 : ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1),
        hf.forwardSol x t =
          y₀ + ∫ s in (m : ℝ)..t, piecewiseConstVelocity vs s (hf.forwardSol x s) := by
      intro t ht
      have hm_ab : (m : ℝ) ∈ Icc (0 : ℝ) (N : ℝ) :=
        ⟨Nat.cast_nonneg m, Nat.cast_le.mpr hm_le⟩
      have ht_ab : t ∈ Icc (0 : ℝ) (N : ℝ) := hsub ht
      have h1 := hf.forwardSol_eq_add_intervalIntegral x (m : ℝ) hm_ab
      have h2 := hf.forwardSol_eq_add_intervalIntegral x t ht_ab
      have hf_all := hf.integrableOn_comp (hf.continuousOn_forwardSol x)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_Icc hf_all (left_mem_Icc.mpr hf.le) hm_ab hm_ab.1)
        (intervalIntegrable_sub_Icc hf_all hm_ab ht_ab ht.1)
      rw [h2, ← hsplit, ← add_assoc, ← h1, ih hm_le x]
    have hg_eq : ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1),
        g t = y₀ + ∫ s in (m : ℝ)..t, vs idx (g s) := by
      intro t ht
      have hderiv : ∀ s ∈ Icc (m : ℝ) t,
          HasDerivAt g (vs idx (g s)) s := fun s _ ↦
        (ODE.hasDerivAt_globalSolution (vs idx) (hvs idx) y₀ (s - (m : ℝ))).comp_sub_const
          s (m : ℝ)
      have hint_g : IntervalIntegrable (fun s ↦ vs idx (g s)) volume (m : ℝ) t :=
        ((hvs idx).continuous.continuousOn.comp
          (hg_cont.mono (Icc_subset_Icc_right ht.2)) (mapsTo_image _ _)).intervalIntegrable_of_Icc
          ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact hderiv s hs) hint_g
      have hg0 : g (m : ℝ) = y₀ := by simp [g]
      rw [hftc, hg0, add_sub_cancel]
    have hg_eq_pw : ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1),
        g t = y₀ + ∫ s in (m : ℝ)..t, piecewiseConstVelocity vs s (g s) := by
      intro t ht
      have hcongr : ∀ s ∈ uIoc (m : ℝ) t,
          piecewiseConstVelocity vs s (g s) = vs idx (g s) := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        exact piecewiseConstVelocity_eq_of_mem_Ioc vs idx hs.1 (hs.2.trans ht.2) (g s)
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
      exact hg_eq t ht
    have huniq := ODE.norm_sub_le_of_eq_add_intervalIntegral hf_sub
      ((hf.continuousOn_forwardSol x).mono hsub) hg_cont
      (hf_sub.integrableOn_comp hg_cont)
      (fun r hr ↦ by
        have hm0 := hsol1 (m : ℝ) (left_mem_Icc.mpr (by linarith))
        rw [intervalIntegral.integral_same, add_zero] at hm0
        rw [hm0]; exact hsol1 r hr)
      (fun r hr ↦ by
        have hm0 : g (m : ℝ) = y₀ := by simp [g]
        rw [hm0]; exact hg_eq_pw r hr)
      ((m : ℝ) + 1) (right_mem_Icc.mpr (by linarith))
    have hm_diff : ‖hf.forwardSol x (m : ℝ) - g (m : ℝ)‖ = 0 := by
      simp [g, y₀, ih hm_le x]
    have hdiff0 : (∫ s in (m : ℝ)..((m : ℝ) + 1),
        ‖piecewiseConstVelocity vs s (g s) - piecewiseConstVelocity vs s (g s)‖) = 0 := by
      simp
    rw [hm_diff, hdiff0, add_zero, zero_mul] at huniq
    have hend : hf.forwardSol x ((m : ℝ) + 1) = g ((m : ℝ) + 1) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp huniq)
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, hend]
    simp [sequentialAutonomousFlow_succ, g, y₀, idx]

end MultiStepCaratheodory

section GreedyVsJoint

/-- 1D two-step registration objective for two constant velocities `(v₁, v₂)` on `[0, 1]`
with target image `φ_e(x) = φ_a(x - 1)` (`L²` mismatch `(1/2) (1 - v₁ - v₂)^2` plus control
regularization `γ (v₁^2 + v₂^2)`). -/
@[expose]
def twoStepToyObjective (γ v₁ v₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - v₁ - v₂) ^ 2 + γ * (v₁ ^ 2 + v₂ ^ 2)

theorem twoStepToyObjective_def (γ v₁ v₂ : ℝ) :
    twoStepToyObjective γ v₁ v₂ = (1 / 2 : ℝ) * (1 - v₁ - v₂) ^ 2 + γ * (v₁ ^ 2 + v₂ ^ 2) :=
  rfl

/-- **Remark 3.8 (line 765): sequential greedy optimization is strictly suboptimal compared to
simultaneous joint optimization.**
For any regularization weight `γ > 0`, choosing `v₁` greedily to minimize `J(v₁, 0)` and then
choosing `v₂` to minimize `J(v₁, v₂)` yields a strictly larger objective value than the global
joint minimum over `(v₁, v₂)`. -/
theorem greedy_multistep_not_eq_joint_min {γ : ℝ} (hγ : 0 < γ) :
    ∃ (v₁_greedy v₂_greedy v₁_joint v₂_joint : ℝ),
      IsMinOn (fun v₁ ↦ twoStepToyObjective γ v₁ 0) Set.univ v₁_greedy ∧
      IsMinOn (fun v₂ ↦ twoStepToyObjective γ v₁_greedy v₂) Set.univ v₂_greedy ∧
      (∀ u₁ u₂ : ℝ, twoStepToyObjective γ v₁_joint v₂_joint ≤ twoStepToyObjective γ u₁ u₂) ∧
      twoStepToyObjective γ v₁_joint v₂_joint <
        twoStepToyObjective γ v₁_greedy v₂_greedy := by
  let v₁_g : ℝ := 1 / (1 + 2 * γ)
  let v₂_g : ℝ := (2 * γ) / ((1 + 2 * γ) ^ 2)
  let v₁_j : ℝ := 1 / (2 + 2 * γ)
  let v₂_j : ℝ := 1 / (2 + 2 * γ)
  have hd1 : 0 < 1 + 2 * γ := by linarith
  have hd2 : 0 < 2 + 2 * γ := by linarith
  refine ⟨v₁_g, v₂_g, v₁_j, v₂_j, ?_, ?_, ?_, ?_⟩
  · intro u₁ _
    have hid : twoStepToyObjective γ u₁ 0 - twoStepToyObjective γ v₁_g 0 =
        ((1 + 2 * γ) / 2) * (u₁ - v₁_g) ^ 2 := by
      dsimp only [twoStepToyObjective, v₁_g]
      field_simp [hd1.ne']
      ring
    have hnn : 0 ≤ twoStepToyObjective γ u₁ 0 - twoStepToyObjective γ v₁_g 0 := by
      rw [hid]
      positivity
    exact sub_nonneg.mp hnn
  · intro u₂ _
    have hid : twoStepToyObjective γ v₁_g u₂ - twoStepToyObjective γ v₁_g v₂_g =
        ((1 + 2 * γ) / 2) * (u₂ - v₂_g) ^ 2 := by
      dsimp only [twoStepToyObjective, v₁_g, v₂_g]
      field_simp [hd1.ne']
      ring
    have hnn : 0 ≤ twoStepToyObjective γ v₁_g u₂ - twoStepToyObjective γ v₁_g v₂_g := by
      rw [hid]
      positivity
    exact sub_nonneg.mp hnn
  · intro u₁ u₂
    have hid : twoStepToyObjective γ u₁ u₂ - twoStepToyObjective γ v₁_j v₂_j =
        (1 / 2 : ℝ) * ((u₁ - v₁_j) + (u₂ - v₂_j)) ^ 2 +
          γ * ((u₁ - v₁_j) ^ 2 + (u₂ - v₂_j) ^ 2) := by
      dsimp only [twoStepToyObjective, v₁_j, v₂_j]
      field_simp [hd2.ne']
      ring
    have hnn : 0 ≤ twoStepToyObjective γ u₁ u₂ - twoStepToyObjective γ v₁_j v₂_j := by
      rw [hid]
      positivity
    exact sub_nonneg.mp hnn
  · have hid : twoStepToyObjective γ v₁_g v₂_g - twoStepToyObjective γ v₁_j v₂_j =
        γ / (2 * (1 + γ) * (1 + 2 * γ) ^ 3) := by
      dsimp only [twoStepToyObjective, v₁_g, v₂_g, v₁_j, v₂_j]
      field_simp [hd1.ne', hd2.ne', (by linarith : 1 + γ ≠ 0)]
      ring
    have hpos : 0 < twoStepToyObjective γ v₁_g v₂_g - twoStepToyObjective γ v₁_j v₂_j := by
      rw [hid]
      positivity
    exact sub_pos.mp hpos

end GreedyVsJoint

section ConcreteWitnesses

private lemma globalSolution_scaled_sin_gt {v₀ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv₀ : ∀ x, v₀ x = c * Real.sin (Real.pi * x)) {L : ℝ≥0} (hlip : LipschitzWith L v₀)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    x₀ < ODE.globalSolution v₀ hlip x₀ 1 ∧ ODE.globalSolution v₀ hlip x₀ 1 ∈ Ioo (0 : ℝ) 1 := by
  let v : ℝ → ℝ → ℝ := fun _ ↦ v₀
  let f : ℝ → ℝ := fun t ↦ charFlow v 0 t x₀
  have hv_cont : ∀ x, Continuous (fun t ↦ v t x) := fun _ ↦ continuous_const
  have hv_lip : ∀ t, LipschitzWith L (v t) := fun _ ↦ hlip
  have hv_bdry : ∀ t, ∀ y ∈ frontier (Ioo (0 : ℝ) 1), v t y = 0 := fun _ y hy ↦ by
    rw [frontier_Ioo (zero_lt_one' ℝ)] at hy
    rcases hy with rfl | rfl <;> simp [v, hv₀]
  have hf_mem : ∀ t : ℝ, f t ∈ Ioo (0 : ℝ) 1 := fun t ↦
    charFlow_mem_of_mem v hv_cont hv_lip isOpen_Ioo hv_bdry hx₀ 0 t
  have hf_mono : StrictMono f := strictMono_of_deriv_pos fun t ↦ by
    have hmem := hf_mem t
    rw [(charFlow_hasDerivAt v hv_cont hv_lip 0 t x₀).deriv]
    dsimp only [v]
    rw [hv₀]
    exact mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hmem.1)
      (mul_lt_of_lt_one_right Real.pi_pos hmem.2))
  have hf_eq : f 1 = ODE.globalSolution v₀ hlip x₀ 1 := by
    simpa [f, v, sub_zero] using charFlow_autonomous_eq_globalSolution v₀ hlip 0 1 x₀
  have hf0 : f 0 = x₀ := charFlow_self v 0 x₀
  exact ⟨by simpa only [hf0, hf_eq] using hf_mono (zero_lt_one' ℝ), hf_eq ▸ hf_mem 1⟩

/-- **Concrete, non-degenerate, time-discontinuous intended-domain witness**:
on `Ω = Ioo (0 : ℝ) 1` with `v(t, x) = (1 on (0, 1], 2 on (1, 2]) · sin(π x)` and `k _ = 2 * π` on
`[0, 2]`, `t ↦ v t (1 / 2)` is discontinuous at `t = 1`, `zeroExtendVelocity Ω v` is
$L^1$-Carathéodory-Lipschitz on `[0, 2]`, `caratheodoryDomainFlowEquiv` is bi-Lipschitz
(`lemma_2_1_caratheodory_biLipschitz`), trajectories from `1 / 2` solve the ODE a.e.
(`lemma_2_1_caratheodory_ode`), and `1 / 2 < τ_{0,2}(1 / 2)` so `τ_{0,2} ≠ Equiv.refl _`. -/
theorem lemma_2_1_caratheodory_witness :
    let Ω : Set ℝ := Ioo (0 : ℝ) 1
    let v : ℝ → ℝ → ℝ :=
      piecewiseConstVelocity
        ![fun x ↦ Real.sin (Real.pi * x), fun x ↦ 2 * Real.sin (Real.pi * x)]
    let k : ℝ → ℝ := fun _ ↦ 2 * Real.pi
    ¬ Continuous (fun t ↦ v t (1 / 2)) ∧
      ∃ (hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) 0 2 k)
        (hv_bdry : ∀ t ∈ Icc (0 : ℝ) 2, ∀ y ∈ frontier Ω, v t y = 0),
        (LipschitzWith ⟨Real.exp (∫ s in (0 : ℝ)..2, k s), (Real.exp_pos _).le⟩
            (caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry) ∧
          LipschitzWith ⟨Real.exp (∫ s in (0 : ℝ)..2, k s), (Real.exp_pos _).le⟩
            (caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry).symm) ∧
        ((∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
            HasDerivAt (hf.forwardSol (1 / 2)) (v t (hf.forwardSol (1 / 2) t)) t) ∧
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
            HasDerivAt (hf.backwardSol (1 / 2)) (v t (hf.backwardSol (1 / 2) t)) t)) ∧
        1 / 2 < (caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry
          ⟨1 / 2, by norm_num, by norm_num⟩ : ℝ) ∧
        caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry ≠ Equiv.refl _ := by
  let Ω : Set ℝ := Ioo (0 : ℝ) 1
  let vs : Fin 2 → ℝ → ℝ :=
    ![fun x ↦ Real.sin (Real.pi * x), fun x ↦ 2 * Real.sin (Real.pi * x)]
  let v : ℝ → ℝ → ℝ := piecewiseConstVelocity vs
  let k : ℝ → ℝ := fun _ ↦ 2 * Real.pi
  let L : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  have hvs : ∀ i : Fin 2, LipschitzWith L (vs i) := fun i ↦ by
    have hsin_lip : ∀ c : ℝ, 0 ≤ c → c ≤ 2 →
        LipschitzWith L (fun x : ℝ ↦ c * Real.sin (Real.pi * x)) := fun c hc0 hc2 ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hs := Real.lipschitzWith_sin.dist_le_mul (Real.pi * x) (Real.pi * y)
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
          abs_of_pos Real.pi_pos] at hs
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc0]
        calc c * |Real.sin (Real.pi * x) - Real.sin (Real.pi * y)|
          _ ≤ c * (Real.pi * |x - y|) := mul_le_mul_of_nonneg_left hs hc0
          _ = (c * Real.pi) * |x - y| := by ring
          _ ≤ (2 * Real.pi) * |x - y| := by gcongr
    fin_cases i
    · simpa [vs] using hsin_lip 1 (by norm_num) (by norm_num)
    · simpa [vs] using hsin_lip 2 (by norm_num) (by norm_num)
  have hdisc : ¬ Continuous (fun t ↦ v t (1 / 2)) := fun hc ↦ by
    have hsin_half : Real.sin (Real.pi * 2⁻¹) = 1 := by
      rw [← div_eq_mul_inv, Real.sin_pi_div_two]
    have hv1 : v 1 (1 / 2) = 1 := by
      rw [show v 1 (1 / 2) = vs 0 (1 / 2) from
        piecewiseConstVelocity_eq_of_mem_Ioc vs 0 (t := 1) (by norm_num) (by norm_num) (1 / 2)]
      simp [vs, hsin_half]
    have ht1 : Tendsto (fun t ↦ v t (1 / 2)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa only [hv1] using
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t ↦ v t (1 / 2)) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
      refine (tendsto_const_nhds (x := (2 : ℝ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with t ht
      rw [show v t (1 / 2) = vs 1 (1 / 2) from piecewiseConstVelocity_eq_of_mem_Ioc vs 1 (t := t)
        (by simpa using ht.1) (by norm_num; linarith [ht.2]) (1 / 2)]
      simp [vs, hsin_half]
    exact absurd (tendsto_nhds_unique ht1 ht2) (by norm_num)
  have hv_bdry_all : ∀ t : ℝ, ∀ y ∈ frontier Ω, v t y = 0 := fun t y hy ↦ by
    rw [frontier_Ioo (zero_lt_one' ℝ)] at hy
    have hvs_bdry : ∀ i : Fin 2, vs i y = 0 := fun i ↦ by
      fin_cases i <;> rcases hy with rfl | rfl <;> simp [vs]
    by_cases h : ∃ i : Fin 2, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1
    · obtain ⟨i₀, hi₀1, hi₀2⟩ := h
      rw [show v t y = vs i₀ y from piecewiseConstVelocity_eq_of_mem_Ioc vs i₀ hi₀1 hi₀2 y]
      exact hvs_bdry i₀
    · exact piecewiseConstVelocity_eq_zero_of_not vs h y
  have hv_bdry : ∀ t ∈ Icc (0 : ℝ) 2, ∀ y ∈ frontier Ω, v t y = 0 := fun t _ ↦ hv_bdry_all t
  have hf_pw := piecewiseConstVelocity_isCaratheodoryLipschitzOn vs hvs
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hf : ODE.IsCaratheodoryLipschitzOn (zeroExtendVelocity Ω v) 0 2 k := by
    refine zeroExtendVelocity_isCaratheodoryLipschitzOn isOpen_Ioo (by norm_num)
      (integrableOn_const (hs :=
        measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ by positivity)
      (fun x _ ↦ by simpa only [hcast2] using hf_pw.aestronglyMeasurable x)
      ?_ ?_ (Eventually.of_forall hv_bdry_all)
    · rw [show (fun t ↦ zeroExtendVelocity Ω v t 0) = 0 from
        funext fun t ↦ zeroExtendVelocity_apply_notMem Ω v t (by simp [Ω])]
      exact integrableOn_zero
    · refine Eventually.of_forall fun t ↦ ?_
      have hto : Real.toNNReal (k t) = L := NNReal.eq (Real.coe_toNNReal (k t) (by positivity))
      rw [hto]
      refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
      by_cases h : ∃ i : Fin 2, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1
      · obtain ⟨i₀, hi₀1, hi₀2⟩ := h
        rw [show v t x = vs i₀ x from piecewiseConstVelocity_eq_of_mem_Ioc vs i₀ hi₀1 hi₀2 x,
          show v t y = vs i₀ y from piecewiseConstVelocity_eq_of_mem_Ioc vs i₀ hi₀1 hi₀2 y]
        exact (hvs i₀).dist_le_mul x y
      · simp only [v, piecewiseConstVelocity_eq_zero_of_not vs h, dist_self]
        exact mul_nonneg (by positivity) dist_nonneg
  have hx0_mem : (1 / 2 : ℝ) ∈ Ω := ⟨by norm_num, by norm_num⟩
  let x₀ : Ω := ⟨1 / 2, hx0_mem⟩
  have hsol_eq : hf.forwardSol (1 / 2) 2 = hf_pw.forwardSol (1 / 2) 2 := by
    have heq : EqOn (hf.forwardSol (1 / 2)) (hf_pw.forwardSol (1 / 2))
        (Icc (0 : ℝ) ((2 : ℕ) : ℝ)) := by
      refine hf_pw.eqOn_forwardSol_of_eq_add_intervalIntegral
        (by rw [hcast2]; exact hf.continuousOn_forwardSol (1 / 2)) fun t ht ↦ ?_
      rw [hcast2] at ht
      have hfor := hf.forwardSol_eq_add_intervalIntegral (1 / 2) t ht
      have hcongr : EqOn (fun s ↦ zeroExtendVelocity Ω v s (hf.forwardSol (1 / 2) s))
          (fun s ↦ v s (hf.forwardSol (1 / 2) s)) (uIcc (0 : ℝ) t) := fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact zeroExtendVelocity_apply_mem Ω v s
          (caratheodoryForward_mem_of_mem isOpen_Ioo hf hv_bdry hx0_mem s ⟨hs.1, hs.2.trans ht.2⟩)
      rwa [intervalIntegral.integral_congr hcongr] at hfor
    simpa only [hcast2] using heq (by rw [hcast2]; exact ⟨by norm_num, le_rfl⟩)
  have hpw_seq : hf_pw.forwardSol (1 / 2) 2 = sequentialAutonomousFlow vs hvs 2 le_rfl (1 / 2) := by
    simpa only [hcast2] using
      caratheodoryForwardSol_piecewiseConstVelocity_eq vs hvs 2 le_rfl (1 / 2)
  have hstep1 := globalSolution_scaled_sin_gt zero_lt_one
    (fun x ↦ by simp [vs]) (hvs ⟨0, by omega⟩) hx0_mem
  have hstep2 := (globalSolution_scaled_sin_gt zero_lt_two
    (fun x ↦ by simp [vs]) (hvs ⟨1, by omega⟩) hstep1.2).1
  have hgt : 1 / 2 < (caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry x₀ : ℝ) := by
    rw [caratheodoryDomainFlowEquiv_apply, hsol_eq, hpw_seq, sequentialAutonomousFlow_succ,
      sequentialAutonomousFlow_succ, sequentialAutonomousFlow_zero]
    exact hstep1.1.trans hstep2
  have hne : caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry ≠ Equiv.refl _ := fun heq ↦ by
    have hval := congrArg (fun e : Ω ≃ Ω ↦ (e x₀ : ℝ)) heq
    change (caratheodoryDomainFlowEquiv isOpen_Ioo hf hv_bdry x₀ : ℝ) = 1 / 2 at hval
    linarith
  exact ⟨hdisc, hf, hv_bdry, lemma_2_1_caratheodory_biLipschitz isOpen_Ioo hf hv_bdry,
    lemma_2_1_caratheodory_ode isOpen_Ioo hf hv_bdry hx0_mem hx0_mem, hgt, hne⟩

end ConcreteWitnesses

end Papers.arxiv_2305_03020
