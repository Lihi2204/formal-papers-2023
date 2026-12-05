module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris van de Klundert, Roberto Cominetti,
   Yun Liu, Qingxia Kong, "The interdependence between hospital choice and waiting time -- with
   a case study in urban China", arXiv:2306.16256, https://arxiv.org/abs/2306.16256v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16256.DelayInverse
public import Papers.arxiv_2306_16256.RandomUtility
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-!
# Endogenous Choice-and-Waiting-Time Equilibrium and Convex Optimization

Formalizes the coupled equilibrium system, reduced waiting-time formulation, strictly convex
smooth optimization characterization, recession coercivity, and existence/uniqueness theorems
(Theorems 2 and 3, Remark on zero-flow equilibria, and Appendix A) of
`choiceandwaiting.tex` (`arXiv:2306.16256`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2306_16256.IsEquilibriumWithOptOut`,
  `Papers.arxiv_2306_16256.IsReducedEquilibriumWithOptOut`,
  `Papers.arxiv_2306_16256.isEquilibriumWithOptOut_iff_reduced`
* `Papers.arxiv_2306_16256.remark_nonneg_flow_and_wait`,
  `Papers.arxiv_2306_16256.remark_zero_flow_of_choiceProb_eq_zero`,
  `Papers.arxiv_2306_16256.remark_zero_flow_of_bounded_noise`
* `Papers.arxiv_2306_16256.objWithOptOut`, `Papers.arxiv_2306_16256.hasFDerivAt_objWithOptOut`,
  `Papers.arxiv_2306_16256.contDiff_one_objWithOptOut`,
  `Papers.arxiv_2306_16256.strictConvexOn_univ_objWithOptOut`
* `Papers.arxiv_2306_16256.theorem_2_equilibrium_withOptOut`
* `Papers.arxiv_2306_16256.NonSaturation`,
  `Papers.arxiv_2306_16256.IsEquilibriumNoOptOut`,
  `Papers.arxiv_2306_16256.IsReducedEquilibriumNoOptOut`,
  `Papers.arxiv_2306_16256.objNoOptOut`,
  `Papers.arxiv_2306_16256.theorem_3_equilibrium_noOptOut`
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16256

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

/-! ### 1. General Existence and Uniqueness of Minimizers via Positive Recession -/

section RecessionCoercivity

private lemma isProper_coe_ereal {E : Type*} [Zero E] (f : E → ℝ) :
    TauCeti.IsProper (fun x : E ↦ (f x : EReal)) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

private lemma convex_epigraph_coe_ereal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hf.convex_epigraph

private lemma lowerSemicontinuous_coe_ereal {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hf : Continuous f) : LowerSemicontinuous (fun x : E ↦ (f x : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

private lemma tendsto_recessionQuotient_coe_ereal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (x₀ d : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ * (f (x₀ + t • d) - f x₀) : ℝ) : EReal)) atTop
      (𝓝 (TauCeti.recessionFun (fun x : E ↦ (f x : EReal)) d)) := by
  have ht := TauCeti.tendsto_recessionQuotient_atTop_recessionFun
    (isProper_coe_ereal f) (convex_epigraph_coe_ereal hf_conv)
    (lowerSemicontinuous_coe_ereal hf_cont) (x₀ := x₀) (EReal.coe_ne_top _) d
  exact ht.congr fun t ↦ by simp [EReal.coe_mul, EReal.coe_sub]

private lemma monotoneOn_recessionQuotient_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf_conv : ConvexOn ℝ univ f) (x₀ d : E) :
    MonotoneOn (fun t : ℝ ↦ t⁻¹ * (f (x₀ + t • d) - f x₀)) (Ioi 0) := by
  intro s hs t ht hst
  have hm := TauCeti.monotoneOn_recessionQuotient (isProper_coe_ereal f)
    (convex_epigraph_coe_ereal hf_conv) (x₀ := x₀) (EReal.coe_ne_top _) d hs ht hst
  simpa only [EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] using hm

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (a i))) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, g i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_atTop_of_exists_atTop {ι : Type*} [Finite ι] (s : Finset ι)
    {g : ι → ℝ → ℝ} {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : Tendsto (g i₀) atTop atTop)
    (hbdd : ∀ j : ι, ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, B ≤ g j t) :
    Tendsto (fun t : ℝ ↦ ∑ j ∈ s, g j t) atTop atTop := by
  classical
  choose B hB using hbdd
  have hall : ∀ᶠ t : ℝ in atTop, ∀ j : ι, B j ≤ g j t := eventually_all.mpr hB
  have hsum_top : Tendsto (fun t : ℝ ↦ g i₀ t + ∑ j ∈ s.erase i₀, B j) atTop atTop :=
    htop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hsum_top
  filter_upwards [hall] with t ht
  rw [← Finset.add_sum_erase s (fun j ↦ g j t) hi₀]
  exact add_le_add_right (Finset.sum_le_sum fun j _ ↦ ht j) (g i₀ t)

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma convexOn_univ_finset_sum_real {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ univ (g i)) :
    ConvexOn ℝ univ (fun x : E ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_cocompact_of_recessionFun_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hrec : ∀ d : E, d ≠ 0 → (0 : EReal) < TauCeti.recessionFun (fun x : E ↦ (f x : EReal)) d) :
    Tendsto f (cocompact E) atTop := by
  by_cases hsub : Subsingleton E
  · have := hsub
    rw [(Filter.hasBasis_cocompact.tendsto_iff Filter.atTop_basis)]
    intro M _
    exact ⟨univ, (Set.toFinite univ).isCompact, fun w hw ↦ absurd (mem_univ w) hw⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have := hsub
    have hsphere_comp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hlsc : LowerSemicontinuous (TauCeti.recessionFun (fun x : E ↦ (f x : EReal))) :=
      TauCeti.lowerSemicontinuous_recessionFun (isProper_coe_ereal f)
        (convex_epigraph_coe_ereal hf_conv) (lowerSemicontinuous_coe_ereal hf_cont)
    let V : ℕ → Set E := fun n ↦
      {d : E | (((1 / ((n : ℝ) + 1) : ℝ)) : EReal) <
        TauCeti.recessionFun (fun x : E ↦ (f x : EReal)) d}
    have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n ↦
      isOpen_iff_mem_nhds.mpr fun d hd ↦ hlsc d _ hd
    have hV_cov : Metric.sphere (0 : E) 1 ⊆ ⋃ n : ℕ, V n := by
      intro d hd
      have hd_ne : d ≠ 0 := by
        intro h0
        rw [Metric.mem_sphere, h0, dist_self] at hd
        exact zero_ne_one hd
      obtain ⟨r, hr_pos, hr_lt⟩ := EReal.exists_between_coe_real (hrec d hd_ne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (EReal.coe_pos.mp hr_pos)
      refine mem_iUnion.mpr ⟨n, lt_trans ?_ hr_lt⟩
      exact EReal.coe_lt_coe_iff.mpr hn
    obtain ⟨Nset, hNset⟩ := hsphere_comp.elim_finite_subcover V hV_open hV_cov
    let Nmax : ℕ := Nset.sup id
    let δ : ℝ := 1 / ((Nmax : ℝ) + 1)
    have hδ_pos : 0 < δ := one_div_pos.mpr (by positivity)
    have hδ_sphere : ∀ d ∈ Metric.sphere (0 : E) 1,
        (δ : EReal) < TauCeti.recessionFun (fun x : E ↦ (f x : EReal)) d := by
      intro d hd
      have hd_mem := hNset hd
      rw [mem_iUnion] at hd_mem
      obtain ⟨n, hn_mem⟩ := hd_mem
      rw [mem_iUnion] at hn_mem
      obtain ⟨hn_in, hdn⟩ := hn_mem
      have hn_le : n ≤ Nmax := Finset.le_sup (f := id) hn_in
      have hδ_le : δ ≤ 1 / ((n : ℝ) + 1) := by
        dsimp [δ]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn_le 1)
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hδ_le) hdn
    have hex_t : ∀ d ∈ Metric.sphere (0 : E) 1,
        ∃ t : ℝ, 0 < t ∧ δ < t⁻¹ * (f (0 + t • d) - f 0) := by
      intro d hd
      have ht := tendsto_recessionQuotient_coe_ereal hf_conv hf_cont 0 d
      obtain ⟨t, ht1, ht2⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (Ioi_mem_nhds (hδ_sphere d hd)))).exists
      exact ⟨t, ht1, EReal.coe_lt_coe_iff.mp ht2⟩
    choose td htd_pos htd_gt using fun d (hd : d ∈ Metric.sphere (0 : E) 1) ↦ hex_t d hd
    let U : Metric.sphere (0 : E) 1 → Set E :=
      fun d ↦ {x : E | δ < (td d.1 d.2)⁻¹ * (f (0 + td d.1 d.2 • x) - f 0)}
    have hU_open : ∀ d : Metric.sphere (0 : E) 1, IsOpen (U d) := by
      intro d
      refine isOpen_lt continuous_const (continuous_const.mul ?_)
      exact (hf_cont.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
        continuous_const
    have hU_cov : Metric.sphere (0 : E) 1 ⊆ ⋃ d : Metric.sphere (0 : E) 1, U d :=
      fun d hd ↦ mem_iUnion.mpr ⟨⟨d, hd⟩, htd_gt d hd⟩
    obtain ⟨S, hS⟩ := hsphere_comp.elim_finite_subcover U hU_open hU_cov
    have hS_ne : S.Nonempty := by
      by_cases hS0 : S = ∅
      · subst hS0; obtain ⟨d, hd⟩ := hsphere_ne; simpa using hS hd
      · exact Finset.nonempty_iff_ne_empty.mpr hS0
    let T₀ : ℝ := max 1 (S.sup' hS_ne fun d ↦ td d.1 d.2)
    have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hunif : ∀ d ∈ Metric.sphere (0 : E) 1, ∀ t : ℝ, T₀ ≤ t →
        f 0 + δ * t ≤ f (t • d) := by
      intro d hd t ht
      have hd_mem := hS hd
      rw [mem_iUnion] at hd_mem
      obtain ⟨d', hd'_in⟩ := hd_mem
      rw [mem_iUnion] at hd'_in
      obtain ⟨hd'_S, hd'_mem⟩ := hd'_in
      have htd'_pos : 0 < td d'.1 d'.2 := htd_pos d'.1 d'.2
      have htd'_le_T₀ : td d'.1 d'.2 ≤ T₀ :=
        le_trans (Finset.le_sup' (fun u : Metric.sphere (0 : E) 1 ↦ td u.1 u.2) hd'_S)
          (le_max_right _ _)
      have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
      have hmono := monotoneOn_recessionQuotient_real hf_conv 0 d htd'_pos ht_pos
        (le_trans htd'_le_T₀ ht)
      have hlt : δ ≤ t⁻¹ * (f (0 + t • d) - f 0) := le_trans (le_of_lt hd'_mem) hmono
      have hmul := mul_le_mul_of_nonneg_right hlt ht_pos.le
      have hmul' : δ * t ≤ f (t • d) - f 0 := by
        calc δ * t ≤ t⁻¹ * (f (0 + t • d) - f 0) * t := hmul
          _ = (t⁻¹ * t) * (f (t • d) - f 0) := by simp only [zero_add]; ring
          _ = f (t • d) - f 0 := by rw [inv_mul_cancel₀ ht_pos.ne', one_mul]
      linarith
    rw [(Filter.hasBasis_cocompact.tendsto_iff Filter.atTop_basis)]
    intro M _
    refine ⟨Metric.closedBall (0 : E) (max T₀ ((M - f 0 + 1) / δ)), isCompact_closedBall _ _, ?_⟩
    intro w hw
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (lt_of_lt_of_le hT₀_pos (le_max_left _ _)) hw.le
    let d : E := ‖w‖⁻¹ • w
    have hd_mem : d ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have hwd : ‖w‖ • d = w := smul_inv_smul₀ hw_pos.ne' w
    have h1 := hunif d hd_mem ‖w‖ (le_trans (le_max_left _ _) hw.le)
    rw [hwd] at h1
    have h2 : (M - f 0 + 1) / δ ≤ ‖w‖ := le_trans (le_max_right _ _) hw.le
    have h3 : M - f 0 + 1 ≤ δ * ‖w‖ := by
      have hmul := mul_le_mul_of_nonneg_left h2 hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    calc M ≤ M + 1 := by norm_num
      _ = f 0 + (M - f 0 + 1) := by ring
      _ ≤ f 0 + δ * ‖w‖ := by linarith [h3]
      _ ≤ f w := h1

/-- Any proper continuous strictly convex function on a finite-dimensional real normed space
whose recession function is strictly positive on `d ≠ 0` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_recessionFun_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_sconv : StrictConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hrec : ∀ d : E, d ≠ 0 → (0 : EReal) < TauCeti.recessionFun (fun x : E ↦ (f x : EReal)) d) :
    ∃! w : E, IsMinOn f univ w := by
  have hlim : Tendsto f (cocompact E) atTop :=
    tendsto_cocompact_of_recessionFun_pos hf_sconv.convexOn hf_cont hrec
  obtain ⟨w₀, hw₀⟩ := hf_cont.exists_forall_le hlim
  refine ⟨w₀, fun w _ ↦ hw₀ w, fun w₁ hw₁ ↦ ?_⟩
  by_contra hne
  have hhalf_pos : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hsum : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
  have hlt := hf_sconv.2 (mem_univ w₁) (mem_univ w₀) hne hhalf_pos hhalf_pos hsum
  have hle1 : f w₁ ≤ f w₀ := hw₁ (mem_univ w₀)
  have hle2 : f w₀ ≤ f ((2 : ℝ)⁻¹ • w₁ + (2 : ℝ)⁻¹ • w₀) := hw₀ _
  simp only [smul_eq_mul] at hlt
  linarith

end RecessionCoercivity

/-! ### 2. First-Order Optimality for Differentiable Convex Functions -/

section ConvexFirstOrder

private lemma convexOn_le_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf_conv : ConvexOn ℝ univ f) {df : E → E →L[ℝ] ℝ}
    (hdf : ∀ w, HasFDerivAt f (df w) w) (w v : E) :
    f w + df w (v - w) ≤ f v := by
  let g : ℝ → ℝ := fun t ↦ f (w + t • (v - w))
  have hg_line : HasDerivAt (fun t : ℝ ↦ w + t • (v - w)) (v - w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v - w)).const_add w
  have hdf0 : HasFDerivAt f (df w) (w + (0 : ℝ) • (v - w)) := by
    simpa only [zero_smul, add_zero] using hdf w
  have hg_deriv : HasDerivAt g (df w (v - w)) 0 := by
    simpa [g, Function.comp_def] using hdf0.comp_hasDerivAt 0 hg_line
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [g]
    simp only [smul_eq_mul]
    have haff : w + (a * t₁ + b * t₂) • (v - w) =
        a • (w + t₁ • (v - w)) + b • (w + t₂ • (v - w)) := by
      calc w + (a * t₁ + b * t₂) • (v - w)
          = (a + b) • w + (a * t₁ + b * t₂) • (v - w) := by rw [hab, one_smul]
        _ = a • (w + t₁ • (v - w)) + b • (w + t₂ • (v - w)) := by module
    rw [haff]
    exact hf_conv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hslope_tendsto : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (df w (v - w))) := by
    rw [hasDerivAt_iff_tendsto_slope] at hg_deriv
    exact hg_deriv.mono_left (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne')
  have hle : df w (v - w) ≤ g 1 - g 0 := by
    refine le_of_tendsto hslope_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hm := hg_conv.slope_mono_adjacent (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ht.1 ht.2
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [sub_zero, div_le_div_iff₀ ht.1 h1t] at hm
    rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
    linarith
  dsimp only [g] at hle
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hle
  linarith

private lemma isMinOn_iff_hasFDerivAt_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf_conv : ConvexOn ℝ univ f) {df : E → E →L[ℝ] ℝ}
    (hdf : ∀ w, HasFDerivAt f (df w) w) (w : E) :
    IsMinOn f univ w ↔ df w = 0 := by
  constructor
  · intro hmin
    ext h
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • h) h 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add w
    have hdf0 : HasFDerivAt f (df w) (w + (0 : ℝ) • h) := by
      simpa only [zero_smul, add_zero] using hdf w
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (w + t • h)) (df w h) 0 := by
      simpa [Function.comp_def] using hdf0.comp_hasDerivAt 0 hline
    have hloc : IsLocalMin (fun t : ℝ ↦ f (w + t • h)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (mem_univ (w + t • h))
    exact hloc.hasDerivAt_eq_zero hcomp
  · intro hdf0 v _
    have hle := convexOn_le_of_hasFDerivAt hf_conv hdf w v
    rw [hdf0, zero_apply, add_zero] at hle
    exact hle

private lemma clm_sum_proj_eq_zero_iff {I : Type*} [Fintype I] (c : I → ℝ) :
    (∑ i : I, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) = 0 ↔
      ∀ i : I, c i = 0 := by
  classical
  constructor
  · intro h i
    have hi := DFunLike.congr_fun h (Pi.single i (1 : ℝ))
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply,
      smul_eq_mul] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · intro hc
    ext h
    simp [hc]

private lemma delayPotential_quotient_bdd_below {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ}
    (hθ : IsDelayMap xBar θ) (d : ℝ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop,
      B ≤ t⁻¹ * (delayPotential xBar θ (t * d) - delayPotential xBar θ 0) := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · refine ⟨0, ?_⟩
    filter_upwards [tendsto_atTop.mp (tendsto_recessionQuotient_delayPotential_neg hθ 0 hneg) 0]
      with t ht
    simpa using ht
  · refine ⟨0, Filter.Eventually.of_forall fun t ↦ ?_⟩
    simp
  · cases hx : xBar with
    | top =>
      have hθt : IsDelayMap ⊤ θ := hx ▸ hθ
      refine ⟨0, ?_⟩
      filter_upwards [tendsto_atTop.mp
        (tendsto_recessionQuotient_delayPotential_pos_top hθt 0 hpos) 0] with t ht
      simpa using ht
    | coe c =>
      have hθc : IsDelayMap (c : WithTop ℝ≥0) θ := hx ▸ hθ
      refine ⟨(c : ℝ) * d - 1, ?_⟩
      filter_upwards [(tendsto_recessionQuotient_delayPotential_pos_coe hθc 0 hpos).eventually
        (Ici_mem_nhds (by linarith : (c : ℝ) * d - 1 < (c : ℝ) * d))] with t ht
      simpa using ht

end ConvexFirstOrder

/-! ### 3. Coupled Equilibrium System with Opt-Out and Theorem 2 -/

section WithOptOut

/-- A pair `(w, x) : (I → ℝ) × (I → ℝ)` solves the coupled choice-and-waiting-time equilibrium
system `(1)–(4)` with an opt-out option (`none : Option I`). -/
def IsEquilibriumWithOptOut {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → Option I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w x : I → ℝ) : Prop :=
  (∀ i : I, x i = ∑ k : K, Irate k * choiceProbFn k w (some i)) ∧
    (∀ i : I, x i ∈ capInterval (xBar i)) ∧
    (∀ i : I, w i = θ i (x i))

theorem isEquilibriumWithOptOut_def {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → Option I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w x : I → ℝ) :
    IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x ↔
      (∀ i : I, x i = ∑ k : K, Irate k * choiceProbFn k w (some i)) ∧
        (∀ i : I, x i ∈ capInterval (xBar i)) ∧
        (∀ i : I, w i = θ i (x i)) := by rfl

/-- Reduced waiting-time equilibrium equation `(5)`: `θ_i⁻¹(w_i) = ∑_k I^k π^k_i(w)`. -/
def IsReducedEquilibriumWithOptOut {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → Option I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) : Prop :=
  ∀ i : I, delayInv (xBar i) (θ i) (w i) = ∑ k : K, Irate k * choiceProbFn k w (some i)

theorem isReducedEquilibriumWithOptOut_def {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → Option I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) :
    IsReducedEquilibriumWithOptOut choiceProbFn Irate xBar θ w ↔
      ∀ i : I, delayInv (xBar i) (θ i) (w i) = ∑ k : K, Irate k * choiceProbFn k w (some i) := by
  rfl

/-- Remark (Section 2): every equilibrium `(w, x)` satisfies `x_i ≥ 0` and `w_i ≥ θ_i(0)`. -/
theorem remark_nonneg_flow_and_wait {I K : Type*} [Fintype K]
    {choiceProbFn : K → (I → ℝ) → Option I → ℝ} {Irate : K → ℝ}
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} {w x : I → ℝ}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) (hI : ∀ k, 0 ≤ Irate k)
    (hπ : ∀ k w j, 0 ≤ choiceProbFn k w j)
    (heq : IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x) (i : I) :
    0 ≤ x i ∧ θ i 0 ≤ w i := by
  obtain ⟨hflow, hxcap, hwait⟩ := heq
  have hx0 : 0 ≤ x i := by
    rw [hflow i]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hI k) (hπ k w (some i))
  refine ⟨hx0, ?_⟩
  rw [hwait i]
  exact (hθ i).monotoneOn (hθ i).zero_mem_capInterval (hxcap i) hx0

/-- Remark (Section 2): if `π^k_i(w) = 0` for all `k ∈ K`, then `x_i = 0` and `w_i = θ_i(0)`. -/
theorem remark_zero_flow_of_choiceProb_eq_zero {I K : Type*} [Fintype K]
    {choiceProbFn : K → (I → ℝ) → Option I → ℝ} {Irate : K → ℝ}
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} {w x : I → ℝ}
    (heq : IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x) (i : I)
    (hzero : ∀ k : K, choiceProbFn k w (some i) = 0) :
    x i = 0 ∧ w i = θ i 0 := by
  obtain ⟨hflow, _, hwait⟩ := heq
  have hx0 : x i = 0 := by simp [hflow i, hzero]
  exact ⟨hx0, by rw [hwait i, hx0]⟩

/-- Remark (Section 2): under bounded random utility shocks `|ε^k_j| ≤ M` a.s., if facility `i`
is strictly dominated by opt-out or another facility `j` with margin `> 2M` for every patient
type `k`, then `x_i = 0` and `w_i = θ_i(0)` at equilibrium. -/
theorem remark_zero_flow_of_bounded_noise {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    {uBar₀ : K → ℝ} {uBar : K → I → ℝ} {α Irate : K → ℝ}
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} {w x : I → ℝ}
    (heq : IsEquilibriumWithOptOut
      (fun k w' j ↦ choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w') j)
      Irate xBar θ w x)
    {M : K → ℝ} (hbound : ∀ k : K, ∀ᵐ ω ∂P k, ∀ j, |ε k j ω| ≤ M k) (i : I)
    (hdom : ∀ k : K, (uBar k i - α k * w i + M k < uBar₀ k - M k) ∨
      ∃ j : I, uBar k i - α k * w i + M k < uBar k j - α k * w j - M k) :
    x i = 0 ∧ w i = θ i 0 :=
  remark_zero_flow_of_choiceProb_eq_zero heq i fun k ↦
    remark_zero_choiceProb_waitWithOptOut (hbound k) (hdom k)

/-- Equivalence between the full equilibrium system `(1)–(4)` and the reduced waiting-time
system `(5)`. -/
theorem isEquilibriumWithOptOut_iff_reduced {I K : Type*} [Fintype K]
    {choiceProbFn : K → (I → ℝ) → Option I → ℝ} {Irate : K → ℝ}
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) (hI : ∀ k, 0 ≤ Irate k)
    (hπ : ∀ k w j, 0 ≤ choiceProbFn k w j) (w x : I → ℝ) :
    IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x ↔
      IsReducedEquilibriumWithOptOut choiceProbFn Irate xBar θ w ∧
        ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
  constructor
  · rintro ⟨hflow, hxcap, hwait⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hwait i, delayInv_apply (hθ i) (hxcap i), hflow i]
    · rw [hwait i, delayInv_apply (hθ i) (hxcap i)]
  · rintro ⟨hred, hxdef⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hxdef i, hred i]
    · have hx0 : 0 ≤ x i := by
        rw [hxdef i, hred i]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hI k) (hπ k w (some i))
      rw [hxdef i]
      exact nonneg_mem_capInterval_of_mem_extDom (hxdef i ▸ hx0)
        (delayInv_mem_extDom (hθ i) (w i))
    · have hx0 : 0 ≤ delayInv (xBar i) (θ i) (w i) := by
        rw [hred i]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hI k) (hπ k w (some i))
      rw [hxdef i, apply_delayInv (hθ i) ((delayInv_nonneg_iff (hθ i) (w i)).mp hx0)]

/-- Convex potential objective `Θ(w)` in `(6)` for the equilibrium model with opt-out. -/
def objWithOptOut {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    (ε : ∀ k : K, Option I → Ω k → ℝ) (P : ∀ k : K, Measure (Ω k))
    (uBar₀ : K → ℝ) (uBar : K → I → ℝ) (α Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) : ℝ :=
  (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
    ∑ k : K, (Irate k / α k) *
      surplusFun (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w)

theorem objWithOptOut_def {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    (ε : ∀ k : K, Option I → Ω k → ℝ) (P : ∀ k : K, Measure (Ω k))
    (uBar₀ : K → ℝ) (uBar : K → I → ℝ) (α Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) :
    objWithOptOut ε P uBar₀ uBar α Irate xBar θ w =
      (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
        ∑ k : K, (Irate k / α k) *
          surplusFun (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) := by rfl

/-- `objWithOptOut` is globally continuous. -/
theorem continuous_objWithOptOut {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (uBar₀ : K → ℝ) (uBar : K → I → ℝ) (α Irate : K → ℝ)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    Continuous (objWithOptOut ε P uBar₀ uBar α Irate xBar θ) := by
  refine Continuous.add (continuous_finset_sum_real Finset.univ fun i _ ↦ ?_)
    (continuous_finset_sum_real Finset.univ fun k _ ↦ ?_)
  · exact (continuous_delayPotential (hθ i)).comp (continuous_apply i)
  · exact continuous_const.mul
      (continuous_surplusFun_waitWithOptOut (hε k) (uBar₀ k) (uBar k) (α k))

/-- Gradient `(15)` of `objWithOptOut`: `∂Θ/∂w_i(w) = θ_i⁻¹(w_i) - ∑_k I^k π^k_i(w)`. -/
theorem hasFDerivAt_objWithOptOut {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (htie : ∀ k, IsTieFree (ε k) (P k)) (uBar₀ : K → ℝ) (uBar : K → I → ℝ)
    {α Irate : K → ℝ} (hα : ∀ k, α k ≠ 0) {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) (w : I → ℝ) :
    HasFDerivAt (objWithOptOut ε P uBar₀ uBar α Irate xBar θ)
      (∑ i : I, (delayInv (xBar i) (θ i) (w i) -
        ∑ k : K, Irate k *
          choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) w := by
  have h1 : HasFDerivAt (fun w' : I → ℝ ↦ ∑ i : I, delayPotential (xBar i) (θ i) (w' i))
      (∑ i : I, delayInv (xBar i) (θ i) (w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := (hasDerivAt_delayPotential (hθ i) (w i)).comp_hasFDerivAt w
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).hasFDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hi
  have h2 : HasFDerivAt
      (fun w' : I → ℝ ↦ ∑ k : K, (Irate k / α k) *
        surplusFun (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w'))
      (∑ k : K, (Irate k / α k) •
        (∑ i : I, (-α k *
          choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i)) w :=
    HasFDerivAt.fun_sum fun k _ ↦
      (hasFDerivAt_surplusFun_waitWithOptOut (hε k) (htie k) (uBar₀ k) (uBar k) (α k) w).const_smul
        (Irate k / α k)
  have hsum := h1.add h2
  have hclm :
      (∑ i : I, delayInv (xBar i) (θ i) (w i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) +
        (∑ k : K, (Irate k / α k) •
          (∑ i : I, (-α k *
            choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i)) =
      ∑ i : I, (delayInv (xBar i) (θ i) (w i) -
        ∑ k : K, Irate k *
          choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i := by
    ext h
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : ∀ k : K,
        (Irate k / α k) * (-α k *
          choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i) *
            h i) =
        -(Irate k *
          choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i) *
            h i) := by
      intro k
      calc (Irate k / α k) * (-α k *
              choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i) *
                h i)
          = -(((Irate k / α k) * α k) *
              (choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i) *
                h i)) := by ring
        _ = -(Irate k *
              choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) (some i) *
                h i) := by rw [div_mul_cancel₀ _ (hα k)]; ring
    simp_rw [hk]
    simp only [Finset.sum_neg_distrib]
    rw [← Finset.sum_mul]
    ring
  rwa [hclm] at hsum

/-- `objWithOptOut` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_objWithOptOut {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (htie : ∀ k, IsTieFree (ε k) (P k)) (uBar₀ : K → ℝ) (uBar : K → I → ℝ)
    (α Irate : K → ℝ) {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    ContDiff ℝ 1 (objWithOptOut ε P uBar₀ uBar α Irate xBar θ) := by
  refine ContDiff.add (ContDiff.sum fun i _ ↦ ?_) (ContDiff.sum fun k _ ↦ ?_)
  · exact (contDiff_one_delayPotential (hθ i)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).contDiff.of_le le_top)
  · exact contDiff_const.mul
      (contDiff_one_surplusFun_waitWithOptOut (hε k) (htie k) (uBar₀ k) (uBar k) (α k))

/-- `objWithOptOut` is strictly convex on `univ` when `Irate k ≥ 0` and `α k > 0`. -/
theorem strictConvexOn_univ_objWithOptOut {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (uBar₀ : K → ℝ) (uBar : K → I → ℝ) {α Irate : K → ℝ}
    (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 ≤ Irate k)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    StrictConvexOn ℝ univ (objWithOptOut ε P uBar₀ uBar α Irate xBar θ) := by
  have hpot_sconv : StrictConvexOn ℝ univ
      (fun w : I → ℝ ↦ ∑ i : I, delayPotential (xBar i) (θ i) (w i)) := by
    refine ⟨convex_univ, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact (convexOn_univ_delayPotential (hθ i)).2 (mem_univ (w₁ i)) (mem_univ (w₂ i))
        ha.le hb.le hab
    · exact (strictConvexOn_univ_delayPotential (hθ i₀)).2 (mem_univ (w₁ i₀)) (mem_univ (w₂ i₀))
        hi₀ ha hb hab
  have hsurp_conv : ConvexOn ℝ univ
      (fun w : I → ℝ ↦ ∑ k : K, (Irate k / α k) *
        surplusFun (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w)) :=
    convexOn_univ_finset_sum_real Finset.univ fun k _ ↦
      (convexOn_univ_surplusFun_waitWithOptOut (hε k) (uBar₀ k) (uBar k) (α k)).smul
        (div_nonneg (hI k) (hα k).le)
  exact hpot_sconv.add_convexOn hsurp_conv

private lemma recessionFun_objWithOptOut_pos {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (uBar₀ : K → ℝ) (uBar : K → I → ℝ) {α Irate : K → ℝ}
    (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 ≤ Irate k)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i))
    {d : I → ℝ} (hd : d ≠ 0) :
    (0 : EReal) < TauCeti.recessionFun
      (fun w : I → ℝ ↦ (objWithOptOut ε P uBar₀ uBar α Irate xBar θ w : EReal)) d := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
  have : Nonempty I := ⟨i₀⟩
  let f := objWithOptOut ε P uBar₀ uBar α Irate xBar θ
  let qPot : I → ℝ → ℝ := fun i t ↦
    t⁻¹ * (delayPotential (xBar i) (θ i) (t * d i) - delayPotential (xBar i) (θ i) 0)
  let qSurp : K → ℝ → ℝ := fun k t ↦
    t⁻¹ * ((Irate k / α k) *
      (surplusFun (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) (0 + t • d)) -
        surplusFun (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) 0)))
  have hquot_eq : ∀ t : ℝ, t⁻¹ * (f (0 + t • d) - f 0) =
      (∑ i : I, qPot i t) + ∑ k : K, qSurp k t := by
    intro t
    dsimp only [f, qPot, qSurp]
    rw [objWithOptOut_def, objWithOptOut_def]
    simp only [zero_add, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_add, mul_add, add_sub_add_comm, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsurp_lim : Tendsto (fun t : ℝ ↦ ∑ k : K, qSurp k t) atTop
      (𝓝 (∑ k : K, -(Irate k * min 0 (Finset.univ.inf' Finset.univ_nonempty d)))) := by
    refine tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_
    have hk := (tendsto_recessionQuotient_surplus_waitWithOptOut_eq_neg_mul_min (hε k)
      (uBar₀ k) (uBar k) (hα k) 0 d).const_mul (Irate k / α k)
    have hval : (Irate k / α k) * (-α k * min 0 (Finset.univ.inf' Finset.univ_nonempty d)) =
        -(Irate k * min 0 (Finset.univ.inf' Finset.univ_nonempty d)) := by
      calc (Irate k / α k) * (-α k * min 0 (Finset.univ.inf' Finset.univ_nonempty d))
          = -(((Irate k / α k) * α k) * min 0 (Finset.univ.inf' Finset.univ_nonempty d)) := by ring
        _ = -(Irate k * min 0 (Finset.univ.inf' Finset.univ_nonempty d)) := by
            rw [div_mul_cancel₀ _ (hα k).ne']
    rw [hval] at hk
    exact hk.congr fun t ↦ by dsimp only [qSurp]; ring
  have hreal_lim := tendsto_recessionQuotient_coe_ereal
    (strictConvexOn_univ_objWithOptOut hε uBar₀ uBar hα hI hθ).convexOn
    (continuous_objWithOptOut hε uBar₀ uBar α Irate hθ) 0 d
  by_cases hinf : ∃ i : I, d i < 0 ∨ (0 < d i ∧ xBar i = ⊤)
  · obtain ⟨i₁, hi₁⟩ := hinf
    have hi₁_top : Tendsto (qPot i₁) atTop atTop := by
      rcases hi₁ with hneg | ⟨hpos, hxtop⟩
      · simpa [qPot] using tendsto_recessionQuotient_delayPotential_neg (hθ i₁) 0 hneg
      · have hθt : IsDelayMap ⊤ (θ i₁) := hxtop ▸ hθ i₁
        simpa [qPot, hxtop] using tendsto_recessionQuotient_delayPotential_pos_top hθt 0 hpos
    have hpot_top : Tendsto (fun t : ℝ ↦ ∑ i : I, qPot i t) atTop atTop :=
      tendsto_sum_atTop_of_exists_atTop Finset.univ (Finset.mem_univ i₁) hi₁_top
        fun j ↦ delayPotential_quotient_bdd_below (hθ j) (d j)
    have htot_top : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t • d) - f 0)) atTop atTop := by
      simpa only [← hquot_eq] using hpot_top.atTop_add hsurp_lim
    have hrec_eq : TauCeti.recessionFun (fun w : I → ℝ ↦ (f w : EReal)) d = ⊤ :=
      tendsto_nhds_unique hreal_lim (EReal.tendsto_coe_nhds_top_iff.mpr htot_top)
    rw [hrec_eq]
    exact EReal.zero_lt_top
  · push Not at hinf
    have hd_nonneg : ∀ i : I, 0 ≤ d i := fun i ↦ (hinf i).1
    have hx_ne_top : ∀ i : I, 0 < d i → xBar i ≠ ⊤ := fun i hpos ↦ (hinf i).2 hpos
    let potSlope : I → ℝ := fun i ↦
      if h : 0 < d i then ((xBar i).untop (hx_ne_top i h) : ℝ) * d i else 0
    have hpot_lim : Tendsto (fun t : ℝ ↦ ∑ i : I, qPot i t) atTop (𝓝 (∑ i : I, potSlope i)) := by
      refine tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_
      by_cases hpos : 0 < d i
      · set c : ℝ≥0 := (xBar i).untop (hx_ne_top i hpos)
        have hxi : xBar i = (c : WithTop ℝ≥0) :=
          (WithTop.coe_untop (xBar i) (hx_ne_top i hpos)).symm
        have hθc : IsDelayMap (c : WithTop ℝ≥0) (θ i) := hxi ▸ hθ i
        have hlim_i := tendsto_recessionQuotient_delayPotential_pos_coe hθc 0 hpos
        have hslope_i : potSlope i = (c : ℝ) * d i := by simp [potSlope, hpos, c]
        rw [hslope_i]
        simpa [qPot, hxi] using hlim_i
      · have hdi : d i = 0 := le_antisymm (not_lt.mp hpos) (hd_nonneg i)
        simp [qPot, potSlope, hdi]
    have hmin0 : min 0 (Finset.univ.inf' Finset.univ_nonempty d) = 0 :=
      min_eq_left (Finset.le_inf' Finset.univ_nonempty d fun i _ ↦ hd_nonneg i)
    have htot_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t • d) - f 0)) atTop
        (𝓝 (∑ i : I, potSlope i)) := by
      have hsum_lim := hpot_lim.add hsurp_lim
      simp only [hmin0, mul_zero, neg_zero, Finset.sum_const_zero, add_zero] at hsum_lim
      exact hsum_lim.congr fun t ↦ (hquot_eq t).symm
    have hrec_eq : TauCeti.recessionFun (fun w : I → ℝ ↦ (f w : EReal)) d =
        ((∑ i : I, potSlope i : ℝ) : EReal) :=
      tendsto_nhds_unique hreal_lim (continuous_coe_real_ereal.continuousAt.tendsto.comp htot_lim)
    rw [hrec_eq, EReal.coe_pos]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · dsimp only [potSlope]
      split_ifs with hpos
      · exact mul_nonneg (NNReal.coe_nonneg _) (hd_nonneg i)
      · exact le_rfl
    · have hpos0 : 0 < d i₀ := lt_of_le_of_ne (hd_nonneg i₀) (Ne.symm hi₀)
      set c₀ : ℝ≥0 := (xBar i₀).untop (hx_ne_top i₀ hpos0)
      have hxi₀ : xBar i₀ = (c₀ : WithTop ℝ≥0) :=
        (WithTop.coe_untop (xBar i₀) (hx_ne_top i₀ hpos0)).symm
      have hc₀_pos : 0 < (c₀ : ℝ) := by
        have hp := (hθ i₀).pos
        rw [hxi₀, WithTop.coe_pos] at hp
        exact NNReal.coe_pos.mpr hp
      have hslope0 : potSlope i₀ = (c₀ : ℝ) * d i₀ := by
        dsimp only [potSlope]
        split_ifs
        rfl
      rw [hslope0]
      exact mul_pos hc₀_pos hpos0

/-- **Theorem 2**: the coupled equilibrium system `(1)–(4)` with
opt-out has a unique solution `(w*, x*)`, and `w*` is the unique global minimizer of the
strictly convex `C¹` objective `Θ(w)` in `(6)`. -/
theorem theorem_2_equilibrium_withOptOut {I K : Type*} [Fintype I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, Option I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (htie : ∀ k, IsTieFree (ε k) (P k)) (uBar₀ : K → ℝ) (uBar : K → I → ℝ)
    {α Irate : K → ℝ} (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 < Irate k)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    let choiceProbFn := fun k w j ↦
      choiceProb (ε k) (P k) (waitUtilityWithOptOut (uBar₀ k) (uBar k) (α k) w) j
    (∃! p : (I → ℝ) × (I → ℝ), IsEquilibriumWithOptOut choiceProbFn Irate xBar θ p.1 p.2) ∧
      (∃! w : I → ℝ, IsMinOn (objWithOptOut ε P uBar₀ uBar α Irate xBar θ) univ w) ∧
      ∀ w x : I → ℝ, IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x ↔
        IsMinOn (objWithOptOut ε P uBar₀ uBar α Irate xBar θ) univ w ∧
          ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
  intro choiceProbFn
  have hf_sconv := strictConvexOn_univ_objWithOptOut hε uBar₀ uBar hα (fun k ↦ (hI k).le) hθ
  have hf_cont := continuous_objWithOptOut hε uBar₀ uBar α Irate hθ
  have hdf := fun w ↦ hasFDerivAt_objWithOptOut (Irate := Irate) hε htie uBar₀ uBar
    (fun k ↦ (hα k).ne') hθ w
  have heq_iff : ∀ w x : I → ℝ, IsEquilibriumWithOptOut choiceProbFn Irate xBar θ w x ↔
      IsMinOn (objWithOptOut ε P uBar₀ uBar α Irate xBar θ) univ w ∧
        ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
    intro w x
    rw [isEquilibriumWithOptOut_iff_reduced hθ (fun k ↦ (hI k).le)
      (fun k w' j ↦ choiceProb_nonneg _ _ _ _),
      isMinOn_iff_hasFDerivAt_eq_zero hf_sconv.convexOn hdf w, clm_sum_proj_eq_zero_iff]
    simp only [sub_eq_zero, IsReducedEquilibriumWithOptOut]
  obtain ⟨wStar, hwStar_min, hwStar_uniq⟩ :=
    existsUnique_isMinOn_of_recessionFun_pos hf_sconv hf_cont
      fun d hd ↦ recessionFun_objWithOptOut_pos hε uBar₀ uBar hα (fun k ↦ (hI k).le) hθ hd
  refine ⟨⟨(wStar, fun i ↦ delayInv (xBar i) (θ i) (wStar i)),
      (heq_iff wStar _).mpr ⟨hwStar_min, fun _ ↦ rfl⟩, ?_⟩,
    ⟨wStar, hwStar_min, hwStar_uniq⟩, heq_iff⟩
  rintro ⟨w, x⟩ hwx
  obtain ⟨hw_min, hx_def⟩ := (heq_iff w x).mp hwx
  have hw_eq : w = wStar := hwStar_uniq w hw_min
  subst hw_eq
  ext i
  · rfl
  · exact hx_def i

end WithOptOut

/-! ### 4. Equilibrium Without Opt-Out and Theorem 3 -/

section NoOptOut

/-- Non-saturation condition `(7)`: `∑_{i ∈ I} x̄_i > ∑_{k ∈ K} I^k`. -/
def NonSaturation {I K : Type*} [Fintype I] [Fintype K]
    (xBar : I → WithTop ℝ≥0) (Irate : K → ℝ) : Prop :=
  ((∑ k : K, Irate k : ℝ) : EReal) <
    ∑ i : I, match xBar i with | ⊤ => (⊤ : EReal) | (c : ℝ≥0) => ((c : ℝ) : EReal)

theorem nonSaturation_def {I K : Type*} [Fintype I] [Fintype K]
    (xBar : I → WithTop ℝ≥0) (Irate : K → ℝ) :
    NonSaturation xBar Irate ↔
      ((∑ k : K, Irate k : ℝ) : EReal) <
        ∑ i : I, match xBar i with | ⊤ => (⊤ : EReal) | (c : ℝ≥0) => ((c : ℝ) : EReal) := by
  rfl

private lemma finset_sum_coe_ereal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, ((g i : ℝ) : EReal)) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih, EReal.coe_add]

private lemma nonSaturation_lt_of_forall_ne_top {I K : Type*} [Fintype I] [Fintype K]
    {xBar : I → WithTop ℝ≥0} {Irate : K → ℝ} (hns : NonSaturation xBar Irate)
    (hne : ∀ i : I, xBar i ≠ ⊤) :
    ∑ k : K, Irate k < ∑ i : I, ((xBar i).untop (hne i) : ℝ) := by
  have hterm : ∀ i : I,
      (match xBar i with | ⊤ => (⊤ : EReal) | (c : ℝ≥0) => ((c : ℝ) : EReal)) =
        (((xBar i).untop (hne i) : ℝ) : EReal) := by
    intro i
    have hxi : xBar i = (((xBar i).untop (hne i) : ℝ≥0) : WithTop ℝ≥0) :=
      (WithTop.coe_untop (xBar i) (hne i)).symm
    conv_lhs => rw [hxi]
  have hsum :
      (∑ i : I, match xBar i with | ⊤ => (⊤ : EReal) | (c : ℝ≥0) => ((c : ℝ) : EReal)) =
      ((∑ i : I, ((xBar i).untop (hne i) : ℝ) : ℝ) : EReal) := by
    calc (∑ i : I, match xBar i with | ⊤ => (⊤ : EReal) | (c : ℝ≥0) => ((c : ℝ) : EReal))
        = ∑ i : I, (((xBar i).untop (hne i) : ℝ) : EReal) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ((∑ i : I, ((xBar i).untop (hne i) : ℝ) : ℝ) : EReal) :=
          finset_sum_coe_ereal Finset.univ _
  unfold NonSaturation at hns
  rw [hsum, EReal.coe_lt_coe_iff] at hns
  exact hns

/-- Coupled choice-and-waiting-time equilibrium system without an opt-out option. -/
def IsEquilibriumNoOptOut {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w x : I → ℝ) : Prop :=
  (∀ i : I, x i = ∑ k : K, Irate k * choiceProbFn k w i) ∧
    (∀ i : I, x i ∈ capInterval (xBar i)) ∧
    (∀ i : I, w i = θ i (x i))

theorem isEquilibriumNoOptOut_def {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w x : I → ℝ) :
    IsEquilibriumNoOptOut choiceProbFn Irate xBar θ w x ↔
      (∀ i : I, x i = ∑ k : K, Irate k * choiceProbFn k w i) ∧
        (∀ i : I, x i ∈ capInterval (xBar i)) ∧
        (∀ i : I, w i = θ i (x i)) := by rfl

/-- Reduced waiting-time equilibrium system without an opt-out option. -/
def IsReducedEquilibriumNoOptOut {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) : Prop :=
  ∀ i : I, delayInv (xBar i) (θ i) (w i) = ∑ k : K, Irate k * choiceProbFn k w i

theorem isReducedEquilibriumNoOptOut_def {I K : Type*} [Fintype K]
    (choiceProbFn : K → (I → ℝ) → I → ℝ) (Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) :
    IsReducedEquilibriumNoOptOut choiceProbFn Irate xBar θ w ↔
      ∀ i : I, delayInv (xBar i) (θ i) (w i) = ∑ k : K, Irate k * choiceProbFn k w i := by rfl

/-- Equivalence between the full and reduced equilibrium systems without opt-out. -/
theorem isEquilibriumNoOptOut_iff_reduced {I K : Type*} [Fintype K]
    {choiceProbFn : K → (I → ℝ) → I → ℝ} {Irate : K → ℝ}
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) (hI : ∀ k, 0 ≤ Irate k)
    (hπ : ∀ k w i, 0 ≤ choiceProbFn k w i) (w x : I → ℝ) :
    IsEquilibriumNoOptOut choiceProbFn Irate xBar θ w x ↔
      IsReducedEquilibriumNoOptOut choiceProbFn Irate xBar θ w ∧
        ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
  constructor
  · rintro ⟨hflow, hxcap, hwait⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hwait i, delayInv_apply (hθ i) (hxcap i), hflow i]
    · rw [hwait i, delayInv_apply (hθ i) (hxcap i)]
  · rintro ⟨hred, hxdef⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hxdef i, hred i]
    · have hx0 : 0 ≤ x i := by
        rw [hxdef i, hred i]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hI k) (hπ k w i)
      rw [hxdef i]
      exact nonneg_mem_capInterval_of_mem_extDom (hxdef i ▸ hx0)
        (delayInv_mem_extDom (hθ i) (w i))
    · have hx0 : 0 ≤ delayInv (xBar i) (θ i) (w i) := by
        rw [hred i]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hI k) (hπ k w i)
      rw [hxdef i, apply_delayInv (hθ i) ((delayInv_nonneg_iff (hθ i) (w i)).mp hx0)]

/-- Convex potential objective `Θ(w)` without an opt-out option. -/
def objNoOptOut {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    (ε : ∀ k : K, I → Ω k → ℝ) (P : ∀ k : K, Measure (Ω k))
    (uBar : K → I → ℝ) (α Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) : ℝ :=
  (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
    ∑ k : K, (Irate k / α k) *
      surplusFun (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w)

theorem objNoOptOut_def {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    (ε : ∀ k : K, I → Ω k → ℝ) (P : ∀ k : K, Measure (Ω k))
    (uBar : K → I → ℝ) (α Irate : K → ℝ)
    (xBar : I → WithTop ℝ≥0) (θ : I → (ℝ → ℝ)) (w : I → ℝ) :
    objNoOptOut ε P uBar α Irate xBar θ w =
      (∑ i : I, delayPotential (xBar i) (θ i) (w i)) +
        ∑ k : K, (Irate k / α k) *
          surplusFun (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) := by rfl

/-- `objNoOptOut` is globally continuous. -/
theorem continuous_objNoOptOut {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (uBar : K → I → ℝ) (α Irate : K → ℝ)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    Continuous (objNoOptOut ε P uBar α Irate xBar θ) := by
  refine Continuous.add (continuous_finset_sum_real Finset.univ fun i _ ↦ ?_)
    (continuous_finset_sum_real Finset.univ fun k _ ↦ ?_)
  · exact (continuous_delayPotential (hθ i)).comp (continuous_apply i)
  · exact continuous_const.mul
      (continuous_surplusFun_waitNoOptOut (hε k) (uBar k) (α k))

/-- Gradient of `objNoOptOut`: `∂Θ/∂w_i(w) = θ_i⁻¹(w_i) - ∑_k I^k π^k_i(w)`. -/
theorem hasFDerivAt_objNoOptOut {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (htie : ∀ k, IsTieFree (ε k) (P k)) (uBar : K → I → ℝ)
    {α Irate : K → ℝ} (hα : ∀ k, α k ≠ 0) {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) (w : I → ℝ) :
    HasFDerivAt (objNoOptOut ε P uBar α Irate xBar θ)
      (∑ i : I, (delayInv (xBar i) (θ i) (w i) -
        ∑ k : K, Irate k *
          choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) w := by
  have h1 : HasFDerivAt (fun w' : I → ℝ ↦ ∑ i : I, delayPotential (xBar i) (θ i) (w' i))
      (∑ i : I, delayInv (xBar i) (θ i) (w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := (hasDerivAt_delayPotential (hθ i) (w i)).comp_hasFDerivAt w
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).hasFDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hi
  have h2 : HasFDerivAt
      (fun w' : I → ℝ ↦ ∑ k : K, (Irate k / α k) *
        surplusFun (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w'))
      (∑ k : K, (Irate k / α k) •
        (∑ i : I, (-α k *
          choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i)) w :=
    HasFDerivAt.fun_sum fun k _ ↦
      (hasFDerivAt_surplusFun_waitNoOptOut (hε k) (htie k) (uBar k) (α k) w).const_smul
        (Irate k / α k)
  have hsum := h1.add h2
  have hclm :
      (∑ i : I, delayInv (xBar i) (θ i) (w i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i) +
        (∑ k : K, (Irate k / α k) •
          (∑ i : I, (-α k *
            choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i)) =
      ∑ i : I, (delayInv (xBar i) (θ i) (w i) -
        ∑ k : K, Irate k *
          choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i := by
    ext h
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : ∀ k : K,
        (Irate k / α k) * (-α k *
          choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i * h i) =
        -(Irate k *
          choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i * h i) := by
      intro k
      calc (Irate k / α k) * (-α k *
              choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i * h i)
          = -(((Irate k / α k) * α k) *
              (choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i * h i)) := by ring
        _ = -(Irate k *
              choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i * h i) := by
            rw [div_mul_cancel₀ _ (hα k)]; ring
    simp_rw [hk]
    simp only [Finset.sum_neg_distrib]
    rw [← Finset.sum_mul]
    ring
  rwa [hclm] at hsum

/-- `objNoOptOut` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_objNoOptOut {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (htie : ∀ k, IsTieFree (ε k) (P k)) (uBar : K → I → ℝ)
    (α Irate : K → ℝ) {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)}
    (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    ContDiff ℝ 1 (objNoOptOut ε P uBar α Irate xBar θ) := by
  refine ContDiff.add (ContDiff.sum fun i _ ↦ ?_) (ContDiff.sum fun k _ ↦ ?_)
  · exact (contDiff_one_delayPotential (hθ i)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).contDiff.of_le le_top)
  · exact contDiff_const.mul
      (contDiff_one_surplusFun_waitNoOptOut (hε k) (htie k) (uBar k) (α k))

/-- `objNoOptOut` is strictly convex on `univ` when `Irate k ≥ 0` and `α k > 0`. -/
theorem strictConvexOn_univ_objNoOptOut {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (uBar : K → I → ℝ) {α Irate : K → ℝ}
    (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 ≤ Irate k)
    {xBar : I → WithTop ℝ≥0} {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    StrictConvexOn ℝ univ (objNoOptOut ε P uBar α Irate xBar θ) := by
  have hpot_sconv : StrictConvexOn ℝ univ
      (fun w : I → ℝ ↦ ∑ i : I, delayPotential (xBar i) (θ i) (w i)) := by
    refine ⟨convex_univ, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact (convexOn_univ_delayPotential (hθ i)).2 (mem_univ (w₁ i)) (mem_univ (w₂ i))
        ha.le hb.le hab
    · exact (strictConvexOn_univ_delayPotential (hθ i₀)).2 (mem_univ (w₁ i₀)) (mem_univ (w₂ i₀))
        hi₀ ha hb hab
  have hsurp_conv : ConvexOn ℝ univ
      (fun w : I → ℝ ↦ ∑ k : K, (Irate k / α k) *
        surplusFun (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w)) :=
    convexOn_univ_finset_sum_real Finset.univ fun k _ ↦
      (convexOn_univ_surplusFun_waitNoOptOut (hε k) (uBar k) (α k)).smul
        (div_nonneg (hI k) (hα k).le)
  exact hpot_sconv.add_convexOn hsurp_conv

private lemma recessionFun_objNoOptOut_pos {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (uBar : K → I → ℝ) {α Irate : K → ℝ}
    (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 ≤ Irate k)
    {xBar : I → WithTop ℝ≥0} (hns : NonSaturation xBar Irate)
    {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i))
    {d : I → ℝ} (hd : d ≠ 0) :
    (0 : EReal) < TauCeti.recessionFun
      (fun w : I → ℝ ↦ (objNoOptOut ε P uBar α Irate xBar θ w : EReal)) d := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
  let f := objNoOptOut ε P uBar α Irate xBar θ
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  let qPot : I → ℝ → ℝ := fun i t ↦
    t⁻¹ * (delayPotential (xBar i) (θ i) (t * d i) - delayPotential (xBar i) (θ i) 0)
  let qSurp : K → ℝ → ℝ := fun k t ↦
    t⁻¹ * ((Irate k / α k) *
      (surplusFun (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) (0 + t • d)) -
        surplusFun (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) 0)))
  have hquot_eq : ∀ t : ℝ, t⁻¹ * (f (0 + t • d) - f 0) =
      (∑ i : I, qPot i t) + ∑ k : K, qSurp k t := by
    intro t
    dsimp only [f, qPot, qSurp]
    rw [objNoOptOut_def, objNoOptOut_def]
    simp only [zero_add, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_add, mul_add, add_sub_add_comm, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsurp_lim : Tendsto (fun t : ℝ ↦ ∑ k : K, qSurp k t) atTop
      (𝓝 (∑ k : K, -(Irate k * m))) := by
    refine tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_
    have hk := (tendsto_recessionQuotient_surplus_waitNoOptOut_eq_neg_mul_inf' (hε k)
      (uBar k) (hα k) 0 d).const_mul (Irate k / α k)
    have hval : (Irate k / α k) * (-α k * m) = -(Irate k * m) := by
      calc (Irate k / α k) * (-α k * m)
          = -(((Irate k / α k) * α k) * m) := by ring
        _ = -(Irate k * m) := by rw [div_mul_cancel₀ _ (hα k).ne']
    rw [hval] at hk
    exact hk.congr fun t ↦ by dsimp only [qSurp]; ring
  have hreal_lim := tendsto_recessionQuotient_coe_ereal
    (strictConvexOn_univ_objNoOptOut hε uBar hα hI hθ).convexOn
    (continuous_objNoOptOut hε uBar α Irate hθ) 0 d
  by_cases hinf : ∃ i : I, d i < 0 ∨ (0 < d i ∧ xBar i = ⊤)
  · obtain ⟨i₁, hi₁⟩ := hinf
    have hi₁_top : Tendsto (qPot i₁) atTop atTop := by
      rcases hi₁ with hneg | ⟨hpos, hxtop⟩
      · simpa [qPot] using tendsto_recessionQuotient_delayPotential_neg (hθ i₁) 0 hneg
      · have hθt : IsDelayMap ⊤ (θ i₁) := hxtop ▸ hθ i₁
        simpa [qPot, hxtop] using tendsto_recessionQuotient_delayPotential_pos_top hθt 0 hpos
    have hpot_top : Tendsto (fun t : ℝ ↦ ∑ i : I, qPot i t) atTop atTop :=
      tendsto_sum_atTop_of_exists_atTop Finset.univ (Finset.mem_univ i₁) hi₁_top
        fun j ↦ delayPotential_quotient_bdd_below (hθ j) (d j)
    have htot_top : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t • d) - f 0)) atTop atTop := by
      simpa only [← hquot_eq] using hpot_top.atTop_add hsurp_lim
    have hrec_eq : TauCeti.recessionFun (fun w : I → ℝ ↦ (f w : EReal)) d = ⊤ :=
      tendsto_nhds_unique hreal_lim (EReal.tendsto_coe_nhds_top_iff.mpr htot_top)
    rw [hrec_eq]
    exact EReal.zero_lt_top
  · push Not at hinf
    have hd_nonneg : ∀ i : I, 0 ≤ d i := fun i ↦ (hinf i).1
    have hx_ne_top : ∀ i : I, 0 < d i → xBar i ≠ ⊤ := fun i hpos ↦ (hinf i).2 hpos
    let potSlope : I → ℝ := fun i ↦
      if h : 0 < d i then ((xBar i).untop (hx_ne_top i h) : ℝ) * d i else 0
    have hpot_lim : Tendsto (fun t : ℝ ↦ ∑ i : I, qPot i t) atTop (𝓝 (∑ i : I, potSlope i)) := by
      refine tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_
      by_cases hpos : 0 < d i
      · set c : ℝ≥0 := (xBar i).untop (hx_ne_top i hpos)
        have hxi : xBar i = (c : WithTop ℝ≥0) :=
          (WithTop.coe_untop (xBar i) (hx_ne_top i hpos)).symm
        have hθc : IsDelayMap (c : WithTop ℝ≥0) (θ i) := hxi ▸ hθ i
        have hlim_i := tendsto_recessionQuotient_delayPotential_pos_coe hθc 0 hpos
        have hslope_i : potSlope i = (c : ℝ) * d i := by simp [potSlope, hpos, c]
        rw [hslope_i]
        simpa [qPot, hxi] using hlim_i
      · have hdi : d i = 0 := le_antisymm (not_lt.mp hpos) (hd_nonneg i)
        simp [qPot, potSlope, hdi]
    have htot_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t • d) - f 0)) atTop
        (𝓝 ((∑ i : I, potSlope i) + ∑ k : K, -(Irate k * m))) :=
      (hpot_lim.add hsurp_lim).congr fun t ↦ (hquot_eq t).symm
    have hrec_eq : TauCeti.recessionFun (fun w : I → ℝ ↦ (f w : EReal)) d =
        (((∑ i : I, potSlope i) + ∑ k : K, -(Irate k * m) : ℝ) : EReal) :=
      tendsto_nhds_unique hreal_lim (continuous_coe_real_ereal.continuousAt.tendsto.comp htot_lim)
    rw [hrec_eq, EReal.coe_pos]
    have hm_nonneg : 0 ≤ m := Finset.le_inf' Finset.univ_nonempty d fun i _ ↦ hd_nonneg i
    rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
    · have hsurp0 : (∑ k : K, -(Irate k * m)) = 0 := by simp [← hm0]
      rw [hsurp0, add_zero]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · dsimp only [potSlope]
        split_ifs with hpos
        · exact mul_nonneg (NNReal.coe_nonneg _) (hd_nonneg i)
        · exact le_rfl
      · have hpos0 : 0 < d i₀ := lt_of_le_of_ne (hd_nonneg i₀) (Ne.symm hi₀)
        set c₀ : ℝ≥0 := (xBar i₀).untop (hx_ne_top i₀ hpos0)
        have hxi₀ : xBar i₀ = (c₀ : WithTop ℝ≥0) :=
          (WithTop.coe_untop (xBar i₀) (hx_ne_top i₀ hpos0)).symm
        have hc₀_pos : 0 < (c₀ : ℝ) := by
          have hp := (hθ i₀).pos
          rw [hxi₀, WithTop.coe_pos] at hp
          exact NNReal.coe_pos.mpr hp
        have hslope0 : potSlope i₀ = (c₀ : ℝ) * d i₀ := by
          dsimp only [potSlope]
          split_ifs
          rfl
        rw [hslope0]
        exact mul_pos hc₀_pos hpos0
    · have hd_pos_all : ∀ i : I, 0 < d i := fun i ↦
        lt_of_lt_of_le hm_pos (Finset.inf'_le d (Finset.mem_univ i))
      have hx_all : ∀ i : I, xBar i ≠ ⊤ := fun i ↦ hx_ne_top i (hd_pos_all i)
      have hcap_lt := nonSaturation_lt_of_forall_ne_top hns hx_all
      have hpot_ge : (∑ i : I, ((xBar i).untop (hx_all i) : ℝ)) * m ≤ ∑ i : I, potSlope i := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos : 0 < d i := hd_pos_all i
        have hslope_i : potSlope i = ((xBar i).untop (hx_all i) : ℝ) * d i := by
          dsimp only [potSlope]
          split_ifs
          rfl
        rw [hslope_i]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le d (Finset.mem_univ i))
          (NNReal.coe_nonneg _)
      have hsurp_eq : (∑ k : K, -(Irate k * m)) = -((∑ k : K, Irate k) * m) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hstrict := mul_lt_mul_of_pos_right hcap_lt hm_pos
      linarith

/-- **Theorem 3**: in the model without an opt-out alternative,
under the non-saturation condition `∑_{i ∈ I} x̄_i > ∑_{k ∈ K} I^k`, the equilibrium system
has a unique solution `(w*, x*)`, and `w*` is the unique global minimizer of `objNoOptOut`. -/
theorem theorem_3_equilibrium_noOptOut {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)]
    {ε : ∀ k : K, I → Ω k → ℝ} {P : ∀ k : K, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (hε : ∀ k j, Integrable (ε k j) (P k))
    (htie : ∀ k, IsTieFree (ε k) (P k)) (uBar : K → I → ℝ)
    {α Irate : K → ℝ} (hα : ∀ k, 0 < α k) (hI : ∀ k, 0 < Irate k)
    {xBar : I → WithTop ℝ≥0} (hns : NonSaturation xBar Irate)
    {θ : I → (ℝ → ℝ)} (hθ : ∀ i, IsDelayMap (xBar i) (θ i)) :
    let choiceProbFn := fun k w i ↦
      choiceProb (ε k) (P k) (waitUtilityNoOptOut (uBar k) (α k) w) i
    (∃! p : (I → ℝ) × (I → ℝ), IsEquilibriumNoOptOut choiceProbFn Irate xBar θ p.1 p.2) ∧
      (∃! w : I → ℝ, IsMinOn (objNoOptOut ε P uBar α Irate xBar θ) univ w) ∧
      ∀ w x : I → ℝ, IsEquilibriumNoOptOut choiceProbFn Irate xBar θ w x ↔
        IsMinOn (objNoOptOut ε P uBar α Irate xBar θ) univ w ∧
          ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
  intro choiceProbFn
  have hf_sconv := strictConvexOn_univ_objNoOptOut hε uBar hα (fun k ↦ (hI k).le) hθ
  have hf_cont := continuous_objNoOptOut hε uBar α Irate hθ
  have hdf := fun w ↦ hasFDerivAt_objNoOptOut (Irate := Irate) hε htie uBar
    (fun k ↦ (hα k).ne') hθ w
  have heq_iff : ∀ w x : I → ℝ, IsEquilibriumNoOptOut choiceProbFn Irate xBar θ w x ↔
      IsMinOn (objNoOptOut ε P uBar α Irate xBar θ) univ w ∧
        ∀ i : I, x i = delayInv (xBar i) (θ i) (w i) := by
    intro w x
    rw [isEquilibriumNoOptOut_iff_reduced hθ (fun k ↦ (hI k).le)
      (fun k w' i ↦ choiceProb_nonneg _ _ _ _),
      isMinOn_iff_hasFDerivAt_eq_zero hf_sconv.convexOn hdf w, clm_sum_proj_eq_zero_iff]
    simp only [sub_eq_zero, IsReducedEquilibriumNoOptOut]
  obtain ⟨wStar, hwStar_min, hwStar_uniq⟩ :=
    existsUnique_isMinOn_of_recessionFun_pos hf_sconv hf_cont
      fun d hd ↦ recessionFun_objNoOptOut_pos hε uBar hα (fun k ↦ (hI k).le) hns hθ hd
  refine ⟨⟨(wStar, fun i ↦ delayInv (xBar i) (θ i) (wStar i)),
      (heq_iff wStar _).mpr ⟨hwStar_min, fun _ ↦ rfl⟩, ?_⟩,
    ⟨wStar, hwStar_min, hwStar_uniq⟩, heq_iff⟩
  rintro ⟨w, x⟩ hwx
  obtain ⟨hw_min, hx_def⟩ := (heq_iff w x).mp hwx
  have hw_eq : w = wStar := hwStar_uniq w hw_min
  subst hw_eq
  ext i
  · rfl
  · exact hx_def i

end NoOptOut

end Papers.arxiv_2306_16256

end
