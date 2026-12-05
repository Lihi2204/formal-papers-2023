module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.BochnerMartingale
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2311_15818.BochnerLinftyCenters
public import Papers.arxiv_2311_15818.Defs

import PaperLib.MeasureTheory.Function.BochnerCompactness
import PaperLib.MeasureTheory.Function.BochnerUniformIntegrability
import Papers.arxiv_2311_15818.WeakStarCenters
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Restricted Generalized Centers in Reflexive-Subspace Bochner $L_1$ Spaces

This module formalizes **Theorem 3.11(a) (`\label{T11}`)** and **Remark 3.12** (its
closed-unit-ball remark, `main.tex` lines 597–600, 606–615, 619–621) of Das and Paul
(`arXiv:2311.15818v2`):

* **Theorem 3.11(a) (`\label{T11}`)**: For a reflexive subspace $Y \le X$, a finite measure space
  $(\Omega, \Sigma, \mu)$, $F \in \mathcal{WC}(L_1(\Sigma, X))$, any sub-$\sigma$-algebra
  $\Sigma' \subseteq \Sigma$, and any monotone, coercive radius functional
  $f : \ell_\infty(F) \to \mathbb{R}$ with $r_f(\cdot, F)$ weakly lower semicontinuous on
  $L_1(\Sigma, X)$, $\mathrm{Cent}_{L_1(\Sigma', Y)}^f(F) \neq \emptyset$ unconditionally
  (`theorem_3_11_a`).
* **Remark 3.12 (`main.tex` lines 619–621)**: For a reflexive subspace $Y \le X$ and
  sub-$\sigma$-algebra $\Sigma' \subseteq \Sigma$, the triplet
  $(L_1(\Sigma, X), B_{L_1(\Sigma', Y)}, \mathcal{WC}(L_1(\Sigma, X)))$ has `rcp` for monotone
  weakly lower semicontinuous radius functionals without coercivity (`remark_3_11_unitBall`).

## Main declarations

* `theorem_3_11_a`
* `remark_3_11_unitBall` (Remark 3.12 in `main.tex`)

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Theorem 3.11(a) (`\label{T11}`, lines 597–600, 606–615): `theorem_3_11_a`.
  - Remark 3.12 (after Theorem 3.11, lines 619–621): `remark_3_11_unitBall`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

section Theorem311a

private lemma lpMeas_map_submoduleLpIsometry_eq {Ω X : Type*} {m' : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (hY_closed : IsClosed (Y : Set X)) :
    (lpMeas Y ℝ m' 1 μ).map (submoduleLpIsometry μ Y 1).toLinearMap =
      (lpMeas X ℝ m' 1 μ) ⊓ (submoduleLpIsometry μ Y 1).toLinearMap.range := by
  ext u; constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨?_, ⟨g, rfl⟩⟩
    change g ∈ lpMeas Y ℝ m' 1 μ at hg
    simp only [SetLike.mem_coe]
    rw [MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable] at hg ⊢
    obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg
    refine ⟨fun ω ↦ (g₀ ω : X), Y.subtypeL.continuous.comp_stronglyMeasurable hg₀_sm, ?_⟩
    refine (coeFn_submoduleLpIsometry μ Y 1 g).trans ?_
    filter_upwards [hg₀_ae] with ω hω
    rw [hω]
  · rintro ⟨hu_meas, ⟨g, rfl⟩⟩
    refine ⟨g, ?_, rfl⟩
    change g ∈ lpMeas Y ℝ m' 1 μ
    simp only [SetLike.mem_coe] at hu_meas
    rw [MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable] at hu_meas ⊢
    obtain ⟨u₀, hu₀_sm, hu₀_ae⟩ := hu_meas
    have hae_Y : ∀ᵐ ω ∂μ, u₀ ω ∈ (Y : Set X) := by
      filter_upwards [hu₀_ae, coeFn_submoduleLpIsometry μ Y 1 g] with ω h1 h2
      have h3 : (submoduleLpIsometry μ Y 1).toLinearMap g = submoduleLpIsometry μ Y 1 g := rfl
      rw [← h1, h3, h2]
      exact (g ω).2
    let distY : Ω → ℝ := fun ω ↦ Metric.infDist (u₀ ω) (Y : Set X)
    have hdistY_sm : StronglyMeasurable[m'] distY :=
      (Metric.continuous_infDist_pt (Y : Set X)).comp_stronglyMeasurable hu₀_sm
    have hsetY_eq : {ω | u₀ ω ∈ (Y : Set X)} = distY ⁻¹' {0} := by
      ext ω; exact hY_closed.mem_iff_infDist_zero ⟨0, Y.zero_mem⟩
    let u₀' : Ω → X := {ω | u₀ ω ∈ (Y : Set X)}.indicator u₀
    have hu₀'_sm : StronglyMeasurable[m'] u₀' := by
      dsimp only [u₀']
      rw [hsetY_eq]
      exact hu₀_sm.indicator (hdistY_sm.measurable (measurableSet_singleton 0))
    have hu₀'_mem : ∀ ω, u₀' ω ∈ (Y : Set X) := fun ω ↦ by
      dsimp [u₀', Set.indicator]; split_ifs with h
      · exact h
      · exact Y.zero_mem
    let g₀ : Ω → ↥Y := fun ω ↦ ⟨u₀' ω, hu₀'_mem ω⟩
    have hg₀_sm : StronglyMeasurable[m'] g₀ := by
      let s : ℕ → @SimpleFunc Ω m' X := hu₀'_sm.approx
      have h_near (n : ℕ) (x : X) : ∃ y : ↥Y,
          ∀ ω ∈ s n ⁻¹' {x}, ‖(y : X) - u₀' ω‖ ≤ 2 * ‖s n ω - u₀' ω‖ + 1 / (n + 1 : ℝ) := by
        by_cases hne : (s n ⁻¹' {x}).Nonempty
        · let d := sInf ((fun ω' ↦ ‖u₀' ω' - x‖) '' (s n ⁻¹' {x}))
          have hbdd_d : BddBelow ((fun ω' ↦ ‖u₀' ω' - x‖) '' (s n ⁻¹' {x})) :=
            ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
          obtain ⟨_, ⟨ω₀, hω₀_mem, rfl⟩, hω₀_lt⟩ :=
            exists_lt_of_csInf_lt (hne.image _)
              (lt_add_of_pos_right d (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
          refine ⟨g₀ ω₀, fun ω hω ↦ ?_⟩
          have hx_eq : s n ω = x := hω
          have hd_le : d ≤ ‖u₀' ω - x‖ := csInf_le hbdd_d ⟨ω, hω, rfl⟩
          have htri : ‖(g₀ ω₀ : X) - u₀' ω‖ ≤ ‖u₀' ω₀ - x‖ + ‖u₀' ω - x‖ := by
            have : (g₀ ω₀ : X) - u₀' ω = (u₀' ω₀ - x) - (u₀' ω - x) := by
              change u₀' ω₀ - u₀' ω = _; abel
            rw [this]; exact norm_sub_le _ _
          rw [norm_sub_rev (u₀' ω) x] at htri hd_le
          have hbound : ‖(g₀ ω₀ : X) - u₀' ω‖ ≤ 2 * ‖x - u₀' ω‖ + 1 / (n + 1 : ℝ) := by
            linarith
          rwa [← hx_eq] at hbound
        · exact ⟨0, fun ω hω ↦ False.elim (hne ⟨ω, hω⟩)⟩
      choose pick hpick using h_near
      refine ⟨fun n ↦ @SimpleFunc.map Ω X ↥Y m' (pick n) (s n), fun ω ↦ ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ :=
        Metric.tendsto_atTop.mp (hu₀'_sm.tendsto_approx ω) (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [@SimpleFunc.coe_map _ _ _ m', Function.comp_apply, Subtype.dist_eq, dist_eq_norm]
      have h1 := hpick n (s n ω) ω rfl
      have h2 : ‖s n ω - u₀' ω‖ < ε / 4 := by
        rw [← dist_eq_norm]
        exact hN₁ n ((le_max_left N₁ N₂).trans hn)
      have hn_pos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
      have h3 : 1 / (n + 1 : ℝ) < ε / 2 := by
        rw [div_lt_div_iff₀ hn_pos (by positivity)]
        have hN2_le : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
        have hgt : 2 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
        nlinarith
      linarith
    refine ⟨g₀, hg₀_sm, ?_⟩
    filter_upwards [hae_Y, hu₀_ae, coeFn_submoduleLpIsometry μ Y 1 g] with ω hYω h1 h2
    ext
    have h3 : (submoduleLpIsometry μ Y 1).toLinearMap g = submoduleLpIsometry μ Y 1 g := rfl
    rw [← h2, ← h3, h1]
    change u₀ ω = ({ω | u₀ ω ∈ (Y : Set X)}.indicator u₀) ω
    exact (Set.indicator_of_mem (s := {ω | u₀ ω ∈ (Y : Set X)}) hYω u₀).symm

private lemma isClosed_lpMeas {Ω E : Type*} {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm' : m' ≤ m0) :
    IsClosed (lpMeas E ℝ m' 1 μ : Set (Lp E 1 μ)) := by
  have heq : (lpMeas E ℝ m' 1 μ : Set (Lp E 1 μ)) =
      {g : Lp E 1 μ | MeasureTheory.condExpLp (E := E) (μ := μ) hm' ENNReal.one_ne_top g = g} := by
    ext g
    exact ⟨fun hg ↦ MeasureTheory.condExpLp_eq_self_of_mem_lpMeas hm' ENNReal.one_ne_top hg,
      fun h ↦ h ▸ MeasureTheory.condExpLp_mem_lpMeas hm' ENNReal.one_ne_top g⟩
  rw [heq]
  exact isClosed_eq (MeasureTheory.condExpLp hm' ENNReal.one_ne_top).continuous continuous_id

private lemma lpMeas_trunc_mem {Ω E : Type*} {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Lp E 1 μ} (hg : g ∈ lpMeas E ℝ m' 1 μ) {A : Set Ω} (hA : MeasurableSet[m'] A)
    {h : Lp E 1 μ} (hae : ⇑h =ᵐ[μ] Aᶜ.indicator g) :
    h ∈ lpMeas E ℝ m' 1 μ := by
  obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hg
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨Aᶜ.indicator g₀, hg₀_sm.indicator hA.compl, ?_⟩
  refine hae.trans ?_
  filter_upwards [hg₀_ae] with ω hω
  by_cases hωA : ω ∈ Aᶜ <;> simp [hωA, hω]

private lemma isCompact_closure_weakSpace_of_mem {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set (Lp X 1 μ)} (hF : F ∈ nonemptyWeaklyCompactSubsets (Lp X 1 μ)) :
    IsCompact (closure (toWeakSpace ℝ (Lp X 1 μ) '' F)) := by
  have : T2Space (WeakSpace ℝ (Lp X 1 μ)) :=
    (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ (Lp X 1 μ)).t2Space
  have hcomp := (mem_nonemptyWeaklyCompactSubsets_iff.mp hF).2
  rwa [hcomp.isClosed.closure_eq]

private lemma tendsto_radiusFun_of_le_add_inv {X : Type*} [NormedAddCommGroup X]
    {S : Set X} {F : Set X} {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) {y : ℕ → X} (hy_mem : ∀ n, y n ∈ S)
    (hy_le : ∀ n, radiusFun F f (y n) ≤ restrictedRadius S F f + 1 / (n + 1 : ℝ)) :
    Tendsto (fun n ↦ radiusFun F f (y n)) atTop (𝓝 (restrictedRadius S F f)) := by
  have hbdd := bddBelow_radiusFun_image_of_isMonotoneRadiusFun S hf_mono
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo : restrictedRadius S F f ≤ radiusFun F f (y n) :=
    restrictedRadius_le_radiusFun hbdd (hy_mem n)
  have hfrac : 1 / (n + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_add_one_pos n)]
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h2 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [hy_le n]⟩

private lemma mapClusterPt_of_tendsto_sub_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {x : G} {a b : ℕ → G} (ha : MapClusterPt x atTop a)
    (hdiff : Tendsto (fun k ↦ b k - a k) atTop (𝓝 0)) :
    MapClusterPt x atTop b := by
  rw [mapClusterPt_iff_frequently] at ha ⊢
  intro U hU
  have hadd : Continuous (fun p : G × G ↦ p.1 + p.2) := continuous_add
  have hmem_prod : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 (x, (0 : G)) :=
    hadd.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hmem_prod
  have hev : ∀ᶠ k in atTop, b k - a k ∈ W := hdiff.eventually hW
  exact ((ha V hV).and_eventually hev).mono fun k ⟨hak, hwk⟩ ↦ by
    have hb_eq : b k = a k + (b k - a k) := by abel
    rw [hb_eq]
    exact hVW (Set.mk_mem_prod hak hwk)

private lemma bochnerL1_subalgebra_center_exists {Ω X : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥Y))
    (hm' : {m' : MeasurableSpace Ω // m' ≤ m0}) {S : Set (Lp Y 1 μ)}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (lpMeas Y ℝ hm'.1 1 μ : Set (Lp Y 1 μ)))
    (hS_trunc : ∀ g ∈ S, ∀ A : Set Ω, MeasurableSet[hm'.1] A → ∀ h : Lp Y 1 μ,
      ⇑h =ᵐ[μ] Aᶜ.indicator g → h ∈ S)
    {F : Set (Lp X 1 μ)} (hF_wc : IsCompact (closure (toWeakSpace ℝ (Lp X 1 μ) '' F)))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf_mono : IsMonotoneRadiusFun f)
    (hf_wlsc : LowerSemicontinuous
      (fun w : WeakSpace ℝ (Lp X 1 μ) ↦ radiusFun F f ((toWeakSpace ℝ (Lp X 1 μ)).symm w)))
    (g_seq : ℕ → Lp Y 1 μ) (hg_mem : ∀ n, g_seq n ∈ S)
    (hg_bdd : Bornology.IsBounded (Set.range g_seq))
    (hg_tend : Tendsto (fun n ↦ radiusFun F f (submoduleLpIsometry μ Y 1 (g_seq n))) atTop
      (𝓝 (restrictedRadius (submoduleLpIsometry μ Y 1 '' S) F f))) :
    (restrictedCenters (submoduleLpIsometry μ Y 1 '' S) F f).Nonempty := by
  classical
  let ι := submoduleLpIsometry μ Y 1
  have hF_bdd_ui :=
    MeasureTheory.Lp.isBounded_and_uniformIntegrable_of_isCompact_closure_toWeakSpace hF_wc
  have hF_ui : UniformIntegrable (fun u : F ↦ (u.1 : Ω → X)) 1 μ := hF_bdd_ui.2
  have hg_lpMeas : ∀ n, g_seq n ∈ lpMeas Y ℝ hm'.1 1 μ := fun n ↦ hS_sub (hg_mem n)
  obtain ⟨φ, A, h_seq, hφ_mono, hA_meas, _, hA_tend, _, hh_ae, hh_bdd, hh_ui⟩ :=
    MeasureTheory.Lp.exists_subseq_pairwise_disjoint_lpMeas_uniformIntegrable hm'.2 hg_lpMeas hg_bdd
  have hh_memS : ∀ k, h_seq k ∈ S := fun k ↦
    hS_trunc (g_seq (φ k)) (hg_mem (φ k)) (A k) (hA_meas k) (h_seq k) (hh_ae k)
  obtain ⟨M_g0, hM_g0⟩ := isBounded_iff_forall_norm_le.mp hg_bdd
  let M_g : ℝ := max M_g0 0
  let c : ℕ → ℝ := fun k ↦ ∫ ω in A k, ‖g_seq (φ k) ω‖ ∂μ
  have hc_mem (k : ℕ) : c k ∈ Set.Icc 0 M_g := by
    refine ⟨setIntegral_nonneg (hm'.2 _ (hA_meas k)) fun _ _ ↦ norm_nonneg _, ?_⟩
    have hle1 : ∫ ω in A k, ‖g_seq (φ k) ω‖ ∂μ ≤ ∫ ω, ‖g_seq (φ k) ω‖ ∂μ :=
      setIntegral_le_integral (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hnorm_eq : ∫ ω, ‖g_seq (φ k) ω‖ ∂μ = ‖g_seq (φ k)‖ :=
      (L1.norm_eq_integral_norm _).symm
    have hle2 : ‖g_seq (φ k)‖ ≤ M_g := (hM_g0 (g_seq (φ k)) ⟨φ k, rfl⟩).trans (le_max_left _ _)
    exact hle1.trans (hnorm_eq ▸ hle2)
  obtain ⟨c₀, hc₀_mem, ψ, hψ_mono, hc_tend⟩ := isCompact_Icc.tendsto_subseq hc_mem
  let K_h : Set (Lp Y 1 μ) := Set.range (h_seq ∘ ψ)
  have hKh_bdd : Bornology.IsBounded K_h :=
    hh_bdd.subset (by rintro _ ⟨k, rfl⟩; exact ⟨ψ k, rfl⟩)
  have hKh_ui : UniformIntegrable (fun u : K_h ↦ (u.1 : Ω → Y)) 1 μ := by
    have h1 := MeasureTheory.unifIntegrable_iff'.mp hh_ui.1
    refine ⟨MeasureTheory.unifIntegrable_iff'.mpr fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ, hδ, hδ_spec⟩ := h1 ε hε
      exact ⟨δ, hδ, fun u s hs hμs ↦ by
        rw [← u.2.choose_spec]
        exact hδ_spec (ψ u.2.choose) s hs hμs⟩
    · refine lt_of_le_of_lt (iSup_le fun u ↦ ?_) hh_ui.2
      rw [← u.2.choose_spec]
      exact le_iSup (fun i ↦ eLpNorm (h_seq i : Ω → Y) 1 μ) (ψ u.2.choose)
  have h_comp_Y : IsCompact (closure (toWeakSpace ℝ (Lp Y 1 μ) '' K_h)) :=
    MeasureTheory.Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable_of_isReflexive
      hY hKh_bdd hKh_ui
  obtain ⟨w_lim, hw_lim_mem, hw_lim_cl⟩ := h_comp_Y.exists_clusterPt
    (f := Filter.map (fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (h_seq (ψ k))) atTop)
    (Filter.le_principal_iff.mpr (Filter.Eventually.of_forall
      (p := fun k ↦ toWeakSpace ℝ (Lp Y 1 μ) (h_seq (ψ k)) ∈
        closure (toWeakSpace ℝ (Lp Y 1 μ) '' K_h))
      fun k ↦ subset_closure ⟨h_seq (ψ k), ⟨k, rfl⟩, rfl⟩))
  let g_lim : Lp Y 1 μ := (toWeakSpace ℝ (Lp Y 1 μ)).symm w_lim
  have hg_lim_mem : g_lim ∈ S := by
    have hw_closed : IsClosed (toWeakSpace ℝ (Lp Y 1 μ) '' S) :=
      isClosed_weakSpace_of_isClosed_convex hS_closed hS_conv
    have hsub : toWeakSpace ℝ (Lp Y 1 μ) '' K_h ⊆ toWeakSpace ℝ (Lp Y 1 μ) '' S := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨h_seq (ψ k), hh_memS (ψ k), rfl⟩
    rcases hw_closed.closure_subset_iff.mpr hsub hw_lim_mem with ⟨y₀, hy₀, heq⟩
    have : g_lim = y₀ := (toWeakSpace ℝ (Lp Y 1 μ)).injective (by simp [g_lim, heq])
    rwa [this]
  let u_lim : Lp X 1 μ := ι g_lim
  have hu_lim_mem : u_lim ∈ ι '' S := ⟨g_lim, hg_lim_mem, rfl⟩
  let T_weak : WeakSpace ℝ (Lp Y 1 μ) → WeakSpace ℝ (Lp X 1 μ) :=
    fun w ↦ toWeakSpace ℝ (Lp X 1 μ) (ι ((toWeakSpace ℝ (Lp Y 1 μ)).symm w))
  have hT_cont : Continuous T_weak := by
    rw [(NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ (Lp X 1 μ)).continuous_iff]
    refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun Λ ↦ ?_)
    let Λ_Y : StrongDual ℝ (Lp Y 1 μ) := Λ.comp ι.toContinuousLinearMap
    exact (WeakDual.eval_continuous Λ_Y).comp
      (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ (Lp Y 1 μ)).continuous
  have hu_cl : MapClusterPt (toWeakSpace ℝ (Lp X 1 μ) u_lim) atTop
      (fun k ↦ toWeakSpace ℝ (Lp X 1 μ) (ι (h_seq (ψ k)))) := by
    have h_eq_w : T_weak w_lim = toWeakSpace ℝ (Lp X 1 μ) u_lim := by simp [T_weak, g_lim, u_lim]
    rw [← h_eq_w]
    exact hw_lim_cl.map hT_cont.continuousAt tendsto_map
  set R : ℝ := restrictedRadius (ι '' S) F f
  have hbdd_S := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (ι '' S) hf_mono
  have hg_sub_tend : Tendsto (fun k ↦ radiusFun F f (ι (g_seq (φ (ψ k))))) atTop (𝓝 R) :=
    hg_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hrad_of_cl_tend : ∀ {b : ℕ → Lp X 1 μ},
      MapClusterPt (toWeakSpace ℝ (Lp X 1 μ) u_lim) atTop (fun k ↦ toWeakSpace ℝ (Lp X 1 μ) (b k)) →
      Tendsto (fun k ↦ radiusFun F f (b k)) atTop (𝓝 R) →
      radiusFun F f u_lim ≤ R := by
    intro b hb_cl hb_tend
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_contra! hgt
    have hopen : IsOpen {w : WeakSpace ℝ (Lp X 1 μ) |
        R + ε < radiusFun F f ((toWeakSpace ℝ (Lp X 1 μ)).symm w)} := by
      have heq : {w : WeakSpace ℝ (Lp X 1 μ) |
          R + ε < radiusFun F f ((toWeakSpace ℝ (Lp X 1 μ)).symm w)} =
          {w : WeakSpace ℝ (Lp X 1 μ) |
            radiusFun F f ((toWeakSpace ℝ (Lp X 1 μ)).symm w) ≤ R + ε}ᶜ := by
        ext w; simp [not_le]
      rw [heq]
      exact (hf_wlsc.isClosed_preimage (R + ε)).isOpen_compl
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb_tend ε hε
    have hfreq : ∃ᶠ k in atTop, R + ε < radiusFun F f (b k) :=
      hb_cl.frequently (hopen.mem_nhds (by change R + ε < radiusFun F f u_lim; linarith))
    obtain ⟨k, hlt, hk⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop N)).exists
    have h1 := (abs_lt.mp (by rw [← Real.dist_eq]; exact hN k hk)).2
    linarith
  have hu_le_R : radiusFun F f u_lim ≤ R := by
    rcases hc₀_mem.1.eq_or_lt with hc₀_eq | hc₀_pos
    · have hnorm_diff (k : ℕ) : ‖ι (h_seq (ψ k)) - ι (g_seq (φ (ψ k)))‖ = c (ψ k) := by
        have h1 : ι (h_seq (ψ k)) - ι (g_seq (φ (ψ k))) = ι (h_seq (ψ k) - g_seq (φ (ψ k))) :=
          (map_sub ι _ _).symm
        rw [h1, ι.norm_map, L1.norm_eq_integral_norm]
        have hA_m0 : MeasurableSet[m0] (A (ψ k)) := hm'.2 _ (hA_meas (ψ k))
        have hae : (fun ω ↦ ‖(h_seq (ψ k) - g_seq (φ (ψ k))) ω‖) =ᵐ[μ]
            (A (ψ k)).indicator (fun ω ↦ ‖g_seq (φ (ψ k)) ω‖) := by
          filter_upwards [Lp.coeFn_sub (h_seq (ψ k)) (g_seq (φ (ψ k))), hh_ae (ψ k)] with ω hsub hhs
          rw [hsub, Pi.sub_apply, hhs]
          by_cases hω : ω ∈ A (ψ k) <;> simp [hω]
        rw [integral_congr_ae hae, integral_indicator hA_m0]
      have hweak_diff : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X 1 μ) (ι (g_seq (φ (ψ k)))) -
          toWeakSpace ℝ (Lp X 1 μ) (ι (h_seq (ψ k)))) atTop (𝓝 0) := by
        have hsub_eq : (fun k ↦ toWeakSpace ℝ (Lp X 1 μ) (ι (g_seq (φ (ψ k)))) -
            toWeakSpace ℝ (Lp X 1 μ) (ι (h_seq (ψ k)))) =
            fun k ↦ toWeakSpace ℝ (Lp X 1 μ) (ι (g_seq (φ (ψ k))) - ι (h_seq (ψ k))) :=
          funext fun k ↦ (map_sub (toWeakSpace ℝ (Lp X 1 μ)) _ _).symm
        rw [hsub_eq, ← map_zero (toWeakSpaceCLM ℝ (Lp X 1 μ))]
        refine (toWeakSpaceCLM ℝ (Lp X 1 μ)).continuous.tendsto 0 |>.comp ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_rev : (fun k ↦ ‖ι (g_seq (φ (ψ k))) - ι (h_seq (ψ k))‖) = fun k ↦ c (ψ k) :=
          funext fun k ↦ by rw [norm_sub_rev, hnorm_diff k]
        rw [hnorm_rev]
        exact hc₀_eq ▸ hc_tend
      exact hrad_of_cl_tend (mapClusterPt_of_tendsto_sub_zero hu_cl hweak_diff) hg_sub_tend
    · obtain ⟨δ, hδ_pos, hδ_spec⟩ := (MeasureTheory.unifIntegrable_iff'.mp hF_ui.1)
        (ENNReal.ofReal (c₀ / 4)) (ENNReal.ofReal_pos.mpr (by linarith))
      obtain ⟨K₁, hK₁⟩ := (ENNReal.tendsto_atTop_zero.mp (hA_tend.comp hψ_mono.tendsto_atTop))
        δ hδ_pos
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hc_tend (c₀ / 2) (half_pos hc₀_pos)
      have h_ev_le : ∀ᶠ k in atTop, radiusFun F f (ι (h_seq (ψ k))) ≤
          radiusFun F f (ι (g_seq (φ (ψ k)))) := by
        rw [eventually_atTop]
        refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
        have hA_m0 : MeasurableSet[m0] (A (ψ k)) := hm'.2 _ (hA_meas (ψ k))
        have h_c_ge : c₀ / 2 ≤ c (ψ k) := by
          have h1 := (abs_lt.mp (by
            rw [← Real.dist_eq]; exact hK₂ k ((le_max_right K₁ K₂).trans hk))).1
          dsimp only [Function.comp_apply] at h1
          linarith
        refine hf_mono (distProfile_nonneg _ _) fun u ↦ ?_
        have hF_bdd : Bornology.IsBounded F := hF_bdd_ui.1
        rw [distProfile_apply hF_bdd u, distProfile_apply hF_bdd u]
        have hu_A : ∫ ω in A (ψ k), ‖u.1 ω‖ ∂μ ≤ c₀ / 4 := by
          have he := hδ_spec u (A (ψ k)) hA_m0 (hK₁ k ((le_max_left K₁ K₂).trans hk))
          have h_eq : (eLpNorm (u.1 : Ω → X) 1 (μ.restrict (A (ψ k)))).toReal =
              ∫ ω in A (ψ k), ‖u.1 ω‖ ∂μ := by
            rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u.1).restrict,
              ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u.1).restrict]
          rw [← h_eq]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
            (ENNReal.toReal_ofReal (by linarith))
        have hint_g : IntegrableOn (fun ω ↦ ‖g_seq (φ (ψ k)) ω‖) (A (ψ k)) μ :=
          (memLp_one_iff_integrable.mp (Lp.memLp _)).norm.integrableOn
        have hint_u : IntegrableOn (fun ω ↦ ‖u.1 ω‖) (A (ψ k)) μ :=
          (memLp_one_iff_integrable.mp (Lp.memLp u.1)).norm.integrableOn
        have hint_diff : Integrable (fun ω ↦ ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖) μ := by
          refine (memLp_one_iff_integrable.mp (Lp.memLp (ι (g_seq (φ (ψ k))) - u.1))).norm.congr ?_
          filter_upwards [Lp.coeFn_sub (ι (g_seq (φ (ψ k)))) u.1,
            coeFn_submoduleLpIsometry μ Y 1 (g_seq (φ (ψ k)))] with ω h1 h2
          rw [h1, Pi.sub_apply, h2]
        have htri_A : c (ψ k) ≤ (∫ ω in A (ψ k), ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ ∂μ) +
            ∫ ω in A (ψ k), ‖u.1 ω‖ ∂μ := by
          rw [← integral_add hint_diff.integrableOn hint_u]
          refine setIntegral_mono_on hint_g (hint_diff.integrableOn.add hint_u) hA_m0 fun ω _ ↦ ?_
          have h1 : ‖g_seq (φ (ψ k)) ω‖ = ‖((g_seq (φ (ψ k)) ω : X) - u.1 ω) + u.1 ω‖ := by
            change ‖(g_seq (φ (ψ k)) ω : X)‖ = _
            rw [sub_add_cancel]
          rw [h1]
          exact norm_add_le _ _
        have hA_comp : ∫ ω in A (ψ k), ‖u.1 ω‖ ∂μ ≤
            ∫ ω in A (ψ k), ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ ∂μ := by linarith
        have h_lhs : ‖ι (h_seq (ψ k)) - u.1‖ =
            (∫ ω in A (ψ k), ‖u.1 ω‖ ∂μ) +
              ∫ ω in (A (ψ k))ᶜ, ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ ∂μ := by
          rw [L1.norm_eq_integral_norm]
          have hae_lhs : (fun ω ↦ ‖(ι (h_seq (ψ k)) - u.1) ω‖) =ᵐ[μ]
              fun ω ↦ if ω ∈ A (ψ k) then ‖u.1 ω‖ else ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ := by
            filter_upwards [Lp.coeFn_sub (ι (h_seq (ψ k))) u.1,
              coeFn_submoduleLpIsometry μ Y 1 (h_seq (ψ k)), hh_ae (ψ k)] with ω h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
            by_cases hω : ω ∈ A (ψ k) <;> simp [hω]
          have hint_if : Integrable
              (fun ω ↦ if ω ∈ A (ψ k) then ‖u.1 ω‖ else ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖) μ :=
            ((memLp_one_iff_integrable.mp (Lp.memLp u.1)).norm.indicator hA_m0).add
              (hint_diff.indicator hA_m0.compl) |>.congr
                (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A (ψ k) <;> simp [hω])
          rw [integral_congr_ae hae_lhs, ← integral_add_compl hA_m0 hint_if]
          congr 1
          · refine setIntegral_congr_fun hA_m0 fun ω hω ↦ by simp [hω]
          · refine setIntegral_congr_fun hA_m0.compl fun ω hω ↦ by simp [show ω ∉ A (ψ k) from hω]
        have h_rhs : ‖ι (g_seq (φ (ψ k))) - u.1‖ =
            (∫ ω in A (ψ k), ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ ∂μ) +
              ∫ ω in (A (ψ k))ᶜ, ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ ∂μ := by
          rw [L1.norm_eq_integral_norm]
          have hae_rhs : (fun ω ↦ ‖(ι (g_seq (φ (ψ k))) - u.1) ω‖) =ᵐ[μ]
              fun ω ↦ ‖(g_seq (φ (ψ k)) ω : X) - u.1 ω‖ := by
            filter_upwards [Lp.coeFn_sub (ι (g_seq (φ (ψ k)))) u.1,
              coeFn_submoduleLpIsometry μ Y 1 (g_seq (φ (ψ k)))] with ω h1 h2
            rw [h1, Pi.sub_apply, h2]
          rw [integral_congr_ae hae_rhs, ← integral_add_compl hA_m0 hint_diff]
        linarith
      have h_ev_ge : ∀ᶠ k in atTop, R ≤ radiusFun F f (ι (h_seq (ψ k))) :=
        Eventually.of_forall fun k ↦
          restrictedRadius_le_radiusFun hbdd_S ⟨h_seq (ψ k), hh_memS (ψ k), rfl⟩
      have hh_tend : Tendsto (fun k ↦ radiusFun F f (ι (h_seq (ψ k)))) atTop (𝓝 R) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_sub_tend h_ev_ge h_ev_le
      exact hrad_of_cl_tend hu_cl hh_tend
  exact ⟨u_lim, hu_lim_mem, le_antisymm hu_le_R (restrictedRadius_le_radiusFun hbdd_S hu_lim_mem)⟩

/-- **Theorem 3.11(a)** (`\label{T11}`, `main.tex` lines 600, 606–615): Let `Y ≤ X` be a reflexive
subspace of `X` and `(Ω, Σ, μ)` a finite measure space. For every `F ∈ 𝒲𝒞(L_1(Σ, X))`, every
sub-`σ`-algebra `Σ' ≤ Σ`, and every monotone, coercive radius functional `f : ℓ_∞(F) → ℝ` such
that `r_f(·, F)` is weakly lower semicontinuous on `L_1(Σ, X)`, `Cent_{L_1(Σ', Y)}^f(F) ≠ ∅`. -/
theorem theorem_3_11_a {Ω X : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥Y))
    (hm' : {m' : MeasurableSpace Ω // m' ≤ m0})
    {F : Set (Lp X 1 μ)} (hF : F ∈ nonemptyWeaklyCompactSubsets (Lp X 1 μ))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_wlsc : LowerSemicontinuous
      (fun w : WeakSpace ℝ (Lp X 1 μ) ↦ radiusFun F f ((toWeakSpace ℝ (Lp X 1 μ)).symm w))) :
    (restrictedCenters
      (((lpMeas X ℝ hm'.1 1 μ) ⊓ (submoduleLpIsometry μ Y 1).toLinearMap.range :
        Submodule ℝ (Lp X 1 μ)) : Set (Lp X 1 μ)) F f).Nonempty := by
  have : CompleteSpace ↥Y := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hY
  have hY_closed : IsClosed (Y : Set X) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace ↥Y›).isClosed
  have hF_wc := isCompact_closure_weakSpace_of_mem hF
  have hF_mem : F ∈ nonemptyClosedBoundedSubsets (Lp X 1 μ) :=
    nonemptyWeaklyCompactSubsets_subset_nonemptyClosedBoundedSubsets hF
  let ι := submoduleLpIsometry μ Y 1
  let M_meas : Submodule ℝ (Lp Y 1 μ) := lpMeas Y ℝ hm'.1 1 μ
  have hV_eq : ι '' (M_meas : Set (Lp Y 1 μ)) =
      (((lpMeas X ℝ hm'.1 1 μ) ⊓ ι.toLinearMap.range :
        Submodule ℝ (Lp X 1 μ)) : Set (Lp X 1 μ)) := by
    rw [← lpMeas_map_submoduleLpIsometry_eq (m' := hm'.1) Y hY_closed]
    ext u; rfl
  rw [← hV_eq]
  set R : ℝ := restrictedRadius (ι '' (M_meas : Set (Lp Y 1 μ))) F f
  have hex_seq (n : ℕ) : ∃ g : Lp Y 1 μ,
      g ∈ (M_meas : Set (Lp Y 1 μ)) ∧ radiusFun F f (ι g) ≤ R + 1 / (n + 1 : ℝ) := by
    have hlt : R < R + 1 / (n + 1 : ℝ) := lt_add_of_pos_right R (by positivity)
    dsimp only [R] at hlt
    rw [restrictedRadius_def] at hlt
    have hne : ((fun y ↦ radiusFun F f y) '' (ι '' (M_meas : Set (Lp Y 1 μ)))).Nonempty :=
      ⟨radiusFun F f 0, 0, ⟨0, M_meas.zero_mem, map_zero ι⟩, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hv with ⟨g, hg, rfl⟩
    exact ⟨g, hg, hv_lt.le⟩
  choose g_seq hg_mem hg_rad using hex_seq
  obtain ⟨M_c, hM_c⟩ := coercive_radiusFun_of_isCoerciveRadiusFun hF_mem hf_coerc (R + 2)
  have hg_bdd : Bornology.IsBounded (Set.range g_seq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M_c 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_contra! hgt
    have h1 : 1 / (n + 1 : ℝ) ≤ 1 := by rw [div_le_one (Nat.cast_add_one_pos n)]; linarith
    have hnorm : M_c ≤ ‖ι (g_seq n)‖ := by
      rw [ι.norm_map]; exact (le_max_left M_c 0).trans hgt.le
    linarith [hM_c (ι (g_seq n)) hnorm, hg_rad n]
  have hg_tend := tendsto_radiusFun_of_le_add_inv (S := ι '' (M_meas : Set (Lp Y 1 μ))) hf_mono
    (fun n ↦ ⟨g_seq n, hg_mem n, rfl⟩) hg_rad
  exact bochnerL1_subalgebra_center_exists Y hY hm' (isClosed_lpMeas μ hm'.2) M_meas.convex
    Set.Subset.rfl (fun _ hg _ hA _ hae ↦ lpMeas_trunc_mem hg hA hae)
    hF_wc hf_mono hf_wlsc g_seq hg_mem hg_bdd hg_tend

/-- **Remark 3.12** (after Theorem 3.11, `main.tex` lines 619–621): For a reflexive subspace `Y
≤ X` and
sub-σ-algebra `Σ' ≤ Σ`, the triplet `(L_1(Σ, X), B_{L_1(Σ', Y)}, 𝒲𝒞(L_1(Σ, X)))` has `rcp` for
all monotone radius functionals `f : ℓ_∞(F) → ℝ` with `r_f(·, F)` weakly lower semicontinuous on
`L_1(Σ, X)` (coercivity is unneeded on the bounded unit ball). -/
theorem remark_3_11_unitBall {Ω X : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥Y))
    (hm' : {m' : MeasurableSpace Ω // m' ≤ m0}) :
    HasRestrictedFCenterProp
      ((((lpMeas X ℝ hm'.1 1 μ) ⊓ (submoduleLpIsometry μ Y 1).toLinearMap.range :
        Submodule ℝ (Lp X 1 μ)) : Set (Lp X 1 μ)) ∩ Metric.closedBall 0 1)
      (nonemptyWeaklyCompactSubsets (Lp X 1 μ))
      (fun F ↦ {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ | IsMonotoneRadiusFun f ∧
        LowerSemicontinuous (fun w : WeakSpace ℝ (Lp X 1 μ) ↦
          radiusFun F f ((toWeakSpace ℝ (Lp X 1 μ)).symm w))}) := by
  intro F hF f ⟨hf_mono, hf_wlsc⟩
  have : CompleteSpace ↥Y := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hY
  have hY_closed : IsClosed (Y : Set X) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace ↥Y›).isClosed
  have hF_wc := isCompact_closure_weakSpace_of_mem hF
  let ι := submoduleLpIsometry μ Y 1
  let M_meas : Submodule ℝ (Lp Y 1 μ) := lpMeas Y ℝ hm'.1 1 μ
  let S : Set (Lp Y 1 μ) := (M_meas : Set (Lp Y 1 μ)) ∩ Metric.closedBall 0 1
  have hV_eq : ι '' S =
      ((((lpMeas X ℝ hm'.1 1 μ) ⊓ ι.toLinearMap.range : Submodule ℝ (Lp X 1 μ)) :
        Set (Lp X 1 μ)) ∩ Metric.closedBall 0 1) := by
    rw [← lpMeas_map_submoduleLpIsometry_eq (m' := hm'.1) Y hY_closed]
    ext u; constructor
    · rintro ⟨g, ⟨hgM, hg_ball⟩, rfl⟩
      refine ⟨⟨g, hgM, rfl⟩, ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right, ι.norm_map] using hg_ball
    · rintro ⟨⟨g, hgM, rfl⟩, hu_ball⟩
      refine ⟨g, ⟨hgM, ?_⟩, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, ι.norm_map] using hu_ball
  have hS_trunc : ∀ g ∈ S, ∀ A : Set Ω, MeasurableSet[hm'.1] A →
      ∀ h : Lp Y 1 μ, ⇑h =ᵐ[μ] Aᶜ.indicator g → h ∈ S := by
    rintro g ⟨hgM, hg_ball⟩ A hA h hae
    refine ⟨lpMeas_trunc_mem hgM hA hae, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hg_ball ⊢
    have heLp_le : eLpNorm h 1 μ ≤ eLpNorm g 1 μ :=
      (eLpNorm_congr_ae hae).trans_le
        (eLpNorm_indicator_le _ (hm'.2 _ hA.compl).nullMeasurableSet)
    exact (show ‖h‖ ≤ ‖g‖ by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) heLp_le).trans hg_ball
  rw [← hV_eq]
  set R : ℝ := restrictedRadius (ι '' S) F f
  have h0S : (0 : Lp Y 1 μ) ∈ S := ⟨M_meas.zero_mem, Metric.mem_closedBall_self zero_le_one⟩
  have hex_seq (n : ℕ) : ∃ g : Lp Y 1 μ,
      g ∈ S ∧ radiusFun F f (ι g) ≤ R + 1 / (n + 1 : ℝ) := by
    have hlt : R < R + 1 / (n + 1 : ℝ) := lt_add_of_pos_right R (by positivity)
    dsimp only [R] at hlt
    rw [restrictedRadius_def] at hlt
    have hne : ((fun y ↦ radiusFun F f y) '' (ι '' S)).Nonempty :=
      ⟨radiusFun F f 0, 0, ⟨0, h0S, map_zero ι⟩, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hv with ⟨g, hg, rfl⟩
    exact ⟨g, hg, hv_lt.le⟩
  choose g_seq hg_mem hg_rad using hex_seq
  have hg_bdd : Bornology.IsBounded (Set.range g_seq) :=
    Metric.isBounded_closedBall.subset (by rintro _ ⟨n, rfl⟩; exact (hg_mem n).2)
  have hg_tend := tendsto_radiusFun_of_le_add_inv (S := ι '' S) hf_mono
    (fun n ↦ ⟨g_seq n, hg_mem n, rfl⟩) hg_rad
  exact bochnerL1_subalgebra_center_exists Y hY hm'
    ((isClosed_lpMeas μ hm'.2).inter Metric.isClosed_closedBall)
    (M_meas.convex.inter (convex_closedBall 0 1))
    Set.inter_subset_left hS_trunc hF_wc hf_mono hf_wlsc g_seq hg_mem hg_bdd hg_tend

end Theorem311a

end Papers.arxiv_2311_15818
