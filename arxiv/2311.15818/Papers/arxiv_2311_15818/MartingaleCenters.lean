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
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2311_15818.LEmbeddedCenters

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Weak Compactness of Minimizers and Martingale Approximation in $L_1(\Sigma, X)$

This module formalizes Lemma 3.7 (`\label{L2}`) and Theorem 3.8 (`\label{T4}`) of Section 3
(`main.tex` lines 556–580) of Das and Paul (`arXiv:2311.15818v2`), together with an explicit
counterexample showing that continuity of `f` is required in Theorem 3.8:

* **Lemma 3.7 (`\label{L2}`)**: Minimizing sequences in an $L$-embedded subspace $Y \le X$ for
  strictly monotone, coercive, weak-$*$ lower semicontinuous radius functionals are relatively
  weakly compact (`lemma_3_7`).
* **Theorem 3.8 (`\label{T4}`)**: Martingale approximation of restricted $f$-centers along an
  increasing filtration $\Sigma_n \uparrow \Sigma_\infty$ in $L_1(\Sigma, X)$ (`theorem_3_8`),
  together with a concrete counterexample (`theorem_3_8_counterexample_without_continuous`)
  demonstrating that continuity of $f$ is required.

## Main declarations

* `lemma_3_7`
* `theorem_3_8`, `theorem_3_8_counterexample_without_continuous`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Lemma 3.7 (`\label{L2}`, lines 558–560): `lemma_3_7`.
  - Theorem 3.8 (`\label{T4}`, lines 564–580): `theorem_3_8`,
    `theorem_3_8_counterexample_without_continuous` (see `README.md` for the omitted continuity
    hypothesis note).
-/

public section

open Filter Function MeasureTheory Metric Set Topology WeakDual
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

section MartingaleCenters

/-- **Lemma 3.7** (`\label{L2}`, `main.tex` lines 558–560): Let `X` be an $L$-embedded Banach
space, `Y ≤ X` an $L$-embedded subspace, `F ∈ ℬ(X)`, and `f : ℓ_∞(F) → ℝ_{≥ 0}` strictly monotone
and coercive with `r_f(·, F)` weak-$*$ lower semicontinuous on `X**`. Every minimizing sequence
`(y_n)` in `Y` with `r_f(y_n, F) → rad_Y^f(F)` is relatively weakly compact in `X`. -/
theorem lemma_3_7 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : NormedSpace.IsLEmbedded ℝ X) (Y : Submodule ℝ X) (hY : NormedSpace.IsLEmbedded ℝ Y)
    {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_strict : IsStrictlyMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ)))
    {y : ℕ → X} (hy_mem : ∀ n, y n ∈ Y)
    (hy_lim : Tendsto (fun n ↦ radiusFun F f (y n)) atTop (𝓝 (restrictedRadius (Y : Set X) F f))) :
    IsCompact (closure (toWeakSpace ℝ X '' Set.range y)) := by
  have : CompleteSpace X := hX.completeSpace
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨hF_ne, _, hF_bdd⟩
  have : Nonempty F := hF_ne.to_subtype
  have hf_mono : IsMonotoneRadiusFun f := hf_strict.isMonotoneRadiusFun
  have hf_wstrict : IsWeaklyStrictlyMonotoneRadiusFun f :=
    hf_strict.isWeaklyStrictlyMonotoneRadiusFun
  set R := restrictedRadius (Y : Set X) F f
  obtain ⟨M, hM⟩ := coercive_radiusFun_of_isCoerciveRadiusFun hF hf_coerc (R + 1)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy_lim 1 zero_lt_one
  let B : ℝ := max (max M 0)
    ((Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one fun n ↦ ‖y n‖)
  have hy_bdd : ∀ n : ℕ, ‖y n‖ ≤ B := fun n ↦ by
    by_cases hn : n ≤ N₀
    · exact (Finset.le_sup' (fun k ↦ ‖y k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · push Not at hn
      have hlt : radiusFun F f (y n) < R + 1 := by
        have h1 := hN₀ n hn.le
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      by_contra hgt
      push Not at hgt
      have hM_le : M ≤ ‖y n‖ :=
        ((le_max_left M 0).trans (le_max_left _ _)).trans_lt hgt |>.le
      linarith [hM (y n) hM_le]
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  let ι_w := NormedSpace.inclusionInDoubleDualWeak ℝ X
  let w : ℕ → WeakDual ℝ (StrongDual ℝ X) := fun n ↦ StrongDual.toWeakDual (j (y n))
  let K_dual : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B) ∩
      (WeakDual.toStrongDual ⁻¹' (bidualStrongSubmodule Y : Set _))
  have hK_dual_comp : IsCompact K_dual :=
    (WeakDual.isCompact_closedBall 0 B).inter_right (isClosed_preimage_bidualStrongSubmodule Y)
  have hw_mem : ∀ n : ℕ, w n ∈ K_dual := fun n ↦ by
    refine ⟨?_, ?_⟩
    · simp only [w, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      calc ‖j (y n)‖ = ‖y n‖ := (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _
        _ ≤ B := hy_bdd n
    · exact inclusionInDoubleDual_mem_bidualStrongSubmodule Y (hy_mem n)
  have hcl_sub_K : closure (Set.range w) ⊆ K_dual :=
    hK_dual_comp.isClosed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hw_mem)
  have hcl_comp : IsCompact (closure (Set.range w)) :=
    hK_dual_comp.of_isClosed_subset isClosed_closure hcl_sub_K
  let Acc : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    ⋂ N : ℕ, closure (Set.range fun m ↦ w (m + N))
  have hAcc_sub_cent : Acc ⊆
      StrongDual.toWeakDual '' (j '' restrictedCenters (Y : Set X) F f) := by
    intro φ hφ
    rw [Set.mem_iInter] at hφ
    have hφ_K : φ ∈ K_dual := hcl_sub_K (by simpa using hφ 0)
    let z : StrongDual ℝ (StrongDual ℝ X) := WeakDual.toStrongDual φ
    have hz_le : radiusFun (j '' F) (bidualLiftFun F f) z ≤ R := by
      by_contra hgt
      push Not at hgt
      let ε : ℝ := (radiusFun (j '' F) (bidualLiftFun F f) z - R) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hopen : IsOpen {ψ : WeakDual ℝ (StrongDual ℝ X) |
          R + ε < radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual ψ)} :=
        hf_lsc.isOpen_preimage (R + ε)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy_lim ε hε
      obtain ⟨_, hU_mem, ⟨m, rfl⟩⟩ := mem_closure_iff_nhds.mp (hφ N₁) _
        (hopen.mem_nhds (by
          change R + ε < radiusFun (j '' F) (bidualLiftFun F f) z
          dsimp only [ε]
          linarith))
      have h1 := hN₁ (m + N₁) (Nat.le_add_left N₁ m)
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual (w (m + N₁))) =
          radiusFun F f (y (m + N₁)) :=
        radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f (y (m + N₁))
      have hlt : R + ε < radiusFun (j '' F) (bidualLiftFun F f)
          (WeakDual.toStrongDual (w (m + N₁))) := hU_mem
      rw [h2] at hlt
      linarith
    have hbdd_bar := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
      (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
      (linIsomLiftFun_isMonotoneRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_mono)
    have hrad_eq := restrictedRadius_bidualStrongSubmodule_eq hX hY hF hf_mono
    have hz_cent : z ∈ restrictedCenters
        (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
        (j '' F) (bidualLiftFun F f) :=
      ⟨hφ_K.2, le_antisymm (hz_le.trans_eq hrad_eq.symm)
        (restrictedRadius_le_radiusFun hbdd_bar hφ_K.2)⟩
    rw [← image_restrictedCenters_eq_bidualStrongSubmodule hX hY hF hf_wstrict hf_coerc hf_lsc]
      at hz_cent
    exact ⟨z, hz_cent, rfl⟩
  have hcl_sub_range : closure (Set.range w) ⊆ Set.range ι_w := by
    intro φ hφ
    by_cases hmem_w : φ ∈ Set.range w
    · rcases hmem_w with ⟨n, rfl⟩
      exact ⟨toWeakSpace ℝ X (y n), rfl⟩
    · have hφ_Acc : φ ∈ Acc := by
        rw [Set.mem_iInter]
        intro N
        rw [mem_closure_iff_nhds]
        intro U hU
        have hfin_closed : IsClosed (w '' Set.Iio N) := ((Set.finite_Iio N).image w).isClosed
        have hnot_fin : φ ∉ w '' Set.Iio N := by
          rintro ⟨k, _, rfl⟩
          exact hmem_w ⟨k, rfl⟩
        obtain ⟨ψ, hψ_in, n, rfl⟩ := mem_closure_iff_nhds.mp hφ (U ∩ (w '' Set.Iio N)ᶜ)
          (Filter.inter_mem hU (hfin_closed.isOpen_compl.mem_nhds hnot_fin))
        have hn_ge : N ≤ n := by
          by_contra hlt
          push Not at hlt
          exact hψ_in.2 ⟨n, hlt, rfl⟩
        refine ⟨w n, hψ_in.1, ⟨n - N, ?_⟩⟩
        simp [Nat.sub_add_cancel hn_ge]
      rcases hAcc_sub_cent hφ_Acc with ⟨_, ⟨y₀, _, rfl⟩, rfl⟩
      exact ⟨toWeakSpace ℝ X y₀, rfl⟩
  have hpre_comp : IsCompact (ι_w ⁻¹' closure (Set.range w)) := by
    rw [(NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ X).isInducing.isCompact_iff,
      Set.image_preimage_eq_of_subset hcl_sub_range]
    exact hcl_comp
  have hpre_closed : IsClosed (ι_w ⁻¹' closure (Set.range w)) :=
    isClosed_closure.preimage (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ X).continuous
  have hsub_pre : toWeakSpace ℝ X '' Set.range y ⊆ ι_w ⁻¹' closure (Set.range w) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact subset_closure ⟨n, rfl⟩
  exact hpre_comp.of_isClosed_subset isClosed_closure
    (hpre_closed.closure_subset_iff.mpr hsub_pre)

/-- **Theorem 3.8** (`\label{T4}`, `main.tex` lines 564–580): Let `X` be a Banach space such that
`L_1(Σ, X)` is $L$-embedded, `{Σ_n}` an increasing sequence of sub-σ-algebras generating `Σ_∞`,
`F ∈ ℬ(L_1(Σ, X))`, and `f : ℓ_∞(F) → ℝ_{≥ 0}` continuous, strictly monotone, and coercive with
`r_f(·, F)` weak-$*$ lower semicontinuous on `L_1(Σ, X)**`. If `f_n ∈ L_1(Σ_n, X)` attains
`rad_{L_1(Σ_n, X)}^f(F)` for each `n`, then `(f_n)` is relatively weakly compact in `L_1(Σ, X)`
and every weak limit point of `(f_n)` belongs to `Cent_{L_1(Σ_∞, X)}^f(F)`. -/
theorem theorem_3_8 {Ω X : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hL1 : NormedSpace.IsLEmbedded ℝ (Lp X 1 μ))
    {m : ℕ → MeasurableSpace Ω} (hm_mono : Monotone m) (hm_le : ∀ n, m n ≤ m0)
    {F : Set (Lp X 1 μ)} (hF : F ∈ nonemptyClosedBoundedSubsets (Lp X 1 μ))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_cont : Continuous f) (hf_strict : IsStrictlyMonotoneRadiusFun f)
    (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ (Lp X 1 μ)) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp X 1 μ) '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ)))
    {fn : ℕ → Lp X 1 μ} (hfn_mem : ∀ n, fn n ∈ lpMeas X ℝ (m n) 1 μ)
    (hfn_min : ∀ n, radiusFun F f (fn n) =
      restrictedRadius (lpMeas X ℝ (m n) 1 μ : Set (Lp X 1 μ)) F f) :
    IsCompact (closure (toWeakSpace ℝ (Lp X 1 μ) '' Set.range fn)) ∧
      ∀ g : Lp X 1 μ,
        MapClusterPt (toWeakSpace ℝ (Lp X 1 μ) g) atTop
          (fun n ↦ toWeakSpace ℝ (Lp X 1 μ) (fn n)) →
        g ∈ restrictedCenters (lpMeas X ℝ (⨆ n, m n) 1 μ : Set (Lp X 1 μ)) F f := by
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  have hf_mono : IsMonotoneRadiusFun f := hf_strict.isMonotoneRadiusFun
  have hle_sup : (⨆ n, m n) ≤ m0 := iSup_le hm_le
  let Y_inf : Submodule ℝ (Lp X 1 μ) := lpMeas X ℝ (⨆ n, m n) 1 μ
  have hY_inf_LEmb : NormedSpace.IsLEmbedded ℝ Y_inf :=
    hL1.of_isIdempotentElem_norm_le_one
      (isIdempotentElem_condExpLp (E := X) (μ := μ) (m := ⨆ n, m n) (m0 := m0) hle_sup
        ENNReal.one_ne_top)
      (norm_condExpLp_le (E := X) (μ := μ) (m := ⨆ n, m n) (m0 := m0) hle_sup ENNReal.one_ne_top)
      (range_condExpLp (E := X) (μ := μ) (m := ⨆ n, m n) (m0 := m0) hle_sup ENNReal.one_ne_top)
  have hfn_in_inf : ∀ n, fn n ∈ Y_inf := fun n ↦ by
    obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (hfn_mem n)
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g₀, hg₀_sm.mono (le_iSup m n), hg₀_ae⟩
  have hbdd_inf := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Y_inf : Set (Lp X 1 μ)) hf_mono
  have hbdd_n (n : ℕ) := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
    (lpMeas X ℝ (m n) 1 μ : Set (Lp X 1 μ)) hf_mono
  set R_inf := restrictedRadius (Y_inf : Set (Lp X 1 μ)) F f
  have hfn_tendsto : Tendsto (fun n ↦ radiusFun F f (fn n)) atTop (𝓝 R_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne_inf : ((fun y ↦ radiusFun F f y) '' (Y_inf : Set (Lp X 1 μ))).Nonempty :=
      ⟨radiusFun F f 0, 0, Y_inf.zero_mem, rfl⟩
    obtain ⟨_, ⟨g, hg_inf, rfl⟩, hg_lt⟩ := exists_lt_of_csInf_lt
      hne_inf (lt_add_of_pos_right R_inf (half_pos hε))
    have hce_tendsto : Tendsto (fun n ↦ condExpLp (E := X) (μ := μ) (hm_le n) ENNReal.one_ne_top g)
        atTop (𝓝 g) :=
      tendsto_condExpLp_of_mem_lpMeas_iSup hm_mono hm_le ENNReal.one_ne_top hg_inf
    have hrad_ce : Tendsto (fun n ↦
        radiusFun F f (condExpLp (E := X) (μ := μ) (hm_le n) ENNReal.one_ne_top g))
        atTop (𝓝 (radiusFun F f g)) :=
      ((continuous_radiusFun hf_cont hF_bdd).tendsto g).comp hce_tendsto
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrad_ce (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlower : R_inf ≤ radiusFun F f (fn n) :=
      restrictedRadius_le_radiusFun hbdd_inf (hfn_in_inf n)
    have hupper : radiusFun F f (fn n) ≤
        radiusFun F f (condExpLp (E := X) (μ := μ) (hm_le n) ENNReal.one_ne_top g) := by
      rw [hfn_min n]
      exact restrictedRadius_le_radiusFun (hbdd_n n)
        (condExpLp_mem_lpMeas (hm_le n) ENNReal.one_ne_top g)
    have hce_bound : radiusFun F f (condExpLp (E := X) (μ := μ) (hm_le n) ENNReal.one_ne_top g) <
        radiusFun F f g + ε / 2 := by
      have h1 := hN n hn
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    rw [Real.dist_eq, abs_lt]
    refine ⟨by linarith, by linarith⟩
  refine ⟨lemma_3_7 hL1 Y_inf hY_inf_LEmb hF hf_strict hf_coerc hf_lsc hfn_in_inf
    hfn_tendsto, fun g hg ↦ ?_⟩
  have hg_mem_inf : g ∈ Y_inf := by
    have hY_closed : IsClosed (Y_inf : Set (Lp X 1 μ)) := hY_inf_LEmb.isClosed_submodule
    have hw_closed : IsClosed (toWeakSpace ℝ (Lp X 1 μ) '' (Y_inf : Set (Lp X 1 μ))) :=
      isClosed_weakSpace_of_isClosed_convex hY_closed Y_inf.convex
    have hsub : toWeakSpace ℝ (Lp X 1 μ) '' Set.range fn ⊆
        toWeakSpace ℝ (Lp X 1 μ) '' (Y_inf : Set (Lp X 1 μ)) := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨fn n, hfn_in_inf n, rfl⟩
    have hg_cl : toWeakSpace ℝ (Lp X 1 μ) g ∈
        closure (toWeakSpace ℝ (Lp X 1 μ) '' Set.range fn) := by
      rw [← Set.range_comp, mem_closure_iff_clusterPt]
      have hle_prin : Filter.map (toWeakSpace ℝ (Lp X 1 μ) ∘ fn) atTop ≤
          Filter.principal (Set.range (toWeakSpace ℝ (Lp X 1 μ) ∘ fn)) := by
        rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
        exact Filter.le_principal_iff.mpr (Filter.Eventually.of_forall fun n ↦ ⟨n, rfl⟩)
      exact ClusterPt.mono hg hle_prin
    rcases hw_closed.closure_subset_iff.mpr hsub hg_cl with ⟨y₀, hy₀, heq⟩
    exact (toWeakSpace ℝ (Lp X 1 μ)).injective heq ▸ hy₀
  let j := NormedSpace.inclusionInDoubleDual ℝ (Lp X 1 μ)
  let ι_w := NormedSpace.inclusionInDoubleDualWeak ℝ (Lp X 1 μ)
  have hjg_cl : MapClusterPt (StrongDual.toWeakDual (j g)) atTop
      (fun n ↦ StrongDual.toWeakDual (j (fn n))) := by
    have hcont : Continuous ι_w :=
      (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ (Lp X 1 μ)).continuous
    exact hg.map hcont.continuousAt tendsto_map
  have hfg_le : radiusFun F f g ≤ R_inf := by
    rw [← radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f g]
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (radiusFun (j '' F) (bidualLiftFun F f) (j g) - R_inf) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hopen : IsOpen {ψ : WeakDual ℝ (StrongDual ℝ (Lp X 1 μ)) |
        R_inf + ε < radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual ψ)} :=
      hf_lsc.isOpen_preimage (R_inf + ε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfn_tendsto ε hε
    have hfreq : ∃ᶠ n in atTop,
        R_inf + ε < radiusFun (j '' F) (bidualLiftFun F f)
          (WeakDual.toStrongDual (StrongDual.toWeakDual (j (fn n)))) :=
      hjg_cl.frequently (hopen.mem_nhds (by
        change R_inf + ε < radiusFun (j '' F) (bidualLiftFun F f) (j g)
        dsimp only [ε]
        linarith))
    obtain ⟨n, hlt, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop N₁)).exists
    have h1 := hN₁ n hn_ge
    rw [Real.dist_eq, abs_lt] at h1
    dsimp only [ε] at h1 hlt
    have h2 : radiusFun (j '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual (StrongDual.toWeakDual (j (fn n)))) = radiusFun F f (fn n) :=
      radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f (fn n)
    rw [h2] at hlt
    linarith
  exact ⟨hg_mem_inf, le_antisymm hfg_le (restrictedRadius_le_radiusFun hbdd_inf hg_mem_inf)⟩

private lemma counterexample_radiusFun_lsc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g₁ : E) (hg₁_norm : ‖g₁‖ = 1) :
    let F : Set E := {g₁, 0}
    let f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ := fun φ ↦
      if φ ⟨g₁, by simp [F]⟩ = 0 then φ ⟨0, by simp [F]⟩
      else 10 + φ ⟨g₁, by simp [F]⟩ + φ ⟨0, by simp [F]⟩
    LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ E) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ E '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ)) := by
  intro F f
  have hF_bdd : Bornology.IsBounded F := (Set.toFinite F).isBounded
  let p₁ : F := ⟨g₁, by simp [F]⟩
  let p₀ : F := ⟨0, by simp [F]⟩
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  let evalR : WeakDual ℝ (StrongDual ℝ E) → ℝ := fun φ ↦
    radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual φ)
  have heval_eq (φ : WeakDual ℝ (StrongDual ℝ E)) :
      evalR φ = if ‖WeakDual.toStrongDual φ - j g₁‖ = 0 then
        ‖WeakDual.toStrongDual φ‖
      else 10 + ‖WeakDual.toStrongDual φ - j g₁‖ + ‖WeakDual.toStrongDual φ‖ := by
    have hjF_bdd : Bornology.IsBounded (j '' F) := by
      change Bornology.IsBounded (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := E)) '' F)
      exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).lipschitzWith.isBounded_image hF_bdd
    dsimp only [evalR]
    rw [radiusFun_def, bidualLiftFun_def]
    change linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F f
      (distProfile (WeakDual.toStrongDual φ) (NormedSpace.inclusionInDoubleDualLi ℝ '' F)) = _
    rw [linIsomLiftFun_apply]
    dsimp only [f]
    change (if distProfile (WeakDual.toStrongDual φ) (j '' F)
        ⟨j p₁.1, ⟨p₁.1, p₁.2, rfl⟩⟩ = 0
      then distProfile (WeakDual.toStrongDual φ) (j '' F)
        ⟨j p₀.1, ⟨p₀.1, p₀.2, rfl⟩⟩
      else 10 + distProfile (WeakDual.toStrongDual φ) (j '' F) ⟨j p₁.1, ⟨p₁.1, p₁.2, rfl⟩⟩ +
        distProfile (WeakDual.toStrongDual φ) (j '' F) ⟨j p₀.1, ⟨p₀.1, p₀.2, rfl⟩⟩) = _
    rw [distProfile_apply hjF_bdd, distProfile_apply hjF_bdd]
    dsimp only [p₁, p₀]
    have hj0 : j 0 = 0 := map_zero j
    simp only [hj0, sub_zero]
  have heval_eq' : (fun φ : WeakDual ℝ (StrongDual ℝ E) ↦ evalR φ) =
      fun φ : WeakDual ℝ (StrongDual ℝ E) ↦
        if ‖WeakDual.toStrongDual φ - j g₁‖ = 0 then
          ‖WeakDual.toStrongDual φ‖
        else 10 + ‖WeakDual.toStrongDual φ - j g₁‖ + ‖WeakDual.toStrongDual φ‖ :=
    funext heval_eq
  have htri (φ : WeakDual ℝ (StrongDual ℝ E)) :
      1 ≤ ‖WeakDual.toStrongDual φ - j g₁‖ + ‖WeakDual.toStrongDual φ‖ := by
    have h1 : ‖j g₁‖ = 1 :=
      ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map g₁).trans hg₁_norm
    have h2 : ‖j g₁‖ ≤ ‖WeakDual.toStrongDual φ - j g₁‖ + ‖WeakDual.toStrongDual φ‖ := by
      have hadd := norm_add_le (j g₁ - WeakDual.toStrongDual φ) (WeakDual.toStrongDual φ)
      rwa [sub_add_cancel, norm_sub_rev] at hadd
    linarith
  by_cases hc1 : c < 1
  · have hemp : ((fun φ : WeakDual ℝ (StrongDual ℝ E) ↦ evalR φ) ⁻¹' Set.Iic c) = ∅ := by
      rw [heval_eq']
      ext φ
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      split_ifs with h0
      · have hφ_eq : WeakDual.toStrongDual φ = j g₁ := sub_eq_zero.mp (norm_eq_zero.mp h0)
        have hnorm1 : ‖WeakDual.toStrongDual φ‖ = 1 := by
          rw [hφ_eq]
          exact ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map g₁).trans hg₁_norm
        linarith
      · linarith [htri φ]
    rw [hemp]
    exact isClosed_empty
  · push Not at hc1
    by_cases hc11 : c < 11
    · have hsing : ((fun φ : WeakDual ℝ (StrongDual ℝ E) ↦ evalR φ) ⁻¹' Set.Iic c) =
          {StrongDual.toWeakDual (j g₁)} := by
        rw [heval_eq']
        ext φ
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun hφ ↦ ?_⟩
        · split_ifs at h with h0
          · exact WeakDual.toStrongDual.injective (sub_eq_zero.mp (norm_eq_zero.mp h0))
          · linarith [htri φ]
        · rw [hφ]
          have hnorm1 : ‖WeakDual.toStrongDual (StrongDual.toWeakDual (j g₁))‖ = 1 :=
            ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map g₁).trans hg₁_norm
          have hzero : ‖WeakDual.toStrongDual (StrongDual.toWeakDual (j g₁)) - j g₁‖ = 0 := by
            rw [StrongDual.toStrongDual_toWeakDual, sub_self, norm_zero]
          rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hzero hne), hnorm1]
          exact hc1
      rw [hsing]
      exact isClosed_singleton
    · push Not at hc11
      have hball : ((fun φ : WeakDual ℝ (StrongDual ℝ E) ↦ evalR φ) ⁻¹' Set.Iic c) =
          ((fun φ : WeakDual ℝ (StrongDual ℝ E) ↦
            ‖WeakDual.toStrongDual φ - j g₁‖ + ‖WeakDual.toStrongDual φ‖) ⁻¹'
            Set.Iic (c - 10)) := by
        rw [heval_eq']
        ext φ
        simp only [Set.mem_preimage, Set.mem_Iic]
        split_ifs with h0
        · have hφ_eq : WeakDual.toStrongDual φ = j g₁ := sub_eq_zero.mp (norm_eq_zero.mp h0)
          have hnorm1 : ‖WeakDual.toStrongDual φ‖ = 1 := by
            rw [hφ_eq]
            exact ((NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map g₁).trans hg₁_norm
          rw [h0, zero_add, hnorm1]
          constructor <;> intro <;> linarith
        · constructor <;> intro <;> linarith
      rw [hball]
      have hnorm0 : LowerSemicontinuous
          (fun φ : WeakDual ℝ (StrongDual ℝ E) ↦ ‖WeakDual.toStrongDual φ‖) := by
        simpa only [sub_zero] using
          lowerSemicontinuous_weakDual_norm_sub (E := StrongDual ℝ E) 0
      exact ((lowerSemicontinuous_weakDual_norm_sub (j g₁)).add hnorm0).isClosed_preimage (c - 10)

/-- **Erratum counterexample for Theorem 3.8 (`\label{T4}`) without continuity of `f`**: on
`Ω = ℕ` with the geometric probability measure `μ = ∑' k, (1/2)^(k+1) • dirac k`, `X = ℝ`, and the
tail-atom filtration `m n = comap (fun k ↦ min k n) ⊤` generating `⨆ n, m n = ⊤`, there exist a
two-point set `F = {g₁, 0} ∈ ℬ(L_1(μ, ℝ))`, a strictly monotone coercive radius functional
`f : ℓ_∞(F) → ℝ_{≥ 0}` whose extension `r_f(·, F)` is weak-$*$ lower semicontinuous on
`L_1(μ, ℝ)**`, and minimizers `f_n = 0 ∈ L_1(m n, ℝ)` attaining `rad_{L_1(m n, ℝ)}^f(F)` for all
`n`, such that `(f_n)` converges weakly to `0` yet `0 ∉ Cent_{L_1(⨆ n, m n, ℝ)}^f(F)`. -/
theorem theorem_3_8_counterexample_without_continuous :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (m : ℕ → MeasurableSpace ℕ)
      (F : Set (Lp ℝ 1 μ)) (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (fn : ℕ → Lp ℝ 1 μ) (g : Lp ℝ 1 μ),
      NormedSpace.IsLEmbedded ℝ (Lp ℝ 1 μ) ∧
      Monotone m ∧
      (∀ n, m n ≤ (inferInstance : MeasurableSpace ℕ)) ∧
      F ∈ nonemptyClosedBoundedSubsets (Lp ℝ 1 μ) ∧
      IsNonnegRadiusFun f ∧
      IsStrictlyMonotoneRadiusFun f ∧
      IsCoerciveRadiusFun f ∧
      LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) ↦
        radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) '' F) (bidualLiftFun F f)
          (WeakDual.toStrongDual φ)) ∧
      (∀ n, fn n ∈ lpMeas ℝ ℝ (m n) 1 μ) ∧
      (∀ n, radiusFun F f (fn n) =
        restrictedRadius (lpMeas ℝ ℝ (m n) 1 μ : Set (Lp ℝ 1 μ)) F f) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (fn n)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) g)) ∧
      g ∉ restrictedCenters (lpMeas ℝ ℝ (⨆ n, m n) 1 μ : Set (Lp ℝ 1 μ)) F f := by
  let w : ℕ → ℝ≥0∞ := fun k ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)
  let μ : Measure ℕ := Measure.sum fun k ↦ w k • Measure.dirac k
  have hw_sum : ∑' k : ℕ, w k = 1 := by
    simp only [w, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [ENNReal.sub_half ENNReal.one_ne_top, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, hw_sum]⟩
  let m : ℕ → MeasurableSpace ℕ := fun n ↦
    MeasurableSpace.comap (fun k : ℕ ↦ min k n) (inferInstance : MeasurableSpace ℕ)
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun n ↦ by
    have hcomp : (fun k : ℕ ↦ min k n) = (fun j : ℕ ↦ min j n) ∘ (fun k : ℕ ↦ min k (n + 1)) := by
      ext k
      simp only [Function.comp_apply]
      omega
    dsimp only [m]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  have hm_le : ∀ n, m n ≤ (inferInstance : MeasurableSpace ℕ) := fun _ ↦ le_top
  have hm_sup : (⨆ n, m n) = (inferInstance : MeasurableSpace ℕ) := by
    refine le_antisymm le_top fun s _ ↦ ?_
    rw [show s = ⋃ k ∈ s, ({k} : Set ℕ) by ext; simp]
    refine MeasurableSet.biUnion (Set.countable_univ.mono (Set.subset_univ s)) fun k _ ↦
      le_iSup m (k + 1) {k} ⟨{k}, measurableSet_singleton k, ?_⟩
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  let g₁_raw : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 else -1
  have hg₁_int : Integrable g₁_raw μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun k ↦ by dsimp only [g₁_raw]; split_ifs <;> norm_num)
  let g₁ : Lp ℝ 1 μ := (memLp_one_iff_integrable.mpr hg₁_int).toLp g₁_raw
  have hg₁_norm : ‖g₁‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
    have h1 : ∀ k : ℕ, ‖g₁_raw k‖ₑ = 1 := fun k ↦ by
      dsimp only [g₁_raw]
      split_ifs <;> simp
    simp_rw [h1]
    simp [measure_univ]
  let F : Set (Lp ℝ 1 μ) := {g₁, 0}
  have hF_bdd : Bornology.IsBounded F := (Set.toFinite F).isBounded
  have hF_mem : F ∈ nonemptyClosedBoundedSubsets (Lp ℝ 1 μ) :=
    mem_nonemptyClosedBoundedSubsets_iff.mpr
      ⟨⟨g₁, by simp [F]⟩, (Set.toFinite F).isClosed, hF_bdd⟩
  let p₁ : F := ⟨g₁, by simp [F]⟩
  let p₀ : F := ⟨0, by simp [F]⟩
  let f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ := fun φ ↦
    if φ p₁ = 0 then φ p₀ else 10 + φ p₁ + φ p₀
  have hf_strict : IsStrictlyMonotoneRadiusFun f := by
    intro φ₁ φ₂ h0 hle hne
    have hdiff : φ₁ p₁ ≠ φ₂ p₁ ∨ φ₁ p₀ ≠ φ₂ p₀ := by
      by_contra hall
      push Not at hall
      apply hne
      ext t
      rcases t with ⟨x, hx⟩
      simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hall.1
      · exact hall.2
    dsimp only [f]
    split_ifs with h1 h2 h2
    · rcases hdiff with h | h
      · exact absurd (h1.trans h2.symm) h
      · exact lt_of_le_of_ne (hle p₀) h
    · have hp₁_pos : 0 < φ₂ p₁ := lt_of_le_of_ne ((h0 p₁).trans (hle p₁)) (Ne.symm h2)
      linarith [hle p₀, h0 p₀]
    · exact absurd (le_antisymm (h2 ▸ hle p₁) (h0 p₁)) h1
    · rcases hdiff with h | h
      · have : φ₁ p₁ < φ₂ p₁ := lt_of_le_of_ne (hle p₁) h
        linarith [hle p₀]
      · have : φ₁ p₀ < φ₂ p₀ := lt_of_le_of_ne (hle p₀) h
        linarith [hle p₁]
  have hf_coerc : IsCoerciveRadiusFun f := by
    intro R
    refine ⟨max R 0, fun φ h0 hnorm ↦ ?_⟩
    have hsum_ge : ‖φ‖ ≤ φ p₁ + φ p₀ := by
      refine lp.norm_le_of_forall_le (add_nonneg (h0 p₁) (h0 p₀)) fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]
      rcases t with ⟨x, hx⟩
      simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · linarith [h0 p₀]
      · linarith [h0 p₁]
    have hf_ge : φ p₁ + φ p₀ ≤ f φ := by
      dsimp only [f]
      split_ifs <;> linarith
    exact (le_max_left R 0).trans (hnorm.trans (hsum_ge.trans hf_ge))
  have hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 μ) '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ)) :=
    counterexample_radiusFun_lsc g₁ hg₁_norm
  have hrad0 : radiusFun F f 0 = 11 := by
    rw [radiusFun_def]
    dsimp only [f]
    rw [distProfile_apply hF_bdd, distProfile_apply hF_bdd]
    dsimp only [p₁, p₀]
    rw [zero_sub, norm_neg, sub_self, norm_zero, hg₁_norm,
      ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    norm_num
  have hrad_g₁ : radiusFun F f g₁ = 1 := by
    rw [radiusFun_def]
    dsimp only [f]
    rw [distProfile_apply hF_bdd, distProfile_apply hF_bdd]
    dsimp only [p₁, p₀]
    rw [sub_self, norm_zero, sub_zero, hg₁_norm, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hmin_n : ∀ n : ℕ,
      radiusFun F f 0 = restrictedRadius (lpMeas ℝ ℝ (m n) 1 μ : Set (Lp ℝ 1 μ)) F f := by
    intro n
    have hbdd_n := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
      (lpMeas ℝ ℝ (m n) 1 μ : Set (Lp ℝ 1 μ)) hf_strict.isMonotoneRadiusFun
    refine le_antisymm ?_ (restrictedRadius_le_radiusFun hbdd_n (lpMeas ℝ ℝ (m n) 1 μ).zero_mem)
    refine le_restrictedRadius ⟨0, (lpMeas ℝ ℝ (m n) 1 μ).zero_mem⟩ fun h hh ↦ ?_
    have hh_ne : h ≠ g₁ := by
      rintro rfl
      obtain ⟨h₀, hh₀_sm, hh₀_ae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hh
      have hh₀_tail : h₀ (2 * n) = h₀ (2 * n + 1) := by
        rcases hh₀_sm.measurable (measurableSet_singleton (h₀ (2 * n))) with ⟨A, _, hA⟩
        have hnA : n ∈ A := by
          have : 2 * n ∈ (fun k : ℕ ↦ min k n) ⁻¹' A := by rw [hA]; rfl
          simpa only [Set.mem_preimage, Nat.min_eq_right (by omega : n ≤ 2 * n)] using this
        have hk_mem : 2 * n + 1 ∈ (fun k : ℕ ↦ min k n) ⁻¹' A := by
          simp only [Set.mem_preimage, Nat.min_eq_right (by omega : n ≤ 2 * n + 1), hnA]
        rw [hA] at hk_mem
        exact hk_mem.symm
      have hae_eq : h₀ =ᵐ[μ] g₁_raw := hh₀_ae.symm.trans (MemLp.coeFn_toLp _)
      have h_single_pos (k : ℕ) : μ {k} ≠ 0 := by
        intro hzero
        have hdirac_k : (w k • Measure.dirac k) {k} = w k := by
          rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton k),
            smul_eq_mul, mul_one]
        have hle : w k ≤ μ {k} := by
          rw [Measure.sum_apply _ (measurableSet_singleton k), ← hdirac_k]
          exact CompleteLattice.summable.le_tsum k fun i _ ↦
            (zero_le : 0 ≤ (w i • Measure.dirac i) {k})
        exact pow_ne_zero (k + 1) (by simp) (le_antisymm (hzero ▸ hle) zero_le)
      have h_at (k : ℕ) : h₀ k = g₁_raw k := by
        by_contra hne_k
        exact h_single_pos k
          (measure_mono_null (Set.singleton_subset_iff.mpr hne_k) (ae_iff.mp hae_eq))
      have h1 := h_at (2 * n)
      have h2 := h_at (2 * n + 1)
      dsimp only [g₁_raw] at h1 h2
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_add_mod_self_left, Nat.one_mod,
        one_ne_zero] at h1 h2
      linarith
    have hdist_ne : ‖h - g₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hh_ne)
    rw [hrad0, radiusFun_def]
    dsimp only [f]
    rw [distProfile_apply hF_bdd, distProfile_apply hF_bdd]
    dsimp only [p₁, p₀]
    rw [sub_zero, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hdist_ne)]
    have htri_h : 1 ≤ ‖h - g₁‖ + ‖h‖ := by
      have h1 : ‖g₁‖ ≤ ‖h - g₁‖ + ‖h‖ := by
        have hadd := norm_add_le (g₁ - h) h
        rwa [sub_add_cancel, norm_sub_rev] at hadd
      linarith
    linarith
  have hf_nonneg : IsNonnegRadiusFun f := fun φ h0 ↦ by
    dsimp only [f]
    split_ifs <;> linarith [h0 p₁, h0 p₀]
  refine ⟨μ, hprob, m, F, f, fun _ ↦ 0, 0, MeasureTheory.Lp.isLEmbedded_one_real μ,
    hm_mono, hm_le, hF_mem, hf_nonneg, hf_strict, hf_coerc, hf_lsc,
    fun n ↦ (lpMeas ℝ ℝ (m n) 1 μ).zero_mem, hmin_n,
    tendsto_const_nhds, fun h0_cent ↦ ?_⟩
  have hg₁_mem : g₁ ∈ lpMeas ℝ ℝ (⨆ n, m n) 1 μ := by
    rw [hm_sup]
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨g₁_raw, Measurable.of_discrete.stronglyMeasurable, MemLp.coeFn_toLp _⟩
  have hbdd_inf := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
    (lpMeas ℝ ℝ (⨆ n, m n) 1 μ : Set (Lp ℝ 1 μ)) hf_strict.isMonotoneRadiusFun
  have hle1 : restrictedRadius (lpMeas ℝ ℝ (⨆ n, m n) 1 μ : Set (Lp ℝ 1 μ)) F f ≤ 1 :=
    (restrictedRadius_le_radiusFun hbdd_inf hg₁_mem).trans_eq hrad_g₁
  linarith [h0_cent.2]

end MartingaleCenters

end Papers.arxiv_2311_15818
