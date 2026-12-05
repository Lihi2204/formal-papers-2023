module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradipta Bandyopadhyay, Deepak Gothwal,
   "The generalised (uniform) Mazur Intersection Property", arXiv:2301.01974,
   https://arxiv.org/abs/2301.01974v1, DOI: https://doi.org/10.1016/j.jmaa.2023.127001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2301_01974.CompatibleClasses

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2301_01974.SummaryDiagrams
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Gâteaux-Smooth Renorming of $\ell^1(\mathbb{N})$ and $\mathrm{MIP} \not\Leftarrow
\text{Strong }\mathcal{W}\text{-MIP}$

This module formalizes the third example in Section 5 of Bandyopadhyay and Gothwal under standard
Lean axioms, constructing Clarkson's Gâteaux-smooth (hence $\mathcal{W}$-smooth) equivalent
renorming `SmoothLpOne` of $\ell^1(\mathbb{N})$, proving that it enjoys the strong
$\mathcal{W}$-MIP, and establishing that no space continuously linearly equivalent to
$\ell^1(\mathbb{N})$ has the MIP
(`exists_banach_hasStrongCMIP_weakCompact_and_not_hasCMIP_bounded`).

## Main declarations

- `isAsplundSpace_of_separableSpace_of_hasCMIP_boundedSubsets`,
  `isAsplundSpace_iff_of_continuousLinearEquiv`,
  `not_hasCMIP_boundedSubsets_of_continuousLinearEquiv_lp_one`,
  `not_hasCMIP_boundedSubsets_lp_one`.
- `weakCompactSubsets_eq_compactSubsets_of_continuousLinearEquiv_lp_one`,
  `weakCompactSubsets_lp_one`,
  `isCSmoothNorm_weakCompactSubsets_iff_gateauxDifferentiableAt_of_continuousLinearEquiv_lp_one`,
  `isCSmoothNorm_weakCompactSubsets_lp_one_iff_gateauxDifferentiableAt`.
- `hasGateauxDerivAt_norm_of_subsingleton_unitDualSet`.
- `dualQuad`, `smoothDualBall`, `SmoothLpOne`, `smoothNorm`, `smoothLpOneEquiv`,
  `norm_le_one_iff_comp_smoothLpOneEquiv_symm_mem_smoothDualBall`,
  `subsingleton_unitDualSet_smoothLpOne`.
- `gateauxDifferentiableAt_norm_smoothLpOne`,
  `isCSmoothNorm_weakCompactSubsets_smoothLpOne`,
  `hasStrongCMIP_weakCompactSubsets_smoothLpOne`,
  `hasCMIP_weakCompactSubsets_smoothLpOne`,
  `not_hasCMIP_boundedSubsets_smoothLpOne`,
  `exists_banach_hasStrongCMIP_weakCompact_and_not_hasCMIP_bounded`,
  `exists_banach_isCSmoothNorm_weakCompact_and_not_hasCMIP_bounded`.

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`): Section 5, lines 610–623.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_2301_01974

private abbrev LpOne : Type := lp (fun _ : ℕ ↦ ℝ) 1
private noncomputable abbrev stdSingle (n : ℕ) : LpOne := lp.single 1 n (1 : ℝ)

private lemma abs_apply_le_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (x : E) : |f x| ≤ ‖f‖ * ‖x‖ :=
  (Real.norm_eq_abs _).symm.le.trans (f.le_opNorm x)

/-! ### Separable MIP Implies Asplund and Non-MIP-Renormability of $\ell^1(\mathbb{N})$ -/

/-- Every separable real normed space with the Mazur intersection property is Asplund. -/
theorem isAsplundSpace_of_separableSpace_of_hasCMIP_boundedSubsets {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]
    (hMIP : HasCMIP X (boundedSubsets X)) : VariationalAnalysis.IsAsplundSpace X := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have : Subsingleton (StrongDual ℝ X) := ⟨fun f g ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact VariationalAnalysis.isAsplundSpace_of_separableSpace_strongDual
  · let S : Set X := Metric.sphere (0 : X) 1
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
    let A : Set X := Subtype.val '' D
    have hA_sub : A ⊆ S := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hS_cl : S ⊆ closure A := fun x hx ↦
      image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hD_dense ⟨x, hx⟩, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_isSupportMapping (X := X)
    have hφ_dense := (hasStrongCMIP_iff_forall_supportMapping_dense
      isCompatibleClass_boundedSubsets).mp (hasStrongCMIP_boundedSubsets_iff_hasCMIP.mpr hMIP)
      hA_sub hS_cl hφ
    rw [compatTopology_boundedSubsets] at hφ_dense
    let Q : Set (StrongDual ℝ X) :=
      insert 0 ((fun p : ℚ × StrongDual ℝ X ↦ (p.1 : ℝ) • p.2) '' (Set.univ ×ˢ (φ '' A)))
    have hQ_cnt : Q.Countable := Set.Countable.insert 0
      ((Set.countable_univ.prod ((hD_cnt.image Subtype.val).image φ)).image _)
    have hQ_dense : Dense Q := Metric.dense_iff.mpr fun f ε hε ↦ by
      rcases eq_or_ne f 0 with rfl | hf0
      · exact ⟨0, by simp [hε], Set.mem_insert 0 _⟩
      · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        let u : StrongDual ℝ X := ‖f‖⁻¹ • f
        have hu_sph : u ∈ Metric.sphere (0 : StrongDual ℝ X) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfn),
            inv_mul_cancel₀ hfn.ne']
        obtain ⟨g, hgA, hug⟩ :=
          Metric.mem_closure_iff.mp (hφ_dense hu_sph) (ε / (2 * ‖f‖)) (by positivity)
        have hgn : ‖g‖ = 1 := by
          rcases hgA with ⟨a, haA, rfl⟩
          exact mem_sphere_zero_iff_norm.mp (mem_unitDualSet_iff.mp (hφ (hA_sub haA))).1
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (sub_lt_self ‖f‖ (half_pos hε))
        refine ⟨(q : ℝ) • g, ?_, Set.mem_insert_of_mem 0 ⟨(q, g), ⟨trivial, hgA⟩, rfl⟩⟩
        have hsplit : f - (q : ℝ) • g = ‖f‖ • (u - g) + (‖f‖ - (q : ℝ)) • g := by
          dsimp [u]; rw [smul_sub, smul_inv_smul₀ hfn.ne', sub_smul]; abel
        have hug_norm : ‖u - g‖ < ε / (2 * ‖f‖) := by rwa [dist_eq_norm] at hug
        have h1 : ‖‖f‖ • (u - g)‖ < ε / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hfn]
          exact (mul_lt_mul_of_pos_left hug_norm hfn).trans_eq (by field_simp [hfn.ne'])
        have h2 : ‖(‖f‖ - (q : ℝ)) • g‖ < ε / 2 := by
          rw [norm_smul, Real.norm_eq_abs, hgn, mul_one]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, hsplit]
        exact (norm_add_le _ _).trans_lt (by linarith)
    have : TopologicalSpace.SeparableSpace (StrongDual ℝ X) := ⟨⟨Q, hQ_cnt, hQ_dense⟩⟩
    exact VariationalAnalysis.isAsplundSpace_of_separableSpace_strongDual

/-- Being an Asplund space pulls back along any continuous linear equivalence. -/
theorem isAsplundSpace_of_continuousLinearEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Y ≃L[ℝ] X) (hX : VariationalAnalysis.IsAsplundSpace X) :
    VariationalAnalysis.IsAsplundSpace Y := by
  rw [VariationalAnalysis.isAsplundSpace_iff] at hX ⊢
  intro V hV_sep
  let W : Submodule ℝ X := V.map e.toLinearMap
  have hmem : ∀ w : W, e.symm w.1 ∈ V := fun w ↦ by
    rcases w.2 with ⟨v, hv, hvw⟩; simpa [← hvw] using hv
  let eV : V ≃L[ℝ] W :=
    { toFun := fun v ↦ ⟨e v.1, v.1, v.2, rfl⟩, invFun := fun w ↦ ⟨e.symm w.1, hmem w⟩
      map_add' := fun u v ↦ Subtype.ext (map_add e u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul e c v.1)
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem }
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ W) :=
    hX W (eV.surjective.denseRange.separableSpace eV.continuous)
  let pre : StrongDual ℝ W → StrongDual ℝ V := fun f ↦ f.comp eV.toContinuousLinearMap
  have hpre_surj : Function.Surjective pre := fun g ↦
    ⟨g.comp eV.symm.toContinuousLinearMap, ContinuousLinearMap.ext fun v ↦ by simp [pre]⟩
  have hpre_cont : Continuous pre :=
    (LipschitzWith.of_dist_le_mul (K := ⟨‖eV.toContinuousLinearMap‖, norm_nonneg _⟩) fun f₁ f₂ ↦ by
      change dist (pre f₁) (pre f₂) ≤ ‖eV.toContinuousLinearMap‖ * dist f₁ f₂
      rw [dist_eq_norm, dist_eq_norm, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le (f₁ - f₂) eV.toContinuousLinearMap).continuous
  exact hpre_surj.denseRange.separableSpace hpre_cont

/-- Being an Asplund space is invariant under continuous linear equivalence. -/
theorem isAsplundSpace_iff_of_continuousLinearEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Y ≃L[ℝ] X) :
    VariationalAnalysis.IsAsplundSpace Y ↔ VariationalAnalysis.IsAsplundSpace X :=
  ⟨isAsplundSpace_of_continuousLinearEquiv e.symm, isAsplundSpace_of_continuousLinearEquiv e⟩

/-- No real normed space continuously linearly equivalent to $\ell^1(\mathbb{N})$ is Asplund. -/
theorem not_isAsplundSpace_of_continuousLinearEquiv_lp_one {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : Y ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    ¬ VariationalAnalysis.IsAsplundSpace Y :=
  fun hY ↦ VariationalAnalysis.not_isAsplundSpace_l1
    ((isAsplundSpace_iff_of_continuousLinearEquiv e).mp hY)

/-- Non-MIP-renormability of $\ell^1(\mathbb{N})$: no space continuously linearly equivalent to
$\ell^1(\mathbb{N})$ has the Mazur intersection property. -/
theorem not_hasCMIP_boundedSubsets_of_continuousLinearEquiv_lp_one {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : Y ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    ¬ HasCMIP Y (boundedSubsets Y) := by
  have : TopologicalSpace.SeparableSpace LpOne := lp.separableSpace (by simp)
  have : TopologicalSpace.SeparableSpace Y :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  exact fun hMIP ↦ not_isAsplundSpace_of_continuousLinearEquiv_lp_one e
    (isAsplundSpace_of_separableSpace_of_hasCMIP_boundedSubsets hMIP)

/-- The Banach space $\ell^1(\mathbb{N})$ does not have the Mazur intersection property. -/
theorem not_hasCMIP_boundedSubsets_lp_one :
    ¬ HasCMIP (lp (fun _ : ℕ ↦ ℝ) 1) (boundedSubsets (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  not_hasCMIP_boundedSubsets_of_continuousLinearEquiv_lp_one (ContinuousLinearEquiv.refl ℝ _)

/-! ### Schur Coincidence $\mathcal{W} = \mathcal{K}$ and Gâteaux $= \mathcal{W}$-Smoothness -/

/-- On any real normed space continuously linearly equivalent to $\ell^1(\mathbb{N})$,
$\mathcal{W}$ coincides with $\mathcal{K}$ by Eberlein--Šmulian and Schur's theorem. -/
theorem weakCompactSubsets_eq_compactSubsets_of_continuousLinearEquiv_lp_one {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : Y ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    weakCompactSubsets Y = compactSubsets Y := by
  refine Subset.antisymm (fun A ⟨W, hW_wcpt, hAW⟩ ↦ ?_) compactSubsets_subset_weakCompactSubsets
  have himg : toWeakSpace ℝ LpOne '' (e '' W) =
      WeakSpace.map e.toContinuousLinearMap '' (toWeakSpace ℝ Y '' W) := by
    ext z; exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℝ Y y, ⟨y, hy, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨e y, ⟨y, hy, rfl⟩, rfl⟩⟩
  have hLW_wseq : IsSeqCompact (toWeakSpace ℝ LpOne '' (e '' W)) :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp
      (himg ▸ hW_wcpt.image (WeakSpace.map e.toContinuousLinearMap).continuous)
  have hLW_seq : IsSeqCompact (e '' W) := fun u hu ↦ by
    obtain ⟨_, ⟨w, hw, rfl⟩, φ, hφ_mono, hφ_tend⟩ := hLW_wseq fun n ↦ ⟨u n, hu n, rfl⟩
    exact ⟨w, hw, φ, hφ_mono, lp.tendsto_toWeakSpace_iff_one.mp hφ_tend⟩
  have hW_eq : W = e.symm '' (e '' W) := by ext y; simp
  exact ⟨W, hW_eq ▸ hLW_seq.isCompact.image e.symm.continuous, hAW⟩

/-- On $\ell^1(\mathbb{N})$, relatively weakly compact and relatively norm-compact sets coincide. -/
theorem weakCompactSubsets_lp_one :
    weakCompactSubsets (lp (fun _ : ℕ ↦ ℝ) 1) = compactSubsets (lp (fun _ : ℕ ↦ ℝ) 1) :=
  weakCompactSubsets_eq_compactSubsets_of_continuousLinearEquiv_lp_one
    (ContinuousLinearEquiv.refl ℝ _)

/-- On any real normed space continuously linearly equivalent to $\ell^1(\mathbb{N})$,
$\mathcal{W}$-smoothness coincides with pointwise Gâteaux differentiability on $S(Y)$ (Giles and
Sciffer). -/
theorem isCSmoothNorm_weakCompactSubsets_iff_gateauxDifferentiableAt_of_continuousLinearEquiv_lp_one
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : Y ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    IsCSmoothNorm Y (weakCompactSubsets Y) ↔
      ∀ y ∈ Metric.sphere (0 : Y) 1, GateauxDifferentiableAt ℝ (fun z : Y ↦ ‖z‖) y := by
  rw [weakCompactSubsets_eq_compactSubsets_of_continuousLinearEquiv_lp_one e,
    isCSmoothNorm_compactSubsets_iff_gateauxDifferentiableAt]

/-- On $\ell^1(\mathbb{N})$, $\mathcal{W}$-smoothness coincides with pointwise Gâteaux
differentiability on the unit sphere. -/
theorem isCSmoothNorm_weakCompactSubsets_lp_one_iff_gateauxDifferentiableAt :
    IsCSmoothNorm (lp (fun _ : ℕ ↦ ℝ) 1) (weakCompactSubsets (lp (fun _ : ℕ ↦ ℝ) 1)) ↔
      ∀ y ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
        GateauxDifferentiableAt ℝ (fun z : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ‖z‖) y :=
  isCSmoothNorm_weakCompactSubsets_iff_gateauxDifferentiableAt_of_continuousLinearEquiv_lp_one
    (ContinuousLinearEquiv.refl ℝ _)

/-! ### Šmulian's Criterion: Unique Support Functional Implies Gâteaux Differentiability -/

/-- **Šmulian's Gâteaux differentiability criterion**: if $x \in S(Y)$ admits at most one unit
support functional (with $g_0 \in D(x)$), then $g_0$ is the Gâteaux derivative of the norm at
$x$. -/
theorem hasGateauxDerivAt_norm_of_subsingleton_unitDualSet {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y} (hx : x ∈ Metric.sphere (0 : Y) 1)
    {g₀ : StrongDual ℝ Y} (hg₀ : g₀ ∈ unitDualSet x) (huniq : (unitDualSet x).Subsingleton) :
    HasGateauxDerivAt (fun z : Y ↦ ‖z‖) g₀ x := by
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨hg₀_le, hg₀_x⟩ := (mem_unitDualSet_iff_norm_le hx).mp hg₀
  rw [hasGateauxDerivAt_iff]
  intro v
  change HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖) (g₀ v) 0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  choose h hh_norm hh_apply using fun t : ℝ ↦ exists_dual_vector'' ℝ (x + t • v)
  have hh_eq : ∀ t : ℝ, h t x + t * h t v = ‖x + t • v‖ := fun t ↦ by
    simpa [map_add, map_smul, smul_eq_mul] using hh_apply t
  have hprod_tend : Tendsto (fun t : ℝ ↦ t * h t v) (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (g := fun t : ℝ ↦ |t| * ‖v‖) (fun _ ↦ norm_nonneg _)
        (fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left ((abs_apply_le_mul_norm (h t) v).trans
            ((mul_le_mul_of_nonneg_right (hh_norm t) (norm_nonneg v)).trans_eq (one_mul _)))
            (abs_nonneg t))
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const ‖v‖)
  have hhx_tend : Tendsto (fun t : ℝ ↦ h t x) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hnt : Tendsto (fun t : ℝ ↦ ‖x + t • v‖) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa [hnx] using ((by fun_prop : Continuous fun t : ℝ ↦ ‖x + t • v‖)).tendsto 0
    have heq : (fun t : ℝ ↦ h t x) = fun t ↦ ‖x + t • v‖ - t * h t v :=
      funext fun t ↦ by linarith [hh_eq t]
    rw [heq, ← sub_zero (1 : ℝ)]; exact hnt.sub hprod_tend
  let w : ℝ → WeakDual ℝ Y := fun t ↦ StrongDual.toWeakDual (h t)
  have hw_tend : Tendsto w (𝓝 (0 : ℝ)) (𝓝 (StrongDual.toWeakDual g₀)) :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ Y) 1).le_nhds_of_unique_clusterPt
      (Filter.mem_map.mpr (Filter.Eventually.of_forall fun t ↦
        mem_closedBall_zero_iff.mpr (hh_norm t))) fun φ hφB hφ_cl ↦ by
      have : Filter.NeBot (𝓝 φ ⊓ Filter.map w (𝓝 (0 : ℝ))) := hφ_cl
      have h1 : Tendsto (fun ψ : WeakDual ℝ Y ↦ ψ x)
          (𝓝 φ ⊓ Filter.map w (𝓝 (0 : ℝ))) (𝓝 (φ x)) :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ Y) x).tendsto φ).mono_left inf_le_left
      have h2 : Tendsto (fun ψ : WeakDual ℝ Y ↦ ψ x)
          (𝓝 φ ⊓ Filter.map w (𝓝 (0 : ℝ))) (𝓝 1) :=
        (Filter.tendsto_map'_iff.mpr hhx_tend).mono_left inf_le_right
      have hφx : φ x = 1 := tendsto_nhds_unique h1 h2
      exact StrongDual.toWeakDual.symm.injective <| huniq
        ((mem_unitDualSet_iff_norm_le hx).mpr ⟨mem_closedBall_zero_iff.mp hφB, hφx⟩) hg₀
  have hhv_tend : Tendsto (fun t : ℝ ↦ |h t v - g₀ v|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hv_raw : Tendsto (fun t : ℝ ↦ h t v) (𝓝 (0 : ℝ)) (𝓝 (g₀ v)) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ Y) v).tendsto _).comp hw_tend
    have hv0 : Tendsto (fun t : ℝ ↦ h t v - g₀ v) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hv_raw.sub_const (g₀ v)
    simpa [Function.comp_def] using
      (continuous_abs.tendsto (0 : ℝ)).comp (hv0.mono_left nhdsWithin_le_nhds)
  have hdiff_tend : Tendsto (fun t : ℝ ↦ (‖x + t • v‖ - 1) / t - g₀ v) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (g := fun t : ℝ ↦ |h t v - g₀ v|)
        (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ by
          rw [Real.norm_eq_abs]
          have hlow : t * g₀ v ≤ ‖x + t • v‖ - 1 := by
            have h1 := (le_abs_self (g₀ (x + t • v))).trans ((abs_apply_le_mul_norm g₀ _).trans
              ((mul_le_mul_of_nonneg_right hg₀_le (norm_nonneg _)).trans_eq (one_mul _)))
            rw [map_add, map_smul, smul_eq_mul, hg₀_x] at h1; linarith
          have hhigh : ‖x + t • v‖ - 1 ≤ t * h t v := by
            have hkx : h t x ≤ 1 := (le_abs_self _).trans ((abs_apply_le_mul_norm (h t) x).trans
              ((mul_le_mul (hh_norm t) hnx.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
            linarith [hh_eq t]
          have hmul : |t| * |(‖x + t • v‖ - 1) / t - g₀ v| ≤ |t| * |h t v - g₀ v| := by
            rw [← abs_mul, ← abs_mul,
              show t * ((‖x + t • v‖ - 1) / t - g₀ v) = (‖x + t • v‖ - 1) - t * g₀ v by
                field_simp [ht],
              abs_of_nonneg (by linarith)]
            exact (by linarith : (‖x + t • v‖ - 1) - t * g₀ v ≤ t * (h t v - g₀ v)).trans
              (le_abs_self _)
          exact le_of_mul_le_mul_left hmul (abs_pos.mpr ht)) hhv_tend
  have hslope : Tendsto (fun t : ℝ ↦ (‖x + t • v‖ - 1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (g₀ v)) := by
    simpa using hdiff_tend.add_const (g₀ v)
  exact hslope.congr' (eventually_nhdsWithin_of_forall fun t (_ : t ≠ 0) ↦ by
    simp [hnx, div_eq_inv_mul])

/-! ### Clarkson's Gâteaux-Smooth Equivalent Renorming `SmoothLpOne` of $\ell^1(\mathbb{N})$ -/

/-- Dual quadratic functional $Q(f) = \|f\|^2 + \sum_{n=0}^\infty 2^{-(n+1)} f(e_n)^2$ on
$(\ell^1(\mathbb{N}))^*$. -/
noncomputable def dualQuad (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) : ℝ :=
  ‖f‖ ^ 2 + ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f (lp.single 1 n (1 : ℝ))) ^ 2

theorem dualQuad_def (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    dualQuad f =
      ‖f‖ ^ 2 + ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f (lp.single 1 n (1 : ℝ))) ^ 2 := by rfl

/-- The strictly convex weak$^*$-closed dual ball
$\{f \in (\ell^1(\mathbb{N}))^* : Q(f) \le 1\}$. -/
def smoothDualBall : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := {f | dualQuad f ≤ 1}

theorem smoothDualBall_def :
    smoothDualBall = {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) | dualQuad f ≤ 1} := by rfl

@[simp, grind =]
theorem mem_smoothDualBall_iff {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)} :
    f ∈ smoothDualBall ↔ dualQuad f ≤ 1 := by rfl

private lemma norm_stdSingle (n : ℕ) : ‖stdSingle n‖ = 1 := by
  rw [lp.norm_single zero_lt_one]; simp

private lemma apply_stdSingle_sq_le (f : StrongDual ℝ LpOne) (n : ℕ) :
    (f (stdSingle n)) ^ 2 ≤ ‖f‖ ^ 2 := by
  have hle := (abs_apply_le_mul_norm f (stdSingle n)).trans_eq (by rw [norm_stdSingle, mul_one])
  nlinarith [abs_nonneg (f (stdSingle n)), sq_abs (f (stdSingle n))]

private lemma summable_dualQuad_series (f : StrongDual ℝ LpOne) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (f (stdSingle n)) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (apply_stdSingle_sq_le f n) (by positivity))
    ((by simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ) :
      Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)).mul_right (‖f‖ ^ 2))

private lemma dualQuad_smul (c : ℝ) (f : StrongDual ℝ LpOne) :
    dualQuad (c • f) = c ^ 2 * dualQuad f := by
  rw [dualQuad_def, dualQuad_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hser : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((c • f) (stdSingle n)) ^ 2) =
      fun n : ℕ ↦ c ^ 2 * ((1 / 2 : ℝ) ^ (n + 1) * (f (stdSingle n)) ^ 2) := by
    ext n; simp only [smul_apply, smul_eq_mul]; ring
  rw [hser, tsum_mul_left, mul_add]

private lemma norm_le_one_of_mem_smoothDualBall {f : StrongDual ℝ LpOne}
    (hf : f ∈ smoothDualBall) : ‖f‖ ≤ 1 := by
  have hsq : ‖f‖ ^ 2 ≤ dualQuad f := le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by positivity)
  nlinarith [norm_nonneg f, hsq.trans hf]

private lemma closedBall_half_subset_smoothDualBall :
    Metric.closedBall (0 : StrongDual ℝ LpOne) (1 / 2) ⊆ smoothDualBall := fun f hf ↦ by
  rw [mem_closedBall_zero_iff] at hf
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by
      ext n; ring, tsum_mul_left, tsum_geometric_two]; norm_num
  have htsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f (stdSingle n)) ^ 2) ≤ ‖f‖ ^ 2 :=
    ((summable_dualQuad_series f).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (apply_stdSingle_sq_le f n) (by positivity))
      ((by simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ) :
        Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)).mul_right (‖f‖ ^ 2))).trans_eq
      (by rw [tsum_mul_right, hgeom, one_mul])
  rw [mem_smoothDualBall_iff, dualQuad_def]; nlinarith [norm_nonneg f]

private lemma mem_smoothDualBall_iff_forall_closedBall_range {f : StrongDual ℝ LpOne} :
    f ∈ smoothDualBall ↔ ∀ x ∈ Metric.closedBall (0 : LpOne) 1, ∀ N : ℕ,
      (f x) ^ 2 + ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f (stdSingle k)) ^ 2 ≤ 1 := by
  rw [mem_smoothDualBall_iff, dualQuad_def]
  refine ⟨fun hf x hx N ↦ ?_, fun h ↦ ?_⟩
  · have habs : |f x| ≤ ‖f‖ := (abs_apply_le_mul_norm f x).trans
      ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg f)).trans_eq
        (mul_one _))
    linarith [show (f x) ^ 2 ≤ ‖f‖ ^ 2 by nlinarith [abs_nonneg (f x), sq_abs (f x)],
      (summable_dualQuad_series f).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity]
  · have hN : ∀ N : ℕ, ‖f‖ ^ 2 +
        ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f (stdSingle k)) ^ 2 ≤ 1 := fun N ↦ by
      let S := ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f (stdSingle k)) ^ 2
      have hsub : 0 ≤ 1 - S :=
        sub_nonneg.mpr (by simpa [S] using h 0 (Metric.mem_closedBall_self zero_le_one) N)
      have hnorm : ‖f‖ ≤ Real.sqrt (1 - S) := f.opNorm_le_bound (Real.sqrt_nonneg _) fun y ↦ by
        rcases eq_or_ne y 0 with rfl | hy0
        · simp
        · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          have hu : ‖y‖⁻¹ • y ∈ Metric.closedBall (0 : LpOne) 1 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
          have hfy : f y = ‖y‖ * f (‖y‖⁻¹ • y) := by
            rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hny.ne']
          have hsq : (f y) ^ 2 ≤ (Real.sqrt (1 - S) * ‖y‖) ^ 2 := by
            rw [hfy, mul_pow, mul_pow, Real.sq_sqrt hsub]
            nlinarith [h _ hu N, sq_nonneg ‖y‖]
          rw [Real.norm_eq_abs]
          nlinarith [sq_abs (f y), abs_nonneg (f y), mul_nonneg (Real.sqrt_nonneg (1 - S)) hny.le]
      linarith [(pow_le_pow_left₀ (norm_nonneg f) hnorm 2).trans_eq (Real.sq_sqrt hsub)]
    exact le_of_tendsto (tendsto_const_nhds.add
      (summable_dualQuad_series f).hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall hN)

private lemma convex_smoothDualBall : Convex ℝ smoothDualBall := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_smoothDualBall_iff_forall_closedBall_range] at hf₁ hf₂ ⊢
  intro x hx N
  have hcs : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
    have hd : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
      (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) + a * b * (u - v) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hd
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  have hx_le : ((a • f₁ + b • f₂) x) ^ 2 ≤ a * (f₁ x) ^ 2 + b * (f₂ x) ^ 2 := by
    simpa [add_apply, smul_apply, smul_eq_mul] using hcs (f₁ x) (f₂ x)
  have hsum_le : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) *
        ((a • f₁ + b • f₂) (stdSingle k)) ^ 2) ≤
      a * (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f₁ (stdSingle k)) ^ 2) +
        b * (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f₂ (stdSingle k)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa [add_apply, smul_apply, smul_eq_mul, mul_add, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hcs (f₁ (stdSingle k)) (f₂ (stdSingle k)))
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1))
  nlinarith [hf₁ x hx N, hf₂ x hx N]

private lemma isClosed_toWeakDual_image_smoothDualBall :
    IsClosed (StrongDual.toWeakDual '' smoothDualBall) := by
  have heq : StrongDual.toWeakDual '' smoothDualBall =
      ⋂ x ∈ Metric.closedBall (0 : LpOne) 1, ⋂ N : ℕ, {φ : WeakDual ℝ LpOne |
        (φ x) ^ 2 + ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (φ (stdSingle k)) ^ 2 ≤ 1} := by
    ext φ
    have hbij : φ ∈ StrongDual.toWeakDual '' smoothDualBall ↔
        WeakDual.toStrongDual φ ∈ smoothDualBall :=
      ⟨by rintro ⟨f, hf, rfl⟩; exact hf, fun hf ↦ ⟨WeakDual.toStrongDual φ, hf, rfl⟩⟩
    rw [hbij, mem_smoothDualBall_iff_forall_closedBall_range]; simp only [Set.mem_iInter]; rfl
  rw [heq]
  have heval : ∀ y : LpOne, Continuous fun φ : WeakDual ℝ LpOne ↦ φ y :=
    fun y ↦ WeakBilin.eval_continuous (topDualPairing ℝ LpOne) y
  have hsum : ∀ s : Finset ℕ, Continuous fun φ : WeakDual ℝ LpOne ↦
      ∑ k ∈ s, (1 / 2 : ℝ) ^ (k + 1) * (φ (stdSingle k)) ^ 2 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons k s hks ih =>
      rw [show (fun φ : WeakDual ℝ LpOne ↦
          ∑ j ∈ Finset.cons k s hks, (1 / 2 : ℝ) ^ (j + 1) * (φ (stdSingle j)) ^ 2) =
          fun φ ↦ (1 / 2 : ℝ) ^ (k + 1) * (φ (stdSingle k)) ^ 2 +
            ∑ j ∈ s, (1 / 2 : ℝ) ^ (j + 1) * (φ (stdSingle j)) ^ 2 by
        ext φ; exact Finset.sum_cons hks]
      exact (continuous_const.mul ((heval _).pow 2)).add ih
  exact isClosed_biInter fun x _ ↦ isClosed_iInter fun N ↦
    isClosed_le (((heval x).pow 2).add (hsum (Finset.range N))) continuous_const

private lemma eq_of_mem_smoothDualBall_of_one_le_dualQuad_midpoint {f₁ f₂ : StrongDual ℝ LpOne}
    (hf₁ : f₁ ∈ smoothDualBall) (hf₂ : f₂ ∈ smoothDualBall)
    (hmid : 1 ≤ dualQuad ((1 / 2 : ℝ) • (f₁ + f₂))) : f₁ = f₂ := by
  by_contra hne
  have hex : ∃ m : ℕ, f₁ (stdSingle m) ≠ f₂ (stdSingle m) := by
    by_contra! hall
    refine hne (ContinuousLinearMap.ext fun y ↦ sub_eq_zero.mp ?_)
    let d := f₁ - f₂
    have hd_single : ∀ n : ℕ, d (lp.single 1 n (y n)) = 0 := fun n ↦ by
      have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (y n) = (y n) • stdSingle n := by
        ext k; simp [stdSingle, lp.single_apply, Pi.single_apply]
      rw [hsmul, map_smul, smul_eq_mul]
      change y n * (f₁ (stdSingle n) - f₂ (stdSingle n)) = 0; rw [hall n, sub_self, mul_zero]
    have hsum := (lp.hasSum_single (by simp) y).map d d.continuous
    rw [(funext hd_single : (d ∘ fun n : ℕ ↦ lp.single 1 n (y n)) = fun _ ↦ 0)] at hsum
    exact hsum.unique hasSum_zero
  obtain ⟨m, hm⟩ := hex
  let mf := (1 / 2 : ℝ) • (f₁ + f₂)
  have hnorm_sq : ‖mf‖ ^ 2 ≤ (‖f₁‖ ^ 2 + ‖f₂‖ ^ 2) / 2 := by
    have h1 : ‖mf‖ ≤ (‖f₁‖ + ‖f₂‖) / 2 := by
      dsimp [mf]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_add_le f₁ f₂]
    exact (pow_le_pow_left₀ (norm_nonneg mf) h1 2).trans (by nlinarith [sq_nonneg (‖f₁‖ - ‖f₂‖)])
  let dser : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) * (((1 / 2 : ℝ) • (f₁ - f₂)) (stdSingle n)) ^ 2
  have hdser_sum : Summable dser := summable_dualQuad_series ((1 / 2 : ℝ) • (f₁ - f₂))
  have hdser_m_pos : 0 < dser m := by
    dsimp [dser]; have := sub_ne_zero.mpr hm
    simp only [smul_apply, sub_apply, smul_eq_mul]; positivity
  have hdser_le : dser m ≤ ∑' n : ℕ, dser n :=
    hdser_sum.le_tsum m fun _ _ ↦ by dsimp [dser]; positivity
  have htsum_eq : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (mf (stdSingle n)) ^ 2) + ∑' n : ℕ, dser n =
      (1 / 2 : ℝ) * ((∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f₁ (stdSingle n)) ^ 2) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f₂ (stdSingle n)) ^ 2) := by
    rw [← (summable_dualQuad_series mf).tsum_add hdser_sum,
      ← (summable_dualQuad_series f₁).tsum_add (summable_dualQuad_series f₂), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [mf, dser]; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]; ring
  rw [mem_smoothDualBall_iff, dualQuad_def] at hf₁ hf₂; rw [dualQuad_def] at hmid; linarith

/-- The sequence space $\ell^1(\mathbb{N})$ equipped with Clarkson's Gâteaux-smooth equivalent
norm induced by `smoothDualBall`. -/
@[ext]
structure SmoothLpOne where
  /-- Construct an element of `SmoothLpOne` from a sequence in $\ell^1(\mathbb{N})$. -/
  ofLp ::
  /-- Underlying sequence in $\ell^1(\mathbb{N})$. -/
  toLp : lp (fun _ : ℕ ↦ ℝ) 1

@[simp] theorem SmoothLpOne.ofLp_toLp (x : SmoothLpOne) : ofLp x.toLp = x := by rfl
@[simp] theorem SmoothLpOne.toLp_ofLp (y : lp (fun _ : ℕ ↦ ℝ) 1) : (ofLp y).toLp = y := by rfl

/-- Primal norm on `SmoothLpOne` defined as the supremum of $|f(x)|$ over `f ∈ smoothDualBall`. -/
noncomputable def smoothNorm (x : SmoothLpOne) : ℝ :=
  sSup ((fun f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ |f x.toLp|) '' smoothDualBall)

theorem smoothNorm_def (x : SmoothLpOne) :
    smoothNorm x =
      sSup ((fun f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ |f x.toLp|) '' smoothDualBall) := by rfl

private lemma bdd_smoothNorm (x : SmoothLpOne) :
    ∀ r ∈ (fun f : StrongDual ℝ LpOne ↦ |f x.toLp|) '' smoothDualBall, r ≤ ‖x.toLp‖ := by
  rintro _ ⟨g, hg, rfl⟩
  exact (abs_apply_le_mul_norm g x.toLp).trans
    ((mul_le_mul_of_nonneg_right (norm_le_one_of_mem_smoothDualBall hg)
      (norm_nonneg _)).trans_eq (one_mul _))

private lemma abs_apply_le_smoothNorm {f : StrongDual ℝ LpOne} (hf : f ∈ smoothDualBall)
    (x : SmoothLpOne) : |f x.toLp| ≤ smoothNorm x :=
  le_csSup ⟨‖x.toLp‖, bdd_smoothNorm x⟩ ⟨f, hf, rfl⟩

private lemma smoothNorm_le_norm_toLp (x : SmoothLpOne) : smoothNorm x ≤ ‖x.toLp‖ :=
  csSup_le ⟨0, 0, by simp [smoothDualBall, dualQuad], by simp⟩ (bdd_smoothNorm x)

private lemma half_norm_toLp_le_smoothNorm (x : SmoothLpOne) :
    (1 / 2 : ℝ) * ‖x.toLp‖ ≤ smoothNorm x := by
  obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector'' ℝ x.toLp
  have hg_half : (1 / 2 : ℝ) • g ∈ smoothDualBall := closedBall_half_subset_smoothDualBall (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  have heval : |((1 / 2 : ℝ) • g) x.toLp| = (1 / 2 : ℝ) * ‖x.toLp‖ := by
    rw [smul_apply, smul_eq_mul, show g x.toLp = ‖x.toLp‖ by simpa using hg_apply, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (norm_nonneg _)]
  exact heval ▸ abs_apply_le_smoothNorm hg_half x

private lemma smoothNorm_nonneg (x : SmoothLpOne) : 0 ≤ smoothNorm x :=
  (mul_nonneg (by norm_num) (norm_nonneg x.toLp)).trans (half_norm_toLp_le_smoothNorm x)

private lemma smoothNorm_eq_zero_iff (x : SmoothLpOne) : smoothNorm x = 0 ↔ x.toLp = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (by linarith [half_norm_toLp_le_smoothNorm x, norm_nonneg x.toLp]),
   fun h ↦ le_antisymm (by simpa [h] using smoothNorm_le_norm_toLp x) (smoothNorm_nonneg x)⟩

private lemma smoothNorm_ofLp_smul (c : ℝ) (y : LpOne) :
    smoothNorm (SmoothLpOne.ofLp (c • y)) = |c| * smoothNorm (SmoothLpOne.ofLp y) := by
  have hle : ∀ (a : ℝ) (z : LpOne),
      smoothNorm (SmoothLpOne.ofLp (a • z)) ≤ |a| * smoothNorm (SmoothLpOne.ofLp z) := fun a z ↦ by
    refine csSup_le ⟨0, 0, by simp [smoothDualBall, dualQuad], by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [map_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_smoothNorm hf (SmoothLpOne.ofLp z)) (abs_nonneg a)
  rcases eq_or_ne c 0 with rfl | hc
  · simp [(smoothNorm_eq_zero_iff _).mpr rfl]
  · refine le_antisymm (hle c y) ((le_inv_mul_iff₀ (abs_pos.mpr hc)).mp ?_)
    have hinv := hle c⁻¹ (c • y); rwa [inv_smul_smul₀ hc, abs_inv] at hinv

private lemma smoothNorm_ofLp_add_le (y₁ y₂ : LpOne) :
    smoothNorm (SmoothLpOne.ofLp (y₁ + y₂)) ≤
      smoothNorm (SmoothLpOne.ofLp y₁) + smoothNorm (SmoothLpOne.ofLp y₂) := by
  refine csSup_le ⟨0, 0, by simp [smoothDualBall, dualQuad], by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (abs_apply_le_smoothNorm hf (SmoothLpOne.ofLp y₁))
    (abs_apply_le_smoothNorm hf (SmoothLpOne.ofLp y₂)))

noncomputable instance : NormedAddCommGroup SmoothLpOne where
  zero := ⟨0⟩; add x y := ⟨x.toLp + y.toLp⟩; neg x := ⟨-x.toLp⟩; sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩; zsmul z x := ⟨z • x.toLp⟩
  add_assoc x y z := SmoothLpOne.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := SmoothLpOne.ext (zero_add x.toLp); add_zero x := SmoothLpOne.ext (add_zero x.toLp)
  nsmul_zero x := SmoothLpOne.ext (zero_smul ℕ x.toLp)
  nsmul_succ n x := SmoothLpOne.ext (succ_nsmul x.toLp n)
  sub_eq_add_neg x y := SmoothLpOne.ext (sub_eq_add_neg x.toLp y.toLp)
  zsmul_zero' x := SmoothLpOne.ext (zero_smul ℤ x.toLp)
  zsmul_succ' n x := SmoothLpOne.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := SmoothLpOne.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := SmoothLpOne.ext (neg_add_cancel x.toLp)
  add_comm x y := SmoothLpOne.ext (add_comm x.toLp y.toLp)
  norm := smoothNorm; dist x y := smoothNorm ⟨-x.toLp + y.toLp⟩; dist_eq _ _ := rfl
  dist_self x := by exact (smoothNorm_eq_zero_iff _).mpr (neg_add_cancel x.toLp)
  dist_comm x y := by
    rw [show -x.toLp + y.toLp = (-1 : ℝ) • (-y.toLp + x.toLp) by simp [add_comm],
      smoothNorm_ofLp_smul]; simp
  dist_triangle x y z := by
    rw [show -x.toLp + z.toLp = (-x.toLp + y.toLp) + (-y.toLp + z.toLp) by abel]
    exact smoothNorm_ofLp_add_le (-x.toLp + y.toLp) (-y.toLp + z.toLp)
  edist_dist _ _ := by exact (ENNReal.ofReal_eq_coe_nnreal (smoothNorm_nonneg _)).symm
  eq_of_dist_eq_zero h := by
    exact SmoothLpOne.ext (neg_add_eq_zero.mp ((smoothNorm_eq_zero_iff _).mp h))

noncomputable instance : NormedSpace ℝ SmoothLpOne where
  smul c x := ⟨c • x.toLp⟩; one_smul x := by exact SmoothLpOne.ext (one_smul ℝ x.toLp)
  mul_smul a b x := by exact SmoothLpOne.ext (mul_smul a b x.toLp)
  smul_zero a := by exact SmoothLpOne.ext (smul_zero a)
  smul_add a x y := by exact SmoothLpOne.ext (smul_add a x.toLp y.toLp)
  add_smul a b x := by exact SmoothLpOne.ext (add_smul a b x.toLp)
  zero_smul x := by exact SmoothLpOne.ext (zero_smul ℝ x.toLp)
  norm_smul_le c x := by
    change smoothNorm (SmoothLpOne.ofLp (c • x.toLp)) ≤ ‖c‖ * smoothNorm x
    rw [Real.norm_eq_abs, smoothNorm_ofLp_smul c x.toLp, SmoothLpOne.ofLp_toLp]

@[simp] theorem SmoothLpOne.toLp_zero : (0 : SmoothLpOne).toLp = 0 := by rfl
@[simp] theorem SmoothLpOne.toLp_add (x y : SmoothLpOne) : (x + y).toLp = x.toLp + y.toLp := by rfl
@[simp] theorem SmoothLpOne.toLp_neg (x : SmoothLpOne) : (-x).toLp = -x.toLp := by rfl
@[simp] theorem SmoothLpOne.toLp_sub (x y : SmoothLpOne) : (x - y).toLp = x.toLp - y.toLp := by rfl
@[simp] theorem SmoothLpOne.toLp_smul (c : ℝ) (x : SmoothLpOne) : (c • x).toLp = c • x.toLp := by
  rfl

theorem norm_smoothLpOne_eq (x : SmoothLpOne) : ‖x‖ = smoothNorm x := by rfl

/-- Lower norm-equivalence bound $\frac{1}{2} \|x\|_{\ell^1} \le \|x\|_{\mathrm{SmoothLpOne}}$. -/
theorem half_norm_toLp_le_norm (x : SmoothLpOne) : (1 / 2 : ℝ) * ‖x.toLp‖ ≤ ‖x‖ := by
  rw [norm_smoothLpOne_eq]; exact half_norm_toLp_le_smoothNorm x

/-- Upper norm-equivalence bound $\|x\|_{\mathrm{SmoothLpOne}} \le \|x\|_{\ell^1}$. -/
theorem norm_le_norm_toLp (x : SmoothLpOne) : ‖x‖ ≤ ‖x.toLp‖ := by
  rw [norm_smoothLpOne_eq]; exact smoothNorm_le_norm_toLp x

/-- Canonical continuous linear equivalence between `SmoothLpOne` and $\ell^1(\mathbb{N})$. -/
noncomputable def smoothLpOneEquiv : SmoothLpOne ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := SmoothLpOne.toLp
        map_add' := by intro _ _; rfl
        map_smul' := by intro _ _; rfl } 2 fun x ↦ by
        change ‖x.toLp‖ ≤ 2 * ‖x‖; linarith [half_norm_toLp_le_norm x])
    (LinearMap.mkContinuous
      { toFun := SmoothLpOne.ofLp
        map_add' := by intro _ _; rfl
        map_smul' := by intro _ _; rfl } 1 fun y ↦ by
        change ‖SmoothLpOne.ofLp y‖ ≤ 1 * ‖y‖; rw [one_mul]
        exact (norm_le_norm_toLp (SmoothLpOne.ofLp y)).trans_eq (by rw [SmoothLpOne.toLp_ofLp]))
    (fun _ ↦ by rfl) (fun _ ↦ by rfl)

@[simp] theorem smoothLpOneEquiv_apply (x : SmoothLpOne) : smoothLpOneEquiv x = x.toLp := by rfl
@[simp] theorem smoothLpOneEquiv_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    smoothLpOneEquiv.symm y = SmoothLpOne.ofLp y := by rfl

instance : CompleteSpace SmoothLpOne :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (smoothLpOneEquiv.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
    refine ⟨smoothLpOneEquiv.symm y, ?_⟩
    rw [show u = fun n ↦ smoothLpOneEquiv.symm (smoothLpOneEquiv (u n)) by ext n; simp]
    exact (smoothLpOneEquiv.symm.continuous.tendsto y).comp hy

instance : Nontrivial SmoothLpOne :=
  ⟨0, SmoothLpOne.ofLp (stdSingle 0), fun h ↦ by
    have h1 : ‖(SmoothLpOne.ofLp (stdSingle 0)).toLp‖ = 1 := by
      rw [SmoothLpOne.toLp_ofLp]; exact norm_stdSingle 0
    rw [← h, SmoothLpOne.toLp_zero, norm_zero] at h1; linarith⟩

instance : TopologicalSpace.SeparableSpace SmoothLpOne := by
  have : TopologicalSpace.SeparableSpace LpOne := lp.separableSpace (by simp)
  exact smoothLpOneEquiv.symm.surjective.denseRange.separableSpace smoothLpOneEquiv.symm.continuous

/-- Bipolar characterization of the closed unit ball of `StrongDual ℝ SmoothLpOne`. -/
theorem norm_le_one_iff_comp_smoothLpOneEquiv_symm_mem_smoothDualBall
    (g : StrongDual ℝ SmoothLpOne) :
    ‖g‖ ≤ 1 ↔ g.comp smoothLpOneEquiv.symm.toContinuousLinearMap ∈ smoothDualBall := by
  let f : StrongDual ℝ LpOne := g.comp smoothLpOneEquiv.symm.toContinuousLinearMap
  change ‖g‖ ≤ 1 ↔ f ∈ smoothDualBall
  refine ⟨fun hg ↦ ?_, fun hf ↦ g.opNorm_le_bound zero_le_one fun x ↦ ?_⟩
  · by_contra hf_not
    let Bw : Set (WeakDual ℝ LpOne) := StrongDual.toWeakDual '' smoothDualBall
    have hf_not_Bw : StrongDual.toWeakDual f ∉ Bw := by
      rintro ⟨h, hh, hEq⟩; exact hf_not (StrongDual.toWeakDual.injective hEq ▸ hh)
    obtain ⟨L, u, hLu, huf⟩ := geometric_hahn_banach_closed_point
      (convex_smoothDualBall.linear_image StrongDual.toWeakDual.toLinearMap)
      isClosed_toWeakDual_image_smoothDualBall hf_not_Bw
    obtain ⟨z, hz⟩ := WeakDual.exists_forall_apply_eq_apply L
    have hz_norm : ‖SmoothLpOne.ofLp z‖ ≤ u := by
      rw [norm_smoothLpOne_eq, smoothNorm_def]
      refine csSup_le ⟨0, 0, by simp [smoothDualBall, dualQuad], by simp⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      have hpos : h z < u := by simpa [hz (StrongDual.toWeakDual h)] using hLu _ ⟨h, hh, rfl⟩
      have hneg_mem : -h ∈ smoothDualBall := by
        rw [show (-h : StrongDual ℝ LpOne) = (-1 : ℝ) • h by ext; simp,
          mem_smoothDualBall_iff, dualQuad_smul]; simpa using hh
      have h1 := hLu _ ⟨-h, hneg_mem, rfl⟩; rw [hz] at h1
      change (-h) z < u at h1; rw [neg_apply] at h1
      exact abs_le.mpr ⟨by linarith, hpos.le⟩
    have hfz_gt : u < g (SmoothLpOne.ofLp z) := by
      have hfz : L (StrongDual.toWeakDual f) = g (SmoothLpOne.ofLp z) := by
        rw [hz (StrongDual.toWeakDual f)]; change f z = g (SmoothLpOne.ofLp z); simp [f]
      rwa [hfz] at huf
    linarith [(le_abs_self (g (SmoothLpOne.ofLp z))).trans ((abs_apply_le_mul_norm g _).trans
      ((mul_le_mul hg hz_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul u)))]
  · rw [one_mul, Real.norm_eq_abs, norm_smoothLpOne_eq, show g x = f x.toLp by simp [f]]
    exact abs_apply_le_smoothNorm hf x

/-- Every unit vector $x \in S(\mathrm{SmoothLpOne})$ admits at most one unit support functional. -/
theorem subsingleton_unitDualSet_smoothLpOne {x : SmoothLpOne}
    (hx : x ∈ Metric.sphere (0 : SmoothLpOne) 1) : (unitDualSet x).Subsingleton := by
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨hg₁_le, hg₁_x⟩ := (mem_unitDualSet_iff_norm_le hx).mp hg₁
  obtain ⟨hg₂_le, hg₂_x⟩ := (mem_unitDualSet_iff_norm_le hx).mp hg₂
  let f₁ := g₁.comp smoothLpOneEquiv.symm.toContinuousLinearMap
  let f₂ := g₂.comp smoothLpOneEquiv.symm.toContinuousLinearMap
  have hf₁ := (norm_le_one_iff_comp_smoothLpOneEquiv_symm_mem_smoothDualBall g₁).mp hg₁_le
  have hf₂ := (norm_le_one_iff_comp_smoothLpOneEquiv_symm_mem_smoothDualBall g₂).mp hg₂_le
  let gm : StrongDual ℝ SmoothLpOne := (1 / 2 : ℝ) • (g₁ + g₂)
  have hgm_norm : 1 ≤ ‖gm‖ := by
    have hgm_x : gm x = 1 := by dsimp [gm]; rw [smul_apply, add_apply, hg₁_x, hg₂_x]; norm_num
    have hle := gm.le_opNorm x
    rwa [hgm_x, Real.norm_eq_abs, abs_one, hnx, mul_one] at hle
  have hmid_quad : 1 ≤ dualQuad ((1 / 2 : ℝ) • (f₁ + f₂)) := by
    by_contra! hlt
    let q := dualQuad ((1 / 2 : ℝ) • (f₁ + f₂))
    have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
    let r := (Real.sqrt q + 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [Real.sqrt_nonneg q]
    have hqr : q ≤ r ^ 2 := by
      dsimp [r]; nlinarith [Real.sq_sqrt hq_nn, Real.sqrt_nonneg q, sq_nonneg (Real.sqrt q - 1)]
    have hscaled :
        (r⁻¹ • gm).comp smoothLpOneEquiv.symm.toContinuousLinearMap ∈ smoothDualBall := by
      rw [show (r⁻¹ • gm).comp smoothLpOneEquiv.symm.toContinuousLinearMap =
          r⁻¹ • ((1 / 2 : ℝ) • (f₁ + f₂)) by ext y; simp [gm, f₁, f₂],
        mem_smoothDualBall_iff, dualQuad_smul]
      change (r⁻¹) ^ 2 * q ≤ 1; rw [inv_pow]
      exact (inv_mul_le_one₀ (pow_pos hr_pos 2)).mpr hqr
    have hr_gm_le :=
      (norm_le_one_iff_comp_smoothLpOneEquiv_symm_mem_smoothDualBall (r⁻¹ • gm)).mpr hscaled
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)] at hr_gm_le
    have hr_lt : r < 1 := by
      dsimp [r]; nlinarith [Real.sq_sqrt hq_nn, Real.sqrt_nonneg q]
    linarith [(inv_mul_le_one₀ hr_pos).mp hr_gm_le]
  have hf_eq : f₁ = f₂ := eq_of_mem_smoothDualBall_of_one_le_dualQuad_midpoint hf₁ hf₂ hmid_quad
  ext z
  rw [show g₁ z = f₁ z.toLp by simp [f₁], show g₂ z = f₂ z.toLp by simp [f₂], hf_eq]

/-! ### Main Consequences for `SmoothLpOne` and Section 5 Counterexamples -/

/-- The norm on `SmoothLpOne` is Gâteaux differentiable at every unit vector. -/
theorem gateauxDifferentiableAt_norm_smoothLpOne :
    ∀ x ∈ Metric.sphere (0 : SmoothLpOne) 1,
      GateauxDifferentiableAt ℝ (fun z : SmoothLpOne ↦ ‖z‖) x := fun x hx ↦ by
  obtain ⟨g₀, hg₀⟩ := unitDualSet_nonempty hx
  exact (hasGateauxDerivAt_norm_of_subsingleton_unitDualSet hx hg₀
    (subsingleton_unitDualSet_smoothLpOne hx)).gateauxDifferentiableAt

/-- The norm on `SmoothLpOne` is $\mathcal{W}$-smooth. -/
theorem isCSmoothNorm_weakCompactSubsets_smoothLpOne :
    IsCSmoothNorm SmoothLpOne (weakCompactSubsets SmoothLpOne) :=
  (isCSmoothNorm_weakCompactSubsets_iff_gateauxDifferentiableAt_of_continuousLinearEquiv_lp_one
    smoothLpOneEquiv).mpr gateauxDifferentiableAt_norm_smoothLpOne

/-- Clarkson's Gâteaux-smooth renorming `SmoothLpOne` of $\ell^1(\mathbb{N})$ has the strong
$\mathcal{W}$-Mazur intersection property. -/
theorem hasStrongCMIP_weakCompactSubsets_smoothLpOne :
    HasStrongCMIP SmoothLpOne (weakCompactSubsets SmoothLpOne) :=
  isCSmoothNorm_weakCompactSubsets_smoothLpOne.hasStrongCMIP isCompatibleClass_weakCompactSubsets

/-- Clarkson's Gâteaux-smooth renorming `SmoothLpOne` of $\ell^1(\mathbb{N})$ has the
$\mathcal{W}$-Mazur intersection property. -/
theorem hasCMIP_weakCompactSubsets_smoothLpOne :
    HasCMIP SmoothLpOne (weakCompactSubsets SmoothLpOne) :=
  hasStrongCMIP_weakCompactSubsets_smoothLpOne.hasCMIP

/-- Clarkson's Gâteaux-smooth renorming `SmoothLpOne` of $\ell^1(\mathbb{N})$ fails the MIP. -/
theorem not_hasCMIP_boundedSubsets_smoothLpOne :
    ¬ HasCMIP SmoothLpOne (boundedSubsets SmoothLpOne) :=
  not_hasCMIP_boundedSubsets_of_continuousLinearEquiv_lp_one smoothLpOneEquiv

/-- Clarkson's Gâteaux-smooth renorming `SmoothLpOne` fails the strong $\mathcal{B}$-MIP. -/
theorem not_hasStrongCMIP_boundedSubsets_smoothLpOne :
    ¬ HasStrongCMIP SmoothLpOne (boundedSubsets SmoothLpOne) :=
  fun h ↦ not_hasCMIP_boundedSubsets_smoothLpOne h.hasCMIP

/-- Counterexample to $\mathrm{MIP} \Leftarrow \text{strong }\mathcal{W}\text{-MIP}$: there exists
a nontrivial separable real Banach space with the strong $\mathcal{W}$-MIP that fails the MIP. -/
theorem exists_banach_hasStrongCMIP_weakCompact_and_not_hasCMIP_bounded :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ TopologicalSpace.SeparableSpace X ∧
        HasStrongCMIP X (weakCompactSubsets X) ∧ ¬ HasCMIP X (boundedSubsets X) :=
  ⟨SmoothLpOne, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hasStrongCMIP_weakCompactSubsets_smoothLpOne, not_hasCMIP_boundedSubsets_smoothLpOne⟩

/-- Counterexample to $\mathrm{MIP} \Leftarrow \mathcal{W}\text{-MIP}$ via a separable Banach space
with $\mathcal{W}$-smooth (Gâteaux-smooth) norm. -/
theorem exists_banach_isCSmoothNorm_weakCompact_and_not_hasCMIP_bounded :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ TopologicalSpace.SeparableSpace X ∧
        IsCSmoothNorm X (weakCompactSubsets X) ∧ HasCMIP X (weakCompactSubsets X) ∧
        ¬ HasCMIP X (boundedSubsets X) :=
  ⟨SmoothLpOne, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isCSmoothNorm_weakCompactSubsets_smoothLpOne, hasCMIP_weakCompactSubsets_smoothLpOne,
    not_hasCMIP_boundedSubsets_smoothLpOne⟩

end Papers.arxiv_2301_01974
