module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2312_06508.MixingMatrix

import PaperLib.Optimization.NonsmoothOptimization.SubgradientLineSearch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Consensus Objectives, Penalized Reformulations, and Synchronous Operators

This module formalizes the local and network composite objectives, consensus objective, penalized
Prox-DGD and DGD-ATC smooth objectives and gradients, extended-real sum properties, blockwise
proximal decomposition, and synchronous update operators for `arXiv:2312.06508v2`
(`arxiv.tex`, Sections II and IV, and Appendix H,
`arxiv.tex:1806, 1837-1866`), reusing canonical `Optimization.aggGrad` from
`PaperLib.Optimization.FirstOrder.AverageSmoothness` for `netGrad`.

All results in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Formalization notes: None in this module.
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace NNReal

/-! ### Convex / Smooth Gradient Calculus Bridges -/

section ConvexCalculus

theorem hasGradientAt_iff_hasFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {f' x : H} :
    HasGradientAt f f' x ↔ HasFDerivAt f (innerSL ℝ f') x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show InnerProductSpace.toDual ℝ H f' = innerSL ℝ f' from by
      ext v; simp [innerSL_apply_apply]]

private lemma hasDerivAt_comp_line {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {x v : H} {t₀ : ℝ}
    (hg : HasGradientAt f (g (x + t₀ • v)) (x + t₀ • v)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪g (x + t₀ • v), v⟫_ℝ t₀ := by
  have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add x
  simpa [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt t₀ hl

theorem convexOn_iff_tangent_le_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
  refine ⟨fun hf x hx y hy ↦ ?_, fun h ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ (f (x + t • (y - x)) - f x) / t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪g x, y - x⟫_ℝ) := by
      have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪g x, y - x⟫_ℝ 0 := by
        simpa using hasDerivAt_comp_line (t₀ := 0) (v := y - x) (by simpa using hg x hx)
      have hts := hasDerivAt_iff_tendsto_slope.mp hd
      refine (hts.mono_left (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (f (x + t • (y - x)) - f x) / t ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ 1 := ht.2.le
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hcv := hf.2 hx hy (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
      rw [div_le_iff₀ ht_pos]
      linarith
    linarith [le_of_tendsto hlim hev]
  · set z : H := a • x + b • y
    have hz : z ∈ s := hs hx hy ha hb hab
    have hzx := h z hz x hx
    have hzy := h z hz y hy
    have hsum : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hzero : a • (x - z) + b • (y - z) = 0 := by
        dsimp only [z]
        rw [smul_sub, smul_sub]
        have hadd : a • (a • x + b • y) + b • (a • x + b • y) = (a + b) • (a • x + b • y) :=
          (add_smul a b _).symm
        rw [hab, one_smul] at hadd
        calc a • x - a • (a • x + b • y) + (b • y - b • (a • x + b • y))
            = (a • x + b • y) - (a • (a • x + b • y) + b • (a • x + b • y)) := by abel
          _ = (a • x + b • y) - (a • x + b • y) := by rw [hadd]
          _ = 0 := sub_self _
      rw [hzero, inner_zero_right]
    have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hzx ha, mul_le_mul_of_nonneg_left hzy hb]

theorem convexOn_iff_inner_sub_nonneg_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  rw [convexOn_iff_tangent_le_of_hasGradientAt hs hg]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hxy := h x hx y hy
    have hyx := h y hy x hx
    rw [show ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ by rw [← inner_neg_right, neg_sub]] at hyx
    rw [inner_sub_left]
    linarith
  · have hline_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ f (x + u • (y - x)))
          ⟪g (x + t • (y - x)), y - x⟫_ℝ t := fun t ht ↦ by
      have hmem : x + t • (y - x) ∈ s := by
        rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [smul_sub, sub_smul, one_smul]; abel]
        exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      exact hasDerivAt_comp_line (hg _ hmem)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun u : ℝ ↦ f (x + u • (y - x)))
      zero_lt_one (fun t ht ↦ (hline_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hline_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have hderiv_c : deriv (fun u : ℝ ↦ f (x + u • (y - x))) c =
        ⟪g (x + c • (y - x)), y - x⟫_ℝ :=
      (hline_diff c (Set.Ioo_subset_Icc_self hc)).deriv
    rw [hderiv_c] at hslope
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    have hc_mem : x + c • (y - x) ∈ s := by
      rw [show x + c • (y - x) = (1 - c) • x + c • y by rw [smul_sub, sub_smul, one_smul]; abel]
      exact hs hx hy (sub_nonneg.mpr hc.2.le) hc.1.le (sub_add_cancel 1 c)
    have hmon := h x hx (x + c • (y - x)) hc_mem
    rw [add_sub_cancel_left, real_inner_smul_right] at hmon
    have hinner : 0 ≤ ⟪g (x + c • (y - x)) - g x, y - x⟫_ℝ :=
      nonneg_of_mul_nonneg_right hmon hc.1
    rw [inner_sub_left] at hinner
    linarith

theorem strongConvexOn_iff_inner_sub_le_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} (hs : Convex ℝ s) {m : ℝ}
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, m * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  have hg_sub : ∀ x ∈ s, HasGradientAt (fun z ↦ f z - m / 2 * ‖z‖ ^ 2) (g x - m • x) x :=
    fun x hx ↦ by
      have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)
      have h2 := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := H)).hasFDerivAt x).const_mul m
      have hsub := h1.sub h2
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      refine (hsub.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp; ring)
      ext v
      simp only [sub_apply, smul_apply, innerSL_apply_apply, id_eq, inner_sub_left,
        real_inner_smul_left, smul_eq_mul]
  rw [strongConvexOn_iff_convex, convexOn_iff_inner_sub_nonneg_of_hasGradientAt hs hg_sub]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hxy := h x hx y hy
    rw [show (g y - m • y) - (g x - m • x) = (g y - g x) - m • (y - x) by rw [smul_sub]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hxy
    linarith
  · rw [show (g y - m • y) - (g x - m • x) = (g y - g x) - m • (y - x) by rw [smul_sub]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [h x hx y hy]

theorem isMinOn_iff_gradient_eq_zero_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : H) :
    IsMinOn f Set.univ x ↔ g x = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hg0 y _ ↦ ?_⟩
  · have hloc : IsLocalMin (fun t : ℝ ↦ f (x + t • g x)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (x + t • g x))
    have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • g x)) (‖g x‖ ^ 2) 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [zero_smul, add_zero] using
        hasDerivAt_comp_line (t₀ := 0) (v := g x) (by simpa only [zero_smul, add_zero] using hg x)
    have h0 := IsLocalMin.hasDerivAt_eq_zero hloc hd
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · have htan := hf.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)) y
    simpa [hg0] using htan

theorem existsUnique_isMinOn_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : StrongConvexOn Set.univ m f) : ∃! xStar : H, IsMinOn f Set.univ xStar := by
  let S : Set H := {x : H | f x ≤ f 0}
  have hS_comp : IsCompact S := Optimization.isCompact_sublevel_of_strongConvexOn hf hm (f 0)
  have h0_mem : (0 : H) ∈ S := show f (0 : H) ≤ f 0 from le_rfl
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hcont : ContinuousOn f S :=
    ((hf.convexOn fun r ↦ by dsimp only; positivity).continuousOn isOpen_univ).mono
      (Set.subset_univ _)
  obtain ⟨xStar, hxStar_S, hxStar_min⟩ := hS_comp.exists_isMinOn hS_ne hcont
  have hxStar_univ : IsMinOn f Set.univ xStar := fun y _ ↦ by
    by_cases hy : y ∈ S
    · exact hxStar_min hy
    · have hy_gt : f 0 < f y := not_le.mp (show ¬ f y ≤ f 0 from hy)
      exact (hxStar_min h0_mem).trans hy_gt.le
  refine ⟨xStar, hxStar_univ, fun y hy_min ↦ ?_⟩
  have hq := hf.half_mul_norm_sub_sq_le_of_isMin hxStar_univ y
  have hyx : f y ≤ f xStar := hy_min (Set.mem_univ xStar)
  have hnorm0 : ‖y - xStar‖ ^ 2 ≤ 0 := le_of_not_gt fun hgt ↦
    absurd (mul_pos (div_pos hm zero_lt_two) hgt) (not_lt.mpr (by linarith))
  have heq0 : ‖y - xStar‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp heq0)

theorem exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact {H₁ H₂ : Type*}
    [PseudoMetricSpace H₁] [PseudoMetricSpace H₂] {g : H₁ → H₂} {K : Set H₁}
    (hg : LocallyLipschitz g) (hK : IsCompact K) :
    ∃ M : ℝ≥0, 0 < (M : ℝ) ∧ LipschitzOnWith M g K := by
  obtain ⟨M₀, hM₀⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hg.locallyLipschitzOn
  exact ⟨max M₀ 1, NNReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)),
    hM₀.weaken (le_max_left M₀ 1)⟩

theorem baillon_haddad_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {M : ℝ≥0}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hM : LipschitzWith M g) (x y : H) :
    ‖g y - g x‖ ^ 2 ≤ (M : ℝ) * ⟪g y - g x, y - x⟫_ℝ := by
  by_cases hM0 : (M : ℝ) = 0
  · have hgx : g y = g x := by
      have hd := hM.dist_le_mul y x
      rw [hM0, zero_mul, dist_eq_norm] at hd
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hd (norm_nonneg _)))
    simp [hgx]
  have hM_pos : 0 < (M : ℝ) := lt_of_le_of_ne M.coe_nonneg (Ne.symm hM0)
  have hsm : TauCeti.HasLipschitzGrad (M : ℝ) f g :=
    ⟨M.coe_nonneg, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z),
      fun u v ↦ by simpa [dist_eq_norm] using hM.dist_le_mul u v⟩
  have hhalf : ∀ a b : H, ‖g b - g a‖ ^ 2 / (2 * (M : ℝ)) ≤
      f b - f a - ⟪g a, b - a⟫_ℝ := fun a b ↦ by
    let z : H := b - ((M : ℝ)⁻¹) • (g b - g a)
    have htan := hf.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg a)) z
    have hquad := hsm.apply_le_add_inner_add_div_norm_sq b z
    have hzb : z - b = -(((M : ℝ)⁻¹) • (g b - g a)) := by simp [z]
    rw [hzb, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow] at hquad
    have hcomb : ⟪g a, z - a⟫_ℝ = ⟪g a, b - a⟫_ℝ - (M : ℝ)⁻¹ * ⟪g a, g b - g a⟫_ℝ := by
      rw [show z - a = (b - a) - ((M : ℝ)⁻¹) • (g b - g a) by dsimp only [z]; abel,
        inner_sub_right, real_inner_smul_right]
    have hdot : ⟪g b - g a, g b - g a⟫_ℝ = ⟪g b, g b - g a⟫_ℝ - ⟪g a, g b - g a⟫_ℝ := by
      rw [inner_sub_left]
    have hlin : -((M : ℝ)⁻¹ * ⟪g b, g b - g a⟫_ℝ) + (M : ℝ)⁻¹ * ⟪g a, g b - g a⟫_ℝ =
        -((M : ℝ)⁻¹ * ‖g b - g a‖ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, hdot]; ring
    have hexp : (M : ℝ) / 2 * ((M : ℝ)⁻¹ ^ 2 * ‖g b - g a‖ ^ 2) -
        (M : ℝ)⁻¹ * ⟪g b, g b - g a⟫_ℝ + (M : ℝ)⁻¹ * ⟪g a, g b - g a⟫_ℝ =
        -(‖g b - g a‖ ^ 2 / (2 * (M : ℝ))) := by
      have h2 : (M : ℝ) / 2 * ((M : ℝ)⁻¹ ^ 2 * ‖g b - g a‖ ^ 2) -
          (M : ℝ)⁻¹ * ⟪g b, g b - g a⟫_ℝ + (M : ℝ)⁻¹ * ⟪g a, g b - g a⟫_ℝ =
          (M : ℝ) / 2 * ((M : ℝ)⁻¹ ^ 2 * ‖g b - g a‖ ^ 2) - (M : ℝ)⁻¹ * ‖g b - g a‖ ^ 2 := by
        linarith [hlin]
      rw [h2]; field_simp [hM_pos.ne']; ring
    linarith
  have h1 := hhalf x y
  have h2 := hhalf y x
  rw [norm_sub_rev (g x) (g y), show ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ by
    rw [← inner_neg_right, neg_sub]] at h2
  have hdiv : ‖g y - g x‖ ^ 2 / (M : ℝ) ≤ ⟪g y - g x, y - x⟫_ℝ := by
    rw [inner_sub_left]
    have : ‖g y - g x‖ ^ 2 / (M : ℝ) =
        ‖g y - g x‖ ^ 2 / (2 * (M : ℝ)) + ‖g y - g x‖ ^ 2 / (2 * (M : ℝ)) := by
      field_simp [hM_pos.ne']; ring
    linarith
  exact ((div_le_iff₀ hM_pos).mp hdiv).trans_eq (mul_comm _ _)

end ConvexCalculus

/-! ### Extended-Real Objectives and Convexity / Lower Semicontinuity API -/

section Objectives
variable {n d : ℕ}

/-- Stacked smooth cost $f(\mathbf{x}) = \sum_{i=1}^n f_i(x_i)$. -/
noncomputable def netCost (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : ℝ :=
  ∑ i : Fin n, f i (x i)

theorem netCost_def (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    netCost f x = ∑ i : Fin n, f i (x i) := by
  unfold netCost; rfl

/-- Stacked nonsmooth regularizer $h(\mathbf{x}) = \sum_{i=1}^n h_i(x_i)$. -/
noncomputable def netReg (h : Fin n → LocalSpace d → EReal) (x : NetState n d) : EReal :=
  ∑ i : Fin n, h i (x i)

theorem netReg_def (h : Fin n → LocalSpace d → EReal) (x : NetState n d) :
    netReg h x = ∑ i : Fin n, h i (x i) := by
  unfold netReg; rfl

/-- Stacked composite objective $F(\mathbf{x}) = f(\mathbf{x}) + h(\mathbf{x})$. -/
noncomputable def netObj (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (x : NetState n d) : EReal :=
  TauCeti.erealCompositeObj (netCost f) (netReg h) x

theorem netObj_def (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (x : NetState n d) :
    netObj f h x = TauCeti.erealCompositeObj (netCost f) (netReg h) x := by
  unfold netObj; rfl

/-- Consensus objective $\sum_{i=1}^n (f_i(z) + h_i(z))$ over $z \in \mathbb{R}^d$. -/
noncomputable def consensusObj (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (z : LocalSpace d) : EReal :=
  netObj f h (consensusVec n z)

theorem consensusObj_def (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (z : LocalSpace d) : consensusObj f h z = netObj f h (consensusVec n z) := by
  unfold consensusObj; rfl

/-- Real-valued stacked composite objective $F(\mathbf{x})$
(valid where $h(\mathbf{x}) \ne \pm\infty$). -/
noncomputable def netObjReal (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (x : NetState n d) : ℝ :=
  TauCeti.compositeObj (netCost f) (netReg h) x

theorem netObjReal_def (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (x : NetState n d) :
    netObjReal f h x = TauCeti.compositeObj (netCost f) (netReg h) x := by
  unfold netObjReal; rfl

/-- Real-valued consensus objective evaluated at $z \in \mathbb{R}^d$. -/
noncomputable def consensusObjReal (f : Fin n → LocalSpace d → ℝ)
    (h : Fin n → LocalSpace d → EReal) (z : LocalSpace d) : ℝ :=
  netObjReal f h (consensusVec n z)

theorem consensusObjReal_def (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (z : LocalSpace d) : consensusObjReal f h z = netObjReal f h (consensusVec n z) := by
  unfold consensusObjReal; rfl

/-- Stacked smooth gradient $\nabla f(\mathbf{x}) = (\nabla f_1(x_1), \dots, \nabla f_n(x_n))$,
reusing canonical `Optimization.aggGrad`. -/
noncomputable abbrev netGrad (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : NetState n d :=
  Optimization.aggGrad f x

theorem netGrad_def (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    netGrad f x = WithLp.toLp 2 fun i ↦ gradient (f i) (x i) :=
  Optimization.aggGrad_def f x

theorem netGrad_apply (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) (i : Fin n) :
    netGrad f x i = gradient (f i) (x i) :=
  Optimization.aggGrad_apply f x i

theorem hasGradientAt_netCost {f : Fin n → LocalSpace d → ℝ}
    {g : Fin n → LocalSpace d → LocalSpace d}
    (hg : ∀ i z, HasGradientAt (f i) (g i z) z) (x : NetState n d) :
    HasGradientAt (netCost f) (WithLp.toLp 2 fun i ↦ g i (x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let proj : Fin n → NetState n d →L[ℝ] LocalSpace d := fun i ↦
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ LocalSpace d)).toContinuousLinearMap
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i (x i))).comp x (proj i).hasFDerivAt
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp [netCost_def, proj])).congr_fderiv ?_
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply, proj]
  rfl

theorem convexOn_netCost {f : Fin n → LocalSpace d → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (netCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [netCost_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (hf i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

theorem strongConvexOn_netCost {f : Fin n → LocalSpace d → ℝ} {m : Fin n → ℝ} {m_min : ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (m i) (f i)) (hm : ∀ i, m_min ≤ m i) :
    StrongConvexOn Set.univ m_min (netCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hnsq : ‖x - y‖ ^ 2 = ∑ i : Fin n, ‖x i - y i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [hnsq]
  simp only [netCost_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hf i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
  dsimp only at hi
  simp only [smul_eq_mul] at hi
  have hmul : a * b * (m_min / 2 * ‖x i - y i‖ ^ 2) ≤
      a * b * (m i / 2 * ‖x i - y i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hm i) zero_le_two) (sq_nonneg _)) (mul_nonneg ha hb)
  linarith

theorem lipschitzWith_netGrad {g : Fin n → LocalSpace d → LocalSpace d}
    {M : Fin n → ℝ≥0} {M_max : ℝ≥0}
    (hM : ∀ i, LipschitzWith (M i) (g i)) (hle : ∀ i, M i ≤ M_max) :
    LipschitzWith M_max (fun x : NetState n d ↦ WithLp.toLp 2 fun i ↦ g i (x i)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hM i).dist_le_mul (x i) (y i)
  rw [dist_eq_norm, dist_eq_norm] at hi
  have hle' : ‖g i (x i) - g i (y i)‖ ≤ (M_max : ℝ) * ‖x i - y i‖ :=
    hi.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hle i)) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle' 2

/-- Smooth part
$f(\mathbf{x}) + \frac{1}{2\alpha} \langle \mathbf{x}, (I - \mathbf{W})\mathbf{x} \rangle$
of the Prox-DGD penalized problem. -/
noncomputable def penalizedSmooth (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : ℝ :=
  netCost f x + (1 / (2 * α)) * ⟪x, x - mixOp W x⟫_ℝ

theorem penalizedSmooth_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    penalizedSmooth W α f x =
      netCost f x + (1 / (2 * α)) * ⟪x, x - mixOp W x⟫_ℝ := by
  unfold penalizedSmooth; rfl

/-- Gradient of `penalizedSmooth`:
$\nabla f(\mathbf{x}) + \alpha^{-1}(I - \mathbf{W})\mathbf{x}$. -/
noncomputable def penalizedSmoothGrad (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : NetState n d :=
  netGrad f x + α⁻¹ • (x - mixOp W x)

theorem penalizedSmoothGrad_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    penalizedSmoothGrad W α f x = netGrad f x + α⁻¹ • (x - mixOp W x) := by
  unfold penalizedSmoothGrad; rfl

/-- Penalized Prox-DGD objective
$F(\mathbf{x}) + \frac{1}{2\alpha}\langle \mathbf{x}, (I - \mathbf{W})\mathbf{x}\rangle$. -/
noncomputable def penalizedObj (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (x : NetState n d) : EReal :=
  TauCeti.erealCompositeObj (penalizedSmooth W α f) (netReg h) x

theorem penalizedObj_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (x : NetState n d) :
    penalizedObj W α f h x = TauCeti.erealCompositeObj (penalizedSmooth W α f) (netReg h) x := by
  unfold penalizedObj; rfl

/-- Penalized DGD-ATC Lyapunov objective $\mathcal{L}_\alpha(\mathbf{x}) =
f(\mathbf{x}) + \frac{1}{2\alpha}\langle \mathbf{x}, (\mathbf{W}^{-1} - I)\mathbf{x}\rangle$. -/
noncomputable def atcSmoothObj (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : ℝ :=
  netCost f x + (1 / (2 * α)) * ⟪x, mixOp W⁻¹ x - x⟫_ℝ

theorem atcSmoothObj_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    atcSmoothObj W α f x =
      netCost f x + (1 / (2 * α)) * ⟪x, mixOp W⁻¹ x - x⟫_ℝ := by
  unfold atcSmoothObj; rfl

/-- Gradient of `atcSmoothObj`:
$\nabla f(\mathbf{x}) + \alpha^{-1}(\mathbf{W}^{-1} - I)\mathbf{x}$. -/
noncomputable def atcSmoothGrad (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : NetState n d :=
  netGrad f x + α⁻¹ • (mixOp W⁻¹ x - x)

theorem atcSmoothGrad_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    atcSmoothGrad W α f x = netGrad f x + α⁻¹ • (mixOp W⁻¹ x - x) := by
  unfold atcSmoothGrad; rfl

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr ⟨ha i (Finset.mem_insert_self i s),
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)⟩

private lemma ereal_sum_ne_top_iff {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊤ ↔ ∀ i ∈ s, a i ≠ ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hbot : (∑ j ∈ s, a j) ≠ ⊥ :=
      ereal_sum_ne_bot s fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have ha_i : a i ≠ ⊥ := ha i (Finset.mem_insert_self i s)
    rw [ne_eq, EReal.add_eq_top_iff]
    constructor
    · intro hnot j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact fun ht ↦ hnot (Or.inl ⟨ht, hbot⟩)
      · exact (ih fun u hu ↦ ha u (Finset.mem_insert_of_mem hu)).mp
          (fun hst ↦ hnot (Or.inr ⟨ha_i, hst⟩)) j hjs
    · intro hall htop
      rcases htop with ⟨ht, _⟩ | ⟨_, hst⟩
      · exact hall i (Finset.mem_insert_self i s) ht
      · exact (ih fun u hu ↦ ha u (Finset.mem_insert_of_mem hu)).mpr
          (fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)) hst

theorem netReg_ne_top_iff {h : Fin n → LocalSpace d → EReal}
    (hbot : ∀ i y, h i y ≠ ⊥) (x : NetState n d) :
    netReg h x ≠ ⊤ ↔ ∀ i, h i (x i) ≠ ⊤ := by
  rw [netReg_def, ereal_sum_ne_top_iff Finset.univ fun i _ ↦ hbot i (x i)]
  simp

theorem netReg_isProper {h : Fin n → LocalSpace d → EReal} (hprop : ∀ i, TauCeti.IsProper (h i)) :
    TauCeti.IsProper (netReg h) := by
  refine (TauCeti.isProper_iff).mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [netReg_def]
    exact ereal_sum_ne_bot Finset.univ fun i _ ↦ (hprop i).ne_bot (x i)
  · choose x₀ hx₀ using fun i ↦ (hprop i).exists_ne_top
    refine ⟨WithLp.toLp 2 x₀, ?_⟩
    rw [netReg_ne_top_iff (fun i y ↦ (hprop i).ne_bot y)]
    intro i; simpa using hx₀ i

theorem netReg_lowerSemicontinuous {h : Fin n → LocalSpace d → EReal}
    (hbot : ∀ i y, h i y ≠ ⊥) (hlsc : ∀ i, LowerSemicontinuous (h i)) :
    LowerSemicontinuous (netReg h) := by
  have hsum : ∀ s : Finset (Fin n),
      LowerSemicontinuous fun x : NetState n d ↦ ∑ i ∈ s, h i (x i) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using lowerSemicontinuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hcoord : LowerSemicontinuous fun x : NetState n d ↦ h i (x i) :=
        (hlsc i).comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
      exact hcoord.add' ih fun x ↦ EReal.continuousAt_add
        (Or.inr (ereal_sum_ne_bot s fun j _ ↦ hbot j (x j))) (Or.inl (hbot i (x i)))
  have hfun : netReg h = fun x : NetState n d ↦ ∑ i : Fin n, h i (x i) :=
    funext fun x ↦ netReg_def h x
  rw [hfun]
  exact hsum Finset.univ

theorem netReg_convex_epigraph {h : Fin n → LocalSpace d → EReal}
    (hbot : ∀ i y, h i y ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2}) :
    Convex ℝ {p : NetState n d × ℝ | netReg h p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hx₁ hx₂ ⊢
  have htop₁ : netReg h x₁ ≠ ⊤ := fun htop ↦ by
    rw [htop] at hx₁; exact not_le_of_gt (EReal.coe_lt_top r₁) hx₁
  have htop₂ : netReg h x₂ ≠ ⊤ := fun htop ↦ by
    rw [htop] at hx₂; exact not_le_of_gt (EReal.coe_lt_top r₂) hx₂
  have hx₁_i : ∀ i, h i (x₁ i) ≠ ⊤ := (netReg_ne_top_iff hbot x₁).mp htop₁
  have hx₂_i : ∀ i, h i (x₂ i) ≠ ⊤ := (netReg_ne_top_iff hbot x₂).mp htop₂
  have hle_i : ∀ i, h i ((a • x₁ + b • x₂) i) ≤
      ((a * (h i (x₁ i)).toReal + b * (h i (x₂ i)).toReal : ℝ) : EReal) := fun i ↦ by
    have hpt : h i (a • x₁ i + b • x₂ i) ≤
        ((a * (h i (x₁ i)).toReal + b * (h i (x₂ i)).toReal : ℝ) : EReal) := by
      have hp₁ : (x₁ i, (h i (x₁ i)).toReal) ∈ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2} := by
        simp [EReal.coe_toReal (hx₁_i i) (hbot i (x₁ i))]
      have hp₂ : (x₂ i, (h i (x₂ i)).toReal) ∈ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2} := by
        simp [EReal.coe_toReal (hx₂_i i) (hbot i (x₂ i))]
      simpa [smul_eq_mul] using hconv i hp₁ hp₂ ha hb hab
    simpa using hpt
  have hsum1 : ∑ i : Fin n, (h i (x₁ i)).toReal ≤ r₁ := by
    have hcoe : ((∑ i : Fin n, (h i (x₁ i)).toReal : ℝ) : EReal) ≤ (r₁ : EReal) := by
      rw [ereal_coe_sum]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hx₁
      exact EReal.coe_toReal (hx₁_i i) (hbot i (x₁ i))
    exact EReal.coe_le_coe_iff.mp hcoe
  have hsum2 : ∑ i : Fin n, (h i (x₂ i)).toReal ≤ r₂ := by
    have hcoe : ((∑ i : Fin n, (h i (x₂ i)).toReal : ℝ) : EReal) ≤ (r₂ : EReal) := by
      rw [ereal_coe_sum]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hx₂
      exact EReal.coe_toReal (hx₂_i i) (hbot i (x₂ i))
    exact EReal.coe_le_coe_iff.mp hcoe
  have hcomb : a * (∑ i : Fin n, (h i (x₁ i)).toReal) +
      b * (∑ i : Fin n, (h i (x₂ i)).toReal) ≤ a * r₁ + b * r₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hsum1 ha) (mul_le_mul_of_nonneg_left hsum2 hb)
  calc
    netReg h (a • x₁ + b • x₂) = ∑ i : Fin n, h i ((a • x₁ + b • x₂) i) := netReg_def _ _
    _ ≤ ∑ i : Fin n, ((a * (h i (x₁ i)).toReal + b * (h i (x₂ i)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun i _ ↦ hle_i i
    _ = ((∑ i : Fin n, (a * (h i (x₁ i)).toReal + b * (h i (x₂ i)).toReal) : ℝ) : EReal) :=
        (ereal_coe_sum Finset.univ _).symm
    _ = ((a * (∑ i : Fin n, (h i (x₁ i)).toReal) +
          b * (∑ i : Fin n, (h i (x₂ i)).toReal) : ℝ) : EReal) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hcomb

theorem netObj_eq_sum {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    (x : NetState n d) :
    netObj f h x = ∑ i : Fin n, ((f i (x i) : EReal) + h i (x i)) := by
  rw [netObj_def, TauCeti.erealCompositeObj_def, netCost_def, netReg_def,
    ereal_coe_sum, Finset.sum_add_distrib]

theorem netObjReal_eq_sum {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {x : NetState n d} (hbot : ∀ i y, h i y ≠ ⊥) (htop : ∀ i, h i (x i) ≠ ⊤) :
    netObjReal f h x = ∑ i : Fin n, (f i (x i) + (h i (x i)).toReal) := by
  rw [netObjReal_def, TauCeti.compositeObj_def, netCost_def, netReg_def]
  have hreal : (∑ i : Fin n, h i (x i)).toReal = ∑ i : Fin n, (h i (x i)).toReal := by
    have hcoe : ((∑ i : Fin n, (h i (x i)).toReal : ℝ) : EReal) = ∑ i : Fin n, h i (x i) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ EReal.coe_toReal (htop i) (hbot i (x i))
    rw [← hcoe, EReal.toReal_coe]
  change ∑ i : Fin n, f i (x i) + (∑ i : Fin n, h i (x i)).toReal = _
  rw [hreal, ← Finset.sum_add_distrib]

private lemma hasGradientAt_symm_quad {α : ℝ} (hα : α ≠ 0)
    (T : NetState n d →L[ℝ] NetState n d)
    (hSymm : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (x : NetState n d) :
    HasGradientAt (fun z ↦ (1 / (2 * α)) * ⟪z, T z⟫_ℝ) (α⁻¹ • T x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hd : HasFDerivAt (fun z ↦ ⟪z, T z⟫_ℝ) (innerSL ℝ ((2 : ℝ) • T x)) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply,
      real_inner_smul_left]
    rw [← hSymm x v, real_inner_comm v (T x), two_mul]
  refine (hd.const_mul (1 / (2 * α))).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  field_simp

private lemma convexOn_nonneg_symm_quad {α : ℝ} (hα : 0 < α)
    (T : NetState n d →L[ℝ] NetState n d)
    (hSymm : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (hNonneg : ∀ u, 0 ≤ ⟪u, T u⟫_ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / (2 * α)) * ⟪z, T z⟫_ℝ) := by
  have hg : ∀ z ∈ Set.univ, HasGradientAt (fun w ↦ (1 / (2 * α)) * ⟪w, T w⟫_ℝ) (α⁻¹ • T z) z :=
    fun z _ ↦ hasGradientAt_symm_quad hα.ne' T hSymm z
  refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ hg).mpr fun x _ y _ ↦ ?_
  have hdiff : α⁻¹ • T y - α⁻¹ • T x = α⁻¹ • T (y - x) := by rw [← smul_sub, map_sub]
  rw [hdiff, real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.mpr hα.le) (by simpa [real_inner_comm] using hNonneg (y - x))

theorem hasGradientAt_penalizedSmooth {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm)
    {α : ℝ} (hα : α ≠ 0) {f : Fin n → LocalSpace d → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : NetState n d) :
    HasGradientAt (penalizedSmooth W α f) (penalizedSmoothGrad W α f x) x := by
  have hf_grad : ∀ i z, HasGradientAt (f i) (gradient (f i) z) z :=
    fun i z ↦ (hf i z).hasGradientAt
  have hcost := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_netCost hf_grad x)
  let T : NetState n d →L[ℝ] NetState n d := ContinuousLinearMap.id ℝ _ - mixOp W
  have hT_symm : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, mixOp_symm_inner hSymm]
  have hquad := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_symm_quad hα T hT_symm x)
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum := hcost.add hquad
  rw [← map_add (innerSL ℝ)] at hsum
  have hfun : (netCost f + fun z ↦ (1 / (2 * α)) * ⟪z, T z⟫_ℝ) =
      penalizedSmooth W α f := funext fun z ↦ by
    simp only [Pi.add_apply, penalizedSmooth_def, T, sub_apply, ContinuousLinearMap.id_apply]
  rw [hfun] at hsum
  simpa [penalizedSmoothGrad_def, netGrad_def, T] using hsum

theorem convexOn_penalizedSmooth {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) {α : ℝ} (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (penalizedSmooth W α f) := by
  let T : NetState n d →L[ℝ] NetState n d := ContinuousLinearMap.id ℝ _ - mixOp W
  have hT_symm : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, mixOp_symm_inner hW.isSymm]
  have hT_nn : ∀ u, 0 ≤ ⟪u, T u⟫_ℝ := fun u ↦ inner_sub_mixOp_nonneg hW u
  exact (convexOn_netCost hf).add (convexOn_nonneg_symm_quad hα T hT_symm hT_nn)

theorem hasGradientAt_atcSmoothObj {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm)
    {α : ℝ} (hα : α ≠ 0) {f : Fin n → LocalSpace d → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : NetState n d) :
    HasGradientAt (atcSmoothObj W α f) (atcSmoothGrad W α f x) x := by
  have hf_grad : ∀ i z, HasGradientAt (f i) (gradient (f i) z) z :=
    fun i z ↦ (hf i z).hasGradientAt
  have hcost := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_netCost hf_grad x)
  let T : NetState n d →L[ℝ] NetState n d := mixOp W⁻¹ - ContinuousLinearMap.id ℝ _
  have hWinv_symm : W⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hT_symm : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, mixOp_symm_inner hWinv_symm]
  have hquad := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_symm_quad hα T hT_symm x)
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum := hcost.add hquad
  rw [← map_add (innerSL ℝ)] at hsum
  have hfun : (netCost f + fun z ↦ (1 / (2 * α)) * ⟪z, T z⟫_ℝ) =
      atcSmoothObj W α f := funext fun z ↦ by
    simp only [Pi.add_apply, atcSmoothObj_def, T, sub_apply, ContinuousLinearMap.id_apply]
  rw [hfun] at hsum
  simpa [atcSmoothGrad_def, netGrad_def, T] using hsum

theorem convexOn_atcSmoothObj {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) (hPD : W.PosDef) {α : ℝ} (hα : 0 < α)
    {f : Fin n → LocalSpace d → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (atcSmoothObj W α f) := by
  let T : NetState n d →L[ℝ] NetState n d := mixOp W⁻¹ - ContinuousLinearMap.id ℝ _
  have hWinv_symm : W⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hW.isSymm.eq]
  have hT_symm : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, mixOp_symm_inner hWinv_symm]
  have hT_nn : ∀ u, 0 ≤ ⟪u, T u⟫_ℝ := fun u ↦ inner_mixOp_inv_sub_nonneg hW hPD u
  exact (convexOn_netCost hf).add (convexOn_nonneg_symm_quad hα T hT_symm hT_nn)

end Objectives

/-! ### Synchronous Prox-DGD and DGD-ATC Operators -/

section SyncOperators
variable {n d : ℕ}

/-- Synchronous Prox-DGD fixed-point operator
$\mathbf{T}(\mathbf{x}) = \mathrm{prox}_{\alpha h}(\mathbf{W}\mathbf{x} -
\alpha \nabla f(\mathbf{x}))$. -/
noncomputable def proxDgdOp (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal)
    (x : NetState n d) : NetState n d :=
  TauCeti.proximalMap (netReg h) (Real.toNNReal α) (mixOp W x - α • netGrad f x)

theorem proxDgdOp_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (x : NetState n d) :
    proxDgdOp W α f h x =
      TauCeti.proximalMap (netReg h) (Real.toNNReal α) (mixOp W x - α • netGrad f x) := by
  unfold proxDgdOp; rfl

theorem proxDgdOp_eq_proxGradStep (W : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    (f : Fin n → LocalSpace d → ℝ) (h : Fin n → LocalSpace d → EReal) (x : NetState n d) :
    proxDgdOp W α f h x =
      TauCeti.proxGradStep (penalizedSmoothGrad W α f) (netReg h) (Real.toNNReal α) x := by
  rw [proxDgdOp_def, TauCeti.proxGradStep_def]
  congr 1
  simp only [Real.coe_toNNReal _ hα.le, penalizedSmoothGrad_def, smul_add,
    smul_inv_smul₀ hα.ne']
  abel

theorem proximalMap_netReg_apply {h : Fin n → LocalSpace d → EReal}
    (hprop : ∀ i, TauCeti.IsProper (h i)) (hlsc : ∀ i, LowerSemicontinuous (h i))
    (hconv : ∀ i, Convex ℝ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (y : NetState n d) (i : Fin n) :
    TauCeti.proximalMap (netReg h) γ y i = TauCeti.proximalMap (h i) γ (y i) := by
  let p : NetState n d := WithLp.toLp 2 fun j ↦ TauCeti.proximalMap (h j) γ (y j)
  suffices hp : p = TauCeti.proximalMap (netReg h) γ y by
    simpa [p] using (congrArg (fun u : NetState n d ↦ u i) hp).symm
  have hprop_net : TauCeti.IsProper (netReg h) := netReg_isProper hprop
  have hlsc_net : LowerSemicontinuous (netReg h) :=
    netReg_lowerSemicontinuous (fun j z ↦ (hprop j).ne_bot z) hlsc
  have hconv_net : Convex ℝ {q : NetState n d × ℝ | netReg h q.1 ≤ q.2} :=
    netReg_convex_epigraph (fun j z ↦ (hprop j).ne_bot z) hconv
  refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    hprop_net hconv_net hlsc_net hγ).mpr ?_
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop_net hconv_net hγ]
  rw [TauCeti.mem_subdifferential_iff]
  have hp_top : ∀ j, h j (p j) ≠ ⊤ := fun j ↦
    TauCeti.apply_proximalMap_ne_top (hprop j) (hconv j) (hlsc j) hγ (y j)
  refine ⟨hprop_net.ne_bot p, (netReg_ne_top_iff (fun j z ↦ (hprop j).ne_bot z) p).mpr hp_top,
    fun x' ↦ ?_⟩
  have hinner : (innerₗ (NetState n d) (x' - p) ((γ : ℝ)⁻¹ • (y - p)) : EReal) =
      ∑ j : Fin n, (⟪x' j - p j, (γ : ℝ)⁻¹ • (y j - p j)⟫_ℝ : EReal) := by
    change (⟪x' - p, (γ : ℝ)⁻¹ • (y - p)⟫_ℝ : EReal) = _
    rw [PiLp.inner_apply, ← ereal_coe_sum]
    simp only [PiLp.sub_apply, PiLp.smul_apply]
  have hsub_j : ∀ j, h j (p j) + (⟪x' j - p j, (γ : ℝ)⁻¹ • (y j - p j)⟫_ℝ : EReal) ≤
      h j (x' j) := fun j ↦ by
    have hm := TauCeti.smul_sub_proximalMap_mem_subdifferential
      (hprop j) (hconv j) (hlsc j) hγ (y j)
    have hmem := TauCeti.add_le_of_mem_subdifferential (innerₗ (LocalSpace d)) hm (x' j)
    exact hmem
  calc
    netReg h p + (innerₗ (NetState n d) (x' - p) ((γ : ℝ)⁻¹ • (y - p)) : EReal)
        = (∑ j : Fin n, h j (p j)) +
            ∑ j : Fin n, (⟪x' j - p j, (γ : ℝ)⁻¹ • (y j - p j)⟫_ℝ : EReal) := by
          rw [netReg_def, hinner]
    _ = ∑ j : Fin n, (h j (p j) + (⟪x' j - p j, (γ : ℝ)⁻¹ • (y j - p j)⟫_ℝ : EReal)) := by
          rw [Finset.sum_add_distrib]
    _ ≤ ∑ j : Fin n, h j (x' j) := Finset.sum_le_sum fun j _ ↦ hsub_j j
    _ = netReg h x' := (netReg_def h x').symm

theorem proxDgdOp_apply {h : Fin n → LocalSpace d → EReal}
    (hprop : ∀ i, TauCeti.IsProper (h i)) (hlsc : ∀ i, LowerSemicontinuous (h i))
    (hconv : ∀ i, Convex ℝ {p : LocalSpace d × ℝ | h i p.1 ≤ p.2})
    (W : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) (i : Fin n) :
    proxDgdOp W α f h x i =
      TauCeti.proximalMap (h i) (Real.toNNReal α)
        ((mixOp W x) i - α • gradient (f i) (x i)) := by
  rw [proxDgdOp_def, proximalMap_netReg_apply hprop hlsc hconv (Real.toNNReal_pos.mpr hα)]
  congr 1

/-- Synchronous DGD-ATC fixed-point operator
$\mathbf{T}_{\mathrm{ATC}}(\mathbf{x}) = \mathbf{W}(\mathbf{x} - \alpha \nabla f(\mathbf{x}))$. -/
noncomputable def dgdAtcOp (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) : NetState n d :=
  mixOp W (x - α • netGrad f x)

theorem dgdAtcOp_def (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) :
    dgdAtcOp W α f x = mixOp W (x - α • netGrad f x) := by
  unfold dgdAtcOp; rfl

@[simp] theorem dgdAtcOp_apply (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (f : Fin n → LocalSpace d → ℝ) (x : NetState n d) (i : Fin n) :
    dgdAtcOp W α f x i = ∑ j : Fin n, W i j • (x j - α • gradient (f j) (x j)) := by
  rw [dgdAtcOp_def, mixOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

end SyncOperators

end Papers.arxiv_2312_06508
