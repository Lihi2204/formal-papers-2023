module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08055.TreePruning

import PaperLib.MeasureTheory.Geometric.WazewskiContinuum
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Hausdorff Convergence of Maximum Distance Minimizers

Formalizes Section 4.1 (`arXiv:2309.08055`, `AsymptoticsPaper.tex` lines 832–845 & 959–999):
binary subtree growth outside `Metric.cthickening (2 * A * r) E` (Lemma 4.7), uniform linear
neighborhood containment `Metric.cthickening r Γ ⊆ Metric.cthickening (C * r) E` with `C = 129`
(Theorem 4.1), Hausdorff convergence as `r → 0⁺` (Corollary 4.2), disconnected-target sharpness
(Remark 4.3), and the un-thickened counterpart (Remark 4.9).

## Source correspondence

- Lemma 4.7 (`\label{lem: long substree}`, lines 959–983):
  `IsBinarySubtree`, `exists_binary_subtree_hausdorffMeasure_ge_cthickening`,
  `exists_binary_subtree_hausdorffMeasure_ge_of_isMaxDistMinimizer`.
- Theorem 4.1 (`\label{thm: Hausdorff conv H1}`, lines 832–837 & 985–992):
  `cthickening_minimizer_subset_cthickening_explicit`,
  `cthickening_minimizer_subset_cthickening`.
- Corollary 4.2 (`\label{cor: Hausdorff conv length}`, lines 839–841):
  `tendsto_hausdorffDist_minimizer_cthickening`,
  `tendsto_hausdorffDist_minimizer_cthickening_seq`.
- Remark 4.3 (lines 843–845):
  `not_cthickening_segment_subset_cthickening_pair`.
- Remark 4.9 (`\label{rem:Convergence of minimizers B(E,r) to E}`, lines 997–999):
  `cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer`,
  `tendsto_hausdorffDist_minimizer_of_isMaxDistMinimizer`,
  `tendsto_hausdorffDist_minimizer_of_isMaxDistMinimizer_seq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_08055

open Filter Function Metric MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal unitInterval

section AuxMath

private abbrev Pt2 := EuclideanSpace ℝ (Fin 2)
private abbrev CSet2 := Set (EuclideanSpace ℝ (Fin 2))

private lemma two_rpow_sub_one_le_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ x - 1 ≤ x := by
  have hconv : ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ (2 : ℝ) ^ t) :=
    (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).subset (subset_univ _) (convex_Icc 0 1)
  have hseg := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at hseg
  linarith

private lemma binary_step_potential_ineq {r D ℓ : ℝ} (hr : 0 < r) (hℓ4 : 4 * r < ℓ)
    (hℓ8 : ℓ ≤ 8 * r) :
    (((2 : ℝ) ^ (D / (8 * r)) - 1) * (8 * r)) / 2 ≤
      ℓ + ((2 : ℝ) ^ ((D - ℓ) / (8 * r)) - 1) * (8 * r) := by
  have h8r : 0 < 8 * r := by positivity
  have hexp : D / (8 * r) - 1 ≤ (D - ℓ) / (8 * r) := by
    rw [sub_div, sub_le_sub_iff_left]; exact (div_le_one h8r).mpr hℓ8
  have hrpow : (2 : ℝ) ^ (D / (8 * r) - 1) ≤ (2 : ℝ) ^ ((D - ℓ) / (8 * r)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hpow : (2 : ℝ) ^ (D / (8 * r) - 1) = (2 : ℝ) ^ (D / (8 * r)) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two, Real.rpow_one]
    ring
  nlinarith

private lemma sq_cos_sub_add_sq_sin_sub_le' (θ₁ θ₂ : ℝ) :
    (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤ (θ₁ - θ₂) ^ 2 := by
  have h1 := Real.cos_sq_add_sin_sq θ₁; have h2 := Real.cos_sq_add_sin_sq θ₂
  have hsub := Real.cos_sub θ₁ θ₂
  have hdbl : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have hc := Real.cos_two_mul ((θ₁ - θ₂) / 2); have hs := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
    rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at hc; linarith
  have hsin : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((θ₁ - θ₂) / 2)]
    exact sq_le_sq.mpr (by simpa using Real.abs_sin_le_abs)
  nlinarith

private lemma hausdorffMeasure_sphere_le_two_pi_mul (z : Pt2) {R : ℝ} (hR : 0 ≤ R) :
    μH[1] (Metric.sphere z R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
  let φ : ℝ → Pt2 := fun t ↦ z + WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t]
  have himg : Metric.sphere z R ⊆ φ '' Icc 0 (2 * Real.pi) := fun p hp ↦ by
    have hpd : dist p z = R := mem_sphere.mp hp
    rcases eq_or_lt_of_le hR with rfl | hRpos
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      have hpz : p = z := dist_eq_zero.mp hpd
      subst hpz; ext i; fin_cases i <;> simp [φ]
    · let u := (p - z) 0 / R; let v := (p - z) 1 / R
      have huv : u ^ 2 + v ^ 2 = 1 := by
        have hsq : ‖p - z‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hpd]
        have heuc : ‖p - z‖ ^ 2 = (p - z) 0 ^ 2 + (p - z) 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
        rw [heuc] at hsq; dsimp [u, v]
        have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hRpos.ne'
        simp only [PiLp.sub_apply] at hsq
        rw [div_pow, div_pow, ← add_div, hsq, div_self hR2]
      obtain ⟨s, hcs, hss⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq huv
      refine ⟨2 * Real.pi * (s : ℝ), ⟨mul_nonneg (by positivity) s.2.1,
        mul_le_of_le_one_right (by positivity) s.2.2⟩, ?_⟩
      ext i; fin_cases i <;> simp [φ, u, v, hcs, hss, mul_div_cancel₀ _ hRpos.ne']
  have hlip : LipschitzOnWith R.toNNReal φ (Icc 0 (2 * Real.pi)) :=
    (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      have hsq : dist (φ t₁) (φ t₂) ^ 2 ≤ (R * dist t₁ t₂) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Real.dist_eq]
        have hd : φ t₁ - φ t₂ = WithLp.toLp 2
            ![R * (Real.cos t₁ - Real.cos t₂), R * (Real.sin t₁ - Real.sin t₂)] := by
          ext i; fin_cases i <;> simp [φ] <;> ring
        rw [hd]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have htr := sq_cos_sub_add_sq_sin_sub_le' t₁ t₂
        calc (R * (Real.cos t₁ - Real.cos t₂)) ^ 2 + (R * (Real.sin t₁ - Real.sin t₂)) ^ 2
            = R ^ 2 * ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) := by
              ring
          _ ≤ R ^ 2 * (t₁ - t₂) ^ 2 := mul_le_mul_of_nonneg_left htr (sq_nonneg R)
          _ = (R * |t₁ - t₂|) ^ 2 := by rw [mul_pow, sq_abs]
      rw [Real.coe_toNNReal R hR]
      exact le_of_sq_le_sq hsq (mul_nonneg hR dist_nonneg)).lipschitzOnWith
  calc μH[1] (Metric.sphere z R)
      ≤ μH[1] (φ '' Icc 0 (2 * Real.pi)) := measure_mono himg
    _ ≤ (R.toNNReal : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Icc (0 : ℝ) (2 * Real.pi)) :=
        hlip.hausdorffMeasure_image_le zero_le_one
    _ = ENNReal.ofReal (2 * Real.pi * R) := by
        rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal R hR, ← ENNReal.ofReal_mul hR, mul_comm]

private lemma isConnected_sdiff_ball_union_sphere {Γ : CSet2} (hΓ : IsRectifiableCurve Γ)
    {z : Pt2} {R : ℝ} (hR : 0 < R) (hz : z ∈ Γ) :
    IsConnected ((Γ \ Metric.ball z R) ∪ Metric.sphere z R) := by
  have hrank : 1 < Module.rank ℝ Pt2 := by
    rw [← Module.finrank_eq_rank ℝ Pt2, finrank_euclideanSpace_fin]
    norm_num
  have hS_conn : IsConnected (Metric.sphere z R) := isConnected_sphere hrank z hR.le
  let Γ' := (Γ \ Metric.ball z R) ∪ Metric.sphere z R
  refine ⟨hS_conn.nonempty.mono subset_union_right, fun U V hUo hVo hcov hU hV ↦ ?_⟩
  by_contra hdisj
  have hstep : ∀ {A B : Set Pt2}, IsOpen A → IsOpen B → Γ' ⊆ A ∪ B →
      Disjoint Γ' (A ∩ B) → Metric.sphere z R ⊆ A → (Γ' ∩ B).Nonempty → False :=
    fun {A B} hAo hBo hcovAB hdj hSA ⟨q, hqΓ', hqB⟩ ↦ by
      have hq_not_S : q ∉ Metric.sphere z R :=
        fun hqS ↦ Set.disjoint_left.mp hdj (Or.inr hqS) ⟨hSA hqS, hqB⟩
      have hq_out : q ∈ Γ \ Metric.closedBall z R := by
        rcases hqΓ' with ⟨hqΓ, hqnb⟩ | hqS
        · exact ⟨hqΓ, fun hcb ↦ (lt_or_eq_of_le (mem_closedBall.mp hcb)).elim
            (fun hlt ↦ hqnb (mem_ball.mpr hlt)) (fun heq ↦ hq_not_S (mem_sphere.mpr heq))⟩
        · exact (hq_not_S hqS).elim
      have hcovΓ : Γ ⊆ (A ∪ Metric.ball z R) ∪ (B \ Metric.closedBall z R) := fun p hpΓ ↦ by
        by_cases hpb : p ∈ Metric.ball z R
        · exact Or.inl (Or.inr hpb)
        · rcases hcovAB (Or.inl ⟨hpΓ, hpb⟩) with hpA | hpB
          · exact Or.inl (Or.inl hpA)
          · have hp_not_S : p ∉ Metric.sphere z R :=
              fun hS ↦ Set.disjoint_left.mp hdj (Or.inr hS) ⟨hSA hS, hpB⟩
            exact Or.inr ⟨hpB, fun hcb ↦ (lt_or_eq_of_le (mem_closedBall.mp hcb)).elim
              (fun hlt ↦ hpb (mem_ball.mpr hlt)) (fun heq ↦ hp_not_S (mem_sphere.mpr heq))⟩
      obtain ⟨p, hpΓ, hpU', hpV'⟩ := hΓ.isPreconnected (A ∪ Metric.ball z R)
        (B \ Metric.closedBall z R) (hAo.union isOpen_ball) (hBo.sdiff isClosed_closedBall)
        hcovΓ ⟨z, hz, Or.inr (mem_ball_self hR)⟩ ⟨q, hq_out.1, hqB, hq_out.2⟩
      rcases hpU' with hpA | hpb
      · exact Set.disjoint_left.mp hdj (Or.inl ⟨hpΓ, fun h ↦ hpV'.2 (ball_subset_closedBall h)⟩)
          ⟨hpA, hpV'.1⟩
      · exact hpV'.2 (ball_subset_closedBall hpb)
  have hdj : Disjoint Γ' (U ∩ V) := Set.disjoint_iff.mpr fun x hx ↦ hdisj ⟨x, hx⟩
  have hS_split : Metric.sphere z R ⊆ U ∨ Metric.sphere z R ⊆ V :=
    by_contra fun hnot ↦ by
      rw [not_or, not_subset, not_subset] at hnot
      obtain ⟨⟨x, hxS, hxU⟩, ⟨y, hyS, hyV⟩⟩ := hnot
      have hxV : x ∈ V := (hcov (Or.inr hxS)).resolve_left hxU
      have hyU : y ∈ U := (hcov (Or.inr hyS)).resolve_right hyV
      obtain ⟨w, hwS, hwUV⟩ := hS_conn.isPreconnected U V hUo hVo
        (subset_union_right.trans hcov) ⟨y, hyS, hyU⟩ ⟨x, hxS, hxV⟩
      exact hdisj ⟨w, Or.inr hwS, hwUV⟩
  rcases hS_split with hSU | hSV
  · exact hstep hUo hVo hcov hdj hSU hV
  · exact hstep hVo hUo (union_comm U V ▸ hcov) (by rwa [inter_comm]) hSV hU

end AuxMath

/-! ### Unified binary subtree growth engine outside `Metric.cthickening (2 * A * r) E` -/

section Engine

private structure ConvCtx (E Γ : CSet2) (r A : ℝ) (z : Pt2) : Prop where
  e_ne : E.Nonempty
  e_comp : IsCompact E
  r_pos : 0 < r
  a_ge : 64 ≤ A
  tree : IsRectifiableTree Γ
  cov_e : E ⊆ Metric.cthickening r Γ
  z_mem : z ∈ Γ \ Metric.cthickening (2 * A * r) E
  no_loose : ¬ ∃ T, IsLooseBranch Γ T ∧ IsNonCovering E r T
  limb_le : ∀ {x y : Pt2}, x ∈ Γ → y ∈ Γ → x ≠ y →
    directedOpenArc Γ x y ⊆ Γ \ Metric.cthickening (6 * r) E →
    (∀ w ∈ directedOpenArc Γ x y, ¬ IsBranchPoint Γ z w) →
    (μH[1] (directedOpenArc Γ x y)).toReal ≤ 4 * r
  fin_bp : {x ∈ Γ \ Metric.cthickening (6 * r) E | IsBranchPoint Γ z x}.Finite
  bp_iff : ∀ {x : Pt2}, x ∈ Γ \ Metric.cthickening (6 * r) E →
    (IsBranchPoint Γ z x ↔ IsTopBranchPoint Γ z x)
  two_comp : ∀ {x : Pt2}, x ∈ Γ \ Metric.cthickening (6 * r) E →
    2 ≤ ENat.card (ConnectedComponents ↥(Γ \ {x}))

private lemma convCtx_cthickening {E Γ : CSet2} {r A : ℝ} {z : Pt2} (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hE_path : IsPathConnected E) (hr : 0 < r) (hA : 64 ≤ A)
    (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ)
    (hz : z ∈ Γ \ Metric.cthickening (2 * A * r) E) : ConvCtx E Γ r A z :=
  ⟨hE_ne, hE, hr, hA, isRectifiableTree_of_isMaxDistMinimizer_cthickening hE_ne hE hr hΓ,
    (self_subset_cthickening E).trans hΓ.subset_cthickening, hz,
    no_nonCovering_looseBranch_cthickening hE_ne hE hr hΓ,
    fun hx hy hxy hsub hno ↦
      hausdorffMeasure_directedOpenArc_le_four_mul_cthickening hE_ne hE hE_path hr hΓ hx hy hxy
        hsub hno,
    finite_branchPoints_diff_cthickening hE_ne hE hr hΓ z,
    fun hx ↦ isBranchPoint_iff_isTopBranchPoint_cthickening hE_ne hE hr hΓ hx,
    fun hx ↦ two_le_enatCard_connectedComponents_cthickening hE_ne hE hr hΓ hx⟩

private lemma convCtx_unthickened {E Γ : CSet2} {r A : ℝ} {z : Pt2} (hE_ne : E.Nonempty)
    (hE : IsCompact E) (hE_path : IsPathConnected E)
    (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) (hr : 0 < r) (hA : 64 ≤ A)
    (hΓ : IsMaxDistMinimizer E r Γ) (hz : z ∈ Γ \ Metric.cthickening (2 * A * r) E) :
    ConvCtx E Γ r A z :=
  ⟨hE_ne, hE, hr, hA, (isRectifiableTree_of_not_exists_isRectifiableCurve_subset hE hno hΓ).2,
    hΓ.subset_cthickening, hz, no_nonCovering_looseBranch_of_isMaxDistMinimizer hE hno hr hΓ,
    fun hx hy hxy hsub hno_br ↦
      hausdorffMeasure_directedOpenArc_le_four_mul_of_isMaxDistMinimizer hE_ne hE hE_path hno hr hΓ
        hx hy hxy hsub hno_br,
    finite_branchPoints_diff_cthickening_of_isMaxDistMinimizer hE_ne hE hno hr hΓ z,
    fun hx ↦ isBranchPoint_iff_isTopBranchPoint_of_isMaxDistMinimizer hE_ne hE hno hr hΓ hx,
    fun hx ↦ two_le_enatCard_connectedComponents_of_isMaxDistMinimizer hE_ne hE hno hr hΓ hx⟩

private lemma ConvCtx.closedBall_disjoint_cthickening_six {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {q : Pt2} (hq : q ∈ Metric.closedBall z (A * r)) :
    q ∉ Metric.cthickening (6 * r) E := by
  have hr := c.r_pos; have hA := c.a_ge
  have hz_inf : 2 * A * r < infDist z E :=
    not_le.mp ((TauCeti.mem_cthickening_iff_infDist_le c.e_ne (by positivity)).not.mp c.z_mem.2)
  intro hqE
  have hq_inf := (TauCeti.mem_cthickening_iff_infDist_le c.e_ne (by positivity)).mp hqE
  have hzq : dist z q ≤ A * r := dist_comm q z ▸ mem_closedBall.mp hq
  have htri := infDist_le_infDist_add_dist (x := z) (y := q) (s := E)
  nlinarith

private lemma ConvCtx.closedBall_disjoint_cthickening_two {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {q : Pt2} (hq : q ∈ Metric.closedBall z (A * r)) :
    q ∉ Metric.cthickening (2 * r) E := fun h ↦
  c.closedBall_disjoint_cthickening_six hq
    (cthickening_mono (by linarith [c.r_pos]) E h)

private lemma ConvCtx.exists_cov_outside_closedBall {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) : ∃ p ∈ Γ, p ∈ Metric.cthickening (2 * r) E ∧ A * r < dist p z := by
  have hr := c.r_pos; obtain ⟨y₀, hy₀⟩ := c.e_ne
  obtain ⟨p, hpΓ, hyp⟩ := (cthickening_eq_setOf_exists_dist_le c.tree.isCompact hr.le ▸ c.cov_e)
    hy₀
  have hpE : p ∈ Metric.cthickening (2 * r) E :=
    mem_cthickening_of_dist_le p y₀ (2 * r) E hy₀ ((dist_comm p y₀ ▸ hyp).trans (by linarith))
  exact ⟨p, hpΓ, hpE, lt_of_not_ge fun hle ↦
    c.closedBall_disjoint_cthickening_two (mem_closedBall.mpr hle) hpE⟩

private noncomputable def starCore (Γ : CSet2) (z : Pt2) (R : ℝ) : CSet2 :=
  {p ∈ Γ | treeArc Γ z p ⊆ Metric.ball z R}

private lemma ConvCtx.z_mem_starCore {E Γ : CSet2} {r A : ℝ} {z : Pt2} (c : ConvCtx E Γ r A z) :
    z ∈ starCore Γ z (A * r) := by
  refine ⟨c.z_mem.1, ?_⟩
  rw [IsRectifiableTree.treeArc_self c.z_mem.1, singleton_subset_iff]
  exact mem_ball_self (by nlinarith [c.r_pos, c.a_ge])

private lemma treeArc_subset_of_mem {Γ : CSet2} (hTree : IsRectifiableTree Γ) {a b p : Pt2}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hp : p ∈ treeArc Γ a b) : treeArc Γ a p ⊆ treeArc Γ a b :=
  (hTree.treeArc_eq_union_of_mem ha hb hp).1 ▸ subset_union_left

private lemma treeArc_subset_union_of_mem_left {Γ : CSet2} (hTree : IsRectifiableTree Γ)
    {z a b : Pt2} (hz : z ∈ Γ) (ha : a ∈ Γ) (hb : b ∈ Γ) :
    treeArc Γ a b ⊆ treeArc Γ z a ∪ treeArc Γ z b := fun u hu ↦ by
  obtain ⟨g, hg_mem, hgab⟩ := hTree.exists_gate_on_isRectifiableCurve
    (hTree.treeArc_subset hz ha) (hTree.isRectifiableCurve_treeArc hz ha) hb
  have hgΓ := hTree.treeArc_subset hz ha hg_mem
  have hsplit_za := (hTree.treeArc_eq_union_of_mem hz ha hg_mem).1
  have hag : treeArc Γ a g ∩ treeArc Γ g b = {g} := by
    ext y; refine ⟨fun ⟨hy1, hy2⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hy_za : y ∈ treeArc Γ z a := hsplit_za ▸ Or.inr (hTree.treeArc_comm a g ▸ hy1)
      exact hgab ▸ ⟨hTree.treeArc_comm b g ▸ hy2, hy_za⟩
    · rw [mem_singleton_iff.mp hy]
      exact ⟨hTree.right_mem_treeArc ha hgΓ, hTree.left_mem_treeArc hgΓ hb⟩
  have hab_eq := (hTree.treeArc_eq_union_of_inter_eq_singleton ha hgΓ hb hag).1
  rcases hab_eq ▸ hu with hu1 | hu2
  · exact Or.inl (hsplit_za ▸ Or.inr (hTree.treeArc_comm a g ▸ hu1))
  · have hzg_in_zb : treeArc Γ z g ∩ treeArc Γ g b = {g} := by
      ext y; refine ⟨fun ⟨hy1, hy2⟩ ↦ ?_, fun hy ↦ ?_⟩
      · exact hgab ▸ ⟨hTree.treeArc_comm b g ▸ hy2, hsplit_za ▸ Or.inl hy1⟩
      · rw [mem_singleton_iff.mp hy]
        exact ⟨hTree.right_mem_treeArc hz hgΓ, hTree.left_mem_treeArc hgΓ hb⟩
    exact Or.inr ((hTree.treeArc_eq_union_of_inter_eq_singleton hz hgΓ hb hzg_in_zb).1 ▸ Or.inr hu2)

private lemma ConvCtx.starCore_arc_subset {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v q : Pt2} (hv : v ∈ starCore Γ z (A * r))
    (hq : q ∈ starCore Γ z (A * r)) (w : Pt2) (hw : w ∈ treeArc Γ v q) :
    w ∈ starCore Γ z (A * r) := by
  have hz := c.z_mem.1
  have hwΓ := c.tree.treeArc_subset hv.1 hq.1 hw
  refine ⟨hwΓ, fun u hu ↦ ?_⟩
  rcases treeArc_subset_union_of_mem_left c.tree hz hv.1 hq.1 hw with hw_zv | hw_zq
  · exact hv.2 (treeArc_subset_of_mem c.tree hz hv.1 hw_zv hu)
  · exact hq.2 (treeArc_subset_of_mem c.tree hz hq.1 hw_zq hu)

private lemma ConvCtx.treeArc_subset_ball_of_subpath {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v q : Pt2} (hv : v ∈ starCore Γ z (A * r))
    (hq : q ∈ Γ) (hvq_open : ∀ u ∈ directedOpenArc Γ v q, u ∈ Metric.ball z (A * r)) :
    treeArc Γ v q \ {q} ⊆ starCore Γ z (A * r) := by
  have hz := c.z_mem.1; rintro u ⟨hu, huq⟩
  have huΓ := c.tree.treeArc_subset hv.1 hq hu
  refine ⟨huΓ, fun y hy ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact hv.2 hy
  · have hy' : y ∈ treeArc Γ u z := c.tree.treeArc_comm z u ▸ hy
    have hsub2 :=
      treeArc_subset_union_of_mem_left c.tree hv.1 hz huΓ (c.tree.treeArc_comm u z ▸ hy')
    rcases hsub2 with hy_vz | hy_vu
    · exact hv.2 (c.tree.treeArc_comm v z ▸ hy_vz)
    · have hvu_sub : treeArc Γ v u ⊆ treeArc Γ v q := treeArc_subset_of_mem c.tree hv.1 hq hu
      have hy_vq := hvu_sub hy_vu
      by_cases hyv : y = v
      · subst hyv; exact hv.2 (c.tree.right_mem_treeArc hz hv.1)
      · by_cases hyq : y = q
        · exfalso
          have h1 := treeArc_subset_of_mem c.tree hv.1 hq hu
          have h2 := treeArc_subset_of_mem c.tree hv.1 huΓ (hyq ▸ hy_vu)
          have heq := Subset.antisymm h1 h2
          rcases eq_or_ne v q with rfl | hvq_ne
          · exact huq (mem_singleton_iff.mp (IsRectifiableTree.treeArc_self hv.1 ▸ hu))
          · obtain ⟨α₁, hα₁, _, hα₁_eq⟩ :=
              c.tree.exists_injective_path_treeArc hv.1 huΓ (Ne.symm huv)
            obtain ⟨α₂, hα₂, _, hα₂_eq⟩ := c.tree.exists_injective_path_treeArc hv.1 hq hvq_ne
            rcases Path.endpoints_eq_or_swap_of_range_eq hα₁ hα₂
                (hα₁_eq.symm.trans (heq.trans hα₂_eq)) with ⟨_, hqu_eq⟩ | ⟨hvq_eq, _⟩
            · exact huq hqu_eq
            · exact hvq_ne hvq_eq
        · exact hvq_open y (mem_directedOpenArc_iff.mpr ⟨hy_vq, hyv, hyq⟩)

private lemma ConvCtx.exists_downward_components {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v : Pt2} (hv : v ∈ starCore Γ z (A * r))
    (hbr : IsBranchPoint Γ z v) :
    ∃ w₁ ∈ Γ \ {v}, ∃ w₂ ∈ Γ \ {v},
      connectedComponentIn (Γ \ {v}) w₁ ≠ connectedComponentIn (Γ \ {v}) w₂ ∧
      (v ≠ z → z ∉ connectedComponentIn (Γ \ {v}) w₁ ∧
        z ∉ connectedComponentIn (Γ \ {v}) w₂) := by
  have hv_ball : v ∈ Metric.ball z (A * r) := hv.2 (c.tree.right_mem_treeArc c.z_mem.1 hv.1)
  have hv_n6 : v ∈ Γ \ Metric.cthickening (6 * r) E :=
    ⟨hv.1, c.closedBall_disjoint_cthickening_six (ball_subset_closedBall hv_ball)⟩
  by_cases hvz : v = z
  · obtain ⟨w₁, hw₁, w₂, hw₂, h12⟩ :=
      two_le_enatCard_connectedComponents_iff.mp (c.two_comp hv_n6)
    exact ⟨w₁, hw₁, w₂, hw₂, h12, fun h ↦ (h hvz).elim⟩
  · have htop : IsTopBranchPoint Γ z v := (c.bp_iff hv_n6).mp hbr
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
      three_le_enatCard_connectedComponents_iff.mp (htop.2.resolve_left hvz)
    let Cz := connectedComponentIn (Γ \ {v}) z
    have hmem_z : ∀ {p}, p ∈ Γ \ {v} → connectedComponentIn (Γ \ {v}) p ≠ Cz → z ∉
        connectedComponentIn (Γ \ {v}) p := fun {p} _ hne hz_in ↦
      hne (connectedComponentIn_eq hz_in)
    by_cases h1z : connectedComponentIn (Γ \ {v}) p₁ = Cz
    · refine ⟨p₂, hp₂, p₃, hp₃, h23, fun _ ↦ ⟨hmem_z hp₂ (h1z ▸ h12.symm),
        hmem_z hp₃ (h1z ▸ h13.symm)⟩⟩
    · by_cases h2z : connectedComponentIn (Γ \ {v}) p₂ = Cz
      · exact ⟨p₁, hp₁, p₃, hp₃, h13, fun _ ↦ ⟨hmem_z hp₁ h1z, hmem_z hp₃ (h2z ▸ h23.symm)⟩⟩
      · exact ⟨p₁, hp₁, p₂, hp₂, h12, fun _ ↦ ⟨hmem_z hp₁ h1z, hmem_z hp₂ h2z⟩⟩

private lemma ConvCtx.exit_sphere_of_component {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v w : Pt2} (hv : v ∈ starCore Γ z (A * r)) (hw : w ∈ Γ \ {v})
    (hz_not : v ≠ z → z ∉ connectedComponentIn (Γ \ {v}) w) :
    ∃ q ∈ connectedComponentIn (Γ \ {v}) w ∩ Metric.sphere z (A * r),
      (∀ u ∈ directedOpenArc Γ v q, u ∈ Metric.ball z (A * r)) ∧
      treeArc Γ v q \ {v} ⊆ connectedComponentIn (Γ \ {v}) w := by
  let C := connectedComponentIn (Γ \ {v}) w
  have hv_not_far : v ∈ Metric.ball z (A * r) := hv.2 (c.tree.right_mem_treeArc c.z_mem.1 hv.1)
  have hC_sub_out : ∃ q_out ∈ insert v C, A * r < dist q_out z := by
    by_cases hvz : v = z
    · subst hvz
      obtain ⟨p, hpΓ, hpE, hp_far⟩ := c.exists_cov_outside_closedBall
      by_cases hex : ∃ u ∈ Γ \ {v}, connectedComponentIn (Γ \ {v}) u ≠ C
      · obtain ⟨u, hu, hne⟩ := hex; by_contra hno; push Not at hno
        exact c.no_loose ⟨insert v C,
          (c.tree.isLooseBranch_insert_connectedComponentIn_sdiff_singleton hv.1 hw hu hne).1,
          isNonCovering_iff.mpr <| Set.disjoint_left.mpr fun q hq hqE ↦
            c.closedBall_disjoint_cthickening_two (mem_closedBall.mpr (hno q hq)) hqE⟩
      · push Not at hex
        have hpv : p ≠ v := fun h ↦ by
          have := mem_ball.mp hv_not_far; rw [dist_self] at this
          rw [h, dist_self] at hp_far; exact (this.trans hp_far).false
        exact ⟨p, Or.inr (hex p ⟨hpΓ, hpv⟩ ▸ mem_connectedComponentIn ⟨hpΓ, hpv⟩), hp_far⟩
    · have hzv : z ∈ Γ \ {v} := ⟨c.z_mem.1, fun h ↦ hvz (mem_singleton_iff.mp h).symm⟩
      have hne_z : connectedComponentIn (Γ \ {v}) z ≠ C := fun h ↦
        hz_not hvz (by
          rw [show connectedComponentIn (Γ \ {v}) w = C from rfl, ← h]
          exact mem_connectedComponentIn hzv)
      by_contra hno; push Not at hno
      exact c.no_loose ⟨insert v C,
        (c.tree.isLooseBranch_insert_connectedComponentIn_sdiff_singleton hv.1 hw hzv hne_z).1,
        isNonCovering_iff.mpr <| Set.disjoint_left.mpr fun q hq hqE ↦
          c.closedBall_disjoint_cthickening_two (mem_closedBall.mpr (hno q hq)) hqE⟩
  obtain ⟨q_out, hq_out_C, hq_out_far⟩ := hC_sub_out
  have hsub_C := c.tree.isSubtree_insert_connectedComponentIn_sdiff_singleton hv.1 hw
  have hT_C := hsub_C.isRectifiableTree c.tree
  have hv_nq : v ≠ q_out := fun h ↦ by
    have hb := mem_ball.mp hv_not_far; rw [h] at hb; exact (hb.trans hq_out_far).false
  obtain ⟨γ, hγ_inj, hγ_in_C, _⟩ :=
    hT_C.exists_injective_path_treeArc (mem_insert v C) hq_out_C hv_nq
  have hF_cl : IsClosed ((Metric.ball z (A * r))ᶜ) := isOpen_ball.isClosed_compl
  have hne_hit : (range γ ∩ (Metric.ball z (A * r))ᶜ).Nonempty :=
    ⟨q_out, γ.target_mem_range, fun h ↦ (mem_ball.mp h).not_gt hq_out_far⟩
  have hv_nF : v ∉ (Metric.ball z (A * r))ᶜ := not_not.mpr hv_not_far
  let τ := γ.firstHit hF_cl hne_hit; let q := γ τ
  have hq_sph : q ∈ Metric.sphere z (A * r) := by
    have hfr := γ.firstHit_mem_frontier hF_cl hne_hit hv_nF
    rwa [frontier_compl, frontier_ball z (by nlinarith [c.r_pos, c.a_ge] : A * r ≠ 0)] at hfr
  have hvq : v ≠ q := fun h ↦ by
    have hball := mem_ball.mp hv_not_far
    rw [h, mem_sphere.mp hq_sph] at hball; exact hball.false
  let α : Path v q := (γ.subpath 0 τ).cast γ.source.symm rfl
  have hα_in_C : range α ⊆ insert v C :=
    (by rintro _ ⟨s, rfl⟩; exact mem_range_self _ : range α ⊆ range γ).trans hγ_in_C
  have hα_inj : Injective α := fun s t hst ↦
    ((Path.injective_subpath_iff hγ_inj 0 τ).mpr
      ((γ.firstHit_pos_iff hF_cl hne_hit).mpr hv_nF).ne) hst
  have heq_vq : treeArc Γ v q = range α :=
    (c.tree.range_eq_treeArc hα_inj (hα_in_C.trans hsub_C.subset)).symm
  have hq_in_C : q ∈ C := (hα_in_C α.target_mem_range).resolve_left hvq.symm
  have hopen_ball : ∀ u ∈ directedOpenArc Γ v q, u ∈ Metric.ball z (A * r) := fun u hu ↦ by
    obtain ⟨s, rfl⟩ : u ∈ range α := heq_vq ▸ hu.1
    exact by_contra fun hu_nb ↦ (mem_directedOpenArc_iff.mp hu).2.2
      (by simp [α, (γ.subpath_zero_firstHit_mem_iff hF_cl hne_hit hv_nF s).mp hu_nb, q])
  have harc_C : treeArc Γ v q \ {v} ⊆ C := fun u ⟨hu, huv⟩ ↦
    (hα_in_C (heq_vq ▸ hu)).resolve_left huv
  exact ⟨q, ⟨hq_in_C, hq_sph⟩, hopen_ball, harc_C⟩

private lemma ConvCtx.exists_first_branch_or_unbranched {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v q : Pt2} (hv : v ∈ starCore Γ z (A * r)) (hqΓ : q ∈ Γ)
    (hvq : v ≠ q) (hopen_ball : ∀ u ∈ directedOpenArc Γ v q, u ∈ Metric.ball z (A * r)) :
    (∀ u ∈ directedOpenArc Γ v q, ¬ IsBranchPoint Γ z u) ∨
    (∃ c' ∈ directedOpenArc Γ v q, IsBranchPoint Γ z c' ∧ c' ∈ starCore Γ z (A * r) ∧
      (∀ u ∈ directedOpenArc Γ v c', ¬ IsBranchPoint Γ z u) ∧
      directedOpenArc Γ v c' ⊆ Γ \ Metric.cthickening (6 * r) E ∧
      (μH[1] (directedOpenArc Γ v c')).toReal ≤ 4 * r) := by
  classical
  by_cases hno : ∀ u ∈ directedOpenArc Γ v q, ¬ IsBranchPoint Γ z u
  · exact Or.inl hno
  · push Not at hno
    let B := (c.fin_bp.toFinset).filter (· ∈ directedOpenArc Γ v q)
    have hB_ne : B.Nonempty := by
      obtain ⟨w, hw_arc, hw_br⟩ := hno
      have hw_n6 : w ∈ Γ \ Metric.cthickening (6 * r) E :=
        ⟨c.tree.treeArc_subset hv.1 hqΓ hw_arc.1,
          c.closedBall_disjoint_cthickening_six (ball_subset_closedBall (hopen_ball w hw_arc))⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨c.fin_bp.mem_toFinset.mpr ⟨hw_n6, hw_br⟩, hw_arc⟩⟩
    obtain ⟨c', hc'_B, hc'_min⟩ := Finset.exists_min_image B
      (fun w ↦ (μH[1] (treeArc Γ v w)).toReal) hB_ne
    have hc'_arc : c' ∈ directedOpenArc Γ v q := (Finset.mem_filter.mp hc'_B).2
    have hc'_br : IsBranchPoint Γ z c' := (c.fin_bp.mem_toFinset.mp
      (Finset.mem_filter.mp hc'_B).1).2
    have hc'_core : c' ∈ starCore Γ z (A * r) :=
      c.treeArc_subset_ball_of_subpath hv hqΓ hopen_ball
        ⟨hc'_arc.1, (mem_directedOpenArc_iff.mp hc'_arc).2.2⟩
    have hc'_vc' : ∀ u ∈ directedOpenArc Γ v c', ¬ IsBranchPoint Γ z u := fun u hu hu_br ↦ by
      have hu_arc_vq : u ∈ directedOpenArc Γ v q := mem_directedOpenArc_iff.mpr
        ⟨treeArc_subset_of_mem c.tree hv.1 hqΓ hc'_arc.1 hu.1,
          (mem_directedOpenArc_iff.mp hu).2.1, fun huq ↦ by
            have h1 := treeArc_subset_of_mem c.tree hv.1 hqΓ hc'_arc.1
            have h2 := treeArc_subset_of_mem c.tree hv.1 hc'_core.1 (huq ▸ hu.1)
            have heq := Subset.antisymm h1 h2
            obtain ⟨α₁, hα₁, _, hα₁_eq⟩ := c.tree.exists_injective_path_treeArc hv.1 hc'_core.1
              (mem_directedOpenArc_iff.mp hc'_arc).2.1.symm
            obtain ⟨α₂, hα₂, _, hα₂_eq⟩ := c.tree.exists_injective_path_treeArc hv.1 hqΓ hvq
            rcases Path.endpoints_eq_or_swap_of_range_eq hα₁ hα₂
                (hα₁_eq.symm.trans (heq.trans hα₂_eq)) with ⟨_, heq2⟩ | ⟨heq1, _⟩
            · exact (mem_directedOpenArc_iff.mp hc'_arc).2.2 heq2
            · exact hvq heq1⟩
      have hu_n6 : u ∈ Γ \ Metric.cthickening (6 * r) E :=
        ⟨c.tree.treeArc_subset hv.1 hc'_core.1 hu.1,
          c.closedBall_disjoint_cthickening_six
            (ball_subset_closedBall (hopen_ball u hu_arc_vq))⟩
      have hu_B : u ∈ B :=
        Finset.mem_filter.mpr ⟨c.fin_bp.mem_toFinset.mpr ⟨hu_n6, hu_br⟩, hu_arc_vq⟩
      have hle := hc'_min u hu_B
      obtain ⟨hsp, hinter⟩ := c.tree.treeArc_eq_union_of_mem hv.1 hc'_core.1 hu.1
      have := nullSingletonClass_hausdorff Pt2 one_pos
      have huΓ : u ∈ Γ := hu_n6.1
      have hm := measure_union_add_inter (treeArc Γ v u)
        (c.tree.isCompact_treeArc huΓ hc'_core.1).isClosed.measurableSet (μ := μH[1])
      rw [← hsp, hinter, measure_singleton, add_zero] at hm
      have hpos : 0 < (μH[1] (treeArc Γ u c')).toReal := by
        have huc' := c.tree.isRectifiableCurve_treeArc huΓ hc'_core.1
        have hne_uc' : u ≠ c' := (mem_directedOpenArc_iff.mp hu).2.2
        have hed := (edist_pos.mpr hne_uc').trans_le (huc'.edist_le_hausdorffMeasure
          (c.tree.left_mem_treeArc huΓ hc'_core.1) (c.tree.right_mem_treeArc huΓ hc'_core.1))
        exact ENNReal.toReal_pos hed.ne' huc'.hausdorffMeasure_ne_top
      have hsum : (μH[1] (treeArc Γ v u)).toReal + (μH[1] (treeArc Γ u c')).toReal =
          (μH[1] (treeArc Γ v c')).toReal := by
        rw [hm, ENNReal.toReal_add
          (c.tree.isRectifiableCurve_treeArc hv.1 huΓ).hausdorffMeasure_ne_top
          (c.tree.isRectifiableCurve_treeArc huΓ hc'_core.1).hausdorffMeasure_ne_top]
      linarith
    have hvc'_sub_n6 : directedOpenArc Γ v c' ⊆ Γ \ Metric.cthickening (6 * r) E := fun u hu ↦
      ⟨c.tree.treeArc_subset hv.1 hc'_core.1 hu.1,
        c.closedBall_disjoint_cthickening_six (ball_subset_closedBall
          ((c.starCore_arc_subset hv hc'_core u hu.1).2
            (c.tree.right_mem_treeArc c.z_mem.1 (c.tree.treeArc_subset hv.1 hc'_core.1 hu.1))))⟩
    have hvc'_le := c.limb_le hv.1 hc'_core.1 (mem_directedOpenArc_iff.mp hc'_arc).2.1.symm
      hvc'_sub_n6 hc'_vc'
    exact Or.inr ⟨c', hc'_arc, hc'_br, hc'_core, hc'_vc', hvc'_sub_n6, hvc'_le⟩

private lemma ConvCtx.treeArc_len_add {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v u w : Pt2} (hv : v ∈ Γ) (hu : u ∈ Γ) (hw : w ∈ Γ)
    (hu_vw : u ∈ treeArc Γ v w) :
    (μH[1] (treeArc Γ v u)).toReal + (μH[1] (treeArc Γ u w)).toReal =
      (μH[1] (treeArc Γ v w)).toReal := by
  obtain ⟨hsp, hinter⟩ := c.tree.treeArc_eq_union_of_mem hv hw hu_vw
  have := nullSingletonClass_hausdorff Pt2 one_pos
  have hm := measure_union_add_inter (treeArc Γ v u)
    (c.tree.isCompact_treeArc hu hw).isClosed.measurableSet (μ := μH[1])
  rw [← hsp, hinter, measure_singleton, add_zero] at hm
  rw [hm, ENNReal.toReal_add (c.tree.isRectifiableCurve_treeArc hv hu).hausdorffMeasure_ne_top
    (c.tree.isRectifiableCurve_treeArc hu hw).hausdorffMeasure_ne_top]

private lemma ConvCtx.subcomponent_subset_of_arc {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {u c' w_u w' : Pt2} (_hu : u ∈ Γ) (hc' : c' ∈ Γ) (_huc' : u ≠ c')
    (hc'_Cu : c' ∈ connectedComponentIn (Γ \ {u}) w_u)
    (hw' : w' ∈ Γ \ {c'}) (hnot_u : u ∉ connectedComponentIn (Γ \ {c'}) w')
    (hz_Cu : u ≠ z → z ∉ connectedComponentIn (Γ \ {u}) w_u) :
    connectedComponentIn (Γ \ {c'}) w' ⊆ connectedComponentIn (Γ \ {u}) w_u ∧
    c' ∉ connectedComponentIn (Γ \ {c'}) w' ∧
    (c' ≠ z → z ∉ connectedComponentIn (Γ \ {c'}) w') := by
  let Cu := connectedComponentIn (Γ \ {u}) w_u
  let C' := connectedComponentIn (Γ \ {c'}) w'
  have hc'u : c' ≠ u := (connectedComponentIn_subset (Γ \ {u}) w_u hc'_Cu).2
  have hsub : C' ⊆ Cu := by
    have heq : connectedComponentIn (Γ \ {u}) c' = Cu := (connectedComponentIn_eq hc'_Cu).symm
    rw [← heq]
    exact (subset_insert c' C').trans <|
      (c.tree.isSubtree_insert_connectedComponentIn_sdiff_singleton
          hc' hw').2.1.isPreconnected.subset_connectedComponentIn (mem_insert c' C')
        fun p hp ↦ (mem_insert_iff.mp hp).elim
          (fun h ↦ h ▸ ⟨hc', hc'u⟩) fun hpC ↦ ⟨(connectedComponentIn_subset _ _ hpC).1,
            fun hpu ↦ hnot_u (hpu ▸ hpC)⟩
  refine ⟨hsub, fun h ↦ (connectedComponentIn_subset (Γ \ {c'}) w' h).2 rfl, fun _ hzC' ↦ ?_⟩
  by_cases huz : u = z
  · subst huz; exact hnot_u hzC'
  · exact hz_Cu huz (hsub hzC')

private lemma ConvCtx.encard_branchPoints_lt_of_sub {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {c' : Pt2} (hc'_core : c' ∈ starCore Γ z (A * r))
    (hc'_br : IsBranchPoint Γ z c') {Csub Csup : CSet2}
    (hsub : Csub ⊆ Csup) (hc'_sup : c' ∈ Csup) (hc'_nsub : c' ∉ Csub)
    {k : ℕ} (hk : ({b ∈ starCore Γ z (A * r) ∩ Csup | IsBranchPoint Γ z b} : Set Pt2).encard ≤ k) :
    ∃ k' < k, ({b ∈ starCore Γ z (A * r) ∩ Csub | IsBranchPoint Γ z b} : Set Pt2).encard ≤ k' := by
  let Ssup := {b ∈ starCore Γ z (A * r) ∩ Csup | IsBranchPoint Γ z b}
  let Ssub := {b ∈ starCore Γ z (A * r) ∩ Csub | IsBranchPoint Γ z b}
  have hS_sub : Ssub ⊆ Ssup \ {c'} := fun b hb ↦
    ⟨⟨⟨hb.1.1, hsub hb.1.2⟩, hb.2⟩, fun hbc ↦ hc'_nsub (hbc ▸ hb.1.2)⟩
  have hc'_Ssup : c' ∈ Ssup := ⟨⟨hc'_core, hc'_sup⟩, hc'_br⟩
  have hSsup_fin : Ssup.Finite := c.fin_bp.subset fun b hb ↦
    ⟨⟨hb.1.1.1, c.closedBall_disjoint_cthickening_six (ball_subset_closedBall
      (hb.1.1.2 (c.tree.right_mem_treeArc c.z_mem.1 hb.1.1.1)))⟩, hb.2⟩
  obtain ⟨n, hn⟩ := (hSsup_fin.subset (sdiff_subset (t := {c'}))).exists_encard_eq_coe
  have hlt2 : (Ssup \ {c'}).encard < Ssup.encard :=
    calc (Ssup \ {c'}).encard
        < (insert c' (Ssup \ {c'})).encard := by
          rw [encard_insert_of_notMem (fun (h : c' ∈ Ssup \ {c'}) ↦ h.2 rfl), hn]
          exact_mod_cast Nat.lt_succ_self n
      _ = Ssup.encard :=
        congrArg Set.encard (insert_sdiff_singleton.trans (insert_eq_of_mem hc'_Ssup))
  have hcard_lt_k : Ssub.encard < (k : ℕ∞) := ((encard_le_encard hS_sub).trans_lt hlt2).trans_le hk
  obtain ⟨m, hm⟩ := (hSsup_fin.subset (hS_sub.trans sdiff_subset)).exists_encard_eq_coe
  exact ⟨m, by rw [hm] at hcard_lt_k; exact_mod_cast hcard_lt_k, hm.le⟩

private lemma ConvCtx.notMem_component_of_arc_from_z {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) {v w : Pt2} (hv : v ∈ Γ) (_hw : w ∈ Γ \ {v})
    (hzn : v ≠ z → z ∉ connectedComponentIn (Γ \ {v}) w) :
    ∀ p ∈ treeArc Γ z v, p ≠ v → p ∉ connectedComponentIn (Γ \ {v}) w := by
  intro p hp hpv hpC
  rcases eq_or_ne v z with rfl | hvz
  · rw [IsRectifiableTree.treeArc_self hv] at hp; exact hpv hp
  · have h_sub : treeArc Γ z v \ {v} ⊆ Γ \ {v} := fun q ⟨hq, hqv⟩ ↦
      ⟨c.tree.treeArc_subset c.z_mem.1 hv hq, hqv⟩
    obtain ⟨α, hα_inj, _, hα_eq⟩ := c.tree.exists_injective_path_treeArc c.z_mem.1 hv hvz.symm
    have hconn := hα_eq ▸ Path.isConnected_range_sdiff_target hα_inj
    exact hzn hvz (connectedComponentIn_eq hpC ▸ hconn.isPreconnected.subset_connectedComponentIn
      ⟨hp, hpv⟩ h_sub ⟨c.tree.left_mem_treeArc c.z_mem.1 hv, hvz.symm⟩)

private lemma enatCard_le_of_surjective {α β : Type*} {f : α → β} (hf : Surjective f) :
    ENat.card β ≤ ENat.card α := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  exact ENat.card_le_card_of_injective hg.injective

private lemma enatCard_cc_union_two_le {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsConnected A) (hB : IsConnected B) :
    ENat.card (ConnectedComponents ↥(A ∪ B)) ≤ 2 := by
  obtain ⟨a, ha⟩ := hA.nonempty; obtain ⟨b, hb⟩ := hB.nonempty
  refine (enatCard_le_of_surjective (f := fun i : Fin 2 ↦
    if i.1 = 0 then (↑(⟨a, Or.inl ha⟩ : ↥(A ∪ B)) : ConnectedComponents ↥(A ∪ B))
    else ↑(⟨b, Or.inr hb⟩ : ↥(A ∪ B))) fun c ↦ ?_).trans_eq (by simp)
  obtain ⟨⟨p, hp | hp⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  · exact ⟨0, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (Or.inl ha) (Or.inl hp)
      ).mpr (connectedComponentIn_eq (hA.isPreconnected.subset_connectedComponentIn ha
        (subset_union_left (t := B)) hp))⟩
  · exact ⟨1, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (Or.inr hb) (Or.inr hp)
      ).mpr (connectedComponentIn_eq (hB.isPreconnected.subset_connectedComponentIn hb
        (subset_union_right (s := A)) hp))⟩

private lemma enatCard_cc_union_three_le {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hA : IsConnected A) (hB : IsConnected B) (hC : IsConnected C) :
    ENat.card (ConnectedComponents ↥((A ∪ B) ∪ C)) ≤ 3 := by
  obtain ⟨a, ha⟩ := hA.nonempty; obtain ⟨b, hb⟩ := hB.nonempty; obtain ⟨c, hc⟩ := hC.nonempty
  refine (enatCard_le_of_surjective (f := fun i : Fin 3 ↦
    if i.1 = 0 then (↑(⟨a, Or.inl (Or.inl ha)⟩ : ↥((A ∪ B) ∪ C)) : ConnectedComponents _)
    else if i.1 = 1 then ↑(⟨b, Or.inl (Or.inr hb)⟩ : ↥((A ∪ B) ∪ C))
    else ↑(⟨c, Or.inr hc⟩ : ↥((A ∪ B) ∪ C))) fun comp ↦ ?_).trans_eq (by simp)
  obtain ⟨⟨p, (hp | hp) | hp⟩, rfl⟩ := ConnectedComponents.surjective_coe comp
  · exact ⟨0, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (Or.inl (Or.inl ha))
      (Or.inl (Or.inl hp))).mpr (connectedComponentIn_eq
        (hA.isPreconnected.subset_connectedComponentIn ha
          ((subset_union_left (t := B)).trans (subset_union_left (t := C))) hp))⟩
  · exact ⟨1, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (Or.inl (Or.inr hb))
      (Or.inl (Or.inr hp))).mpr (connectedComponentIn_eq
        (hB.isPreconnected.subset_connectedComponentIn hb
          ((subset_union_right (s := A)).trans (subset_union_left (t := C))) hp))⟩
  · exact ⟨2, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (Or.inr hc) (Or.inr hp)
      ).mpr (connectedComponentIn_eq (hC.isPreconnected.subset_connectedComponentIn hc
        (subset_union_right (s := A ∪ B)) hp))⟩

private lemma enatCard_cc_union_le_of_inter {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsConnected B) (hAB : (A ∩ B).Nonempty) :
    ENat.card (ConnectedComponents ↥(A ∪ B)) ≤ ENat.card (ConnectedComponents ↥A) := by
  classical
  obtain ⟨p₀, hp₀A, hp₀B⟩ := hAB
  let rep : ConnectedComponents ↥(A ∪ B) → ↥(A ∪ B) :=
    fun c ↦ (ConnectedComponents.surjective_coe c).choose
  let q : ConnectedComponents ↥(A ∪ B) → ↥A := fun c ↦
    if h : (rep c).1 ∈ A then ⟨(rep c).1, h⟩ else ⟨p₀, hp₀A⟩
  have hcc : ∀ c, connectedComponentIn (A ∪ B) (q c).1 = connectedComponentIn (A ∪ B) (rep c).1 :=
    fun c ↦ by
      dsimp only [q]; split_ifs with h
      · rfl
      · exact connectedComponentIn_eq (hB.isPreconnected.subset_connectedComponentIn hp₀B
          (subset_union_right (s := A)) ((rep c).2.resolve_left h))
  refine ENat.card_le_card_of_injective (f := fun c ↦ (↑(q c) : ConnectedComponents ↥A))
    fun c₁ c₂ hq ↦ ?_
  have hqA := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (q c₁).2 (q c₂).2).mp hq
  have hmem : (q c₂).1 ∈ connectedComponentIn (A ∪ B) (q c₁).1 :=
    connectedComponentIn_mono (q c₁).1 subset_union_left (hqA ▸ mem_connectedComponentIn (q c₂).2)
  have hcc12 := (hcc c₁).symm.trans ((connectedComponentIn_eq hmem).trans (hcc c₂))
  rw [← (ConnectedComponents.surjective_coe c₁).choose_spec,
    ← (ConnectedComponents.surjective_coe c₂).choose_spec]
  exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (rep c₁).2 (rep c₂).2).mpr hcc12

private lemma union_sdiff_singleton_of_notMem {X : Type*} {A B : Set X} {x : X} (hxB : x ∉ B) :
    (A ∪ B) \ {x} = (A \ {x}) ∪ B := by
  ext p; simp only [Set.mem_sdiff, mem_union, mem_singleton_iff]
  exact ⟨fun ⟨h, hx⟩ ↦ h.elim (fun h ↦ Or.inl ⟨h, hx⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨h, hx⟩ ↦ ⟨Or.inl h, hx⟩) fun h ↦ ⟨Or.inr h, fun e ↦ hxB (e ▸ h)⟩⟩

private lemma enatCard_cc_sdiff_union_le {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
    (hB : IsConnected B) (hxB : x ∉ B) {p : X} (hpA : p ∈ A) (hpx : p ≠ x) (hpB : p ∈ B) :
    ENat.card (ConnectedComponents ↥((A ∪ B) \ {x})) ≤ ENat.card (ConnectedComponents ↥(A \ {x})) :=
  union_sdiff_singleton_of_notMem hxB ▸
    enatCard_cc_union_le_of_inter hB ⟨p, ⟨hpA, hpx⟩, hpB⟩

private lemma enatCard_cc_sdiff_union_three {X : Type*} [TopologicalSpace X] {A B C : Set X}
    {c' : X} (hA : IsConnected A) (hB : IsConnected B) (hC : IsConnected C)
    (hcA : c' ∈ A) (hcB : c' ∈ B) (hcC : c' ∈ C)
    (hAB : A ∩ B ⊆ {c'}) (hAC : A ∩ C ⊆ {c'}) (hBC : B ∩ C ⊆ {c'})
    (hAc : IsConnected (A \ {c'})) (hBc : IsConnected (B \ {c'})) (hCc : IsConnected (C \ {c'}))
    (hAv : ∀ x ∈ A, x ≠ c' → ENat.card (ConnectedComponents ↥(A \ {x})) ≤ 3)
    (hBv : ∀ x ∈ B, x ≠ c' → ENat.card (ConnectedComponents ↥(B \ {x})) ≤ 3)
    (hCv : ∀ x ∈ C, x ≠ c' → ENat.card (ConnectedComponents ↥(C \ {x})) ≤ 3)
    {x : X} (hx : x ∈ (A ∪ B) ∪ C) :
    ENat.card (ConnectedComponents ↥(((A ∪ B) ∪ C) \ {x})) ≤ 3 := by
  by_cases hxc : x = c'
  · subst hxc
    have heq : ((A ∪ B) ∪ C) \ {x} = ((A \ {x}) ∪ (B \ {x})) ∪ (C \ {x}) := by
      simp only [union_sdiff_distrib]
    exact heq ▸ enatCard_cc_union_three_le hAc hBc hCc
  · rcases hx with (hxA | hxB) | hxC
    · have hxBC : x ∉ B ∪ C := not_or.mpr ⟨fun h ↦ hxc (hAB ⟨hxA, h⟩), fun h ↦ hxc (hAC ⟨hxA, h⟩)⟩
      rw [union_assoc]
      exact (enatCard_cc_sdiff_union_le (IsConnected.union ⟨c', hcB, hcC⟩ hB hC)
        hxBC hcA (Ne.symm hxc) (Or.inl hcB)).trans (hAv x hxA hxc)
    · have hxAC : x ∉ A ∪ C := not_or.mpr ⟨fun h ↦ hxc (hAB ⟨h, hxB⟩), fun h ↦ hxc (hBC ⟨hxB, h⟩)⟩
      rw [union_comm A B, union_assoc]
      exact (enatCard_cc_sdiff_union_le (IsConnected.union ⟨c', hcA, hcC⟩ hA hC)
        hxAC hcB (Ne.symm hxc) (Or.inr hcC)).trans (hBv x hxB hxc)
    · have hxAB : x ∉ A ∪ B := not_or.mpr ⟨fun h ↦ hxc (hAC ⟨h, hxC⟩), fun h ↦ hxc (hBC ⟨h, hxC⟩)⟩
      rw [union_comm (A ∪ B) C]
      exact (enatCard_cc_sdiff_union_le (IsConnected.union ⟨c', hcA, hcB⟩ hA hB)
        hxAB hcC (Ne.symm hxc) (Or.inr hcB)).trans (hCv x hxC hxc)

private lemma isConnected_treeArc_sdiff_right {Γ : CSet2} (hΓ : IsRectifiableTree Γ)
    {a b : Pt2} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) : IsConnected (treeArc Γ a b \ {b}) := by
  obtain ⟨α, hα_inj, _, hα_eq⟩ := hΓ.exists_injective_path_treeArc ha hb hab
  exact hα_eq ▸ Path.isConnected_range_sdiff_target hα_inj

private lemma isConnected_treeArc_sdiff_left {Γ : CSet2} (hΓ : IsRectifiableTree Γ)
    {a b : Pt2} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) : IsConnected (treeArc Γ a b \ {a}) := by
  rw [hΓ.treeArc_comm a b]; exact isConnected_treeArc_sdiff_right hΓ hb ha hab.symm

private lemma enatCard_treeArc_sdiff_le_two {Γ : CSet2} (hΓ : IsRectifiableTree Γ)
    {a b x : Pt2} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) (hx : x ∈ treeArc Γ a b) :
    ENat.card (ConnectedComponents ↥(treeArc Γ a b \ {x})) ≤ 2 := by
  by_cases hxa : x = a
  · subst hxa; have h := isConnected_treeArc_sdiff_left hΓ ha hb hab
    have h2 := enatCard_cc_union_two_le h h; rwa [union_self] at h2
  · by_cases hxb : x = b
    · subst hxb; have h := isConnected_treeArc_sdiff_right hΓ ha hb hab
      have h2 := enatCard_cc_union_two_le h h; rwa [union_self] at h2
    · obtain ⟨α, hα_inj, _, hα_eq⟩ := hΓ.exists_injective_path_treeArc ha hb hab
      obtain ⟨t₀, rfl⟩ := hα_eq ▸ hx
      have ht0 : (0 : I) < t₀ := lt_of_le_of_ne t₀.2.1 (fun h ↦ hxa (by rw [← h, α.source]))
      have ht1 : t₀ < (1 : I) := lt_of_le_of_ne t₀.2.2 (fun h ↦ hxb (by rw [h, α.target]))
      have hA : IsConnected (α '' Set.Ico (0 : I) t₀) :=
        IsConnected.image (s := Set.Ico (0 : I) t₀) ⟨⟨0, le_rfl, ht0⟩, isPreconnected_Ico⟩
          α α.continuous.continuousOn
      have hB : IsConnected (α '' Set.Ioc t₀ (1 : I)) :=
        IsConnected.image (s := Set.Ioc t₀ (1 : I)) ⟨⟨1, ht1, le_rfl⟩, isPreconnected_Ioc⟩
          α α.continuous.continuousOn
      have heq : treeArc Γ a b \ {α t₀} =
          (α '' Set.Ico (0 : I) t₀) ∪ (α '' Set.Ioc t₀ (1 : I)) := by
        rw [hα_eq]; ext p; constructor
        · rintro ⟨⟨t, rfl⟩, hpt⟩
          rcases lt_or_gt_of_ne (fun h ↦ hpt (congrArg α h)) with hlt | hgt
          · exact Or.inl ⟨t, ⟨t.2.1, hlt⟩, rfl⟩
          · exact Or.inr ⟨t, ⟨hgt, t.2.2⟩, rfl⟩
        · rintro (⟨t, ⟨_, hlt⟩, rfl⟩ | ⟨t, ⟨hgt, _⟩, rfl⟩)
          · exact ⟨⟨t, rfl⟩, fun h ↦ hlt.ne (hα_inj h)⟩
          · exact ⟨⟨t, rfl⟩, fun h ↦ hgt.ne' (hα_inj h)⟩
      rw [heq]; exact enatCard_cc_union_two_le hA hB

private lemma ConvCtx.subtree_of_component {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) :
    ∀ (m : ℕ) {v w : Pt2}, v ∈ starCore Γ z (A * r) → IsBranchPoint Γ z v → w ∈ Γ \ {v} →
      (v ≠ z → z ∉ connectedComponentIn (Γ \ {v}) w) →
      ({b ∈ starCore Γ z (A * r) ∩ connectedComponentIn (Γ \ {v}) w | IsBranchPoint Γ z b} :
        Set Pt2).encard ≤ m →
      ∃ T_br : CSet2,
        T_br ⊆ (insert v (connectedComponentIn (Γ \ {v}) w)) ∩ Metric.closedBall z (A * r) ∧
        IsRectifiableCurve T_br ∧ v ∈ T_br ∧ (∃ q ∈ T_br, q ∈ Metric.sphere z (A * r)) ∧
        (T_br ∩ Metric.sphere z (A * r)).Finite ∧
        (((2 : ℝ) ^ ((A * r - dist v z) / (8 * r)) - 1) * (4 * r) ≤ (μH[1] T_br).toReal) ∧
        IsConnected (T_br \ {v}) ∧
        (∀ x ∈ T_br, x ≠ v → ENat.card (ConnectedComponents ↥(T_br \ {x})) ≤ 3) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v w hv hv_br hw hzn hcard
    have hr := c.r_pos; have hA := c.a_ge
    let D := A * r - dist v z
    have hv_ball : v ∈ Metric.ball z (A * r) := hv.2 (c.tree.right_mem_treeArc c.z_mem.1 hv.1)
    have hD_pos : 0 < D := sub_pos.mpr (mem_ball.mp hv_ball)
    have hstep : ∀ (k : ℕ) {u w_u : Pt2}, u ∈ starCore Γ z (A * r) → IsBranchPoint Γ z u →
        treeArc Γ v u ⊆ insert v (connectedComponentIn (Γ \ {v}) w) →
        u ∈ insert v (connectedComponentIn (Γ \ {v}) w) →
        (∀ p ∈ treeArc Γ z u, p ≠ u → p ∉ connectedComponentIn (Γ \ {u}) w_u) →
        (∀ p ∈ treeArc Γ v u, p ≠ u → p ∉ connectedComponentIn (Γ \ {u}) w_u) →
        (μH[1] (treeArc Γ v u)).toReal ≤ 4 * r → w_u ∈ Γ \ {u} →
        connectedComponentIn (Γ \ {u}) w_u ⊆ connectedComponentIn (Γ \ {v}) w →
        (u ≠ z → z ∉ connectedComponentIn (Γ \ {u}) w_u) →
        ({b ∈ starCore Γ z (A * r) ∩ connectedComponentIn (Γ \ {u}) w_u | IsBranchPoint Γ z b} :
          Set Pt2).encard ≤ k → k ≤ m →
        ∃ T_br : CSet2,
          T_br ⊆ (insert v (connectedComponentIn (Γ \ {v}) w)) ∩ Metric.closedBall z (A * r) ∧
          IsRectifiableCurve T_br ∧ v ∈ T_br ∧ (∃ q ∈ T_br, q ∈ Metric.sphere z (A * r)) ∧
          (T_br ∩ Metric.sphere z (A * r)).Finite ∧
          (((2 : ℝ) ^ (D / (8 * r)) - 1) * (4 * r) ≤ (μH[1] T_br).toReal) ∧
          IsConnected (T_br \ {v}) ∧
          (∀ x ∈ T_br, x ≠ v → ENat.card (ConnectedComponents ↥(T_br \ {x})) ≤ 3) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro u w_u hu hu_br hvu_sub hu_in hzu_disj hvu_disj hvu_le hwu hCu_sub hzu_n hcard_u hkm
        obtain ⟨q, ⟨hq_Cu, hq_sph⟩, hopen_ball, harc_Cu⟩ :=
          c.exit_sphere_of_component hu hwu hzu_n
        have hqΓ : q ∈ Γ := (connectedComponentIn_subset _ _ hq_Cu).1
        have huq : u ≠ q := fun h ↦ by
          have hball := mem_ball.mp (hu.2 (c.tree.right_mem_treeArc c.z_mem.1 hu.1))
          rw [h, mem_sphere.mp hq_sph] at hball; exact hball.false
        rcases c.exists_first_branch_or_unbranched hu hqΓ huq hopen_ball with hno_br |
          ⟨c', hc'_arc, hc'_br, hc'_core, _, _, hc'_le⟩
        · have huq_n6 : directedOpenArc Γ u q ⊆ Γ \ Metric.cthickening (6 * r) E := fun p hp ↦
            ⟨c.tree.treeArc_subset hu.1 hqΓ hp.1,
              c.closedBall_disjoint_cthickening_six (ball_subset_closedBall (hopen_ball p hp))⟩
          have huq_le : (μH[1] (directedOpenArc Γ u q)).toReal ≤ 4 * r :=
            c.limb_le hu.1 hqΓ huq huq_n6 hno_br
          have hT_sub : treeArc Γ v u ∪ treeArc Γ u q ⊆
              (insert v (connectedComponentIn (Γ \ {v}) w)) ∩ Metric.closedBall z (A * r) := by
            refine union_subset (subset_inter hvu_sub fun p hp ↦ ?_)
              (subset_inter (fun p hp ↦ ?_) fun p hp ↦ ?_)
            · have hpc := c.starCore_arc_subset hv hu p hp
              exact ball_subset_closedBall (hpc.2 (c.tree.right_mem_treeArc c.z_mem.1 hpc.1))
            · by_cases hpu : p = u
              · exact hpu ▸ hu_in
              · exact Or.inr (hCu_sub (harc_Cu ⟨hp, hpu⟩))
            · by_cases hpq : p = q
              · exact hpq ▸ sphere_subset_closedBall hq_sph
              · by_cases hpu : p = u
                · exact hpu ▸ ball_subset_closedBall
                    (hu.2 (c.tree.right_mem_treeArc c.z_mem.1 hu.1))
                · exact ball_subset_closedBall
                    (hopen_ball p (mem_directedOpenArc_iff.mpr ⟨hp, hpu, hpq⟩))
          have hT_c : IsRectifiableCurve (treeArc Γ v u ∪ treeArc Γ u q) :=
            (c.tree.isRectifiableCurve_treeArc hv.1 hu.1).union
              (c.tree.isRectifiableCurve_treeArc hu.1 hqΓ)
              ⟨u, c.tree.right_mem_treeArc hv.1 hu.1, c.tree.left_mem_treeArc hu.1 hqΓ⟩
          have hvu_uq : treeArc Γ v u ∩ treeArc Γ u q = {u} := by
            ext p; refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun hp ↦ ?_⟩
            · by_cases hpu : p = u
              · exact mem_singleton_iff.mpr hpu
              · exact (hvu_disj p hp1 hpu (harc_Cu ⟨hp2, hpu⟩)).elim
            · rw [mem_singleton_iff.mp hp]
              exact ⟨c.tree.right_mem_treeArc hv.1 hu.1, c.tree.left_mem_treeArc hu.1 hqΓ⟩
          have hvq_eq : treeArc Γ v q = treeArc Γ v u ∪ treeArc Γ u q :=
            (c.tree.treeArc_eq_union_of_inter_eq_singleton hv.1 hu.1 hqΓ hvu_uq).1
          have hvq_ne : v ≠ q := fun h ↦ by
            have hvb := mem_ball.mp hv_ball
            rw [h, mem_sphere.mp hq_sph] at hvb; exact hvb.false
          have hT_len : (μH[1] (treeArc Γ v q)).toReal ≤
              (μH[1] (treeArc Γ v u ∪ treeArc Γ u q)).toReal := by rw [hvq_eq]
          have hT_meas_le : (μH[1] (treeArc Γ v u ∪ treeArc Γ u q)).toReal ≤
              (μH[1] (treeArc Γ v u)).toReal + (μH[1] (treeArc Γ u q)).toReal := by
            have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨(c.tree.isRectifiableCurve_treeArc hv.1 hu.1).hausdorffMeasure_ne_top,
               (c.tree.isRectifiableCurve_treeArc hu.1 hqΓ).hausdorffMeasure_ne_top⟩)
              (measure_union_le (treeArc Γ v u) (treeArc Γ u q))
            rwa [ENNReal.toReal_add
              (c.tree.isRectifiableCurve_treeArc hv.1 hu.1).hausdorffMeasure_ne_top
              (c.tree.isRectifiableCurve_treeArc hu.1 hqΓ).hausdorffMeasure_ne_top] at hm
          rw [← hausdorffMeasure_directedOpenArc Γ u q] at hT_meas_le
          have hdvq : dist v q ≤ (μH[1] (treeArc Γ v q)).toReal :=
            (c.tree.isRectifiableCurve_treeArc hv.1 hqΓ).dist_le_toReal_hausdorffMeasure
              (c.tree.left_mem_treeArc hv.1 hqΓ) (c.tree.right_mem_treeArc hv.1 hqΓ)
          have htri := dist_triangle z v q
          rw [dist_comm z q, mem_sphere.mp hq_sph, dist_comm z v] at htri
          have hD_le_8r : D ≤ 8 * r := by dsimp [D]; linarith
          have hx_ineq := two_rpow_sub_one_le_of_mem_Icc (div_nonneg hD_pos.le (by positivity))
            ((div_le_one (by positivity)).mpr hD_le_8r)
          have hfD : ((2 : ℝ) ^ (D / (8 * r)) - 1) * (4 * r) ≤ D / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hx_ineq (by positivity : 0 ≤ 4 * r)
            calc ((2 : ℝ) ^ (D / (8 * r)) - 1) * (4 * r)
                ≤ (D / (8 * r)) * (4 * r) := hmul
              _ = D / 2 := by field_simp [hr.ne']; ring
          have hT_sph : ((treeArc Γ v u ∪ treeArc Γ u q) ∩ Metric.sphere z (A * r)).Finite :=
            (finite_singleton q).subset fun p ⟨hp, hps⟩ ↦ by
              by_contra hpq
              have hball : p ∈ Metric.ball z (A * r) := by
                rcases hp with hp_vu | hp_uq
                · have hpc := c.starCore_arc_subset hv hu p hp_vu
                  exact hpc.2 (c.tree.right_mem_treeArc c.z_mem.1 hpc.1)
                · by_cases hpu : p = u
                  · exact hpu ▸ hu.2 (c.tree.right_mem_treeArc c.z_mem.1 hu.1)
                  · exact hopen_ball p (mem_directedOpenArc_iff.mpr ⟨hp_uq, hpu, hpq⟩)
              exact (mem_ball.mp hball).ne (mem_sphere.mp hps)
          exact ⟨treeArc Γ v u ∪ treeArc Γ u q, hT_sub, hT_c,
            Or.inl (c.tree.left_mem_treeArc hv.1 hu.1),
            ⟨q, Or.inr (c.tree.right_mem_treeArc hu.1 hqΓ), hq_sph⟩, hT_sph, by linarith,
            hvq_eq ▸ isConnected_treeArc_sdiff_left c.tree hv.1 hqΓ hvq_ne,
            fun x hx _ ↦ (hvq_eq ▸ enatCard_treeArc_sdiff_le_two c.tree hv.1 hqΓ hvq_ne
              (hvq_eq.symm ▸ hx)).trans (by norm_num)⟩
        · have hsub_uc' : treeArc Γ u c' ⊆ treeArc Γ u q :=
            treeArc_subset_of_mem c.tree hu.1 hqΓ hc'_arc.1
          have hc'_Cu : c' ∈ connectedComponentIn (Γ \ {u}) w_u :=
            harc_Cu ⟨hc'_arc.1, (mem_directedOpenArc_iff.mp hc'_arc).2.1⟩
          have hc'_in_v : c' ∈ insert v (connectedComponentIn (Γ \ {v}) w) :=
            Or.inr (hCu_sub hc'_Cu)
          have huc' : u ≠ c' := (mem_directedOpenArc_iff.mp hc'_arc).2.1.symm
          have hvu_c' : treeArc Γ v u ∩ treeArc Γ u c' = {u} := by
            ext p; refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun hp ↦ ?_⟩
            · by_cases hpu : p = u
              · exact mem_singleton_iff.mpr hpu
              · exact (hvu_disj p hp1 hpu (harc_Cu ⟨hsub_uc' hp2, hpu⟩)).elim
            · rw [mem_singleton_iff.mp hp]
              exact ⟨c.tree.right_mem_treeArc hv.1 hu.1, c.tree.left_mem_treeArc hu.1 hc'_core.1⟩
          have hzu_c' : treeArc Γ z u ∩ treeArc Γ u c' = {u} := by
            ext p; refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun hp ↦ ?_⟩
            · by_cases hpu : p = u
              · exact mem_singleton_iff.mpr hpu
              · exact (hzu_disj p hp1 hpu (harc_Cu ⟨hsub_uc' hp2, hpu⟩)).elim
            · rw [mem_singleton_iff.mp hp]
              exact ⟨c.tree.right_mem_treeArc c.z_mem.1 hu.1,
                c.tree.left_mem_treeArc hu.1 hc'_core.1⟩
          have hvc'_eq := c.tree.treeArc_eq_union_of_inter_eq_singleton hv.1 hu.1 hc'_core.1 hvu_c'
          have hzc'_eq := c.tree.treeArc_eq_union_of_inter_eq_singleton c.z_mem.1 hu.1 hc'_core.1
            hzu_c'
          have hvc'_sub : treeArc Γ v c' ⊆ insert v (connectedComponentIn (Γ \ {v}) w) := by
            rw [hvc'_eq.1]; refine union_subset hvu_sub fun p hp ↦ ?_
            by_cases hpu : p = u
            · exact hpu ▸ hu_in
            · exact Or.inr (hCu_sub (harc_Cu ⟨hsub_uc' hp, hpu⟩))
          have hvc'_len : (μH[1] (treeArc Γ v c')).toReal =
              (μH[1] (treeArc Γ v u)).toReal + (μH[1] (treeArc Γ u c')).toReal :=
            (c.treeArc_len_add hv.1 hu.1 hc'_core.1 hvc'_eq.2).symm
          rw [hausdorffMeasure_directedOpenArc] at hc'_le
          have hc'_len_le : (μH[1] (treeArc Γ v c')).toReal ≤ 8 * r := by linarith
          obtain ⟨d₁, hd₁, d₂, hd₂, hd12, hzd⟩ := c.exists_downward_components hc'_core hc'_br
          have hc'_ne_z : c' ≠ z := fun hcz ↦
            (hzu_n (fun huz ↦ by subst huz; exact huc' hcz.symm)) (hcz ▸ hc'_Cu)
          have hzd' := hzd hc'_ne_z
          have hsub_and_not : ∀ {d}, d ∈ Γ \ {c'} → z ∉ connectedComponentIn (Γ \ {c'}) d →
              connectedComponentIn (Γ \ {c'}) d ⊆ connectedComponentIn (Γ \ {u}) w_u ∧
              (∀ p ∈ treeArc Γ z c', p ≠ c' → p ∉ connectedComponentIn (Γ \ {c'}) d) ∧
              (∀ p ∈ treeArc Γ v c', p ≠ c' → p ∉ connectedComponentIn (Γ \ {c'}) d) :=
            fun {d} hd hzd_n ↦ by
              have hnot_zc' := c.notMem_component_of_arc_from_z hc'_core.1 hd (fun _ ↦ hzd_n)
              have hu_not_Cd : u ∉ connectedComponentIn (Γ \ {c'}) d :=
                hnot_zc' u (hzc'_eq.1 ▸ Or.inl (c.tree.right_mem_treeArc c.z_mem.1 hu.1)) huc'
              have hsub_Cu := (c.subcomponent_subset_of_arc hu.1 hc'_core.1 huc' hc'_Cu hd
                hu_not_Cd hzu_n).1
              refine ⟨hsub_Cu, hnot_zc', fun p hp hpc hp_Cd ↦ ?_⟩
              rcases hvc'_eq.1 ▸ hp with hp_vu | hp_uc'
              · exact hu_not_Cd (by
                  by_cases hpu : p = u
                  · exact hpu ▸ hp_Cd
                  · exfalso; exact hvu_disj p hp_vu hpu (hsub_Cu hp_Cd))
              · have hp_zc' : p ∈ treeArc Γ z c' := hzc'_eq.1 ▸ Or.inr hp_uc'
                exact hnot_zc' p hp_zc' hpc hp_Cd
          rcases le_or_gt (μH[1] (treeArc Γ v c')).toReal (4 * r) with hle4 | hgt4
          · obtain ⟨hCd₁_Cu, hzc'_n, hvc'_n⟩ := hsub_and_not hd₁ hzd'.1
            obtain ⟨k', hk'_lt, hk'_card⟩ := c.encard_branchPoints_lt_of_sub hc'_core hc'_br
              hCd₁_Cu hc'_Cu (fun h ↦ (connectedComponentIn_subset _ _ h).2 rfl) hcard_u
            exact ihk k' hk'_lt hc'_core hc'_br hvc'_sub hc'_in_v hzc'_n hvc'_n hle4 hd₁
              (hCd₁_Cu.trans hCu_sub) (fun _ ↦ hzd'.1) hk'_card (hk'_lt.le.trans hkm)
          · obtain ⟨hCd₁_Cu, _, _⟩ := hsub_and_not hd₁ hzd'.1
            obtain ⟨hCd₂_Cu, _, _⟩ := hsub_and_not hd₂ hzd'.2
            have hc'_not_1 : c' ∉ connectedComponentIn (Γ \ {c'}) d₁ :=
              fun h ↦ (connectedComponentIn_subset _ _ h).2 rfl
            have hc'_not_2 : c' ∉ connectedComponentIn (Γ \ {c'}) d₂ :=
              fun h ↦ (connectedComponentIn_subset _ _ h).2 rfl
            have hcard_m : ({b ∈ starCore Γ z (A * r) ∩ connectedComponentIn (Γ \ {v}) w |
                IsBranchPoint Γ z b} : Set Pt2).encard ≤ (m : ℕ∞) := hcard
            obtain ⟨m₁, hm₁_lt, hm₁_card⟩ := c.encard_branchPoints_lt_of_sub hc'_core hc'_br
              (hCd₁_Cu.trans hCu_sub) (hCu_sub hc'_Cu) hc'_not_1 hcard_m
            obtain ⟨m₂, hm₂_lt, hm₂_card⟩ := c.encard_branchPoints_lt_of_sub hc'_core hc'_br
              (hCd₂_Cu.trans hCu_sub) (hCu_sub hc'_Cu) hc'_not_2 hcard_m
            obtain ⟨T₁, hT₁_sub, hT₁_c, hc'_T₁, hT₁_sph, hT₁_fin, hT₁_pot, hT₁_conn, hT₁_val⟩ :=
              ih m₁ hm₁_lt hc'_core hc'_br hd₁ (fun _ ↦ hzd'.1) hm₁_card
            obtain ⟨T₂, hT₂_sub, hT₂_c, hc'_T₂, _, hT₂_fin, hT₂_pot, hT₂_conn, hT₂_val⟩ :=
              ih m₂ hm₂_lt hc'_core hc'_br hd₂ (fun _ ↦ hzd'.2) hm₂_card
            let ℓ := (μH[1] (treeArc Γ v c')).toReal
            have hT₁₂_disj : T₁ ∩ T₂ ⊆ {c'} := fun p ⟨hp1, hp2⟩ ↦ by
              by_contra hpc
              have hp1' := (hT₁_sub hp1).1.resolve_left hpc
              have hp2' := (hT₂_sub hp2).1.resolve_left hpc
              exact hd12 ((connectedComponentIn_eq hp1').trans (connectedComponentIn_eq hp2').symm)
            have hvc'_ball : ∀ p ∈ treeArc Γ v c', p ∈ Metric.ball z (A * r) := fun p hp ↦
              (c.starCore_arc_subset hv hc'_core p hp).2
                (c.tree.right_mem_treeArc c.z_mem.1 (c.tree.treeArc_subset hv.1 hc'_core.1 hp))
            have hT_sub : (treeArc Γ v c' ∪ T₁) ∪ T₂ ⊆
                (insert v (connectedComponentIn (Γ \ {v}) w)) ∩ Metric.closedBall z (A * r) := by
              refine union_subset (union_subset (subset_inter hvc'_sub fun p hp ↦ ?_)
                (hT₁_sub.trans (inter_subset_inter_left _ (insert_subset hc'_in_v
                  (fun p hp ↦ Or.inr (hCu_sub (hCd₁_Cu hp)))))))
                (hT₂_sub.trans (inter_subset_inter_left _ (insert_subset hc'_in_v
                  (fun p hp ↦ Or.inr (hCu_sub (hCd₂_Cu hp))))))
              exact ball_subset_closedBall (hvc'_ball p hp)
            have hT_c : IsRectifiableCurve ((treeArc Γ v c' ∪ T₁) ∪ T₂) :=
              ((c.tree.isRectifiableCurve_treeArc hv.1 hc'_core.1).union hT₁_c
                ⟨c', c.tree.right_mem_treeArc hv.1 hc'_core.1, hc'_T₁⟩).union hT₂_c
                ⟨c', Or.inr hc'_T₁, hc'_T₂⟩
            have hvc'_T₁ : treeArc Γ v c' ∩ T₁ ⊆ {c'} := fun p ⟨hp1, hp2⟩ ↦ by
              by_contra hpc
              exact (hsub_and_not hd₁ hzd'.1).2.2 p hp1 hpc ((hT₁_sub hp2).1.resolve_left hpc)
            have hvc'_T₂ : treeArc Γ v c' ∩ T₂ ⊆ {c'} := fun p ⟨hp1, hp2⟩ ↦ by
              by_contra hpc
              exact (hsub_and_not hd₂ hzd'.2).2.2 p hp1 hpc ((hT₂_sub hp2).1.resolve_left hpc)
            have := nullSingletonClass_hausdorff Pt2 one_pos
            have h_null1 : μH[1] (treeArc Γ v c' ∩ T₁) = 0 :=
              le_antisymm ((measure_mono hvc'_T₁).trans_eq (measure_singleton c')) bot_le
            have hsub2 : (treeArc Γ v c' ∪ T₁) ∩ T₂ ⊆ {c'} := fun p ⟨hp1, hp2⟩ ↦
              hp1.elim (fun h ↦ hvc'_T₂ ⟨h, hp2⟩) fun h ↦ hT₁₂_disj ⟨h, hp2⟩
            have h_null2 : μH[1] ((treeArc Γ v c' ∪ T₁) ∩ T₂) = 0 :=
              le_antisymm ((measure_mono hsub2).trans_eq (measure_singleton c')) bot_le
            have hm1 := measure_union_add_inter (treeArc Γ v c') hT₁_c.isClosed.measurableSet
              (μ := μH[1])
            rw [h_null1, add_zero] at hm1
            have hm2 := measure_union_add_inter (treeArc Γ v c' ∪ T₁) hT₂_c.isClosed.measurableSet
              (μ := μH[1])
            rw [h_null2, add_zero] at hm2
            have hsum_real : (μH[1] ((treeArc Γ v c' ∪ T₁) ∪ T₂)).toReal =
                ℓ + (μH[1] T₁).toReal + (μH[1] T₂).toReal := by
              have h_fin_01 : μH[1] (treeArc Γ v c' ∪ T₁) ≠ ⊤ :=
                ((c.tree.isRectifiableCurve_treeArc hv.1 hc'_core.1).union hT₁_c
                  ⟨c', c.tree.right_mem_treeArc hv.1 hc'_core.1, hc'_T₁⟩).hausdorffMeasure_ne_top
              rw [hm2, ENNReal.toReal_add h_fin_01 hT₂_c.hausdorffMeasure_ne_top,
                hm1, ENNReal.toReal_add
                  (c.tree.isRectifiableCurve_treeArc hv.1 hc'_core.1).hausdorffMeasure_ne_top
                  hT₁_c.hausdorffMeasure_ne_top]
            have hdist_vc' : dist v c' ≤ ℓ :=
              (c.tree.isRectifiableCurve_treeArc hv.1 hc'_core.1).dist_le_toReal_hausdorffMeasure
                (c.tree.left_mem_treeArc hv.1 hc'_core.1) (c.tree.right_mem_treeArc hv.1 hc'_core.1)
            have hD_step : D - ℓ ≤ A * r - dist c' z := by
              have htri := dist_triangle z v c'
              rw [dist_comm z v, dist_comm z c'] at htri; dsimp [D]; linarith
            have hrpow_mono : (2 : ℝ) ^ ((D - ℓ) / (8 * r)) ≤
                (2 : ℝ) ^ ((A * r - dist c' z) / (8 * r)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_le_div_of_nonneg_right hD_step (by positivity))
            have hbin := binary_step_potential_ineq hr hgt4 hc'_len_le (D := D)
            obtain ⟨q₁, hq₁T₁, hq₁sph⟩ := hT₁_sph
            have hT_sph : (((treeArc Γ v c' ∪ T₁) ∪ T₂) ∩ Metric.sphere z (A * r)).Finite :=
              (hT₁_fin.union hT₂_fin).subset fun p ⟨hp, hps⟩ ↦ by
                rcases hp with (hp_arc | hp1) | hp2
                · exact ((mem_ball.mp (hvc'_ball p hp_arc)).ne (mem_sphere.mp hps)).elim
                · exact Or.inl ⟨hp1, hps⟩
                · exact Or.inr ⟨hp2, hps⟩
            have hvc'_ne : v ≠ c' := fun heq ↦ by
              subst heq; rw [IsRectifiableTree.treeArc_self hv.1, measure_singleton,
                ENNReal.toReal_zero] at hgt4; linarith
            have hc'_arc_r : c' ∈ treeArc Γ v c' := c.tree.right_mem_treeArc hv.1 hc'_core.1
            have hv_nT₁ : v ∉ T₁ := fun h ↦
              hvc'_ne (hvc'_T₁ ⟨c.tree.left_mem_treeArc hv.1 hc'_core.1, h⟩)
            have hv_nT₂ : v ∉ T₂ := fun h ↦
              hvc'_ne (hvc'_T₂ ⟨c.tree.left_mem_treeArc hv.1 hc'_core.1, h⟩)
            have hT_conn : IsConnected (((treeArc Γ v c' ∪ T₁) ∪ T₂) \ {v}) := by
              rw [union_sdiff_singleton_of_notMem hv_nT₂, union_sdiff_singleton_of_notMem hv_nT₁]
              have hc'_sv : c' ∈ treeArc Γ v c' \ {v} := ⟨hc'_arc_r, hvc'_ne.symm⟩
              have h1 := IsConnected.union ⟨c', hc'_sv, hc'_T₁⟩
                (isConnected_treeArc_sdiff_left c.tree hv.1 hc'_core.1 hvc'_ne) hT₁_c.isConnected
              exact IsConnected.union ⟨c', Or.inr hc'_T₁, hc'_T₂⟩ h1 hT₂_c.isConnected
            have hT_val : ∀ x ∈ (treeArc Γ v c' ∪ T₁) ∪ T₂, x ≠ v →
                ENat.card (ConnectedComponents ↥(((treeArc Γ v c' ∪ T₁) ∪ T₂) \ {x})) ≤ 3 :=
              fun x hx _ ↦ enatCard_cc_sdiff_union_three
                (c.tree.isConnected_treeArc hv.1 hc'_core.1) hT₁_c.isConnected hT₂_c.isConnected
                hc'_arc_r hc'_T₁ hc'_T₂ hvc'_T₁ hvc'_T₂ hT₁₂_disj
                (isConnected_treeArc_sdiff_right c.tree hv.1 hc'_core.1 hvc'_ne) hT₁_conn hT₂_conn
                (fun y hy _ ↦ (enatCard_treeArc_sdiff_le_two c.tree hv.1 hc'_core.1 hvc'_ne
                  hy).trans (by norm_num)) hT₁_val hT₂_val hx
            exact ⟨(treeArc Γ v c' ∪ T₁) ∪ T₂, hT_sub, hT_c,
              Or.inl (Or.inl (c.tree.left_mem_treeArc hv.1 hc'_core.1)),
              ⟨q₁, Or.inl (Or.inr hq₁T₁), hq₁sph⟩, hT_sph, by nlinarith, hT_conn, hT_val⟩
    have hv_self_sub : treeArc Γ v v ⊆ insert v (connectedComponentIn (Γ \ {v}) w) := by
      rw [IsRectifiableTree.treeArc_self hv.1, singleton_subset_iff]; exact mem_insert _ _
    have hvv_le : (μH[1] (treeArc Γ v v)).toReal ≤ 4 * r := by
      have := nullSingletonClass_hausdorff Pt2 one_pos
      rw [IsRectifiableTree.treeArc_self hv.1, measure_singleton, ENNReal.toReal_zero]; positivity
    exact hstep m hv hv_br hv_self_sub (mem_insert _ _)
      (c.notMem_component_of_arc_from_z hv.1 hw hzn)
      (fun p hp hpv ↦ by rw [IsRectifiableTree.treeArc_self hv.1] at hp; exact (hpv hp).elim)
      hvv_le hw Subset.rfl hzn hcard le_rfl

/-- A rooted subtree `T'` of `Γ` with root `z` is a *binary subtree* if `T'` is a subtree of `Γ`
containing `z`, removing `z` leaves exactly `2` connected components, and removing any other point
`x ∈ T'` (`x ≠ z`) leaves at most `3` connected components. -/
def IsBinarySubtree {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) (T' : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSubtree Γ T' ∧ z ∈ T' ∧ ENat.card (ConnectedComponents ↥(T' \ {z})) = 2 ∧
    ∀ x ∈ T', x ≠ z → ENat.card (ConnectedComponents ↥(T' \ {x})) ≤ 3

/-- Definitional unfolding of `IsBinarySubtree`. -/
theorem isBinarySubtree_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) (T' : Set (EuclideanSpace ℝ (Fin n))) :
    IsBinarySubtree Γ z T' = (IsSubtree Γ T' ∧ z ∈ T' ∧
      ENat.card (ConnectedComponents ↥(T' \ {z})) = 2 ∧
      ∀ x ∈ T', x ≠ z → ENat.card (ConnectedComponents ↥(T' \ {x})) ≤ 3) := rfl

@[simp, grind =]
theorem isBinarySubtree_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} {T' : Set (EuclideanSpace ℝ (Fin n))} :
    IsBinarySubtree Γ z T' ↔ IsSubtree Γ T' ∧ z ∈ T' ∧
      ENat.card (ConnectedComponents ↥(T' \ {z})) = 2 ∧
      ∀ x ∈ T', x ≠ z → ENat.card (ConnectedComponents ↥(T' \ {x})) ≤ 3 := Iff.rfl

/-- Every binary subtree is in particular a subtree. -/
theorem IsBinarySubtree.isSubtree {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} {T' : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsBinarySubtree Γ z T') : IsSubtree Γ T' := h.1

private lemma ConvCtx.exists_binary_subtree {E Γ : CSet2} {r A : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r A z) :
    ∃ T' : CSet2, T' ⊆ Γ ∩ Metric.closedBall z (A * r) ∧ IsBinarySubtree Γ z T' ∧
      (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] T').toReal ∧
      (μH[1] T').toReal ≤ (μH[1] (Γ ∩ Metric.closedBall z (A * r))).toReal ∧
      (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] (Γ ∩ Metric.ball z (A * r))).toReal := by
  have hr := c.r_pos; have hA := c.a_ge
  have hz_core := c.z_mem_starCore
  have hz_br : IsBranchPoint Γ z z := isBranchPoint_root c.z_mem.1
  obtain ⟨w₁, hw₁, w₂, hw₂, h12, _⟩ := c.exists_downward_components hz_core hz_br
  let S_all := {b ∈ starCore Γ z (A * r) | IsBranchPoint Γ z b}
  have hS_fin : S_all.Finite := c.fin_bp.subset fun b hb ↦
    ⟨⟨hb.1.1, c.closedBall_disjoint_cthickening_six (ball_subset_closedBall
      (hb.1.2 (c.tree.right_mem_treeArc c.z_mem.1 hb.1.1)))⟩, hb.2⟩
  obtain ⟨m, hm⟩ := hS_fin.exists_encard_eq_coe
  have hmk : ∀ w, ({b ∈ starCore Γ z (A * r) ∩ connectedComponentIn (Γ \ {z}) w |
      IsBranchPoint Γ z b} : Set Pt2).encard ≤ m := fun w ↦ by
    refine (encard_le_encard (t := S_all) fun _ hb ↦ ?_).trans hm.le
    exact ⟨hb.1.1, hb.2⟩
  obtain ⟨T₁, hT₁_sub, hT₁_c, hz_T₁, hT₁_sph, hT₁_fin, hT₁_pot, hT₁_conn, hT₁_val⟩ :=
    c.subtree_of_component m hz_core hz_br hw₁ (fun h ↦ (h rfl).elim) (hmk w₁)
  obtain ⟨T₂, hT₂_sub, hT₂_c, hz_T₂, hT₂_sph, hT₂_fin, hT₂_pot, hT₂_conn, hT₂_val⟩ :=
    c.subtree_of_component m hz_core hz_br hw₂ (fun h ↦ (h rfl).elim) (hmk w₂)
  let T' := T₁ ∪ T₂
  have hT'_sub : T' ⊆ Γ ∩ Metric.closedBall z (A * r) := union_subset
    (hT₁_sub.trans (inter_subset_inter_left _ (insert_subset c.z_mem.1
      ((connectedComponentIn_subset _ _).trans sdiff_subset))))
    (hT₂_sub.trans (inter_subset_inter_left _ (insert_subset c.z_mem.1
      ((connectedComponentIn_subset _ _).trans sdiff_subset))))
  have hT'_c : IsRectifiableCurve T' := hT₁_c.union hT₂_c ⟨z, hz_T₁, hz_T₂⟩
  obtain ⟨q₁, hq₁_T₁, hq₁_sph⟩ := hT₁_sph
  obtain ⟨q₂, hq₂_T₂, hq₂_sph⟩ := hT₂_sph
  have hz_nq₁ : z ≠ q₁ := fun h ↦ by
    have := mem_sphere.mp hq₁_sph; rw [← h, dist_self] at this; nlinarith
  have hz_nq₂ : z ≠ q₂ := fun h ↦ by
    have := mem_sphere.mp hq₂_sph; rw [← h, dist_self] at this; nlinarith
  have hT'_sub_tree : IsSubtree Γ T' :=
    ⟨hT'_sub.trans inter_subset_left, hT'_c, ⟨z, Or.inl hz_T₁, q₁, Or.inl hq₁_T₁, hz_nq₁⟩⟩
  have hT₁₂_inter : T₁ ∩ T₂ ⊆ {z} := fun p ⟨hp1, hp2⟩ ↦ by
    by_contra hpz
    have hp1' := (hT₁_sub hp1).1.resolve_left hpz
    have hp2' := (hT₂_sub hp2).1.resolve_left hpz
    exact h12 ((connectedComponentIn_eq hp1').trans (connectedComponentIn_eq hp2').symm)
  have hT'_root_card : ENat.card (ConnectedComponents ↥(T' \ {z})) = 2 := by
    refine le_antisymm
      ((show T' \ {z} = (T₁ \ {z}) ∪ (T₂ \ {z}) from union_sdiff_distrib) ▸
        enatCard_cc_union_two_le hT₁_conn hT₂_conn) ?_
    refine two_le_enatCard_connectedComponents_iff.mpr
      ⟨q₁, ⟨Or.inl hq₁_T₁, hz_nq₁.symm⟩, q₂, ⟨Or.inr hq₂_T₂, hz_nq₂.symm⟩, fun heq ↦ ?_⟩
    have hsub_sdiff : T' \ {z} ⊆ Γ \ {z} :=
      sdiff_subset_sdiff_left (hT'_sub.trans inter_subset_left)
    have hq₁_C1 : q₁ ∈ connectedComponentIn (Γ \ {z}) w₁ :=
      (hT₁_sub hq₁_T₁).1.resolve_left hz_nq₁.symm
    have hq₂_C2 : q₂ ∈ connectedComponentIn (Γ \ {z}) w₂ :=
      (hT₂_sub hq₂_T₂).1.resolve_left hz_nq₂.symm
    have hq₂_in : q₂ ∈ connectedComponentIn (T' \ {z}) q₁ :=
      heq ▸ mem_connectedComponentIn ⟨Or.inr hq₂_T₂, hz_nq₂.symm⟩
    have hq₂_C1 : q₂ ∈ connectedComponentIn (Γ \ {z}) w₁ :=
      (connectedComponentIn_eq hq₁_C1) ▸ connectedComponentIn_mono q₁ hsub_sdiff hq₂_in
    exact h12 ((connectedComponentIn_eq hq₂_C1).trans (connectedComponentIn_eq hq₂_C2).symm)
  have hT'_val : ∀ x ∈ T', x ≠ z → ENat.card (ConnectedComponents ↥(T' \ {x})) ≤ 3 := by
    intro x hx hxz
    rcases hx with hx1 | hx2
    · exact (enatCard_cc_sdiff_union_le hT₂_c.isConnected
        (fun h ↦ hxz (hT₁₂_inter ⟨hx1, h⟩)) hz_T₁ hxz.symm hz_T₂).trans (hT₁_val x hx1 hxz)
    · exact (union_comm T₁ T₂ ▸ enatCard_cc_sdiff_union_le hT₁_c.isConnected
        (fun h ↦ hxz (hT₁₂_inter ⟨h, hx2⟩)) hz_T₂ hxz.symm hz_T₁).trans (hT₂_val x hx2 hxz)
  have hT'_bin : IsBinarySubtree Γ z T' := ⟨hT'_sub_tree, Or.inl hz_T₁, hT'_root_card, hT'_val⟩
  have := nullSingletonClass_hausdorff Pt2 one_pos
  have hnull : μH[1] (T₁ ∩ T₂) = 0 :=
    le_antisymm ((measure_mono hT₁₂_inter).trans_eq (measure_singleton z)) bot_le
  have hm_eq := measure_union_add_inter T₁ hT₂_c.isClosed.measurableSet (μ := μH[1])
  rw [hnull, add_zero] at hm_eq
  have hT'_real : (μH[1] T').toReal = (μH[1] T₁).toReal + (μH[1] T₂).toReal := by
    rw [show T' = T₁ ∪ T₂ from rfl, hm_eq,
      ENNReal.toReal_add hT₁_c.hausdorffMeasure_ne_top hT₂_c.hausdorffMeasure_ne_top]
  have hA8 : (2 : ℝ) ≤ (2 : ℝ) ^ (A / 8) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 : ℝ) ≤ A / 8 by linarith)
    simpa using this
  have hexp : (A * r - dist z z) / (8 * r) = A / 8 := by
    rw [dist_self, sub_zero]; field_simp [hr.ne']
  rw [hexp] at hT₁_pot hT₂_pot
  have hT'_lb : (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] T').toReal := by nlinarith
  have hT'_ub : (μH[1] T').toReal ≤ (μH[1] (Γ ∩ Metric.closedBall z (A * r))).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top c.tree.hausdorffMeasure_ne_top
      (measure_mono inter_subset_left)) (measure_mono hT'_sub)
  have hT'_ball_eq : μH[1] T' = μH[1] (T' ∩ Metric.ball z (A * r)) := by
    have hsub_union : T' ⊆ (T' ∩ Metric.ball z (A * r)) ∪ (T' ∩ Metric.sphere z (A * r)) :=
      fun p hp ↦ (lt_or_eq_of_le (mem_closedBall.mp (hT'_sub hp).2)).elim
        (fun hlt ↦ Or.inl ⟨hp, mem_ball.mpr hlt⟩) (fun heq ↦ Or.inr ⟨hp, mem_sphere.mpr heq⟩)
    have hfin_sph : (T' ∩ Metric.sphere z (A * r)).Finite :=
      (hT₁_fin.union hT₂_fin).subset fun p ⟨hp, hps⟩ ↦
        hp.elim (fun h1 ↦ Or.inl ⟨h1, hps⟩) (fun h2 ↦ Or.inr ⟨h2, hps⟩)
    exact le_antisymm ((measure_mono hsub_union).trans ((measure_union_le _ _).trans_eq
      (by rw [hfin_sph.measure_zero μH[1], add_zero]))) (measure_mono inter_subset_left)
  have hball_lb : (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] (Γ ∩ Metric.ball z (A * r))).toReal :=
    hT'_lb.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top c.tree.hausdorffMeasure_ne_top
      (measure_mono inter_subset_left))
      (hT'_ball_eq ▸ measure_mono (inter_subset_inter_left _ (hT'_sub.trans inter_subset_left))))
  exact ⟨T', hT'_sub, hT'_bin, hT'_lb, hT'_ub, hball_lb⟩

private lemma ConvCtx.absurd_at_sixty_four {E Γ : CSet2} {r : ℝ} {z : Pt2}
    (c : ConvCtx E Γ r 64 z) (hmin : ∀ Γ', IsRectifiableCurve Γ' →
      E ⊆ Metric.cthickening r Γ' →
      (Metric.cthickening r E ⊆ Metric.cthickening r Γ →
        Metric.cthickening r E ⊆ Metric.cthickening r Γ') → μH[1] Γ ≤ μH[1] Γ') : False := by
  have hr := c.r_pos
  obtain ⟨_, _, _, _, _, hball_lb⟩ := c.exists_binary_subtree
  let R : ℝ := 64 * r
  have hR_pos : 0 < R := by positivity
  let Γ' := (Γ \ Metric.ball z R) ∪ Metric.sphere z R
  have hΓ'_comp : IsCompact Γ' :=
    (c.tree.isCompact.diff isOpen_ball).union (isCompact_sphere z R)
  have hΓ'_conn : IsConnected Γ' := isConnected_sdiff_ball_union_sphere c.tree.isRectifiableCurve
    hR_pos c.z_mem.1
  have hΓ'_meas : μH[1] Γ' ≤ μH[1] (Γ \ Metric.ball z R) + μH[1] (Metric.sphere z R) :=
    measure_union_le _ _
  have hΓ_split : μH[1] (Γ \ Metric.ball z R) + μH[1] (Γ ∩ Metric.ball z R) = μH[1] Γ := by
    have hm := measure_union_add_inter (Γ \ Metric.ball z R)
      (c.tree.isClosed.measurableSet.inter (isOpen_ball (x := z) (ε := R)).measurableSet)
      (μ := μH[1])
    rw [show (Γ \ Metric.ball z R) ∪ (Γ ∩ Metric.ball z R) = Γ from by
        ext p; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]; tauto,
      show (Γ \ Metric.ball z R) ∩ (Γ ∩ Metric.ball z R) = ∅ from by
        ext p; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false]; tauto,
      measure_empty, add_zero] at hm
    exact hm.symm
  have hΓ_diff_fin : μH[1] (Γ \ Metric.ball z R) ≠ ⊤ :=
    ne_top_of_le_ne_top c.tree.hausdorffMeasure_ne_top (measure_mono sdiff_subset)
  have hΓ_ball_fin : μH[1] (Γ ∩ Metric.ball z R) ≠ ⊤ :=
    ne_top_of_le_ne_top c.tree.hausdorffMeasure_ne_top (measure_mono inter_subset_left)
  have hS_fin : μH[1] (Metric.sphere z R) < ⊤ :=
    (hausdorffMeasure_sphere_le_two_pi_mul z hR_pos.le).trans_lt ENNReal.ofReal_lt_top
  have hΓ'_curve : IsRectifiableCurve Γ' :=
    isRectifiableCurve_iff.mpr ⟨hΓ'_conn.nonempty, hΓ'_comp, hΓ'_conn,
      hΓ'_meas.trans_lt (ENNReal.add_lt_top.mpr ⟨hΓ_diff_fin.lt_top, hS_fin⟩)⟩
  have hΓ'_real : (μH[1] Γ').toReal ≤
      (μH[1] (Γ \ Metric.ball z R)).toReal + (μH[1] (Metric.sphere z R)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hΓ_diff_fin, hS_fin.ne⟩) hΓ'_meas
    rwa [ENNReal.toReal_add hΓ_diff_fin hS_fin.ne] at h1
  have hΓ_real : (μH[1] (Γ \ Metric.ball z R)).toReal + (μH[1] (Γ ∩ Metric.ball z R)).toReal =
      (μH[1] Γ).toReal := by
    rw [← hΓ_split, ENNReal.toReal_add hΓ_diff_fin hΓ_ball_fin]
  have hS_real : (μH[1] (Metric.sphere z R)).toReal ≤ 2 * Real.pi * R := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hausdorffMeasure_sphere_le_two_pi_mul z hR_pos.le)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have h64 : (2 : ℝ) ^ ((64 : ℝ) / 8) * (4 * r) = 1024 * r := by
    rw [show (64 : ℝ) / 8 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num; ring
  have hpi : 128 * Real.pi * r < 1024 * r := by
    have := Real.pi_lt_four
    nlinarith
  have hΓ'_lt : (μH[1] Γ').toReal < (μH[1] Γ).toReal := by
    have h128 : 2 * Real.pi * R = 128 * Real.pi * r := by dsimp [R]; ring
    linarith
  have hE_cov' : E ⊆ Metric.cthickening r Γ' := fun y hyE ↦ by
    obtain ⟨p, hpΓ, hyp⟩ := (cthickening_eq_setOf_exists_dist_le c.tree.isCompact hr.le ▸
      c.cov_e) hyE
    have hp_n2 : p ∉ Metric.ball z R := fun hpB ↦
      c.closedBall_disjoint_cthickening_two (ball_subset_closedBall hpB)
        (mem_cthickening_of_dist_le p y (2 * r) E hyE
          ((dist_comm p y ▸ hyp).trans (by linarith)))
    exact mem_cthickening_of_dist_le y p r Γ' (Or.inl ⟨hpΓ, hp_n2⟩) hyp
  have hcth_cov' : Metric.cthickening r E ⊆ Metric.cthickening r Γ →
      Metric.cthickening r E ⊆ Metric.cthickening r Γ' := fun hcth y hyE ↦ by
    obtain ⟨p, hpΓ, hyp⟩ := (cthickening_eq_setOf_exists_dist_le c.tree.isCompact hr.le ▸
      hcth) hyE
    have hp_inf := (TauCeti.mem_cthickening_iff_infDist_le c.e_ne hr.le).mp hyE
    have hp_inf' : infDist p E ≤ 2 * r := by
      have := infDist_le_infDist_add_dist (x := p) (y := y) (s := E)
      rw [dist_comm p y] at this; linarith
    have hpE2 : p ∈ Metric.cthickening (2 * r) E :=
      (TauCeti.mem_cthickening_iff_infDist_le c.e_ne (by positivity)).mpr hp_inf'
    have hp_n2 : p ∉ Metric.ball z R := fun hpB ↦
      c.closedBall_disjoint_cthickening_two (ball_subset_closedBall hpB) hpE2
    exact mem_cthickening_of_dist_le y p r Γ' (Or.inl ⟨hpΓ, hp_n2⟩) hyp
  exact hΓ'_lt.not_ge (ENNReal.toReal_mono hΓ'_curve.hausdorffMeasure_ne_top
    (hmin Γ' hΓ'_curve hE_cov' hcth_cov'))

end Engine

/-! ### Main convergence theorems: Lemma 4.7, Theorem 4.1, Corollary 4.2, Remarks 4.3 & 4.9 -/

section PublicTheorems

/-- Lemma 4.7 (`\label{lem: long substree}`, thickened case): for `64 ≤ A` and
`z ∈ Γ \ Metric.cthickening (2 * A * r) E`, `T := Γ ∩ Metric.closedBall z (A * r)` contains a
binary subtree `T' ⊆ T` rooted at `z` (`IsBinarySubtree Γ z T'`) with
`(2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] T').toReal ≤ (μH[1] T).toReal`
(and `(2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] (Γ ∩ Metric.ball z (A * r))).toReal`). -/
theorem exists_binary_subtree_hausdorffMeasure_ge_cthickening
    {E Γ : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) {r A : ℝ} (hr : 0 < r) (hA : 64 ≤ A)
    (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Γ \ Metric.cthickening (2 * A * r) E) :
    let T := Γ ∩ Metric.closedBall z (A * r)
    ∃ T' ⊆ T, IsBinarySubtree Γ z T' ∧
      (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] T').toReal ∧
      (μH[1] T').toReal ≤ (μH[1] T).toReal ∧
      (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] (Γ ∩ Metric.ball z (A * r))).toReal :=
  (convCtx_cthickening hE_ne hE hE_path hr hA hΓ hz).exists_binary_subtree

/-- Lemma 4.7 (`\label{lem: long substree}`, un-thickened Remark 4.9 case): analogous binary
subtree growth when `IsMaxDistMinimizer E r Γ` and `E` is not contained in any rectifiable
curve. -/
theorem exists_binary_subtree_hausdorffMeasure_ge_of_isMaxDistMinimizer
    {E Γ : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀)
    {r A : ℝ} (hr : 0 < r) (hA : 64 ≤ A) (hΓ : IsMaxDistMinimizer E r Γ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Γ \ Metric.cthickening (2 * A * r) E) :
    let T := Γ ∩ Metric.closedBall z (A * r)
    ∃ T' ⊆ T, IsBinarySubtree Γ z T' ∧
      (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] T').toReal ∧
      (μH[1] T').toReal ≤ (μH[1] T).toReal ∧
      (2 : ℝ) ^ (A / 8) * (4 * r) ≤ (μH[1] (Γ ∩ Metric.ball z (A * r))).toReal :=
  (convCtx_unthickened hE_ne hE hE_path hno hr hA hΓ hz).exists_binary_subtree

private lemma cthickening_subset_cthickening_add_one {E Γ : CSet2} {r : ℝ} (hr : 0 < r)
    (hΓ : IsRectifiableCurve Γ) (hsub : Γ ⊆ Metric.cthickening (128 * r) E) :
    Metric.cthickening r Γ ⊆ Metric.cthickening (129 * r) E := fun y hy ↦ by
  obtain ⟨p, hpΓ, hyp⟩ := (cthickening_eq_setOf_exists_dist_le hΓ.isCompact hr.le ▸ hy)
  have h1 : Metric.cthickening r Γ ⊆ Metric.cthickening r (Metric.cthickening (128 * r) E) :=
    cthickening_subset_of_subset r hsub
  have h2 : Metric.cthickening r (Metric.cthickening (128 * r) E) ⊆
      Metric.cthickening (r + 128 * r) E :=
    cthickening_cthickening_subset hr.le (by positivity) E
  simpa [show r + 128 * r = 129 * r by ring] using h2 (h1 hy)

/-- Theorem 4.1 (`\label{thm: Hausdorff conv H1}` with explicit constant `C = 129`): if `E ⊆ ℝ²`
is nonempty, compact, and path-connected, `0 < r`, and `Γ` is an `r`-maximum distance minimizer of
`Metric.cthickening r E`, then `Metric.cthickening r Γ ⊆ Metric.cthickening (129 * r) E`. -/
theorem cthickening_minimizer_subset_cthickening_explicit
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) {r : ℝ} (hr : 0 < r)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : IsMaxDistMinimizer (Metric.cthickening r E) r Γ) :
    Metric.cthickening r Γ ⊆ Metric.cthickening (129 * r) E := by
  refine cthickening_subset_cthickening_add_one hr hΓ.isRectifiableCurve fun z hzΓ ↦ ?_
  by_contra hz_far
  have hz_far' : z ∉ Metric.cthickening (2 * 64 * r) E := by
    simpa [show (2 : ℝ) * 64 * r = 128 * r by ring] using hz_far
  exact (convCtx_cthickening hE_ne hE hE_path hr (by norm_num) hΓ
    ⟨hzΓ, hz_far'⟩).absurd_at_sixty_four fun Γ' hΓ' _ hcov' ↦
      (isMaxDistMinimizer_iff_forall_le.mp hΓ).2.2 Γ' hΓ'
        (hcov' (isMaxDistMinimizer_iff_forall_le.mp hΓ).2.1)

/-- Theorem 4.1: there exists an absolute constant `C > 1` such
that for every nonempty compact path-connected `E ⊆ ℝ²`, every `r > 0`, and every `r`-maximum
distance minimizer `Γ` of `Metric.cthickening r E`,
`Metric.cthickening r Γ ⊆ Metric.cthickening (C * r) E`. -/
theorem cthickening_minimizer_subset_cthickening :
    ∃ C > 1, ∀ {E : Set (EuclideanSpace ℝ (Fin 2))}, E.Nonempty → IsCompact E → IsPathConnected E →
      ∀ {r : ℝ}, 0 < r → ∀ {Γ : Set (EuclideanSpace ℝ (Fin 2))},
      IsMaxDistMinimizer (Metric.cthickening r E) r Γ →
      Metric.cthickening r Γ ⊆ Metric.cthickening (C * r) E :=
  ⟨129, by norm_num, fun {_} hE_ne hE hE_path {_} hr {_} hΓ ↦
    cthickening_minimizer_subset_cthickening_explicit hE_ne hE hE_path hr hΓ⟩

private lemma hausdorffDist_le_129_mul {E Γ : CSet2} {r : ℝ} (hE_ne : E.Nonempty) (hr : 0 < r)
    (hΓ : IsRectifiableCurve Γ) (hcov : E ⊆ Metric.cthickening r Γ)
    (hsub : Metric.cthickening r Γ ⊆ Metric.cthickening (129 * r) E) :
    Metric.hausdorffDist Γ E ≤ 129 * r := by
  refine Metric.hausdorffDist_le_of_infDist (by positivity) (fun x hxΓ ↦ ?_) (fun y hyE ↦ ?_)
  · exact (TauCeti.mem_cthickening_iff_infDist_le hE_ne (by positivity)).mp
      (hsub (self_subset_cthickening Γ hxΓ))
  · exact ((TauCeti.mem_cthickening_iff_infDist_le hΓ.nonempty hr.le).mp (hcov hyE)).trans
      (by linarith)

private lemma tendsto_hausdorffDist_nhdsWithin {E : CSet2} {Γ : ℝ → CSet2}
    (hbd : ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.hausdorffDist (Γ r) E ≤ 129 * r) :
    Tendsto (fun r ↦ Metric.hausdorffDist (Γ r) E) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (129 : ℝ)) (𝓝 0) (𝓝 129)).mul
        tendsto_id).mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) hbd

private lemma tendsto_hausdorffDist_seq {E : CSet2} {r : ℕ → ℝ} {Γ : ℕ → CSet2}
    (hr_lim : Tendsto r atTop (𝓝 0)) (hbd : ∀ j, Metric.hausdorffDist (Γ j) E ≤ 129 * r j) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul hr_lim) (fun _ ↦ Metric.hausdorffDist_nonneg) hbd

/-- Corollary 4.2 (`\label{cor: Hausdorff conv length}`, `𝓝[>] 0` filter version): for nonempty
compact path-connected `E ⊆ ℝ²`, any family `Γ r` of `r`-maximum distance minimizers of
`Metric.cthickening r E` converges to `E` in Hausdorff distance as `r → 0⁺`. -/
theorem tendsto_hausdorffDist_minimizer_cthickening
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) {Γ : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsMaxDistMinimizer (Metric.cthickening r E) r (Γ r)) :
    Tendsto (fun r ↦ Metric.hausdorffDist (Γ r) E) (𝓝[>] 0) (𝓝 0) :=
  tendsto_hausdorffDist_nhdsWithin <| by
    filter_upwards [self_mem_nhdsWithin, hΓ] with r hr hΓr
    exact hausdorffDist_le_129_mul hE_ne hr hΓr.isRectifiableCurve
      ((self_subset_cthickening E).trans hΓr.subset_cthickening)
      (cthickening_minimizer_subset_cthickening_explicit hE_ne hE hE_path hr hΓr)

/-- Corollary 4.2 (`\label{cor: Hausdorff conv length}`, sequential version): for any sequence
`r j > 0` with `r j → 0`, any sequence `Γ j` of `r j`-maximum distance minimizers of
`Metric.cthickening (r j) E` converges to `E` in Hausdorff distance. -/
theorem tendsto_hausdorffDist_minimizer_cthickening_seq
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j)
    (hr_lim : Tendsto r atTop (𝓝 0)) {Γ : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : ∀ j, IsMaxDistMinimizer (Metric.cthickening (r j) E) (r j) (Γ j)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) :=
  tendsto_hausdorffDist_seq hr_lim fun j ↦ hausdorffDist_le_129_mul hE_ne (hr_pos j)
    (hΓ j).isRectifiableCurve ((self_subset_cthickening E).trans (hΓ j).subset_cthickening)
    (cthickening_minimizer_subset_cthickening_explicit hE_ne hE hE_path (hr_pos j) (hΓ j))

/-- Remark 4.3 (sharpness when `E` is disconnected): for any `a ≠ b` in `ℝ²`, `E := {a, b}` is
compact (not path-connected), and for every `C > 1` and `0 < r < dist a b / (2 * C)`,
`segment ℝ a b` is an `r`-maximum distance minimizer of `Metric.cthickening r E` that fails
`Metric.cthickening r (segment ℝ a b) ⊆ Metric.cthickening (C * r) E`. -/
theorem not_cthickening_segment_subset_cthickening_pair {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) {C r : ℝ} (hC : 1 < C) (hr0 : 0 < r) (hr1 : r < dist a b / (2 * C)) :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {a, b}
    IsCompact E ∧ IsMaxDistMinimizer (Metric.cthickening r E) r (segment ℝ a b) ∧
      ¬ (Metric.cthickening r (segment ℝ a b) ⊆ Metric.cthickening (C * r) E) := by
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {a, b}
  have hE_comp : IsCompact E := (isCompact_singleton (x := a)).union (isCompact_singleton (x := b))
  have hcth_eq : Metric.cthickening r E = Metric.closedBall a r ∪ Metric.closedBall b r := by
    rw [show E = {a} ∪ {b} from rfl, cthickening_union,
      cthickening_singleton a hr0.le, cthickening_singleton b hr0.le]
  refine ⟨hE_comp, hcth_eq ▸ isMaxDistMinimizer_segment_union_closedBall a b hr0, fun hsub ↦ ?_⟩
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm_mem : m ∈ Metric.cthickening (C * r) E :=
    hsub (self_subset_cthickening _ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
  have hma : dist m a = dist a b / 2 := by
    rw [dist_eq_norm, show m - a = (1 / 2 : ℝ) • (b - a) by dsimp [m]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]; ring
  have hmb : dist m b = dist a b / 2 := by
    rw [dist_eq_norm, show m - b = (1 / 2 : ℝ) • (a - b) by dsimp [m]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]; ring
  obtain ⟨y, hyE, hmy⟩ := (cthickening_eq_setOf_exists_dist_le hE_comp
    (mul_nonneg (by positivity) hr0.le) ▸ hm_mem)
  have hlt : C * r < dist a b / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hr1; linarith
  rcases mem_insert_iff.mp hyE with rfl | hyb
  · linarith
  · rw [mem_singleton_iff.mp hyb] at hmy; linarith

/-- Remark 4.9 (`\label{rem:Convergence of minimizers B(E,r) to E}`, explicit constant `C = 129`):
for nonempty compact path-connected `E ⊆ ℝ²` not contained in any rectifiable curve, every
un-thickened `r`-maximum distance minimizer `Γ` of `E` satisfies
`Metric.cthickening r Γ ⊆ Metric.cthickening (129 * r) E`. -/
theorem cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer_explicit
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀)
    {r : ℝ} (hr : 0 < r) {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : IsMaxDistMinimizer E r Γ) :
    Metric.cthickening r Γ ⊆ Metric.cthickening (129 * r) E := by
  refine cthickening_subset_cthickening_add_one hr hΓ.isRectifiableCurve fun z hzΓ ↦ ?_
  by_contra hz_far
  have hz_far' : z ∉ Metric.cthickening (2 * 64 * r) E := by
    simpa [show (2 : ℝ) * 64 * r = 128 * r by ring] using hz_far
  exact (convCtx_unthickened hE_ne hE hE_path hno hr (by norm_num) hΓ
    ⟨hzΓ, hz_far'⟩).absurd_at_sixty_four fun Γ' hΓ' hcov' _ ↦
      (isMaxDistMinimizer_iff_forall_le.mp hΓ).2.2 Γ' hΓ' hcov'

/-- Remark 4.9: existential constant version
for un-thickened minimizers `IsMaxDistMinimizer E r Γ` when `E` is not contained in any rectifiable
curve. -/
theorem cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer :
    ∃ C > 1, ∀ {E : Set (EuclideanSpace ℝ (Fin 2))}, E.Nonempty → IsCompact E → IsPathConnected E →
      (¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀) → ∀ {r : ℝ}, 0 < r →
      ∀ {Γ : Set (EuclideanSpace ℝ (Fin 2))}, IsMaxDistMinimizer E r Γ →
      Metric.cthickening r Γ ⊆ Metric.cthickening (C * r) E :=
  ⟨129, by norm_num, fun {_} hE_ne hE hE_path hno {_} hr {_} hΓ ↦
    cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer_explicit
      hE_ne hE hE_path hno hr hΓ⟩

/-- Remark 4.9 (`\label{rem:Convergence of minimizers B(E,r) to E}`, `𝓝[>] 0` filter version):
Hausdorff convergence `Metric.hausdorffDist (Γ r) E → 0` for un-thickened minimizers. -/
theorem tendsto_hausdorffDist_minimizer_of_isMaxDistMinimizer
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀)
    {Γ : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsMaxDistMinimizer E r (Γ r)) :
    Tendsto (fun r ↦ Metric.hausdorffDist (Γ r) E) (𝓝[>] 0) (𝓝 0) :=
  tendsto_hausdorffDist_nhdsWithin <| by
    filter_upwards [self_mem_nhdsWithin, hΓ] with r hr hΓr
    exact hausdorffDist_le_129_mul hE_ne hr hΓr.isRectifiableCurve hΓr.subset_cthickening
      (cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer_explicit
        hE_ne hE hE_path hno hr hΓr)

/-- Remark 4.9 (`\label{rem:Convergence of minimizers B(E,r) to E}`, sequential version):
sequential Hausdorff convergence `Metric.hausdorffDist (Γ j) E → 0` for un-thickened minimizers. -/
theorem tendsto_hausdorffDist_minimizer_of_isMaxDistMinimizer_seq
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_ne : E.Nonempty) (hE : IsCompact E)
    (hE_path : IsPathConnected E) (hno : ¬ ∃ Γ₀, IsRectifiableCurve Γ₀ ∧ E ⊆ Γ₀)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_lim : Tendsto r atTop (𝓝 0))
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hΓ : ∀ j, IsMaxDistMinimizer E (r j) (Γ j)) :
    Tendsto (fun j ↦ Metric.hausdorffDist (Γ j) E) atTop (𝓝 0) :=
  tendsto_hausdorffDist_seq hr_lim fun j ↦ hausdorffDist_le_129_mul hE_ne (hr_pos j)
    (hΓ j).isRectifiableCurve (hΓ j).subset_cthickening
    (cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer_explicit
      hE_ne hE hE_path hno (hr_pos j) (hΓ j))

end PublicTheorems

end Papers.arxiv_2309_08055
