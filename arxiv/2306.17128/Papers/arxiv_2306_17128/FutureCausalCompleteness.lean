/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Galloway, "A note on null
   distance and causality encoding", arXiv:2306.17128 (v1), https://arxiv.org/abs/2306.17128v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17128.Defs
public import PaperLib.Geometry.Lorentzian.CauchyHorizon
public import PaperLib.Geometry.Lorentzian.CauchyHorizonSlice
public import PaperLib.Geometry.Lorentzian.ProperTimeFunction

import PaperLib.Geometry.Lorentzian.CausalPushUp
import PaperLib.Geometry.Lorentzian.CauchyHorizonGenerator
import PaperLib.Geometry.Lorentzian.ChronologyPushUp
import PaperLib.Geometry.Lorentzian.NullCausalityEncoding
import PaperLib.Geometry.Lorentzian.TimelikeFlow
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Future Causal Completeness, Cauchy Level Sets, and Global Causality Encoding

Formalizes Section 3 of Galloway's paper (`main.tex`,
arXiv:2306.17128v1, lines 318–409) under standard Lean axioms:

* Future/past Cauchy hypersurfaces are future/past causally complete, and Penrose's compactness
  property for `J⁻(p) ∩ S` (`isFutureCausallyComplete_of_isFutureCauchy`,
  `isPastCausallyComplete_of_isPastCauchy`,
  `isCompact_lipCausalPast_inter_of_isFutureCauchy_paper`).
* The Sakovich--Sormani proper time theorem (`ssglobal_theorem`), the equivalence between proper
  time functions and compact Cauchy level sets (`proper_iff_forall_compact_cauchy`,
  `proper_iff_forall_compact_isCauchySurface`, `isLipGloballyHyperbolic_of_proper`), and the
  Burtscher--García-Heveling Cauchy and future-Cauchy encoding theorems (`bgglobal_theorem`,
  `bgglobal_theorem_isCauchySurface`, `bgglobal_remark_futureCauchy`,
  `isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy`,
  `isCauchySurface_of_isFutureCauchy_and_isPastCauchy`,
  `isPreconnected_of_both_future_and_past_cauchy`).
* Galloway's main lemma (`fcc_lemma`, Lemma 4): if all level sets of a time function `τ` are
  future causally complete, then all level sets are future Cauchy and `(X, g, τ_or)` is Lipschitz
  globally hyperbolic.
* Galloway's main theorem (`gglobal_theorem`, Theorem 3), compact-slice corollary
  (`gglobal2_corollary`, Corollary 5), and Cauchy-slice remarks (`gglobal2_remark_cauchy`,
  `gglobal2_remark_cauchy_isCauchySurface`).
* Unconditional equivalence between piecewise-smooth null distance and locally Lipschitz null
  distance (`piecewiseNullEDist_eq_nullEDist`, `piecewiseNullDist_eq_nullDist`) and between
  piecewise-smooth Cauchy level sets (`IsCauchySurface`) and Lipschitz Cauchy level sets
  (`IsLipCauchySurface`) in globally hyperbolic spacetimes.

## Source correspondence

* `main.tex` (arXiv:2306.17128v1, lines 318–408):
  - Lines 318–325: `piecewiseNullEDist_eq_nullEDist`, `piecewiseNullDist_eq_nullDist`.
  - Theorem 1 (lines 344–346): `ssglobal_theorem`, `ssglobal_theorem_piecewiseNullDist`.
  - Lines 349–353: `proper_iff_forall_compact_cauchy`,
    `proper_iff_forall_compact_isCauchySurface`, `isLipGloballyHyperbolic_of_proper`.
  - Theorem 2 (lines 356–358): `bgglobal_theorem`, `bgglobal_theorem_isCauchySurface`.
  - Remark (lines 360–361): `bgglobal_remark_futureCauchy`,
    `bgglobal_remark_futureCauchy_piecewiseNullDist`,
    `isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy`,
    `isCauchySurface_of_isFutureCauchy_and_isPastCauchy`,
    `isPreconnected_of_both_future_and_past_cauchy`.
  - Line 366 (Penrose Prop. 5.20): `isFutureCausallyComplete_of_isFutureCauchy`,
    `isPastCausallyComplete_of_isPastCauchy`,
    `isCompact_lipCausalPast_inter_of_isFutureCauchy_paper`.
  - Lemma 4 (lines 377–397): `fcc_lemma`.
  - Theorem 3 (lines 371–373): `gglobal_theorem`, `gglobal_theorem_piecewiseNullDist`.
  - Corollary 5 (lines 402–404): `gglobal2_corollary`, `gglobal2_corollary_piecewiseNullDist`.
  - Remark (line 408): `gglobal2_remark_cauchy`, `gglobal2_remark_cauchy_isCauchySurface`.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2306_17128

open Manifold PaperLib.Geometry.Lorentzian TauCeti TauCeti.Manifold

section FutureCausalCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

omit [SecondCountableTopology X] in
private theorem isFutureInextendible_timelikeFlow_neg (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    IsFutureInextendibleLipCausalFrom τ_or x (fun t ↦ timelikeFlow τ_or g_R (-t) x) := by
  rw [isFutureInextendibleLipCausalFrom_iff]
  refine ⟨by simp, fun u v _ huv ↦ ?_,
    not_exists_tendsto_timelikeFlow_neg_atTop τ_or g_R hcomp x⟩
  exact (Manifold.IsFutureTimelikeCurve.isFutureTimelikeCurveOn
    (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp x) huv).isLipFutureCausalCurveOn

/-- Every future Cauchy hypersurface is future causally complete. -/
theorem isFutureCausallyComplete_of_isFutureCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsFutureCauchy τ_or S) :
    IsFutureCausallyComplete τ_or S := by
  rw [isFutureCausallyComplete_iff]
  refine ⟨hS.isAcausalHypersurface, fun p hp ↦ ?_⟩
  have hK : IsCompact (lipCausalPast τ_or p ∩ S) :=
    isCompact_lipCausalPast_inter_of_isFutureCauchy hg hS hp
  rw [isCompact_closure_preimage_iff, hK.isClosed.closure_eq, inter_assoc, inter_self]
  exact hK

/-- Every past Cauchy hypersurface is past causally complete. -/
theorem isPastCausallyComplete_of_isPastCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsPastCauchy τ_or S) :
    IsPastCausallyComplete τ_or S :=
  (isFutureCausallyComplete_reverseTimeOrientation_iff τ_or S).mp <|
    isFutureCausallyComplete_of_isFutureCauchy hg
      ((isFutureCauchy_reverseTimeOrientation_iff τ_or S).mpr hS)

/-- If `S` is a future Cauchy hypersurface, then `J⁻(p) ∩ S` is compact for every `p ∈ J⁺(S)`. -/
theorem isCompact_lipCausalPast_inter_of_isFutureCauchy_paper (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsFutureCauchy τ_or S) :
    ∀ p ∈ lipCausalFutureSet τ_or S, IsCompact (lipCausalPast τ_or p ∩ S) :=
  fun _ hp ↦ isCompact_lipCausalPast_inter_of_isFutureCauchy hg hS hp

/-- Every proper locally anti-Lipschitz time function globally encodes causality. -/
theorem ssglobal_theorem (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hanti : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hprop : IsProperTimeFunction τ_or τ) :
    EncodesCausality τ_or τ :=
  encodesCausality_of_isProperTimeFunction hg hanti hprop

/-- A function `τ : X → ℝ` is a proper time function if and only if it is a time function whose
level sets are all compact Lipschitz Cauchy surfaces. -/
theorem proper_iff_forall_compact_cauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} (τ : X → ℝ) :
    IsProperTimeFunction τ_or τ ↔
      IsTimeFunction τ_or τ ∧
        ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a}) ∧ IsLipCauchySurface τ_or (τ ⁻¹' {a}) :=
  isProperTimeFunction_iff_forall_compact_isLipCauchySurface hg τ

/-- Every spacetime admitting a proper time function is Lipschitz globally hyperbolic. -/
theorem isLipGloballyHyperbolic_of_proper (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hprop : IsProperTimeFunction τ_or τ) :
    IsLipGloballyHyperbolic n g τ_or :=
  isLipGloballyHyperbolic_of_isProperTimeFunction hg hprop

/-- On a Lipschitz globally hyperbolic spacetime, any locally anti-Lipschitz time function whose
level sets are all Lipschitz Cauchy surfaces globally encodes causality. -/
theorem bgglobal_theorem {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hgh : IsLipGloballyHyperbolic n g τ_or)
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsLipCauchySurface τ_or (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ :=
  encodesCausality_of_forall_isLipCauchySurface
    ((isLipGloballyHyperbolic_iff n g τ_or).mp hgh).1 hτ hS

/-- If `τ` is a locally anti-Lipschitz time function whose level sets are all future Cauchy
hypersurfaces, then `τ` globally encodes causality and the spacetime is Lipschitz globally
hyperbolic. -/
theorem bgglobal_remark_futureCauchy (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ ∧ IsLipGloballyHyperbolic n g τ_or :=
  ⟨encodesCausality_of_forall_isFutureCauchy hg hτ hS,
    isLipGloballyHyperbolic_of_forall_isFutureCauchy hg hτ.isTimeFunction hS⟩

/-- Every nonempty hypersurface that is both future Cauchy and past Cauchy is a Lipschitz Cauchy
surface. -/
theorem isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_ne : S.Nonempty) (hFut : IsFutureCauchy τ_or S)
    (hPast : IsPastCauchy τ_or S) :
    IsLipCauchySurface τ_or S :=
  (isLipCauchySurface_iff_isFutureCauchy_and_isPastCauchy hg hS_ne).mpr ⟨hFut, hPast⟩

/-- Every subset that is both future Cauchy and past Cauchy is preconnected. -/
theorem isPreconnected_of_both_future_and_past_cauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hFut : IsFutureCauchy τ_or S)
    (hPast : IsPastCauchy τ_or S) :
    IsPreconnected S :=
  isPreconnected_of_isFutureCauchy_and_isPastCauchy hg hFut hPast

/-- If `τ` is a time function on a smooth Lorentzian spacetime such that every level set
`τ ⁻¹' {a}` (`a ∈ range τ`) is future causally complete, then every level set of `τ` is future
Cauchy and the spacetime is Lipschitz globally hyperbolic. -/
theorem fcc_lemma (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ)
    (hS : ∀ a ∈ range τ, IsFutureCausallyComplete τ_or (τ ⁻¹' {a})) :
    (∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a})) ∧ IsLipGloballyHyperbolic n g τ_or := by
  have hfut : ∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a}) := fun a _ ↦ by
    let Sa : Set X := τ ⁻¹' {a}
    have hSa_cl : IsClosed Sa := isClosed_singleton.preimage hτ.continuous
    have hSa_ac : IsAcausalHypersurface τ_or Sa := isAcausalHypersurface_levelSet hτ a
    rw [isFutureCauchy_iff]
    refine ⟨hSa_ac, eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_⟩
    obtain ⟨η, hη, hη_hor⟩ :=
      exists_pastInextendible_subset_futureCauchyHorizon hg hSa_cl hSa_ac hq
    obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    let q_seq : ℕ → X := fun k ↦ η (k : ℝ)
    have hq_cl : ∀ k : ℕ, q_seq k ∈ closure (futureCauchyDev τ_or Sa) := fun k ↦
      ((mem_futureCauchyHorizon_iff τ_or Sa (q_seq k)).mp
        (hη_hor (k : ℝ) (Nat.cast_nonneg k))).1
    have ht_ex : ∀ k : ℕ, ∃ t ≥ 0, timelikeFlow τ_or g_R t (q_seq k) ∈ Sa := fun k ↦
      exists_timelikeFlow_mem_of_mem_closure_futureCauchyDev
        hSa_cl hSa_ac.isAcausal g_R hcomp (hq_cl k)
    choose t_seq ht_nn ht_Sa using ht_ex
    have hη_anti : StrictAntiOn (τ ∘ η) (Ici 0) :=
      Manifold.IsTimeFunction.strictAntiOn_of_isPastInextendibleLipCausalFrom hτ hη
    have ha_le : ∀ k : ℕ, a ≤ τ (q_seq k) := fun k ↦ by
      have hanti := (strictAnti_timeFunction_comp_timelikeFlow
        τ_or g_R hcomp hτ (q_seq k)).antitone (ht_nn k)
      have h0 : τ (timelikeFlow τ_or g_R 0 (q_seq k)) = τ (q_seq k) := by
        rw [timelikeFlow_zero]
      have ht : τ (timelikeFlow τ_or g_R (t_seq k) (q_seq k)) = a := ht_Sa k
      linarith
    let b : ℝ := ⨅ k : ℕ, τ (q_seq k)
    have hb_bdd : BddBelow (range fun k : ℕ ↦ τ (q_seq k)) :=
      ⟨a, by rintro _ ⟨k, rfl⟩; exact ha_le k⟩
    have ha_le_b : a ≤ b := le_ciInf ha_le
    have hb_lt : ∀ k : ℕ, b < τ (q_seq k) := fun k ↦
      (ciInf_le hb_bdd (k + 1)).trans_lt <| by
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        exact hη_anti (Nat.cast_nonneg k) (Nat.cast_nonneg (k + 1)) hlt
    have hq_tend_b : Tendsto (fun k : ℕ ↦ τ (q_seq k)) atTop (𝓝 b) :=
      tendsto_atTop_ciInf (fun j k hjk ↦
        hη_anti.antitoneOn (Nat.cast_nonneg j) (Nat.cast_nonneg k) (Nat.cast_le.mpr hjk))
        hb_bdd
    have hivt : ∀ k : ℕ, ∃ u ∈ Icc 0 (t_seq k),
        τ (timelikeFlow τ_or g_R u (q_seq k)) = b := fun k ↦ by
      have hcont : Continuous (fun t : ℝ ↦ τ (timelikeFlow τ_or g_R t (q_seq k))) :=
        hτ.continuous.comp (contMDiff_timelikeFlow_left τ_or g_R hcomp (q_seq k)).continuous
      have hfa : τ (timelikeFlow τ_or g_R (t_seq k) (q_seq k)) = a := ht_Sa k
      have hf0 : τ (timelikeFlow τ_or g_R 0 (q_seq k)) = τ (q_seq k) := by
        rw [timelikeFlow_zero]
      exact intermediate_value_Icc' (ht_nn k) hcont.continuousOn
        ⟨hfa.symm ▸ ha_le_b, hf0.symm ▸ (hb_lt k).le⟩
    choose u_seq hu_mem hu_eq using hivt
    let Sb : Set X := τ ⁻¹' {b}
    let r_seq : ℕ → X := fun k ↦ timelikeFlow τ_or g_R (u_seq k) (q_seq k)
    have hr_Sb : ∀ k : ℕ, r_seq k ∈ Sb := hu_eq
    have hb_range : b ∈ range τ := ⟨r_seq 0, hr_Sb 0⟩
    have hr_le_qk : ∀ k : ℕ, LipCausalLe τ_or (r_seq k) (q_seq k) := fun k ↦ by
      simpa only [r_seq, timelikeFlow_zero] using
        (isPastInextendible_timelikeFlow τ_or g_R hcomp (q_seq k)).lipCausalLe
          le_rfl (hu_mem k).1
    have hqk_le_q0 : ∀ k : ℕ, LipCausalLe τ_or (q_seq k) (q_seq 0) := fun k ↦ by
      simpa only [q_seq, Nat.cast_zero] using hη.lipCausalLe le_rfl (Nat.cast_nonneg k)
    have hr_le_q0 : ∀ k : ℕ, LipCausalLe τ_or (r_seq k) (q_seq 0) := fun k ↦
      (hr_le_qk k).trans (hqk_le_q0 k)
    have hq0_fut : q_seq 0 ∈ lipCausalFutureSet τ_or Sb :=
      (mem_lipCausalFutureSet_iff τ_or Sb (q_seq 0)).mpr ⟨r_seq 0, hr_Sb 0, hr_le_q0 0⟩
    obtain ⟨r, hr_mem_Sb, φ, hφ_mono, hr_tend⟩ :=
      (hS b hb_range).exists_tendsto_of_mem_lipCausalPast hq0_fut hr_Sb hr_le_q0
    have hSb_cl : IsClosed Sb := isClosed_singleton.preimage hτ.continuous
    have hSb_ac : IsAcausalHypersurface τ_or Sb := isAcausalHypersurface_levelSet hτ b
    have hr_int : r ∈ interior (cauchyDev τ_or Sb) :=
      subset_interior_cauchyDev_of_isClosed hg hSb_cl hSb_ac hr_mem_Sb
    have hflow_pre : (fun p : ℝ × X ↦ timelikeFlow τ_or g_R p.1 p.2) ⁻¹'
        interior (cauchyDev τ_or Sb) ∈ 𝓝 ((0 : ℝ), r) :=
      (continuous_timelikeFlow_uncurry τ_or g_R hcomp).continuousAt.preimage_mem_nhds
        (by simpa only [timelikeFlow_zero] using isOpen_interior.mem_nhds hr_int)
    obtain ⟨Ut, hUt, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hflow_pre
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hUt
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hIcc_dev : ∀ s ∈ Icc (-ε) ε, ∀ y ∈ W,
        timelikeFlow τ_or g_R s y ∈ cauchyDev τ_or Sb := fun s hs y hy ↦ by
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (abs_le.mpr hs).trans_lt (half_lt_self hδ_pos)
      exact interior_subset (hUW (mk_mem_prod (hδ_sub hs_ball) hy))
    let c : ℝ := τ (timelikeFlow τ_or g_R (-ε) r)
    have hbc : b < c := by
      have hr_b : τ r = b := hr_mem_Sb
      have hlt := strictAnti_timeFunction_comp_timelikeFlow τ_or g_R hcomp hτ r
        (neg_lt_zero.mpr hε_pos)
      dsimp only at hlt
      rwa [timelikeFlow_zero, hr_b] at hlt
    let m : ℝ := (b + c) / 2
    have hbm : b < m := by dsimp only [m]; linarith
    have hmc : m < c := by dsimp only [m]; linarith
    have hev_q : ∀ᶠ k in atTop, τ (q_seq (φ k)) < m :=
      (hq_tend_b.comp hφ_mono.tendsto_atTop) (Iio_mem_nhds hbm)
    have hc_tend : Tendsto (fun k : ℕ ↦ τ (timelikeFlow τ_or g_R (-ε) (r_seq (φ k))))
        atTop (𝓝 c) :=
      (hτ.continuous.tendsto _).comp <|
        ((contMDiff_timelikeFlow_right τ_or g_R hcomp (-ε)).continuous.tendsto r).comp hr_tend
    have hev_r : ∀ᶠ k in atTop, m < τ (timelikeFlow τ_or g_R (-ε) (r_seq (φ k))) :=
      hc_tend (Ioi_mem_nhds hmc)
    have hev_W : ∀ᶠ k in atTop, r_seq (φ k) ∈ W := hr_tend hW
    obtain ⟨k, hk_q, hk_r, hk_W⟩ := (hev_q.and (hev_r.and hev_W)).exists
    have hq_flow : timelikeFlow τ_or g_R (-u_seq (φ k)) (r_seq (φ k)) = q_seq (φ k) := by
      dsimp only [r_seq]
      rw [← timelikeFlow_add τ_or g_R hcomp (-u_seq (φ k)) (u_seq (φ k)) (q_seq (φ k)),
        neg_add_cancel, timelikeFlow_zero]
    have hu_lt_ε : u_seq (φ k) < ε := by
      have hlt_τ : τ (timelikeFlow τ_or g_R (-u_seq (φ k)) (r_seq (φ k))) <
          τ (timelikeFlow τ_or g_R (-ε) (r_seq (φ k))) := by
        rw [hq_flow]; exact hk_q.trans hk_r
      have hneg_lt : -ε < -u_seq (φ k) :=
        lt_of_not_ge fun hle ↦ hlt_τ.not_ge <|
          (strictAnti_timeFunction_comp_timelikeFlow
            τ_or g_R hcomp hτ (r_seq (φ k))).antitone hle
      linarith
    have hq_dev : q_seq (φ k) ∈ cauchyDev τ_or Sb := by
      rw [← hq_flow]
      exact hIcc_dev (-u_seq (φ k)) ⟨by linarith, by linarith [(hu_mem (φ k)).1]⟩
        (r_seq (φ k)) hk_W
    have hq_fut : q_seq (φ k) ∈ futureCauchyDev τ_or Sb := by
      refine ((mem_cauchyDev_iff τ_or Sb _).mp hq_dev).resolve_right fun hpast ↦ ?_
      obtain ⟨s, hs_nn, hs_Sb⟩ := (mem_pastCauchyDev_iff τ_or Sb _).mp hpast _
        (isFutureInextendible_timelikeFlow_neg τ_or g_R hcomp (q_seq (φ k)))
      have hanti := (strictAnti_timeFunction_comp_timelikeFlow
        τ_or g_R hcomp hτ (q_seq (φ k))).antitone (neg_nonpos.mpr hs_nn)
      have h0 : τ (timelikeFlow τ_or g_R 0 (q_seq (φ k))) = τ (q_seq (φ k)) := by
        rw [timelikeFlow_zero]
      have hs_eq : τ (timelikeFlow τ_or g_R (-s) (q_seq (φ k))) = b := hs_Sb
      linarith [hb_lt (φ k)]
    have hη_shift : IsPastInextendibleLipCausalFrom τ_or (q_seq (φ k))
        (fun s ↦ η ((φ k : ℝ) + s)) :=
      hη.shift (Nat.cast_nonneg (φ k))
    obtain ⟨s₀, hs₀_nn, hs₀_Sb⟩ := (mem_futureCauchyDev_iff τ_or Sb _).mp hq_fut _ hη_shift
    obtain ⟨N, hN⟩ := exists_nat_gt ((φ k : ℝ) + s₀)
    have hτ_N_lt : τ (q_seq N) < b := by
      have hs₀_eq : τ (η ((φ k : ℝ) + s₀)) = b := hs₀_Sb
      have hlt := hη_anti (add_nonneg (Nat.cast_nonneg (φ k)) hs₀_nn) (Nat.cast_nonneg N) hN
      dsimp only [Function.comp_apply] at hlt
      exact hs₀_eq ▸ hlt
    exact (ciInf_le hb_bdd N).not_gt hτ_N_lt
  exact ⟨hfut, isLipGloballyHyperbolic_of_forall_isFutureCauchy hg hτ hfut⟩

/-- If `τ` is a locally anti-Lipschitz time function whose level sets are all future causally
complete, then `τ` globally encodes causality and the spacetime is Lipschitz globally
hyperbolic. -/
theorem gglobal_theorem (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsFutureCausallyComplete τ_or (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ ∧ IsLipGloballyHyperbolic n g τ_or := by
  obtain ⟨hfut, hgh⟩ := fcc_lemma hg hτ.isTimeFunction hS
  exact ⟨encodesCausality_of_forall_isFutureCauchy hg hτ hfut, hgh⟩

/-- If `τ` is a locally anti-Lipschitz time function whose level sets are all compact, then `τ`
globally encodes causality and the spacetime is Lipschitz globally hyperbolic. -/
theorem gglobal2_corollary (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hcomp : ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ ∧ IsLipGloballyHyperbolic n g τ_or :=
  gglobal_theorem hg hτ fun a ha ↦
    isFutureCausallyComplete_of_isCompact
      (isAcausalHypersurface_levelSet hτ.isTimeFunction a) (hcomp a ha)

/-- If `τ` is a time function whose level sets are all compact, then every level set of `τ` is a
Lipschitz Cauchy surface. -/
theorem gglobal2_remark_cauchy (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (hcomp : ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a})) :
    ∀ a ∈ range τ, IsLipCauchySurface τ_or (τ ⁻¹' {a}) := by
  have hfut : ∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a}) :=
    (fcc_lemma hg hτ fun a ha ↦
      isFutureCausallyComplete_of_isCompact (isAcausalHypersurface_levelSet hτ a)
        (hcomp a ha)).1
  have hτ_neg : IsTimeFunction (reverseTimeOrientation τ_or) (-τ) :=
    isTimeFunction_reverseTimeOrientation_neg hτ
  have hpre_neg : ∀ c : ℝ, (-τ) ⁻¹' {c} = τ ⁻¹' {-c} := fun c ↦ by
    ext x
    simp only [mem_preimage, Pi.neg_apply, mem_singleton_iff, neg_eq_iff_eq_neg]
  have hneg_range : ∀ c ∈ range (-τ), -c ∈ range τ := fun c ⟨x, hx⟩ ↦
    ⟨x, by simpa only [Pi.neg_apply, neg_eq_iff_eq_neg] using hx⟩
  have hfut_neg : ∀ c ∈ range (-τ),
      IsFutureCauchy (reverseTimeOrientation τ_or) ((-τ) ⁻¹' {c}) :=
    (fcc_lemma hg hτ_neg fun c hc ↦
      isFutureCausallyComplete_of_isCompact (isAcausalHypersurface_levelSet hτ_neg c)
        (by rw [hpre_neg c]; exact hcomp (-c) (hneg_range c hc))).1
  intro a ha
  have ha_ne : (τ ⁻¹' {a}).Nonempty := by
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, hx⟩
  have hneg_a : -a ∈ range (-τ) := by
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, by simp only [Pi.neg_apply, hx]⟩
  have hPast_a : IsPastCauchy τ_or (τ ⁻¹' {a}) := by
    rw [← isFutureCauchy_reverseTimeOrientation_iff]
    have h := hfut_neg (-a) hneg_a
    rwa [hpre_neg (-a), neg_neg] at h
  exact isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy hg ha_ne (hfut a ha) hPast_a

end FutureCausalCompleteness

section PiecewiseSmoothNullDistanceEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem reverseTimeOrientation_idem (τ_or : TimeOrientation g) :
    reverseTimeOrientation (reverseTimeOrientation τ_or) = τ_or := by
  refine TimeOrientation.ext (ContMDiffSection.ext fun x ↦ ?_)
  change (reverseTimeOrientation (reverseTimeOrientation τ_or)) x = τ_or x
  simp only [reverseTimeOrientation_apply, neg_neg]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isPiecewiseCausalCurveOn_reverseTimeOrientation_iff (τ_or : TimeOrientation g)
    (β : ℝ → X) (a b : ℝ) :
    IsPiecewiseCausalCurveOn (reverseTimeOrientation τ_or) β a b ↔
      IsPiecewiseCausalCurveOn τ_or β a b := by
  have hhalf : ∀ (σ_or : TimeOrientation g),
      IsPiecewiseCausalCurveOn σ_or β a b →
        IsPiecewiseCausalCurveOn (reverseTimeOrientation σ_or) β a b := fun σ_or h ↦ by
    rcases (isPiecewiseCausalCurveOn_iff σ_or β a b).mp h with ⟨k, p, hpa, hpb, hp, hpc⟩
    refine (isPiecewiseCausalCurveOn_iff (reverseTimeOrientation σ_or) β a b).mpr
      ⟨k, p, hpa, hpb, hp, fun i ↦ ⟨(hpc i).1, ?_⟩⟩
    rcases (hpc i).2 with hf | hp'
    · exact Or.inr fun t ht ↦ by
        rw [reverseTimeOrientation_idem]
        exact hf t ht
    · exact Or.inl hp'
  refine ⟨fun h ↦ ?_, hhalf τ_or⟩
  have h' := hhalf (reverseTimeOrientation τ_or) h
  rwa [reverseTimeOrientation_idem] at h'

omit [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] in
private theorem nullELength_neg (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) :
    nullELength (-τ) β a b = nullELength τ β a b := by
  simp only [nullELength_def, eVariationOn, Function.comp_apply, Pi.neg_apply, edist_neg_neg]

private theorem exists_piecewiseCausal_approx_future (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (β : ℝ → X) (a' b' : ℝ),
      IsPiecewiseCausalCurveOn τ_or β a' b' ∧ β a' = γ a ∧ β b' = γ b ∧
        nullELength τ β a' b' ≤ nullELength τ γ a b + ENNReal.ofReal ε := by
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let x : X := γ a
  let y : X := γ b
  have hx_cont : Continuous (fun t : ℝ ↦ τ (timelikeFlow τ_or g_R t x)) :=
    hτ.continuous.comp (contMDiff_timelikeFlow_left τ_or g_R hcomp x).continuous
  obtain ⟨δ₁, hδ₁, hsub₁⟩ :=
    Metric.continuousAt_iff.mp (hx_cont.continuousAt (x := 0)) (ε / 4) (by positivity)
  let t₁ : ℝ := δ₁ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ₁
  let x' : X := timelikeFlow τ_or g_R t₁ x
  have hx_dist : |τ x' - τ x| < ε / 4 := by
    have hball : dist t₁ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      exact half_lt_self hδ₁
    have hd := hsub₁ hball
    simpa only [Function.comp_apply, timelikeFlow_zero, Real.dist_eq] using hd
  have hx'x : ChronoLt τ_or x' x := by
    simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp ht₁_pos x
  let β₁ : ℝ → X := fun s ↦ timelikeFlow τ_or g_R s x
  have hβ₁_past : IsPastCausalCurveOn τ_or β₁ 0 t₁ := by
    have h1 := (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp x).isFutureCausalCurveOn
      (neg_lt_zero.mpr ht₁_pos)
    have h1_rev := isFutureCausalCurveOn_reverse_reverseTimeOrientation h1 0
    have h1_rev' : IsFutureCausalCurveOn (reverseTimeOrientation τ_or) β₁ 0 t₁ := by
      simpa only [zero_sub, neg_zero, neg_neg, β₁] using h1_rev
    exact (isPastCausalCurveOn_iff _ _ _ _).mpr h1_rev'
  have hβ₁_len : nullELength τ β₁ 0 t₁ = ENNReal.ofReal |τ x' - τ x| := by
    simpa only [β₁, timelikeFlow_zero] using
      nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn hτ hβ₁_past.isLipPastCausalCurveOn
  have hy_cont : Continuous (fun t : ℝ ↦ τ (timelikeFlow τ_or g_R t y)) :=
    hτ.continuous.comp (contMDiff_timelikeFlow_left τ_or g_R hcomp y).continuous
  obtain ⟨δ₂, hδ₂, hsub₂⟩ :=
    Metric.continuousAt_iff.mp (hy_cont.continuousAt (x := 0)) (ε / 4) (by positivity)
  let t₂ : ℝ := δ₂ / 2
  have ht₂_pos : 0 < t₂ := half_pos hδ₂
  let y' : X := timelikeFlow τ_or g_R (-t₂) y
  have hy_dist : |τ y' - τ y| < ε / 4 := by
    have hball : dist (-t₂) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₂_pos]
      exact half_lt_self hδ₂
    have hd := hsub₂ hball
    simpa only [Function.comp_apply, timelikeFlow_zero, Real.dist_eq] using hd
  have hyy' : ChronoLt τ_or y y' := by
    simpa only [timelikeFlow_zero] using
      chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr ht₂_pos) y
  let β₃ : ℝ → X := fun s ↦ timelikeFlow τ_or g_R (s - t₂) y
  have hβ₃_past : IsPastCausalCurveOn τ_or β₃ 0 t₂ := by
    have h3 := (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp y).isFutureCausalCurveOn
      ht₂_pos
    have h3_rev := isFutureCausalCurveOn_reverse_reverseTimeOrientation h3 t₂
    have h3_rev' : IsFutureCausalCurveOn (reverseTimeOrientation τ_or) β₃ 0 t₂ := by
      simpa only [sub_self, sub_zero, neg_sub, β₃] using h3_rev
    exact (isPastCausalCurveOn_iff _ _ _ _).mpr h3_rev'
  have hβ₃_len : nullELength τ β₃ 0 t₂ = ENNReal.ofReal |τ y - τ y'| := by
    simpa only [β₃, zero_sub, sub_self, timelikeFlow_zero] using
      nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn hτ hβ₃_past.isLipPastCausalCurveOn
  have hxy : LipCausalLe τ_or x y :=
    (lipCausalLe_iff τ_or x y).mpr (Or.inr ⟨γ, a, b, hγ, rfl, rfl⟩)
  have hx'y' : ChronoLt τ_or x' y' := (hx'x.trans_lipCausalLe hg hxy).trans hyy'
  rw [chronoLt_iff] at hx'y'
  obtain ⟨δ, a₀, b₀, hδ, ha₀, hb₀⟩ := hx'y'
  have hδ_len : nullELength τ δ a₀ b₀ = ENNReal.ofReal |τ y' - τ x'| := by
    rw [nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ hδ.isLipFutureCausalCurveOn,
      ha₀, hb₀]
  obtain ⟨β₁₂, a₁₂, b₁₂, hβ₁₂, ha₁₂, hb₁₂, hl₁₂⟩ :=
    (IsPiecewiseCausalCurveOn.of_past hβ₁_past).exists_concat τ
      (IsPiecewiseCausalCurveOn.of_futureTimelike hδ)
      (by simp only [β₁]; exact ha₀.symm)
  obtain ⟨β, a', b', hβ, ha', hb', hl⟩ :=
    hβ₁₂.exists_concat τ (IsPiecewiseCausalCurveOn.of_past hβ₃_past)
      (hb₁₂.trans (by simp only [hb₀, β₃, zero_sub]; rfl))
  refine ⟨β, a', b', hβ, ha'.trans (ha₁₂.trans (by simp only [β₁, timelikeFlow_zero]; rfl)),
    hb'.trans (by simp only [β₃, sub_self, timelikeFlow_zero]; rfl), ?_⟩
  have hγ_len : nullELength τ γ a b = ENNReal.ofReal |τ y - τ x| :=
    nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ hγ
  have htri : |τ y' - τ x'| ≤ |τ y - τ x| + (ε / 4 + ε / 4) := by
    have hdec : τ y' - τ x' = (τ y' - τ y) + (τ y - τ x) + (τ x - τ x') := by ring
    rw [hdec]
    have hxx' : |τ x - τ x'| = |τ x' - τ x| := abs_sub_comm _ _
    have hle1 := abs_add_le ((τ y' - τ y) + (τ y - τ x)) (τ x - τ x')
    have hle2 := abs_add_le (τ y' - τ y) (τ y - τ x)
    linarith [hx_dist, hy_dist]
  have hsum :
      |τ x' - τ x| + |τ y' - τ x'| + |τ y - τ y'| ≤ |τ y - τ x| + ε := by
    have hyy'_abs : |τ y - τ y'| = |τ y' - τ y| := abs_sub_comm _ _
    linarith [hx_dist, hy_dist, htri]
  calc nullELength τ β a' b'
      = (nullELength τ β₁ 0 t₁ + nullELength τ δ a₀ b₀) + nullELength τ β₃ 0 t₂ := by
        rw [hl, hl₁₂]
    _ = ENNReal.ofReal |τ x' - τ x| + ENNReal.ofReal |τ y' - τ x'| +
          ENNReal.ofReal |τ y - τ y'| := by
        rw [hβ₁_len, hδ_len, hβ₃_len]
    _ = ENNReal.ofReal (|τ x' - τ x| + |τ y' - τ x'| + |τ y - τ y'|) := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
    _ ≤ ENNReal.ofReal (|τ y - τ x| + ε) := ENNReal.ofReal_le_ofReal hsum
    _ = nullELength τ γ a b + ENNReal.ofReal ε := by
        rw [hγ_len, ENNReal.ofReal_add (abs_nonneg _) hε.le]

private theorem exists_piecewiseCausal_approx (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (β' : ℝ → X) (a' b' : ℝ),
      IsPiecewiseCausalCurveOn τ_or β' a' b' ∧ β' a' = β a ∧ β' b' = β b ∧
        nullELength τ β' a' b' ≤ nullELength τ β a b + ENNReal.ofReal ε := by
  refine hβ.induction_on
    (P := fun u v ↦ ∀ δ : ℝ, 0 < δ → ∃ (β' : ℝ → X) (a' b' : ℝ),
      IsPiecewiseCausalCurveOn τ_or β' a' b' ∧ β' a' = β u ∧ β' b' = β v ∧
        nullELength τ β' a' b' ≤ nullELength τ β u v + ENNReal.ofReal δ)
    (fun u v hpiece δ hδ ↦ ?_) (fun u v w huv hvw ih₁ ih₂ δ hδ ↦ ?_) ε hε
  · rcases hpiece with hf | hp
    · exact exists_piecewiseCausal_approx_future hg hτ hf hδ
    · have hfut_rev : IsLipFutureCausalCurveOn (reverseTimeOrientation τ_or) β u v :=
        (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or β u v).mp hp
      obtain ⟨β', a', b', hβ', ha', hb', hle⟩ :=
        exists_piecewiseCausal_approx_future hg (isTimeFunction_reverseTimeOrientation_neg hτ)
          hfut_rev hδ
      rw [isPiecewiseCausalCurveOn_reverseTimeOrientation_iff] at hβ'
      rw [nullELength_neg, nullELength_neg] at hle
      exact ⟨β', a', b', hβ', ha', hb', hle⟩
  · obtain ⟨β₁, a₁, b₁, h₁, ha₁, hb₁, hl₁⟩ := ih₁ (δ / 2) (half_pos hδ)
    obtain ⟨β₂, a₂, b₂, h₂, ha₂, hb₂, hl₂⟩ := ih₂ (δ / 2) (half_pos hδ)
    obtain ⟨β', a', b', hβ', ha', hb', hl'⟩ := h₁.exists_concat τ h₂ (hb₁.trans ha₂.symm)
    refine ⟨β', a', b', hβ', ha'.trans ha₁, hb'.trans hb₂, ?_⟩
    have hsplit : nullELength τ β u w = nullELength τ β u v + nullELength τ β v w :=
      (nullELength_add_of_mem_Icc τ β huv.le hvw.le).symm
    have hδ_sum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
    calc nullELength τ β' a' b'
        = nullELength τ β₁ a₁ b₁ + nullELength τ β₂ a₂ b₂ := hl'
      _ ≤ (nullELength τ β u v + ENNReal.ofReal (δ / 2)) +
            (nullELength τ β v w + ENNReal.ofReal (δ / 2)) := add_le_add hl₁ hl₂
      _ = (nullELength τ β u v + nullELength τ β v w) +
            (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2)) := by
          ac_rfl
      _ = nullELength τ β u w + ENNReal.ofReal δ := by
          rw [hsplit, hδ_sum]

/-- On every smooth Lorentzian spacetime with a time function `τ`, the piecewise-smooth null
distance `piecewiseNullEDist τ_or τ` equals the locally Lipschitz null distance `nullEDist`. -/
theorem piecewiseNullEDist_eq_nullEDist (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (x y : X) :
    piecewiseNullEDist τ_or τ x y = nullEDist τ_or τ x y := by
  refine le_antisymm ?_ (nullEDist_le_piecewiseNullEDist τ_or τ x y)
  by_cases hxy : x = y
  · subst hxy; simp only [piecewiseNullEDist_self, zero_le]
  rw [nullEDist_eq_iInf_of_ne τ_or τ hxy]
  refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
    le_iInf fun ha ↦ le_iInf fun hb ↦ ?_
  by_cases htop : nullELength τ β a b = ⊤
  · simp only [htop, le_top]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨β', a', b', hβ', ha', hb', hle⟩ :=
    exists_piecewiseCausal_approx hg hτ hβ (NNReal.coe_pos.mpr hε)
  exact (piecewiseNullEDist_le_nullELength hβ' (ha'.trans ha) (hb'.trans hb)).trans
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hle)

/-- On every smooth Lorentzian spacetime with a time function `τ`, the real-valued piecewise-smooth
null distance `piecewiseNullDist τ_or τ` equals `nullDist τ_or τ`. -/
theorem piecewiseNullDist_eq_nullDist (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (x y : X) :
    piecewiseNullDist τ_or τ x y = nullDist τ_or τ x y := by
  rw [piecewiseNullDist_def, nullDist_def, piecewiseNullEDist_eq_nullEDist hg hτ]

/-- Global causality encoding holds in terms of `piecewiseNullDist` whenever it holds for
`nullDist`. -/
theorem encodesCausality_iff_piecewiseNullDist (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) :
    EncodesCausality τ_or τ ↔
      ∀ p q : X, LipCausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p := by
  simp only [encodesCausality_iff, piecewiseNullDist_eq_nullDist hg hτ]

/-- **Sakovich--Sormani proper time theorem (`main.tex:344`, Theorem 1)** expressed directly with
the piecewise-smooth null distance `piecewiseNullDist`. -/
theorem ssglobal_theorem_piecewiseNullDist (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hanti : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hprop : IsProperTimeFunction τ_or τ) :
    ∀ p q : X, LipCausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p :=
  (encodesCausality_iff_piecewiseNullDist hg hanti.isTimeFunction).mp
    (ssglobal_theorem hg hanti hprop)

/-- **Burtscher--García-Heveling future-Cauchy remark (`main.tex:360`)** expressed directly with
the piecewise-smooth null distance `piecewiseNullDist`. -/
theorem bgglobal_remark_futureCauchy_piecewiseNullDist (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a})) :
    (∀ p q : X, LipCausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p) ∧
      IsLipGloballyHyperbolic n g τ_or :=
  ⟨(encodesCausality_iff_piecewiseNullDist hg hτ.isTimeFunction).mp
      (bgglobal_remark_futureCauchy hg hτ hS).1,
    (bgglobal_remark_futureCauchy hg hτ hS).2⟩

/-- **Galloway's main theorem (`main.tex:371`, Theorem 3)** expressed directly with the
piecewise-smooth null distance `piecewiseNullDist`. -/
theorem gglobal_theorem_piecewiseNullDist (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsFutureCausallyComplete τ_or (τ ⁻¹' {a})) :
    (∀ p q : X, LipCausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p) ∧
      IsLipGloballyHyperbolic n g τ_or :=
  ⟨(encodesCausality_iff_piecewiseNullDist hg hτ.isTimeFunction).mp
      (gglobal_theorem hg hτ hS).1,
    (gglobal_theorem hg hτ hS).2⟩

/-- **Galloway's compact-slice corollary (`main.tex:402`, Corollary 5)** expressed directly with the
piecewise-smooth null distance `piecewiseNullDist`. -/
theorem gglobal2_corollary_piecewiseNullDist (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hcomp : ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a})) :
    (∀ p q : X, LipCausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p) ∧
      IsLipGloballyHyperbolic n g τ_or :=
  ⟨(encodesCausality_iff_piecewiseNullDist hg hτ.isTimeFunction).mp
      (gglobal2_corollary hg hτ hcomp).1,
    (gglobal2_corollary hg hτ hcomp).2⟩

end PiecewiseSmoothNullDistanceEquiv

section PiecewiseSmoothCauchyEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isInextendibleFutureCausalCurve_neg_iff (τ_or : TimeOrientation g) (γ : ℝ → X) :
    IsInextendibleFutureCausalCurve (reverseTimeOrientation τ_or) (fun t ↦ γ (-t)) ↔
      IsInextendibleFutureCausalCurve τ_or γ := by
  have hhalf : ∀ (σ_or : TimeOrientation g) (δ : ℝ → X),
      IsInextendibleFutureCausalCurve σ_or δ →
        IsInextendibleFutureCausalCurve (reverseTimeOrientation σ_or) (fun t ↦ δ (-t)) := by
    intro σ_or δ hδ
    rw [isInextendibleFutureCausalCurve_iff] at hδ ⊢
    refine ⟨fun a b hab ↦ ?_, fun ⟨p, hp⟩ ↦ hδ.2.2 ⟨p, ?_⟩, fun ⟨q, hq⟩ ↦ hδ.2.1 ⟨q, ?_⟩⟩
    · have h := isFutureCausalCurveOn_reverse_reverseTimeOrientation
        (hδ.1 (-b) (-a) (by linarith)) 0
      simpa only [zero_sub, neg_neg] using h
    · exact (hp.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
        simp only [Function.comp_apply, neg_neg]
    · exact (hq.comp tendsto_neg_atTop_atBot).congr fun t ↦ by
        simp only [Function.comp_apply, neg_neg]
  refine ⟨fun h ↦ ?_, hhalf τ_or γ⟩
  have h' := hhalf (reverseTimeOrientation τ_or) (fun t ↦ γ (-t)) h
  simpa only [reverseTimeOrientation_idem, neg_neg] using h'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isCauchySurface_reverseTimeOrientation_iff (τ_or : TimeOrientation g)
    (S : Set X) :
    IsCauchySurface (reverseTimeOrientation τ_or) S ↔ IsCauchySurface τ_or S := by
  rw [isCauchySurface_iff, isCauchySurface_iff]
  refine ⟨fun h γ hγ ↦ ?_, fun h γ hγ ↦ ?_⟩
  · obtain ⟨t, ht, huniq⟩ :=
      h (fun s ↦ γ (-s)) ((isInextendibleFutureCausalCurve_neg_iff τ_or γ).mpr hγ)
    refine ⟨-t, by simpa only [neg_neg] using ht, fun s hs ↦ ?_⟩
    have hs' := huniq (-s) (by simpa only [neg_neg] using hs)
    linarith
  · have hγ_neg : IsInextendibleFutureCausalCurve (reverseTimeOrientation τ_or)
        (fun t ↦ (fun s ↦ γ (-s)) (-t)) := by
      simpa only [neg_neg] using hγ
    obtain ⟨t, ht, huniq⟩ := h (fun s ↦ γ (-s))
      ((isInextendibleFutureCausalCurve_neg_iff τ_or (fun s ↦ γ (-s))).mp hγ_neg)
    refine ⟨-t, by simpa only [neg_neg] using ht, fun s hs ↦ ?_⟩
    have hs' := huniq (-s) (by simpa only [neg_neg] using hs)
    linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem lipCausalLe_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (x y : X) :
    LipCausalLe (reverseTimeOrientation τ_or) x y ↔ LipCausalLe τ_or y x := by
  have hhalf : ∀ (σ_or : TimeOrientation g) (u v : X),
      LipCausalLe σ_or u v → LipCausalLe (reverseTimeOrientation σ_or) v u := fun σ_or u v huv ↦ by
    rcases (lipCausalLe_iff σ_or u v).mp huv with rfl | ⟨γ, a, b, hγ, ha, hb⟩
    · exact LipCausalLe.refl _ _
    · exact (lipCausalLe_iff (reverseTimeOrientation σ_or) v u).mpr <|
        Or.inr ⟨fun t ↦ γ (a + b - t), a, b,
          isLipFutureCausalCurveOn_reverse_reverseTimeOrientation hγ,
          by simp only [add_sub_cancel_left, hb], by simp only [add_sub_cancel_right, ha]⟩
  refine ⟨fun h ↦ ?_, hhalf τ_or y x⟩
  have h' := hhalf (reverseTimeOrientation τ_or) x y h
  rwa [reverseTimeOrientation_idem] at h'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isLipGloballyHyperbolic_reverseTimeOrientation_iff (τ_or : TimeOrientation g) :
    IsLipGloballyHyperbolic n g (reverseTimeOrientation τ_or) ↔
      IsLipGloballyHyperbolic n g τ_or := by
  simp only [isLipGloballyHyperbolic_iff, isLipCausalSpacetime_iff,
    lipCausalLe_reverseTimeOrientation_iff]
  refine ⟨fun ⟨hg, hc, hcomp⟩ ↦ ⟨hg, fun x y hxy hyx ↦ (hc y x hxy hyx).symm, fun x y ↦ ?_⟩,
    fun ⟨hg, hc, hcomp⟩ ↦ ⟨hg, fun x y hxy hyx ↦ (hc y x hxy hyx).symm, fun x y ↦ ?_⟩⟩
  · have heq : lipCausalSegment τ_or x y = lipCausalSegment (reverseTimeOrientation τ_or) y x := by
      ext z
      simp only [mem_lipCausalSegment_iff, lipCausalLe_reverseTimeOrientation_iff]
      exact and_comm
    rw [heq]; exact hcomp y x
  · have heq : lipCausalSegment (reverseTimeOrientation τ_or) x y = lipCausalSegment τ_or y x := by
      ext z
      simp only [mem_lipCausalSegment_iff, lipCausalLe_reverseTimeOrientation_iff]
      exact and_comm
    rw [heq]; exact hcomp y x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isFutureTimelikeCurveOn_affine_rescale {τ_or : TimeOrientation g}
    {α : ℝ → X} {a b r c₀ : ℝ} (hα : IsFutureTimelikeCurveOn τ_or α a b) (hr : 0 < r) :
    IsFutureTimelikeCurveOn τ_or (fun s ↦ α (r * s + c₀)) ((a - c₀) / r) ((b - c₀) / r) := by
  refine hα.induction_on
    (P := fun u v ↦
      IsFutureTimelikeCurveOn τ_or (fun s ↦ α (r * s + c₀)) ((u - c₀) / r) ((v - c₀) / r))
    (fun u v huv hsm hvel ↦ ?_) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  have huv' : (u - c₀) / r < (v - c₀) / r := div_lt_div_of_pos_right (sub_lt_sub_right huv c₀) hr
  have hmaps : MapsTo (fun s : ℝ ↦ r * s + c₀) (Icc ((u - c₀) / r) ((v - c₀) / r)) (Icc u v) :=
    fun s hs ↦ ⟨by have := (div_le_iff₀ hr).mp hs.1; linarith,
      by have := (le_div_iff₀ hr).mp hs.2; linarith⟩
  refine .of_contMDiffOn huv'
    (hsm.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffOn hmaps)
    fun t ht ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ r * s + c₀) r t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r).add_const c₀
  have hvc := curveVelocityWithin_comp (I := I) (γ := α) (φ := fun s : ℝ ↦ r * s + c₀)
    (s := Icc u v) (u := Icc ((u - c₀) / r) ((v - c₀) / r)) (t := t) (c := r)
    hd.hasDerivWithinAt hmaps (hsm.mdifferentiableOn (by simp) _ (hmaps ht))
    (uniqueDiffOn_Icc huv' t ht)
  change IsFutureTimelikeVector τ_or (α (r * t + c₀))
    (curveVelocityWithin I (α ∘ fun s : ℝ ↦ r * s + c₀)
      (Icc ((u - c₀) / r) ((v - c₀) / r)) t)
  rw [hvc]
  exact (hvel (r * t + c₀) (hmaps ht)).smul hr

private theorem not_forall_lt_of_isCauchySurface {τ_or : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ_or) {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) {a : ℝ}
    (hS : IsCauchySurface τ_or (τ ⁻¹' {a})) {γ : ℝ → X}
    (hγ : IsInextendibleLipFutureCausalCurve τ_or γ) (hlt : ∀ t : ℝ, τ (γ t) < a) : False := by
  have hγ' := (isInextendibleLipFutureCausalCurve_iff τ_or γ).mp hγ
  obtain ⟨hg, _, hseg_comp⟩ := (isLipGloballyHyperbolic_iff n g τ_or).mp hgh
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let toW : X → WithMetric g_R := WithMetric.toWithMetric g_R
  let U : Set X := {x : X | τ x < a}
  have hU : IsOpen U := isOpen_lt hτ.continuous continuous_const
  have hflow_near : ∀ (x₀ : X), x₀ ∈ U → ∀ {V : Set X} (hV : IsOpen V) (hx₀ : x₀ ∈ V) {ε : ℝ}
      (hε : 0 < ε), ∃ p : X, p ∈ V ∧ ChronoLtIn τ_or U p x₀ ∧ dist (toW p) (toW x₀) < ε := by
    intro x₀ hx₀U V hV hx₀ ε hε
    have hfc : Continuous (fun r : ℝ ↦ timelikeFlow τ_or g_R r x₀) :=
      (contMDiff_timelikeFlow_left τ_or g_R hcomp x₀).continuous
    have hV_nhds : (fun r : ℝ ↦ timelikeFlow τ_or g_R r x₀) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      (hfc.continuousAt (x := 0)).preimage_mem_nhds
        (by simpa only [timelikeFlow_zero] using hV.mem_nhds hx₀)
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let t : ℝ := min (δ₁ / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hε)
    have ht_ball₁ : t ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hdist_t : dist (toW (timelikeFlow τ_or g_R t x₀)) (toW x₀) < ε := by
      have hlip := (lipschitzOnWith_timelikeFlow_Ici τ_or g_R hcomp x₀).dist_le_mul
        t (mem_Ici.mpr ht_pos.le) 0 self_mem_Ici
      simp only [Function.comp_apply, timelikeFlow_zero, NNReal.coe_one, one_mul, Real.dist_eq,
        sub_zero, abs_of_pos ht_pos] at hlip
      have hte : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      exact hlip.trans_lt hte
    have hmaps_U : MapsTo (fun r ↦ timelikeFlow τ_or g_R r x₀) (Icc 0 t) U := fun r hr ↦ by
      have hle := (strictAnti_timeFunction_comp_timelikeFlow
        τ_or g_R hcomp hτ x₀).antitone hr.1
      rw [timelikeFlow_zero] at hle
      exact hle.trans_lt hx₀U
    exact ⟨timelikeFlow τ_or g_R t x₀, hsub₁ ht_ball₁,
      by simpa only [timelikeFlow_zero] using
        chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp ht_pos hmaps_U,
      hdist_t⟩
  let StepData (k : ℕ) :=
    {p : X // p ∈ U ∧ ChronoLtIn τ_or U p (γ k) ∧ dist (toW p) (toW (γ k)) < 1 / ((k : ℝ) + 1)}
  have hbase : StepData 0 := by
    have h₀ := hflow_near (γ 0) (hlt 0) hU (hlt 0) one_pos
    exact ⟨h₀.choose, h₀.choose_spec.1,
      by simpa only [Nat.cast_zero] using h₀.choose_spec.2.1,
      by simpa only [Nat.cast_zero, zero_add, div_one] using h₀.choose_spec.2.2⟩
  have hnext : ∀ (k : ℕ) (pk : StepData k),
      ∃ q : StepData (k + 1), ChronoLtIn τ_or U pk.1 q.1 := fun k ⟨pk, _, hk_ch, _⟩ ↦ by
    have hlt_k : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hch' : ChronoLtIn τ_or U pk (γ ((k + 1 : ℕ) : ℝ)) :=
      hk_ch.trans_isLipFutureCausalCurveOn hg hU (hγ'.1 (k : ℝ) ((k + 1 : ℕ) : ℝ) hlt_k)
        (fun t _ ↦ hlt t) rfl rfl
    let V : Set X := U ∩ chronoFutureIn τ_or U pk
    have hV : IsOpen V := hU.inter (isOpen_chronoFutureIn τ_or hU pk)
    have hmemV : γ ((k + 1 : ℕ) : ℝ) ∈ V := ⟨hlt _, (mem_chronoFutureIn_iff τ_or U pk _).mpr hch'⟩
    obtain ⟨q, ⟨hqU, hq_ch⟩, hq_toγ, hq_dist⟩ :=
      hflow_near (γ ((k + 1 : ℕ) : ℝ)) (hlt _) hV hmemV
        (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1))
    exact ⟨⟨q, hqU, hq_toγ, hq_dist⟩, (mem_chronoFutureIn_iff τ_or U pk q).mp hq_ch⟩
  let seq : ∀ k : ℕ, StepData k := Nat.rec hbase fun k pk ↦ (hnext k pk).choose
  have hseq_ch : ∀ k : ℕ, ChronoLtIn τ_or U (seq k).1 (seq (k + 1)).1 :=
    fun k ↦ (hnext k (seq k)).choose_spec
  have hex_piece : ∀ k : ℕ, ∃ ηk : ℝ → X,
      IsFutureCausalCurveOn τ_or ηk (k : ℝ) ((k + 1 : ℕ) : ℝ) ∧
      MapsTo ηk (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) U ∧
      ηk (k : ℝ) = (seq k).1 ∧ ηk ((k + 1 : ℕ) : ℝ) = (seq (k + 1)).1 := fun k ↦ by
    obtain ⟨α, a₀, b₀, hα, ha₀, hb₀⟩ := (chronoLtIn_iff _ _ _ _).mp (hseq_ch k)
    rw [isFutureTimelikeCurveOnIn_iff] at hα
    let r : ℝ := b₀ - a₀
    have hr : 0 < r := sub_pos.mpr hα.1.lt
    let c₀ : ℝ := a₀ - r * (k : ℝ)
    let ηk : ℝ → X := fun s ↦ α (r * s + c₀)
    have ha_eq : (a₀ - c₀) / r = (k : ℝ) := by
      dsimp only [c₀]
      rw [sub_sub_cancel, mul_comm, mul_div_cancel_right₀ _ hr.ne']
    have hb_eq : (b₀ - c₀) / r = ((k + 1 : ℕ) : ℝ) := by
      dsimp only [c₀]
      rw [show b₀ - (a₀ - r * (k : ℝ)) = r * ((k + 1 : ℕ) : ℝ) by
        dsimp only [r]; push_cast; ring, mul_comm, mul_div_cancel_right₀ _ hr.ne']
    have htl := isFutureTimelikeCurveOn_affine_rescale (c₀ := c₀) hα.1 hr
    rw [ha_eq, hb_eq] at htl
    refine ⟨ηk, htl.isFutureCausalCurveOn, fun s hs ↦ hα.2 ?_, ?_, ?_⟩
    · refine ⟨by dsimp only [c₀]; nlinarith [hs.1], ?_⟩
      dsimp only [c₀, r]
      push_cast at hs
      nlinarith [hs.2]
    · dsimp only [ηk, c₀]
      rw [show r * (k : ℝ) + (a₀ - r * (k : ℝ)) = a₀ by ring, ha₀]
    · dsimp only [ηk, c₀, r]
      rw [show (b₀ - a₀) * ((k + 1 : ℕ) : ℝ) + (a₀ - (b₀ - a₀) * (k : ℝ)) = b₀ by
        push_cast; ring, hb₀]
  choose η hη_fc hη_maps hη_l hη_r using hex_piece
  let δ : ℝ → X := fun t ↦ if t ≤ 0 then timelikeFlow τ_or g_R (-t) (seq 0).1 else η (Nat.floor t) t
  have hδ_at_nat : ∀ k : ℕ, δ (k : ℝ) = (seq k).1 := fun k ↦ by
    cases k with
    | zero =>
      simp only [δ, Nat.cast_zero, le_rfl, ↓reduceIte, neg_zero, timelikeFlow_zero]
    | succ m =>
      have hpos : ¬ ((m + 1 : ℕ) : ℝ) ≤ 0 :=
        not_le.mpr (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
      have hfl : Nat.floor ((m + 1 : ℕ) : ℝ) = m + 1 := Nat.floor_natCast (m + 1)
      simp only [δ, hpos, ↓reduceIte, hfl]
      exact hη_l (m + 1)
  have hδ_eqOn : ∀ k : ℕ, EqOn δ (η k) (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun k t ht ↦ by
    by_cases ht0 : t ≤ 0
    · have hk0 : k = 0 := by
        by_contra hne
        have hpos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith [ht.1]
      subst hk0
      have ht_eq : t = 0 := le_antisymm ht0 (by simpa only [Nat.cast_zero] using ht.1)
      subst ht_eq
      simpa only [Nat.cast_zero] using (hδ_at_nat 0).trans (hη_l 0).symm
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      rcases ht.2.eq_or_lt with rfl | hlt_r
      · rw [hδ_at_nat (k + 1), hη_r k]
      · have hfl : Nat.floor t = k :=
          Nat.floor_eq_iff ht_pos.le |>.mpr ⟨ht.1, by exact_mod_cast hlt_r⟩
        simp only [δ, ht0, ↓reduceIte, hfl]
  have hδ_step : ∀ k : ℕ, IsFutureCausalCurveOn τ_or δ (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k ↦
    (hη_fc k).congr (hδ_eqOn k)
  have hδ_zero_nat : ∀ N : ℕ, 0 < N → IsFutureCausalCurveOn τ_or δ 0 (N : ℝ) := fun N hN ↦ by
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ k ih =>
      rcases k with _ | m
      · simpa only [Nat.cast_zero, Nat.zero_add] using hδ_step 0
      · exact (ih (Nat.succ_pos m)).trans (hδ_step (m + 1))
  have hδ_nonneg : ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → IsFutureCausalCurveOn τ_or δ a' b' :=
    fun a' b' ha' hab ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (max b' 1)
      have hN1 : 0 < N := by
        have : (1 : ℝ) ≤ N := (le_max_right b' 1).trans hN
        exact_mod_cast (by linarith : (0 : ℝ) < N)
      have hbN : b' ≤ N := (le_max_left b' 1).trans hN
      exact (hδ_zero_nat N hN1).mono ha' hab hbN
  have hδ_nonpos : ∀ a' b' : ℝ, a' < b' → b' ≤ 0 → IsFutureCausalCurveOn τ_or δ a' b' :=
    fun a' b' hab hb' ↦ by
      have htl := (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp
        (seq 0).1).isFutureCausalCurveOn hab
      refine htl.congr fun t ht ↦ ?_
      have ht0 : t ≤ 0 := ht.2.trans hb'
      simp only [δ, ht0, ↓reduceIte]
  have hδ_fc : ∀ a' b' : ℝ, a' < b' → IsFutureCausalCurveOn τ_or δ a' b' := fun a' b' hab ↦ by
    rcases le_or_gt 0 a' with ha' | ha'
    · exact hδ_nonneg a' b' ha' hab
    · rcases le_or_gt b' 0 with hb' | hb'
      · exact hδ_nonpos a' b' hab hb'
      · exact (hδ_nonpos a' 0 ha' le_rfl).trans (hδ_nonneg 0 b' le_rfl hb')
  have hδ_not_bot : ¬ ∃ q : X, Tendsto δ atBot (𝓝 q) := by
    rintro ⟨q, hq⟩
    have h_neg : Tendsto (fun t : ℝ ↦ timelikeFlow τ_or g_R t (seq 0).1) atTop (𝓝 q) := by
      have h1 : Tendsto (fun t : ℝ ↦ δ (-t)) atTop (𝓝 q) := hq.comp tendsto_neg_atTop_atBot
      refine h1.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      have hnt : -t ≤ 0 := neg_nonpos.mpr ht
      simp only [δ, hnt, ↓reduceIte, neg_neg]
    exact not_exists_tendsto_timelikeFlow_atTop τ_or g_R hcomp (seq 0).1 ⟨q, h_neg⟩
  have hδ_not_top : ¬ ∃ q : X, Tendsto δ atTop (𝓝 q) := by
    rintro ⟨q, hq⟩
    have hp_tend : Tendsto (fun k : ℕ ↦ (seq k).1) atTop (𝓝 q) := by
      have heq : (fun k : ℕ ↦ (seq k).1) = fun k : ℕ ↦ δ (k : ℝ) :=
        funext fun k ↦ (hδ_at_nat k).symm
      rw [heq]
      exact hq.comp tendsto_natCast_atTop_atTop
    have hγ_tend : Tendsto (fun k : ℕ ↦ γ (k : ℝ)) atTop (𝓝 q) := by
      have hp_w : Tendsto (fun k : ℕ ↦ toW (seq k).1) atTop (𝓝 (toW q)) :=
        (WithMetric.continuous_toWithMetric.tendsto q).comp hp_tend
      have hd_zero : Tendsto (fun k : ℕ ↦ dist (toW (seq k).1) (toW (γ (k : ℝ)))) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (seq k).2.2.2.le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hγ_w : Tendsto (fun k : ℕ ↦ toW (γ (k : ℝ))) atTop (𝓝 (toW q)) := by
        rw [Metric.tendsto_nhds] at hp_w hd_zero ⊢
        intro ε hε
        filter_upwards [hp_w (ε / 2) (half_pos hε), hd_zero (ε / 2) (half_pos hε)] with k hk₁ hk₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk₂
        exact (dist_triangle_left (toW (γ (k : ℝ))) (toW q) (toW (seq k).1)).trans_lt (by linarith)
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        (WithMetric.continuous_ofWithMetric.tendsto (toW q)).comp hγ_w
    have hmaps_seg : MapsTo γ (Ici 0) (lipCausalSegment τ_or (γ 0) q) := fun t ht ↦ by
      refine (mem_lipCausalSegment_iff τ_or (γ 0) q (γ t)).mpr ⟨?_, ?_⟩
      · rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
        · exact LipCausalLe.refl _ _
        · exact (lipCausalLe_iff τ_or _ _).mpr
            (Or.inr ⟨γ, 0, t, hγ'.1 0 t ht_pos, rfl, rfl⟩)
      · have hcl : IsClosed {z : X × X | LipCausalLe τ_or z.1 z.2} :=
          Lorentzian.isClosed_lipCausalLe_of_compact_segments hg hseg_comp
        obtain ⟨K, hK⟩ := exists_nat_ge t
        have hev : ∀ᶠ k : ℕ in atTop, (γ t, γ (k : ℝ)) ∈ {z : X × X | LipCausalLe τ_or z.1 z.2} :=
          eventually_atTop.mpr ⟨K, fun k hk ↦ by
            have htk : t ≤ (k : ℝ) := hK.trans (by exact_mod_cast hk)
            rcases htk.eq_or_lt with heq | hlt_k
            · rw [heq]; exact LipCausalLe.refl _ _
            · exact (lipCausalLe_iff τ_or _ _).mpr
                (Or.inr ⟨γ, t, (k : ℝ), hγ'.1 t _ hlt_k, rfl, rfl⟩)⟩
        exact hcl.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hγ_tend) hev
    have hγ_from : IsFutureInextendibleLipCausalFrom τ_or (γ 0) γ :=
      (isFutureInextendibleLipCausalFrom_iff _ _ _).mpr
        ⟨rfl, fun u v _ huv ↦ hγ'.1 u v huv, hγ'.2.1⟩
    exact not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom hg hτ
      (hseg_comp (γ 0) q) hγ_from hmaps_seg
  have hδ_inext : IsInextendibleFutureCausalCurve τ_or δ :=
    (isInextendibleFutureCausalCurve_iff _ _).mpr ⟨hδ_fc, hδ_not_top, hδ_not_bot⟩
  obtain ⟨t, ht, -⟩ := (isCauchySurface_iff _ _).mp hS δ hδ_inext
  have hδ_U : δ t ∈ U := by
    by_cases ht0 : t ≤ 0
    · simp only [δ, ht0, ↓reduceIte]
      have hle := (strictAnti_timeFunction_comp_timelikeFlow
        τ_or g_R hcomp hτ (seq 0).1).antitone (neg_nonneg.mpr ht0)
      rw [timelikeFlow_zero] at hle
      exact hle.trans_lt (seq 0).2.1
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      simp only [δ, ht0, ↓reduceIte]
      refine hη_maps (Nat.floor t) ⟨Nat.floor_le ht_pos.le, ?_⟩
      exact_mod_cast (Nat.lt_floor_add_one t).le
  exact hδ_U.ne ht

/-- On a Lipschitz globally hyperbolic spacetime, every level set of a time function `τ` that is a
piecewise-smooth Cauchy surface (`IsCauchySurface`) is automatically a Lipschitz Cauchy surface
(`IsLipCauchySurface`). -/
theorem isLipCauchySurface_levelSet_of_isLipGloballyHyperbolic {τ_or : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ_or) {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (a : ℝ)
    (hS : IsCauchySurface τ_or (τ ⁻¹' {a})) :
    IsLipCauchySurface τ_or (τ ⁻¹' {a}) := by
  rw [isLipCauchySurface_iff]
  intro γ hγ
  have hγ' := (isInextendibleLipFutureCausalCurve_iff τ_or γ).mp hγ
  refine existsUnique_of_exists_of_unique ?_ fun t₁ t₂ ht₁ ht₂ ↦ by
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · have hlt := hτ.strictMono_of_isLipFutureCausalCurveOn (hγ'.1 t₁ t₂ h12)
        (left_mem_Icc.mpr h12.le) (right_mem_Icc.mpr h12.le) h12
      exact absurd ((ht₁ : τ (γ t₁) = a).trans (ht₂ : τ (γ t₂) = a).symm) hlt.ne
    · rfl
    · have hlt := hτ.strictMono_of_isLipFutureCausalCurveOn (hγ'.1 t₂ t₁ h21)
        (left_mem_Icc.mpr h21.le) (right_mem_Icc.mpr h21.le) h21
      exact absurd ((ht₂ : τ (γ t₂) = a).trans (ht₁ : τ (γ t₁) = a).symm) hlt.ne
  by_contra hnone
  push Not at hnone
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    (hγ'.1 (t - 1) (t + 1) (by linarith)).continuousOn.continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hsplit : ∀ t : ℝ, τ (γ t) < a ∨ a < τ (γ t) := fun t ↦ lt_or_gt_of_ne (hnone t)
  rcases hsplit 0 with hlt0 | hgt0
  · refine not_forall_lt_of_isCauchySurface hgh hτ hS hγ fun t ↦ ?_
    rcases hsplit t with hlt | hgt
    · exact hlt
    · exfalso
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc h0t
          (hτ.continuous.comp hγ_cont).continuousOn ⟨hlt0.le, hgt.le⟩
        exact hnone s hs
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht0
          (hτ.continuous.comp hγ_cont).continuousOn ⟨hlt0.le, hgt.le⟩
        exact hnone s hs
  · have hτ_neg : IsTimeFunction (reverseTimeOrientation τ_or) (-τ) :=
      isTimeFunction_reverseTimeOrientation_neg hτ
    have hgh_neg : IsLipGloballyHyperbolic n g (reverseTimeOrientation τ_or) :=
      (isLipGloballyHyperbolic_reverseTimeOrientation_iff τ_or).mpr hgh
    have hS_neg : IsCauchySurface (reverseTimeOrientation τ_or) ((-τ) ⁻¹' {-a}) := by
      have hpre_eq : (-τ) ⁻¹' {-a} = τ ⁻¹' {a} := by
        ext x; simp only [mem_preimage, Pi.neg_apply, mem_singleton_iff, neg_inj]
      rw [hpre_eq]
      exact (isCauchySurface_reverseTimeOrientation_iff τ_or _).mpr hS
    have hγ_neg : IsInextendibleLipFutureCausalCurve (reverseTimeOrientation τ_or)
        (fun t ↦ γ (-t)) := by
      rw [isInextendibleLipFutureCausalCurve_iff]
      refine ⟨fun u v huv ↦ ?_, ?_, ?_⟩
      · have h := (hγ'.1 (-v) (-u) (by linarith)).comp_sub_left 0
        have h' : IsLipPastCausalCurveOn τ_or (fun t ↦ γ (-t)) u v := by
          simpa only [zero_sub, neg_neg] using h
        exact (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or _ u v).mp h'
      · rintro ⟨p, hp⟩
        exact hγ'.2.2 ⟨p, (hp.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
          simp only [Function.comp_apply, neg_neg]⟩
      · rintro ⟨q, hq⟩
        exact hγ'.2.1 ⟨q, (hq.comp tendsto_neg_atTop_atBot).congr fun t ↦ by
          simp only [Function.comp_apply, neg_neg]⟩
    refine not_forall_lt_of_isCauchySurface hgh_neg hτ_neg hS_neg hγ_neg fun t ↦ ?_
    rcases hsplit (-t) with hlt | hgt
    · exfalso
      rcases le_total (-t) 0 with ht0 | h0t
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0
          (hτ.continuous.comp hγ_cont).continuousOn ⟨hlt.le, hgt0.le⟩
        exact hnone s hs
      · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' h0t
          (hτ.continuous.comp hγ_cont).continuousOn ⟨hlt.le, hgt0.le⟩
        exact hnone s hs
    · simp only [Pi.neg_apply, neg_lt_neg_iff]; exact hgt

/-- On a Lipschitz globally hyperbolic spacetime, `IsCauchySurface` and `IsLipCauchySurface`
coincide on every level set of a time function `τ`. -/
theorem isLipCauchySurface_levelSet_iff_isCauchySurface_of_isLipGloballyHyperbolic
    {τ_or : TimeOrientation g}
    (hgh : IsLipGloballyHyperbolic n g τ_or) {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (a : ℝ) :
    IsLipCauchySurface τ_or (τ ⁻¹' {a}) ↔ IsCauchySurface τ_or (τ ⁻¹' {a}) :=
  ⟨IsLipCauchySurface.isCauchySurface,
    isLipCauchySurface_levelSet_of_isLipGloballyHyperbolic hgh hτ a⟩

/-- On a globally hyperbolic spacetime (`IsGloballyHyperbolic`), every level set of a time
function `τ` that is a Cauchy surface (`IsCauchySurface`) is a Lipschitz Cauchy surface. -/
theorem isLipCauchySurface_levelSet_of_isGloballyHyperbolic {τ_or : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ_or) {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (a : ℝ)
    (hS : IsCauchySurface τ_or (τ ⁻¹' {a})) :
    IsLipCauchySurface τ_or (τ ⁻¹' {a}) :=
  isLipCauchySurface_levelSet_of_isLipGloballyHyperbolic
    (Lorentzian.isLipGloballyHyperbolic_of_isGloballyHyperbolic hgh) hτ a hS

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem causalLe_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (x y : X) :
    CausalLe (reverseTimeOrientation τ_or) x y ↔ CausalLe τ_or y x := by
  have hhalf : ∀ (σ_or : TimeOrientation g) (u v : X),
      CausalLe σ_or u v → CausalLe (reverseTimeOrientation σ_or) v u := fun σ_or u v huv ↦ by
    rcases (causalLe_iff σ_or u v).mp huv with rfl | ⟨γ, a, b, hγ, ha, hb⟩
    · exact CausalLe.refl _ _
    · exact (causalLe_iff (reverseTimeOrientation σ_or) v u).mpr <|
        Or.inr ⟨fun t ↦ γ (a + b - t), a, b,
          by simpa only [add_sub_cancel_right, add_sub_cancel_left] using
            isFutureCausalCurveOn_reverse_reverseTimeOrientation hγ (a + b),
          by simp only [add_sub_cancel_left, hb], by simp only [add_sub_cancel_right, ha]⟩
  refine ⟨fun h ↦ ?_, hhalf τ_or y x⟩
  have h' := hhalf (reverseTimeOrientation τ_or) x y h
  rwa [reverseTimeOrientation_idem] at h'

private theorem isClosed_causalFuture_of_compact_segments
    {τ_or : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (causalSegment τ_or u v)) (p : X) :
    IsClosed {y : X | CausalLe τ_or p y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨g_R, -, hcomp_R⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let q₀ : X := timelikeFlow τ_or g_R (-1) y
  have hq₀ : ChronoLt τ_or y q₀ := by
    simpa only [timelikeFlow_zero] using
      chronoLt_timelikeFlow_of_lt τ_or g_R hcomp_R (by norm_num : (-1 : ℝ) < 0) y
  let U : Set X := chronoPast τ_or q₀ \ causalSegment τ_or p q₀
  have hU_open : IsOpen U :=
    (isOpen_chronoPast τ_or q₀).sdiff (hcomp p q₀).isClosed
  have hy_U : y ∈ U :=
    ⟨(mem_chronoPast_iff _ _ _).mpr hq₀, fun hmem ↦ hy ((mem_causalSegment_iff _ _ _ _).mp hmem).1⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hy_U) fun z hz hle ↦ hz.2 ?_
  exact (mem_causalSegment_iff _ _ _ _).mpr ⟨hle, ((mem_chronoPast_iff _ _ _).mp hz.1).causalLe⟩

private theorem isClosed_causalPast_of_compact_segments
    {τ_or : TimeOrientation g} (hcomp : ∀ u v : X, IsCompact (causalSegment τ_or u v)) (q : X) :
    IsClosed {x : X | CausalLe τ_or x q} := by
  have hcomp_rev : ∀ u v : X, IsCompact (causalSegment (reverseTimeOrientation τ_or) u v) := by
    intro u v
    have heq : causalSegment (reverseTimeOrientation τ_or) u v = causalSegment τ_or v u := by
      ext z
      simp only [mem_causalSegment_iff, causalLe_reverseTimeOrientation_iff]
      exact and_comm
    rw [heq]
    exact hcomp v u
  simpa only [causalLe_reverseTimeOrientation_iff] using
    isClosed_causalFuture_of_compact_segments hcomp_rev q

/-- On any globally hyperbolic spacetime (`IsGloballyHyperbolic`), the piecewise-smooth causal
relation `CausalLe` and the locally Lipschitz causal relation `LipCausalLe` coincide identically. -/
theorem causalLe_iff_lipCausalLe_of_isGloballyHyperbolic {τ_or : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ_or) (x y : X) :
    CausalLe τ_or x y ↔ LipCausalLe τ_or x y := by
  obtain ⟨hg, _, hcomp⟩ := (isGloballyHyperbolic_iff n g τ_or).mp hgh
  refine ⟨CausalLe.lipCausalLe, fun hxy ↦ ?_⟩
  obtain ⟨g_R, -, hcomp_R⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let p_seq : ℕ → X := fun m ↦ timelikeFlow τ_or g_R (1 / ((m : ℝ) + 1)) x
  have hp_tend : Tendsto p_seq atTop (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R t x) :=
      (contMDiff_timelikeFlow_left τ_or g_R hcomp_R x).continuous
    have h := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [timelikeFlow_zero] at h
    exact h
  have hp_mem : ∀ m : ℕ, CausalLe τ_or (p_seq m) y := fun m ↦ by
    have hch : ChronoLt τ_or (p_seq m) x := by
      simpa only [timelikeFlow_zero] using
        chronoLt_timelikeFlow_of_lt τ_or g_R hcomp_R (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) x
    exact (hch.trans_lipCausalLe hg hxy).causalLe
  exact (isClosed_causalPast_of_compact_segments hcomp y).mem_of_tendsto hp_tend
    (Eventually.of_forall hp_mem)

/-- **Burtscher--García-Heveling theorem (`main.tex:356`, Theorem 2)** formulated directly with
piecewise-smooth global hyperbolicity (`IsGloballyHyperbolic`), piecewise-smooth Cauchy level sets
(`IsCauchySurface`), piecewise-smooth causality (`CausalLe`), and piecewise-smooth null distance
(`piecewiseNullDist`). -/
theorem bgglobal_theorem_isCauchySurface {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hgh : IsGloballyHyperbolic n g τ_or)
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsCauchySurface τ_or (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ ∧
      ∀ p q : X, CausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p := by
  have hg : IsLorentzianMetric n g := ((isGloballyHyperbolic_iff n g τ_or).mp hgh).1
  have hS_lip : ∀ a ∈ range τ, IsLipCauchySurface τ_or (τ ⁻¹' {a}) := fun a ha ↦
    isLipCauchySurface_levelSet_of_isGloballyHyperbolic hgh hτ.isTimeFunction a (hS a ha)
  have hEnc : EncodesCausality τ_or τ :=
    bgglobal_theorem (Lorentzian.isLipGloballyHyperbolic_of_isGloballyHyperbolic hgh) hτ hS_lip
  refine ⟨hEnc, fun p q ↦ ?_⟩
  rw [causalLe_iff_lipCausalLe_of_isGloballyHyperbolic hgh,
    ((encodesCausality_iff_piecewiseNullDist hg hτ.isTimeFunction).mp hEnc p q)]

/-- Exact equivalence between proper time functions and time functions whose level sets are all
compact piecewise-smooth Cauchy surfaces (`IsCauchySurface`, `main.tex:349–353`). -/
theorem proper_iff_forall_compact_isCauchySurface (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} (τ : X → ℝ) :
    IsProperTimeFunction τ_or τ ↔
      IsTimeFunction τ_or τ ∧
        ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a}) ∧ IsCauchySurface τ_or (τ ⁻¹' {a}) := by
  refine ⟨fun hprop ↦ ?_, fun ⟨hτ, hcomp⟩ ↦ ?_⟩
  · obtain ⟨hτ, hS⟩ := (proper_iff_forall_compact_cauchy hg τ).mp hprop
    exact ⟨hτ, fun a ha ↦ ⟨(hS a ha).1, (hS a ha).2.isCauchySurface⟩⟩
  · have hlip : ∀ a ∈ range τ, IsLipCauchySurface τ_or (τ ⁻¹' {a}) :=
      gglobal2_remark_cauchy hg hτ fun a ha ↦ (hcomp a ha).1
    exact (proper_iff_forall_compact_cauchy hg τ).mpr
      ⟨hτ, fun a ha ↦ ⟨(hcomp a ha).1, hlip a ha⟩⟩

/-- Every nonempty hypersurface that is both future Cauchy and past Cauchy is a piecewise-smooth
Cauchy surface (`IsCauchySurface`, `main.tex:361`). -/
theorem isCauchySurface_of_isFutureCauchy_and_isPastCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_ne : S.Nonempty) (hFut : IsFutureCauchy τ_or S)
    (hPast : IsPastCauchy τ_or S) :
    IsCauchySurface τ_or S :=
  (isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy hg hS_ne hFut hPast).isCauchySurface

/-- If `τ` is a time function whose level sets are all compact, then every level set of `τ` is a
piecewise-smooth Cauchy surface (`IsCauchySurface`, `main.tex:408`). -/
theorem gglobal2_remark_cauchy_isCauchySurface (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (hcomp : ∀ a ∈ range τ, IsCompact (τ ⁻¹' {a})) :
    ∀ a ∈ range τ, IsCauchySurface τ_or (τ ⁻¹' {a}) := fun a ha ↦
  (gglobal2_remark_cauchy hg hτ hcomp a ha).isCauchySurface

end PiecewiseSmoothCauchyEquiv

end Papers.arxiv_2306_17128

end
