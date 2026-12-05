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

import PaperLib.Geometry.Lorentzian.CauchyHorizonGenerator
import PaperLib.Geometry.Lorentzian.NullCausalityEncoding
import PaperLib.Geometry.Lorentzian.TimelikeFlow
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Future Causal Completeness, Cauchy Level Sets, and Global Causality Encoding

Formalizes Section 3 of Galloway's paper (`main.tex`,
arXiv:2306.17128v1, lines 340–410) under standard Lean axioms:

* Future/past Cauchy hypersurfaces are future/past causally complete, and Penrose's compactness
  property for `J⁻(p) ∩ S` (`isFutureCausallyComplete_of_isFutureCauchy`,
  `isPastCausallyComplete_of_isPastCauchy`,
  `isCompact_lipCausalPast_inter_of_isFutureCauchy_paper`).
* The Sakovich--Sormani proper time theorem (`ssglobal_theorem`), the equivalence between proper
  time functions and compact Cauchy level sets (`proper_iff_forall_compact_cauchy`,
  `isLipGloballyHyperbolic_of_proper`), and the Burtscher--García-Heveling Cauchy and
  future-Cauchy encoding theorems (`bgglobal_theorem`, `bgglobal_remark_futureCauchy`,
  `isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy`,
  `isPreconnected_of_both_future_and_past_cauchy`).
* Galloway's main lemma (`fcc_lemma`, Lemma 4): if all level sets of a time function `τ` are
  future causally complete, then all level sets are future Cauchy and `(X, g, τ_or)` is Lipschitz
  globally hyperbolic.
* Galloway's main theorem (`gglobal_theorem`, Theorem 3), compact-slice corollary
  (`gglobal2_corollary`, Corollary 5), and Cauchy-slice remark (`gglobal2_remark_cauchy`).

## Source correspondence

* `main.tex` (arXiv:2306.17128v1, lines 344–408):
  - Theorem 1: `ssglobal_theorem`.
  - Lines 349–353: `proper_iff_forall_compact_cauchy`, `isLipGloballyHyperbolic_of_proper`.
  - Theorem 2: `bgglobal_theorem`.
  - Remark (`\label{BGglobal}`, lines 360–361): `bgglobal_remark_futureCauchy`,
    `isLipCauchySurface_of_isFutureCauchy_and_isPastCauchy`,
    `isPreconnected_of_both_future_and_past_cauchy`.
  - Line 366 (Penrose Prop. 5.20): `isFutureCausallyComplete_of_isFutureCauchy`,
    `isPastCausallyComplete_of_isPastCauchy`,
    `isCompact_lipCausalPast_inter_of_isFutureCauchy_paper`.
  - Lemma 4 (`\label{fcc}`, lines 377–397): `fcc_lemma`.
  - Theorem 3 (`\label{Gglobal}`, lines 371–373): `gglobal_theorem`.
  - Corollary 5 (`\label{Gglobal2}`, lines 402–404): `gglobal2_corollary`.
  - Remark (line 408): `gglobal2_remark_cauchy`.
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

end Papers.arxiv_2306_17128

end
