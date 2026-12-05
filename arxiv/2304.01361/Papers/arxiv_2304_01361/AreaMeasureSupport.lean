module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang-Jian Zhao, "Orlicz
   log-Aleksandrov-Fenchel inequality", arXiv:2304.01361 (v1), https://arxiv.org/abs/2304.01361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01361.Measures
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Area Measure Support and Full-Support Dilate Characterization

Provides auxiliary convexity, Chebyshev association, and area-measure support lemmas for
`arXiv:2304.01361v1` (Section 4, Proof of Theorem 4.3), including:
1. Monotonicity of $t \mapsto \varphi(t)/t$ (`orlicz_div_monotoneOn`), Chebyshev's association
   inequality (`chebyshev_association_prob`), and interior preservation under positive dilation
   (`zero_mem_interior_smul`).
2. Non-degeneracy of the $i$-th area measure `areaMeasure i L` off hyperplanes
   (`areaMeasure_inner_ne_zero_ne_zero`, `eq_zero_of_ae_inner_areaMeasure_eq_zero`) for $2 \le n$
   and $i \le n - 1$.
3. Open-positivity of the spherical volume measure (`isOpenPosMeasure_toSphere`) and the
   full-support dilate characterization `K = c • L` from almost-everywhere equality of support
   ratios with respect to `areaMeasure 0 L` (`eq_smul_of_ae_div_eq_areaMeasure_zero`) for $1 \le n$.
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Auxiliary convexity, Chebyshev association, and area-measure support lemmas -/

section Helpers

/-- For an admissible Orlicz function $\varphi \in \Phi$, the slope $t \mapsto \varphi(t) / t$ is
monotone nondecreasing on $(0, \infty)$. -/
theorem orlicz_div_monotoneOn {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) :
    MonotoneOn (fun t : ℝ ↦ φ t / t) (Set.Ioi 0) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs_pos : 0 < s := hs
    have ht_pos : 0 < t := ht
    have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
    have hb : 0 ≤ s / t := div_nonneg hs_pos.le ht_pos.le
    have hab : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
    have hconv := hφ.convexOn.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht_pos.le ha hb hab
    simp only [smul_eq_mul, hφ.map_zero, mul_zero, zero_add, div_mul_cancel₀ _ ht_pos.ne'] at hconv
    rw [div_le_div_iff₀ hs_pos ht_pos]
    calc φ s * t ≤ ((s / t) * φ t) * t := mul_le_mul_of_nonneg_right hconv ht_pos.le
      _ = φ t * s := by field_simp [ht_pos.ne']

/-- Chebyshev's association inequality on a probability space: if $f, g$ are similarly ordered,
then $\left(\int f\, d\mu\right)\left(\int g\, d\mu\right) \le \int fg\, d\mu$. -/
theorem chebyshev_association_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hmono : ∀ x y : α, 0 ≤ (f x - f y) * (g x - g y)) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have h1 : Integrable (fun p : α × α ↦ f p.1 * g p.1) (μ.prod μ) := hfg.comp_fst μ
  have h2 : Integrable (fun p : α × α ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  have h3 : Integrable (fun p : α × α ↦ f p.2 * g p.1) (μ.prod μ) :=
    (hg.mul_prod hf).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have h4 : Integrable (fun p : α × α ↦ f p.2 * g p.2) (μ.prod μ) := hfg.comp_snd μ
  have hint_nn : 0 ≤ ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ) :=
    integral_nonneg fun p ↦ hmono p.1 p.2
  have h12 : ∫ p : α × α, (f p.1 * g p.1 - f p.1 * g p.2) ∂(μ.prod μ) =
      (∫ p : α × α, f p.1 * g p.1 ∂(μ.prod μ)) - (∫ p : α × α, f p.1 * g p.2 ∂(μ.prod μ)) :=
    integral_sub h1 h2
  have h123 : ∫ p : α × α, (f p.1 * g p.1 - f p.1 * g p.2 - f p.2 * g p.1) ∂(μ.prod μ) =
      (∫ p : α × α, (f p.1 * g p.1 - f p.1 * g p.2) ∂(μ.prod μ)) -
        (∫ p : α × α, f p.2 * g p.1 ∂(μ.prod μ)) :=
    integral_sub (h1.sub h2) h3
  have h1234 : ∫ p : α × α,
      (f p.1 * g p.1 - f p.1 * g p.2 - f p.2 * g p.1 + f p.2 * g p.2) ∂(μ.prod μ) =
      (∫ p : α × α, (f p.1 * g p.1 - f p.1 * g p.2 - f p.2 * g p.1) ∂(μ.prod μ)) +
        (∫ p : α × α, f p.2 * g p.2 ∂(μ.prod μ)) :=
    integral_add ((h1.sub h2).sub h3) h4
  have hint_expand : ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ) =
      (∫ p : α × α, f p.1 * g p.1 ∂(μ.prod μ)) -
      (∫ p : α × α, f p.1 * g p.2 ∂(μ.prod μ)) -
      (∫ p : α × α, f p.2 * g p.1 ∂(μ.prod μ)) +
      (∫ p : α × α, f p.2 * g p.2 ∂(μ.prod μ)) := by
    have hcongr : ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ) =
        ∫ p : α × α,
          (f p.1 * g p.1 - f p.1 * g p.2 - f p.2 * g p.1 + f p.2 * g p.2) ∂(μ.prod μ) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    linarith
  rw [hint_expand] at hint_nn
  have hi1 : ∫ p : α × α, f p.1 * g p.1 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    rw [integral_prod _ h1]; simp
  have hi2 : ∫ p : α × α, f p.1 * g p.2 ∂(μ.prod μ) = (∫ x, f x ∂μ) * (∫ y, g y ∂μ) := by
    rw [integral_prod _ h2]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  have hi3 : ∫ p : α × α, f p.2 * g p.1 ∂(μ.prod μ) = (∫ x, f x ∂μ) * (∫ y, g y ∂μ) := by
    rw [integral_prod _ h3]
    simp_rw [integral_mul_const]
    rw [integral_const_mul, mul_comm]
  have hi4 : ∫ p : α × α, f p.2 * g p.2 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    rw [integral_prod _ h4]; simp
  rw [hi1, hi2, hi3, hi4] at hint_nn
  linarith

/-- Positive dilation preserves membership of the origin in the interior of a convex body. -/
theorem zero_mem_interior_smul {n : ℕ} {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {c : ℝ} (hc : 0 < c) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior ((c • L : ConvexBody _) : Set _) := by
  rw [coe_smul]
  have hmem_im : (0 : EuclideanSpace ℝ (Fin n)) ∈
      (Homeomorph.smulOfNeZero c hc.ne') '' interior (L : Set _) :=
    ⟨0, h0L, by simp [Homeomorph.smulOfNeZero]⟩
  refine interior_maximal ?_
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) hmem_im
  rw [Set.image_subset_iff]
  intro y hy
  exact ⟨y, interior_subset hy, rfl⟩

private lemma areaMeasure_inner_ne_zero_ne_zero_of_pos_le {n i : ℕ} (hn : 2 ≤ n)
    (hi1 : 1 ≤ i) (hi : i ≤ n - 1)
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    areaMeasure i L {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 := by
  intro hzero
  let E := EuclideanSpace ℝ (Fin n)
  have hae0 : ∀ᵐ u : Metric.sphere (0 : E) 1 ∂areaMeasure i L, ⟪u.1, v.1⟫ = 0 := by
    rw [ae_iff]
    simpa [not_not] using hzero
  let segSet : Set E := convexHull ℝ ({-v.1, v.1} : Set E)
  have hseg_ne : segSet.Nonempty := (Set.insert_nonempty _ _).convexHull
  have hseg_cpct : IsCompact segSet := (isCompact_singleton.insert (-v.1)).convexHull
  have hseg_conv : Convex ℝ segSet := convex_convexHull ℝ _
  let Sv : ConvexBody E :=
    { carrier := segSet, isCompact' := hseg_cpct, convex' := hseg_conv, nonempty' := hseg_ne }
  have h0_seg : (0 : E) ∈ Sv := by
    change (0 : E) ∈ convexHull ℝ ({-v.1, v.1} : Set E)
    have hmem : (1 / 2 : ℝ) • (-v.1) + (1 / 2 : ℝ) • v.1 ∈
        convexHull ℝ ({-v.1, v.1} : Set E) :=
      (convex_convexHull ℝ ({-v.1, v.1} : Set E))
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by norm_num) (by norm_num) (by norm_num)
    convert hmem using 1
    simp [smul_neg]
  have hSv_supp : ∀ y : E, Sv.innerSupportFun y = |⟪y, v.1⟫| := by
    intro y
    apply le_antisymm
    · refine innerSupportFun_le_iff.mpr fun z hz ↦ ?_
      change z ∈ convexHull ℝ ({-v.1, v.1} : Set E) at hz
      have hconv_half : Convex ℝ {w : E | ⟪w, y⟫ ≤ |⟪y, v.1⟫|} := by
        intro w₁ hw₁ w₂ hw₂ a b ha hb hab
        dsimp only [Set.mem_ofPred_eq] at *
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real]
        nlinarith [abs_nonneg ⟪y, v.1⟫]
      have hsub : ({-v.1, v.1} : Set E) ⊆ {w : E | ⟪w, y⟫ ≤ |⟪y, v.1⟫|} := by
        rintro w (rfl | rfl)
        · simp [real_inner_comm, neg_le_abs]
        · simp [real_inner_comm, le_abs_self]
      exact convexHull_min hsub hconv_half hz
    · rcases le_total 0 ⟪y, v.1⟫ with hpos | hneg
      · rw [abs_of_nonneg hpos, real_inner_comm]
        exact Sv.inner_le_innerSupportFun y
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [abs_of_nonpos hneg, real_inner_comm]
        have hle := Sv.inner_le_innerSupportFun y (subset_convexHull ℝ _ (Set.mem_insert _ _))
        simpa [inner_neg_right] using hle
  let M : ConvexBody E := L + Sv
  have hLM_le : L ≤ M := fun z hz ↦ Set.mem_add.mpr ⟨z, hz, 0, h0_seg, add_zero z⟩
  have h0M : (0 : E) ∈ interior (M : Set E) := interior_mono (SetLike.coe_subset_coe.mpr hLM_le) h0L
  let k : ℕ := i + 1
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have hW_eq : mixedQuermassintegral (n - k) L M = quermassintegralMixed (n - k) L := by
    have h1 : mixedQuermassintegral (n - k) L M = (n : ℝ)⁻¹ *
        ∫ u : Metric.sphere (0 : E) 1, M.innerSupportFun u.1 ∂areaMeasure i L := by
      have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := k)
        (by dsimp [k]; omega) hkn L M
      rw [show k - 1 = i from rfl] at h
      exact h
    have h2 : quermassintegralMixed (n - k) L = (n : ℝ)⁻¹ *
        ∫ u : Metric.sphere (0 : E) 1, L.innerSupportFun u.1 ∂areaMeasure i L := by
      have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := k)
        (by dsimp [k]; omega) hkn L L
      rw [show k - 1 = i from rfl, mixedQuermassintegral_self] at h
      exact h
    rw [h1, h2]
    congr 1
    refine integral_congr_ae (hae0.mono fun u hu ↦ ?_)
    dsimp only [M]
    rw [innerSupportFun_add, hSv_supp, hu, abs_zero, add_zero]
  have hW_mono : quermassintegralMixed (n - k) L ≤ quermassintegralMixed (n - k) M :=
    quermassintegralMixed_mono (n - k) hLM_le
  have hW_pos : 0 < quermassintegralMixed (n - k) L :=
    quermassintegralMixed_pos_of_nonempty_interior (n - k) ⟨0, h0L⟩
  have hgen := quermassintegralMixed_genMinkowski hk2 hkn L M
  rw [hW_eq] at hgen
  have hgen_eq : mixedQuermassintegral (n - k) L M ^ k =
      quermassintegralMixed (n - k) L ^ (k - 1) * quermassintegralMixed (n - k) M := by
    rw [hW_eq]
    have hpow_split : quermassintegralMixed (n - k) L ^ k =
        quermassintegralMixed (n - k) L ^ (k - 1) * quermassintegralMixed (n - k) L := by
      rw [← pow_succ, Nat.sub_add_cancel (by dsimp [k]; omega : 1 ≤ k)]
    apply le_antisymm
    · rw [hpow_split]
      exact mul_le_mul_of_nonneg_left hW_mono (pow_nonneg hW_pos.le _)
    · exact hgen
  obtain ⟨c, x, hc_pos, hM_body'⟩ := isHomotheticSet_coe_iff.mp
    ((quermassintegralMixed_genMinkowski_eq_iff hk2 hkn ⟨0, h0L⟩ ⟨0, h0M⟩).mp hgen_eq)
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hv_ne : v.1 ≠ 0 := by intro h; simp [h] at hv_norm
  have hfin_orth : 0 < Module.finrank ℝ (ℝ ∙ v.1)ᗮ := by
    have hsum : Module.finrank ℝ (ℝ ∙ v.1) + Module.finrank ℝ (ℝ ∙ v.1)ᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v.1)
    have hspan : Module.finrank ℝ (ℝ ∙ v.1) = 1 := finrank_span_singleton hv_ne
    have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    omega
  have : Nontrivial (ℝ ∙ v.1)ᗮ := Module.nontrivial_of_finrank_pos hfin_orth
  obtain ⟨w0, hw0_ne⟩ := exists_ne (0 : (ℝ ∙ v.1)ᗮ)
  have hw0_val_ne : (w0 : E) ≠ 0 := Subtype.coe_ne_coe.mpr hw0_ne
  have hw0_pos : 0 < ‖(w0 : E)‖ := norm_pos_iff.mpr hw0_val_ne
  let w : E := ‖(w0 : E)‖⁻¹ • (w0 : E)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0_pos.le), inv_mul_cancel₀ hw0_pos.ne']
  have hw_orth : ⟪w, v.1⟫ = 0 := by
    have horth0 : ⟪(w0 : E), v.1⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp w0.2
    rw [inner_smul_left, RCLike.conj_to_real, horth0, mul_zero]
  let uw : Metric.sphere (0 : E) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  let uw_neg : Metric.sphere (0 : E) 1 :=
    ⟨-w, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hw_norm])⟩
  have hMw := congrArg (fun X : ConvexBody E ↦ X.innerSupportFun w) hM_body'
  have hMw_neg := congrArg (fun X : ConvexBody E ↦ X.innerSupportFun (-w)) hM_body'
  dsimp only [M] at hMw hMw_neg
  rw [innerSupportFun_vadd, innerSupportFun_smul hc_pos.le, innerSupportFun_add,
    hSv_supp, hw_orth, abs_zero, add_zero] at hMw
  rw [innerSupportFun_vadd, innerSupportFun_smul hc_pos.le, innerSupportFun_add,
    hSv_supp, inner_neg_left, hw_orth, neg_zero, abs_zero, add_zero, inner_neg_right] at hMw_neg
  have hLw_pos : 0 < L.innerSupportFun w := innerSupportFun_pos_of_zero_mem_interior h0L uw
  have hLw_neg_pos : 0 < L.innerSupportFun (-w) :=
    innerSupportFun_pos_of_zero_mem_interior h0L uw_neg
  have hc1 : c = 1 := by nlinarith
  have hMv := congrArg (fun X : ConvexBody E ↦ X.innerSupportFun v.1) hM_body'
  have hMv_neg := congrArg (fun X : ConvexBody E ↦ X.innerSupportFun (-v.1)) hM_body'
  dsimp only [M] at hMv hMv_neg
  rw [innerSupportFun_vadd, innerSupportFun_smul hc_pos.le, innerSupportFun_add,
    hSv_supp, real_inner_self_eq_norm_sq, hv_norm, one_pow, abs_one, hc1, one_mul] at hMv
  rw [innerSupportFun_vadd, innerSupportFun_smul hc_pos.le, innerSupportFun_add,
    hSv_supp, inner_neg_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, abs_neg, abs_one,
    hc1, one_mul, inner_neg_right] at hMv_neg
  linarith

/-- For $2 \le n$, $i \le n - 1$, and a convex body $L$ with $0 \in \mathrm{int}(L)$, the
$i$-th area measure `areaMeasure i L` is not supported on any hyperplane $v^\perp$. -/
theorem areaMeasure_inner_ne_zero_ne_zero {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 1)
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    areaMeasure i L {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have harea_ball : areaMeasure 0 L = areaMeasure (n - 1) (unitBall n) := by
      rw [areaMeasure_def, areaMeasure_def]
      congr 1; funext j
      have hj : j.1 < n - 1 := j.2
      simp [hj]
    rw [harea_ball]
    exact areaMeasure_inner_ne_zero_ne_zero_of_pos_le hn (by omega : 1 ≤ n - 1) le_rfl
      (zero_mem_interior_unitBall n) v
  · exact areaMeasure_inner_ne_zero_ne_zero_of_pos_le hn hi_pos hi h0L v

/-- If $2 \le n$, $i \le n - 1$, $0 \in \mathrm{int}(L)$, and $\langle x, u \rangle = 0$
almost everywhere with respect to `areaMeasure i L`, then $x = 0$. -/
theorem eq_zero_of_ae_inner_areaMeasure_eq_zero {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 1)
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)}
    (hae : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂areaMeasure i L, ⟪x, u.1⟫ = 0) :
    x = 0 := by
  by_contra hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne'])⟩
  have hae_v : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂areaMeasure i L,
      ⟪u.1, v.1⟫ = 0 := by
    refine hae.mono fun u hu ↦ ?_
    dsimp only [v]
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, hu, mul_zero]
  have hzero : areaMeasure i L
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} = 0 := by
    rw [← ae_iff]
    simpa [not_not] using hae_v
  exact areaMeasure_inner_ne_zero_ne_zero hn hi h0L v hzero

/-- For $1 \le n$, the spherical volume measure on $S^{n-1}$ is strictly positive on every
nonempty open set. -/
theorem isOpenPosMeasure_toSphere {n : ℕ} (hn : 1 ≤ n) :
    Measure.IsOpenPosMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by simpa using Nat.pos_of_ne_zero (by omega))
  refine ⟨fun U hU hUne hzero ↦ ?_⟩
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hle : (Measure.toSphereBallBound (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ε : ℝ≥0∞) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 1) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere U :=
    (Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hε x).trans (measure_mono hball)
  rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h1 | h2
  · exact (ENNReal.coe_pos.mpr (Measure.toSphereBallBound_pos _ ε)).ne' h1
  · exact (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin n)))
      0 zero_lt_one).ne' h2

/-- If $1 \le n$, $0 \in \mathrm{int}(L)$, $c \ge 0$, and $h_K(u) / h_L(u) = c$ almost
everywhere with respect to `areaMeasure 0 L`, then $K = c \cdot L$. -/
theorem eq_smul_of_ae_div_eq_areaMeasure_zero {n : ℕ} (hn : 1 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    {c : ℝ} (hc : 0 ≤ c)
    (hae : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1 / L.innerSupportFun u.1) =ᵐ[areaMeasure 0 L] Function.const _ c) :
    K = c • L := by
  rw [areaMeasure_zero hn L] at hae
  have : Measure.IsOpenPosMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isOpenPosMeasure_toSphere hn
  have hfun_eq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1 / L.innerSupportFun u.1) = Function.const _ c :=
    ((continuous_sphere_innerSupportFun_div K h0L).ae_eq_iff_eq _ continuous_const).mp hae
  have hsphere : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun u.1 = c * L.innerSupportFun u.1 := by
    intro u
    have hdiv : K.innerSupportFun u.1 / L.innerSupportFun u.1 = c := congrFun hfun_eq u
    exact (div_eq_iff (innerSupportFun_pos_of_zero_mem_interior h0L u).ne').mp hdiv
  refine ConvexBody.eq_iff_innerSupportFun_eq.mpr ?_
  funext y
  by_cases hy : y = 0
  · subst hy
    simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne'])⟩
    have hy_eq : ‖y‖ • u.1 = y := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
    calc K.innerSupportFun y
        = K.innerSupportFun (‖y‖ • u.1) := congrArg K.innerSupportFun hy_eq.symm
      _ = ‖y‖ * K.innerSupportFun u.1 := K.innerSupportFun_smul_of_nonneg u.1 hy_pos.le
      _ = ‖y‖ * (c * L.innerSupportFun u.1) := by rw [hsphere u]
      _ = ‖y‖ * (c • L).innerSupportFun u.1 := by rw [innerSupportFun_smul hc]
      _ = (c • L).innerSupportFun (‖y‖ • u.1) :=
        ((c • L).innerSupportFun_smul_of_nonneg u.1 hy_pos.le).symm
      _ = (c • L).innerSupportFun y := congrArg (c • L).innerSupportFun hy_eq

end Helpers

end Papers.arxiv_2304_01361
