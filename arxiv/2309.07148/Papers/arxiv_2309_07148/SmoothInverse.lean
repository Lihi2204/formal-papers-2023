module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth Strictly-Increasing Stieltjes Integrators and $C^1$ Inverse Diffeomorphisms

Differential geometry and global $C^1$ inverse diffeomorphism API for smooth strictly-increasing
Stieltjes integrators $h \in C^1([a, b])$ with $h' > 0$ on $[a, b]$ (`arXiv:2309.07148v1`,
Section 3).

## Main declarations

* `Papers.«arxiv-2309.07148».hasDerivWithinAt_Icc_of_contDiffOn`,
  `Papers.«arxiv-2309.07148».continuousOn_derivWithin_Icc`,
  `Papers.«arxiv-2309.07148».strictMonoOn_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».lt_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».image_Icc_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».image_Ioo_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».exists_pos_le_derivWithin_Icc`,
  `Papers.«arxiv-2309.07148».exists_derivWithin_Icc_le`
* `Papers.«arxiv-2309.07148».smoothStieltjesExt`,
  `Papers.«arxiv-2309.07148».smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».continuous_smoothStieltjesExt`,
  `Papers.«arxiv-2309.07148».continuous_smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».smoothStieltjesInv_apply_self`,
  `Papers.«arxiv-2309.07148».mapsTo_smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».apply_smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».contDiffOn_smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».derivWithin_smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».derivWithin_smoothStieltjesInv_pos`,
  `Papers.«arxiv-2309.07148».smoothStieltjesInv_smoothStieltjesInv_eq_on`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 3):
  smoothness, uniform positive lower bound $m > 0$ on $h'$, invertibility of $h$ on $[a, b]$, and
  $C^1$ regularity of $h^{-1}$ on $[h(a), h(b)]$.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter Function Set

/-! ### Smooth Strictly-Increasing Integrator Geometry on `[a, b]` -/

section IntegratorCalculus

variable {a b : ℝ} {h : ℝ → ℝ}

/-- A $C^1$ function $h$ on $[a, b]$ ($a < b$) has within-interval derivative at $t \in [a, b]$. -/
theorem hasDerivWithinAt_Icc_of_contDiffOn (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt h (derivWithin h (Icc a b) t) (Icc a b) t :=
  (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hh).1 t ht).hasDerivWithinAt

/-- For $h \in C^1([a, b])$ ($a < b$), `derivWithin h (Set.Icc a b)` is continuous on $[a, b]$. -/
theorem continuousOn_derivWithin_Icc (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    ContinuousOn (derivWithin h (Icc a b)) (Icc a b) :=
  hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl

private lemma hasDerivAt_of_mem_Ioo_of_contDiffOn (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt h (derivWithin h (Icc a b) t) t :=
  (hasDerivWithinAt_Icc_of_contDiffOn hab hh (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- A $C^1$ function $h$ on $[a, b]$ ($a < b$) with positive derivative is strictly increasing. -/
theorem strictMonoOn_of_contDiffOn_derivWithin_pos (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) : StrictMonoOn h (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) hh.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_of_mem_Ioo_of_contDiffOn hab hh ht).deriv]
  exact hh' t (Ioo_subset_Icc_self ht)

/-- If $a < b$ and $h \in C^1([a, b])$ has positive derivative on $[a, b]$, then $h(a) < h(b)$. -/
theorem lt_of_contDiffOn_derivWithin_pos (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) : h a < h b :=
  strictMonoOn_of_contDiffOn_derivWithin_pos hab hh hh' ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- Image of $[a, b]$ under a $C^1$ integrator $h$ with positive derivative is $[h(a), h(b)]$. -/
theorem image_Icc_of_contDiffOn_derivWithin_pos (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) : h '' Icc a b = Icc (h a) (h b) :=
  hh.continuousOn.image_Icc_of_monotoneOn hab.le
    (strictMonoOn_of_contDiffOn_derivWithin_pos hab hh hh').monotoneOn

/-- For $t \in [a, b]$, the image of $(a, t)$ under $h$ is $(h(a), h(t))$. -/
theorem image_Ioo_of_contDiffOn_derivWithin_pos (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) {t : ℝ} (ht : t ∈ Icc a b) :
    h '' Ioo a t = Ioo (h a) (h t) := by
  have hmono := strictMonoOn_of_contDiffOn_derivWithin_pos hab hh hh'
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hs_Icc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      exact ⟨hmono ⟨le_rfl, hab.le⟩ hs_Icc hs.1, hmono hs_Icc ht hs.2⟩
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hat.le
        (hh.continuousOn.mono (Icc_subset_Icc_right ht.2)) (Ioo_subset_Icc_self hy)
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun hsa ↦ hy.1.ne (congrArg h hsa),
        lt_of_le_of_ne hs.2 fun hst ↦ hy.2.ne (congrArg h hst)⟩, rfl⟩

/-- Uniform positive lower bound $m > 0$ on `derivWithin h (Set.Icc a b)` over $[a, b]$. -/
theorem exists_pos_le_derivWithin_Icc (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    ∃ m > 0, ∀ t ∈ Icc a b, m ≤ derivWithin h (Icc a b) t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (continuousOn_derivWithin_Icc hab hh)
  exact ⟨derivWithin h (Icc a b) t₀, hh' t₀ ht₀, fun t ht ↦ hmin ht⟩

/-- Uniform positive upper bound $M > 0$ on `derivWithin h (Set.Icc a b)` over $[a, b]$. -/
theorem exists_derivWithin_Icc_le (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    ∃ M > 0, ∀ t ∈ Icc a b, derivWithin h (Icc a b) t ≤ M := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    (continuousOn_derivWithin_Icc hab hh)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  exact ⟨derivWithin h (Icc a b) t₀, (hh' a ha).trans_le (hmax ha), fun t ht ↦ hmax ht⟩

end IntegratorCalculus

/-! ### Canonical Tangent-Line Extension and $C^1$ Inverse Diffeomorphism -/

/-- Canonical global extension of $h : \mathbb{R} \to \mathbb{R}$ from $[a, b]$ to $\mathbb{R}$
along its boundary within-interval tangent lines. -/
noncomputable def smoothStieltjesExt (h : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if t < a then h a + derivWithin h (Icc a b) a * (t - a)
  else if b < t then h b + derivWithin h (Icc a b) b * (t - b)
  else h t

/-- Definitional unfolding of `smoothStieltjesExt`. -/
lemma smoothStieltjesExt_def (h : ℝ → ℝ) (a b t : ℝ) :
    smoothStieltjesExt h a b t =
      if t < a then h a + derivWithin h (Icc a b) a * (t - a)
      else if b < t then h b + derivWithin h (Icc a b) b * (t - b) else h t := by
  rw [smoothStieltjesExt]

/-- Evaluation of `smoothStieltjesExt` on $[a, b]$. -/
@[simp, grind =]
theorem smoothStieltjesExt_of_mem_Icc (h : ℝ → ℝ) {a b t : ℝ} (ht : t ∈ Icc a b) :
    smoothStieltjesExt h a b t = h t := by
  rw [smoothStieltjesExt_def, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht.1 hlt).elim,
    ite_eq_right_iff.mpr fun hgt ↦ (not_lt.mpr ht.2 hgt).elim]

/-- Evaluation of `smoothStieltjesExt` strictly to the left of $a$. -/
@[simp, grind =]
theorem smoothStieltjesExt_of_lt_left (h : ℝ → ℝ) {a b t : ℝ} (ht : t < a) :
    smoothStieltjesExt h a b t = h a + derivWithin h (Icc a b) a * (t - a) := by
  rw [smoothStieltjesExt_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]

/-- Evaluation of `smoothStieltjesExt` to the right of $[a, b]$ when $a \le b$. -/
theorem smoothStieltjesExt_of_gt_right (h : ℝ → ℝ) {a b t : ℝ} (hab : a ≤ b) (ht : b < t) :
    smoothStieltjesExt h a b t = h b + derivWithin h (Icc a b) b * (t - b) := by
  rw [smoothStieltjesExt_def,
    ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (hab.trans ht.le) hlt).elim,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]

/-- Canonical global inverse $h^{-1} : \mathbb{R} \to \mathbb{R}$ associated to a smooth Stieltjes
integrator $h$ on $[a, b]$, defined as `Function.invFun` of `smoothStieltjesExt`. -/
noncomputable def smoothStieltjesInv (h : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  Function.invFun (smoothStieltjesExt h a b)

/-- Definitional unfolding of `smoothStieltjesInv`. -/
lemma smoothStieltjesInv_def (h : ℝ → ℝ) (a b : ℝ) :
    smoothStieltjesInv h a b = Function.invFun (smoothStieltjesExt h a b) := by
  rw [smoothStieltjesInv]

section InverseCalculus

variable {a b : ℝ} {h : ℝ → ℝ}

private noncomputable def smoothStieltjesExtDeriv (h : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  derivWithin h (Icc a b) (max a (min b t))

private lemma clamp_mem_Icc (hab : a < b) (t : ℝ) : max a (min b t) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩

private lemma continuous_smoothStieltjesExtDeriv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    Continuous (smoothStieltjesExtDeriv h a b) :=
  (continuousOn_derivWithin_Icc hab hh).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) (clamp_mem_Icc hab)

private lemma smoothStieltjesExtDeriv_pos (hab : a < b)
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (t : ℝ) :
    0 < smoothStieltjesExtDeriv h a b t := hh' _ (clamp_mem_Icc hab t)

private lemma smoothStieltjesExtDeriv_of_mem_Icc {t : ℝ} (ht : t ∈ Icc a b) :
    smoothStieltjesExtDeriv h a b t = derivWithin h (Icc a b) t := by
  simp [smoothStieltjesExtDeriv, min_eq_right ht.2, max_eq_right ht.1]

private lemma hasDerivAt_affine_branch (c d x₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c + d * (s - x₀)) d t := by
  simpa using (hasDerivAt_const t c).fun_add (((hasDerivAt_id t).sub_const x₀).const_mul d)

private lemma hasDerivAt_smoothStieltjesExt (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (t : ℝ) : HasDerivAt (smoothStieltjesExt h a b) (smoothStieltjesExtDeriv h a b t) t := by
  rcases lt_trichotomy t a with hta | hta_eq | hat
  · rw [show smoothStieltjesExtDeriv h a b t = derivWithin h (Icc a b) a by
      simp [smoothStieltjesExtDeriv, min_eq_right (hta.trans hab).le, max_eq_left hta.le]]
    refine (hasDerivAt_affine_branch (h a) (derivWithin h (Icc a b) a) a t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hta] with s hs using smoothStieltjesExt_of_lt_left h hs
  · subst t; have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    rw [smoothStieltjesExtDeriv_of_mem_Icc ha_mem]
    have hleft : HasDerivWithinAt (smoothStieltjesExt h a b) (derivWithin h (Icc a b) a)
        (Iic a) a := (hasDerivAt_affine_branch (h a) (derivWithin h (Icc a b) a) a
        a).hasDerivWithinAt.congr (fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [smoothStieltjesExt_of_mem_Icc h ha_mem]
          · exact smoothStieltjesExt_of_lt_left h hlt)
        (by simp [smoothStieltjesExt_of_mem_Icc h ha_mem])
    have hright : HasDerivWithinAt (smoothStieltjesExt h a b) (derivWithin h (Icc a b) a)
        (Ici a) a := ((hasDerivWithinAt_Icc_of_contDiffOn hab hh ha_mem).congr
        (fun s hs ↦ smoothStieltjesExt_of_mem_Icc h hs)
        (smoothStieltjesExt_of_mem_Icc h ha_mem)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩)
    have hunion := hleft.union hright; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rcases lt_trichotomy t b with htb | htb_eq | hbt
    · rw [smoothStieltjesExtDeriv_of_mem_Icc ⟨hat.le, htb.le⟩]
      refine (hasDerivAt_of_mem_Ioo_of_contDiffOn hab hh ⟨hat, htb⟩).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hat htb] with s hs
        using smoothStieltjesExt_of_mem_Icc h (Ioo_subset_Icc_self hs)
    · subst t; have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      rw [smoothStieltjesExtDeriv_of_mem_Icc hb_mem]
      have hleft : HasDerivWithinAt (smoothStieltjesExt h a b) (derivWithin h (Icc a b) b)
          (Iic b) b := ((hasDerivWithinAt_Icc_of_contDiffOn hab hh hb_mem).congr
          (fun s hs ↦ smoothStieltjesExt_of_mem_Icc h hs)
          (smoothStieltjesExt_of_mem_Icc h hb_mem)).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun _ hs ↦ ⟨hs.1.le, hs.2⟩⟩)
      have hright : HasDerivWithinAt (smoothStieltjesExt h a b) (derivWithin h (Icc a b) b)
          (Ici b) b := (hasDerivAt_affine_branch (h b) (derivWithin h (Icc a b) b) b
          b).hasDerivWithinAt.congr (fun s hs ↦ by
            rcases eq_or_lt_of_le hs with rfl | hlt
            · simp [smoothStieltjesExt_of_mem_Icc h hb_mem]
            · exact smoothStieltjesExt_of_gt_right h hab.le hlt)
          (by simp [smoothStieltjesExt_of_mem_Icc h hb_mem])
      have hunion := hleft.union hright; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [show smoothStieltjesExtDeriv h a b t = derivWithin h (Icc a b) b by
        simp [smoothStieltjesExtDeriv, min_eq_left hbt.le, max_eq_right hab.le]]
      refine (hasDerivAt_affine_branch (h b) (derivWithin h (Icc a b) b) b
        t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hbt] with s hs using smoothStieltjesExt_of_gt_right h hab.le hs

/-- Global continuity of the tangent-line extension `smoothStieltjesExt h a b`. -/
theorem continuous_smoothStieltjesExt (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    Continuous (smoothStieltjesExt h a b) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothStieltjesExt hab hh t).continuousAt

/-- Global strict monotonicity of the tangent-line extension `smoothStieltjesExt h a b` when
$h \in C^1([a, b])$ has strictly positive derivative on $[a, b]$. -/
theorem strictMono_smoothStieltjesExt (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) : StrictMono (smoothStieltjesExt h a b) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_smoothStieltjesExt hab hh)
    (smoothStieltjesExtDeriv_pos hab hh')

private lemma surjective_smoothStieltjesExt (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    Surjective (smoothStieltjesExt h a b) := by
  intro y; rcases lt_trichotomy y (h a) with hya | rfl | hay
  · have hda : 0 < derivWithin h (Icc a b) a := hh' a ⟨le_rfl, hab.le⟩
    let t := a + (y - h a) / derivWithin h (Icc a b) a
    have hta : t < a := by linarith [div_neg_of_neg_of_pos (sub_neg.mpr hya) hda]
    exact ⟨t, by rw [smoothStieltjesExt_of_lt_left h hta]; dsimp [t]; field_simp [hda.ne']; ring⟩
  · exact ⟨a, smoothStieltjesExt_of_mem_Icc h ⟨le_rfl, hab.le⟩⟩
  · rcases le_or_gt y (h b) with hyb | hby
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab.le hh.continuousOn ⟨hay.le, hyb⟩
      exact ⟨t, smoothStieltjesExt_of_mem_Icc h ht⟩
    · have hdb : 0 < derivWithin h (Icc a b) b := hh' b ⟨hab.le, le_rfl⟩
      let t := b + (y - h b) / derivWithin h (Icc a b) b
      have hbt : b < t := by linarith [div_pos (sub_pos.mpr hby) hdb]
      exact ⟨t, by
        rw [smoothStieltjesExt_of_gt_right h hab.le hbt]; dsimp [t]; field_simp [hdb.ne']; ring⟩

/-- Global continuity of the canonical inverse `smoothStieltjesInv h a b`. -/
theorem continuous_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    Continuous (smoothStieltjesInv h a b) := by
  have hmono := strictMono_smoothStieltjesExt hab hh hh'
  have hsurj := surjective_smoothStieltjesExt hab hh hh'
  have heq : smoothStieltjesInv h a b = ⇑(hmono.orderIsoOfSurjective _ hsurj).symm := by
    ext u; apply hmono.injective; rw [smoothStieltjesInv_def, Function.rightInverse_invFun hsurj u]
    exact (hmono.orderIsoOfSurjective_self_symm_apply _ hsurj u).symm
  rw [heq]; exact (hmono.orderIsoOfSurjective _ hsurj).symm.continuous

private lemma hasDerivAt_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (u : ℝ) :
    HasDerivAt (smoothStieltjesInv h a b)
      (smoothStieltjesExtDeriv h a b (smoothStieltjesInv h a b u))⁻¹ u :=
  HasDerivAt.of_local_left_inverse (continuous_smoothStieltjesInv hab hh hh').continuousAt
    (hasDerivAt_smoothStieltjesExt hab hh (smoothStieltjesInv h a b u))
    (smoothStieltjesExtDeriv_pos hab hh' _).ne'
    (Eventually.of_forall fun y ↦
      Function.rightInverse_invFun (surjective_smoothStieltjesExt hab hh hh') y)

/-- Left-inverse identity on $[a, b]$: for $t \in [a, b]$, $h^{-1}(h(t)) = t$. -/
theorem smoothStieltjesInv_apply_self (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) {t : ℝ} (ht : t ∈ Icc a b) :
    smoothStieltjesInv h a b (h t) = t := by
  rw [smoothStieltjesInv_def, ← smoothStieltjesExt_of_mem_Icc h ht]
  exact Function.leftInverse_invFun (strictMono_smoothStieltjesExt hab hh hh').injective t

/-- `smoothStieltjesInv` maps $[h(a), h(b)]$ into $[a, b]$. -/
theorem mapsTo_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) :
    MapsTo (smoothStieltjesInv h a b) (Icc (h a) (h b)) (Icc a b) := by
  intro u hu; rw [← image_Icc_of_contDiffOn_derivWithin_pos hab hh hh'] at hu
  rcases hu with ⟨t, ht, rfl⟩; rwa [smoothStieltjesInv_apply_self hab hh hh' ht]

/-- Right-inverse identity on $[h(a), h(b)]$: for $u \in [h(a), h(b)]$, $h(h^{-1}(u)) = u$. -/
theorem apply_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) {u : ℝ} (hu : u ∈ Icc (h a) (h b)) :
    h (smoothStieltjesInv h a b u) = u := by
  rw [← smoothStieltjesExt_of_mem_Icc h (mapsTo_smoothStieltjesInv hab hh hh' hu),
    smoothStieltjesInv_def]
  exact Function.rightInverse_invFun (surjective_smoothStieltjesExt hab hh hh') u

/-- Canonical inverse `smoothStieltjesInv` is $C^1$ on $[h(a), h(b)]$. -/
theorem contDiffOn_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) :
    ContDiffOn ℝ 1 (smoothStieltjesInv h a b) (Icc (h a) (h b)) := by
  refine (contDiff_one_iff_deriv.mpr ⟨fun u ↦
    (hasDerivAt_smoothStieltjesInv hab hh hh' u).differentiableAt, ?_⟩).contDiffOn
  rw [funext fun u ↦ (hasDerivAt_smoothStieltjesInv hab hh hh' u).deriv]
  exact ((continuous_smoothStieltjesExtDeriv hab hh).comp
    (continuous_smoothStieltjesInv hab hh hh')).inv₀ fun _ ↦
      (smoothStieltjesExtDeriv_pos hab hh' _).ne'

/-- Inverse derivative formula on $[h(a), h(b)]$: $(h^{-1})'(u) = (h'(h^{-1}(u)))^{-1}$. -/
theorem derivWithin_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) {u : ℝ} (hu : u ∈ Icc (h a) (h b)) :
    derivWithin (smoothStieltjesInv h a b) (Icc (h a) (h b)) u =
      (derivWithin h (Icc a b) (smoothStieltjesInv h a b u))⁻¹ := by
  have hab' := lt_of_contDiffOn_derivWithin_pos hab hh hh'
  have hd := (hasDerivAt_smoothStieltjesInv hab hh hh' u).hasDerivWithinAt (s := Icc (h a) (h b))
  rw [hd.derivWithin (uniqueDiffOn_Icc hab' u hu),
    smoothStieltjesExtDeriv_of_mem_Icc (mapsTo_smoothStieltjesInv hab hh hh' hu)]

/-- The within-interval derivative of `smoothStieltjesInv` is positive on $[h(a), h(b)]$. -/
theorem derivWithin_smoothStieltjesInv_pos (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) :
    ∀ u ∈ Icc (h a) (h b), 0 < derivWithin (smoothStieltjesInv h a b) (Icc (h a) (h b)) u := by
  intro u hu; rw [derivWithin_smoothStieltjesInv hab hh hh' hu]
  exact inv_pos.mpr (hh' _ (mapsTo_smoothStieltjesInv hab hh hh' hu))

/-- Involutive property on $[a, b]$: $(h^{-1})^{-1}(t) = h(t)$ for $t \in [a, b]$. -/
theorem smoothStieltjesInv_smoothStieltjesInv_eq_on (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ s ∈ Icc a b, 0 < derivWithin h (Icc a b) s) {t : ℝ} (ht : t ∈ Icc a b) :
    smoothStieltjesInv (smoothStieltjesInv h a b) (h a) (h b) t = h t := by
  have hht : h t ∈ Icc (h a) (h b) :=
    image_Icc_of_contDiffOn_derivWithin_pos hab hh hh' ▸ ⟨t, ht, rfl⟩
  have key := smoothStieltjesInv_apply_self (lt_of_contDiffOn_derivWithin_pos hab hh hh')
    (contDiffOn_smoothStieltjesInv hab hh hh') (derivWithin_smoothStieltjesInv_pos hab hh hh') hht
  rwa [smoothStieltjesInv_apply_self hab hh hh' ht] at key

end InverseCalculus

end Papers.arxiv_2309_07148
