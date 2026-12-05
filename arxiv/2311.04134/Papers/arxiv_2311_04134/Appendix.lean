module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.CanonicalKoenigs

import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Abel Span and Parabolic-Hyperbolic Characterization (`arXiv:2311.04134`)

Formalization of `S[h; c]` and `S[h]` (§7, line 1296), Theorem `\label{TH_ch-para-hyper}`, and
Remark `\label{RM_ch-para-hyper}` (§9 Appendix, lines 1720–1866) from
`main.tex`:

- `abelSpan`, `abelSpanOpen`, `isOpen_abelSpan`, `isHolomorphicModel_abelSpan`,
  `isConnected_abelSpan`, `isSimplyConnected_abelSpan`
- `exists_im_gt_subset_image_upperHalfPlane`, `differentiableOn_conj_comp_conj`,
  `exists_im_lt_subset_image_lowerHalfPlane`
- Theorem `\label{TH_ch-para-hyper}`: `abelSpan_eq_univ_iff_isParabolic_zeroStep` (A),
  `exists_upperHalfPlane_translate_subset_abelSpan_iff` (B),
  `exists_lowerHalfPlane_translate_subset_abelSpan_iff` (C),
  `isParabolic_iff_exists_horizHalfPlane_subset_abelSpan` (D)
- Remark `\label{RM_ch-para-hyper}`: `abelSpan_eq_univ_of_nonHorizontal_halfPlane_subset`,
  `isParabolic_iff_exists_halfPlane_subset_abelSpan`

## Formalization Notes: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### Abel Span `S[h; c]` and Holomorphic Model Structure -/

section AbelSpan

/-- The **Abel span** `S[h; c] := ⋃ n : ℕ, (h(𝔻) - n c)` associated to `h : unitDisc → ℂ` and
step `c : ℂ` (specializing to `S[h] = abelSpan h 1`). -/
@[expose] def abelSpan (h : unitDisc → ℂ) (c : ℂ) : Set ℂ :=
  ⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ) * c) '' Set.range h

lemma abelSpan_def (h : unitDisc → ℂ) (c : ℂ) :
    abelSpan h c = ⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ) * c) '' Set.range h := rfl

@[simp, grind =]
lemma mem_abelSpan_iff {h : unitDisc → ℂ} {c w : ℂ} :
    w ∈ abelSpan h c ↔ ∃ (n : ℕ) (z : unitDisc), h z - (n : ℂ) * c = w := by simp [abelSpan_def]

lemma mem_abelSpan_iff_exists_add {h : unitDisc → ℂ} {c w : ℂ} :
    w ∈ abelSpan h c ↔ ∃ (n : ℕ) (z : unitDisc), w + (n : ℂ) * c = h z := by
  rw [mem_abelSpan_iff]; exact ⟨fun ⟨n, z, h⟩ ↦ ⟨n, z, by linear_combination -h⟩,
    fun ⟨n, z, h⟩ ↦ ⟨n, z, by linear_combination -h⟩⟩

lemma range_subset_abelSpan (h : unitDisc → ℂ) (c : ℂ) : Set.range h ⊆ abelSpan h c := by
  rintro _ ⟨z, rfl⟩; exact mem_abelSpan_iff.mpr ⟨0, z, by simp⟩

lemma abelSpan_nonempty (h : unitDisc → ℂ) (c : ℂ) : (abelSpan h c).Nonempty :=
  ⟨h ⟨0, zero_mem_unitDisc⟩, range_subset_abelSpan h c ⟨_, rfl⟩⟩

private lemma range_eq_discToComplexFun_image (h : unitDisc → ℂ) :
    Set.range h = discToComplexFun h '' unitDisc := by
  ext w; exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz ▸ discToComplexFun_apply h z⟩,
    fun ⟨z, hz, hw⟩ ↦ ⟨⟨z, hz⟩, (discToComplexFun_apply_of_mem h hz).symm.trans hw⟩⟩

/-- `abelSpan h c` is open in `ℂ` whenever `h : unitDisc → ℂ` is injective and holomorphic. -/
lemma isOpen_abelSpan {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinj : Function.Injective h) (c : ℂ) : IsOpen (abelSpan h c) := by
  have hrange_open : IsOpen (Set.range h) := by
    rw [range_eq_discToComplexFun_image]
    refine TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_unitDisc
      (differentiableOn_discToComplexFun_of_mdifferentiable hh) fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_
    rw [discToComplexFun_apply_of_mem h hz₁, discToComplexFun_apply_of_mem h hz₂] at hEq
    exact congrArg Subtype.val (hinj hEq)
  refine isOpen_iUnion fun n ↦ ?_
  rw [show (fun w : ℂ ↦ w - (n : ℂ) * c) = ⇑(Homeomorph.addRight (-((n : ℂ) * c))) from
    funext fun w ↦ sub_eq_add_neg w ((n : ℂ) * c)]
  exact (Homeomorph.addRight (-((n : ℂ) * c))).isOpenMap _ hrange_open

/-- Open manifold `TopologicalSpace.Opens ℂ` corresponding to `abelSpan h c`. -/
@[expose] def abelSpanOpen {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinj : Function.Injective h) (c : ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨abelSpan h c, isOpen_abelSpan hh hinj c⟩

@[simp, grind =]
lemma coe_abelSpanOpen {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinj : Function.Injective h) (c : ℂ) : (abelSpanOpen hh hinj c : Set ℂ) = abelSpan h c := rfl

lemma mem_abelSpanOpen_iff {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinj : Function.Injective h) {c w : ℂ} :
    w ∈ abelSpanOpen hh hinj c ↔ w ∈ abelSpan h c := Iff.rfl

lemma sub_mem_abelSpan {h : unitDisc → ℂ} {c w : ℂ} (hw : w ∈ abelSpan h c) :
    w - c ∈ abelSpan h c := by
  obtain ⟨n, z, rfl⟩ := mem_abelSpan_iff.mp hw
  exact mem_abelSpan_iff.mpr ⟨n + 1, z, by push_cast; ring⟩

lemma add_mem_abelSpan {φ : unitDisc → unitDisc} {h : unitDisc → ℂ} {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) {w : ℂ} (hw : w ∈ abelSpan h c) :
    w + c ∈ abelSpan h c := by
  obtain ⟨n, z, rfl⟩ := mem_abelSpan_iff.mp hw
  cases n with
  | zero => exact mem_abelSpan_iff.mpr ⟨0, φ z, by rw [hinter z]; simp⟩
  | succ m => exact mem_abelSpan_iff.mpr ⟨m, z, by push_cast; ring⟩

lemma add_int_mem_abelSpan {φ : unitDisc → unitDisc} {h : unitDisc → ℂ} {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) {w : ℂ} (hw : w ∈ abelSpan h c) (k : ℤ) :
    w + (k : ℂ) * c ∈ abelSpan h c := by
  induction k using Int.induction_on with
  | zero => simpa using hw
  | succ i ih => convert add_mem_abelSpan hinter ih using 1; push_cast; ring
  | pred i ih => convert sub_mem_abelSpan ih using 1; push_cast; ring

/-- Translation `w ↦ w + c` packaged as a biholomorphic automorphism of `abelSpanOpen hh hinj c`
whenever `h (φ z) = h z + c` for all `z : unitDisc`. -/
@[expose] def abelSpan_biholomorph_shift {φ : unitDisc → unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) :
    abelSpanOpen hh hinj c ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ abelSpanOpen hh hinj c :=
  opensBiholomorph (f := fun w ↦ w + c) (g := fun w ↦ w - c)
    (differentiableOn_id.add (differentiableOn_const c))
    (differentiableOn_id.sub (differentiableOn_const c))
    (fun _ hw ↦ add_mem_abelSpan hinter hw) (fun _ hw ↦ sub_mem_abelSpan hw)
    (fun w _ ↦ add_sub_cancel_right w c) (fun w _ ↦ sub_add_cancel w c)

@[simp, grind =]
lemma abelSpan_biholomorph_shift_apply {φ : unitDisc → unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) (w : abelSpanOpen hh hinj c) :
    (abelSpan_biholomorph_shift hh hinj hinter w : ℂ) = w.1 + c := rfl

@[simp, grind =]
lemma abelSpan_biholomorph_shift_symm_apply {φ : unitDisc → unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) (w : abelSpanOpen hh hinj c) :
    ((abelSpan_biholomorph_shift hh hinj hinter).symm w : ℂ) = w.1 - c := rfl

lemma abelSpan_biholomorph_shift_symm_iterate {φ : unitDisc → unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) (n : ℕ) (w : abelSpanOpen hh hinj c) :
    (((abelSpan_biholomorph_shift hh hinj hinter).symm)^[n] w : ℂ) = w.1 - (n : ℂ) * c := by
  induction n generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, abelSpan_biholomorph_shift_symm_apply]; push_cast; ring

/-- If `h : unitDisc → ℂ` is univalent and satisfies `h (φ z) = h z + c`, then
`(abelSpanOpen hh hinj c, h, w ↦ w + c)` is a holomorphic model of `φ`. -/
theorem isHolomorphicModel_abelSpan {φ : UnivalentSelfMap unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) :
    IsHolomorphicModel φ (abelSpanOpen hh hinj c)
      (fun z ↦ ⟨h z, range_subset_abelSpan h c ⟨z, rfl⟩⟩)
      (abelSpan_biholomorph_shift hh hinj hinter) where
  mdifferentiable_h z := ((contMDiff_subtypeVal_opens_comp_iff (abelSpanOpen hh hinj c) _ ω).mp
    hh.contMDiff z).mdifferentiableAt (by simp)
  injective_h _ _ heq := hinj (congrArg Subtype.val heq)
  intertwine z := Subtype.ext (hinter z)
  absorb := by
    refine eq_univ_of_forall fun w ↦ ?_; obtain ⟨n, z, hz⟩ := mem_abelSpan_iff.mp w.2
    exact mem_iUnion.mpr ⟨n, ⟨h z, range_subset_abelSpan h c ⟨z, rfl⟩⟩, ⟨z, rfl⟩,
      Subtype.ext (by rw [abelSpan_biholomorph_shift_symm_iterate]; exact hz)⟩

theorem isConnected_abelSpan {φ : UnivalentSelfMap unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) : IsConnected (abelSpan h c) :=
  isConnected_iff_connectedSpace.mpr
    (isHolomorphicModel_abelSpan hh hinj hinter).connectedSpace_of_isHolomorphicModel

theorem isSimplyConnected_abelSpan {φ : UnivalentSelfMap unitDisc} {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h) {c : ℂ}
    (hinter : ∀ z : unitDisc, h (φ z) = h z + c) : IsSimplyConnected (abelSpan h c) :=
  (isHolomorphicModel_abelSpan hh hinj hinter).simplyConnectedSpace_of_isHolomorphicModel

lemma isNonElliptic_of_intertwine_add {φ : UnivalentSelfMap unitDisc} {h : unitDisc → ℂ} {c : ℂ}
    (hc : c ≠ 0) (hinter : ∀ z : unitDisc, h (φ z) = h z + c) :
    HolSelfMap.IsNonElliptic φ.toHolMap := by
  rw [HolSelfMap.isNonElliptic_iff_forall_ne]
  intro z hz; have h1 := hinter z; rw [← UnivalentMap.coe_toHolMap φ, hz] at h1
  exact hc (by linear_combination -h1)

end AbelSpan

/-! ### Half-Plane Containment and Conjugation Helpers -/

section HalfPlaneHelpers

private lemma add_int_eq_of_add_one_on {S : Set ℂ} {g : ℂ → ℂ}
    (hS : ∀ w ∈ S, ∀ k : ℤ, w + k ∈ S) (hg_per : ∀ w ∈ S, g (w + 1) = g w + 1)
    {w : ℂ} (hw : w ∈ S) (k : ℤ) : g (w + k) = g w + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show w + ((i : ℂ) + 1) = (w + (i : ℂ)) + 1 by ring, hg_per _ (by simpa using hS w hw i),
      ih]; ring
  | pred i ih =>
    push_cast at ih ⊢
    have hstep := hg_per _ (by simpa using hS w hw (-(i : ℤ) - 1))
    rw [show w + (-(i : ℂ) - 1) + 1 = w + -(i : ℂ) by ring, ih] at hstep
    linear_combination -hstep

/-- A univalent holomorphic map `g` on `upperHalfPlaneSet` satisfying `g (w + 1) = g w + 1`
covers some upper half-plane `{ζ : ℂ | r < ζ.im}`. -/
lemma exists_im_gt_subset_image_upperHalfPlane {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet) (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1) :
    ∃ r : ℝ, {ζ : ℂ | r < ζ.im} ⊆ g '' upperHalfPlaneSet := by
  obtain ⟨f, hf_diff, hf_inj, hf0, hf_eq, -, -, -⟩ :=
    exists_univalent_unitDisc_comp_expTwoPiI hg_diff hg_inj hg_per
  have hf_open : IsOpen (f '' unitDisc) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_unitDisc hf_diff hf_inj
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hf_open 0 ⟨0, zero_mem_unitDisc, hf0⟩
  refine ⟨max 0 (-Real.log ε / (2 * Real.pi)), fun ζ hζ ↦ ?_⟩
  have hlog_lt : Real.exp (-(2 * Real.pi * ζ.im)) < ε := by
    have hmul : -Real.log ε < 2 * Real.pi * ζ.im := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
        (lt_of_le_of_lt (le_max_right _ _) hζ)]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hε)
  obtain ⟨z, hz_disc, hz_eq⟩ := hball (by rwa [Metric.mem_ball, dist_zero_right, norm_expTwoPiI])
  have hz_punc : z ∈ puncturedDisc := mem_puncturedDisc_iff.mpr
    ⟨mem_unitDisc_iff.mp hz_disc, fun hz0 ↦ by
      rw [hz0, hf0] at hz_eq; exact expTwoPiI_ne_zero ζ hz_eq.symm⟩
  rw [← image_expTwoPiI_upperHalfPlaneSet] at hz_punc; obtain ⟨w, hw, rfl⟩ := hz_punc
  obtain ⟨k, hk⟩ := expTwoPiI_eq_iff.mp (hz_eq.symm.trans (hf_eq w hw).symm)
  have hUHP : ∀ u ∈ upperHalfPlaneSet, ∀ m : ℤ, u + m ∈ upperHalfPlaneSet :=
    fun u hu m ↦ by simpa [mem_upperHalfPlaneSet_iff] using hu
  exact ⟨w + k, hUHP w hw k, by rw [add_int_eq_of_add_one_on hUHP hg_per hw k, ← hk]⟩

/-- Conjugation reflection `w ↦ starRingEnd ℂ (g (starRingEnd ℂ w))` preserves complex
differentiability on reflected sets. -/
lemma differentiableOn_conj_comp_conj {S : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g S) :
    DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ ⁻¹' S) := by
  intro w hw
  have htend := hasDerivWithinAt_iff_tendsto.mp ((hg (starRingEnd ℂ w) hw).hasDerivWithinAt)
  have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝[starRingEnd ℂ ⁻¹' S] w) (𝓝[S] (starRingEnd ℂ w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hz ↦ hz⟩
  refine HasDerivWithinAt.differentiableWithinAt (f' := starRingEnd ℂ
    (derivWithin g S (starRingEnd ℂ w))) (hasDerivWithinAt_iff_tendsto.mpr
      ((htend.comp hconj_tend).congr fun w' ↦ ?_))
  dsimp only [Function.comp_apply]
  have hnorm : ‖starRingEnd ℂ w' - starRingEnd ℂ w‖ = ‖w' - w‖ := by
    rw [← map_sub, Complex.norm_conj]
  have hsub : starRingEnd ℂ (g (starRingEnd ℂ w') - g (starRingEnd ℂ w) -
      (starRingEnd ℂ w' - starRingEnd ℂ w) • derivWithin g S (starRingEnd ℂ w)) =
      starRingEnd ℂ (g (starRingEnd ℂ w')) - starRingEnd ℂ (g (starRingEnd ℂ w)) -
      (w' - w) • starRingEnd ℂ (derivWithin g S (starRingEnd ℂ w)) := by simp [smul_eq_mul]
  rw [hnorm, ← hsub, Complex.norm_conj]

/-- A univalent holomorphic map `g` on `lowerHalfPlaneSet` satisfying `g (w + 1) = g w + 1`
covers some lower half-plane `{ζ : ℂ | ζ.im < -r}`. -/
lemma exists_im_lt_subset_image_lowerHalfPlane {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g lowerHalfPlaneSet) (hg_inj : Set.InjOn g lowerHalfPlaneSet)
    (hg_per : ∀ w ∈ lowerHalfPlaneSet, g (w + 1) = g w + 1) :
    ∃ r : ℝ, {ζ : ℂ | ζ.im < -r} ⊆ g '' lowerHalfPlaneSet := by
  let g₁ : ℂ → ℂ := fun w ↦ starRingEnd ℂ (g (starRingEnd ℂ w))
  have hpre : starRingEnd ℂ ⁻¹' lowerHalfPlaneSet = upperHalfPlaneSet := by
    ext w; simp [mem_lowerHalfPlaneSet_iff, mem_upperHalfPlaneSet_iff]
  obtain ⟨r, hr⟩ := exists_im_gt_subset_image_upperHalfPlane
    (by rw [← hpre]; exact differentiableOn_conj_comp_conj hg_diff)
    (fun w₁ hw₁ w₂ hw₂ hEq ↦ (starRingEnd ℂ).injective <| hg_inj
      (by simpa [mem_lowerHalfPlaneSet_iff] using hw₁)
      (by simpa [mem_lowerHalfPlaneSet_iff] using hw₂) ((starRingEnd ℂ).injective hEq))
    (fun w hw ↦ by
      rw [map_add, map_one, hg_per _ (by simpa [mem_lowerHalfPlaneSet_iff] using hw),
        map_add, map_one])
  refine ⟨r, fun ζ hζ ↦ ?_⟩; change ζ.im < -r at hζ
  obtain ⟨w, hw, hw_eq⟩ := hr (show r < (starRingEnd ℂ ζ).im by rw [Complex.conj_im]; linarith)
  exact ⟨starRingEnd ℂ w, by simpa [mem_lowerHalfPlaneSet_iff] using hw,
    by simpa [g₁, Complex.conj_conj] using congrArg (starRingEnd ℂ) hw_eq⟩

private def opensToComplexFun {U V : TopologicalSpace.Opens ℂ} (e : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) :
    ℂ → ℂ := Function.extend Subtype.val (fun x : U ↦ (e x : ℂ)) (fun _ ↦ 0)

private lemma opensToComplexFun_apply_of_mem {U V : TopologicalSpace.Opens ℂ}
    (e : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) {w : ℂ} (hw : w ∈ (U : Set ℂ)) :
    opensToComplexFun e w = (e ⟨w, hw⟩ : ℂ) :=
  Subtype.val_injective.extend_apply (fun x : U ↦ (e x : ℂ)) (fun _ ↦ 0) ⟨w, hw⟩

private lemma differentiableOn_opensToComplexFun {U V : TopologicalSpace.Opens ℂ}
    (e : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) : DifferentiableOn ℂ (opensToComplexFun e) U := fun w₀ hw₀ ↦ by
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U ↦ (e x : ℂ)) :=
    (mdifferentiable_subtype_val_opens V).comp (mdifferentiable_biholomorph e)
  have hcm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x : U ↦ opensToComplexFun e x) ⟨w₀, hw₀⟩ :=
    (hmd.contMDiff ⟨w₀, hw₀⟩).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ opensToComplexFun_apply_of_mem e x.2)
  exact (mdifferentiableAt_iff_differentiableAt.mp
    ((contMDiffAt_subtype_iff.mp hcm).mdifferentiableAt (by simp))).differentiableWithinAt

private lemma injOn_opensToComplexFun {U V : TopologicalSpace.Opens ℂ}
    (e : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) : Set.InjOn (opensToComplexFun e) U := fun w₁ hw₁ w₂ hw₂ hEq ↦ by
  rw [opensToComplexFun_apply_of_mem e hw₁, opensToComplexFun_apply_of_mem e hw₂] at hEq
  exact congrArg (fun x : U ↦ (x : ℂ)) (e.injective (Subtype.ext hEq))

private lemma translate_I_image_upperHalfPlaneSet (a : ℝ) :
    (fun w : ℂ ↦ w + (a : ℂ) * I) '' upperHalfPlaneSet = {ζ : ℂ | a < ζ.im} := by
  ext ζ; refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hζ ↦ ⟨ζ - (a : ℂ) * I, ?_, sub_add_cancel ζ _⟩⟩
  · subst heq; change a < (w + (a : ℂ) * I).im; simpa [add_im] using hw
  · change 0 < (ζ - (a : ℂ) * I).im; simpa [sub_im] using sub_pos.mpr hζ

private lemma translate_I_image_lowerHalfPlaneSet (a : ℝ) :
    (fun w : ℂ ↦ w + (a : ℂ) * I) '' lowerHalfPlaneSet = {ζ : ℂ | ζ.im < a} := by
  ext ζ; refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hζ ↦ ⟨ζ - (a : ℂ) * I, ?_, sub_add_cancel ζ _⟩⟩
  · subst heq; change (w + (a : ℂ) * I).im < a; simpa [add_im] using hw
  · change (ζ - (a : ℂ) * I).im < 0; simpa [sub_im] using sub_neg.mpr hζ

private lemma abelSpan_sub_const (h : unitDisc → ℂ) (c a : ℂ) :
    abelSpan (fun z ↦ h z - a) c = (fun w : ℂ ↦ w - a) '' abelSpan h c := by
  ext w; simp only [mem_abelSpan_iff, mem_image]
  exact ⟨fun ⟨n, z, hz⟩ ↦ ⟨h z - (n : ℂ) * c, ⟨n, z, rfl⟩, by linear_combination hz⟩,
    fun ⟨_, ⟨n, z, rfl⟩, hz⟩ ↦ ⟨n, z, by linear_combination hz⟩⟩

end HalfPlaneHelpers

/-! ### Characterization of Parabolic and Hyperbolic Self-Maps (`TH_ch-para-hyper`) -/

section Characterization

private def opensUnivEquivComplex (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) = univ) :
    U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ where
  toFun := Subtype.val
  invFun w := ⟨w, by change w ∈ (U : Set ℂ); rw [hU]; exact mem_univ w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := MDifferentiable.contMDiff (mdifferentiable_subtype_val_opens _)
  contMDiff_invFun := (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp contMDiff_id

private lemma isHolomorphicModel_koenigs_eq_horizStrip {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {I : Set ℝ} (hI : IsOpen I)
    (hI_eq : canonicalModelInterval φ = I) :
    ∃ h₀ : unitDisc → horizStripOpen I hI,
      IsHolomorphicModel φ (horizStripOpen I hI) h₀ (horizStripShift I hI 1) := by
  let e₀ : horizStripOpen (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen I hI :=
    opensBiholomorph (f := id) (g := id) differentiableOn_id differentiableOn_id
      (fun w hw ↦ by change w.im ∈ I; rwa [← hI_eq])
      (fun w hw ↦ by change w.im ∈ canonicalModelInterval φ; rwa [hI_eq])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hα₀ : (e₀.symm.trans (horizStripShift (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ) 1)).trans e₀ = horizStripShift I hI 1 := by ext w; rfl
  exact ⟨_, hα₀ ▸ (isHolomorphicModel_koenigs_of_isNonElliptic hφ).transfer e₀⟩

private lemma exists_opensToComplexFun_from_horizStrip {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1)
    {I : Set ℝ} (hI : IsOpen I) (hI_eq : canonicalModelInterval φ = I) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (horizStrip I) ∧ Set.InjOn g (horizStrip I) ∧
      (∀ w ∈ horizStrip I, g (w + 1) = g w + 1) ∧ g '' horizStrip I ⊆ abelSpan h 1 := by
  obtain ⟨_, hM⟩ := isHolomorphicModel_koenigs_eq_horizStrip hφ hI hI_eq
  obtain ⟨η, ⟨_, hη_shift, _⟩, _⟩ :=
    hM.holomorphicModel_unique (isHolomorphicModel_abelSpan hh hinj hinter)
  refine ⟨opensToComplexFun η, differentiableOn_opensToComplexFun η,
    injOn_opensToComplexFun η, fun w hw ↦ ?_, ?_⟩
  · have hw' : w ∈ (horizStripOpen I hI : Set ℂ) := hw
    have hw1' : w + 1 ∈ (horizStripOpen I hI : Set ℂ) := by simpa using hw
    have hpt : horizStripShift I hI 1 ⟨w, hw'⟩ = ⟨w + 1, hw1'⟩ :=
      Subtype.ext (by rw [horizStripShift_apply, Complex.ofReal_one])
    have hsh := congrArg (fun x : abelSpanOpen hh hinj 1 ↦ (x : ℂ)) (hη_shift ⟨w, hw'⟩)
    rw [abelSpan_biholomorph_shift_apply, hpt] at hsh
    rw [opensToComplexFun_apply_of_mem η hw1', opensToComplexFun_apply_of_mem η hw']
    exact hsh.symm
  · rintro _ ⟨w, hw, rfl⟩; rw [opensToComplexFun_apply_of_mem η hw]; exact (η ⟨w, hw⟩).2

private lemma exists_opensToComplexFun_model_subset {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h' : unitDisc → ℂ}
    (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h') (hinj' : Function.Injective h')
    (hinter' : ∀ z : unitDisc, h' (φ z) = h' z + 1)
    {S : Set ℂ} (hS_shift : ∀ w ∈ S, w + 1 ∈ S) (hS_sub : S ⊆ abelSpan h' 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g S ∧ Set.InjOn g S ∧
      (∀ w ∈ S, g (w + 1) = g w + 1) ∧ g '' S ⊆ horizStrip (canonicalModelInterval φ) := by
  obtain ⟨η, ⟨_, hη_shift, _⟩, _⟩ :=
    (isHolomorphicModel_abelSpan hh' hinj' hinter').holomorphicModel_unique
      (isHolomorphicModel_koenigs_of_isNonElliptic hφ)
  refine ⟨opensToComplexFun η, (differentiableOn_opensToComplexFun η).mono hS_sub,
    (injOn_opensToComplexFun η).mono hS_sub, fun w hw ↦ ?_, ?_⟩
  · have hpt : abelSpan_biholomorph_shift hh' hinj' hinter' ⟨w, hS_sub hw⟩ =
        ⟨w + 1, hS_sub (hS_shift w hw)⟩ :=
      Subtype.ext (abelSpan_biholomorph_shift_apply hh' hinj' hinter' ⟨w, hS_sub hw⟩)
    have hsh := congrArg (fun x : horizStripOpen (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ) ↦ (x : ℂ)) (hη_shift ⟨w, hS_sub hw⟩)
    rw [horizStripShift_apply, Complex.ofReal_one, hpt, ← opensToComplexFun_apply_of_mem η
      (hS_sub (hS_shift w hw)), ← opensToComplexFun_apply_of_mem η (hS_sub hw)] at hsh
    exact hsh.symm
  · rintro _ ⟨w, hw, rfl⟩; rw [opensToComplexFun_apply_of_mem η (hS_sub hw)]
    exact (η ⟨w, hS_sub hw⟩).2

/-- **Part (A) of Theorem `\label{TH_ch-para-hyper}`**: a non-elliptic univalent self-map `φ` is
parabolic of zero hyperbolic step if and only if `S[h] = ℂ`. -/
theorem abelSpan_eq_univ_iff_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) :
    (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) ↔
      abelSpan h 1 = univ := by
  constructor
  · rintro ⟨hpar, hzs⟩
    obtain ⟨h₀, hM_u⟩ := isHolomorphicModel_koenigs_eq_horizStrip hφ isOpen_univ
      (canonicalModelInterval_eq_univ_of_isParabolic_zeroStep hpar hzs)
    let e₀ := opensUnivEquivComplex (horizStripOpen univ isOpen_univ) (by ext w; simp)
    have hα₀ : (e₀.symm.trans (horizStripShift univ isOpen_univ 1)).trans e₀ =
        complexShiftBiholomorph 1 := by
      ext w
      change ((horizStripShift univ isOpen_univ 1 (e₀.symm w) : ℂ)) = complexShiftBiholomorph 1 w
      rw [horizStripShift_apply, Complex.ofReal_one, complexShiftBiholomorph_apply]; rfl
    obtain ⟨η, -⟩ :=
      (hα₀ ▸ hM_u.transfer e₀).holomorphicModel_unique (isHolomorphicModel_abelSpan hh hinj hinter)
    let F : ℂ → ℂ := fun w ↦ (η w : ℂ)
    have hF_diff : Differentiable ℂ F := fun w ↦
      mdifferentiableAt_iff_differentiableAt.mp
        (((mdifferentiable_subtype_val_opens _).comp (mdifferentiable_biholomorph η)) w)
    obtain ⟨a, b, ha, hF_eq⟩ :=
      (hF_diff.injective_iff_exists_eq_mul_add).mp (Subtype.val_injective.comp η.injective)
    refine eq_univ_of_forall fun w ↦ ?_
    have hw_mem : F (a⁻¹ * (w - b)) ∈ abelSpan h 1 := (η (a⁻¹ * (w - b))).2
    rwa [show F (a⁻¹ * (w - b)) = w by
      rw [hF_eq, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]] at hw_mem
  · intro huniv
    have hM_span := isHolomorphicModel_abelSpan hh hinj hinter
    let e := opensUnivEquivComplex (abelSpanOpen hh hinj 1) huniv
    have hα : (e.symm.trans (abelSpan_biholomorph_shift hh hinj hinter)).trans e =
        complexShiftBiholomorph 1 := by
      ext w
      change ((abelSpan_biholomorph_shift hh hinj hinter (e.symm w) : ℂ)) =
        complexShiftBiholomorph 1 w
      rw [abelSpan_biholomorph_shift_apply, complexShiftBiholomorph_apply]; rfl
    exact isZeroHyperbolicStep_of_model_complex (hα ▸ hM_span.transfer e)

private lemma exists_opensToComplexFun_translate_subset {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) (a : ℝ) {S : Set ℂ}
    (hS_shift : ∀ w ∈ S, w + 1 ∈ S)
    (ha : (fun w : ℂ ↦ w + (a : ℂ) * I) '' S ⊆ abelSpan h 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g S ∧ Set.InjOn g S ∧
      (∀ w ∈ S, g (w + 1) = g w + 1) ∧ g '' S ⊆ horizStrip (canonicalModelInterval φ) := by
  let h' : unitDisc → ℂ := fun z ↦ h z - (a : ℂ) * I
  have hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h' := hh.sub mdifferentiable_const
  refine exists_opensToComplexFun_model_subset hφ hh'
    (fun _ _ hEq ↦ hinj (sub_left_injective hEq)) (fun z ↦ by dsimp only [h']; rw [hinter z]; ring)
    hS_shift ?_
  rw [abelSpan_sub_const]; exact fun w hw ↦ ⟨w + (a : ℂ) * I, ha ⟨w, hw, rfl⟩, by ring⟩

private lemma isParabolic_posStep_of_halfLine_subset {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) (hne : abelSpan h 1 ≠ univ)
    (hsub : (∃ r : ℝ, Ioi r ⊆ canonicalModelInterval φ) ∨
      ∃ r : ℝ, Iio r ⊆ canonicalModelInterval φ) :
    HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := by
  have hnot_hyp : ¬ HolSelfMap.IsHyperbolic φ.toHolMap := fun hhyp ↦ by
    rcases hsub with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hy := hr (show r < max r (canonicalStripBounds φ).2 + 1 by
        linarith [le_max_left r (canonicalStripBounds φ).2])
      rw [canonicalModelInterval_eq_Ioo_of_isHyperbolic hhyp] at hy
      linarith [hy.2, le_max_right r (canonicalStripBounds φ).2]
    · have hy := hr (show min r (canonicalStripBounds φ).1 - 1 < r by
        linarith [min_le_left r (canonicalStripBounds φ).1])
      rw [canonicalModelInterval_eq_Ioo_of_isHyperbolic hhyp] at hy
      linarith [hy.1, min_le_right r (canonicalStripBounds φ).1]
  have hpar := hφ.hyperbolic_or_parabolic.1.resolve_left hnot_hyp
  exact ⟨hpar, hφ.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right fun hzs ↦
    hne ((abelSpan_eq_univ_iff_isParabolic_zeroStep hφ hh hinj hinter).mp ⟨hpar, hzs⟩)⟩

/-- **Part (B) of Theorem `\label{TH_ch-para-hyper}`**: `φ` is parabolic of positive hyperbolic
step with upper half-plane canonical model iff `S[h] ≠ ℂ` and `S[h]` contains `ℍ + i a` for
some `a : ℝ`. -/
theorem exists_upperHalfPlane_translate_subset_abelSpan_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) :
    (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap ∧
        canonicalHalfPlaneSign φ = true) ↔
      (abelSpan h 1 ≠ univ ∧
        ∃ a : ℝ, (fun w : ℂ ↦ w + (a : ℂ) * I) '' upperHalfPlaneSet ⊆ abelSpan h 1) := by
  constructor
  · rintro ⟨hpar, hphs, hsign⟩
    refine ⟨fun huniv ↦ (hφ.positiveHyperbolicStep_or_zeroHyperbolicStep).2
        ⟨hphs, ((abelSpan_eq_univ_iff_isParabolic_zeroStep hφ hh hinj hinter).mpr huniv).2⟩, ?_⟩
    obtain ⟨g, hg_diff, hg_inj, hg_per, hg_sub⟩ := exists_opensToComplexFun_from_horizStrip hφ hh
      hinj hinter isOpen_Ioi (canonicalModelInterval_eq_Ioi_of_upper hpar hphs
        ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign))
    obtain ⟨r, hr⟩ := exists_im_gt_subset_image_upperHalfPlane hg_diff hg_inj hg_per
    exact ⟨r, by rw [translate_I_image_upperHalfPlaneSet]; exact hr.trans hg_sub⟩
  · rintro ⟨hne_univ, a, ha⟩
    obtain ⟨g, hg_diff, hg_inj, hg_per, hg_sub⟩ := exists_opensToComplexFun_translate_subset hφ hh
      hinj hinter a (fun w hw ↦ by simpa [mem_upperHalfPlaneSet_iff] using hw) ha
    obtain ⟨r, hr⟩ := exists_im_gt_subset_image_upperHalfPlane hg_diff hg_inj hg_per
    have hIoi_sub : Ioi r ⊆ canonicalModelInterval φ := fun y hy ↦ by
      simpa [mem_horizStrip_iff] using
        hg_sub (hr (by simpa using hy : (y : ℂ) * I ∈ {ζ | r < ζ.im}))
    obtain ⟨hpar, hphs⟩ := isParabolic_posStep_of_halfLine_subset hφ hh hinj hinter hne_univ
      (Or.inl ⟨r, hIoi_sub⟩)
    refine ⟨hpar, hphs, ?_⟩
    by_contra hfalse
    have hy := hIoi_sub (show r < max r 0 + 1 by linarith [le_max_left r (0 : ℝ)])
    rw [canonicalModelInterval_eq_Iio_of_lower hpar hphs
      ((canonicalHalfPlaneSign_eq_false_iff φ).mp (Bool.eq_false_iff.mpr hfalse))] at hy
    change max r 0 + 1 < 0 at hy; linarith [le_max_right r (0 : ℝ)]

/-- **Part (C) of Theorem `\label{TH_ch-para-hyper}`**: `φ` is parabolic of positive hyperbolic
step with lower half-plane canonical model iff `S[h] ≠ ℂ` and `S[h]` contains `-ℍ + i a` for
some `a : ℝ`. -/
theorem exists_lowerHalfPlane_translate_subset_abelSpan_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) :
    (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap ∧
        canonicalHalfPlaneSign φ = false) ↔
      (abelSpan h 1 ≠ univ ∧
        ∃ a : ℝ, (fun w : ℂ ↦ w + (a : ℂ) * I) '' lowerHalfPlaneSet ⊆ abelSpan h 1) := by
  constructor
  · rintro ⟨hpar, hphs, hsign⟩
    refine ⟨fun huniv ↦ (hφ.positiveHyperbolicStep_or_zeroHyperbolicStep).2
        ⟨hphs, ((abelSpan_eq_univ_iff_isParabolic_zeroStep hφ hh hinj hinter).mpr huniv).2⟩, ?_⟩
    obtain ⟨g, hg_diff, hg_inj, hg_per, hg_sub⟩ := exists_opensToComplexFun_from_horizStrip hφ hh
      hinj hinter isOpen_Iio (canonicalModelInterval_eq_Iio_of_lower hpar hphs
        ((canonicalHalfPlaneSign_eq_false_iff φ).mp hsign))
    obtain ⟨r, hr⟩ := exists_im_lt_subset_image_lowerHalfPlane hg_diff hg_inj hg_per
    exact ⟨-r, by rw [translate_I_image_lowerHalfPlaneSet]; exact hr.trans hg_sub⟩
  · rintro ⟨hne_univ, a, ha⟩
    obtain ⟨g, hg_diff, hg_inj, hg_per, hg_sub⟩ := exists_opensToComplexFun_translate_subset hφ hh
      hinj hinter a (fun w hw ↦ by simpa [mem_lowerHalfPlaneSet_iff] using hw) ha
    obtain ⟨r, hr⟩ := exists_im_lt_subset_image_lowerHalfPlane hg_diff hg_inj hg_per
    have hIio_sub : Iio (-r) ⊆ canonicalModelInterval φ := fun y hy ↦ by
      simpa [mem_horizStrip_iff] using
        hg_sub (hr (by simpa using hy : (y : ℂ) * I ∈ {ζ | ζ.im < -r}))
    obtain ⟨hpar, hphs⟩ := isParabolic_posStep_of_halfLine_subset hφ hh hinj hinter hne_univ
      (Or.inr ⟨-r, hIio_sub⟩)
    refine ⟨hpar, hphs, ?_⟩
    by_contra htrue
    have hy := hIio_sub (show min (-r) 0 - 1 < -r by linarith [min_le_left (-r) (0 : ℝ)])
    rw [canonicalModelInterval_eq_Ioi_of_upper hpar hphs
      ((canonicalHalfPlaneSign_eq_true_iff φ).mp (Bool.eq_true_of_not_eq_false htrue))] at hy
    change 0 < min (-r) 0 - 1 at hy; linarith [min_le_right (-r) (0 : ℝ)]

/-- **Part (D) of Theorem `\label{TH_ch-para-hyper}`**: `φ` is parabolic if and only if `S[h]`
contains some horizontal upper or lower half-plane. -/
theorem isParabolic_iff_exists_horizHalfPlane_subset_abelSpan {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) :
    HolSelfMap.IsParabolic φ.toHolMap ↔
      ∃ a : ℝ, (fun w : ℂ ↦ w + (a : ℂ) * I) '' upperHalfPlaneSet ⊆ abelSpan h 1 ∨
        (fun w : ℂ ↦ w + (a : ℂ) * I) '' lowerHalfPlaneSet ⊆ abelSpan h 1 := by
  constructor
  · intro hpar
    rcases hφ.positiveHyperbolicStep_or_zeroHyperbolicStep.1 with hphs | hzs
    · cases hsign : canonicalHalfPlaneSign φ
      · exact ⟨_, Or.inr ((exists_lowerHalfPlane_translate_subset_abelSpan_iff hφ hh hinj hinter).mp
          ⟨hpar, hphs, hsign⟩).2.choose_spec⟩
      · exact ⟨_, Or.inl ((exists_upperHalfPlane_translate_subset_abelSpan_iff hφ hh hinj hinter).mp
          ⟨hpar, hphs, hsign⟩).2.choose_spec⟩
    · have huniv := (abelSpan_eq_univ_iff_isParabolic_zeroStep hφ hh hinj hinter).mp ⟨hpar, hzs⟩
      exact ⟨0, Or.inl fun w _ ↦ huniv.symm ▸ mem_univ w⟩
  · rintro ⟨a, ha⟩
    by_cases huniv : abelSpan h 1 = univ
    · exact ((abelSpan_eq_univ_iff_isParabolic_zeroStep hφ hh hinj hinter).mpr huniv).1
    · exact ha.elim (fun hU ↦ ((exists_upperHalfPlane_translate_subset_abelSpan_iff
          hφ hh hinj hinter).mpr ⟨huniv, a, hU⟩).1)
        (fun hL ↦ ((exists_lowerHalfPlane_translate_subset_abelSpan_iff
          hφ hh hinj hinter).mpr ⟨huniv, a, hL⟩).1)

end Characterization

/-! ### Non-Horizontal Half-Planes (`RM_ch-para-hyper`) -/

section RemarkNonHorizontal

/-- **Remark `\label{RM_ch-para-hyper}` (Part 1)**: if `S[h]` contains a non-horizontal
half-plane `{w : ℂ | 0 < (u * w + b).im}` (`u.im ≠ 0`), then `S[h] = ℂ`. -/
theorem abelSpan_eq_univ_of_nonHorizontal_halfPlane_subset {φ : unitDisc → unitDisc}
    {h : unitDisc → ℂ} (hinter : ∀ z : unitDisc, h (φ z) = h z + 1)
    {u b : ℂ} (hu : u.im ≠ 0) (hsub : {w : ℂ | 0 < (u * w + b).im} ⊆ abelSpan h 1) :
    abelSpan h 1 = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  have him_add : ∀ k : ℤ, (u * (z + (k : ℂ)) + b).im = (u * z + b).im + (k : ℝ) * u.im := fun k ↦ by
    rw [show u * (z + (k : ℂ)) + b = u * z + b + u * ((k : ℝ) : ℂ) by push_cast; ring,
      add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]; ring
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < (u * (z + (k : ℂ)) + b).im := by
    rcases ne_iff_lt_or_gt.mp hu with hu_neg | hu_pos
    · obtain ⟨n, hn⟩ := exists_nat_gt (-(u * z + b).im / (-u.im))
      exact ⟨-(n : ℤ), by
        rw [him_add]; push_cast; linarith [(div_lt_iff₀ (neg_pos.mpr hu_neg)).mp hn]⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (-(u * z + b).im / u.im)
      exact ⟨(n : ℤ), by rw [him_add]; push_cast; linarith [(div_lt_iff₀ hu_pos).mp hn]⟩
  simpa [mul_one, add_assoc] using add_int_mem_abelSpan hinter (hsub hk) (-k)

/-- **Remark `\label{RM_ch-para-hyper}` (Part 2)**: `φ` is parabolic if and only if `S[h]`
contains an open half-plane `{w : ℂ | 0 < (u * w + b).im}` (`u ≠ 0`, not necessarily
horizontal). -/
theorem isParabolic_iff_exists_halfPlane_subset_abelSpan {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hinj : Function.Injective h)
    (hinter : ∀ z : unitDisc, h (φ z) = h z + 1) :
    HolSelfMap.IsParabolic φ.toHolMap ↔
      ∃ (u b : ℂ), u ≠ 0 ∧ {w : ℂ | 0 < (u * w + b).im} ⊆ abelSpan h 1 := by
  constructor
  · intro hpar
    obtain ⟨a, ha | ha⟩ :=
      (isParabolic_iff_exists_horizHalfPlane_subset_abelSpan hφ hh hinj hinter).mp hpar
    · refine ⟨1, -(a : ℂ) * I, one_ne_zero, fun w hw ↦ ?_⟩
      rw [translate_I_image_upperHalfPlaneSet] at ha
      exact ha (show a < w.im by
        change 0 < (1 * w + -(a : ℂ) * I).im at hw; simpa [add_im, sub_im] using hw)
    · refine ⟨-1, (a : ℂ) * I, neg_ne_zero.mpr one_ne_zero, fun w hw ↦ ?_⟩
      rw [translate_I_image_lowerHalfPlaneSet] at ha
      exact ha (show w.im < a by
        change 0 < (-1 * w + (a : ℂ) * I).im at hw
        have hw' : 0 < -w.im + a := by simpa [add_im] using hw
        linarith)
  · rintro ⟨u, b, hu0, hsub⟩
    by_cases huim : u.im = 0
    · have hure : u.re ≠ 0 := fun hr ↦ hu0 (Complex.ext hr huim)
      have him_eq : ∀ w : ℂ, (u * w + b).im = u.re * w.im + b.im := fun w ↦ by
        simp [Complex.add_im, Complex.mul_im, huim]
      refine (isParabolic_iff_exists_horizHalfPlane_subset_abelSpan hφ hh hinj hinter).mpr
        ⟨-b.im / u.re, ?_⟩
      rcases ne_iff_lt_or_gt.mp hure with hneg | hpos
      · refine Or.inr ?_; rw [translate_I_image_lowerHalfPlaneSet]
        exact fun w hw ↦ hsub <| show 0 < (u * w + b).im by
          rw [him_eq]; have hlt := mul_lt_mul_of_neg_left (show w.im < -b.im / u.re from hw) hneg
          rw [mul_div_cancel₀ _ hure] at hlt; linarith
      · refine Or.inl ?_; rw [translate_I_image_upperHalfPlaneSet]
        exact fun w hw ↦ hsub <| show 0 < (u * w + b).im by
          rw [him_eq]; linarith [(div_lt_iff₀ hpos).mp (show -b.im / u.re < w.im from hw)]
    · exact ((abelSpan_eq_univ_iff_isParabolic_zeroStep hφ hh hinj hinter).mpr
        (abelSpan_eq_univ_of_nonHorizontal_halfPlane_subset hinter huim hsub)).1

end RemarkNonHorizontal

end Papers.arxiv_2311_04134

end
