module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.CodebookQ1
public import PaperLib.Probability.Coupling.KernelTotalVariation

import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Soft Covering, Virtual-Message Decoding, and Codebook Selection for $Q^{(1)}$

This module formalizes Section IV-A–IV-B of `arXiv:2305.13116v1`: codebook-averaged
distortion and Markov concentration, $Y^n$ and $(J, X^n, Z^n)$ soft-covering convergence,
random-coding virtual-message decoding convergence, and simultaneous deterministic selection of a
good codebook `cb_*` and measurable decoder `dec_*` (`exists_good_codebook`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

section CodebookAveragedBoundsAndSelection

section CodebookPushforwards

private lemma codebookLaw_map_eval {𝒱 : Type*} [MeasurableSpace 𝒱] (pV : Measure 𝒱)
    [IsProbabilityMeasure pV] (n : ℕ) (R Rc R' ε : ℝ)
    (m : Fin (msgCard n (R + ε))) (m' : Fin (msgCard n R')) (j : Fin (msgCard n Rc)) :
    (codebookLaw pV n R Rc R' ε).map (fun cb ↦ cb m m' j) = Measure.pi fun _ : Fin n ↦ pV := by
  rw [codebookLaw_def]
  have hev1 := measurePreserving_eval (fun _ : Fin (msgCard n (R + ε)) ↦
    Measure.pi fun _ : Fin (msgCard n R') ↦ Measure.pi fun _ : Fin (msgCard n Rc) ↦
      Measure.pi fun _ : Fin n ↦ pV) m
  have hev2 := measurePreserving_eval (fun _ : Fin (msgCard n R') ↦
    Measure.pi fun _ : Fin (msgCard n Rc) ↦ Measure.pi fun _ : Fin n ↦ pV) m'
  have hev3 := measurePreserving_eval
    (fun _ : Fin (msgCard n Rc) ↦ Measure.pi fun _ : Fin n ↦ pV) j
  exact (hev3.comp (hev2.comp hev1)).map_eq

private lemma codebookLaw_map_emb {𝒱 : Type*} [MeasurableSpace 𝒱] (pV : Measure 𝒱)
    [IsProbabilityMeasure pV] (n : ℕ) (R Rc R' ε : ℝ) {K : ℕ}
    (ι : Fin K ↪ Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) :
    (codebookLaw pV n R Rc R' ε).map (fun cb (k : Fin K) ↦ cb (ι k).1 (ι k).2.1 (ι k).2.2) =
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin n ↦ pV := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun (cb : Codebook n 𝒱 R Rc R' ε) (k : Fin K) ↦
      cb (ι k).1 (ι k).2.1 (ι k).2.2) :=
    measurable_pi_iff.mpr fun k ↦ ((measurable_pi_apply (ι k).2.2).comp
      ((measurable_pi_apply (ι k).2.1).comp (measurable_pi_apply (ι k).1)))
  let T : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) →
      Set (Fin n → 𝒱) := fun p ↦ if h : ∃ k, ι k = p then s h.choose else Set.univ
  have hpre : (fun (cb : Codebook n 𝒱 R Rc R' ε) (k : Fin K) ↦
      cb (ι k).1 (ι k).2.1 (ι k).2.2) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun m ↦ Set.univ.pi fun m' ↦ Set.univ.pi fun j ↦ T (m, m', j) := by
    ext cb; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, T]
    refine ⟨fun h m m' j ↦ ?_, fun h k ↦ ?_⟩
    · split_ifs with hex
      · have h1 : (ι hex.choose).1 = m := congrArg Prod.fst hex.choose_spec
        have h2 : (ι hex.choose).2.1 = m' := congrArg (fun p ↦ p.2.1) hex.choose_spec
        have h3 : (ι hex.choose).2.2 = j := congrArg (fun p ↦ p.2.2) hex.choose_spec
        simpa [h1, h2, h3] using h hex.choose
      · exact Set.mem_univ _
    · have hk := h (ι k).1 (ι k).2.1 (ι k).2.2
      split_ifs at hk with hex
      · rwa [ι.injective hex.choose_spec] at hk
      · exact absurd ⟨k, rfl⟩ hex
  rw [Measure.map_apply hm (.univ_pi hs), hpre, codebookLaw_def, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  let f : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) → ℝ≥0∞ :=
    fun p ↦ (Measure.pi fun _ : Fin n ↦ pV) (T p)
  have hprod : (∏ m, ∏ m', ∏ j, f (m, m', j)) = ∏ p, f p := calc
    (∏ m, ∏ m', ∏ j, f (m, m', j))
        = ∏ m, ∏ p' : Fin (msgCard n R') × Fin (msgCard n Rc), f (m, p'.1, p'.2) :=
          Finset.prod_congr rfl fun m _ ↦
            (Fintype.prod_prod_type (f := fun p' ↦ f (m, p'.1, p'.2))).symm
    _ = ∏ p, f p := (Fintype.prod_prod_type (f := f)).symm
  rw [show (∏ m, ∏ m', ∏ j, (Measure.pi fun _ : Fin n ↦ pV) (T (m, m', j))) = ∏ p, f p from hprod]
  let img := Finset.univ.image ι
  rw [← Finset.prod_sdiff (Finset.subset_univ img)]
  have hsdiff : ∏ p ∈ Finset.univ \ img, f p = 1 := Finset.prod_eq_one fun p hp ↦ by
    have hnot : ¬ ∃ k, ι k = p := fun ⟨k, hk⟩ ↦
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    simp [f, T, hnot]
  rw [hsdiff, one_mul, Finset.prod_image fun a _ b _ h ↦ ι.injective h]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [f, T]; split_ifs with hex
  · rw [ι.injective hex.choose_spec]
  · exact absurd ⟨k, rfl⟩ hex

private lemma half_exp_le_msgCard (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * Real.exp ((n : ℝ) * (r * Real.log 2)) ≤ (msgCard n r : ℝ) := by
  have h1 : (1 : ℝ) ≤ (msgCard n r : ℝ) := by exact_mod_cast one_le_msgCard n hr
  have h2 : (2 : ℝ) ^ ((n : ℝ) * r) < (msgCard n r : ℝ) + 1 := by
    rw [msgCard_def]; exact Nat.lt_floor_add_one _
  have h3 : Real.exp ((n : ℝ) * (r * Real.log 2)) = (2 : ℝ) ^ ((n : ℝ) * r) := by
    rw [← mul_assoc, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  linarith

private lemma uniformMixture_map {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (P : ι → Measure α) {f : α → β} (hf : Measurable f) :
    uniformMixture s (fun i ↦ (P i).map f) = (uniformMixture s P).map f := by
  ext A hA; rw [Measure.map_apply hf hA, uniformMixture_apply, uniformMixture_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Measure.map_apply hf hA

end CodebookPushforwards

section DistortionBound
variable {𝓧 𝓩 𝒱 : Type*}
  [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
  [MeasurableSpace 𝒱]

theorem q1Law_lintegral_seqDistortion
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')]
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb decM') =
      (Fintype.card (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) : ℝ≥0∞)⁻¹ *
        ∑ mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc),
          ∫⁻ w, ENNReal.ofReal (seqDistortion d n (fun t ↦ (w t).1) (fun t ↦ (w t).2.2))
            ∂(productKernel (slKernelXYZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)) := by
  let φ : ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
      ((Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧))) → (Fin n → 𝓧) × (Fin n → 𝓧) :=
    fun q ↦ (q.2.1, q.2.2.2)
  have hφ : Measurable φ := measurable_snd.fst.prodMk measurable_snd.snd.snd
  have hg : Measurable fun xy : (Fin n → 𝓧) × (Fin n → 𝓧) ↦
      ENNReal.ofReal (seqDistortion d n xy.1 xy.2) :=
    (measurable_seqDistortion hd n).ennreal_ofReal
  have hg2 : Measurable fun xzy : (Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧) ↦
      ENNReal.ofReal (seqDistortion d n xzy.1 xzy.2.2) :=
    hg.comp (measurable_fst.prodMk measurable_snd.snd)
  have hm : (q1Law p n cb decM').map (fun ω ↦ (q1X ω, q1Y ω)) =
      (q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb).map φ := by
    simp only [q1X_apply, q1Y_apply]; exact q1Law_map_preLaw p n cb decM' hdec φ hφ
  calc ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb decM')
      = ∫⁻ xy, ENNReal.ofReal (seqDistortion d n xy.1 xy.2)
          ∂((q1Law p n cb decM').map (fun ω ↦ (q1X ω, q1Y ω))) :=
        (lintegral_map hg (measurable_q1X.prodMk measurable_q1Y)).symm
    _ = ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.2.1 q.2.2.2)
          ∂(q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb) := by rw [hm, lintegral_map hg hφ]
    _ = ∫⁻ mm'j, ∫⁻ xzy, ENNReal.ofReal (seqDistortion d n xzy.1 xzy.2.2)
          ∂(q1XYZKernel p n cb mm'j) ∂(q1MsgLaw n R Rc R' ε) :=
        Measure.lintegral_compProd (hg.comp hφ)
    _ = _ := by
        rw [q1MsgLaw_def, lintegral_q1MsgLaw]
        congr 1; refine Finset.sum_congr rfl fun mm'j _ ↦ ?_
        rw [q1XYZKernel_apply, lintegral_map hg2 (by fun_prop)]

private lemma measurable_codebook_dist
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')]
    (dec : Codebook n 𝒱 R Rc R' ε →
      (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : ∀ cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      dec cb q.1 q.2.1 q.2.2)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) :
    Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦
      ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb (dec cb)) := by
  simp_rw [fun cb ↦ q1Law_lintegral_seqDistortion p n cb (dec cb) (hdec cb) hd]
  have hg : Measurable fun w : Fin n → 𝓧 × 𝓩 × 𝓧 ↦
      ENNReal.ofReal (seqDistortion d n (fun t ↦ (w t).1) (fun t ↦ (w t).2.2)) :=
    (measurable_seqDistortion hd n).ennreal_ofReal.comp
      ((measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply t)).prodMk
        (measurable_pi_iff.mpr fun t ↦ measurable_snd.snd.comp (measurable_pi_apply t)))
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun mm'j _ ↦ ?_) _
  exact (hg.lintegral_kernel (κ := productKernel (slKernelXYZ_V p) n)).comp
    ((measurable_pi_apply mm'j.2.2).comp
      ((measurable_pi_apply mm'j.2.1).comp (measurable_pi_apply mm'j.1)))

/-- Expected distortion over random codebook \eqref{eq:Distortion_Q_1}. -/
theorem lintegral_codebookLaw_seqDistortion_le
    [StandardBorelSpace 𝒱] {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)}
    [IsProbabilityMeasure p] (hp : InSingleLetterDomainD pXZ 𝒱 p) (n : ℕ)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Rc Δ ε : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hε : 0 ≤ ε)
    (hΔ_le : ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ)
    (dec : Codebook n 𝒱 R Rc (virtualRate p ε) ε →
      (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) →
        Fin (msgCard n (virtualRate p ε)))
    (hdec : ∀ cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      dec cb q.1 q.2.1 q.2.2) :
    ∫⁻ cb, ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb (dec cb))
        ∂(codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε) ≤
      ENNReal.ofReal Δ := by
  have := neZero_msgCard n (add_nonneg hR hε)
  have := neZero_msgCard n (virtualRate_nonneg p ε)
  have := neZero_msgCard n hRc
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  let R' := virtualRate p ε
  let g : (Fin n → 𝓧 × 𝓩 × 𝓧) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (seqDistortion d n (fun t ↦ (w t).1) (fun t ↦ (w t).2.2))
  have hg : Measurable g := (measurable_seqDistortion hd n).ennreal_ofReal.comp
    ((measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply t)).prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_snd.snd.comp (measurable_pi_apply t)))
  have hsingle : ∫⁻ w, g w ∂(Measure.pi fun _ : Fin n ↦ (slKernelXYZ_V p ∘ₘ (p.map slV))) ≤
      ENNReal.ofReal Δ := by
    have hcomp : slKernelXYZ_V p ∘ₘ (p.map slV) = p.map (fun q ↦ (slX q, slZ q, slY q)) := by
      rw [← Measure.snd_compProd, map_slV_compProd_slKernelXYZ_V hp, Measure.snd,
        Measure.map_map measurable_snd
          (measurable_slV.prodMk (measurable_slX.prodMk (measurable_slZ.prodMk measurable_slY)))]
      rfl
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [g, seqDistortion_apply]
    · have hm_d : ∀ t : Fin n, Measurable fun w : Fin n → 𝓧 × 𝓩 × 𝓧 ↦
          ENNReal.ofReal (d (w t).1 (w t).2.2) := fun t ↦
        (hd.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).ennreal_ofReal.comp
          (measurable_pi_apply t)
      have hm_sum : Measurable fun w : Fin n → 𝓧 × 𝓩 × 𝓧 ↦
          ∑ t : Fin n, ENNReal.ofReal (d (w t).1 (w t).2.2) :=
        Finset.measurable_sum Finset.univ fun t _ ↦ hm_d t
      have hg_eq : ∀ w : Fin n → 𝓧 × 𝓩 × 𝓧, g w =
          (n : ℝ≥0∞)⁻¹ * ∑ t : Fin n, ENNReal.ofReal (d (w t).1 (w t).2.2) := fun w ↦ by
        simp only [g, seqDistortion_apply]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hd.nonneg _ _]
      simp_rw [hg_eq]
      rw [lintegral_const_mul _ hm_sum, lintegral_finsetSum Finset.univ fun t _ ↦ hm_d t]
      have hterm : ∀ t : Fin n, ∫⁻ w : Fin n → 𝓧 × 𝓩 × 𝓧, ENNReal.ofReal (d (w t).1 (w t).2.2)
            ∂(Measure.pi fun _ : Fin n ↦ (slKernelXYZ_V p ∘ₘ (p.map slV))) =
          ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p := fun t ↦ by
        have hm0 : Measurable fun xzy : 𝓧 × 𝓩 × 𝓧 ↦ ENNReal.ofReal (d xzy.1 xzy.2.2) :=
          (hd.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).ennreal_ofReal
        have hev : (Measure.pi fun _ : Fin n ↦ (slKernelXYZ_V p ∘ₘ (p.map slV))).map
            (fun w ↦ w t) = slKernelXYZ_V p ∘ₘ (p.map slV) :=
          (measurePreserving_eval _ t).map_eq
        rw [← lintegral_map hm0 (measurable_pi_apply t), hev, hcomp,
          lintegral_map hm0 (by fun_prop)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
          (ENNReal.natCast_ne_top n), one_mul]
      exact hΔ_le
  have hrow : ∀ mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc),
      ∫⁻ cb, ∫⁻ w, g w ∂(productKernel (slKernelXYZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2))
          ∂(codebookLaw (p.map slV) n R Rc R' ε) =
        ∫⁻ w, g w ∂(Measure.pi fun _ : Fin n ↦ (slKernelXYZ_V p ∘ₘ (p.map slV))) := fun mm'j ↦ by
    have hm_cb : Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦ cb mm'j.1 mm'j.2.1 mm'j.2.2 :=
      (measurable_pi_apply mm'j.2.2).comp ((measurable_pi_apply mm'j.2.1).comp
        (measurable_pi_apply mm'j.1))
    rw [← lintegral_map (hg.lintegral_kernel (κ := productKernel (slKernelXYZ_V p) n)) hm_cb,
      codebookLaw_map_eval, ← Measure.lintegral_bind
        (productKernel (slKernelXYZ_V p) n).aemeasurable hg.aemeasurable, comp_productKernel_pi]
  dsimp only [g, R'] at hsingle hrow ⊢
  let c₀ : ℝ≥0∞ :=
    (Fintype.card (Fin (msgCard n (R + ε)) × Fin (msgCard n (virtualRate p ε)) ×
      Fin (msgCard n Rc)) : ℝ≥0∞)⁻¹
  let f_row : Codebook n 𝒱 R Rc (virtualRate p ε) ε →
      Fin (msgCard n (R + ε)) × Fin (msgCard n (virtualRate p ε)) × Fin (msgCard n Rc) → ℝ≥0∞ :=
    fun cb mm'j ↦ ∫⁻ w, ENNReal.ofReal (seqDistortion d n (fun t ↦ (w t).1) (fun t ↦ (w t).2.2))
      ∂(productKernel (slKernelXYZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2))
  have hm_row : ∀ mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n (virtualRate p ε)) ×
      Fin (msgCard n Rc), Measurable fun cb ↦ f_row cb mm'j := fun mm'j ↦
    (hg.lintegral_kernel (κ := productKernel (slKernelXYZ_V p) n)).comp
      ((measurable_pi_apply mm'j.2.2).comp ((measurable_pi_apply mm'j.2.1).comp
        (measurable_pi_apply mm'j.1)))
  have hm_sum_row : Measurable fun cb ↦ ∑ mm'j, f_row cb mm'j :=
    Finset.measurable_sum Finset.univ fun mm'j _ ↦ hm_row mm'j
  have h_eq_sum : (fun cb : Codebook n 𝒱 R Rc (virtualRate p ε) ε ↦
      ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb (dec cb))) =
      fun cb ↦ c₀ * ∑ mm'j, f_row cb mm'j :=
    funext fun cb ↦ q1Law_lintegral_seqDistortion p n cb (dec cb) (hdec cb) hd
  rw [h_eq_sum]
  simp_rw [lintegral_const_mul c₀ hm_sum_row,
    lintegral_finsetSum Finset.univ fun mm'j _ ↦ hm_row mm'j]
  have hrow' : ∀ mm'j, ∫⁻ cb, f_row cb mm'j ∂(codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε) =
      ∫⁻ w, ENNReal.ofReal (seqDistortion d n (fun t ↦ (w t).1) (fun t ↦ (w t).2.2))
        ∂(Measure.pi fun _ : Fin n ↦ (slKernelXYZ_V p ∘ₘ (p.map slV))) := hrow
  simp_rw [hrow', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hcard_ne0 : (Fintype.card (Fin (msgCard n (R + ε)) ×
      Fin (msgCard n (virtualRate p ε)) × Fin (msgCard n Rc)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [show c₀ * (Fintype.card (Fin (msgCard n (R + ε)) ×
      Fin (msgCard n (virtualRate p ε)) × Fin (msgCard n Rc)) : ℝ≥0∞) = 1 from
    ENNReal.inv_mul_cancel hcard_ne0 (ENNReal.natCast_ne_top _), one_mul]
  exact hsingle

/-- Markov inequality on random-codebook expected distortion \eqref{eq:Markov_ineq_applied}. -/
theorem codebookLaw_dist_le_prob_ge
    [StandardBorelSpace 𝒱] {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)}
    [IsProbabilityMeasure p] (hp : InSingleLetterDomainD pXZ 𝒱 p) (n : ℕ)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Rc Δ ε : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hΔ_le : ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ)
    (dec : Codebook n 𝒱 R Rc (virtualRate p ε) ε →
      (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) →
        Fin (msgCard n (virtualRate p ε)))
    (hdec : ∀ cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      dec cb q.1 q.2.1 q.2.2) :
    ENNReal.ofReal (ε / (Δ + ε)) ≤
      codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε
        {cb | ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb (dec cb)) ≤
          ENNReal.ofReal (Δ + ε)} := by
  have := neZero_msgCard n (add_nonneg hR hε.le)
  have := neZero_msgCard n (virtualRate_nonneg p ε)
  have := neZero_msgCard n hRc
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  let C := codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε
  let f : Codebook n 𝒱 R Rc (virtualRate p ε) ε → ℝ≥0∞ := fun cb ↦
    ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb (dec cb))
  have hf_meas : Measurable f := measurable_codebook_dist p n dec hdec hd
  let B : Set (Codebook n 𝒱 R Rc (virtualRate p ε) ε) := {cb | f cb ≤ ENNReal.ofReal (Δ + ε)}
  have hB_meas : MeasurableSet B := measurableSet_le hf_meas measurable_const
  have hmarkov : ENNReal.ofReal (Δ + ε) * C Bᶜ ≤ ENNReal.ofReal Δ := by
    have hsub : Bᶜ ⊆ {cb | ENNReal.ofReal (Δ + ε) ≤ f cb} := fun cb (hcb : cb ∈ Bᶜ) ↦ by
      rw [Set.mem_compl_iff] at hcb
      dsimp only [B, Set.mem_ofPred_eq] at hcb
      exact (lt_of_not_ge hcb).le
    calc ENNReal.ofReal (Δ + ε) * C Bᶜ
        ≤ ENNReal.ofReal (Δ + ε) * C {cb | ENNReal.ofReal (Δ + ε) ≤ f cb} := by
          gcongr
      _ ≤ ∫⁻ cb, f cb ∂C := mul_meas_ge_le_lintegral hf_meas _
      _ ≤ ENNReal.ofReal Δ :=
          lintegral_codebookLaw_seqDistortion_le hp n hd hR hRc hε.le hΔ_le dec hdec
  have hΔε_pos : 0 < Δ + ε := by linarith
  have hne0 : ENNReal.ofReal (Δ + ε) ≠ 0 := ENNReal.ofReal_pos.mpr hΔε_pos |>.ne'
  have hcompl_le : C Bᶜ ≤ ENNReal.ofReal (Δ / (Δ + ε)) := by
    have h1 := ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top) |>.mpr
      (mul_comm (C Bᶜ) _ ▸ hmarkov)
    rwa [← ENNReal.ofReal_div_of_pos hΔε_pos] at h1
  have hsum_one : ENNReal.ofReal (ε / (Δ + ε)) + ENNReal.ofReal (Δ / (Δ + ε)) = 1 := by
    rw [← ENNReal.ofReal_add (div_nonneg hε.le hΔε_pos.le) (div_nonneg hΔ hΔε_pos.le),
      ← add_div, add_comm ε Δ, div_self hΔε_pos.ne', ENNReal.ofReal_one]
  have hC_sum : C B + C Bᶜ = 1 := by
    simpa [measure_univ] using measure_add_measure_compl (μ := C) hB_meas
  by_contra hlt; push Not at hlt
  have h1 : C B + C Bᶜ < ENNReal.ofReal (ε / (Δ + ε)) + ENNReal.ofReal (Δ / (Δ + ε)) :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top C Bᶜ) hlt hcompl_le
  rw [hsum_one, hC_sum] at h1; exact lt_irrefl 1 h1

end DistortionBound

section SoftCoveringAndDecodingBounds
variable {𝓧 𝓩 𝒱 : Type*}
  [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
  [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]

private lemma measurable_probTvDist_uniformMixture {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace β]
    {n K : ℕ} [NeZero K] (κ : Kernel (Fin n → γ) β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν] {Φ : α → Fin K → Fin n → γ} (hΦ : Measurable Φ) :
    Measurable fun a ↦ probTvDist (uniformMixture Finset.univ fun k ↦ κ (Φ a k)) ν := by
  let M : Kernel α β :=
    { toFun := fun a ↦ uniformMixture Finset.univ fun k ↦ κ (Φ a k)
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp_rw [uniformMixture_apply]
        exact (Finset.measurable_sum Finset.univ fun k _ ↦
          (κ.measurable_coe hs).comp ((measurable_pi_apply k).comp hΦ)).const_mul _ }
  have : IsMarkovKernel M :=
    ⟨fun a ↦ isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun k _ ↦ inferInstance⟩
  exact measurable_probTvDist_kernel M (Kernel.const _ ν)

/-- Codebook-averaged $Y^n$ soft-covering convergence \eqref{eq:TV_Q_1_Y}. -/
theorem tendsto_codebookLaw_probTvDist_Y
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) {R Rc ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hε : 0 < ε)
    (hRc_mi : mutualInfoRV slY slV p ≤
      ENNReal.ofReal ((R + Rc) * Real.log 2) + mutualInfoRV slZ slV p)
    (dec : ∀ n, Codebook n 𝒱 R Rc (virtualRate p ε) ε →
      (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) →
        Fin (msgCard n (virtualRate p ε)))
    (hdec : ∀ n cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      dec n cb q.1 q.2.1 q.2.2) :
    (∀ n, Integrable (fun cb ↦
      probTvDist ((q1Law p n cb (dec n cb)).map q1Y) (Measure.pi fun _ : Fin n ↦ pXZ.fst))
      (codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε)) ∧
    Tendsto (fun n : ℕ ↦
        ∫ cb, probTvDist ((q1Law p n cb (dec n cb)).map q1Y) (Measure.pi fun _ : Fin n ↦ pXZ.fst)
          ∂(codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure pXZ := by rw [← hp.map_XZ]; infer_instance
  let R' := virtualRate p ε
  let M : ℕ → ℕ := fun n ↦ msgCard n (R + ε) * msgCard n R' * msgCard n Rc
  have hM_pos : ∀ n, 1 ≤ M n := fun n ↦ Nat.mul_pos (Nat.mul_pos
    (one_le_msgCard n (add_nonneg hR hε.le)) (one_le_msgCard n (virtualRate_nonneg p ε)))
    (one_le_msgCard n hRc)
  let e : ∀ n, Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) ≃ Fin (M n) :=
    fun n ↦ Fintype.equivFinOfCardEq (by simp [M, mul_assoc])
  let Φ : ∀ n, Codebook n 𝒱 R Rc R' ε → Fin (M n) → Fin n → 𝒱 := fun n cb k ↦
    cb ((e n).symm k).1 ((e n).symm k).2.1 ((e n).symm k).2.2
  have hΦ_meas : ∀ n, Measurable (Φ n) := fun n ↦ measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))
  have hmap_eq : ∀ n cb, (q1Law p n cb (dec n cb)).map q1Y = uniformMixture Finset.univ
      fun k : Fin (M n) ↦ productKernel (slKernelY_V p) n (Φ n cb k) := by
    intro n cb
    have := neZero_msgCard n (add_nonneg hR hε.le)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have := neZero_msgCard n hRc
    rw [q1Law_map_Y p n cb (dec n cb) (hdec n cb)]
    ext s hs
    rw [uniformMixture_apply, uniformMixture_apply, Finset.card_univ, Finset.card_univ,
      Fintype.card_congr (e n)]
    congr 1
    exact Fintype.sum_equiv (e n)
      (fun x ↦ productKernel (slKernelY_V p) n (cb x.1 x.2.1 x.2.2) s)
      (fun k ↦ productKernel (slKernelY_V p) n (Φ n cb k) s)
      fun x ↦ by dsimp only [Φ]; rw [(e n).symm_apply_apply]
  have hK_meas : ∀ n, Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦
      probTvDist ((q1Law p n cb (dec n cb)).map q1Y) (Measure.pi fun _ : Fin n ↦ pXZ.fst) := by
    intro n
    have : NeZero (M n) := ⟨by have := hM_pos n; omega⟩
    simp_rw [hmap_eq n]
    exact measurable_probTvDist_uniformMixture (productKernel (slKernelY_V p) n) _ (hΦ_meas n)
  have hint : ∀ n, Integrable (fun cb ↦
      probTvDist ((q1Law p n cb (dec n cb)).map q1Y) (Measure.pi fun _ : Fin n ↦ pXZ.fst))
      (codebookLaw (p.map slV) n R Rc R' ε) := fun n ↦ by
    refine Integrable.of_bound (hK_meas n).aestronglyMeasurable 1 (.of_forall fun cb ↦ ?_)
    have := neZero_msgCard n (add_nonneg hR hε.le)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have := neZero_msgCard n hRc
    have : IsProbabilityMeasure (q1Law p n cb (dec n cb)) :=
      isProbabilityMeasure_q1Law p n cb (dec n cb) (hdec n cb)
    have : IsProbabilityMeasure ((q1Law p n cb (dec n cb)).map q1Y) :=
      ⟨by rw [Measure.map_apply measurable_q1Y .univ, preimage_univ, measure_univ]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _
  refine ⟨hint, ?_⟩
  let δ := (ε / 4) * Real.log 2
  have hδ : 0 < δ := mul_pos (by linarith) (Real.log_pos one_lt_two)
  have hfin : mutualInfo ((p.map slV) ⊗ₘ slKernelY_V p) ≠ ∞ := by
    rw [mutualInfo_compProd_slKernelY_V hp]; exact mutualInfoRV_YV_ne_top hp hRc_mi
  have hrate : ((mutualInfo ((p.map slV) ⊗ₘ slKernelY_V p)).toReal + 2 * δ) ≤
      ((R + ε) + R' + Rc) * Real.log 2 := by
    rw [mutualInfo_compProd_slKernelY_V hp]
    have h1 := toReal_mutualInfoRV_YV_le hp hR hRc hε hRc_mi
    dsimp [δ, R'] at *; linarith
  have hM_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * ((mutualInfo ((p.map slV) ⊗ₘ slKernelY_V p)).toReal + δ)) ≤
        (M n : ℝ) := by
    have hexp : ∀ᶠ n : ℕ in atTop, 8 ≤ Real.exp ((n : ℝ) * δ) :=
      (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).eventually
        (eventually_ge_atTop 8)
    refine hexp.mono fun n hn8 ↦ ?_
    have hA := half_exp_le_msgCard n (add_nonneg hR hε.le)
    have hB := half_exp_le_msgCard n (virtualRate_nonneg p ε)
    have hC := half_exp_le_msgCard n hRc
    have hM_ge : (1 / 8 : ℝ) * Real.exp ((n : ℝ) * (((R + ε) + R' + Rc) * Real.log 2)) ≤
        (M n : ℝ) := by
      have h3 : (0 : ℝ) ≤ (1 / 2) * Real.exp ((n : ℝ) * (R' * Real.log 2)) := by positivity
      have hprod :=
        mul_le_mul (mul_le_mul hA hB h3 (by positivity)) hC (by positivity) (by positivity)
      calc (1 / 8 : ℝ) * Real.exp ((n : ℝ) * (((R + ε) + R' + Rc) * Real.log 2))
          = ((1 / 2) * Real.exp ((n : ℝ) * ((R + ε) * Real.log 2)) *
              ((1 / 2) * Real.exp ((n : ℝ) * (R' * Real.log 2)))) *
              ((1 / 2) * Real.exp ((n : ℝ) * (Rc * Real.log 2))) := by
            rw [add_mul, add_mul, mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
        _ ≤ ((msgCard n (R + ε) : ℝ) * (msgCard n R' : ℝ)) * (msgCard n Rc : ℝ) := hprod
        _ = (M n : ℝ) := by simp [M]
    calc Real.exp ((n : ℝ) * ((mutualInfo ((p.map slV) ⊗ₘ slKernelY_V p)).toReal + δ))
        = (1 / 8 : ℝ) * (Real.exp ((n : ℝ) * ((mutualInfo
            ((p.map slV) ⊗ₘ slKernelY_V p)).toReal + δ)) * 8) := by ring
      _ ≤ (1 / 8 : ℝ) * (Real.exp ((n : ℝ) * ((mutualInfo
            ((p.map slV) ⊗ₘ slKernelY_V p)).toReal + δ)) * Real.exp ((n : ℝ) * δ)) := by gcongr
      _ = (1 / 8 : ℝ) * Real.exp ((n : ℝ) * ((mutualInfo
            ((p.map slV) ⊗ₘ slKernelY_V p)).toReal + 2 * δ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 / 8 : ℝ) * Real.exp ((n : ℝ) * (((R + ε) + R' + Rc) * Real.log 2)) := by gcongr
      _ ≤ (M n : ℝ) := hM_ge
  have hsc := soft_covering_pi hfin hM_pos hδ hM_ev
  refine hsc.congr fun n ↦ ?_
  have hnu : (Measure.pi fun _ : Fin n ↦ (slKernelY_V p ∘ₘ (p.map slV))) =
      Measure.pi fun _ : Fin n ↦ pXZ.fst := by rw [slKernelY_V_comp_slV hp]
  have : NeZero (M n) := ⟨by have := hM_pos n; omega⟩
  have hsc_meas : Measurable fun c : Fin (M n) → Fin n → 𝒱 ↦
      probTvDist (uniformMixture Finset.univ fun m ↦ productKernel (slKernelY_V p) n (c m))
        (Measure.pi fun _ : Fin n ↦ (slKernelY_V p ∘ₘ (p.map slV))) :=
    measurable_probTvDist_uniformMixture (productKernel (slKernelY_V p) n) _ measurable_id
  have hmap_Φ : (codebookLaw (p.map slV) n R Rc R' ε).map (Φ n) =
      Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ p.map slV :=
    codebookLaw_map_emb (p.map slV) n R Rc R' ε ⟨(e n).symm, (e n).symm.injective⟩
  dsimp only [Φ] at hmap_Φ
  rw [← hmap_Φ, integral_map (hΦ_meas n).aemeasurable hsc_meas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun cb ↦ ?_)
  dsimp only [Φ]; rw [hnu, hmap_eq n cb]

/-- Codebook-averaged $(J, X^n, Z^n)$ soft-covering convergence \eqref{eq:TV_Q_1_J_X_Z}. -/
theorem tendsto_codebookLaw_probTvDist_JXZ
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) {R Rc ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hε : 0 < ε)
    (hR_mi : have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
      condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (R * Real.log 2))
    (dec : ∀ n, Codebook n 𝒱 R Rc (virtualRate p ε) ε →
      (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) →
        Fin (msgCard n (virtualRate p ε)))
    (hdec : ∀ n cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      dec n cb q.1 q.2.1 q.2.2) :
    (∀ n, Integrable (fun cb ↦
      probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
        ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)))
      (codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε)) ∧
    Tendsto (fun n : ℕ ↦
        ∫ cb, probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
            ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n))
          ∂(codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure pXZ := by rw [← hp.map_XZ]; infer_instance
  let R' := virtualRate p ε
  let M : ℕ → ℕ := fun n ↦ msgCard n (R + ε) * msgCard n R'
  have hM_pos : ∀ n, 1 ≤ M n := fun n ↦
    Nat.mul_pos (one_le_msgCard n (add_nonneg hR hε.le)) (one_le_msgCard n (virtualRate_nonneg p ε))
  let e : ∀ n, Fin (msgCard n (R + ε)) × Fin (msgCard n R') ≃ Fin (M n) :=
    fun n ↦ Fintype.equivFinOfCardEq (by simp [M])
  let Φ : ∀ n, Fin (msgCard n Rc) → Codebook n 𝒱 R Rc R' ε → Fin (M n) → Fin n → 𝒱 :=
    fun n j cb k ↦ cb ((e n).symm k).1 ((e n).symm k).2 j
  have hΦ_meas : ∀ n j, Measurable (Φ n j) := fun n j ↦ measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply _).comp (measurable_pi_apply _)))
  have hK_meas : ∀ n, Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦
      probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
        ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) := by
    intro n
    have := neZero_msgCard n (add_nonneg hR hε.le)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have := neZero_msgCard n hRc
    let K : Kernel (Codebook n 𝒱 R Rc R' ε)
        (Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) :=
      { toFun := fun cb ↦ (uniformFinMeasure (msgCard n Rc)) ⊗ₘ q1JXZKernel p n cb
        measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          simp_rw [Measure.compProd_apply hs, lintegral_fintype, uniformFinMeasure_singleton,
            q1JXZKernel_apply, uniformMixture_apply, mul_comm _ (msgCard n Rc : ℝ≥0∞)⁻¹]
          refine Finset.measurable_sum (Finset.univ : Finset (Fin (msgCard n Rc))) fun j _ ↦
            Measurable.const_mul (Measurable.const_mul (Finset.measurable_sum
              (Finset.univ : Finset (Fin (msgCard n (R + ε)) × Fin (msgCard n R')))
              fun mm' _ ↦ ?_) _) _
          have hs_j : MeasurableSet (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n) ⁻¹'
              (Prod.mk j ⁻¹' s)) :=
            (measurable_prodMk_left hs).preimage
              (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable
          have h1 : ∀ cb : Codebook n 𝒱 R Rc R' ε,
              ((productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)).map
                (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n))) (Prod.mk j ⁻¹' s) =
              productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)
                (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n) ⁻¹' (Prod.mk j ⁻¹' s)) :=
            fun cb ↦ Measure.map_apply
              (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable
              (measurable_prodMk_left hs)
          simp_rw [h1]
          exact ((productKernel (slKernelXZ_V p) n).measurable_coe hs_j).comp
            ((measurable_pi_apply j).comp ((measurable_pi_apply mm'.2).comp
              (measurable_pi_apply mm'.1))) }
    have : IsMarkovKernel K := ⟨fun cb ↦ ⟨by
      change ((uniformFinMeasure (msgCard n Rc)) ⊗ₘ q1JXZKernel p n cb) Set.univ = 1
      exact measure_univ⟩⟩
    have hfn : (fun cb ↦ probTvDist ((q1Law p n cb (dec n cb)).map
          (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
          ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n))) =
        fun cb ↦ probTvDist (K cb)
          (Kernel.const _ ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) cb) :=
      funext fun cb ↦ by rw [q1Law_map_JXZ p n cb (dec n cb) (hdec n cb)]; rfl
    rw [hfn]
    exact measurable_probTvDist_kernel K (Kernel.const _ _)
  have hint : ∀ n, Integrable (fun cb ↦
      probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
        ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)))
      (codebookLaw (p.map slV) n R Rc R' ε) := fun n ↦ by
    refine Integrable.of_bound (hK_meas n).aestronglyMeasurable 1 (.of_forall fun cb ↦ ?_)
    have := neZero_msgCard n (add_nonneg hR hε.le)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have := neZero_msgCard n hRc
    have : IsProbabilityMeasure (q1Law p n cb (dec n cb)) :=
      isProbabilityMeasure_q1Law p n cb (dec n cb) (hdec n cb)
    have : IsProbabilityMeasure ((q1Law p n cb (dec n cb)).map
        (fun ω ↦ (q1J ω, (q1X ω, q1Z ω)))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _
  refine ⟨hint, ?_⟩
  let δ := (ε / 4) * Real.log 2
  have hδ : 0 < δ := mul_pos (by linarith) (Real.log_pos one_lt_two)
  have hfin : mutualInfo ((p.map slV) ⊗ₘ slKernelXZ_V p) ≠ ∞ := by
    rw [mutualInfo_compProd_slKernelXZ_V hp]; exact mutualInfoRV_XZ_V_ne_top hp hR_mi
  have hM_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * ((mutualInfo ((p.map slV) ⊗ₘ slKernelXZ_V p)).toReal + δ)) ≤
        (M n : ℝ) := by
    have hexp : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.exp ((n : ℝ) * δ) :=
      (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).eventually
        (eventually_ge_atTop 4)
    refine hexp.mono fun n hn4 ↦ ?_
    have hA := half_exp_le_msgCard n (add_nonneg hR hε.le)
    have hB := half_exp_le_msgCard n (virtualRate_nonneg p ε)
    have hM_ge :
        (1 / 4 : ℝ) * Real.exp ((n : ℝ) * (((R + ε) + R') * Real.log 2)) ≤ (M n : ℝ) := by
      have hprod := mul_le_mul hA hB (by positivity) (by positivity)
      calc (1 / 4 : ℝ) * Real.exp ((n : ℝ) * (((R + ε) + R') * Real.log 2))
          = ((1 / 2) * Real.exp ((n : ℝ) * ((R + ε) * Real.log 2))) *
              ((1 / 2) * Real.exp ((n : ℝ) * (R' * Real.log 2))) := by
            rw [add_mul, mul_add, Real.exp_add]; ring
        _ ≤ (msgCard n (R + ε) : ℝ) * (msgCard n R' : ℝ) := hprod
        _ = (M n : ℝ) := by simp [M]
    have hrate : (mutualInfo ((p.map slV) ⊗ₘ slKernelXZ_V p)).toReal + 2 * δ ≤
        ((R + ε) + R') * Real.log 2 := by
      rw [mutualInfo_compProd_slKernelXZ_V hp]
      have h1 := toReal_mutualInfoRV_XZ_V_le hp hR hε hR_mi
      dsimp [δ, R'] at *; linarith
    calc Real.exp ((n : ℝ) * ((mutualInfo ((p.map slV) ⊗ₘ slKernelXZ_V p)).toReal + δ))
        = (1 / 4 : ℝ) * (Real.exp ((n : ℝ) * ((mutualInfo
            ((p.map slV) ⊗ₘ slKernelXZ_V p)).toReal + δ)) * 4) := by ring
      _ ≤ (1 / 4 : ℝ) * (Real.exp ((n : ℝ) * ((mutualInfo
            ((p.map slV) ⊗ₘ slKernelXZ_V p)).toReal + δ)) * Real.exp ((n : ℝ) * δ)) := by gcongr
      _ = (1 / 4 : ℝ) * (Real.exp ((n : ℝ) * ((mutualInfo
            ((p.map slV) ⊗ₘ slKernelXZ_V p)).toReal + 2 * δ))) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ (1 / 4 : ℝ) * Real.exp ((n : ℝ) * (((R + ε) + R') * Real.log 2)) := by gcongr
      _ ≤ (M n : ℝ) := hM_ge
  have hsc := soft_covering_pi hfin hM_pos hδ hM_ev
  have hsc_meas : ∀ n, Measurable fun c : Fin (M n) → Fin n → 𝒱 ↦
      probTvDist (uniformMixture Finset.univ fun m ↦ productKernel (slKernelXZ_V p) n (c m))
        (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV))) := fun n ↦ by
    have : NeZero (M n) := ⟨by have := hM_pos n; omega⟩
    exact measurable_probTvDist_uniformMixture (productKernel (slKernelXZ_V p) n) _ measurable_id
  have hbound : ∀ n : ℕ,
      ∫ cb, probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
          ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n))
          ∂(codebookLaw (p.map slV) n R Rc R' ε) ≤
        ∫ c : Fin (M n) → Fin n → 𝒱,
          probTvDist (uniformMixture Finset.univ fun m ↦ productKernel (slKernelXZ_V p) n (c m))
            (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV)))
          ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ p.map slV) := by
    intro n
    have := neZero_msgCard n (add_nonneg hR hε.le)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have := neZero_msgCard n hRc
    have hpt : ∀ cb : Codebook n 𝒱 R Rc R' ε,
        probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
            ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) ≤
          (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
            probTvDist (uniformMixture Finset.univ fun k : Fin (M n) ↦
                productKernel (slKernelXZ_V p) n (Φ n j cb k))
              (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV))) := by
      intro cb
      rw [q1Law_map_JXZ p n cb (dec n cb) (hdec n cb), Measure.compProd_const.symm,
        probTvDist_compProd_right]
      simp only [Kernel.const_apply]
      have h_int_j : ∫ j : Fin (msgCard n Rc),
            probTvDist (q1JXZKernel p n cb j) (srcProdLaw pXZ n)
            ∂(uniformFinMeasure (msgCard n Rc)) =
          (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
            probTvDist (q1JXZKernel p n cb j) (srcProdLaw pXZ n) := by
        rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [measureReal_def, uniformFinMeasure_singleton, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, smul_eq_mul, mul_comm]
      rw [h_int_j]
      gcongr with j
      have hj1 : q1JXZKernel p n cb j =
          (uniformMixture Finset.univ fun k : Fin (M n) ↦
            productKernel (slKernelXZ_V p) n (Φ n j cb k)).map
            (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)) := by
        rw [q1JXZKernel_apply, ← uniformMixture_map _ _
          (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable]
        ext s hs
        rw [uniformMixture_apply, uniformMixture_apply, Finset.card_univ, Finset.card_univ,
          Fintype.card_congr (e n)]
        congr 1
        exact Fintype.sum_equiv (e n)
          (fun x ↦ ((productKernel (slKernelXZ_V p) n (cb x.1 x.2 j)).map
            (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n))) s)
          (fun k ↦ ((productKernel (slKernelXZ_V p) n (Φ n j cb k)).map
            (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n))) s)
          fun x ↦ by dsimp only [Φ]; rw [(e n).symm_apply_apply]
      have hj2 : srcProdLaw pXZ n =
          (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV))).map
            (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)) := by
        rw [slKernelXZ_V_comp_slV hp, srcProdLaw_def]; rfl
      rw [hj1, hj2]
      exact probTvDist_map_le (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable _ _
    have hint_j : ∀ j : Fin (msgCard n Rc), Integrable (fun cb : Codebook n 𝒱 R Rc R' ε ↦
        probTvDist (uniformMixture Finset.univ fun k : Fin (M n) ↦
            productKernel (slKernelXZ_V p) n (Φ n j cb k))
          (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV))))
        (codebookLaw (p.map slV) n R Rc R' ε) := fun j ↦ by
      refine Integrable.of_bound ((hsc_meas n).comp (hΦ_meas n j)).aestronglyMeasurable 1
        (.of_forall fun cb ↦ ?_)
      have : NeZero (M n) := ⟨by have := hM_pos n; omega⟩
      have : IsProbabilityMeasure (uniformMixture Finset.univ fun k : Fin (M n) ↦
          productKernel (slKernelXZ_V p) n (Φ n j cb k)) :=
        isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun k _ ↦ inferInstance
      rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _
    calc ∫ cb, probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
          ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n))
          ∂(codebookLaw (p.map slV) n R Rc R' ε)
        ≤ ∫ cb, (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
            probTvDist (uniformMixture Finset.univ fun k : Fin (M n) ↦
                productKernel (slKernelXZ_V p) n (Φ n j cb k))
              (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV)))
            ∂(codebookLaw (p.map slV) n R Rc R' ε) :=
          integral_mono (hint n) ((integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul _)
            hpt
      _ = (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
            ∫ cb, probTvDist (uniformMixture Finset.univ fun k : Fin (M n) ↦
                productKernel (slKernelXZ_V p) n (Φ n j cb k))
              (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV)))
              ∂(codebookLaw (p.map slV) n R Rc R' ε) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      _ = (msgCard n Rc : ℝ)⁻¹ * ∑ _j : Fin (msgCard n Rc),
            ∫ c : Fin (M n) → Fin n → 𝒱,
              probTvDist (uniformMixture Finset.univ fun m ↦ productKernel (slKernelXZ_V p) n (c m))
                (Measure.pi fun _ : Fin n ↦ (slKernelXZ_V p ∘ₘ (p.map slV)))
              ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ p.map slV) := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          let ι : Fin (M n) ↪ Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) :=
            ⟨fun k ↦ (((e n).symm k).1, ((e n).symm k).2, j), fun a b h ↦ by
              simp only [Prod.mk.injEq, and_true] at h
              exact (e n).symm.injective (Prod.ext h.1 h.2)⟩
          have hmap_Φ : (codebookLaw (p.map slV) n R Rc R' ε).map (Φ n j) =
              Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ p.map slV :=
            codebookLaw_map_emb (p.map slV) n R Rc R' ε ι
          dsimp only [Φ] at hmap_Φ
          rw [← hmap_Φ, integral_map (hΦ_meas n j).aemeasurable (hsc_meas n).aestronglyMeasurable]
      _ = _ := by
          have hcard_ne0 : (msgCard n Rc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcard_ne0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsc
    (.of_forall fun n ↦ integral_nonneg fun cb ↦ probTvDist_nonneg _ _) (.of_forall hbound)

private lemma exists_subcodebook_decoder
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ decSub : ∀ n, (Fin (msgCard n (virtualRate p ε)) → Fin n → 𝒱) →
        (Fin n → 𝓩) → Fin (msgCard n (virtualRate p ε)),
      (∀ n, Measurable (Function.uncurry (decSub n))) ∧
      Tendsto (fun n : ℕ ↦
          ∫ c : Fin (msgCard n (virtualRate p ε)) → Fin n → 𝒱,
            ((msgCard n (virtualRate p ε) : ℝ)⁻¹ * ∑ m' : Fin (msgCard n (virtualRate p ε)),
              (productKernel (slKernelZ_V p) n (c m')).real {z | decSub n c z ≠ m'})
            ∂(Measure.pi fun _ : Fin (msgCard n (virtualRate p ε)) ↦
              Measure.pi fun _ : Fin n ↦ p.map slV))
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  let R' := virtualRate p ε
  by_cases h0 : mutualInfoRV slZ slV p = 0
  · have hcard : ∀ n, msgCard n R' = 1 := fun n ↦ by
      simp [R', virtualRate_eq_zero_of_eq_zero h0, msgCard_def]
    obtain ⟨hmeas, _, hten⟩ := random_coding_singleton_error_zero (p.map slV) (slKernelZ_V p) hcard
    exact ⟨_, hmeas, hten⟩
  · have hfin : mutualInfo ((p.map slV) ⊗ₘ slKernelZ_V p) ≠ ∞ := by
      rw [mutualInfo_compProd_slKernelZ_V hp]; exact hp.mutualInfo_ZV_ne_top
    have hM_pos : ∀ n, 1 ≤ msgCard n R' := fun n ↦ one_le_msgCard n (virtualRate_nonneg p ε)
    let I := (mutualInfo ((p.map slV) ⊗ₘ slKernelZ_V p)).toReal
    have hI_eq : I = (mutualInfoRV slZ slV p).toReal := by
      dsimp [I]; rw [mutualInfo_compProd_slKernelZ_V hp]
    have hlt : R' < I / Real.log 2 := by
      rw [hI_eq]; exact virtualRate_lt h0 hp.mutualInfo_ZV_ne_top hε
    have hI_lt : R' * Real.log 2 < I := (lt_div_iff₀ (Real.log_pos one_lt_two)).mp hlt
    let δ := (I - R' * Real.log 2) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hM_le : ∀ᶠ n : ℕ in atTop, (msgCard n R' : ℝ) ≤ Real.exp ((n : ℝ) * (I - δ)) := by
      refine .of_forall fun n ↦ ?_
      have h1 : (msgCard n R' : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R') := by
        rw [msgCard_def]; exact Nat.floor_le (Real.rpow_pos_of_pos (by norm_num) _).le
      have h2 : (2 : ℝ) ^ ((n : ℝ) * R') = Real.exp ((n : ℝ) * (R' * Real.log 2)) := by
        rw [← mul_assoc, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      have h3 : R' * Real.log 2 ≤ I - δ := by dsimp [δ]; linarith
      calc (msgCard n R' : ℝ) ≤ Real.exp ((n : ℝ) * (R' * Real.log 2)) := h2 ▸ h1
        _ ≤ Real.exp ((n : ℝ) * (I - δ)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n))
    exact exists_random_coding_decoder_tendsto hfin hM_pos hδ hM_le

/-- Existence of measurable decoders with vanishing codebook-averaged error
\eqref{eq:decoding_error_Q_1}. -/
theorem exists_codebook_decoder_tendsto_err
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p) {R Rc ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hε : 0 < ε) :
    ∃ dec : ∀ n, Codebook n 𝒱 R Rc (virtualRate p ε) ε →
        (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) →
          Fin (msgCard n (virtualRate p ε)),
      (∀ n cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
        dec n cb q.1 q.2.1 q.2.2) ∧
      (∀ n, Integrable (fun cb ↦ (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω})
        (codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε)) ∧
      Tendsto (fun n : ℕ ↦
          ∫ cb, (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω}
            ∂(codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε))
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  let R' := virtualRate p ε
  obtain ⟨decSub, hdecSub_meas, hdecSub_ten⟩ := exists_subcodebook_decoder hp hε
  let dec : ∀ n, Codebook n 𝒱 R Rc R' ε →
      (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R') :=
    fun n cb z j m ↦ decSub n (fun m' ↦ cb m m' j) z
  have hdec : ∀ n cb, Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) ×
      Fin (msgCard n (R + ε)) ↦ dec n cb q.1 q.2.1 q.2.2 := fun n cb ↦ by
    have hmap : (fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
        dec n cb q.1 q.2.1 q.2.2) =
        Function.uncurry (decSub n) ∘ fun q ↦ ((fun m' ↦ cb q.2.2 m' q.2.1), q.1) := rfl
    rw [hmap]
    have hdisc : Measurable fun jm : Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
        fun m' ↦ cb jm.2 m' jm.1 := Measurable.of_discrete
    exact (hdecSub_meas n).comp ((hdisc.comp measurable_snd).prodMk measurable_fst)
  have herr_meas : ∀ n (m : Fin (msgCard n (R + ε))) (j : Fin (msgCard n Rc))
      (m' : Fin (msgCard n R')),
      Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦
        (productKernel (slKernelZ_V p) n (cb m m' j)).real
          {z | decSub n (fun a ↦ cb m a j) z ≠ m'} := fun n m j m' ↦ by
    let ψ : Codebook n 𝒱 R Rc R' ε → (Fin (msgCard n R') → Fin n → 𝒱) := fun cb a ↦ cb m a j
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun a ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp (measurable_pi_apply m)))
    let S : Set (Codebook n 𝒱 R Rc R' ε × (Fin n → 𝓩)) := {q | decSub n (ψ q.1) q.2 ≠ m'}
    have hS : MeasurableSet S := ((measurableSet_singleton m').compl).preimage
      ((hdecSub_meas n).comp ((hψ.comp measurable_fst).prodMk measurable_snd))
    have hφ : Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦ cb m m' j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply m').comp (measurable_pi_apply m))
    simpa [measureReal_def, Kernel.comap_apply, S, ψ] using (((productKernel (slKernelZ_V p)
      n).comap _ hφ).measurable_kernel_prodMk_left hS).ennreal_toReal
  have herr_int_mj : ∀ n (m : Fin (msgCard n (R + ε))) (j : Fin (msgCard n Rc)),
      Integrable (fun cb : Codebook n 𝒱 R Rc R' ε ↦
        (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
          (productKernel (slKernelZ_V p) n (cb m m' j)).real
            {z | decSub n (fun a ↦ cb m a j) z ≠ m'})
        (codebookLaw (p.map slV) n R Rc R' ε) := fun n m j ↦ by
    have hm : Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦
        (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
          (productKernel (slKernelZ_V p) n (cb m m' j)).real
            {z | decSub n (fun a ↦ cb m a j) z ≠ m'} :=
      (Finset.measurable_sum Finset.univ fun m' _ ↦ herr_meas n m j m').const_mul _
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun cb ↦ ?_)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have hpos : (0 : ℝ) < msgCard n R' := Nat.cast_pos.mpr (NeZero.pos _)
    have h0 : 0 ≤ (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
        (productKernel (slKernelZ_V p) n (cb m m' j)).real
          {z | decSub n (fun a ↦ cb m a j) z ≠ m'} :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    have h1 : (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
        (productKernel (slKernelZ_V p) n (cb m m' j)).real
          {z | decSub n (fun a ↦ cb m a j) z ≠ m'} ≤ 1 := by
      calc _ ≤ (msgCard n R' : ℝ)⁻¹ * ∑ _m' : Fin (msgCard n R'), (1 : ℝ) := by
              gcongr with m'; exact measureReal_le_one
        _ = 1 := by simp [inv_mul_cancel₀ hpos.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hint : ∀ n, Integrable (fun cb ↦ (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω})
      (codebookLaw (p.map slV) n R Rc R' ε) := fun n ↦ by
    have := neZero_msgCard n (add_nonneg hR hε.le)
    have := neZero_msgCard n (virtualRate_nonneg p ε)
    have := neZero_msgCard n hRc
    have heq : (fun cb ↦ (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω}) =
        fun cb ↦ (msgCard n (R + ε) : ℝ)⁻¹ * ∑ m : Fin (msgCard n (R + ε)),
          (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
            (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
              (productKernel (slKernelZ_V p) n (cb m m' j)).real
                {z | decSub n (fun a ↦ cb m a j) z ≠ m'} :=
      funext fun cb ↦ q1Law_real_mHat_ne_m' p n cb (dec n cb) (hdec n cb)
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_finsetSum Finset.univ fun j _ ↦ herr_int_mj n m j).const_mul _).const_mul _
  refine ⟨dec, hdec, hint, hdecSub_ten.congr fun n ↦ Eq.symm ?_⟩
  have := neZero_msgCard n (add_nonneg hR hε.le)
  have := neZero_msgCard n (virtualRate_nonneg p ε)
  have := neZero_msgCard n hRc
  have heq : (fun cb ↦ (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω}) =
      fun cb ↦ (msgCard n (R + ε) : ℝ)⁻¹ * ∑ m : Fin (msgCard n (R + ε)),
        (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
          (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
            (productKernel (slKernelZ_V p) n (cb m m' j)).real
              {z | decSub n (fun a ↦ cb m a j) z ≠ m'} :=
    funext fun cb ↦ q1Law_real_mHat_ne_m' p n cb (dec n cb) (hdec n cb)
  have hsub_meas : Measurable fun c : Fin (msgCard n R') → Fin n → 𝒱 ↦
      (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
        (productKernel (slKernelZ_V p) n (c m')).real {z | decSub n c z ≠ m'} := by
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun m' _ ↦ ?_) _
    let S : Set ((Fin (msgCard n R') → Fin n → 𝒱) × (Fin n → 𝓩)) :=
      {q | decSub n q.1 q.2 ≠ m'}
    have hS : MeasurableSet S := ((measurableSet_singleton m').compl).preimage (hdecSub_meas n)
    simpa [measureReal_def, Kernel.comap_apply, S] using
      (((productKernel (slKernelZ_V p) n).comap (fun c ↦ c m')
        (measurable_pi_apply m')).measurable_kernel_prodMk_left hS).ennreal_toReal
  have hrow : ∀ (m : Fin (msgCard n (R + ε))) (j : Fin (msgCard n Rc)),
      ∫ cb, ((msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
          (productKernel (slKernelZ_V p) n (cb m m' j)).real
            {z | decSub n (fun a ↦ cb m a j) z ≠ m'})
          ∂(codebookLaw (p.map slV) n R Rc R' ε) =
        ∫ c : Fin (msgCard n R') → Fin n → 𝒱,
          ((msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
            (productKernel (slKernelZ_V p) n (c m')).real {z | decSub n c z ≠ m'})
          ∂(Measure.pi fun _ : Fin (msgCard n R') ↦ Measure.pi fun _ : Fin n ↦ p.map slV) := by
    intro m j
    have hm_sub : Measurable fun cb : Codebook n 𝒱 R Rc R' ε ↦ fun a : Fin (msgCard n R') ↦
        cb m a j :=
      measurable_pi_iff.mpr fun a ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp (measurable_pi_apply m)))
    let ι : Fin (msgCard n R') ↪
        Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) :=
      ⟨fun a ↦ (m, a, j), fun _ _ h ↦ by cases h; rfl⟩
    have hmap_sub : (codebookLaw (p.map slV) n R Rc R' ε).map
          (fun cb (a : Fin (msgCard n R')) ↦ cb m a j) =
        Measure.pi fun _ : Fin (msgCard n R') ↦ Measure.pi fun _ : Fin n ↦ p.map slV :=
      codebookLaw_map_emb (p.map slV) n R Rc R' ε ι
    rw [← hmap_sub, integral_map hm_sub.aemeasurable hsub_meas.aestronglyMeasurable]
  have h1 : ∀ m : Fin (msgCard n (R + ε)),
      ∫ cb, ((msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
          (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
            (productKernel (slKernelZ_V p) n (cb m m' j)).real
              {z | decSub n (fun a ↦ cb m a j) z ≠ m'})
          ∂(codebookLaw (p.map slV) n R Rc R' ε) =
        ∫ c : Fin (msgCard n R') → Fin n → 𝒱,
          ((msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
            (productKernel (slKernelZ_V p) n (c m')).real {z | decSub n c z ≠ m'})
          ∂(Measure.pi fun _ : Fin (msgCard n R') ↦ Measure.pi fun _ : Fin n ↦ p.map slV) := by
    intro m
    have hRc_ne0 : (msgCard n Rc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ herr_int_mj n m j]
    simp_rw [hrow m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hRc_ne0 _
  dsimp only [R'] at *
  have hR_ne0 : (msgCard n (R + ε) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦
    (integrable_finsetSum Finset.univ fun j _ ↦ herr_int_mj n m j).const_mul _]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hR_ne0 _

private lemma tendsto_measureReal_gt_zero_of_tendsto_integral
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsFiniteMeasure (μ n)]
    (f : ∀ n, Ω n → ℝ) (hf_nn : ∀ n x, 0 ≤ f n x) (hf_int : ∀ n, Integrable (f n) (μ n))
    (hten : Tendsto (fun n ↦ ∫ x, f n x ∂(μ n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real {x | ε < f n x}) atTop (𝓝 0) := by
  have hle : ∀ n, (μ n).real {x | ε < f n x} ≤ ε⁻¹ * ∫ x, f n x ∂(μ n) := fun n ↦ by
    have h1 := mul_meas_ge_le_integral_of_nonneg (.of_forall (hf_nn n)) (hf_int n) ε
    have h2 : (μ n).real {x | ε < f n x} ≤ (μ n).real {x | ε ≤ f n x} :=
      measureReal_mono fun x (hx : ε < f n x) ↦ hx.le
    calc (μ n).real {x | ε < f n x} ≤ (μ n).real {x | ε ≤ f n x} := h2
      _ ≤ ε⁻¹ * ∫ x, f n x ∂(μ n) := (le_inv_mul_iff₀ hε).mpr h1
  have hlim : Tendsto (fun n ↦ ε⁻¹ * ∫ x, f n x ∂(μ n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hten
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall hle)

/-- **Deterministic good codebook and decoder selection**
(\eqref{eq:Distortion_Q_1_fixed_codebook}–\eqref{eq:Q_1_decoding_error_fixed_codebook}):
for all sufficiently large blocklengths $n \ge N_0$, there exist a deterministic codebook `cb_*` and
measurable decoder `dec_*` satisfying all four bounds simultaneously. -/
theorem exists_good_codebook
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Rc Δ ε : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hR_mi : have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
      condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (R * Real.log 2))
    (hRc_mi : mutualInfoRV slY slV p ≤
      ENNReal.ofReal ((R + Rc) * Real.log 2) + mutualInfoRV slZ slV p)
    (hΔ_le : ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (cb : Codebook n 𝒱 R Rc (virtualRate p ε) ε)
        (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) →
          Fin (msgCard n (virtualRate p ε))),
        (Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
          decM' q.1 q.2.1 q.2.2) ∧
        ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb decM') ≤
          ENNReal.ofReal (Δ + ε) ∧
        probTvDist ((q1Law p n cb decM').map q1Y) (Measure.pi fun _ : Fin n ↦ pXZ.fst) ≤ ε ∧
        probTvDist ((q1Law p n cb decM').map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
          ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) ≤ ε ∧
        (q1Law p n cb decM').real {ω | q1M'Hat ω ≠ q1M' ω} ≤ ε := by
  have : IsProbabilityMeasure (p.map slV) :=
    ⟨by rw [Measure.map_apply measurable_slV .univ, preimage_univ, measure_univ]⟩
  obtain ⟨dec, hdec, herr_int, herr_ten⟩ := exists_codebook_decoder_tendsto_err hp hR hRc hε
  obtain ⟨hy_int, hy_ten⟩ := tendsto_codebookLaw_probTvDist_Y hp hR hRc hε hRc_mi dec hdec
  obtain ⟨hjxz_int, hjxz_ten⟩ := tendsto_codebookLaw_probTvDist_JXZ hp hR hRc hε hR_mi dec hdec
  let C := fun n ↦ codebookLaw (p.map slV) n R Rc (virtualRate p ε) ε
  have h1 := tendsto_measureReal_gt_zero_of_tendsto_integral C
    (fun n cb ↦ probTvDist ((q1Law p n cb (dec n cb)).map q1Y)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst))
    (fun _ _ ↦ probTvDist_nonneg _ _) hy_int hy_ten hε
  have h2 := tendsto_measureReal_gt_zero_of_tendsto_integral C
    (fun n cb ↦ probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
      ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)))
    (fun _ _ ↦ probTvDist_nonneg _ _) hjxz_int hjxz_ten hε
  have h3 := tendsto_measureReal_gt_zero_of_tendsto_integral C
    (fun n cb ↦ (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω})
    (fun _ _ ↦ measureReal_nonneg) herr_int herr_ten hε
  let η : ℝ := (ε / (Δ + ε)) / 3
  have hΔε_pos : 0 < Δ + ε := by linarith
  have hη : 0 < η := div_pos (div_pos hε hΔε_pos) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      (C n).real {cb | ε < probTvDist ((q1Law p n cb (dec n cb)).map q1Y)
        (Measure.pi fun _ : Fin n ↦ pXZ.fst)} < η ∧
      (C n).real {cb | ε < probTvDist ((q1Law p n cb (dec n cb)).map
        (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
        ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n))} < η ∧
      (C n).real {cb | ε < (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω}} < η :=
    (h1.eventually (gt_mem_nhds hη)).and
      ((h2.eventually (gt_mem_nhds hη)).and (h3.eventually (gt_mem_nhds hη)))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hN₀ n hn
  let A : Set (Codebook n 𝒱 R Rc (virtualRate p ε) ε) :=
    {cb | ∫⁻ ω, ENNReal.ofReal (seqDistortion d n (q1X ω) (q1Y ω)) ∂(q1Law p n cb (dec n cb)) ≤
      ENNReal.ofReal (Δ + ε)}
  let B₁ : Set (Codebook n 𝒱 R Rc (virtualRate p ε) ε) :=
    {cb | ε < probTvDist ((q1Law p n cb (dec n cb)).map q1Y)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)}
  let B₂ : Set (Codebook n 𝒱 R Rc (virtualRate p ε) ε) :=
    {cb | ε < probTvDist ((q1Law p n cb (dec n cb)).map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))))
      ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n))}
  let B₃ : Set (Codebook n 𝒱 R Rc (virtualRate p ε) ε) :=
    {cb | ε < (q1Law p n cb (dec n cb)).real {ω | q1M'Hat ω ≠ q1M' ω}}
  have hA_prob : ε / (Δ + ε) ≤ (C n).real A := by
    have hge := codebookLaw_dist_le_prob_ge hp n hd hR hRc hΔ hε hΔ_le (dec n) (hdec n)
    have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hge
    rwa [ENNReal.toReal_ofReal (div_nonneg hε.le hΔε_pos.le), ← measureReal_def] at htoReal
  have hB_prob : (C n).real (B₁ ∪ B₂ ∪ B₃) < ε / (Δ + ε) := by
    have h12 : (C n).real (B₁ ∪ B₂ ∪ B₃) ≤ (C n).real B₁ + (C n).real B₂ + (C n).real B₃ :=
      (measureReal_union_le _ _).trans (by linarith [measureReal_union_le (μ := C n) B₁ B₂])
    dsimp only [B₁, B₂, B₃, η] at hb1 hb2 hb3 h12 ⊢
    linarith [h12, hb1, hb2, hb3]
  have hnot_sub : ¬ (A ⊆ B₁ ∪ B₂ ∪ B₃) := fun hsub ↦
    (hB_prob.trans_le hA_prob).not_ge (measureReal_mono hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨cb, hcbA, hcbB⟩ := hnot_sub
  simp only [B₁, B₂, B₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcbB
  exact ⟨cb, dec n cb, hdec n cb, hcbA, hcbB.1.1, hcbB.1.2, hcbB.2⟩

end SoftCoveringAndDecodingBounds

end CodebookAveragedBoundsAndSelection

end Papers.arxiv_2305_13116
