module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.FourierProductLocal
public import Papers.arxiv_2302_13772.PseudofunctionsProduct1D
public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic

import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport
import Papers.arxiv_2302_13772.PseudofunctionsSingularSupport1D
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization

/-!
# Hörmander's Wave Front Set Criterion and Product of `(x + i0)^λ`

Formalization of Remark `\ref{rem:FourierProduct}`(c) and the wave-front-set criterion in
Remark `\ref{rem:xplusi0}` (`main.tex`, Section 3, lines 297–300,
305–308) of Gimperlein–Oberguggenberger, *"Solutions to semilinear wave equations of very low
regularity"* (`arXiv:2302.13772v2`), using standard Lean axioms:

* `HormanderWFDisjoint`, `hormanderProduct`, `hormanderProduct_eq_of_hasLocalFourierProduct`,
  `rem_fourierProduct_c_hormander`, `waveFrontSet_xPlusI0Tempered_subset`, and
  `hormanderWFDisjoint_xPlusI0Tempered`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal FourierTransform NNReal
  Pointwise RealInnerProductSpace SchwartzMap

section HormanderWaveFront

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Hörmander's wave front set condition** (`arXiv:2302.13772`, Section 3, Remark
`\ref{rem:FourierProduct}`(c), lines 297–300): `WF(u) ∩ (-WF(v)) = ∅`, i.e.,
`(x, ξ) ∈ WF(u) → (x, -ξ) ∉ WF(v)`. -/
def HormanderWFDisjoint (u v : 𝓓'((⊤ : Opens E), ℂ)) : Prop :=
  ∀ x ξ : E, (x, ξ) ∈ u.waveFrontSet → (x, -ξ) ∉ v.waveFrontSet

/-- **Hörmander product** of two distributions `u, v ∈ 𝓓'(E)`: the unique localized Fourier
product whenever it exists, and `0` otherwise. -/
def hormanderProduct (u v : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) := by
  classical
  exact if h : ∃ w : 𝓓'((⊤ : Opens E), ℂ), HasLocalFourierProduct u v w then h.choose else 0

theorem hormanderProduct_eq_of_hasLocalFourierProduct {u v w : 𝓓'((⊤ : Opens E), ℂ)}
    (h : HasLocalFourierProduct u v w) : hormanderProduct u v = w := by
  classical
  have hex : ∃ w', HasLocalFourierProduct u v w' := ⟨w, h⟩
  simp only [hormanderProduct, hex, dite_true]
  exact hex.choose_spec.unique h

private theorem exists_hormander_local_data {u v : 𝓓'((⊤ : Opens E), ℂ)}
    (hdisj : HormanderWFDisjoint u v) (x : E) :
    ∃ U : Opens E, x ∈ U ∧ ∀ χ : 𝓓((⊤ : Opens E), ℝ), tsupport (χ : E → ℝ) ⊆ (U : Set E) →
      ∃ (hFu : IsPolyLocInt (u.localFourier (toComplexTF χ)))
        (hFv : IsPolyLocInt (v.localFourier (toComplexTF χ)))
        (_ : IsPolyLocInt (fun ξ : E ↦
          ∫ η : E, u.localFourier (toComplexTF χ) (ξ - η) * v.localFourier (toComplexTF χ) η)),
        FourierTransform.fourier (realCutoffTempered χ u) =
          temperedOfPolyLocInt (u.localFourier (toComplexTF χ)) hFu ∧
        FourierTransform.fourier (realCutoffTempered χ v) =
          temperedOfPolyLocInt (v.localFourier (toComplexTF χ)) hFv ∧
        (∀ ξ : E, Integrable (fun η : E ↦
          u.localFourier (toComplexTF χ) (ξ - η) * v.localFourier (toComplexTF χ) η) volume) ∧
        (∃ N : ℕ, Integrable (fun ξ : E ↦
          (∫ η : E, ‖u.localFourier (toComplexTF χ) (ξ - η) *
            v.localFourier (toComplexTF χ) η‖) * japaneseBracket ξ ^ (-(N : ℝ))) volume) := by
  classical
  have hcov : ∀ (θ : E), θ ∈ Metric.sphere (0 : E) 1 →
      ∃ (W : Set E) (Γ : Set E) (b : Bool), W ∈ 𝓝 x ∧ IsOpen Γ ∧ θ ∈ Γ ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        (if b then ∀ ψ : 𝓓((⊤ : Opens E), ℂ), tsupport (ψ : E → ℂ) ⊆ W →
            ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖u.localFourier ψ (-η)‖ ≤ C
          else ∀ ψ : 𝓓((⊤ : Opens E), ℂ), tsupport (ψ : E → ℂ) ⊆ W →
            ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖v.localFourier ψ η‖ ≤ C) := fun θ hθ ↦ by
    have hθ0 : θ ≠ 0 := by intro h0; simp [h0] at hθ
    by_cases hu : u.IsMicrolocallySmoothAt x (-θ)
    · obtain ⟨W, hW, Γ, hΓo, hθΓ, hΓc, hdec⟩ := hu.exists_nhds_cone
      refine ⟨W, -Γ, true, hW, hΓo.neg, by simpa using hθΓ,
        fun t ht η hη ↦ by simpa [smul_neg] using hΓc t ht (-η) hη,
        fun ψ hψ N ↦ ?_⟩
      obtain ⟨C, hC⟩ := hdec ψ hψ N
      exact ⟨C, fun η hη ↦ by simpa [norm_neg] using hC (-η) hη⟩
    · have hv : v.IsMicrolocallySmoothAt x θ := by
        by_contra hnv
        exact hdisj x (-θ)
          (Distribution.mem_waveFrontSet_iff.mpr ⟨trivial, neg_ne_zero.mpr hθ0, hu⟩)
          (by rw [neg_neg]; exact Distribution.mem_waveFrontSet_iff.mpr ⟨trivial, hθ0, hnv⟩)
      obtain ⟨W, hW, Γ, hΓo, hθΓ, hΓc, hdec⟩ := hv.exists_nhds_cone
      exact ⟨W, Γ, false, hW, hΓo, hθΓ, hΓc, hdec⟩
  choose W Γ b hW hΓo hθΓ hΓc hdec using hcov
  have hS_cpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  obtain ⟨ι, hι⟩ := hS_cpt.elim_nhds_subcover
    (fun θ ↦ if h : θ ∈ Metric.sphere (0 : E) 1 then Γ θ h else ∅)
    fun θ hθ ↦ by
      simp only [hθ, ↓reduceDIte]
      exact (hΓo θ hθ).mem_nhds (hθΓ θ hθ)
  let Wint : Set E := ⋂ θ ∈ ι, if h : θ ∈ Metric.sphere (0 : E) 1 then W θ h else Set.univ
  have hWint_nhds : Wint ∈ 𝓝 x := (Filter.biInter_mem ι.finite_toSet).mpr fun θ _ ↦ by
    split_ifs with h
    · exact hW θ h
    · exact Filter.univ_mem
  obtain ⟨Uset, hUsub, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hWint_nhds
  let Γu : Set E := ⋃ θ ∈ ι, if h : θ ∈ Metric.sphere (0 : E) 1 then
    if b θ h then -Γ θ h else ∅ else ∅
  let Γv : Set E := ⋃ θ ∈ ι, if h : θ ∈ Metric.sphere (0 : E) 1 then
    if b θ h then ∅ else Γ θ h else ∅
  have hΓu_open : IsOpen Γu := isOpen_biUnion fun θ _ ↦ by
    split_ifs with h hb
    · exact (hΓo θ h).neg
    · exact isOpen_empty
    · exact isOpen_empty
  have hΓv_open : IsOpen Γv := isOpen_biUnion fun θ _ ↦ by
    split_ifs with h hb
    · exact isOpen_empty
    · exact hΓo θ h
    · exact isOpen_empty
  have hΓu_cone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γu, t • η ∈ Γu := fun t ht η hη ↦ by
    simp only [Γu, Set.mem_iUnion, exists_prop] at hη ⊢
    obtain ⟨θ, hθι, hη'⟩ := hη
    refine ⟨θ, hθι, ?_⟩
    split_ifs at hη' ⊢ with h hb
    · simpa [smul_neg] using hΓc θ h t ht (-η) hη'
    · exact hη'.elim
    · exact hη'.elim
  have hΓv_cone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γv, t • η ∈ Γv := fun t ht η hη ↦ by
    simp only [Γv, Set.mem_iUnion, exists_prop] at hη ⊢
    obtain ⟨θ, hθι, hη'⟩ := hη
    refine ⟨θ, hθι, ?_⟩
    split_ifs at hη' ⊢ with h hb
    · exact hη'.elim
    · exact hΓc θ h t ht η hη'
    · exact hη'.elim
  have hS_sub : Metric.sphere (0 : E) 1 ⊆ (-Γu) ∪ Γv := fun θ hθ ↦ by
    have hm := hι.2 hθ
    simp only [Set.mem_iUnion, exists_prop] at hm
    obtain ⟨θ₀, hθ₀ι, hθ₀⟩ := hm
    split_ifs at hθ₀ with h0
    · cases hb : b θ₀ h0
      · right; simp only [Γv, Set.mem_iUnion, exists_prop]
        exact ⟨θ₀, hθ₀ι, by
          simp only [h0, ↓reduceDIte, hb, Bool.false_eq_true, ↓reduceIte]; exact hθ₀⟩
      · left; simp only [Set.mem_neg, Γu, Set.mem_iUnion, exists_prop]
        exact ⟨θ₀, hθ₀ι, by
          simp only [h0, ↓reduceDIte, hb, ↓reduceIte, Set.mem_neg, neg_neg]; exact hθ₀⟩
    · exact hθ₀.elim
  let K : Set E := Metric.sphere (0 : E) 1 \ Γv
  have hK_cpt : IsCompact K := hS_cpt.diff hΓv_open
  have hK_sub : K ⊆ -Γu := fun θ hθ ↦ (hS_sub hθ.1).resolve_right hθ.2
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_cpt.exists_thickening_subset_open hΓu_open.neg hK_sub
  let R : ℝ := max 2 (4 / δ + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRδ : 2 / (R - 1) < δ := by
    have h1 : 4 / δ + 1 ≤ R - 1 := by linarith [le_max_right (2 : ℝ) (4 / δ + 2)]
    rw [div_lt_iff₀ (by linarith : 0 < R - 1)]
    have h2 : 4 + δ ≤ (R - 1) * δ := by
      have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      rwa [add_mul, div_mul_cancel₀ 4 hδ_pos.ne', one_mul] at this
    linarith
  refine ⟨⟨Uset, hUopen⟩, hxU, fun χ hχ ↦ ?_⟩
  obtain ⟨hFu, h𝓕u⟩ := fourier_cutoffToTempered_eq_localFourier χ u
  obtain ⟨hFv, h𝓕v⟩ := fourier_cutoffToTempered_eq_localFourier χ v
  let F := u.localFourier (toComplexTF χ)
  let G := v.localFourier (toComplexTF χ)
  have hχC_sub : tsupport ((toComplexTF χ : 𝓓((⊤ : Opens E), ℂ)) : E → ℂ) ⊆ Uset := by
    have hs : Function.support ((toComplexTF χ : 𝓓((⊤ : Opens E), ℂ)) : E → ℂ) =
        Function.support (χ : E → ℝ) := by
      ext z; simp [toComplexTF_apply]
    simpa [tsupport, hs] using hχ
  have hdec_u : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γu, (1 + ‖η‖) ^ N * ‖F η‖ ≤ C := fun N ↦ by
    have hfin : ∀ θ ∈ ι, ∃ C : ℝ, 0 ≤ C ∧
        ∀ η, (if h : θ ∈ Metric.sphere (0 : E) 1 then
            if b θ h then η ∈ -Γ θ h else False else False) →
          (1 + ‖η‖) ^ N * ‖F η‖ ≤ C := fun θ hθι ↦ by
      split_ifs with h hb
      · have hsubW : tsupport ((toComplexTF χ : 𝓓((⊤ : Opens E), ℂ)) : E → ℂ) ⊆ W θ h :=
          hχC_sub.trans (hUsub.trans fun z hz ↦ by
            have := Set.mem_iInter₂.mp hz θ hθι
            simpa only [h, ↓reduceDIte] using this)
        have hdec_b := hdec θ h
        simp only [hb, ↓reduceIte] at hdec_b
        obtain ⟨C, hC⟩ := hdec_b (toComplexTF χ) hsubW N
        exact ⟨max C 0, le_max_right _ _, fun η hη ↦ by
          have := hC (-η) hη; simp only [neg_neg, norm_neg] at this
          exact this.trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
      · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    choose Cu hCu_nn hCu using hfin
    refine ⟨∑ θ ∈ ι, if h : θ ∈ ι then Cu θ h else 0,
      Finset.sum_nonneg fun θ hθ ↦ by simp only [hθ, ↓reduceDIte]; exact hCu_nn θ hθ,
      fun η hη ↦ ?_⟩
    simp only [Γu, Set.mem_iUnion, exists_prop] at hη
    obtain ⟨θ, hθι, hη'⟩ := hη
    refine (hCu θ hθι η (by split_ifs at hη' ⊢ <;> assumption)).trans ?_
    have hsingle := Finset.single_le_sum (f := fun θ ↦ if h : θ ∈ ι then Cu θ h else 0)
      (fun θ' hθ' ↦ by simp only [hθ', ↓reduceDIte]; exact hCu_nn θ' hθ') hθι
    simpa [hθι] using hsingle
  have hdec_v : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Γv, (1 + ‖η‖) ^ N * ‖G η‖ ≤ C := fun N ↦ by
    have hfin : ∀ θ ∈ ι, ∃ C : ℝ, 0 ≤ C ∧
        ∀ η, (if h : θ ∈ Metric.sphere (0 : E) 1 then
            if b θ h then False else η ∈ Γ θ h else False) →
          (1 + ‖η‖) ^ N * ‖G η‖ ≤ C := fun θ hθι ↦ by
      split_ifs with h hb
      · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
      · have hsubW : tsupport ((toComplexTF χ : 𝓓((⊤ : Opens E), ℂ)) : E → ℂ) ⊆ W θ h :=
          hχC_sub.trans (hUsub.trans fun z hz ↦ by
            have := Set.mem_iInter₂.mp hz θ hθι
            simpa only [h, ↓reduceDIte] using this)
        have hdec_b := hdec θ h
        simp only [hb] at hdec_b
        obtain ⟨C, hC⟩ := hdec_b (toComplexTF χ) hsubW N
        exact ⟨max C 0, le_max_right _ _, fun η hη ↦ (hC η hη).trans (le_max_left _ _)⟩
      · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    choose Cv hCv_nn hCv using hfin
    refine ⟨∑ θ ∈ ι, if h : θ ∈ ι then Cv θ h else 0,
      Finset.sum_nonneg fun θ hθ ↦ by simp only [hθ, ↓reduceDIte]; exact hCv_nn θ hθ,
      fun η hη ↦ ?_⟩
    simp only [Γv, Set.mem_iUnion, exists_prop] at hη
    obtain ⟨θ, hθι, hη'⟩ := hη
    refine (hCv θ hθι η (by split_ifs at hη' ⊢ <;> assumption)).trans ?_
    have hsingle := Finset.single_le_sum (f := fun θ ↦ if h : θ ∈ ι then Cv θ h else 0)
      (fun θ' hθ' ↦ by simp only [hθ', ↓reduceDIte]; exact hCv_nn θ' hθ') hθι
    simpa [hθι] using hsingle
  obtain ⟨CF, kF, hCF⟩ := u.exists_norm_localFourier_le (toComplexTF χ)
  obtain ⟨CG, kG, hCG⟩ := v.exists_norm_localFourier_le (toComplexTF χ)
  let CF' := max CF 0; let CG' := max CG 0
  have hCF' : ∀ η, ‖F η‖ ≤ CF' * (1 + ‖η‖) ^ kF := fun η ↦
    (hCF η).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hCG' : ∀ η, ‖G η‖ ≤ CG' * (1 + ‖η‖) ^ kG := fun η ↦
    (hCG η).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hCF'_nn : 0 ≤ CF' := le_max_right _ _
  have hCG'_nn : 0 ≤ CG' := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  let d : ℕ := Module.finrank ℝ E
  let M : ℕ := kF + kG + d + 1
  obtain ⟨Du, hDu_nn, hDu⟩ := hdec_u M
  obtain ⟨Dv, hDv_nn, hDv⟩ := hdec_v M
  let Ctail : ℝ := CF' * 2 ^ kF * Dv + Du * 2 ^ M * CG'
  have hCtail_nn : 0 ≤ Ctail := add_nonneg
    (mul_nonneg (mul_nonneg hCF'_nn (by positivity)) hDv_nn)
    (mul_nonneg (mul_nonneg hDu_nn (by positivity)) hCG'_nn)
  have htail : ∀ ξ η : E, R * (1 + ‖ξ‖) ≤ ‖η‖ →
      ‖F (ξ - η) * G η‖ ≤ Ctail * japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) := fun ξ η hηR ↦ by
    have hη_pos : 0 < ‖η‖ := lt_of_lt_of_le
      (mul_pos hR_pos (by linarith [norm_nonneg ξ])) hηR
    have hξ_le_η : ‖ξ‖ ≤ ‖η‖ := by nlinarith [norm_nonneg ξ]
    have hξη_ge : (R - 1) * (1 + ‖ξ‖) ≤ ‖ξ - η‖ := by
      have := norm_sub_norm_le η ξ; rw [norm_sub_rev] at this; nlinarith
    have hξη_half : ‖η‖ / 2 ≤ ‖ξ - η‖ := by
      have := norm_sub_norm_le η ξ; rw [norm_sub_rev] at this; nlinarith
    have hξη_pos : 0 < ‖ξ - η‖ := lt_of_lt_of_le (half_pos hη_pos) hξη_half
    have hbr_le : japaneseBracket η ≤ 1 + ‖η‖ := by
      rw [japaneseBracket_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [norm_nonneg η]⟩
    have hbr_pow : (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ)) ≤ japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos η) hbr_le (by linarith)
    let θ : E := ‖η‖⁻¹ • η
    have hθS : θ ∈ Metric.sphere (0 : E) 1 := by
      simp [θ, norm_smul, inv_mul_cancel₀ hη_pos.ne']
    rw [norm_mul]
    by_cases hθv : θ ∈ Γv
    · have hηv : η ∈ Γv := by
        simpa [θ, smul_smul, mul_inv_cancel₀ hη_pos.ne'] using hΓv_cone ‖η‖ hη_pos θ hθv
      have h1 : 1 + ‖ξ - η‖ ≤ 2 * (1 + ‖η‖) := by linarith [norm_sub_le ξ η]
      have hF_le : ‖F (ξ - η)‖ ≤ CF' * 2 ^ kF * (1 + ‖η‖) ^ kF := by
        calc ‖F (ξ - η)‖ ≤ CF' * (1 + ‖ξ - η‖) ^ kF := hCF' _
          _ ≤ CF' * (2 * (1 + ‖η‖)) ^ kF := mul_le_mul_of_nonneg_left (by gcongr) (le_max_right _ _)
          _ = _ := by rw [mul_pow]; ring
      have hG_le : ‖G η‖ ≤ Dv * (1 + ‖η‖) ^ (-(M : ℝ)) := by
        have hpos : 0 < (1 + ‖η‖) ^ M := by positivity
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_mul_inv_iff₀ hpos, mul_comm]
        exact hDv η hηv
      have hexp : (1 + ‖η‖) ^ kF * (1 + ‖η‖) ^ (-(M : ℝ)) ≤
          japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖η‖)]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η])
          (by dsimp [M]; push_cast; linarith)).trans hbr_pow
      calc ‖F (ξ - η)‖ * ‖G η‖
          ≤ (CF' * 2 ^ kF * (1 + ‖η‖) ^ kF) * (Dv * (1 + ‖η‖) ^ (-(M : ℝ))) :=
            mul_le_mul hF_le hG_le (norm_nonneg _) (by positivity)
        _ = (CF' * 2 ^ kF * Dv) * ((1 + ‖η‖) ^ kF * (1 + ‖η‖) ^ (-(M : ℝ))) := by ring
        _ ≤ Ctail * japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul
              (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hDu_nn (by positivity)) hCG'_nn))
              hexp (by positivity) hCtail_nn
    · let θ' : E := ‖ξ - η‖⁻¹ • (ξ - η)
      have hdist : dist (-θ') θ < δ := by
        rw [dist_eq_norm, show -θ' - θ = -(θ' + θ) by abel, norm_neg]
        have hsum : θ' + θ = ‖ξ - η‖⁻¹ • ξ + (‖η‖⁻¹ - ‖ξ - η‖⁻¹) • η := by
          dsimp [θ', θ]; rw [smul_sub, sub_smul]; abel
        rw [hsum]
        have h1 : ‖‖ξ - η‖⁻¹ • ξ + (‖η‖⁻¹ - ‖ξ - η‖⁻¹) • η‖ ≤
            ‖ξ - η‖⁻¹ * ‖ξ‖ + |‖η‖⁻¹ - ‖ξ - η‖⁻¹| * ‖η‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξη_pos.le),
            Real.norm_eq_abs]
        have h2 : |‖η‖⁻¹ - ‖ξ - η‖⁻¹| * ‖η‖ ≤ ‖ξ‖ / ‖ξ - η‖ := by
          rw [inv_sub_inv hη_pos.ne' hξη_pos.ne', abs_div, abs_mul,
            abs_of_pos hη_pos, abs_of_pos hξη_pos, mul_comm ‖η‖, div_mul_eq_mul_div,
            mul_div_mul_right _ _ hη_pos.ne']
          exact div_le_div_of_nonneg_right (by
            have htri1 : ‖ξ - η‖ ≤ ‖ξ‖ + ‖η‖ := norm_sub_le ξ η
            have htri2 : ‖η‖ ≤ ‖ξ‖ + ‖ξ - η‖ := by
              have := norm_sub_le ξ (ξ - η); simpa using this
            rw [abs_le]; constructor <;> linarith)
            hξη_pos.le
        have h3 : 2 * ‖ξ‖ / ‖ξ - η‖ ≤ 2 / (R - 1) := by
          rw [div_le_div_iff₀ hξη_pos (by linarith : 0 < R - 1)]
          nlinarith [norm_nonneg ξ]
        calc ‖‖ξ - η‖⁻¹ • ξ + (‖η‖⁻¹ - ‖ξ - η‖⁻¹) • η‖
            ≤ ‖ξ - η‖⁻¹ * ‖ξ‖ + ‖ξ‖ / ‖ξ - η‖ := by linarith
          _ = 2 * ‖ξ‖ / ‖ξ - η‖ := by ring
          _ ≤ 2 / (R - 1) := h3
          _ < δ := hRδ
      have hθ'u : θ' ∈ Γu := by
        have hmem := hthick (Metric.mem_thickening_iff.mpr ⟨θ, ⟨hθS, hθv⟩, hdist⟩)
        simpa using hmem
      have hξηu : ξ - η ∈ Γu := by
        simpa [θ', smul_smul, mul_inv_cancel₀ hξη_pos.ne'] using hΓu_cone ‖ξ - η‖ hξη_pos θ' hθ'u
      have hF_le : ‖F (ξ - η)‖ ≤ Du * 2 ^ M * (1 + ‖η‖) ^ (-(M : ℝ)) := by
        have hpos1 : 0 < (1 + ‖ξ - η‖) ^ M := by positivity
        have h1 : ‖F (ξ - η)‖ ≤ Du / (1 + ‖ξ - η‖) ^ M := by
          rw [le_div_iff₀ hpos1, mul_comm]; exact hDu (ξ - η) hξηu
        have h2 : (1 + ‖η‖) / 2 ≤ 1 + ‖ξ - η‖ := by linarith
        have h3 : ((1 + ‖η‖) / 2) ^ M ≤ (1 + ‖ξ - η‖) ^ M := by gcongr
        have h4 : Du / (1 + ‖ξ - η‖) ^ M ≤ Du / ((1 + ‖η‖) / 2) ^ M :=
          div_le_div_of_nonneg_left hDu_nn (by positivity) h3
        refine h1.trans (h4.trans_eq ?_)
        rw [div_pow, div_div_eq_mul_div, Real.rpow_neg (by positivity), Real.rpow_natCast,
          div_eq_mul_inv]
      have hexp : (1 + ‖η‖) ^ (-(M : ℝ)) * (1 + ‖η‖) ^ kG ≤
          japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖η‖)]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η])
          (by dsimp [M]; push_cast; linarith)).trans hbr_pow
      calc ‖F (ξ - η)‖ * ‖G η‖
          ≤ (Du * 2 ^ M * (1 + ‖η‖) ^ (-(M : ℝ))) * (CG' * (1 + ‖η‖) ^ kG) :=
            mul_le_mul hF_le (hCG' η) (norm_nonneg _) (by positivity)
        _ = (Du * 2 ^ M * CG') * ((1 + ‖η‖) ^ (-(M : ℝ)) * (1 + ‖η‖) ^ kG) := by ring
        _ ≤ Ctail * japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul
              (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hCF'_nn (by positivity)) hDv_nn))
              hexp (by positivity) hCtail_nn
  have hbr_int : Integrable (fun η : E ↦ japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) volume :=
    integrable_japaneseBracket_rpow (by push_cast; linarith)
  have hball_bd : ∀ ξ : E,
      let r := R * (1 + ‖ξ‖)
      Integrable (fun η : E ↦ F (ξ - η) * G η) volume ∧
      ∫ η : E, ‖F (ξ - η) * G η‖ ≤
        (CF' * CG' * (2 + R) ^ (kF + kG) * R ^ d * (volume (Metric.closedBall (0 : E) 1)).toReal +
          Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) * (1 + ‖ξ‖) ^ (kF + kG +
            d) := by
    intro ξ r
    have hcont_fg : Continuous (fun η : E ↦ F (ξ - η) * G η) :=
      ((u.continuous_localFourier (toComplexTF χ)).comp (continuous_const.sub continuous_id)).mul
        (v.continuous_localFourier (toComplexTF χ))
    have hCball_pt : ∀ η ∈ Metric.closedBall (0 : E) r,
        ‖F (ξ - η) * G η‖ ≤ CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG) := fun η hη ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hη
      have h1 : 1 + ‖ξ - η‖ ≤ (2 + R) * (1 + ‖ξ‖) := by
        have := norm_sub_le ξ η; dsimp [r] at hη
        calc 1 + ‖ξ - η‖ ≤ 1 + (‖ξ‖ + ‖η‖) := by linarith
          _ ≤ 1 + ‖ξ‖ + R * (1 + ‖ξ‖) := by linarith
          _ ≤ (2 + R) * (1 + ‖ξ‖) := by nlinarith [norm_nonneg ξ]
      have h2 : 1 + ‖η‖ ≤ (2 + R) * (1 + ‖ξ‖) := by
        dsimp [r] at hη; nlinarith [norm_nonneg ξ]
      rw [norm_mul]
      calc ‖F (ξ - η)‖ * ‖G η‖
          ≤ (CF' * (1 + ‖ξ - η‖) ^ kF) * (CG' * (1 + ‖η‖) ^ kG) :=
            mul_le_mul (hCF' _) (hCG' _) (norm_nonneg _) (by positivity)
        _ ≤ (CF' * ((2 + R) * (1 + ‖ξ‖)) ^ kF) * (CG' * ((2 + R) * (1 + ‖ξ‖)) ^ kG) := by gcongr
        _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    let gdom : E → ℝ := Set.indicator (Metric.closedBall (0 : E) r)
        (fun _ ↦ CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) +
      fun η ↦ Ctail * japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))
    have hball_fin : volume (Metric.closedBall (0 : E) r) ≠ ⊤ :=
      (isCompact_closedBall (0 : E) r).measure_lt_top.ne
    have hgdom_int : Integrable gdom volume :=
      ((integrableOn_const (by simp [hball_fin])).integrable_indicator
        measurableSet_closedBall).add (hbr_int.const_mul Ctail)
    have hpt_dom : ∀ η : E, ‖F (ξ - η) * G η‖ ≤ gdom η := fun η ↦ by
      dsimp only [gdom, Pi.add_apply]
      by_cases hη : η ∈ Metric.closedBall (0 : E) r
      · rw [Set.indicator_of_mem hη]
        linarith [hCball_pt η hη, mul_nonneg hCtail_nn (Real.rpow_nonneg (japaneseBracket_pos η).le
          (-((d + 1 : ℕ) : ℝ)))]
      · rw [Set.indicator_of_notMem hη, zero_add]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hη
        exact htail ξ η hη.le
    have hint : Integrable (fun η : E ↦ F (ξ - η) * G η) volume :=
      hgdom_int.mono' hcont_fg.aestronglyMeasurable (Filter.Eventually.of_forall hpt_dom)
    refine ⟨hint, (integral_mono hint.norm hgdom_int hpt_dom).trans ?_⟩
    change (∫ η : E, Set.indicator (Metric.closedBall (0 : E) r)
          (fun _ ↦ CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) η +
        Ctail * japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) ≤ _
    rw [integral_add ((integrableOn_const
        (by simp [hball_fin])).integrable_indicator
        measurableSet_closedBall) (hbr_int.const_mul Ctail),
      integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
      Measure.real_def,
      Measure.addHaar_closedBall volume (0 : E) (by dsimp [r]; positivity : 0 ≤ r),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [r]; positivity),
      integral_const_mul]
    have hball_le : (volume (Metric.ball (0 : E) 1)).toReal ≤
        (volume (Metric.closedBall (0 : E) 1)).toReal :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono Metric.ball_subset_closedBall)
    have h1pow : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (kF + kG + d) := one_le_pow₀ (by linarith [norm_nonneg ξ])
    have hctail_nn : 0 ≤ Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) :=
      mul_nonneg hCtail_nn (integral_nonneg fun _ ↦ Real.rpow_nonneg (japaneseBracket_pos _).le _)
    have hrpow : r ^ d = R ^ d * (1 + ‖ξ‖) ^ d := mul_pow R (1 + ‖ξ‖) d
    have hcoef_nn : 0 ≤ r ^ d * (CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) := by
      dsimp [r]; positivity
    change r ^ d * (volume (Metric.ball (0 : E) 1)).toReal *
        (CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) + _ ≤ _
    have h1 : r ^ d * (volume (Metric.ball (0 : E) 1)).toReal *
          (CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) ≤
        r ^ d * (volume (Metric.closedBall (0 : E) 1)).toReal *
          (CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) := by
      nlinarith [hball_le, hcoef_nn]
    have h2 : Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ)) ≤
        (Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) *
          (1 + ‖ξ‖) ^ (kF + kG + d) :=
      le_mul_of_one_le_right hctail_nn h1pow
    rw [hrpow] at h1 ⊢
    rw [pow_add (1 + ‖ξ‖) (kF + kG) d] at h2 ⊢
    linarith [h1, h2, show
      R ^ d * (1 + ‖ξ‖) ^ d * (volume (Metric.closedBall (0 : E) 1)).toReal *
          (CF' * CG' * (2 + R) ^ (kF + kG) * (1 + ‖ξ‖) ^ (kF + kG)) +
        (Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) *
          ((1 + ‖ξ‖) ^ (kF + kG) * (1 + ‖ξ‖) ^ d) =
      (CF' * CG' * (2 + R) ^ (kF + kG) * R ^ d * (volume (Metric.closedBall (0 : E) 1)).toReal +
        Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))) *
          ((1 + ‖ξ‖) ^ (kF + kG) * (1 + ‖ξ‖) ^ d) by ring]
  let Kpol : ℝ := CF' * CG' * (2 + R) ^ (kF + kG) * R ^ d *
    (volume (Metric.closedBall (0 : E) 1)).toReal +
    Ctail * ∫ η : E, japaneseBracket η ^ (-((d + 1 : ℕ) : ℝ))
  have hKpol_nn : 0 ≤ Kpol := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCF'_nn hCG'_nn) (by positivity))
      (by positivity)) ENNReal.toReal_nonneg)
    (mul_nonneg hCtail_nn (integral_nonneg fun _ ↦ Real.rpow_nonneg (japaneseBracket_pos _).le _))
  have hFw_meas : AEStronglyMeasurable (fun ξ : E ↦ ∫ η : E, F (ξ - η) * G η) volume :=
    (((u.continuous_localFourier (toComplexTF χ)).comp
      (continuous_fst.sub continuous_snd)).mul
      ((v.continuous_localFourier (toComplexTF χ)).comp
        continuous_snd)).aestronglyMeasurable.integral_prod_right'
  have hN_int : Integrable (fun ξ : E ↦ (∫ η : E, ‖F (ξ - η) * G η‖) *
      japaneseBracket ξ ^ (-((kF + kG + 2 * d + 1 : ℕ) : ℝ))) volume := by
    have hmeas_norm : AEStronglyMeasurable (fun ξ : E ↦ ∫ η : E, ‖F (ξ - η) * G η‖) volume :=
      ((((u.continuous_localFourier (toComplexTF χ)).comp
        (continuous_fst.sub continuous_snd)).mul
        ((v.continuous_localFourier (toComplexTF χ)).comp
          continuous_snd)).norm).aestronglyMeasurable.integral_prod_right'
    refine (hbr_int.const_mul (Kpol * (Real.sqrt 2) ^ (kF + kG + d))).mono'
      (hmeas_norm.mul (continuous_japaneseBracket.rpow_const
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_pos _).le _))]
    have h1ξ : 1 + ‖ξ‖ ≤ Real.sqrt 2 * japaneseBracket ξ := by
      rw [japaneseBracket_def, ← Real.sqrt_mul zero_le_two]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖ξ‖ - 1)])
    have hpow : (1 + ‖ξ‖) ^ (kF + kG + d) ≤
        (Real.sqrt 2) ^ (kF + kG + d) * japaneseBracket ξ ^ ((kF + kG + d : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1ξ _
    calc (∫ η : E, ‖F (ξ - η) * G η‖) * japaneseBracket ξ ^ (-((kF + kG + 2 * d + 1 : ℕ) : ℝ))
        ≤ (Kpol * (1 + ‖ξ‖) ^ (kF + kG + d)) *
            japaneseBracket ξ ^ (-((kF + kG + 2 * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hball_bd ξ).2 (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      _ ≤ (Kpol * ((Real.sqrt 2) ^ (kF + kG + d) * japaneseBracket ξ ^ ((kF + kG + d : ℕ) : ℝ))) *
            japaneseBracket ξ ^ (-((kF + kG + 2 * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hKpol_nn)
            (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      _ = (Kpol * (Real.sqrt 2) ^ (kF + kG + d)) *
            (japaneseBracket ξ ^ ((kF + kG + d : ℕ) : ℝ) *
              japaneseBracket ξ ^ (-((kF + kG + 2 * d + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by
          rw [← Real.rpow_add (japaneseBracket_pos ξ)]; congr 2; push_cast; ring
  have hFw_poly : IsPolyLocInt (fun ξ : E ↦ ∫ η : E, F (ξ - η) * G η) :=
    ⟨hFw_meas, kF + kG + 2 * d + 1, hN_int.mono'
      (hFw_meas.norm.mul (continuous_japaneseBracket.rpow_const
        (fun _ ↦ Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (japaneseBracket_pos _).le _))]
        exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
          (Real.rpow_nonneg (japaneseBracket_pos _).le _))⟩
  exact ⟨hFu, hFv, hFw_poly, h𝓕u, h𝓕v, fun ξ ↦ (hball_bd ξ).1, kF + kG + 2 * d + 1, hN_int⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoffToTempered_smul_eq_of_eq_one {χ ψ : 𝓓((⊤ : Opens E), ℝ)}
    (hχψ : ∀ x ∈ tsupport (ψ : E → ℝ), χ x = 1) (T : 𝓓'((⊤ : Opens E), ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (toSchwartzComplex ψ : E → ℂ)
        (realCutoffTempered χ T) = realCutoffTempered ψ T := by
  apply TemperedDistribution.toDistribution_injective; ext φ
  have hsm : SchwartzMap.smulLeftCLM ℂ (toSchwartzComplex ψ : E → ℂ)
      (toSchwartzComplex φ) =
      toSchwartzComplex (TestFunction.smulLeftCLM ψ.contDiff φ) := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (toSchwartzComplex ψ).hasTemperateGrowth]
    simp [TestFunction.smulLeftCLM_apply]
  rw [TemperedDistribution.toDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    hsm, ← TemperedDistribution.toDistribution_apply,
    toDistribution_realCutoffTempered, toDistribution_realCutoffTempered,
    Distribution.smulLeftCLM_apply, Distribution.smulLeftCLM_apply]
  congr 1; ext x
  simp only [TestFunction.smulLeftCLM_apply]
  by_cases hx : x ∈ tsupport (ψ : E → ℝ)
  · simp [hχψ x hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Remark `\ref{rem:FourierProduct}`(c)** (`arXiv:2302.13772`, Section 3, lines 297–300,
Hörmander's wave front set criterion): if `WF(u) ∩ (-WF(v)) = ∅` (`HormanderWFDisjoint u v`),
there exists a unique distribution `w ∈ 𝓓'(E)` admitting `HasLocalFourierProduct u v w`, namely
`hormanderProduct u v`. -/
theorem rem_fourierProduct_c_hormander {u v : 𝓓'((⊤ : Opens E), ℂ)}
    (hdisj : HormanderWFDisjoint u v) :
    (∃! w : 𝓓'((⊤ : Opens E), ℂ), HasLocalFourierProduct u v w) ∧
      HasLocalFourierProduct u v (hormanderProduct u v) := by
  choose U hxU hU using fun x : E ↦ exists_hormander_local_data hdisj x
  have hchart_ex : ∀ x : E, ∃ (Ω : Opens E) (χ : 𝓓((⊤ : Opens E), ℝ)),
      x ∈ Ω ∧ Ω ≤ U x ∧ tsupport (χ : E → ℝ) ⊆ (U x : Set E) ∧
        ∀ y ∈ (Ω : Set E), χ y = 1 := fun x ↦ by
    obtain ⟨χ, -, hχ1, hχU⟩ := TestFunction.exists_cutoff_tsupport_subset (Ω := (⊤ : Opens E))
      (n := ⊤) isCompact_singleton (U x).isOpen (Set.singleton_subset_iff.mpr (hxU x))
      (Set.subset_univ _)
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp (by rwa [nhdsSet_singleton] at hχ1)
    exact ⟨⟨V ∩ (U x : Set E), hV_open.inter (U x).isOpen⟩, χ, ⟨hxV, hxU x⟩,
      Set.inter_subset_right, hχU, fun y hy ↦ hV_sub hy.1⟩
  choose Ω χ hxΩ hΩU hχU hχ1 using hchart_ex
  have hprod_of_sub : ∀ {x : E} {η : 𝓓((⊤ : Opens E), ℝ)},
      tsupport (η : E → ℝ) ⊆ (U x : Set E) →
      HasFourierProduct (realCutoffTempered η u) (realCutoffTempered η v)
        (fourierProduct (realCutoffTempered η u) (realCutoffTempered η v)) := by
    intro x η hη
    obtain ⟨hFu, hFv, hFw, h𝓕u, h𝓕v, hconv, -⟩ := hU x η hη
    let wloc := FourierTransform.fourierInv (temperedOfPolyLocInt _ hFw)
    have hp : HasFourierProduct (realCutoffTempered η u) (realCutoffTempered η v) wloc :=
      ⟨_, _, _, hFu, hFv, hFw, h𝓕u, h𝓕v, Filter.Eventually.of_forall fun ξ ↦ ⟨hconv ξ, rfl⟩,
        FourierInvPair.fourier_fourierInv_eq _⟩
    exact fourierProduct_eq_of_hasFourierProduct hp ▸ hp
  have hoverlap : ∀ {x y : E} {V : Opens E} {η₁ η₂ : 𝓓((⊤ : Opens E), ℝ)}
      {φ : 𝓓((⊤ : Opens E), ℝ)},
      tsupport (η₁ : E → ℝ) ⊆ (U x : Set E) → tsupport (η₂ : E → ℝ) ⊆ (U y : Set E) →
      (∀ z ∈ (V : Set E), η₁ z = 1 ∧ η₂ z = 1) → tsupport (φ : E → ℝ) ⊆ (V : Set E) →
      TemperedDistribution.toDistribution (⊤ : Opens E)
          (fourierProduct (realCutoffTempered η₁ u) (realCutoffTempered η₁ v)) φ =
        TemperedDistribution.toDistribution (⊤ : Opens E)
          (fourierProduct (realCutoffTempered η₂ u) (realCutoffTempered η₂ v)) φ := by
    intro x y V η₁ η₂ φ hη₁ hη₂ hV12 hφV
    obtain ⟨ψ, -, hψ1, hψV⟩ := TestFunction.exists_cutoff_tsupport_subset (Ω := (⊤ : Opens E))
      (n := ⊤) φ.hasCompactSupport V.isOpen hφV (Set.subset_univ _)
    let ψS : 𝓢(E, ℂ) := toSchwartzComplex ψ
    have hsmul_eq : ∀ {x₀ : E} {η : 𝓓((⊤ : Opens E), ℝ)},
        tsupport (η : E → ℝ) ⊆ (U x₀ : Set E) → (∀ z ∈ (V : Set E), η z = 1) →
        fourierProduct (realCutoffTempered ψ u) (realCutoffTempered ψ v) =
          TemperedDistribution.smulLeftCLM ℂ (fun z : E ↦ ψS z * ψS z)
            (fourierProduct (realCutoffTempered η u) (realCutoffTempered η v)) := by
      intro x₀ η hη hηV
      obtain ⟨hFu, hFv, hFw, h𝓕u, h𝓕v, hconv, habs⟩ := hU x₀ η hη
      let wloc := FourierTransform.fourierInv (temperedOfPolyLocInt _ hFw)
      have hwloc_eq : fourierProduct (realCutoffTempered η u) (realCutoffTempered η v) = wloc :=
        fourierProduct_eq_of_hasFourierProduct ⟨_, _, _, hFu, hFv, hFw, h𝓕u, h𝓕v,
          Filter.Eventually.of_forall fun ξ ↦ ⟨hconv ξ, rfl⟩,
          FourierInvPair.fourier_fourierInv_eq _⟩
      have hsm := smulLeftCLM_hasFourierProduct hFu hFv hFw h𝓕u h𝓕v
        (FourierInvPair.fourier_fourierInv_eq _)
        (Filter.Eventually.of_forall fun ξ ↦ ⟨hconv ξ, rfl⟩) habs ψS
      rw [cutoffToTempered_smul_eq_of_eq_one (fun z hz ↦ hηV z (hψV hz)) u,
        cutoffToTempered_smul_eq_of_eq_one (fun z hz ↦ hηV z (hψV hz)) v] at hsm
      rw [hwloc_eq]; exact fourierProduct_eq_of_hasFourierProduct hsm
    have heval : ∀ S : 𝓢'(E, ℂ),
        TemperedDistribution.toDistribution (⊤ : Opens E)
          (TemperedDistribution.smulLeftCLM ℂ (fun z : E ↦ ψS z * ψS z) S) φ =
          TemperedDistribution.toDistribution (⊤ : Opens E) S φ := fun S ↦ by
      rw [TemperedDistribution.toDistribution_apply, TemperedDistribution.toDistribution_apply,
        TemperedDistribution.smulLeftCLM_apply_apply]
      congr 1; ext z
      have htg : (fun z : E ↦ ψS z * ψS z).HasTemperateGrowth :=
        ψS.hasTemperateGrowth.mul ψS.hasTemperateGrowth
      rw [SchwartzMap.smulLeftCLM_apply_apply htg]
      by_cases hz : z ∈ tsupport (φ : E → ℝ)
      · simp [ψS, TestFunction.toSchwartzMapCLM_apply,
          hψ1.self_of_nhdsSet _ hz]
      · simp [TestFunction.toSchwartzMapCLM_apply, image_eq_zero_of_notMem_tsupport hz]
    have h1 := hsmul_eq hη₁ (fun z hz ↦ (hV12 z hz).1)
    have h2 := hsmul_eq hη₂ (fun z hz ↦ (hV12 z hz).2)
    rw [← heval, ← h1, h2, heval]
  let Tloc : (x : E) → 𝓓(Ω x, ℝ) →L[ℝ] ℂ := fun x ↦
    (TemperedDistribution.toDistribution (⊤ : Opens E)
      (fourierProduct (realCutoffTempered (χ x) u)
        (realCutoffTempered (χ x) v))).comp (TestFunction.monoCLM ℝ)
  have hcover : ⨆ x : E, Ω x = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxΩ x⟩
  obtain ⟨w, hw_eq, -⟩ := Distribution.existsUnique_gluing (Ω := (⊤ : Opens E)) (n := ⊤)
    (U := Ω) (T := Tloc) hcover fun x y φ ↦ by
      have hmono : ∀ (W : Opens E), Ω x ⊓ Ω y ≤ W →
          (TestFunction.monoCLM ℝ (Ω₁ := W) (Ω₂ := ⊤) (n₁ := ⊤) (n₂ := ⊤)
            (TestFunction.monoCLM ℝ (Ω₁ := Ω x ⊓ Ω y) (Ω₂ := W) (n₁ := ⊤) (n₂ := ⊤) φ)) =
            (TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens E), ℝ)) := fun W hW ↦ by
        ext z; simp only [TestFunction.monoCLM_apply, le_refl, le_top, true_and, hW, ↓reduceIte]
      change TemperedDistribution.toDistribution (⊤ : Opens E) _
          (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ φ)) =
        TemperedDistribution.toDistribution (⊤ : Opens E) _
          (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ φ))
      rw [hmono (Ω x) inf_le_left, hmono (Ω y) inf_le_right]
      refine hoverlap (V := Ω x ⊓ Ω y) (hχU x) (hχU y)
        (fun z hz ↦ ⟨hχ1 x z hz.1, hχ1 y z hz.2⟩) ?_
      have hts : tsupport ((TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) =
          tsupport (φ : E → ℝ) := by
        simp [tsupport]
      rw [hts]; exact φ.tsupport_subset
  let wD : 𝓓'((⊤ : Opens E), ℂ) := w
  have hw_local : HasLocalFourierProduct u v wD := by
    rw [hasLocalFourierProduct_iff]
    intro x
    refine ⟨U x, hxU x, fun W η _ hηU hη1 ↦ ⟨hprod_of_sub hηU, fun φ hφW ↦ ?_⟩⟩
    let D : 𝓓(W, ℝ) →+ ℂ :=
      { toFun := fun ψ ↦ wD (TestFunction.monoCLM ℝ ψ) -
          TemperedDistribution.toDistribution (⊤ : Opens E)
            (fourierProduct (realCutoffTempered η u)
              (realCutoffTempered η v)) (TestFunction.monoCLM ℝ ψ)
        map_zero' := by simp
        map_add' := fun ψ₁ ψ₂ ↦ by simp only [map_add]; ring }
    have hD0 : D = 0 := by
      refine AddMonoidHom.eq_zero_of_locally_vanishing D fun y hyW ↦ ?_
      refine ⟨(W ⊓ Ω y : Opens E), (W ⊓ Ω y).isOpen, ⟨hyW, hxΩ y⟩, fun ψ hψ ↦ ?_⟩
      let ψT : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ ψ
      let ψy : 𝓓(Ω y, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ.trans Set.inter_subset_right⟩
      have hψT_eq : TestFunction.monoCLM ℝ ψy = ψT := by
        ext z; simp [ψT, ψy, TestFunction.monoCLM_apply]
      have hwψ : wD ψT = TemperedDistribution.toDistribution (⊤ : Opens E)
          (fourierProduct (realCutoffTempered (χ y) u)
            (realCutoffTempered (χ y) v)) ψT := by
        have h := congrFun (congrArg DFunLike.coe (hw_eq y)) ψy
        change w (TestFunction.monoCLM ℝ ψy) = TemperedDistribution.toDistribution (⊤ : Opens E) _
          (TestFunction.monoCLM ℝ ψy) at h
        rwa [hψT_eq] at h
      have hψT_supp : tsupport (ψT : E → ℝ) ⊆ ((W ⊓ Ω y : Opens E) : Set E) := by
        have hs : Function.support (ψT : E → ℝ) = Function.support (ψ : E → ℝ) := by
          ext z; simp [ψT, TestFunction.monoCLM_apply]
        simpa [tsupport, hs] using hψ
      change wD ψT - TemperedDistribution.toDistribution (⊤ : Opens E) _ ψT = 0
      rw [hwψ, hoverlap (V := W ⊓ Ω y) (hχU y) hηU (fun z hz ↦ ⟨hχ1 y z hz.2, hη1 z hz.1⟩) hψT_supp,
        sub_self]
    let φW : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφW⟩
    have hφW_eq : (TestFunction.monoCLM ℝ φW : 𝓓((⊤ : Opens E), ℝ)) = φ := by
      ext z; simp [φW, TestFunction.monoCLM_apply]
    have h0 := DFunLike.congr_fun hD0 φW
    change wD (TestFunction.monoCLM ℝ φW) - TemperedDistribution.toDistribution (⊤ : Opens E) _
      (TestFunction.monoCLM ℝ φW) = 0 at h0
    rw [hφW_eq] at h0; exact sub_eq_zero.mp h0
  exact ⟨⟨wD, hw_local, fun w' hw' ↦ hw'.unique hw_local⟩,
    hormanderProduct_eq_of_hasLocalFourierProduct hw_local ▸ hw_local⟩

/-- **Wave front set of `(x + i0)^λ`** (`arXiv:2302.13772`, Section 3, Remark `\ref{rem:xplusi0}`,
lines 305–308): for every `λ < 0`, `WF((x + i0)^λ) ⊆ {0} × (0, ∞)`. -/
theorem waveFrontSet_xPlusI0Tempered_subset {lam : ℝ} (hlam : lam < 0) :
    (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)).waveFrontSet ⊆
      ({0} : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  rintro ⟨x, ξ⟩ hmem
  have hx0 : x = 0 := by
    have hs : x ∈ (TemperedDistribution.toDistribution (⊤ : Opens ℝ)
        (xPlusI0Tempered lam)).singularSupport := by
      rw [← Distribution.fst_image_waveFrontSet]
      exact ⟨(x, ξ), hmem, rfl⟩
    rw [singularSupport_xPlusI0Tempered hlam] at hs
    exact Set.mem_singleton_iff.mp hs
  subst hx0
  refine ⟨Set.mem_singleton 0, ?_⟩
  obtain ⟨-, hξ0, hnsm⟩ := Distribution.mem_waveFrontSet_iff.mp hmem
  by_contra hle; simp only [Set.mem_Ioi, not_lt] at hle
  have hξ_neg : ξ < 0 := lt_of_le_of_ne hle hξ0
  apply hnsm
  rw [Distribution.isMicrolocallySmoothAt_iff]
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    (isCompact_singleton (x := (0 : ℝ))) (Set.subset_univ _)
  have hχ0 : (toComplexTF χ : ℝ → ℂ) 0 ≠ 0 := by
    have h1 : χ 0 = 1 := hχ1.self_of_nhdsSet 0 (Set.mem_singleton 0)
    simp [toComplexTF_apply, h1]
  refine ⟨toComplexTF χ, hχ0, Set.Iio (0 : ℝ), isOpen_Iio, hξ_neg,
    fun t ht η hη ↦ mul_neg_of_pos_of_neg ht hη, fun N ↦ ?_⟩
  let c : ℂ := (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)
  let g : ℝ → ℂ := fun t ↦ c * xiPlusFun ((-lam - 1 : ℝ) : ℂ) t
  have hg_xi := isPolyLocInt_xiPlusFun (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith)
  obtain ⟨K, hK_int⟩ := hg_xi.2
  have hg_poly : IsPolyLocInt g := ⟨hg_xi.1.const_mul c, K,
    (hK_int.const_mul ‖c‖).congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [g]; rw [norm_mul c]; ring)⟩
  have h𝓕u : FourierTransform.fourier (xPlusI0Tempered lam) = temperedOfPolyLocInt g hg_poly := by
    rw [fourier_xPlusI0Tempered hlam]; ext φ
    rw [smul_apply, xiPlusTempered_def, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply,
      smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; ring)
  let χS : 𝓢(ℝ, ℂ) := toSchwartzComplex χ
  have hloc_eq : ∀ η : ℝ,
      (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)).localFourier
          (toComplexTF χ) η =
        ∫ t : ℝ, (𝓕 χS : 𝓢(ℝ, ℂ)) (η - t) * g t := fun η ↦ by
    have hsm_exp : ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.fourierChar (-⟪t, η⟫) : ℂ)) := by
      have : (fun t : ℝ ↦ (Real.fourierChar (-⟪t, η⟫) : ℂ)) =
          fun t ↦ Complex.exp (Complex.ofRealCLM (2 * Real.pi * -((innerSL ℝ η) t)) * Complex.I) :=
        funext fun t ↦ by rw [Real.fourierChar_apply, innerSL_apply_apply, real_inner_comm]; rfl
      rw [this]
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((innerSL ℝ η).contDiff.neg))).mul contDiff_const)
    let eη : 𝓢(ℝ, ℂ) := ((χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
      (f' := fun t ↦ (Real.fourierChar (-⟪t, η⟫) : ℂ))).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hsm_exp)
    have h1 : (TemperedDistribution.toDistribution (⊤ : Opens ℝ)
        (xPlusI0Tempered lam)).localFourier (toComplexTF χ) η = xPlusI0Tempered lam eη := by
      rw [Distribution.localFourier_eq _ (toComplexTF χ)
        (ψ := ⟨fun t ↦ (χ t : ℂ) * (Real.fourierChar (-⟪t, η⟫) : ℂ),
          (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hsm_exp,
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right, fun _ _ ↦ trivial⟩)
        (fun t ↦ by simp [toComplexTF_apply])]
      rw [Distribution.complexPairing_toDistribution]; congr 1; ext t
      simp [eη, TestFunction.toSchwartzMapCLM_apply]
    have hfeη : ∀ t : ℝ, (𝓕⁻ eη : 𝓢(ℝ, ℂ)) t = (𝓕 χS : 𝓢(ℝ, ℂ)) (η - t) := fun t ↦ by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, χS, toSchwartzComplex_apply]
      change (Real.fourierChar ⟪y, t⟫ : ℂ) * ((χ y : ℂ) * (Real.fourierChar (-⟪y, η⟫) : ℂ)) =
        (Real.fourierChar (-⟪y, η - t⟫) : ℂ) * (χ y : ℂ)
      have hchar : (Real.fourierChar ⟪y, t⟫ : ℂ) * (Real.fourierChar (-⟪y, η⟫) : ℂ) =
          (Real.fourierChar (-⟪y, η - t⟫) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right]; congr 2; ring
      rw [← hchar]; ring
    rw [h1, ← FourierPair.fourierInv_fourier_eq (E := 𝓢'(ℝ, ℂ)) (F := 𝓢'(ℝ, ℂ))
        (xPlusI0Tempered lam), h𝓕u,
      TemperedDistribution.fourierInv_apply, temperedOfPolyLocInt_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [hfeη t])
  obtain ⟨C, hC_nn, hC⟩ := exists_schwartz_japaneseBracket_bound (𝓕 χS : 𝓢(ℝ, ℂ)) (N + K)
  refine ⟨C * (Real.sqrt 2) ^ N * (‖c‖ * ∫ t : ℝ, ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖ *
    japaneseBracket t ^ (-(K : ℝ))), fun η hη ↦ ?_⟩
  rw [hloc_eq η]
  have hdom : Integrable (fun t : ℝ ↦
      (C * japaneseBracket η ^ (-(N : ℝ)) * ‖c‖) *
        (‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖ * japaneseBracket t ^ (-(K : ℝ)))) volume :=
    hK_int.const_mul _
  have hpt : ∀ t : ℝ, ‖(𝓕 χS : 𝓢(ℝ, ℂ)) (η - t) * g t‖ ≤
      (C * japaneseBracket η ^ (-(N : ℝ)) * ‖c‖) *
        (‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖ * japaneseBracket t ^ (-(K : ℝ))) := fun t ↦ by
    by_cases ht : 0 < t
    · have hη_neg : η < 0 := hη
      have h1 : ‖η‖ ≤ ‖η - t‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hη_neg, abs_of_neg (by linarith)]
        linarith
      have h2 : ‖t‖ ≤ ‖η - t‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_neg (by linarith)]
        linarith
      have hbr1 : japaneseBracket (η - t) ^ (-(N : ℝ)) ≤ japaneseBracket η ^ (-(N : ℝ)) :=
        japaneseBracket_rpow_anti_of_norm_le (by linarith) h1
      have hbr2 : japaneseBracket (η - t) ^ (-(K : ℝ)) ≤ japaneseBracket t ^ (-(K : ℝ)) :=
        japaneseBracket_rpow_anti_of_norm_le (by linarith) h2
      have hbr_mul : japaneseBracket (η - t) ^ (-((N + K : ℕ) : ℝ)) ≤
          japaneseBracket η ^ (-(N : ℝ)) * japaneseBracket t ^ (-(K : ℝ)) := by
        rw [show (-((N + K : ℕ) : ℝ)) = -(N : ℝ) + -(K : ℝ) by push_cast; ring,
          Real.rpow_add (japaneseBracket_pos _)]
        exact mul_le_mul hbr1 hbr2 (Real.rpow_nonneg (japaneseBracket_pos _).le _)
          (Real.rpow_nonneg (japaneseBracket_pos _).le _)
      rw [norm_mul, norm_mul]
      calc ‖(𝓕 χS : 𝓢(ℝ, ℂ)) (η - t)‖ * (‖c‖ * ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖)
          ≤ (C * japaneseBracket (η - t) ^ (-((N + K : ℕ) : ℝ))) *
              (‖c‖ * ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖) :=
            mul_le_mul_of_nonneg_right (hC (η - t)) (by positivity)
        _ ≤ (C * (japaneseBracket η ^ (-(N : ℝ)) * japaneseBracket t ^ (-(K : ℝ)))) *
              (‖c‖ * ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_mul hC_nn) (by positivity)
        _ = _ := by ring
    · have h0 : g t = 0 := by simp [g, xiPlusFun_def, ht]
      rw [h0, mul_zero, norm_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg (japaneseBracket_pos _).le _))
          (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _))
  have hint : Integrable (fun t : ℝ ↦ (𝓕 χS : 𝓢(ℝ, ℂ)) (η - t) * g t) volume :=
    hdom.mono' ((((𝓕 χS : 𝓢(ℝ,
      ℂ)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hg_poly.1) (Filter.Eventually.of_forall hpt)
  have hnorm_le : ‖∫ t : ℝ, (𝓕 χS : 𝓢(ℝ, ℂ)) (η - t) * g t‖ ≤
      (C * japaneseBracket η ^ (-(N : ℝ)) * ‖c‖) *
        ∫ t : ℝ, ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖ * japaneseBracket t ^ (-(K : ℝ)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact (integral_mono hint.norm hdom hpt).trans_eq (integral_const_mul _ _)
  have h1η : (1 + ‖η‖) ^ N ≤ (Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ) := by
    have hsq : 1 + ‖η‖ ≤ Real.sqrt 2 * japaneseBracket η := by
      rw [japaneseBracket_def, ← Real.sqrt_mul zero_le_two]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖η‖ - 1)])
    rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsq N
  calc (1 + ‖η‖) ^ N * ‖∫ t : ℝ, (𝓕 χS : 𝓢(ℝ, ℂ)) (η - t) * g t‖
      ≤ ((Real.sqrt 2) ^ N * japaneseBracket η ^ (N : ℝ)) *
          ((C * japaneseBracket η ^ (-(N : ℝ)) * ‖c‖) *
            ∫ t : ℝ, ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖ * japaneseBracket t ^ (-(K : ℝ))) :=
        mul_le_mul h1η hnorm_le (norm_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (japaneseBracket_pos _).le _))
    _ = C * (Real.sqrt 2) ^ N * (‖c‖ * ∫ t : ℝ, ‖xiPlusFun ((-lam - 1 : ℝ) : ℂ) t‖ *
          japaneseBracket t ^ (-(K : ℝ))) *
          (japaneseBracket η ^ (N : ℝ) * japaneseBracket η ^ (-(N : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add (japaneseBracket_pos η), add_neg_cancel, Real.rpow_zero,
      mul_one]

/-- **Hörmander criterion and product law for `(x + i0)^λ`** (`arXiv:2302.13772`, Section 3,
Remark `\ref{rem:xplusi0}`, lines 305–308): for all `λ₁ < 0, λ₂ < 0`, the wave front sets of
`(x + i0)^{λ₁}` and `(x + i0)^{λ₂}` satisfy Hörmander's condition (`HormanderWFDisjoint`), and
their Hörmander product coincides with `(x + i0)^{λ₁ + λ₂}`. -/
theorem hormanderWFDisjoint_xPlusI0Tempered {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0) :
    HormanderWFDisjoint
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam₁))
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam₂)) ∧
      hormanderProduct
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam₁))
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam₂)) =
        TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered (lam₁ + lam₂)) := by
  have hdisj : HormanderWFDisjoint
      (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam₁))
      (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam₂)) :=
    fun x ξ h1 h2 ↦ by
      have h1' := (waveFrontSet_xPlusI0Tempered_subset hlam₁ h1).2
      have h2' := (waveFrontSet_xPlusI0Tempered_subset hlam₂ h2).2
      rw [Set.mem_Ioi] at h1' h2'; linarith
  refine ⟨hdisj, hormanderProduct_eq_of_hasLocalFourierProduct ?_⟩
  let c : ℝ → ℂ := fun μ ↦ (((2 * Real.pi) ^ (-μ) / Real.Gamma (-μ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (μ : ℂ) * Real.pi / 2)
  let fu : ℝ → ℂ := fun ξ ↦ c lam₁ * xiPlusFun ((-lam₁ - 1 : ℝ) : ℂ) ξ
  let fv : ℝ → ℂ := fun η ↦ c lam₂ * xiPlusFun ((-lam₂ - 1 : ℝ) : ℂ) η
  let fw : ℝ → ℂ := fun ξ ↦ c (lam₁ + lam₂) * xiPlusFun ((-(lam₁ + lam₂) - 1 : ℝ) : ℂ) ξ
  have hpoly : ∀ {μ : ℝ} (hμ : μ < 0),
      IsPolyLocInt (fun ξ : ℝ ↦ c μ * xiPlusFun ((-μ - 1 : ℝ) : ℂ) ξ) := fun {μ} hμ ↦ by
    have h := isPolyLocInt_xiPlusFun (μ := ((-μ - 1 : ℝ) : ℂ)) (by simp; linarith)
    obtain ⟨N, hN⟩ := h.2
    exact ⟨h.1.const_mul _, N, (hN.const_mul ‖c μ‖).congr (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [norm_mul (c μ)]; ring)⟩
  have hfu := hpoly hlam₁
  have hfv := hpoly hlam₂
  have hfw := hpoly (add_neg hlam₁ hlam₂)
  have hrepr : ∀ {μ : ℝ} (hμ : μ < 0) (hp : IsPolyLocInt
      (fun ξ : ℝ ↦ c μ * xiPlusFun ((-μ - 1 : ℝ) : ℂ) ξ)),
      FourierTransform.fourier (xPlusI0Tempered μ) = temperedOfPolyLocInt _ hp := fun hμ hp ↦ by
    rw [fourier_xPlusI0Tempered hμ]; ext φ
    rw [smul_apply, xiPlusTempered_def, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply,
      smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have h𝓕u := hrepr hlam₁ hfu
  have h𝓕v := hrepr hlam₂ hfv
  have h𝓕w := hrepr (add_neg hlam₁ hlam₂) hfw
  obtain ⟨fu', fv', fw', hfu', hfv', hfw', h𝓕u', h𝓕v', hconv', h𝓕w'⟩ :=
    hasFourierProduct_xPlusI0Tempered hlam₁ hlam₂
  have hae_eq : ∀ {g₁ g₂ : ℝ → ℂ} (hg₁ : IsPolyLocInt g₁) (hg₂ : IsPolyLocInt g₂),
      temperedOfPolyLocInt g₁ hg₁ = temperedOfPolyLocInt g₂ hg₂ → g₁ =ᵐ[volume] g₂ := by
    intro g₁ g₂ hg₁ hg₂ heq
    have h0 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x ↦ g₁ x - g₂ x)
      ((hg₁.locallyIntegrable.sub hg₂.locallyIntegrable).locallyIntegrableOn Set.univ)
      fun ψ hψ hψc _ ↦ by
        let ψs : 𝓢(ℝ, ℂ) := (hψc.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
        have h1 := congrFun (congrArg DFunLike.coe heq) ψs
        rw [temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply] at h1
        have hsub : (∫ x : ℝ, ψ x • (g₁ x - g₂ x)) =
            (∫ x : ℝ, ψs x * g₁ x) - ∫ x : ℝ, ψs x * g₂ x := by
          have hi : ∀ {g : ℝ → ℂ}, IsPolyLocInt g → Integrable (fun x : ℝ ↦ ψs x * g x) volume :=
            fun {g} hg ↦ by
              obtain ⟨hm, N, hN⟩ := hg
              obtain ⟨C, hC_nn, hC⟩ := exists_schwartz_japaneseBracket_bound ψs N
              refine (hN.const_mul C).mono' (ψs.continuous.aestronglyMeasurable.mul hm)
                (Filter.Eventually.of_forall fun x ↦ ?_)
              rw [norm_mul]
              calc ‖ψs x‖ * ‖g x‖ ≤ (C * japaneseBracket x ^ (-(N : ℝ))) * ‖g x‖ :=
                    mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
                _ = C * (‖g x‖ * japaneseBracket x ^ (-(N : ℝ))) := by ring
          rw [← integral_sub (hi hg₁) (hi hg₂)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            simp [ψs, Complex.real_smul, mul_sub])
        rw [hsub, h1, sub_self]
    filter_upwards [h0] with x hx; exact sub_eq_zero.mp (hx trivial)
  have hfu_ae : fu =ᵐ[volume] fu' := hae_eq hfu hfu' (h𝓕u.symm.trans h𝓕u')
  have hfv_ae : fv =ᵐ[volume] fv' := hae_eq hfv hfv' (h𝓕v.symm.trans h𝓕v')
  have hfw_ae : fw =ᵐ[volume] fw' := hae_eq hfw hfw' (h𝓕w.symm.trans h𝓕w')
  have hconv : ∀ᵐ ζ ∂volume, Integrable (fun η : ℝ ↦ fu (ζ - η) * fv η) volume ∧
      fw ζ = ∫ η : ℝ, fu (ζ - η) * fv η := by
    filter_upwards [hconv', hfw_ae] with ζ hζ hfwζ
    have hsub_mp : MeasurePreserving (fun η : ℝ ↦ ζ - η) volume volume := by
      have := (measurePreserving_add_left volume ζ).comp (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using this
    have hae_sub : (fun η : ℝ ↦ fu (ζ - η) * fv η) =ᵐ[volume] fun η : ℝ ↦ fu' (ζ - η) * fv' η := by
      filter_upwards [hsub_mp.quasiMeasurePreserving.ae hfu_ae, hfv_ae] with η h1 h2
      rw [h1, h2]
    exact ⟨hζ.1.congr hae_sub.symm, hfwζ.trans (hζ.2.trans (integral_congr_ae hae_sub.symm))⟩
  have habs : ∃ N : ℕ, Integrable (fun ζ : ℝ ↦
      (∫ η : ℝ, ‖fu (ζ - η) * fv η‖) * japaneseBracket ζ ^ (-(N : ℝ))) volume := by
    obtain ⟨N, hN⟩ := hfw.2
    refine ⟨N, hN.congr ?_⟩
    filter_upwards [hconv] with ζ hζ
    have hnorm_eq : (∫ η : ℝ, ‖fu (ζ - η) * fv η‖) = ‖fw ζ‖ := by
      rw [hζ.2]
      let gR : ℝ → ℝ := fun η ↦
        (if 0 < ζ - η then (ζ - η) ^ (-lam₁ - 1) else 0) * (if 0 < η then η ^ (-lam₂ - 1) else 0)
      have hnonneg : ∀ η : ℝ, 0 ≤ gR η := fun η ↦ mul_nonneg
        (by
          split_ifs with h
          · exact Real.rpow_nonneg h.le _
          · exact le_rfl)
        (by
          split_ifs with h
          · exact Real.rpow_nonneg h.le _
          · exact le_rfl)
      have hfac : ∀ η : ℝ, fu (ζ - η) * fv η = (c lam₁ * c lam₂) * (gR η : ℂ) := fun η ↦ by
        have hxi : ∀ (μ t : ℝ), xiPlusFun ((-μ - 1 : ℝ) : ℂ) t =
            ((if 0 < t then t ^ (-μ - 1) else 0 : ℝ) : ℂ) := fun μ t ↦ by
          rw [xiPlusFun_def]; split_ifs with ht
          · exact (Complex.ofReal_cpow ht.le _).symm
          · simp
        simp only [fu, fv, gR, hxi, Complex.ofReal_mul]; ring
      have hgR_int : Integrable gR volume := by
        have hc0 : c lam₁ * c lam₂ ≠ 0 := by
          have hcz : ∀ {μ : ℝ}, μ < 0 → c μ ≠ 0 := fun hμ ↦ mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (div_ne_zero
              (Real.rpow_pos_of_pos (by positivity) _).ne'
              (Real.Gamma_pos_of_pos (by linarith)).ne'))
            (Complex.exp_ne_zero _)
          exact mul_ne_zero (hcz hlam₁) (hcz hlam₂)
        have h1 : Integrable (fun η : ℝ ↦ (gR η : ℂ)) volume :=
          (hζ.1.const_mul (c lam₁ * c lam₂)⁻¹).congr (Filter.Eventually.of_forall fun η ↦ by
            dsimp only; rw [hfac η, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul])
        exact h1.re.congr (Filter.Eventually.of_forall fun η ↦ by simp)
      have hofR : (∫ η : ℝ, (gR η : ℂ)) = ((∫ η : ℝ, gR η : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hgR_int
      simp_rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg _),
        integral_const_mul, hofR, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg hnonneg)]
    rw [hnorm_eq]
  rw [hasLocalFourierProduct_iff]
  intro x
  refine ⟨⊤, trivial, fun Ω χ _ _ hχ1 ↦ ?_⟩
  let χS : 𝓢(ℝ, ℂ) := toSchwartzComplex χ
  have hχS_coe : (χS : ℝ → ℂ) = fun t ↦ (χ t : ℂ) :=
    funext fun t ↦ toSchwartzComplex_apply χ t
  have hprod := smulLeftCLM_hasFourierProduct hfu hfv hfw h𝓕u h𝓕v h𝓕w hconv habs χS
  rw [hχS_coe, ← realCutoffTempered_toDistribution χ (xPlusI0Tempered lam₁),
    ← realCutoffTempered_toDistribution χ (xPlusI0Tempered lam₂)] at hprod
  have hfp := fourierProduct_eq_of_hasFourierProduct hprod
  refine ⟨hfp ▸ hprod, fun φ hφ ↦ ?_⟩
  rw [hfp, TemperedDistribution.toDistribution_apply, TemperedDistribution.toDistribution_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1; ext t
  have hfn : (fun s : ℝ ↦ (χ s : ℂ) * (χ s : ℂ)) =
      (toSchwartzComplex (TestFunction.smulLeftCLM χ.contDiff χ) : ℝ → ℂ) :=
    funext fun s ↦ by simp [TestFunction.smulLeftCLM_apply]
  have htg : (fun s : ℝ ↦ (χ s : ℂ) * (χ s : ℂ)).HasTemperateGrowth := by
    rw [hfn]; exact (toSchwartzComplex _).hasTemperateGrowth
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  by_cases ht : t ∈ tsupport (φ : ℝ → ℝ)
  · simp [TestFunction.toSchwartzMapCLM_apply, hχ1 t (hφ ht)]
  · simp [TestFunction.toSchwartzMapCLM_apply, image_eq_zero_of_notMem_tsupport ht]

end HormanderWaveFront

end Papers.arxiv_2302_13772
